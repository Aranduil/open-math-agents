import OMAReductions.R_injective_lefschetz_polytope_intersection_algebras_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
Reduction of `injective-lefschetz-polytope-intersection-algebras.R1.H3` to two purely finite
Gram-volume rank tests (`H1` for degree `k = 1`, `H2` for higher degree `2 ≤ k`).

Unconditionally proves in Lean 4.33.1:
1. Elimination of zero vectors, coalescence of parallel and antiparallel rays, and strict
   positivity of all compressed weights from strict wall convexity (`H3Lines.compress`).
2. Full general-position hard Lefschetz (`H3Concrete.projectiveInjective`) for every allowed
   degree `k` whenever any `n - k + 1` compressed rays are linearly independent, via square-zero
   Boolean powers and full column rank of the unsigned inclusion matrix (`H3Inclusion`, `H3Boolean`).
3. Exact equivalence between the piecewise-polynomial quotient algebra Lefschetz kernel and
   finite Gram-volume row sums grouped by flat (`H3Gram.zero_iff`, `H3Gram.rankTest_iff`).

Self-contained copies of upstream `R1.H1` (PR 409997, @sashaMSU) and `R1.H2` (PR 410986,
@PythonProgrammer77) are embedded privately as `H3Frames` and `H3Reference`.
-/

namespace OMA.R_injective_lefschetz_polytope_intersection_algebras_R1_H3_R1

open scoped Classical

/-- Degree-1 (`k = 1`) finite Gram-volume rank test for a spanning family of pairwise linearly
independent vectors in `ℝ^n` (`n ≥ 3`) that fails `(n - 1)`-general position, with strictly
positive weights. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin n)),
    Submodule.span ℝ (Set.range v) = ⊤ → 3 ≤ n →
    (∀ S : Finset ι, S.card ≤ 2 → LinearIndepOn ℝ v (S : Set ι)) →
    ¬ (∀ S : Finset ι, S.card ≤ n → LinearIndepOn ℝ v (S : Set ι)) →
    ∀ (a : ι → ℝ), (∀ i, 0 < a i) →
    ∀ (d : ι → ℝ),
      (∀ (q₀ : Fin (n - 2) → ι) (i₀ : ι),
        (∑ r : (Fin (n - 2) → ι) × ι,
          if Submodule.span ℝ (Set.range (Sum.elim (v ∘ r.1) (fun _ : Fin 1 => v r.2))) =
             Submodule.span ℝ (Set.range (Sum.elim (v ∘ q₀) (fun _ : Fin 1 => v i₀)))
          then (∏ j, a (r.1 j)) * d r.2 *
            Real.sqrt (Matrix.gram ℝ (Sum.elim (v ∘ r.1) (fun _ : Fin 1 => v r.2))).det
          else 0) = 0) →
      ∀ i, d i = 0

/-- Higher-degree (`2 ≤ k`, `2 * k < n`) finite Gram-volume rank test for a spanning family of
pairwise linearly independent vectors in `ℝ^n` that fails `(n - k)`-general position, with
strictly positive weights. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (ι : Type) [Fintype ι] (v : ι → EuclideanSpace ℝ (Fin n)),
    Submodule.span ℝ (Set.range v) = ⊤ → 2 ≤ k → 2 * k < n →
    (∀ S : Finset ι, S.card ≤ 2 → LinearIndepOn ℝ v (S : Set ι)) →
    ¬ (∀ S : Finset ι, S.card ≤ n - k + 1 → LinearIndepOn ℝ v (S : Set ι)) →
    ∀ (a : ι → ℝ), (∀ i, 0 < a i) →
    ∀ (d : (Fin k → ι) → ℝ),
      (∀ (q₀ : Fin (n - 2 * k) → ι) (p₀ : Fin k → ι),
        (∑ r : (Fin (n - 2 * k) → ι) × (Fin k → ι),
          if Submodule.span ℝ (Set.range (Sum.elim (v ∘ r.1) (v ∘ r.2))) =
             Submodule.span ℝ (Set.range (Sum.elim (v ∘ q₀) (v ∘ p₀)))
          then (∏ j, a (r.1 j)) * d r.2 *
            Real.sqrt (Matrix.gram ℝ (Sum.elim (v ∘ r.1) (v ∘ r.2))).det
          else 0) = 0) →
      ∀ (p₀ : Fin k → ι),
        (∑ p : Fin k → ι,
          if Submodule.span ℝ (Set.range (v ∘ p)) = Submodule.span ℝ (Set.range (v ∘ p₀))
          then d p * Real.sqrt (Matrix.gram ℝ (v ∘ p)).det
          else 0) = 0

section Mod_H3Frames
/- Local version of the R1.H1 frame identity.
Source https://github.com/lefttosolve2/open-math-agents/pull/409997
The target is restated to avoid upstream statement modules. -/
namespace H3Frames
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def FrameLawStmt : Prop :=
  ∀ (n : ℕ) (A : Subalgebra ℝ (E n → ℝ)),
    A = Algebra.adjoin ℝ {f : E n → ℝ | Continuous f ∧
      ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w} →
    ∀ (R : Type) [CommRing R] [Algebra ℝ R] (φ : A →ₐ[ℝ] R),
    Function.Surjective φ →
    (∀ f : A, φ f = 0 ↔ f ∈ Ideal.span {g : A | ∃ w : E n, ∀ z, g.val z = inner ℝ z w}) →
    ∀ (s : E n → A), (∀ v z, (s v).val z = max 0 (inner ℝ z v)) →
    let h := φ ∘ s
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → E n),
      LinearIndependent ℝ v → ∀ U : Submodule ℝ (E n),
      Submodule.span ℝ (Set.range v) = U →
      (∏ i, h (v i)) = Real.sqrt (Matrix.gram ℝ v).det •
        ∏ j, h (stdOrthonormalBasis ℝ U j : E n)

-- Credit: @sashaMSU
-- Source: H1 in the reduction by @Qwert-ly
/- The segment product is unchanged by a shear. To factor the difference
through a global linear form X, truncate X to its positive part inside
the other support function. The resulting auxiliary function has just
three linear pieces. This yields the determinant law for any frame. -/
namespace FrameVolume
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {V : Type} [AddCommGroup V] [Module ℝ V]

private lemma volume (h : V → R)
    (scale : ∀ c : ℝ, ∀ x, h (c • x) = |c| • h x)
    (shear : ∀ x y, ∀ c : ℝ, h x * h (y + c • x) = h x * h y)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∀ v : ι → V, (∏ j, h (∑ i, M i j • v i)) = |M.det| • ∏ i, h (v i) := by
  induction M using Matrix.diagonal_transvection_induction with
  | hdiag D _ =>
    intro v
    simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, scale, det_diagonal, Algebra.smul_def,
      Finset.prod_mul_distrib, ← map_prod, ← Finset.abs_prod]
  | htransvec t =>
    intro v
    have eq (k : ι) : (∑ i, t.toMatrix i k • v i) =
        v k + if t.j = k then t.c • v t.i else 0 := by
      simp [TransvectionStruct.toMatrix, transvection, add_smul, Finset.sum_add_distrib,
        Matrix.one_apply, Matrix.single_apply, ite_smul]
      by_cases he : t.j = k <;> simp [he]
    simp_rw [eq]
    rw [t.det, abs_one, one_smul]
    let s := (Finset.univ : Finset ι).erase t.j
    have hi : t.i ∈ s := Finset.mem_erase.mpr ⟨t.hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.j),
      ← Finset.mul_prod_erase _ (fun i => h (v i)) (Finset.mem_univ t.j), if_pos rfl]
    have aux : (∏ k ∈ s, h (v k + if t.j = k then t.c • v t.i else 0)) =
        ∏ k ∈ s, h (v k) := Finset.prod_congr rfl fun k hk => by
      rw [if_neg (Finset.mem_erase.mp hk).1.symm, add_zero]
    rw [aux, ← Finset.mul_prod_erase s _ hi, ← mul_assoc, ← mul_assoc, mul_comm _ (h (v t.i)),
      shear, mul_comm (h (v t.i))]
  | hmul A B ha hb =>
    intro v
    have eq (j : ι) : (∑ i, (A * B) i j • v i) =
        ∑ k, B k j • ∑ i, A i k • v i := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [mul_comm (A _ _)]
    simp_rw [eq]
    rw [hb, ha, det_mul, abs_mul, mul_smul, smul_comm]
open H3Frames

private lemma rules {n : ℕ} (A : Subalgebra ℝ (E n → ℝ))
    (hA : A = Algebra.adjoin ℝ {f : E n → ℝ | Continuous f ∧
      ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w})
    (φ : A →ₐ[ℝ] R)
    (ker : ∀ f : A, φ f = 0 ↔ f ∈ Ideal.span {g : A | ∃ w : E n, ∀ z, g.val z = inner ℝ z w})
    (s : E n → A) (hs : ∀ v z, (s v).val z = max 0 (inner ℝ z v)) :
    (∀ c : ℝ, ∀ x, φ (s (c • x)) = |c| • φ (s x)) ∧
    ∀ x y, ∀ c : ℝ, φ (s x) * φ (s (y + c • x)) = φ (s x) * φ (s y) := by
  classical
  have neg (x : E n) : φ (s x - s (-x)) = 0 := by
    refine (ker _).mpr (Ideal.subset_span ⟨x, fun z => ?_⟩)
    change (s x).val z - (s (-x)).val z = _
    rw [hs, hs, inner_neg_right]
    rw [max_comm, max_comm 0, max_zero_sub_max_neg_zero_eq_self]
  constructor
  · have pos (c : ℝ) (hc : 0 ≤ c) (x : E n) : s (c • x) = c • s x := by
      apply Subtype.ext
      funext z
      change (s _).val z = c * (s x).val z
      rw [hs, hs, inner_smul_right, mul_max_of_nonneg _ _ hc, mul_zero]
    intro c x
    rcases le_total 0 c with hc|hc
    · rw [pos c hc, map_smul, abs_of_nonneg hc]
    · have h := neg x
      rw [map_sub, sub_eq_zero] at h
      rw [← neg_smul_neg c x, pos (-c) (neg_nonneg.mpr hc), map_smul, ← h, abs_of_nonpos hc]
  · intro x y c
    let F (z : E n) := max 0 (inner ℝ z y + c * max 0 (inner ℝ z x))
    have mem : F ∈ A := by
      rw [hA]
      apply Algebra.subset_adjoin
      refine ⟨by unfold F; fun_prop, {0, y, y + c • x}, fun z => ?_⟩
      unfold F
      rcases le_total (inner ℝ z y + c * max 0 (inner ℝ z x)) 0 with hz|hz
      · exact ⟨0, by simp, by rw [max_eq_left hz, inner_zero_right]⟩
      rw [max_eq_right hz]
      rcases le_total (inner ℝ z x) 0 with hh|hh
      · exact ⟨y, by simp, by rw [max_eq_left hh, mul_zero, add_zero]⟩
      exact ⟨y + c • x, by simp, by rw [max_eq_right hh, inner_add_right, inner_smul_right]⟩
    have eq : s x * (s (y + c • x) - s y) = (s x - s (-x)) * (⟨F,mem⟩ - s y) := by
      apply Subtype.ext
      funext z
      change (s x).val z * ((s _).val z - (s y).val z) =
        ((s x).val z - (s (-x)).val z) * (F z - (s y).val z)
      simp only [hs, inner_add_right, inner_smul_right, inner_neg_right, F]
      rcases le_total (inner ℝ z x) 0 with hz|hz
      · simp [max_eq_left hz]
      · simp [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
    rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, eq, map_mul, neg, zero_mul]

end FrameVolume
open FrameVolume Matrix Module H3Frames

private theorem frameLaw : FrameLawStmt := by
  intro n A hA R _ _ φ _ ker s hs h ι _ _ v hv U hu
  obtain ⟨scale, shear⟩ := rules A hA φ ker s hs
  let e : ι ≃ Fin (finrank ℝ U) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← hu, finrank_span_eq_card hv])
  let b := (stdOrthonormalBasis ℝ U).reindex e.symm
  let w (i : ι) : U := ⟨v i, by rw [← hu]; exact Submodule.subset_span (Set.mem_range_self i)⟩
  let M : Matrix ι ι ℝ := Matrix.of fun i j => b.repr (w j) i
  have gram : Matrix.gram ℝ v = Mᵀ * M := by
    ext i j
    change inner ℝ (w i) (w j) = _
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, b.repr_apply_apply]
    exact (b.sum_inner_mul_inner (w i) (w j)).symm.trans (Finset.sum_congr rfl fun k _ =>
      congrArg (· * inner ℝ (b k) (w j)) (real_inner_comm (b k) (w i)))
  have det : Real.sqrt (Matrix.gram ℝ v).det = |M.det| := by
    rw [gram, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  let g (x : U) := h x.val
  have a : ∀ c : ℝ, ∀ x, g (c • x) = |c| • g x := fun c x => scale c x.val
  have t : ∀ x y, ∀ c : ℝ, g x * g (y + c • x) = g x * g y :=
    fun x y c => shear x.val y.val c
  have z := volume g a t M b
  have ex (j : ι) : (∑ i, M i j • b i) = w j := b.sum_repr _
  simp_rw [ex] at z
  rw [det, ← Equiv.prod_comp e]
  simpa only [g, b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, w] using z

end H3Frames
end Mod_H3Frames

section Mod_H3Reference
/- Local copy of the upstream R1.H2 proof, solely for verification in isolation.
Source https://github.com/lefttosolve2/open-math-agents/pull/410986
Based on blob 686cde22078b4871a75a5550d65691766c87526f. The statement and E are
included locally instead of importing the upstream problem, and solution is renamed. -/

namespace H3Reference
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private def VolumeTestsStmt : Prop :=
  ∀ (n : ℕ) (A : Subalgebra ℝ (E n → ℝ)),
    A = Algebra.adjoin ℝ {f : E n → ℝ | Continuous f ∧
      ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w} →
    ∀ (R : Type) [CommRing R] [Algebra ℝ R] (φ : A →ₐ[ℝ] R),
    Function.Surjective φ →
    (∀ f : A, φ f = 0 ↔ f ∈ Ideal.span {g : A | ∃ w : E n, ∀ z, g.val z = inner ℝ z w}) →
    ∀ (s : E n → A), (∀ v z, (s v).val z = max 0 (inner ℝ z v)) →
    let h := φ ∘ s
    ∀ U : Submodule ℝ (E n), ∃ D : R →ₗ[ℝ] ℝ,
      D (∏ j, h (stdOrthonormalBasis ℝ U j : E n)) = 1 ∧
      ∀ v : E n, v ∉ U → ∀ y, D (h v * y) = 0

-- Step injective-lefschetz-polytope-intersection-algebras.R1.H2
-- Credit: @PythonProgrammer77

open Finset Set MeasureTheory
open scoped Classical BigOperators Pointwise

namespace LefschetzH2Proof

private abbrev E (n : ℕ) := H3Reference.E n

/- ### Part 1: Piecewise-linear functions and the graded algebra `PLAlg` -/

private abbrev PLGen (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : Set (W → ℝ) :=
  { f | Continuous f ∧ ∃ t : Finset W, ∀ z, ∃ w ∈ t, f z = inner ℝ z w }

private abbrev PLAlg (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : Subalgebra ℝ (W → ℝ) :=
  Algebra.adjoin ℝ (PLGen W)

section Part1
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma plAlg_sum_val {ι : Type*} (s : Finset ι) (F : ι → PLAlg W) (z : W) :
    (∑ i ∈ s, F i).val z = ∑ i ∈ s, (F i).val z := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

lemma isPreconnected_finite_subsingleton {S : Set ℝ} (hpre : IsPreconnected S) (hfin : S.Finite) :
    S.Subsingleton := by
  intro a ha b hb
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this hb ha (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hne))
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have hdiff : (Set.Ioo a b \ S).Nonempty := (hinf.sdiff hfin).nonempty
  obtain ⟨m, hmIoo, hmS⟩ := hdiff
  have hsub : S ⊆ Set.Iio m ∪ Set.Ioi m := fun x hx => by
    rcases lt_trichotomy x m with h | rfl | h
    · exact Or.inl h
    · exact absurd hx hmS
    · exact Or.inr h
  obtain ⟨x, _, h1, h2⟩ := hpre (Set.Iio m) (Set.Ioi m) isOpen_Iio isOpen_Ioi hsub
    ⟨a, ha, hmIoo.1⟩ ⟨b, hb, hmIoo.2⟩
  exact lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2)

lemma plGen_homog {f : W → ℝ} (hf : f ∈ PLGen W) :
    ∀ c : ℝ, 0 ≤ c → ∀ z : W, f (c • z) = c * f z := by
  obtain ⟨hcont, t, ht⟩ := hf
  intro c hc z
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · obtain ⟨w, _, hw⟩ := ht 0
    simp [hw]
  · let g : ℝ → ℝ := fun s => f (s • z) / s
    have hg_cont : ContinuousOn g (Set.Ioi 0) := by
      have h1 : Continuous (fun s : ℝ => f (s • z)) :=
        hcont.comp (continuous_id.smul continuous_const)
      exact h1.continuousOn.div continuousOn_id (fun s hs => ne_of_gt hs)
    have hg_mem : ∀ s ∈ Set.Ioi (0 : ℝ), g s ∈ (t.image (fun w => inner ℝ z w) : Set ℝ) := by
      intro s hs
      obtain ⟨w, hwt, hw⟩ := ht (s • z)
      have hs0 : s ≠ 0 := ne_of_gt hs
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hwt, ?_⟩)
      dsimp only [g]
      rw [hw, real_inner_smul_left, mul_div_cancel_left₀ _ hs0]
    have hpre : IsPreconnected (g '' Set.Ioi (0 : ℝ)) :=
      isPreconnected_Ioi.image g hg_cont
    have hfin : (g '' Set.Ioi (0 : ℝ)).Finite :=
      (t.image (fun w => inner ℝ z w)).finite_toSet.subset (by
        rintro _ ⟨s, hs, rfl⟩; exact hg_mem s hs)
    have hsub : (g '' Set.Ioi (0 : ℝ)).Subsingleton :=
      isPreconnected_finite_subsingleton hpre hfin
    have heq : g c = g 1 := hsub ⟨c, hcpos, rfl⟩ ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
    dsimp only [g] at heq
    rw [one_smul, div_one] at heq
    rw [mul_comm]
    exact (div_eq_iff (ne_of_gt hcpos)).mp heq

private def Homog (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (d : ℕ) :
    Submodule ℝ (PLAlg W) where
  carrier := { f | ∀ c : ℝ, 0 ≤ c → ∀ z : W, f.val (c • z) = c ^ d * f.val z }
  add_mem' {a b} ha hb c hc z := by
    change a.val (c • z) + b.val (c • z) = c ^ d * (a.val z + b.val z)
    rw [ha c hc z, hb c hc z]; ring
  zero_mem' c _ z := by change (0 : ℝ) = c ^ d * 0; ring
  smul_mem' r {a} ha c hc z := by
    change r * a.val (c • z) = c ^ d * (r * a.val z)
    rw [ha c hc z]; ring

lemma one_mem_homog0 : (1 : PLAlg W) ∈ Homog W 0 := by
  intro c _ z; change (1 : ℝ) = c ^ 0 * 1; simp

lemma algebraMap_mem_homog0 (r : ℝ) : algebraMap ℝ (PLAlg W) r ∈ Homog W 0 := by
  intro c _ z; change r = c ^ 0 * r; simp

lemma gen_mem_homog1 {f : W → ℝ} (hf : f ∈ PLGen W) :
    (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) ∈ Homog W 1 := by
  intro c hc z; simpa using plGen_homog hf c hc z

lemma mul_mem_homog {d₁ d₂ : ℕ} {a b : PLAlg W}
    (ha : a ∈ Homog W d₁) (hb : b ∈ Homog W d₂) :
    a * b ∈ Homog W (d₁ + d₂) := by
  intro c hc z
  change a.val (c • z) * b.val (c • z) = c ^ (d₁ + d₂) * (a.val z * b.val z)
  rw [ha c hc z, hb c hc z, pow_add]; ring

lemma pow_mem_homog {d m : ℕ} {a : PLAlg W} (ha : a ∈ Homog W d) :
    a ^ m ∈ Homog W (d * m) := by
  induction m with
  | zero => simpa using one_mem_homog0
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem_homog ih ha

lemma plAlg_decomp (f : PLAlg W) :
    ∃ s : Finset ℕ, ∃ g : ℕ → PLAlg W, (∀ d ∈ s, g d ∈ Homog W d) ∧ f = ∑ d ∈ s, g d := by
  rcases f with ⟨f, hf⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨{1}, fun _ => ⟨x, Algebra.subset_adjoin hx⟩,
      fun d hd => by rw [mem_singleton.mp hd]; exact gen_mem_homog1 hx, by simp⟩
  | algebraMap r =>
    exact ⟨{0}, fun _ => algebraMap ℝ (PLAlg W) r,
      fun d hd => by rw [mem_singleton.mp hd]; exact algebraMap_mem_homog0 r, by simp⟩
  | add x y hx' hy' ihx ihy =>
    obtain ⟨s₁, g₁, hg₁, hx⟩ := ihx
    obtain ⟨s₂, g₂, hg₂, hy⟩ := ihy
    refine ⟨s₁ ∪ s₂, fun d => (if d ∈ s₁ then g₁ d else 0) + (if d ∈ s₂ then g₂ d else 0), ?_, ?_⟩
    · intro d _
      refine Submodule.add_mem _ ?_ ?_
      · split_ifs with h
        · exact hg₁ d h
        · exact Submodule.zero_mem _
      · split_ifs with h
        · exact hg₂ d h
        · exact Submodule.zero_mem _
    · change (⟨x, hx'⟩ : PLAlg W) + ⟨y, hy'⟩ = _
      rw [hx, hy, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
  | mul x y hx' hy' ihx ihy =>
    obtain ⟨s₁, g₁, hg₁, hx⟩ := ihx
    obtain ⟨s₂, g₂, hg₂, hy⟩ := ihy
    let s := s₁.image₂ (· + ·) s₂
    let g : ℕ → PLAlg W := fun d =>
      ∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = d), g₁ p.1 * g₂ p.2
    refine ⟨s, g, ?_, ?_⟩
    · intro d _
      refine Submodule.sum_mem _ fun p hp => ?_
      obtain ⟨hp12, hsum⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
      rw [← hsum]
      exact mul_mem_homog (hg₁ p.1 hp1) (hg₂ p.2 hp2)
    · change (⟨x, hx'⟩ : PLAlg W) * ⟨y, hy'⟩ = _
      rw [hx, hy, Finset.sum_mul_sum]
      rw [← Finset.sum_product']
      symm
      refine (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (fun p hp => by
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp
          exact Finset.mem_image₂.mpr ⟨p.1, hp1, p.2, hp2, rfl⟩)
        (fun p => g₁ p.1 * g₂ p.2))

lemma homog_sum_eq_zero {s : Finset ℕ} {g : ℕ → PLAlg W}
    (hg : ∀ d ∈ s, g d ∈ Homog W d) (h0 : ∑ d ∈ s, g d = 0) :
    ∀ d ∈ s, g d = 0 := by
  intro d hd
  apply Subtype.ext
  funext z
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C ((g k).val z) * Polynomial.X ^ k
  have hP0 : ∀ c ∈ Set.Ioi (0 : ℝ), P.eval c = 0 := by
    intro c hc
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hval : (∑ k ∈ s, g k).val (c • z) = 0 := by rw [h0]; rfl
    rw [plAlg_sum_val] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hg k hk c hc.le z, mul_comm]
  have hPeq : P = 0 := by
    by_contra hne
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have hsub : Set.Ioi (0 : ℝ) ⊆ (P.roots.toFinset : Set ℝ) := by
      intro c hc
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr (hP0 c hc)))
    exact hinf (P.roots.toFinset.finite_toSet.subset hsub)
  have hcoeff : P.coeff d = (g d).val z := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd; simp [Ne.symm hkd]
    · intro h; exact absurd hd h
  rw [hPeq, Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm

lemma plAlg_homog_unique (f : PLAlg W) :
    ∃! g : ℕ → PLAlg W, (∀ d, g d ∈ Homog W d) ∧ (∃ s : Finset ℕ, (∀ d, d ∉ s → g d = 0) ∧ f = ∑ d ∈ s, g d) := by
  obtain ⟨s, g, hg, hf⟩ := plAlg_decomp f
  refine ⟨fun d => if d ∈ s then g d else 0, ?_, ?_⟩
  · refine ⟨fun d => by dsimp only; split_ifs with h; exact hg d h; exact Submodule.zero_mem _,
      ⟨s, fun d hd => by simp [hd], ?_⟩⟩
    rw [hf]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  · rintro g' ⟨hg', s', hs', hf'⟩
    funext d
    let U := s ∪ s' ∪ {d}
    have hsum0 : ∑ k ∈ U, ((if k ∈ s then g k else 0) - g' k) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ k ∈ U, (if k ∈ s then g k else 0) = f := by
        rw [hf]
        have hs0 : ∑ k ∈ s, g k = ∑ k ∈ s, (if k ∈ s then g k else 0) :=
          Finset.sum_congr rfl fun k hk => by simp [hk]
        rw [hs0]
        symm
        exact Finset.sum_subset (fun k hk => Finset.mem_union_left _ (Finset.mem_union_left _ hk))
          (fun k _ hk => by simp [hk])
      have h2 : ∑ k ∈ U, g' k = f := by
        rw [hf']
        symm
        exact Finset.sum_subset (fun k hk => Finset.mem_union_left _ (Finset.mem_union_right _ hk))
          (fun k _ hk => hs' k hk)
      rw [h1, h2, sub_self]
    have hmem : ∀ k ∈ U, (if k ∈ s then g k else 0) - g' k ∈ Homog W k := fun k _ =>
      Submodule.sub_mem _ (by split_ifs with h; exact hg k h; exact Submodule.zero_mem _) (hg' k)
    have h0 := homog_sum_eq_zero hmem hsum0 d (mem_union_right _ (mem_singleton_self d))
    exact (sub_eq_zero.mp h0).symm

private noncomputable def projDegFun (d : ℕ) (f : PLAlg W) : PLAlg W :=
  (plAlg_homog_unique f).choose d

lemma projDeg_spec (f : PLAlg W) :
    (∀ d, projDegFun d f ∈ Homog W d) ∧
    ∃ s : Finset ℕ, (∀ d, d ∉ s → projDegFun d f = 0) ∧ f = ∑ d ∈ s, projDegFun d f :=
  (plAlg_homog_unique f).choose_spec.1

lemma projDeg_eq_of_decomp {f : PLAlg W} {g : ℕ → PLAlg W}
    (hg : ∀ d, g d ∈ Homog W d) {s : Finset ℕ} (hs : ∀ d, d ∉ s → g d = 0)
    (hf : f = ∑ d ∈ s, g d) (d : ℕ) : projDegFun d f = g d :=
  congrFun ((plAlg_homog_unique f).choose_spec.2 g ⟨hg, s, hs, hf⟩).symm d

lemma projDeg_of_homog {d : ℕ} {f : PLAlg W} (hf : f ∈ Homog W d) (k : ℕ) :
    projDegFun k f = if k = d then f else 0 := by
  have := projDeg_eq_of_decomp (f := f) (g := fun k => if k = d then f else 0)
    (fun k => by split_ifs with h; subst h; exact hf; exact Submodule.zero_mem _)
    (s := {d}) (fun k hk => by simp [mem_singleton.not.mp hk]) (by simp) k
  exact this

private noncomputable def projDeg (d : ℕ) : PLAlg W →ₗ[ℝ] PLAlg W where
  toFun := projDegFun d
  map_add' f₁ f₂ := by
    obtain ⟨h1, s₁, hs₁, hf₁⟩ := projDeg_spec f₁
    obtain ⟨h2, s₂, hs₂, hf₂⟩ := projDeg_spec f₂
    refine projDeg_eq_of_decomp (g := fun k => projDegFun k f₁ + projDegFun k f₂)
      (fun k => Submodule.add_mem _ (h1 k) (h2 k)) (s := s₁ ∪ s₂)
      (fun k hk => by
        simp only [Finset.mem_union, not_or] at hk
        rw [hs₁ k hk.1, hs₂ k hk.2, add_zero])
      ?_ d
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k ∈ s₁ ∪ s₂, projDegFun k f₁ = f₁ := by
      have hsub : ∑ k ∈ s₁, projDegFun k f₁ = ∑ k ∈ s₁ ∪ s₂, projDegFun k f₁ :=
        Finset.sum_subset Finset.subset_union_left (fun k _ hk => hs₁ k hk)
      rw [← hsub, ← hf₁]
    have e2 : ∑ k ∈ s₁ ∪ s₂, projDegFun k f₂ = f₂ := by
      have hsub : ∑ k ∈ s₂, projDegFun k f₂ = ∑ k ∈ s₁ ∪ s₂, projDegFun k f₂ :=
        Finset.sum_subset Finset.subset_union_right (fun k _ hk => hs₂ k hk)
      rw [← hsub, ← hf₂]
    rw [e1, e2]
  map_smul' r f := by
    obtain ⟨h1, s, hs, hf⟩ := projDeg_spec f
    refine projDeg_eq_of_decomp (g := fun k => r • projDegFun k f)
      (fun k => Submodule.smul_mem _ r (h1 k)) (s := s)
      (fun k hk => by rw [hs k hk, smul_zero])
      ?_ d
    rw [← Finset.smul_sum, ← hf]

lemma projDeg_mul_homog1 {g f : PLAlg W} (hg : g ∈ Homog W 1) (d : ℕ) :
    projDeg (d + 1) (g * f) = g * projDeg d f := by
  obtain ⟨h1, s, hs, hf⟩ := projDeg_spec f
  let h : ℕ → PLAlg W := fun k => if k = 0 then 0 else g * projDegFun (k - 1) f
  have hmem : ∀ k, h k ∈ Homog W k := by
    intro k
    cases k with
    | zero => exact Submodule.zero_mem _
    | succ k =>
      simp only [h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [show k + 1 = 1 + k by omega]
      exact mul_mem_homog hg (h1 k)
  have hsupp : ∀ k, k ∉ s.image (· + 1) → h k = 0 := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simp only [h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hk' : k ∉ s := fun hks => hk (mem_image.mpr ⟨k, hks, rfl⟩)
      rw [hs k hk', mul_zero]
  have hsum : g * f = ∑ k ∈ s.image (· + 1), h k := by
    rw [hf, Finset.mul_sum, Finset.sum_image (fun _ _ _ _ he => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [h]
  have := projDeg_eq_of_decomp hmem hsupp hsum (d + 1)
  simpa [projDeg, h] using this

lemma projDeg_zero_mul_homog1 {g f : PLAlg W} (hg : g ∈ Homog W 1) :
    projDeg 0 (g * f) = 0 := by
  obtain ⟨h1, s, hs, hf⟩ := projDeg_spec f
  let h : ℕ → PLAlg W := fun k => if k = 0 then 0 else g * projDegFun (k - 1) f
  have hmem : ∀ k, h k ∈ Homog W k := by
    intro k
    cases k with
    | zero => exact Submodule.zero_mem _
    | succ k =>
      simp only [h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [show k + 1 = 1 + k by omega]
      exact mul_mem_homog hg (h1 k)
  have hsupp : ∀ k, k ∉ s.image (· + 1) → h k = 0 := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simp only [h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hk' : k ∉ s := fun hks => hk (mem_image.mpr ⟨k, hks, rfl⟩)
      rw [hs k hk', mul_zero]
  have hsum : g * f = ∑ k ∈ s.image (· + 1), h k := by
    rw [hf, Finset.mul_sum, Finset.sum_image (fun _ _ _ _ he => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [h]
  exact projDeg_eq_of_decomp hmem hsupp hsum 0

/- ### Part 2: Directional leading-term algebra hom `L_w` and directional derivative `derivDir` -/

lemma plGen_local_active {f : W → ℝ} (hf : f ∈ PLGen W) (w : W) :
    ∃ t_act : Finset W, (∀ a ∈ t_act, inner ℝ w a = f w) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ v : W, ‖v‖ < r → ∃ a ∈ t_act, f (w + v) = f w + inner ℝ v a := by
  obtain ⟨hcont, t, ht⟩ := hf
  let t_act := t.filter (fun a => inner ℝ w a = f w)
  let t_bad := t.filter (fun a => inner ℝ w a ≠ f w)
  refine ⟨t_act, fun a ha => (mem_filter.mp ha).2, ?_⟩
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ t_bad, 2 * ε ≤ |inner ℝ w a - f w| := by
    by_cases hne : t_bad.Nonempty
    · let m := t_bad.inf' hne (fun a => |inner ℝ w a - f w|)
      have hm : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro a ha
        exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp ha).2)
      refine ⟨m / 2, by linarith, fun a ha => ?_⟩
      have := Finset.inf'_le (f := fun a => |inner ℝ w a - f w|) ha
      linarith
    · exact ⟨1, zero_lt_one, fun a ha => absurd ⟨a, ha⟩ hne⟩
  obtain ⟨ε, hε, hbad⟩ := hgap
  have hfc := Metric.continuousAt_iff.mp (hcont.continuousAt (x := w)) ε hε
  obtain ⟨r₁, hr₁, hfr₁⟩ := hfc
  let M : ℝ := (∑ a ∈ t, ‖a‖) + 1
  have hM : 0 < M := by
    have : (0 : ℝ) ≤ ∑ a ∈ t, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
    linarith
  let r := min r₁ (ε / M)
  have hr : 0 < r := lt_min hr₁ (div_pos hε hM)
  refine ⟨r, hr, fun v hv => ?_⟩
  obtain ⟨a, hat, ha_eq⟩ := ht (w + v)
  have hv1 : ‖v‖ < r₁ := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : ‖v‖ < ε / M := lt_of_lt_of_le hv (min_le_right _ _)
  have hfv : |f (w + v) - f w| < ε := by
    have := hfr₁ (show dist (w + v) w < r₁ by simpa [dist_eq_norm] using hv1)
    simpa [Real.dist_eq] using this
  have hna : ‖a‖ < M := by
    have : ‖a‖ ≤ ∑ b ∈ t, ‖b‖ := Finset.single_le_sum (fun b _ => norm_nonneg b) hat
    linarith
  have hiv : |inner ℝ v a| < ε := by
    calc |inner ℝ v a| ≤ ‖v‖ * ‖a‖ := abs_real_inner_le_norm v a
      _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left hna.le (norm_nonneg v)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hv2 hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  have ha_act : a ∈ t_act := by
    by_contra hnot
    have hba : a ∈ t_bad := mem_filter.mpr ⟨hat, fun heq => hnot (mem_filter.mpr ⟨hat, heq⟩)⟩
    have hge := hbad a hba
    have heq2 : inner ℝ w a - f w = (f (w + v) - f w) - inner ℝ v a := by
      rw [ha_eq, inner_add_left]; ring
    rw [heq2] at hge
    have htri : |(f (w + v) - f w) - inner ℝ v a| ≤ |f (w + v) - f w| + |inner ℝ v a| :=
      abs_sub _ _
    linarith
  refine ⟨a, ha_act, ?_⟩
  rw [ha_eq, inner_add_left, (mem_filter.mp ha_act).2]

lemma plGen_dir_exists {f : W → ℝ} (hf : f ∈ PLGen W) (w : W) :
    ∃ g : W → ℝ, g ∈ PLGen W ∧
      (∀ u : W, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, f (w + t • u) = f w + t * g u) ∧
      (∀ u : W, ∀ s : ℝ, g (u + s • w) = g u + s * f w) := by
  obtain ⟨t_act, hact, r, hr, hloc⟩ := plGen_local_active hf w
  have hconst : ∀ u : W, ∃ c : ℝ, (∃ a ∈ t_act, c = inner ℝ u a) ∧
      ∀ t : ℝ, 0 < t → t * ‖u‖ < r → f (w + t • u) = f w + t * c := by
    intro u
    by_cases hu : u = 0
    · subst hu
      obtain ⟨a, ha, _⟩ := hloc 0 (by simpa using hr)
      exact ⟨0, ⟨a, ha, by simp⟩, fun t _ _ => by simp⟩
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let R := r / ‖u‖
      have hR : 0 < R := div_pos hr hun
      let q : ℝ → ℝ := fun t => (f (w + t • u) - f w) / t
      have hq_cont : ContinuousOn q (Set.Ioo 0 R) := by
        have h1 : Continuous (fun t : ℝ => f (w + t • u) - f w) :=
          (hf.1.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
        exact h1.continuousOn.div continuousOn_id (fun t ht => ne_of_gt ht.1)
      have hq_mem : ∀ t ∈ Set.Ioo 0 R, q t ∈ (t_act.image (fun a => inner ℝ u a) : Set ℝ) := by
        intro t ht
        have htn : ‖t • u‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          exact (lt_div_iff₀ hun).mp ht.2
        obtain ⟨a, ha, heq⟩ := hloc (t • u) htn
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
        dsimp only [q]
        rw [heq, add_sub_cancel_left, real_inner_smul_left, mul_div_cancel_left₀ _ (ne_of_gt ht.1)]
      have hpre : IsPreconnected (q '' Set.Ioo 0 R) :=
        isPreconnected_Ioo.image q hq_cont
      have hfin : (q '' Set.Ioo 0 R).Finite :=
        (t_act.image (fun a => inner ℝ u a)).finite_toSet.subset (by
          rintro _ ⟨t, ht, rfl⟩; exact hq_mem t ht)
      have hsub : (q '' Set.Ioo 0 R).Subsingleton := isPreconnected_finite_subsingleton hpre hfin
      have ht0 : R / 2 ∈ Set.Ioo 0 R := ⟨by linarith, by linarith⟩
      obtain ⟨a₀, ha₀, heq₀⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hq_mem (R / 2) ht0))
      refine ⟨q (R / 2), ⟨a₀, ha₀, heq₀.symm⟩, fun t ht htr => ?_⟩
      have htI : t ∈ Set.Ioo 0 R := ⟨ht, (lt_div_iff₀ hun).mpr htr⟩
      have hqeq : q t = q (R / 2) := hsub ⟨t, htI, rfl⟩ ⟨R / 2, ht0, rfl⟩
      have hqeq' : (f (w + t • u) - f w) / t = q (R / 2) := hqeq
      have := (div_eq_iff (ne_of_gt ht)).mp hqeq'
      linarith
  choose g hg_mem hg_eq using hconst
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u₀
    let R := ‖u₀‖ + 1
    have hR : 0 < R := by linarith [norm_nonneg u₀]
    let t₀ := r / (2 * R)
    have ht₀ : 0 < t₀ := div_pos hr (by linarith)
    have hloc_eq : ∀ u ∈ Metric.ball u₀ 1, g u = (f (w + t₀ • u) - f w) / t₀ := by
      intro u hu
      have hun : ‖u‖ < R := by
        have h1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
        have h2 : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
          simpa using norm_add_le (u - u₀) u₀
        linarith
      have htr : t₀ * ‖u‖ < r := by
        calc t₀ * ‖u‖ < t₀ * R := mul_lt_mul_of_pos_left hun ht₀
          _ = r / 2 := by dsimp only [t₀]; field_simp
          _ < r := by linarith
      have heq := hg_eq u t₀ ht₀ htr
      rw [heq, add_sub_cancel_left, mul_div_cancel_left₀ _ ht₀.ne']
    have hcont_rhs : ContinuousAt (fun u => (f (w + t₀ • u) - f w) / t₀) u₀ :=
      (((hf.1.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
        continuous_const).div_const t₀).continuousAt
    exact hcont_rhs.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball u₀ 1, Metric.ball_mem_nhds u₀ zero_lt_one, fun u hu => (hloc_eq u hu).symm⟩)
  refine ⟨g, ⟨hg_cont, t_act, hg_mem⟩, ?_, ?_⟩
  · intro u
    refine ⟨r / (‖u‖ + 1), div_pos hr (by linarith [norm_nonneg u]), fun t ht => ?_⟩
    apply hg_eq u t ht.1
    have h1 : t * (‖u‖ + 1) < r := (lt_div_iff₀ (by linarith [norm_nonneg u])).mp ht.2
    nlinarith [ht.1]
  · intro u s
    have hpos_t : ∃ t : ℝ, 0 < t ∧ 0 < 1 + t * s ∧ t * ‖u + s • w‖ < r ∧
        (t / (1 + t * s)) * ‖u‖ < r := by
      let B := |s| + ‖u + s • w‖ + ‖u‖ + 1
      have hB : 0 < B := by positivity
      let t := min (1 / (2 * B)) (r / (2 * B))
      have ht : 0 < t := lt_min (div_pos one_pos (by linarith)) (div_pos hr (by linarith))
      have ht1 : t ≤ 1 / (2 * B) := min_le_left _ _
      have ht2 : t ≤ r / (2 * B) := min_le_right _ _
      have hts : |t * s| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos ht]
        calc t * |s| ≤ (1 / (2 * B)) * B :=
              mul_le_mul ht1 (by linarith [norm_nonneg (u + s • w), norm_nonneg u]) (abs_nonneg s) (by positivity)
          _ = 1 / 2 := by field_simp
      have h1ts : 1 / 2 ≤ 1 + t * s := by linarith [(abs_le.mp hts).1]
      refine ⟨t, ht, by linarith, ?_, ?_⟩
      · calc t * ‖u + s • w‖ ≤ (r / (2 * B)) * B :=
              mul_le_mul ht2 (by linarith [abs_nonneg s, norm_nonneg u]) (norm_nonneg _) (by positivity)
          _ = r / 2 := by field_simp
          _ < r := by linarith
      · calc (t / (1 + t * s)) * ‖u‖ ≤ (t / (1 / 2)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht.le (by norm_num) h1ts) (norm_nonneg u)
          _ = 2 * t * ‖u‖ := by ring
          _ ≤ 2 * (r / (2 * B)) * ‖u‖ := by
              have := mul_le_mul_of_nonneg_left ht2 (show (0 : ℝ) ≤ 2 by norm_num)
              exact mul_le_mul_of_nonneg_right this (norm_nonneg u)
          _ < 2 * (r / (2 * B)) * B := by
              have hpos : 0 < 2 * (r / (2 * B)) := by positivity
              exact mul_lt_mul_of_pos_left (by linarith [abs_nonneg s, norm_nonneg (u + s • w)]) hpos
          _ = r := by field_simp
    obtain ⟨t, ht, h1ts, htr1, htr2⟩ := hpos_t
    have h1 := hg_eq (u + s • w) t ht htr1
    have h2 := hg_eq u (t / (1 + t * s)) (div_pos ht h1ts) htr2
    have hrew : w + t • (u + s • w) = (1 + t * s) • (w + (t / (1 + t * s)) • u) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, one_smul]
      rw [mul_div_cancel₀ _ h1ts.ne']
      abel
    rw [hrew, plGen_homog hf (1 + t * s) h1ts.le, h2] at h1
    have hcalc : (1 + t * s) * (f w + t / (1 + t * s) * g u) = f w + t * (g u + s * f w) := by
      field_simp [h1ts.ne']
      ring
    rw [hcalc] at h1
    have hmul : t * (g u + s * f w) = t * g (u + s • w) := by linarith
    exact (mul_left_cancel₀ ht.ne' hmul).symm

/- ### Part 3: Convexity decomposition `f = suppFn S₁ - suppFn S₂` -/

lemma convexOn_Icc_of_piecewise_affine {h : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hcont : ContinuousOn h (Set.Icc α β))
    (B : Finset ℝ)
    (haff : ∀ u v : ℝ, α ≤ u → u < v → v ≤ β →
      (∀ b ∈ B, ¬ (u < b ∧ b < v)) →
      ∃ m c : ℝ, ∀ s ∈ Set.Icc u v, h s = m * s + c)
    (hjump : ∀ u ∈ B, α < u → u < β →
      ∀ m₁ c₁ m₂ c₂ δ : ℝ, 0 < δ →
        (∀ s ∈ Set.Icc (u - δ) u, h s = m₁ * s + c₁) →
        (∀ s ∈ Set.Icc u (u + δ), h s = m₂ * s + c₂) →
        m₁ ≤ m₂) :
    ConvexOn ℝ (Set.Icc α β) h := by
  -- Induct on the number of breakpoints strictly inside (α, β)
  suffices ∀ k : ℕ, ∀ α β : ℝ, α ≤ β →
      ContinuousOn h (Set.Icc α β) →
      (B.filter (fun b => α < b ∧ b < β)).card ≤ k →
      (∀ u v : ℝ, α ≤ u → u < v → v ≤ β →
        (∀ b ∈ B, ¬ (u < b ∧ b < v)) →
        ∃ m c : ℝ, ∀ s ∈ Set.Icc u v, h s = m * s + c) →
      (∀ u ∈ B, α < u → u < β →
        ∀ m₁ c₁ m₂ c₂ δ : ℝ, 0 < δ →
          (∀ s ∈ Set.Icc (u - δ) u, h s = m₁ * s + c₁) →
          (∀ s ∈ Set.Icc u (u + δ), h s = m₂ * s + c₂) →
          m₁ ≤ m₂) →
      ConvexOn ℝ (Set.Icc α β) h by
    exact this _ α β hαβ hcont le_rfl haff hjump
  intro k
  induction k with
  | zero =>
    intro α β hαβ _ hcard haff _
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · refine ⟨convex_Icc α α, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : x = α := le_antisymm hx.2 hx.1
      have hy' : y = α := le_antisymm hy.2 hy.1
      subst hx'; subst hy'
      simp only [smul_eq_mul]
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq; ring_nf; exact le_rfl
    · have hno : ∀ b ∈ B, ¬ (α < b ∧ b < β) := by
        intro b hb hbt
        have hmem : b ∈ B.filter (fun b => α < b ∧ b < β) := mem_filter.mpr ⟨hb, hbt⟩
        have := Finset.card_pos.mpr ⟨b, hmem⟩
        omega
      obtain ⟨m, c, hm⟩ := haff α β le_rfl hlt le_rfl hno
      refine ⟨convex_Icc α β, fun x hx y hy a b ha hb hab => ?_⟩
      have hz : a • x + b • y ∈ Set.Icc α β := convex_Icc α β hx hy ha hb hab
      rw [hm x hx, hm y hy, hm (a • x + b • y) hz]
      simp only [smul_eq_mul]
      have ha_eq : a = 1 - b := by linarith
      subst ha_eq; ring_nf; exact le_rfl
  | succ k ih =>
    intro α β hαβ hcont hcard haff hjump
    let S := B.filter (fun b => α < b ∧ b < β)
    by_cases hne : S.Nonempty
    · let u₀ := S.max' hne
      have hu₀_mem : u₀ ∈ S := Finset.max'_mem S hne
      have hu₀B : u₀ ∈ B := (mem_filter.mp hu₀_mem).1
      have hu₀_gt : α < u₀ := (mem_filter.mp hu₀_mem).2.1
      have hu₀_lt : u₀ < β := (mem_filter.mp hu₀_mem).2.2
      have hcard_left : (B.filter (fun b => α < b ∧ b < u₀)).card ≤ k := by
        have hss : B.filter (fun b => α < b ∧ b < u₀) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun b hb => ?_, fun heq => ?_⟩
          · obtain ⟨hbB, hb1, hb2⟩ := mem_filter.mp hb
            exact mem_filter.mpr ⟨hbB, hb1, hb2.trans hu₀_lt⟩
          · have : u₀ ∈ B.filter (fun b => α < b ∧ b < u₀) := heq ▸ hu₀_mem
            exact lt_irrefl u₀ (mem_filter.mp this).2.2
        have hlt := Finset.card_lt_card hss
        have hSc : S.card ≤ k + 1 := hcard
        omega
      have hconv_left : ConvexOn ℝ (Set.Icc α u₀) h :=
        ih α u₀ hu₀_gt.le (hcont.mono (Set.Icc_subset_Icc_right hu₀_lt.le)) hcard_left
          (fun u v hu huv hv hno => haff u v hu huv (hv.trans hu₀_lt.le) hno)
          (fun u hu h1 h2 => hjump u hu h1 (h2.trans hu₀_lt))
      -- On [u₀, β], no breakpoint strictly inside (u₀, β)
      have hno_right : ∀ b ∈ B, ¬ (u₀ < b ∧ b < β) := by
        intro b hb ⟨h1, h2⟩
        have hmem : b ∈ S := mem_filter.mpr ⟨hb, hu₀_gt.trans h1, h2⟩
        have := Finset.le_max' S b hmem
        linarith
      obtain ⟨mR, cR, hR⟩ := haff u₀ β hu₀_gt.le hu₀_lt le_rfl hno_right
      -- Just to the left of u₀, find a breakpoint-free interval [u₁, u₀]
      have hu₁_ex : ∃ u₁ : ℝ, α ≤ u₁ ∧ u₁ < u₀ ∧ ∀ b ∈ B, ¬ (u₁ < b ∧ b < u₀) := by
        let SL := B.filter (fun b => α < b ∧ b < u₀)
        by_cases hSL : SL.Nonempty
        · refine ⟨SL.max' hSL, (mem_filter.mp (Finset.max'_mem SL hSL)).2.1.le,
            (mem_filter.mp (Finset.max'_mem SL hSL)).2.2, ?_⟩
          intro b hb ⟨h1, h2⟩
          have hbSL : b ∈ SL := mem_filter.mpr ⟨hb, (mem_filter.mp (Finset.max'_mem SL hSL)).2.1.trans h1, h2⟩
          have := Finset.le_max' SL b hbSL
          linarith
        · refine ⟨α, le_rfl, hu₀_gt, fun b hb ⟨h1, h2⟩ => hSL ⟨b, mem_filter.mpr ⟨hb, h1, h2⟩⟩⟩
      obtain ⟨u₁, hu₁α, hu₁_lt, hno_mid⟩ := hu₁_ex
      obtain ⟨mL, cL, hL⟩ := haff u₁ u₀ hu₁α hu₁_lt hu₀_lt.le hno_mid
      -- Slope jump at u₀ gives mL ≤ mR
      let δ := min (u₀ - u₁) (β - u₀)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hmLR : mL ≤ mR := hjump u₀ hu₀B hu₀_gt hu₀_lt mL cL mR cR δ hδ
        (fun s hs => hL s ⟨by linarith [min_le_left (u₀ - u₁) (β - u₀), hs.1], hs.2⟩)
        (fun s hs => hR s ⟨hs.1, by linarith [min_le_right (u₀ - u₁) (β - u₀), hs.2]⟩)
      -- Supporting line at u₀: for all s ∈ [α, u₀], h s ≥ h u₀ + mL * (s - u₀) ≥ h u₀ + mR * (s - u₀)
      have hsupp_left : ∀ s ∈ Set.Icc α u₀, h u₀ + mR * (s - u₀) ≤ h s := by
        intro s hs
        have h1 : h u₀ + mL * (s - u₀) ≤ h s := by
          by_cases hsu : s = u₀
          · subst hsu; simp
          · have hs_lt : s < u₀ := lt_of_le_of_ne hs.2 hsu
            let s' := max u₁ ((s + u₀) / 2)
            have hs'_gt_s : s < s' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
            have hs'_lt_u₀ : s' < u₀ := max_lt hu₁_lt (by linarith)
            have hs'_ge_u₁ : u₁ ≤ s' := le_max_left _ _
            let a := (u₀ - s') / (u₀ - s)
            let b := (s' - s) / (u₀ - s)
            have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
            have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
            have hab : a + b = 1 := by dsimp only [a, b]; field_simp [show u₀ - s ≠ 0 by linarith]; ring
            have hcomb : a • s + b • u₀ = s' := by
              simp only [smul_eq_mul, a, b]
              field_simp [show u₀ - s ≠ 0 by linarith]; ring
            have hcv := hconv_left.2 hs ⟨hu₀_gt.le, le_rfl⟩ ha0 hb0 hab
            rw [hcomb] at hcv
            have hs'_eq : h s' = mL * s' + cL := hL s' ⟨hs'_ge_u₁, hs'_lt_u₀.le⟩
            have hu₀_eq : h u₀ = mL * u₀ + cL := hL u₀ ⟨hu₁_lt.le, le_rfl⟩
            simp only [smul_eq_mul] at hcv
            rw [hs'_eq, hu₀_eq] at hcv
            have hpos : 0 < u₀ - s := by linarith
            have hmul := mul_le_mul_of_nonneg_right hcv hpos.le
            have hsimp1 : (mL * s' + cL) * (u₀ - s) = (mL * u₀ + cL) * (u₀ - s) - mL * (u₀ - s') * (u₀ - s) := by ring
            have hsimp2 : (a * h s + b * (mL * u₀ + cL)) * (u₀ - s) = (u₀ - s') * h s + (s' - s) * (mL * u₀ + cL) := by
              dsimp only [a, b]; field_simp [hpos.ne']
            rw [hsimp1, hsimp2] at hmul
            have hfinal : (u₀ - s') * (mL * u₀ + cL + mL * (s - u₀)) ≤ (u₀ - s') * h s := by nlinarith
            have := le_of_mul_le_mul_left hfinal (show 0 < u₀ - s' by linarith)
            linarith
        have h2 : mR * (s - u₀) ≤ mL * (s - u₀) := by nlinarith [hs.2]
        linarith
      have hR_form : ∀ s ∈ Set.Icc u₀ β, h s = h u₀ + mR * (s - u₀) := by
        intro s hs
        have h1 := hR s hs
        have h2 := hR u₀ ⟨le_rfl, hu₀_lt.le⟩
        linarith
      -- Now glue [α, u₀] and [u₀, β]
      refine ⟨convex_Icc α β, fun x hx y hy a b ha hb hab => ?_⟩
      -- WLOG x ≤ y by symmetry
      suffices hordered : ∀ x ∈ Set.Icc α β, ∀ y ∈ Set.Icc α β, x ≤ y →
          ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → h (a * x + b * y) ≤ a * h x + b * h y by
        simp only [smul_eq_mul]
        rcases le_total x y with hxy | hyx
        · exact hordered x hx y hy hxy a b ha hb hab
        · rw [add_comm (a * x), add_comm (a * h x)]
          exact hordered y hy x hx hyx b a hb ha (by linarith)
      clear x y hx hy a b ha hb hab
      intro x hx y hy hxy a b ha hb hab
      by_cases hyu : y ≤ u₀
      · exact hconv_left.2 ⟨hx.1, hxy.trans hyu⟩ ⟨hy.1, hyu⟩ ha hb hab
      · push Not at hyu
        by_cases hxu : u₀ ≤ x
        · have hz : a * x + b * y ∈ Set.Icc u₀ β :=
            convex_Icc u₀ β ⟨hxu, hx.2⟩ ⟨hyu.le, hy.2⟩ ha hb hab
          rw [hR_form x ⟨hxu, hx.2⟩, hR_form y ⟨hyu.le, hy.2⟩, hR_form _ hz]
          have ha_eq : a = 1 - b := by linarith
          subst ha_eq; ring_nf; exact le_rfl
        · push Not at hxu
          -- x < u₀ < y
          have hsec_u₀ : h u₀ ≤ ((y - u₀) / (y - x)) * h x + ((u₀ - x) / (y - x)) * h y := by
            have h1 := hsupp_left x ⟨hx.1, hxu.le⟩
            have h2 := hR_form y ⟨hyu.le, hy.2⟩
            have hpos : 0 < y - x := by linarith
            rw [← mul_le_mul_iff_of_pos_right hpos]
            have hrhs : (((y - u₀) / (y - x)) * h x + ((u₀ - x) / (y - x)) * h y) * (y - x) =
                (y - u₀) * h x + (u₀ - x) * h y := by field_simp [hpos.ne']
            rw [hrhs]
            nlinarith
          let z := a * x + b * y
          rcases le_total z u₀ with hzu | huz
          · -- z ∈ [x, u₀]
            have hpos : 0 < u₀ - x := by linarith
            let a' := (u₀ - z) / (u₀ - x)
            let b' := (z - x) / (u₀ - x)
            have ha' : 0 ≤ a' := div_nonneg (by linarith) hpos.le
            have hb' : 0 ≤ b' := div_nonneg (by
              dsimp only [z]
              have ha_eq : a = 1 - b := by linarith
              rw [ha_eq]
              nlinarith) hpos.le
            have hab' : a' + b' = 1 := by dsimp only [a', b']; field_simp [hpos.ne']; ring
            have hz_eq : a' * x + b' * u₀ = z := by dsimp only [a', b']; field_simp [hpos.ne']; ring
            have h1 := hconv_left.2 ⟨hx.1, hxu.le⟩ ⟨hu₀_gt.le, le_rfl⟩ ha' hb' hab'
            simp only [smul_eq_mul] at h1
            rw [hz_eq] at h1
            have h2 := mul_le_mul_of_nonneg_left hsec_u₀ hb'
            have hcomb : a' * h x + b' * (((y - u₀) / (y - x)) * h x + ((u₀ - x) / (y - x)) * h y) =
                a * h x + b * h y := by
              have hyx : y - x ≠ 0 := by linarith
              have ha_eq : a = 1 - b := by linarith
              dsimp only [a', b', z]
              rw [ha_eq]
              field_simp [hpos.ne', hyx]
              ring
            linarith
          · -- z ∈ [u₀, y]
            have hpos : 0 < y - u₀ := by linarith
            let a' := (y - z) / (y - u₀)
            let b' := (z - u₀) / (y - u₀)
            have ha' : 0 ≤ a' := div_nonneg (by
              dsimp only [z]
              have ha_eq : a = 1 - b := by linarith
              rw [ha_eq]
              nlinarith) hpos.le
            have hb' : 0 ≤ b' := div_nonneg (by linarith) hpos.le
            have hz_mem : z ∈ Set.Icc u₀ β := ⟨huz, by
              dsimp only [z]
              have ha_eq : a = 1 - b := by linarith
              rw [ha_eq]
              nlinarith [hx.2, hy.2]⟩
            have h1 : h z = a' * h u₀ + b' * h y := by
              rw [hR_form z hz_mem, hR_form y ⟨hyu.le, hy.2⟩]
              dsimp only [a', b']
              field_simp [hpos.ne']
              ring
            have h2 := mul_le_mul_of_nonneg_left hsec_u₀ ha'
            have hcomb : a' * (((y - u₀) / (y - x)) * h x + ((u₀ - x) / (y - x)) * h y) + b' * h y =
                a * h x + b * h y := by
              have hyx : y - x ≠ 0 := by linarith
              have ha_eq : a = 1 - b := by linarith
              dsimp only [a', b', z]
              rw [ha_eq]
              field_simp [hpos.ne', hyx]
              ring
            linarith
    · -- S is empty, use k = 0 logic directly!
      have hcard0 : (B.filter (fun b => α < b ∧ b < β)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact ih α β hαβ hcont (by omega) haff hjump

/- ### Part 2b: `Lw`, `derivDir`, and `restrictAlg` -/

lemma poly_eq_of_eq_on_Ioo {P Q : Polynomial ℝ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ t ∈ Set.Ioo (0 : ℝ) δ, P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ ((P - Q).roots.toFinset : Set ℝ) := by
    intro t ht
    refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr ?_))
    simp [Polynomial.eval_sub, heq t ht]
  exact hinf ((P - Q).roots.toFinset.finite_toSet.subset hsub)

lemma poly_eq_of_eq_on_univ {P Q : Polynomial ℝ} (heq : ∀ s : ℝ, P.eval s = Q.eval s) : P = Q :=
  poly_eq_of_eq_on_Ioo zero_lt_one (fun s _ => heq s)

lemma coeff_mul_top {P Q : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d₁, d₂)]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : d₁ < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1), zero_mul]
    · have h2 : d₂ < p.2 := by
        by_contra h2
        push Not at h1 h2
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
  · intro h
    exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (d₁, d₂))).mpr rfl) h

lemma poly_natDegree_sum_le {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℝ) (d : ℕ)
    (hP : ∀ i ∈ s, (P i).natDegree ≤ d) : (∑ i ∈ s, P i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hP a (Finset.mem_insert_self a s))
        (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)))

lemma projDeg_mul_eq_sum (h₁ h₂ : PLAlg W) (d : ℕ) :
    projDeg d (h₁ * h₂) = ∑ i ∈ range (d + 1), projDeg i h₁ * projDeg (d - i) h₂ := by
  obtain ⟨h1, s₁, hs₁, hf₁⟩ := projDeg_spec h₁
  obtain ⟨h2, s₂, hs₂, hf₂⟩ := projDeg_spec h₂
  let g : ℕ → PLAlg W := fun k => ∑ i ∈ range (k + 1), projDegFun i h₁ * projDegFun (k - i) h₂
  have hg_mem : ∀ k, g k ∈ Homog W k := fun k =>
    Submodule.sum_mem _ fun i hi => by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      convert mul_mem_homog (h1 i) (h2 (k - i)) using 2
      omega
  let S := s₁.image₂ (· + ·) s₂
  have hg_supp : ∀ k, k ∉ S → g k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hi1 : i ∈ s₁
    · have hi2 : k - i ∉ s₂ := fun hmem =>
        hk (Finset.mem_image₂.mpr ⟨i, hi1, k - i, hmem, by omega⟩)
      rw [hs₂ (k - i) hi2, mul_zero]
    · rw [hs₁ i hi1, zero_mul]
  have hsum : h₁ * h₂ = ∑ k ∈ S, g k := by
    rw [hf₁, hf₂, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s₁ ×ˢ s₂) (t := S)
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        exact Finset.mem_image₂.mpr ⟨p.1, hp1, p.2, hp2, rfl⟩)
      (fun p => projDegFun p.1 h₁ * projDegFun p.2 h₂)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1eq : (∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = k),
        projDegFun p.1 h₁ * projDegFun p.2 h₂) =
        ∑ i ∈ (range (k + 1)).filter (fun i => i ∈ s₁ ∧ k - i ∈ s₂),
          projDegFun i h₁ * projDegFun (k - i) h₂ := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp12, hadd⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp1, ?_⟩
        rwa [show k - p.1 = p.2 by omega]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1a := (mem_filter.mp hp₁).2
        have h2a := (mem_filter.mp hp₂).2
        dsimp only at heq
        ext
        · exact heq
        · omega
      · intro i hi
        obtain ⟨hir, hi1, hi2⟩ := mem_filter.mp hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hir)
        exact ⟨(i, k - i), mem_filter.mpr ⟨mem_product.mpr ⟨hi1, hi2⟩, by omega⟩, rfl⟩
      · intro p hp
        have hadd := (mem_filter.mp hp).2
        rw [show k - p.1 = p.2 by omega]
    rw [h1eq]
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro i hi hnot
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hi1 : i ∈ s₁
    · have hi2 : k - i ∉ s₂ := fun hmem => hnot (mem_filter.mpr ⟨hi, hi1, hmem⟩)
      rw [hs₂ (k - i) hi2, mul_zero]
    · rw [hs₁ i hi1, zero_mul]
  exact projDeg_eq_of_decomp hg_mem hg_supp hsum d

lemma hasLead_all (w : W) (h : PLAlg W) :
    ∀ d : ℕ, ∃ g : PLAlg W, g ∈ Homog W d ∧
      ∀ u : W, ∃ δ : ℝ, 0 < δ ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) δ, (projDeg d h).val (w + t • u) = P.eval t) ∧
        P.coeff d = g.val u := by
  rcases h with ⟨h, hh⟩
  induction hh using Algebra.adjoin_induction with
  | mem f hf =>
    intro d
    have hf1 : (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) ∈ Homog W 1 := gen_mem_homog1 hf
    by_cases hd : d = 1
    · subst hd
      obtain ⟨g, hgPL, hgloc, _⟩ := plGen_dir_exists hf w
      refine ⟨⟨g, Algebra.subset_adjoin hgPL⟩, gen_mem_homog1 hgPL, fun u => ?_⟩
      obtain ⟨δ, hδ, hloc⟩ := hgloc u
      refine ⟨δ, hδ, Polynomial.C (f w) + Polynomial.C (g u) * Polynomial.X, ?_, ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
      · intro t ht
        have hp : projDeg 1 (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = ⟨f, Algebra.subset_adjoin hf⟩ := by
          simpa [projDeg] using projDeg_of_homog hf1 1
        rw [hp]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_comm (g u) t]
        exact hloc t ht
      · simp
    · refine ⟨0, Submodule.zero_mem _, fun u => ⟨1, zero_lt_one, 0, by simp, fun t _ => ?_, by simp⟩⟩
      have hp : projDeg d (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = 0 := by
        simpa [projDeg, hd] using projDeg_of_homog hf1 d
      rw [hp]; simp
  | algebraMap r =>
    intro d
    have hr0 : algebraMap ℝ (PLAlg W) r ∈ Homog W 0 := algebraMap_mem_homog0 r
    have hreq : (⟨(algebraMap ℝ (W → ℝ)) r, algebraMap_mem _ r⟩ : PLAlg W) = algebraMap ℝ (PLAlg W) r :=
      Subtype.ext rfl
    by_cases hd : d = 0
    · subst hd
      refine ⟨algebraMap ℝ (PLAlg W) r, hr0, fun u => ⟨1, zero_lt_one, Polynomial.C r, by simp, ?_, by simp⟩⟩
      intro t _
      have hp : projDeg 0 (algebraMap ℝ (PLAlg W) r) = algebraMap ℝ (PLAlg W) r := by
        simpa [projDeg] using projDeg_of_homog hr0 0
      rw [hreq, hp]; simp
    · refine ⟨0, Submodule.zero_mem _, fun u => ⟨1, zero_lt_one, 0, by simp, fun t _ => ?_, by simp⟩⟩
      have hp : projDeg d (algebraMap ℝ (PLAlg W) r) = 0 := by
        simpa [projDeg, hd] using projDeg_of_homog hr0 d
      rw [hreq, hp]; simp
  | add x y hx hy ihx ihy =>
    intro d
    obtain ⟨g₁, hg₁, hloc₁⟩ := ihx d
    obtain ⟨g₂, hg₂, hloc₂⟩ := ihy d
    refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun u => ?_⟩
    obtain ⟨δ₁, hδ₁, P₁, hd₁, he₁, hc₁⟩ := hloc₁ u
    obtain ⟨δ₂, hδ₂, P₂, hd₂, he₂, hc₂⟩ := hloc₂ u
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, P₁ + P₂,
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hd₁ hd₂), ?_, ?_⟩
    · intro t ht
      have hadd : projDeg d ((⟨x, hx⟩ : PLAlg W) + ⟨y, hy⟩) = projDeg d ⟨x, hx⟩ + projDeg d ⟨y, hy⟩ :=
        map_add (projDeg d) _ _
      change (projDeg d ((⟨x, hx⟩ : PLAlg W) + ⟨y, hy⟩)).val (w + t • u) = _
      rw [hadd]
      change (projDeg d ⟨x, hx⟩).val (w + t • u) + (projDeg d ⟨y, hy⟩).val (w + t • u) = _
      rw [he₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
        he₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩, Polynomial.eval_add]
    · rw [Polynomial.coeff_add, hc₁, hc₂]; rfl
  | mul x y hx hy ihx ihy =>
    intro d
    choose g₁ hg₁ hloc₁ using ihx
    choose g₂ hg₂ hloc₂ using ihy
    refine ⟨∑ i ∈ range (d + 1), g₁ i * g₂ (d - i), ?_, fun u => ?_⟩
    · refine Submodule.sum_mem _ fun i hi => ?_
      have hik : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
      convert mul_mem_homog (hg₁ i) (hg₂ (d - i)) using 2
      omega
    · choose δ₁ hδ₁ P₁ hd₁ he₁ hc₁ using fun i => hloc₁ i u
      choose δ₂ hδ₂ P₂ hd₂ he₂ hc₂ using fun i => hloc₂ i u
      have hne_r : (range (d + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos d)⟩
      let δ := (range (d + 1)).inf' hne_r (fun i => min (δ₁ i) (δ₂ (d - i)))
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne_r).mpr fun i _ => lt_min (hδ₁ i) (hδ₂ (d - i))
      refine ⟨δ, hδ, ∑ i ∈ range (d + 1), P₁ i * P₂ (d - i), ?_, ?_, ?_⟩
      · refine poly_natDegree_sum_le _ _ d fun i hi => ?_
        have hik : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have h1d := hd₁ i
        have h2d := hd₂ (d - i)
        exact le_trans Polynomial.natDegree_mul_le (by omega)
      · intro t ht
        change (projDeg d ((⟨x, hx⟩ : PLAlg W) * ⟨y, hy⟩)).val (w + t • u) = _
        rw [projDeg_mul_eq_sum, plAlg_sum_val, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : δ ≤ min (δ₁ i) (δ₂ (d - i)) :=
          Finset.inf'_le (f := fun j => min (δ₁ j) (δ₂ (d - j))) hi
        have ht1 : t ∈ Set.Ioo (0 : ℝ) (δ₁ i) :=
          ⟨ht.1, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hle) (min_le_left _ _)⟩
        have ht2 : t ∈ Set.Ioo (0 : ℝ) (δ₂ (d - i)) :=
          ⟨ht.1, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hle) (min_le_right _ _)⟩
        change (projDeg i ⟨x, hx⟩).val (w + t • u) * (projDeg (d - i) ⟨y, hy⟩).val (w + t • u) = _
        rw [he₁ i t ht1, he₂ (d - i) t ht2, Polynomial.eval_mul]
      · rw [Polynomial.finsetSum_coeff, plAlg_sum_val]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have htop := coeff_mul_top (hd₁ i) (hd₂ (d - i))
        rw [show i + (d - i) = d by omega] at htop
        rw [htop, hc₁ i, hc₂ (d - i)]; rfl

private noncomputable def LwDeg (w : W) (d : ℕ) (h : PLAlg W) : PLAlg W :=
  (hasLead_all w h d).choose

lemma LwDeg_spec (w : W) (d : ℕ) (h : PLAlg W) :
    LwDeg w d h ∈ Homog W d ∧
    ∀ u : W, ∃ δ : ℝ, 0 < δ ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) δ, (projDeg d h).val (w + t • u) = P.eval t) ∧
      P.coeff d = (LwDeg w d h).val u :=
  (hasLead_all w h d).choose_spec

lemma LwDeg_eq_of_poly {w : W} {d : ℕ} {h g : PLAlg W}
    (hg : ∀ u : W, ∃ δ : ℝ, 0 < δ ∧ ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) δ, (projDeg d h).val (w + t • u) = P.eval t) ∧
      P.coeff d = g.val u) : LwDeg w d h = g := by
  apply Subtype.ext
  funext u
  obtain ⟨δ₁, hδ₁, P₁, _, he₁, hc₁⟩ := (LwDeg_spec w d h).2 u
  obtain ⟨δ₂, hδ₂, P₂, _, he₂, hc₂⟩ := hg u
  have hPQ : P₁ = P₂ := poly_eq_of_eq_on_Ioo (lt_min hδ₁ hδ₂) fun t ht => by
    rw [← he₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
      ← he₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩]
  rw [← hc₁, hPQ, hc₂]

lemma LwDeg_zero (w : W) (d : ℕ) {h : PLAlg W} (h0 : projDeg d h = 0) : LwDeg w d h = 0 :=
  LwDeg_eq_of_poly fun u => ⟨1, zero_lt_one, 0, by simp, fun t _ => by rw [h0]; simp, by simp⟩

lemma LwDeg_add (w : W) (d : ℕ) (h₁ h₂ : PLAlg W) :
    LwDeg w d (h₁ + h₂) = LwDeg w d h₁ + LwDeg w d h₂ := by
  refine LwDeg_eq_of_poly fun u => ?_
  obtain ⟨δ₁, hδ₁, P₁, hd₁, he₁, hc₁⟩ := (LwDeg_spec w d h₁).2 u
  obtain ⟨δ₂, hδ₂, P₂, hd₂, he₂, hc₂⟩ := (LwDeg_spec w d h₂).2 u
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, P₁ + P₂,
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hd₁ hd₂), ?_, ?_⟩
  · intro t ht
    rw [map_add (projDeg d)]
    change (projDeg d h₁).val (w + t • u) + (projDeg d h₂).val (w + t • u) = _
    rw [he₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
      he₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩, Polynomial.eval_add]
  · rw [Polynomial.coeff_add, hc₁, hc₂]; rfl

lemma LwDeg_smul (w : W) (d : ℕ) (r : ℝ) (h : PLAlg W) :
    LwDeg w d (r • h) = r • LwDeg w d h := by
  refine LwDeg_eq_of_poly fun u => ?_
  obtain ⟨δ, hδ, P, hd, he, hc⟩ := (LwDeg_spec w d h).2 u
  refine ⟨δ, hδ, Polynomial.C r * P, le_trans (Polynomial.natDegree_C_mul_le _ _) hd, ?_, ?_⟩
  · intro t ht
    rw [map_smul (projDeg d)]
    change r * (projDeg d h).val (w + t • u) = _
    rw [he t ht, Polynomial.eval_mul, Polynomial.eval_C]
  · rw [Polynomial.coeff_C_mul, hc]; rfl

lemma LwDeg_mul (w : W) (d : ℕ) (h₁ h₂ : PLAlg W) :
    LwDeg w d (h₁ * h₂) = ∑ i ∈ range (d + 1), LwDeg w i h₁ * LwDeg w (d - i) h₂ := by
  refine LwDeg_eq_of_poly fun u => ?_
  choose δ₁ hδ₁ P₁ hd₁ he₁ hc₁ using fun i => (LwDeg_spec w i h₁).2 u
  choose δ₂ hδ₂ P₂ hd₂ he₂ hc₂ using fun i => (LwDeg_spec w i h₂).2 u
  have hne_r : (range (d + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos d)⟩
  let δ := (range (d + 1)).inf' hne_r (fun i => min (δ₁ i) (δ₂ (d - i)))
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne_r).mpr fun i _ => lt_min (hδ₁ i) (hδ₂ (d - i))
  refine ⟨δ, hδ, ∑ i ∈ range (d + 1), P₁ i * P₂ (d - i), ?_, ?_, ?_⟩
  · refine poly_natDegree_sum_le _ _ d fun i hi => ?_
    have hik : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1d := hd₁ i
    have h2d := hd₂ (d - i)
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  · intro t ht
    rw [projDeg_mul_eq_sum, plAlg_sum_val, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : δ ≤ min (δ₁ i) (δ₂ (d - i)) :=
      Finset.inf'_le (f := fun j => min (δ₁ j) (δ₂ (d - j))) hi
    change (projDeg i h₁).val (w + t • u) * (projDeg (d - i) h₂).val (w + t • u) = _
    rw [he₁ i t ⟨ht.1, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hle) (min_le_left _ _)⟩,
      he₂ (d - i) t ⟨ht.1, lt_of_lt_of_le (lt_of_lt_of_le ht.2 hle) (min_le_right _ _)⟩,
      Polynomial.eval_mul]
  · rw [Polynomial.finsetSum_coeff, plAlg_sum_val]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have htop := coeff_mul_top (hd₁ i) (hd₂ (d - i))
    rw [show i + (d - i) = d by omega] at htop
    rw [htop, hc₁ i, hc₂ (d - i)]; rfl

private noncomputable def LwFun (w : W) (h : PLAlg W) : PLAlg W :=
  ∑ d ∈ (projDeg_spec h).2.choose, LwDeg w d h

lemma LwFun_eq_sum (w : W) (h : PLAlg W) {s : Finset ℕ}
    (hs : ∀ d, d ∉ s → projDegFun d h = 0) :
    LwFun w h = ∑ d ∈ s, LwDeg w d h := by
  let s₀ := (projDeg_spec h).2.choose
  have hs₀ : ∀ d, d ∉ s₀ → projDegFun d h = 0 := (projDeg_spec h).2.choose_spec.1
  have h1 : ∑ d ∈ s₀, LwDeg w d h = ∑ d ∈ s₀ ∪ s, LwDeg w d h :=
    Finset.sum_subset subset_union_left fun d _ hd => LwDeg_zero w d (hs₀ d hd)
  have h2 : ∑ d ∈ s, LwDeg w d h = ∑ d ∈ s₀ ∪ s, LwDeg w d h :=
    Finset.sum_subset subset_union_right fun d _ hd => LwDeg_zero w d (hs d hd)
  exact h1.trans h2.symm

lemma LwFun_of_homog (w : W) {d : ℕ} {h : PLAlg W} (hh : h ∈ Homog W d) :
    LwFun w h = LwDeg w d h := by
  have hsupp : ∀ k, k ∉ ({d} : Finset ℕ) → projDegFun k h = 0 := by
    intro k hk
    rw [projDeg_of_homog hh k, if_neg (mem_singleton.not.mp hk)]
  rw [LwFun_eq_sum w h hsupp, Finset.sum_singleton]

private noncomputable def Lw (w : W) : PLAlg W →ₐ[ℝ] PLAlg W where
  toFun := LwFun w
  map_one' := by
    rw [LwFun_of_homog w one_mem_homog0]
    refine LwDeg_eq_of_poly fun u => ⟨1, zero_lt_one, 1, by simp, fun t _ => ?_, by simp⟩
    have hp : projDeg 0 (1 : PLAlg W) = 1 := by simpa [projDeg] using projDeg_of_homog one_mem_homog0 0
    rw [hp]; simp
  map_mul' h₁ h₂ := by
    obtain ⟨_, s₁, hs₁, _⟩ := projDeg_spec h₁
    obtain ⟨_, s₂, hs₂, _⟩ := projDeg_spec h₂
    let S := s₁.image₂ (· + ·) s₂
    have hS : ∀ d, d ∉ S → projDegFun d (h₁ * h₂) = 0 := by
      intro d hd
      change projDeg d (h₁ * h₂) = 0
      rw [projDeg_mul_eq_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases hi1 : i ∈ s₁
      · have hi2 : d - i ∉ s₂ := fun hm => hd (Finset.mem_image₂.mpr ⟨i, hi1, d - i, hm, by omega⟩)
        change projDegFun i h₁ * projDegFun (d - i) h₂ = 0
        rw [hs₂ (d - i) hi2, mul_zero]
      · change projDegFun i h₁ * projDegFun (d - i) h₂ = 0
        rw [hs₁ i hi1, zero_mul]
    rw [LwFun_eq_sum w (h₁ * h₂) hS, LwFun_eq_sum w h₁ hs₁, LwFun_eq_sum w h₂ hs₂,
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hfib := Finset.sum_fiberwise_of_maps_to (s := s₁ ×ˢ s₂) (t := S)
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        exact Finset.mem_image₂.mpr ⟨p.1, hp1, p.2, hp2, rfl⟩)
      (fun p => LwDeg w p.1 h₁ * LwDeg w p.2 h₂)
    rw [← hfib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LwDeg_mul]
    have h1eq : (∑ p ∈ (s₁ ×ˢ s₂).filter (fun p => p.1 + p.2 = d),
        LwDeg w p.1 h₁ * LwDeg w p.2 h₂) =
        ∑ i ∈ (range (d + 1)).filter (fun i => i ∈ s₁ ∧ d - i ∈ s₂),
          LwDeg w i h₁ * LwDeg w (d - i) h₂ := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp12, hadd⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp1, ?_⟩
        rwa [show d - p.1 = p.2 by omega]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1a := (mem_filter.mp hp₁).2
        have h2a := (mem_filter.mp hp₂).2
        dsimp only at heq
        ext
        · exact heq
        · omega
      · intro i hi
        obtain ⟨hir, hi1, hi2⟩ := mem_filter.mp hi
        have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hir)
        exact ⟨(i, d - i), mem_filter.mpr ⟨mem_product.mpr ⟨hi1, hi2⟩, by omega⟩, rfl⟩
      · intro p hp
        have hadd := (mem_filter.mp hp).2
        rw [show d - p.1 = p.2 by omega]
    rw [h1eq]
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro i hi hnot
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hi1 : i ∈ s₁
    · have hi2 : d - i ∉ s₂ := fun hm => hnot (mem_filter.mpr ⟨hi, hi1, hm⟩)
      rw [LwDeg_zero w (d - i) (hs₂ (d - i) hi2), mul_zero]
    · rw [LwDeg_zero w i (hs₁ i hi1), zero_mul]
  map_zero' := by
    rw [LwFun_eq_sum w 0 (s := ∅) (fun d _ => by
      change projDeg d (0 : PLAlg W) = 0; simp)]
    simp
  map_add' h₁ h₂ := by
    obtain ⟨_, s₁, hs₁, _⟩ := projDeg_spec h₁
    obtain ⟨_, s₂, hs₂, _⟩ := projDeg_spec h₂
    have hU : ∀ d, d ∉ s₁ ∪ s₂ → projDegFun d (h₁ + h₂) = 0 := by
      intro d hd
      simp only [Finset.mem_union, not_or] at hd
      change projDeg d (h₁ + h₂) = 0
      rw [map_add (projDeg d)]
      change projDegFun d h₁ + projDegFun d h₂ = 0
      rw [hs₁ d hd.1, hs₂ d hd.2, add_zero]
    rw [LwFun_eq_sum w (h₁ + h₂) hU,
      LwFun_eq_sum w h₁ (s := s₁ ∪ s₂) (fun d hd => hs₁ d (fun h => hd (mem_union_left _ h))),
      LwFun_eq_sum w h₂ (s := s₁ ∪ s₂) (fun d hd => hs₂ d (fun h => hd (mem_union_right _ h))),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => LwDeg_add w d h₁ h₂
  commutes' r := by
    rw [LwFun_of_homog w (algebraMap_mem_homog0 r)]
    refine LwDeg_eq_of_poly fun u => ⟨1, zero_lt_one, Polynomial.C r, by simp, fun t _ => ?_, by simp⟩
    have hp : projDeg 0 (algebraMap ℝ (PLAlg W) r) = algebraMap ℝ (PLAlg W) r := by
      simpa [projDeg] using projDeg_of_homog (algebraMap_mem_homog0 r) 0
    rw [hp]; simp

lemma Lw_gen_eq {f g : W → ℝ} (hf : f ∈ PLGen W) (hg : g ∈ PLGen W) (w : W)
    (hloc : ∀ u : W, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, f (w + t • u) = f w + t * g u) :
    Lw w ⟨f, Algebra.subset_adjoin hf⟩ = ⟨g, Algebra.subset_adjoin hg⟩ := by
  change LwFun w ⟨f, Algebra.subset_adjoin hf⟩ = _
  rw [LwFun_of_homog w (gen_mem_homog1 hf)]
  refine LwDeg_eq_of_poly fun u => ?_
  obtain ⟨δ, hδ, h⟩ := hloc u
  refine ⟨δ, hδ, Polynomial.C (f w) + Polynomial.C (g u) * Polynomial.X,
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))), ?_, by simp⟩
  intro t ht
  have hp : projDeg 1 (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = ⟨f, Algebra.subset_adjoin hf⟩ := by
    simpa [projDeg] using projDeg_of_homog (gen_mem_homog1 hf) 1
  rw [hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm (g u) t]
  exact h t ht

lemma Lw_homog (w : W) {d : ℕ} {h : PLAlg W} (hh : h ∈ Homog W d) :
    Lw w h ∈ Homog W d := by
  change LwFun w h ∈ Homog W d
  rw [LwFun_of_homog w hh]
  exact (LwDeg_spec w d h).1

lemma linear_form_mem_PLGen (a : W) : (fun z : W => inner ℝ z a) ∈ PLGen W :=
  ⟨continuous_id.inner continuous_const, {a}, fun _ => ⟨a, mem_singleton_self a, rfl⟩⟩

lemma hinge_mem_PLGen (v : W) : (fun z : W => max 0 (inner ℝ z v)) ∈ PLGen W :=
  ⟨continuous_const.max (continuous_id.inner continuous_const), {0, v}, fun z => by
    rcases le_total 0 (inner ℝ z v) with h | h
    · exact ⟨v, by simp, max_eq_right h⟩
    · exact ⟨0, by simp, by simp [max_eq_left h]⟩⟩

lemma Lw_linear_form (w a : W) :
    Lw w ⟨fun z => inner ℝ z a, Algebra.subset_adjoin (linear_form_mem_PLGen a)⟩ =
    ⟨fun z => inner ℝ z a, Algebra.subset_adjoin (linear_form_mem_PLGen a)⟩ := by
  refine Lw_gen_eq (linear_form_mem_PLGen a) (linear_form_mem_PLGen a) w fun u =>
    ⟨1, zero_lt_one, fun t _ => ?_⟩
  rw [inner_add_left, real_inner_smul_left]

lemma Lw_hinge_orth (w v : W) (h0 : inner ℝ w v = 0) :
    Lw w ⟨fun z => max 0 (inner ℝ z v), Algebra.subset_adjoin (hinge_mem_PLGen v)⟩ =
    ⟨fun z => max 0 (inner ℝ z v), Algebra.subset_adjoin (hinge_mem_PLGen v)⟩ := by
  refine Lw_gen_eq (hinge_mem_PLGen v) (hinge_mem_PLGen v) w fun u =>
    ⟨1, zero_lt_one, fun t ht => ?_⟩
  rw [inner_add_left, h0, zero_add, real_inner_smul_left, max_self, zero_add,
    mul_max_of_nonneg 0 (inner ℝ u v) ht.1.le, mul_zero]

lemma Lw_hinge_pos (w v : W) (hpos : 0 < inner ℝ w v) :
    Lw w ⟨fun z => max 0 (inner ℝ z v), Algebra.subset_adjoin (hinge_mem_PLGen v)⟩ =
    ⟨fun z => inner ℝ z v, Algebra.subset_adjoin (linear_form_mem_PLGen v)⟩ := by
  refine Lw_gen_eq (hinge_mem_PLGen v) (linear_form_mem_PLGen v) w fun u => ?_
  refine ⟨inner ℝ w v / (|inner ℝ u v| + 1), div_pos hpos (by positivity), fun t ht => ?_⟩
  have h1 : t * (|inner ℝ u v| + 1) < inner ℝ w v := (lt_div_iff₀ (by positivity)).mp ht.2
  have h2 : 0 ≤ inner ℝ w v + t * inner ℝ u v := by
    have hle : -(t * |inner ℝ u v|) ≤ t * inner ℝ u v := by
      have := neg_abs_le (inner ℝ u v)
      nlinarith [ht.1]
    nlinarith [ht.1]
  rw [inner_add_left, real_inner_smul_left, max_eq_right h2, max_eq_right hpos.le]

lemma Lw_hinge_neg (w v : W) (hneg : inner ℝ w v < 0) :
    Lw w ⟨fun z => max 0 (inner ℝ z v), Algebra.subset_adjoin (hinge_mem_PLGen v)⟩ = 0 := by
  have h0mem : (0 : W → ℝ) ∈ PLGen W := ⟨continuous_const, {0}, fun z => ⟨0, by simp, by simp⟩⟩
  change _ = (⟨0, Algebra.subset_adjoin h0mem⟩ : PLAlg W)
  refine Lw_gen_eq (hinge_mem_PLGen v) h0mem w fun u => ?_
  refine ⟨(-inner ℝ w v) / (|inner ℝ u v| + 1), div_pos (by linarith) (by positivity), fun t ht => ?_⟩
  have h1 : t * (|inner ℝ u v| + 1) < -inner ℝ w v := (lt_div_iff₀ (by positivity)).mp ht.2
  have h2 : inner ℝ w v + t * inner ℝ u v ≤ 0 := by
    have := le_abs_self (inner ℝ u v)
    nlinarith [ht.1]
  rw [inner_add_left, real_inner_smul_left, max_eq_left h2, max_eq_left hneg.le]
  simp

lemma poly_coeff_mul_one (P₁ P₂ : Polynomial ℝ) :
    (P₁ * P₂).coeff 1 = P₁.coeff 0 * P₂.coeff 1 + P₁.coeff 1 * P₂.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_image, Finset.range_add_one, Finset.range_one]
  simp [add_comm]

-- Directional derivative `derivDir w : PLAlg W →ₗ[ℝ] PLAlg W`
lemma Lw_shift_poly (w : W) (h : PLAlg W) :
    ∃ d : PLAlg W, ∀ u : W, ∃ P : Polynomial ℝ,
      (∀ s : ℝ, (Lw w h).val (u + s • w) = P.eval s) ∧ P.coeff 1 = d.val u := by
  rcases h with ⟨h, hh⟩
  induction hh using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, hgPL, hgloc, hgshift⟩ := plGen_dir_exists hf w
    have hLw : Lw w ⟨f, Algebra.subset_adjoin hf⟩ = ⟨g, Algebra.subset_adjoin hgPL⟩ :=
      Lw_gen_eq hf hgPL w hgloc
    refine ⟨algebraMap ℝ (PLAlg W) (f w), fun u => ?_⟩
    refine ⟨Polynomial.C (g u) + Polynomial.C (f w) * Polynomial.X, fun s => ?_, ?_⟩
    · rw [hLw]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_comm (f w) s]
      exact hgshift u s
    · simp
  | algebraMap r =>
    have hreq : (⟨(algebraMap ℝ (W → ℝ)) r, algebraMap_mem _ r⟩ : PLAlg W) = algebraMap ℝ (PLAlg W) r :=
      Subtype.ext rfl
    refine ⟨0, fun u => ⟨Polynomial.C r, fun s => ?_, by simp⟩⟩
    rw [hreq, AlgHom.commutes]; simp
  | add x y hx hy ihx ihy =>
    obtain ⟨d₁, hd₁⟩ := ihx
    obtain ⟨d₂, hd₂⟩ := ihy
    refine ⟨d₁ + d₂, fun u => ?_⟩
    obtain ⟨P₁, hP₁, hc₁⟩ := hd₁ u
    obtain ⟨P₂, hP₂, hc₂⟩ := hd₂ u
    refine ⟨P₁ + P₂, fun s => ?_, ?_⟩
    · change (Lw w ((⟨x, hx⟩ : PLAlg W) + ⟨y, hy⟩)).val (u + s • w) = _
      rw [map_add]
      change (Lw w ⟨x, hx⟩).val (u + s • w) + (Lw w ⟨y, hy⟩).val (u + s • w) = _
      rw [hP₁ s, hP₂ s, Polynomial.eval_add]
    · rw [Polynomial.coeff_add, hc₁, hc₂]; rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨d₁, hd₁⟩ := ihx
    obtain ⟨d₂, hd₂⟩ := ihy
    refine ⟨Lw w ⟨x, hx⟩ * d₂ + d₁ * Lw w ⟨y, hy⟩, fun u => ?_⟩
    obtain ⟨P₁, hP₁, hc₁⟩ := hd₁ u
    obtain ⟨P₂, hP₂, hc₂⟩ := hd₂ u
    refine ⟨P₁ * P₂, fun s => ?_, ?_⟩
    · change (Lw w ((⟨x, hx⟩ : PLAlg W) * ⟨y, hy⟩)).val (u + s • w) = _
      rw [map_mul]
      change (Lw w ⟨x, hx⟩).val (u + s • w) * (Lw w ⟨y, hy⟩).val (u + s • w) = _
      rw [hP₁ s, hP₂ s, Polynomial.eval_mul]
    · rw [poly_coeff_mul_one]
      have h01 : P₁.coeff 0 = (Lw w ⟨x, hx⟩).val u := by
        rw [Polynomial.coeff_zero_eq_eval_zero, ← hP₁ 0]; simp
      have h02 : P₂.coeff 0 = (Lw w ⟨y, hy⟩).val u := by
        rw [Polynomial.coeff_zero_eq_eval_zero, ← hP₂ 0]; simp
      rw [h01, h02, hc₁, hc₂]; rfl

private noncomputable def derivDirFun (w : W) (h : PLAlg W) : PLAlg W :=
  (Lw_shift_poly w h).choose

lemma derivDirFun_spec (w : W) (h : PLAlg W) :
    ∀ u : W, ∃ P : Polynomial ℝ,
      (∀ s : ℝ, (Lw w h).val (u + s • w) = P.eval s) ∧ P.coeff 1 = (derivDirFun w h).val u :=
  (Lw_shift_poly w h).choose_spec

lemma derivDirFun_eq_of_poly {w : W} {h d : PLAlg W}
    (hd : ∀ u : W, ∃ P : Polynomial ℝ,
      (∀ s : ℝ, (Lw w h).val (u + s • w) = P.eval s) ∧ P.coeff 1 = d.val u) :
    derivDirFun w h = d := by
  apply Subtype.ext; funext u
  obtain ⟨P₁, hP₁, hc₁⟩ := derivDirFun_spec w h u
  obtain ⟨P₂, hP₂, hc₂⟩ := hd u
  have hPQ : P₁ = P₂ := poly_eq_of_eq_on_univ fun s => (hP₁ s).symm.trans (hP₂ s)
  rw [← hc₁, hPQ, hc₂]

private noncomputable def derivDir (w : W) : PLAlg W →ₗ[ℝ] PLAlg W where
  toFun := derivDirFun w
  map_add' h₁ h₂ := by
    refine derivDirFun_eq_of_poly fun u => ?_
    obtain ⟨P₁, hP₁, hc₁⟩ := derivDirFun_spec w h₁ u
    obtain ⟨P₂, hP₂, hc₂⟩ := derivDirFun_spec w h₂ u
    refine ⟨P₁ + P₂, fun s => ?_, ?_⟩
    · rw [map_add]
      change (Lw w h₁).val (u + s • w) + (Lw w h₂).val (u + s • w) = _
      rw [hP₁ s, hP₂ s, Polynomial.eval_add]
    · rw [Polynomial.coeff_add, hc₁, hc₂]; rfl
  map_smul' r h := by
    refine derivDirFun_eq_of_poly fun u => ?_
    obtain ⟨P, hP, hc⟩ := derivDirFun_spec w h u
    refine ⟨Polynomial.C r * P, fun s => ?_, ?_⟩
    · rw [map_smul]
      change r * (Lw w h).val (u + s • w) = _
      rw [hP s, Polynomial.eval_mul, Polynomial.eval_C]
    · rw [Polynomial.coeff_C_mul, hc]; rfl

lemma derivDir_mul (w : W) (h₁ h₂ : PLAlg W) :
    derivDir w (h₁ * h₂) = Lw w h₁ * derivDir w h₂ + derivDir w h₁ * Lw w h₂ := by
  refine derivDirFun_eq_of_poly fun u => ?_
  obtain ⟨P₁, hP₁, hc₁⟩ := derivDirFun_spec w h₁ u
  obtain ⟨P₂, hP₂, hc₂⟩ := derivDirFun_spec w h₂ u
  refine ⟨P₁ * P₂, fun s => ?_, ?_⟩
  · rw [map_mul]
    change (Lw w h₁).val (u + s • w) * (Lw w h₂).val (u + s • w) = _
    rw [hP₁ s, hP₂ s, Polynomial.eval_mul]
  · rw [poly_coeff_mul_one]
    have h01 : P₁.coeff 0 = (Lw w h₁).val u := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← hP₁ 0]; simp
    have h02 : P₂.coeff 0 = (Lw w h₂).val u := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← hP₂ 0]; simp
    rw [h01, h02, hc₁, hc₂]; rfl

lemma derivDir_pow (w : W) (h : PLAlg W) (k : ℕ) :
    derivDir w (h ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (derivDir w h * (Lw w h) ^ k) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, one_smul]
  | succ k ih =>
    rw [pow_succ, derivDir_mul, ih, map_pow]
    push_cast
    rw [add_smul, add_smul, one_smul, one_smul, add_mul, smul_mul_assoc, mul_assoc, ← pow_succ]
    have hcomm : (Lw w h) ^ (k + 1) * derivDir w h = derivDir w h * (Lw w h) ^ (k + 1) :=
      mul_comm _ _
    rw [hcomm, add_comm]
    simp only [add_smul, one_smul]

lemma derivDir_gen (w : W) {f : W → ℝ} (hf : f ∈ PLGen W) :
    derivDir w ⟨f, Algebra.subset_adjoin hf⟩ = algebraMap ℝ (PLAlg W) (f w) := by
  obtain ⟨g, hgPL, hgloc, hgshift⟩ := plGen_dir_exists hf w
  have hLw : Lw w ⟨f, Algebra.subset_adjoin hf⟩ = ⟨g, Algebra.subset_adjoin hgPL⟩ :=
    Lw_gen_eq hf hgPL w hgloc
  refine derivDirFun_eq_of_poly fun u => ?_
  refine ⟨Polynomial.C (g u) + Polynomial.C (f w) * Polynomial.X, fun s => ?_, by simp⟩
  rw [hLw]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm (f w) s]
  exact hgshift u s

-- Restriction algebra hom along any linear isometry `ι : W₁ →ₗᵢ[ℝ] W₂`
private noncomputable def restrictAlg {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (ι : W₁ →ₗᵢ[ℝ] W₂) : PLAlg W₂ →ₐ[ℝ] PLAlg W₁ where
  toFun h := ⟨fun u => h.val (ι u), by
    rcases h with ⟨h, hh⟩
    induction hh using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨hcont, t, ht⟩ := hf
      refine Algebra.subset_adjoin ⟨hcont.comp ι.continuous,
        t.image (LinearMap.adjoint ι.toLinearMap), fun u => ?_⟩
      obtain ⟨a, hat, ha⟩ := ht (ι u)
      refine ⟨LinearMap.adjoint ι.toLinearMap a, mem_image.mpr ⟨a, hat, rfl⟩, ?_⟩
      change f (ι u) = _
      rw [ha, LinearMap.adjoint_inner_right]
      rfl
    | algebraMap r =>
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y _ _ ihx ihy => exact Subalgebra.mul_mem _ ihx ihy⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/- ### Part 3b: Support functions, convex decomposition, and polarization -/

private def suppFn (S : Finset W) (hne : S.Nonempty) (z : W) : ℝ :=
  S.sup' hne (fun a => inner ℝ z a)

lemma suppFn_continuous (S : Finset W) (hne : S.Nonempty) : Continuous (suppFn S hne) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : suppFn {a} (Finset.singleton_nonempty a) = fun z => inner ℝ z a := by
      funext z; simp [suppFn]
    rw [heq]
    exact continuous_id.inner continuous_const
  | cons a s ha hs ih =>
    have heq : suppFn (Finset.cons a s ha) (Finset.cons_nonempty ha) =
        fun z => max (inner ℝ z a) (suppFn s hs z) := by
      funext z
      simp only [suppFn]
      exact Finset.sup'_cons (f := fun b => inner ℝ z b) hs
    rw [heq]
    exact (continuous_id.inner continuous_const).max ih

lemma suppFn_mem_PLGen (S : Finset W) (hne : S.Nonempty) : suppFn S hne ∈ PLGen W := by
  refine ⟨suppFn_continuous S hne, S, fun z => ?_⟩
  obtain ⟨w, hwS, hweq⟩ := Finset.exists_mem_eq_sup' hne (fun a => inner ℝ z a)
  exact ⟨w, hwS, hweq⟩

private def suppFnAlg (S : Finset W) (hne : S.Nonempty) : PLAlg W :=
  ⟨suppFn S hne, Algebra.subset_adjoin (suppFn_mem_PLGen S hne)⟩

lemma suppFnAlg_mem_homog1 (S : Finset W) (hne : S.Nonempty) : suppFnAlg S hne ∈ Homog W 1 :=
  gen_mem_homog1 (suppFn_mem_PLGen S hne)

lemma suppFn_add (S₁ S₂ : Finset W) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (z : W) :
    suppFn S₁ h₁ z + suppFn S₂ h₂ z = suppFn (S₁.image₂ (· + ·) S₂) (h₁.image₂ h₂) z := by
  apply le_antisymm
  · obtain ⟨a, ha, hae⟩ := Finset.exists_mem_eq_sup' h₁ (fun a => inner ℝ z a)
    obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup' h₂ (fun b => inner ℝ z b)
    change S₁.sup' h₁ _ + S₂.sup' h₂ _ ≤ _
    rw [hae, hbe, ← inner_add_right]
    exact Finset.le_sup' (f := fun c => inner ℝ z c) (Finset.mem_image₂.mpr ⟨a, ha, b, hb, rfl⟩)
  · refine Finset.sup'_le _ _ fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hc
    rw [inner_add_right]
    exact add_le_add (Finset.le_sup' (f := fun x => inner ℝ z x) ha)
      (Finset.le_sup' (f := fun x => inner ℝ z x) hb)

lemma suppFnAlg_add (S₁ S₂ : Finset W) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    suppFnAlg S₁ h₁ + suppFnAlg S₂ h₂ = suppFnAlg (S₁.image₂ (· + ·) S₂) (h₁.image₂ h₂) := by
  apply Subtype.ext; funext z
  exact suppFn_add S₁ S₂ h₁ h₂ z

lemma finset_sum_suppFn {ι : Type*} (I : Finset ι) (F : ι → Finset W)
    (hF : ∀ i ∈ I, (F i).Nonempty) :
    ∃ (S : Finset W) (hne : S.Nonempty),
      ∀ z : W, (∑ i ∈ I, if h : i ∈ I then suppFn (F i) (hF i h) z else 0) = suppFn S hne z := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨{0}, Finset.singleton_nonempty 0, fun z => ?_⟩
    simp [suppFn]
  | insert a I ha ih =>
    have hF' : ∀ i ∈ I, (F i).Nonempty := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨S₀, hS₀, hEq₀⟩ := ih hF'
    have hFa : (F a).Nonempty := hF a (Finset.mem_insert_self a I)
    refine ⟨(F a).image₂ (· + ·) S₀, hFa.image₂ hS₀, fun z => ?_⟩
    rw [Finset.sum_insert ha, dif_pos (Finset.mem_insert_self a I), ← suppFn_add (F a) S₀ hFa hS₀ z]
    congr 1
    rw [← hEq₀ z]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_insert_of_mem hi), dif_pos hi]

private noncomputable def suppFnFace (S : Finset W) (hne : S.Nonempty) (w : W) : Finset W :=
  S.filter (fun a => inner ℝ w a = suppFn S hne w)

lemma suppFnFace_nonempty (S : Finset W) (hne : S.Nonempty) (w : W) :
    (suppFnFace S hne w).Nonempty := by
  obtain ⟨a, ha, hae⟩ := Finset.exists_mem_eq_sup' hne (fun a => inner ℝ w a)
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, hae.symm⟩⟩

lemma Lw_suppFn (w : W) (S : Finset W) (hne : S.Nonempty) :
    Lw w (suppFnAlg S hne) = suppFnAlg (suppFnFace S hne w) (suppFnFace_nonempty S hne w) := by
  refine Lw_gen_eq (suppFn_mem_PLGen S hne)
    (suppFn_mem_PLGen (suppFnFace S hne w) (suppFnFace_nonempty S hne w)) w fun u => ?_
  let S_bad := S.filter (fun a => inner ℝ w a ≠ suppFn S hne w)
  have hgap : ∃ g : ℝ, 0 < g ∧ ∀ a ∈ S_bad, inner ℝ w a + g ≤ suppFn S hne w := by
    by_cases hbn : S_bad.Nonempty
    · let g := S_bad.inf' hbn (fun a => suppFn S hne w - inner ℝ w a)
      have hg : 0 < g := (Finset.lt_inf'_iff hbn).mpr fun a ha => by
        have hle : inner ℝ w a ≤ suppFn S hne w := Finset.le_sup' (f := fun x => inner ℝ w x) (Finset.mem_filter.mp ha).1
        have hne_a : inner ℝ w a ≠ suppFn S hne w := (Finset.mem_filter.mp ha).2
        linarith [lt_of_le_of_ne hle hne_a]
      refine ⟨g, hg, fun a ha => ?_⟩
      have hle := Finset.inf'_le (f := fun x => suppFn S hne w - inner ℝ w x) ha
      linarith
    · exact ⟨1, zero_lt_one, fun a ha => absurd ⟨a, ha⟩ hbn⟩
  obtain ⟨g, hg, hbad⟩ := hgap
  let M : ℝ := (∑ a ∈ S, |inner ℝ u a|) + 1
  have hM : 0 < M := by
    have : (0 : ℝ) ≤ ∑ a ∈ S, |inner ℝ u a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  refine ⟨g / (2 * M), div_pos hg (by linarith), fun t ht => ?_⟩
  have ht_bound : ∀ a ∈ S, t * |inner ℝ u a| < g / 2 := fun a ha => by
    have h1 : |inner ℝ u a| < M := by
      have := Finset.single_le_sum (f := fun x => |inner ℝ u x|) (fun x _ => abs_nonneg _) ha
      linarith
    have h2 : t * (2 * M) < g := (lt_div_iff₀ (by linarith)).mp ht.2
    nlinarith [ht.1]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha => ?_
    by_cases hact : inner ℝ w a = suppFn S hne w
    · rw [inner_add_left, hact, real_inner_smul_left]
      have haF : a ∈ suppFnFace S hne w := Finset.mem_filter.mpr ⟨ha, hact⟩
      have hle : inner ℝ u a ≤ suppFn (suppFnFace S hne w) (suppFnFace_nonempty S hne w) u :=
        Finset.le_sup' (f := fun x => inner ℝ u x) haF
      nlinarith [ht.1]
    · have haB : a ∈ S_bad := Finset.mem_filter.mpr ⟨ha, hact⟩
      obtain ⟨b, hbF⟩ := suppFnFace_nonempty S hne w
      have hbS : b ∈ S := (Finset.mem_filter.mp hbF).1
      have hle_b : inner ℝ u b ≤ suppFn (suppFnFace S hne w) (suppFnFace_nonempty S hne w) u :=
        Finset.le_sup' (f := fun x => inner ℝ u x) hbF
      have hba := ht_bound a ha
      have hbb := ht_bound b hbS
      have hga := hbad a haB
      rw [inner_add_left, real_inner_smul_left]
      have h1 : t * inner ℝ u a ≤ t * |inner ℝ u a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
      have h2 : -(t * |inner ℝ u b|) ≤ t * inner ℝ u b := by
        have := neg_abs_le (inner ℝ u b)
        nlinarith [ht.1]
      nlinarith [ht.1]
  · obtain ⟨a, haF, hae⟩ := Finset.exists_mem_eq_sup' (suppFnFace_nonempty S hne w) (fun a => inner ℝ u a)
    change suppFn S hne w + t * (suppFnFace S hne w).sup' _ _ ≤ _
    rw [hae]
    have haS : a ∈ S := (Finset.mem_filter.mp haF).1
    have haw : inner ℝ w a = suppFn S hne w := (Finset.mem_filter.mp haF).2
    have heq : suppFn S hne w + t * inner ℝ u a = inner ℝ (w + t • u) a := by
      rw [inner_add_left, haw, real_inner_smul_left]
    rw [heq]
    exact Finset.le_sup' (f := fun x => inner ℝ (w + t • u) x) haS

lemma derivDir_suppFn_pow (w : W) (S : Finset W) (hne : S.Nonempty) (k : ℕ) :
    derivDir w ((suppFnAlg S hne) ^ (k + 1)) =
      (((k + 1 : ℕ) : ℝ) * suppFn S hne w) •
        (suppFnAlg (suppFnFace S hne w) (suppFnFace_nonempty S hne w)) ^ k := by
  rw [derivDir_pow, suppFnAlg, derivDir_gen w (suppFn_mem_PLGen S hne)]
  change ((k + 1 : ℕ) : ℝ) • (algebraMap ℝ (PLAlg W) (suppFn S hne w) * (Lw w (suppFnAlg S hne)) ^ k) = _
  rw [Lw_suppFn, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]

lemma restrictAlg_suppFn {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (ι : W₁ →ₗᵢ[ℝ] W₂) (S : Finset W₂) (hne : S.Nonempty) :
    restrictAlg ι (suppFnAlg S hne) =
      suppFnAlg (S.image (LinearMap.adjoint ι.toLinearMap)) (hne.image _) := by
  apply Subtype.ext; funext u
  change S.sup' hne (fun a => inner ℝ (ι u) a) =
    (S.image (LinearMap.adjoint ι.toLinearMap)).sup' (hne.image _) (fun b => inner ℝ u b)
  rw [Finset.sup'_image]
  refine Finset.sup'_congr hne rfl fun a _ => ?_
  exact (LinearMap.adjoint_inner_right ι.toLinearMap u a).symm

-- Helper: avoiding finitely many hyperplanes in any ball
lemma exists_ball_not_orth (V : Finset W) (hV : ∀ v ∈ V, v ≠ 0) (z₀ : W) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Metric.ball z₀ ε, ∀ v ∈ V, inner ℝ z v ≠ 0 := by
  induction V using Finset.induction_on generalizing z₀ ε with
  | empty => exact ⟨z₀, Metric.mem_ball_self hε, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert v V hv ih =>
    have hV' : ∀ u ∈ V, u ≠ 0 := fun u hu => hV u (Finset.mem_insert_of_mem hu)
    obtain ⟨z₁, hz₁_ball, hz₁_ne⟩ := ih hV' z₀ (half_pos hε)
    have hv0 : v ≠ 0 := hV v (Finset.mem_insert_self v V)
    -- Open ball around z₁ avoiding V and inside ball z₀ ε
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < ε / 2 ∧
        ∀ z ∈ Metric.ball z₁ δ, ∀ u ∈ V, inner ℝ z u ≠ 0 := by
      have hopen : IsOpen { z : W | ∀ u ∈ V, inner ℝ z u ≠ 0 } := by
        have : { z : W | ∀ u ∈ V, inner ℝ z u ≠ 0 } = ⋂ u ∈ V, { z : W | inner ℝ z u ≠ 0 } := by
          ext z; simp
        rw [this]
        exact isOpen_biInter_finset fun u _ =>
          isClosed_eq (continuous_id.inner continuous_const) continuous_const |>.isOpen_compl
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z₁ hz₁_ne
      refine ⟨min r (ε / 4), lt_min hr (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun z hz => ?_⟩
      exact hsub (Metric.ball_subset_ball (min_le_left _ _) hz)
    obtain ⟨δ, hδ, hδ_lt, hδ_V⟩ := hδ_ex
    by_cases hv1 : inner ℝ z₁ v ≠ 0
    · refine ⟨z₁, Metric.ball_subset_ball (by linarith) hz₁_ball, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huV
      · exact hv1
      · exact hz₁_ne u huV
    · push Not at hv1
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let z := z₁ + (δ / (2 * ‖v‖)) • v
      have hz_d1 : dist z z₁ < δ := by
        rw [dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ.le (by linarith))]
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hvn.ne']
        linarith
      have hz_ball : z ∈ Metric.ball z₀ ε := by
        rw [Metric.mem_ball] at hz₁_ball ⊢
        calc dist z z₀ ≤ dist z z₁ + dist z₁ z₀ := dist_triangle z z₁ z₀
          _ < δ + ε / 2 := add_lt_add hz_d1 hz₁_ball
          _ < ε := by linarith
      refine ⟨z, hz_ball, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huV
      · dsimp only [z]
        rw [inner_add_left, hv1, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpos : 0 < δ / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
        exact hpos.ne'
      · exact hδ_V z (Metric.mem_ball.mpr hz_d1) u huV

-- Convex PLGen function equals a support function
lemma plGen_eq_suppFn_of_convex {F : W → ℝ} (hF : F ∈ PLGen W) (hconv : ConvexOn ℝ Set.univ F) :
    ∃ (S : Finset W) (hne : S.Nonempty), ∀ z : W, F z = suppFn S hne z := by
  obtain ⟨hcont, T, hT⟩ := hF
  let V : Finset W := ((T ×ˢ T).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)
  have hV : ∀ v ∈ V, v ≠ 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
  let S := T.filter (fun a => ∀ y : W, inner ℝ y a ≤ F y)
  have hgen_in_S : ∀ z : W, (∀ v ∈ V, inner ℝ z v ≠ 0) → ∃ a ∈ S, F z = inner ℝ z a := by
    intro z hz
    obtain ⟨aT, haT, haTeq⟩ := hT z
    have hloc_aT : ∃ r' : ℝ, 0 < r' ∧ ∀ v : W, ‖v‖ < r' → F (z + v) = inner ℝ (z + v) aT := by
      let T_bad := T.filter (fun b => b ≠ aT)
      have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ T_bad, 2 * ε ≤ |inner ℝ z b - F z| := by
        by_cases hbn : T_bad.Nonempty
        · let m := T_bad.inf' hbn (fun b => |inner ℝ z b - F z|)
          have hm : 0 < m := (Finset.lt_inf'_iff hbn).mpr fun b hb => by
            have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
            have hbne : b ≠ aT := (Finset.mem_filter.mp hb).2
            have hv_mem : b - aT ∈ V := Finset.mem_image.mpr
              ⟨(b, aT), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbT, haT⟩, hbne⟩, rfl⟩
            have hne0 := hz (b - aT) hv_mem
            rw [haTeq, ← inner_sub_right]
            exact abs_pos.mpr hne0
          refine ⟨m / 2, by linarith, fun b hb => ?_⟩
          have := Finset.inf'_le (f := fun x => |inner ℝ z x - F z|) hb
          linarith
        · exact ⟨1, zero_lt_one, fun b hb => absurd ⟨b, hb⟩ hbn⟩
      obtain ⟨ε, hε, hbad⟩ := hgap
      obtain ⟨r₁, hr₁, hfr₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) ε hε
      let M : ℝ := (∑ b ∈ T, ‖b‖) + 1
      have hM : 0 < M := by
        have : (0 : ℝ) ≤ ∑ b ∈ T, ‖b‖ := Finset.sum_nonneg fun b _ => norm_nonneg b
        linarith
      refine ⟨min r₁ (ε / M), lt_min hr₁ (div_pos hε hM), fun v hv => ?_⟩
      obtain ⟨b, hbT, hbeq⟩ := hT (z + v)
      have hv1 : ‖v‖ < r₁ := lt_of_lt_of_le hv (min_le_left _ _)
      have hv2 : ‖v‖ < ε / M := lt_of_lt_of_le hv (min_le_right _ _)
      have hfv : |F (z + v) - F z| < ε := by
        have := hfr₁ (show dist (z + v) z < r₁ by simpa [dist_eq_norm] using hv1)
        simpa [Real.dist_eq] using this
      have hnb : ‖b‖ < M := by
        have := Finset.single_le_sum (f := fun x => ‖x‖) (fun x _ => norm_nonneg x) hbT
        linarith
      have hiv : |inner ℝ v b| < ε := by
        calc |inner ℝ v b| ≤ ‖v‖ * ‖b‖ := abs_real_inner_le_norm v b
          _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left hnb.le (norm_nonneg v)
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hv2 hM
          _ = ε := div_mul_cancel₀ ε hM.ne'
      have hba : b = aT := by
        by_contra hne
        have hge := hbad b (Finset.mem_filter.mpr ⟨hbT, hne⟩)
        have heq2 : inner ℝ z b - F z = (F (z + v) - F z) - inner ℝ v b := by
          rw [hbeq, inner_add_left]; ring
        rw [heq2] at hge
        have htri := abs_sub (F (z + v) - F z) (inner ℝ v b)
        linarith
      rw [hba] at hbeq
      exact hbeq
    obtain ⟨r', hr', hloc'⟩ := hloc_aT
    have hle_all : ∀ y : W, inner ℝ y aT ≤ F y := by
      intro y
      by_cases hyz : y = z
      · subst hyz; exact haTeq.ge
      · have hpos_n : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
        let lam := min (1 / 2 : ℝ) (r' / (2 * ‖y - z‖))
        have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr' (by linarith))
        have hlam_lt1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hnorm_lt : ‖lam • (y - z)‖ < r' := by
          rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
          calc lam * ‖y - z‖ ≤ (r' / (2 * ‖y - z‖)) * ‖y - z‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_n.le
            _ = r' / 2 := by field_simp [hpos_n.ne']
            _ < r' := by linarith
        have heq_loc := hloc' (lam • (y - z)) hnorm_lt
        have hcomb : z + lam • (y - z) = (1 - lam) • z + lam • y := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have hcv := hconv.2 (Set.mem_univ z) (Set.mem_univ y) (by linarith : 0 ≤ 1 - lam)
          hlam_pos.le (by ring)
        rw [← hcomb, heq_loc, hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hcv
        simp only [smul_eq_mul] at hcv
        rw [haTeq] at hcv
        have hmul : lam * inner ℝ y aT ≤ lam * F y := by linarith
        exact le_of_mul_le_mul_left hmul hlam_pos
    exact ⟨aT, Finset.mem_filter.mpr ⟨haT, hle_all⟩, haTeq⟩
  obtain ⟨z_ex, _, hz_ex⟩ := exists_ball_not_orth V hV 0 zero_lt_one
  obtain ⟨a_ex, ha_ex, _⟩ := hgen_in_S z_ex hz_ex
  have hSne : S.Nonempty := ⟨a_ex, ha_ex⟩
  refine ⟨S, hSne, fun z₀ => ?_⟩
  apply le_antisymm
  · -- By density of generic points and continuity of F and suppFn S hSne
    by_contra hlt
    push Not at hlt
    let ε := (F z₀ - suppFn S hSne z₀) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ₁, hδ₁, hF₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z₀)) ε hε
    obtain ⟨δ₂, hδ₂, hS₂⟩ := Metric.continuousAt_iff.mp
      ((suppFn_continuous S hSne).continuousAt (x := z₀)) ε hε
    obtain ⟨z, hz_ball, hz_gen⟩ := exists_ball_not_orth V hV z₀ (lt_min hδ₁ hδ₂)
    obtain ⟨a, haS, haeq⟩ := hgen_in_S z hz_gen
    have hF_le : F z ≤ suppFn S hSne z := by
      rw [haeq]; exact Finset.le_sup' (f := fun x => inner ℝ z x) haS
    have h1 : |F z - F z₀| < ε := by
      simpa [Real.dist_eq] using hF₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left _ _))
    have h2 : |suppFn S hSne z - suppFn S hSne z₀| < ε := by
      simpa [Real.dist_eq] using hS₂ (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _))
    have h1' := (abs_lt.mp h1).1
    have h2' := (abs_lt.mp h2).2
    dsimp only [ε] at h1' h2'
    linarith
  · exact Finset.sup'_le _ _ fun a ha => (Finset.mem_filter.mp ha).2 z₀

-- Every PLGen function is a difference of two support functions!
lemma plGen_eq_sub_suppFn {f : W → ℝ} (hf : f ∈ PLGen W) :
    ∃ (S₁ S₂ : Finset W) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      ∀ z : W, f z = suppFn S₁ h₁ z - suppFn S₂ h₂ z := by
  obtain ⟨hcont, t, ht⟩ := hf
  -- ψ z := ∑ p ∈ t ×ˢ t, max 0 (inner z (p.1 - p.2))
  let P : Finset (W × W) := t ×ˢ t
  let ψ : W → ℝ := fun z => ∑ p ∈ P, max 0 (inner ℝ z (p.1 - p.2))
  have hψ_supp : ∃ (S₂ : Finset W) (h₂ : S₂.Nonempty), ∀ z : W, ψ z = suppFn S₂ h₂ z := by
    obtain ⟨S₂, h₂, heq⟩ := finset_sum_suppFn P (fun p => ({0, p.1 - p.2} : Finset W))
      (fun p _ => by simp)
    refine ⟨S₂, h₂, fun z => ?_⟩
    rw [← heq z]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [dif_pos hp]
    simp [suppFn]
  obtain ⟨S₂, h₂, hψ_eq⟩ := hψ_supp
  let F : W → ℝ := fun z => f z + ψ z
  have hF_PL : F ∈ PLGen W := by
    refine ⟨hcont.add (by
      have heq : ψ = suppFn S₂ h₂ := funext hψ_eq
      rw [heq]; exact suppFn_continuous S₂ h₂), t.image₂ (· + ·) S₂, fun z => ?_⟩
    obtain ⟨a, hat, ha⟩ := ht z
    obtain ⟨b, hbS, hb⟩ := Finset.exists_mem_eq_sup' h₂ (fun b => inner ℝ z b)
    refine ⟨a + b, Finset.mem_image₂.mpr ⟨a, hat, b, hbS, rfl⟩, ?_⟩
    dsimp only [F]
    rw [ha, hψ_eq z, inner_add_right]
    exact congrArg (inner ℝ z a + ·) hb
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    let d := y - x
    let g : ℝ → ℝ := fun s => F (x + s • d)
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
      let B : Finset ℝ := (P.filter (fun p => inner ℝ d (p.1 - p.2) ≠ 0)).image
        (fun p => -(inner ℝ x (p.1 - p.2)) / inner ℝ d (p.1 - p.2))
      have hL_sign : ∀ u v : ℝ, u < v → (∀ b ∈ B, ¬ (u < b ∧ b < v)) →
          ∀ p ∈ P, ∀ s ∈ Set.Ioo u v,
            (inner ℝ (x + ((u + v) / 2) • d) (p.1 - p.2) = 0 → inner ℝ (x + s • d) (p.1 - p.2) = 0) ∧
            (0 < inner ℝ (x + ((u + v) / 2) • d) (p.1 - p.2) → 0 < inner ℝ (x + s • d) (p.1 - p.2)) ∧
            (inner ℝ (x + ((u + v) / 2) • d) (p.1 - p.2) < 0 → inner ℝ (x + s • d) (p.1 - p.2) < 0) := by
        intro u v huv hno p hp s hs
        let A := inner ℝ x (p.1 - p.2)
        let K := inner ℝ d (p.1 - p.2)
        have hval : ∀ r : ℝ, inner ℝ (x + r • d) (p.1 - p.2) = A + r * K := fun r => by
          rw [inner_add_left, real_inner_smul_left]
        rw [hval ((u + v) / 2), hval s]
        by_cases hK : K = 0
        · simp [hK]
        · let root := -A / K
          have hrootB : root ∈ B := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hK⟩, rfl⟩
          have hroot_out : root ≤ u ∨ v ≤ root := by
            by_contra h
            push Not at h
            exact hno root hrootB h
          have hfactor : ∀ r : ℝ, A + r * K = K * (r - root) := fun r => by
            dsimp only [root]; field_simp [hK]; ring
          rw [hfactor ((u + v) / 2), hfactor s]
          have hmid_sub : (u + v) / 2 - root ≠ 0 := by rcases hroot_out with h | h <;> linarith
          refine ⟨fun h0 => ?_, fun hpos => ?_, fun hneg => ?_⟩
          · exfalso
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact hK h1
            · exact hmid_sub h2
          · rcases hroot_out with h | h
            · have hKpos : 0 < K := by nlinarith
              exact mul_pos hKpos (by linarith [hs.1])
            · have hKneg : K < 0 := by nlinarith
              exact mul_pos_of_neg_of_neg hKneg (by linarith [hs.2])
          · rcases hroot_out with h | h
            · have hKneg : K < 0 := by nlinarith
              exact mul_neg_of_neg_of_pos hKneg (by linarith [hs.1])
            · have hKpos : 0 < K := by nlinarith
              exact mul_neg_of_pos_of_neg hKpos (by linarith [hs.2])
      -- Helper: on any [u, v] with u < v and no breakpoint in (u, v), f(x + s•d) = inner(x + s•d) a₀
      have hf_const_piece : ∀ u v : ℝ, u < v → (∀ b ∈ B, ¬ (u < b ∧ b < v)) →
          ∃ a₀ ∈ t, ∀ s ∈ Set.Icc u v, f (x + s • d) = inner ℝ (x + s • d) a₀ := by
        intro u v huv hno
        let s₀ := (u + v) / 2
        have hs₀ : s₀ ∈ Set.Ioo u v := ⟨by dsimp only [s₀]; linarith, by dsimp only [s₀]; linarith⟩
        obtain ⟨a₀, ha₀t, ha₀eq⟩ := ht (x + s₀ • d)
        have hon_Ioo : ∀ s ∈ Set.Ioo u v, f (x + s • d) = inner ℝ (x + s • d) a₀ := by
          let U : Set ℝ := { s | f (x + s • d) ≠ inner ℝ (x + s • d) a₀ }
          let t_diff := t.filter (fun a => inner ℝ (x + s₀ • d) (a - a₀) ≠ 0)
          let Vset : Set ℝ := ⋂ a ∈ t_diff, { s | f (x + s • d) ≠ inner ℝ (x + s • d) a }
          have hU_open : IsOpen U :=
            (isClosed_eq (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
              ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)).isOpen_compl
          have hV_open : IsOpen Vset := isOpen_biInter_finset fun a _ =>
            (isClosed_eq (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
              ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)).isOpen_compl
          have hcov : Set.Ioo u v ⊆ U ∪ Vset := by
            intro s hs
            by_cases hU : s ∈ U
            · exact Or.inl hU
            · right
              have heq_s : f (x + s • d) = inner ℝ (x + s • d) a₀ :=
                not_not.mp hU
              simp only [Vset, Set.mem_iInter, Set.mem_ofPred_eq]
              intro a ha hfa
              have haT : a ∈ t := (Finset.mem_filter.mp ha).1
              have hne0 : inner ℝ (x + s₀ • d) (a - a₀) ≠ 0 := (Finset.mem_filter.mp ha).2
              have hne_s : inner ℝ (x + s • d) (a - a₀) ≠ 0 := by
                rcases lt_or_gt_of_ne hne0 with hneg | hpos
                · exact ((hL_sign u v huv hno (a, a₀) (Finset.mem_product.mpr ⟨haT, ha₀t⟩) s hs).2.2 hneg).ne
                · exact ((hL_sign u v huv hno (a, a₀) (Finset.mem_product.mpr ⟨haT, ha₀t⟩) s hs).2.1 hpos).ne'
              rw [inner_sub_right] at hne_s
              exact hne_s (by linarith)
          have hdisj : (Set.Ioo u v ∩ (U ∩ Vset)).Nonempty → False := by
            rintro ⟨s, hs, hsU, hsV⟩
            obtain ⟨a, hat, hfa⟩ := ht (x + s • d)
            by_cases ha0 : inner ℝ (x + s₀ • d) (a - a₀) = 0
            · have h0s := (hL_sign u v huv hno (a, a₀) (Finset.mem_product.mpr ⟨hat, ha₀t⟩) s hs).1 ha0
              rw [inner_sub_right] at h0s
              exact hsU (by rw [hfa]; linarith)
            · have ha_diff : a ∈ t_diff := Finset.mem_filter.mpr ⟨hat, ha0⟩
              simp only [Vset, Set.mem_iInter, Set.mem_ofPred_eq] at hsV
              exact hsV a ha_diff hfa
          have hs₀V : s₀ ∈ Set.Ioo u v ∩ Vset := by
            refine ⟨hs₀, ?_⟩
            simp only [Vset, Set.mem_iInter, Set.mem_ofPred_eq]
            intro a ha hfa
            have hne0 := (Finset.mem_filter.mp ha).2
            rw [inner_sub_right] at hne0
            exact hne0 (by linarith)
          intro s hs
          by_contra hne
          exact hdisj (isPreconnected_Ioo U Vset hU_open hV_open hcov ⟨s, hs, hne⟩ ⟨s₀, hs₀V⟩)
        refine ⟨a₀, ha₀t, fun s hs => ?_⟩
        -- Extend from (u, v) to [u, v] by continuity
        have hcl : closure (Set.Ioo u v) = Set.Icc u v := closure_Ioo huv.ne
        have hclosed : IsClosed { r : ℝ | f (x + r • d) = inner ℝ (x + r • d) a₀ } :=
          isClosed_eq (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
            ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
        have hsub : Set.Icc u v ⊆ { r : ℝ | f (x + r • d) = inner ℝ (x + r • d) a₀ } := by
          rw [← hcl]; exact hclosed.closure_subset_iff.mpr hon_Ioo
        exact hsub hs
      -- Helper: on any [u, v] with u < v and no breakpoint in (u, v), each max 0 (L_p(s)) is affine
      have hψ_piece : ∀ u v : ℝ, u < v → (∀ b ∈ B, ¬ (u < b ∧ b < v)) →
          ∀ p ∈ P, ∃ m c : ℝ, (∀ s ∈ Set.Icc u v, max 0 (inner ℝ (x + s • d) (p.1 - p.2)) = m * s + c) ∧
            (m = 0 ∨ m = inner ℝ d (p.1 - p.2)) := by
        intro u v huv hno p hp
        let s₀ := (u + v) / 2
        rcases lt_trichotomy (inner ℝ (x + s₀ • d) (p.1 - p.2)) 0 with hneg | hzero | hpos
        · refine ⟨0, 0, fun s hs => ?_, Or.inl rfl⟩
          have hle : inner ℝ (x + s • d) (p.1 - p.2) ≤ 0 := by
            have hon : ∀ r ∈ Set.Ioo u v, inner ℝ (x + r • d) (p.1 - p.2) ≤ 0 := fun r hr =>
              ((hL_sign u v huv hno p hp r hr).2.2 hneg).le
            have hcl : closure (Set.Ioo u v) = Set.Icc u v := closure_Ioo huv.ne
            have hclosed : IsClosed { r : ℝ | inner ℝ (x + r • d) (p.1 - p.2) ≤ 0 } :=
              isClosed_le ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const) continuous_const
            exact (hcl ▸ hclosed.closure_subset_iff.mpr hon) hs
          simp [max_eq_left hle]
        · refine ⟨0, 0, fun s hs => ?_, Or.inl rfl⟩
          have heq : inner ℝ (x + s • d) (p.1 - p.2) = 0 := by
            have hon : ∀ r ∈ Set.Ioo u v, inner ℝ (x + r • d) (p.1 - p.2) = 0 := fun r hr =>
              (hL_sign u v huv hno p hp r hr).1 hzero
            have hcl : closure (Set.Ioo u v) = Set.Icc u v := closure_Ioo huv.ne
            have hclosed : IsClosed { r : ℝ | inner ℝ (x + r • d) (p.1 - p.2) = 0 } :=
              isClosed_eq ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const) continuous_const
            exact (hcl ▸ hclosed.closure_subset_iff.mpr hon) hs
          simp [heq]
        · refine ⟨inner ℝ d (p.1 - p.2), inner ℝ x (p.1 - p.2), fun s hs => ?_, Or.inr rfl⟩
          have hge : 0 ≤ inner ℝ (x + s • d) (p.1 - p.2) := by
            have hon : ∀ r ∈ Set.Ioo u v, 0 ≤ inner ℝ (x + r • d) (p.1 - p.2) := fun r hr =>
              ((hL_sign u v huv hno p hp r hr).2.1 hpos).le
            have hcl : closure (Set.Ioo u v) = Set.Icc u v := closure_Ioo huv.ne
            have hclosed : IsClosed { r : ℝ | 0 ≤ inner ℝ (x + r • d) (p.1 - p.2) } :=
              isClosed_le continuous_const ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
            exact (hcl ▸ hclosed.closure_subset_iff.mpr hon) hs
          rw [max_eq_right hge, inner_add_left, real_inner_smul_left]; ring
      refine convexOn_Icc_of_piecewise_affine zero_le_one ?_ B ?_ ?_
      · exact (hF_PL.1.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      · intro u v _ huv _ hno
        obtain ⟨a₀, _, ha₀⟩ := hf_const_piece u v huv hno
        have hψ_all : ∀ p ∈ P, ∃ mc : ℝ × ℝ, ∀ s ∈ Set.Icc u v,
            max 0 (inner ℝ (x + s • d) (p.1 - p.2)) = mc.1 * s + mc.2 := fun p hp => by
          obtain ⟨m, c, hmc, _⟩ := hψ_piece u v huv hno p hp
          exact ⟨(m, c), hmc⟩
        choose mc hmc using fun (p : P) => hψ_all p.1 p.2
        refine ⟨inner ℝ d a₀ + ∑ p ∈ P, if h : p ∈ P then (mc ⟨p, h⟩).1 else 0,
          inner ℝ x a₀ + ∑ p ∈ P, if h : p ∈ P then (mc ⟨p, h⟩).2 else 0, fun s hs => ?_⟩
        dsimp only [g, F, ψ]
        rw [ha₀ s hs, inner_add_left, real_inner_smul_left]
        have hsum_eq : (∑ p ∈ P, max 0 (inner ℝ (x + s • d) (p.1 - p.2))) =
            (∑ p ∈ P, if h : p ∈ P then (mc ⟨p, h⟩).1 else 0) * s +
            ∑ p ∈ P, if h : p ∈ P then (mc ⟨p, h⟩).2 else 0 := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [dif_pos hp, dif_pos hp]
          exact hmc ⟨p, hp⟩ s hs
        rw [hsum_eq]; ring
      · -- Slope jump at any u ∈ B ∩ (0, 1)
        intro u _ _ _ m₁ c₁ m₂ c₂ δ hδ hleft hright
        -- Shrink δ to δ' > 0 avoiding all other breakpoints in B
        let B_other := B.filter (fun b => b ≠ u)
        have hδ'_ex : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ b ∈ B, ¬ (u - δ' < b ∧ b < u) ∧ ¬ (u < b ∧ b < u + δ') := by
          by_cases hbn : B_other.Nonempty
          · let dmin := B_other.inf' hbn (fun b => |b - u|)
            have hdmin : 0 < dmin := (Finset.lt_inf'_iff hbn).mpr fun b hb =>
              abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hb).2)
            refine ⟨min δ (dmin / 2), lt_min hδ (by linarith), min_le_left _ _, fun b hb => ?_⟩
            by_cases hbu : b = u
            · subst hbu; constructor <;> intro h <;> linarith
            · have hle : dmin ≤ |b - u| := Finset.inf'_le (f := fun x => |x - u|) (Finset.mem_filter.mpr ⟨hb, hbu⟩)
              have hmin : min δ (dmin / 2) ≤ dmin / 2 := min_le_right _ _
              constructor <;> intro ⟨h1, h2⟩
              · have : |b - u| = u - b := by rw [abs_of_neg (by linarith)]; ring
                linarith
              · have : |b - u| = b - u := abs_of_pos (by linarith)
                linarith
          · refine ⟨δ, hδ, le_rfl, fun b hb => ?_⟩
            have hbu : b = u := by
              by_contra hne; exact hbn ⟨b, Finset.mem_filter.mpr ⟨hb, hne⟩⟩
            subst hbu; constructor <;> intro h <;> linarith
        obtain ⟨δ', hδ', hδ'_le, hnoB⟩ := hδ'_ex
        obtain ⟨aL, haLt, haL⟩ := hf_const_piece (u - δ') u (by linarith) (fun b hb => (hnoB b hb).1)
        obtain ⟨aR, haRt, haR⟩ := hf_const_piece u (u + δ') (by linarith) (fun b hb => (hnoB b hb).2)
        have hcont_u : inner ℝ (x + u • d) aL = inner ℝ (x + u • d) aR := by
          have h1 := haL u ⟨by linarith, le_rfl⟩
          have h2 := haR u ⟨le_rfl, by linarith⟩
          linarith
        -- Compute left and right slopes via finite differences at u - δ' and u + δ'
        have hm₁_eq : m₁ * δ' = g u - g (u - δ') := by
          have h1 := hleft u ⟨by linarith, le_rfl⟩
          have h2 := hleft (u - δ') ⟨by linarith, by linarith⟩
          linarith
        have hm₂_eq : m₂ * δ' = g (u + δ') - g u := by
          have h1 := hright u ⟨le_rfl, by linarith⟩
          have h2 := hright (u + δ') ⟨by linarith, by linarith⟩
          linarith
        -- So (m₂ - m₁) * δ' = g (u + δ') + g (u - δ') - 2 * g u!
        suffices h2diff : 0 ≤ (g (u + δ') - g u) - (g u - g (u - δ')) by
          have hmul : 0 ≤ (m₂ - m₁) * δ' := by linarith
          have := nonneg_of_mul_nonneg_left hmul hδ'
          linarith
        have hf_diff : (f (x + (u + δ') • d) - f (x + u • d)) - (f (x + u • d) - f (x + (u - δ') • d)) =
            δ' * inner ℝ d (aR - aL) := by
          rw [haR (u + δ') ⟨by linarith, le_rfl⟩, haR u ⟨le_rfl, by linarith⟩,
            haL (u - δ') ⟨le_rfl, by linarith⟩]
          have h1 : inner ℝ (x + (u + δ') • d) aR - inner ℝ (x + u • d) aR = δ' * inner ℝ d aR := by
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
          have h2 : inner ℝ (x + u • d) aR - inner ℝ (x + (u - δ') • d) aL = δ' * inner ℝ d aL := by
            rw [← hcont_u, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
          rw [inner_sub_right]; linarith
        have hψ_term_nonneg : ∀ p ∈ P,
            0 ≤ (max 0 (inner ℝ (x + (u + δ') • d) (p.1 - p.2)) - max 0 (inner ℝ (x + u • d) (p.1 - p.2))) -
                (max 0 (inner ℝ (x + u • d) (p.1 - p.2)) - max 0 (inner ℝ (x + (u - δ') • d) (p.1 - p.2))) := by
          intro p _
          have hlin : inner ℝ (x + (u + δ') • d) (p.1 - p.2) + inner ℝ (x + (u - δ') • d) (p.1 - p.2) =
              2 * inner ℝ (x + u • d) (p.1 - p.2) := by
            rw [inner_add_left, inner_add_left, inner_add_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]; ring
          -- By convexity of max 0 ·: max 0 A + max 0 B ≥ 2 * max 0 ((A + B)/2)
          have hmax : 2 * max 0 (inner ℝ (x + u • d) (p.1 - p.2)) ≤
              max 0 (inner ℝ (x + (u + δ') • d) (p.1 - p.2)) + max 0 (inner ℝ (x + (u - δ') • d) (p.1 - p.2)) := by
            rcases le_total 0 (inner ℝ (x + u • d) (p.1 - p.2)) with h | h
            · rw [max_eq_right h]
              have h1 := le_max_right (0 : ℝ) (inner ℝ (x + (u + δ') • d) (p.1 - p.2))
              have h2 := le_max_right (0 : ℝ) (inner ℝ (x + (u - δ') • d) (p.1 - p.2))
              linarith
            · rw [max_eq_left h, mul_zero]
              have h1 := le_max_left (0 : ℝ) (inner ℝ (x + (u + δ') • d) (p.1 - p.2))
              have h2 := le_max_left (0 : ℝ) (inner ℝ (x + (u - δ') • d) (p.1 - p.2))
              linarith
          linarith
        have hψ_key : δ' * |inner ℝ d (aR - aL)| ≤
            (max 0 (inner ℝ (x + (u + δ') • d) (aR - aL)) - max 0 (inner ℝ (x + u • d) (aR - aL))) -
            (max 0 (inner ℝ (x + u • d) (aR - aL)) - max 0 (inner ℝ (x + (u - δ') • d) (aR - aL))) := by
          have h0 : inner ℝ (x + u • d) (aR - aL) = 0 := by rw [inner_sub_right]; linarith
          have hp1 : inner ℝ (x + (u + δ') • d) (aR - aL) = δ' * inner ℝ d (aR - aL) := by
            have := h0
            rw [inner_add_left, real_inner_smul_left] at this ⊢
            linarith
          have hm1 : inner ℝ (x + (u - δ') • d) (aR - aL) = -(δ' * inner ℝ d (aR - aL)) := by
            have := h0
            rw [inner_add_left, real_inner_smul_left] at this ⊢
            linarith
          rw [h0, hp1, hm1, max_self]
          rcases le_total 0 (inner ℝ d (aR - aL)) with h | h
          · rw [abs_of_nonneg h, max_eq_right (mul_nonneg hδ'.le h),
              max_eq_left (by nlinarith : -(δ' * inner ℝ d (aR - aL)) ≤ 0)]
            linarith
          · rw [abs_of_nonpos h, max_eq_left (by nlinarith : δ' * inner ℝ d (aR - aL) ≤ 0),
              max_eq_right (by nlinarith : 0 ≤ -(δ' * inner ℝ d (aR - aL)))]
            linarith
        have hψ_sum : δ' * |inner ℝ d (aR - aL)| ≤
            (ψ (x + (u + δ') • d) - ψ (x + u • d)) - (ψ (x + u • d) - ψ (x + (u - δ') • d)) := by
          have hrew : (ψ (x + (u + δ') • d) - ψ (x + u • d)) - (ψ (x + u • d) - ψ (x + (u - δ') • d)) =
              ∑ p ∈ P, ((max 0 (inner ℝ (x + (u + δ') • d) (p.1 - p.2)) - max 0 (inner ℝ (x + u • d) (p.1 - p.2))) -
                (max 0 (inner ℝ (x + u • d) (p.1 - p.2)) - max 0 (inner ℝ (x + (u - δ') • d) (p.1 - p.2)))) := by
            simp only [ψ, ← Finset.sum_sub_distrib]
          rw [hrew]
          exact hψ_key.trans (Finset.single_le_sum (a := (aR, aL)) hψ_term_nonneg
            (Finset.mem_product.mpr ⟨haRt, haLt⟩))
        dsimp only [g, F]
        have habs : -inner ℝ d (aR - aL) ≤ |inner ℝ d (aR - aL)| := neg_le_abs _
        nlinarith [hf_diff, hψ_sum, hδ']
    -- Apply hg_conv at 0 and 1 with weights a, b
    have hcv := hg_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, g] at hcv
    have h0 : x + (0 : ℝ) • d = x := by simp
    have h1 : x + (1 : ℝ) • d = y := by dsimp only [d]; simp
    have hb_eq : x + b • d = a • x + b • y := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; dsimp only [d]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [h0, h1, hb_eq] at hcv
    exact hcv
  obtain ⟨S₁, h₁, hF_eq⟩ := plGen_eq_suppFn_of_convex hF_PL hF_conv
  refine ⟨S₁, S₂, h₁, h₂, fun z => ?_⟩
  have h1 := hF_eq z
  have h2 := hψ_eq z
  dsimp only [F] at h1
  linarith

-- Polarization identity in any commutative ring
lemma finset_sum_pow_eq {R : Type*} [CommRing R] {d : ℕ} (s : Finset (Fin d)) (x : Fin d → R) :
    ∀ m : ℕ, (∑ i ∈ s, x i) ^ m =
      ∑ f : Fin m → Fin d, if (∀ k, f k ∈ s) then ∏ k : Fin m, x (f k) else 0 := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have h1 : (∑ f : Fin m → Fin d, (∑ i ∈ s, x i) * if ∀ k, f k ∈ s then ∏ k, x (f k) else 0) =
        ∑ p : Fin d × (Fin m → Fin d),
          if p.1 ∈ s ∧ (∀ k, p.2 k ∈ s) then x p.1 * ∏ k, x (p.2 k) else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : ∀ k, f k ∈ s
      · rw [if_pos hf, Finset.sum_mul]
        have h2 : (∑ j ∈ Finset.univ, if j ∈ s ∧ ∀ k, f k ∈ s then x j * ∏ k, x (f k) else 0) =
            ∑ j ∈ Finset.univ.filter (fun j => j ∈ s), x j * ∏ k, x (f k) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [hf]
        rw [h2]
        refine Finset.sum_congr (by ext j; simp) fun j _ => rfl
      · simp [hf]
    rw [h1]
    let e : (Fin d × (Fin m → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun k => f k.succ)
        left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (by ext k; simp)
        right_inv := fun f => by ext k; exact Fin.cases (by simp) (fun i => by simp) k }
    refine Fintype.sum_equiv e _ _ fun ⟨a, g⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

lemma polarization_id {R : Type*} [CommRing R] (d : ℕ) (x : Fin d → R) :
    ∑ s : Finset (Fin d), (-1 : R) ^ (d - s.card) * (∑ i ∈ s, x i) ^ d =
      (Nat.factorial d : R) * ∏ i : Fin d, x i := by
  have h1 : (∑ s : Finset (Fin d), (-1 : R) ^ (d - s.card) * (∑ i ∈ s, x i) ^ d) =
      ∑ f : Fin d → Fin d,
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s),
          (-1 : R) ^ (d - s.card)) * ∏ k : Fin d, x (f k) := by
    simp_rw [finset_sum_pow_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [h1]
  have hnot_surj : ∀ f : Fin d → Fin d, ¬ Function.Surjective f →
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s),
        (-1 : R) ^ (d - s.card)) = 0 := by
    intro f hns
    have hex : ∃ j₀ : Fin d, ∀ k, f k ≠ j₀ := by
      simpa [Function.Surjective] using hns
    obtain ⟨j₀, hj₀⟩ := hex
    let T := (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s)
    rw [← Finset.sum_filter_add_sum_filter_not T (fun s => j₀ ∈ s)]
    have hbij : (∑ s ∈ T.filter (fun s => j₀ ∈ s), (-1 : R) ^ (d - s.card)) =
        ∑ s ∈ T.filter (fun s => j₀ ∉ s), -((-1 : R) ^ (d - s.card)) := by
      symm
      refine Finset.sum_nbij (fun s => insert j₀ s) ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hsT, hsnot⟩ := Finset.mem_filter.mp hs
        have hfk := (Finset.mem_filter.mp hsT).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k =>
          Finset.mem_insert_of_mem (hfk k)⟩, Finset.mem_insert_self j₀ s⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1not := (Finset.mem_filter.mp hs₁).2
        have h2not := (Finset.mem_filter.mp hs₂).2
        have h1e : (insert j₀ s₁).erase j₀ = s₁ := Finset.erase_insert h1not
        have h2e : (insert j₀ s₂).erase j₀ = s₂ := Finset.erase_insert h2not
        dsimp only at heq
        rw [← h1e, ← h2e, heq]
      · intro s hs
        obtain ⟨hsT, hsin⟩ := Finset.mem_filter.mp hs
        have hfk := (Finset.mem_filter.mp hsT).2
        refine ⟨s.erase j₀, ?_, Finset.insert_erase hsin⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k =>
          Finset.mem_erase.mpr ⟨hj₀ k, hfk k⟩⟩, Finset.notMem_erase j₀ s⟩
      · intro s hs
        have hsnot : j₀ ∉ s := (Finset.mem_filter.mp hs).2
        have hcard_lt : s.card < d := by
          have hss : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun heq => hsnot (heq ▸ Finset.mem_univ j₀))
          simpa using Finset.card_lt_card hss
        rw [Finset.card_insert_of_notMem hsnot]
        have heq_sub : d - s.card = (d - (s.card + 1)) + 1 := by omega
        rw [heq_sub, pow_succ, mul_neg_one, neg_neg]
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  have hsurj : ∀ f : Fin d → Fin d, Function.Surjective f →
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s),
        (-1 : R) ^ (d - s.card)) * ∏ k : Fin d, x (f k) = ∏ i : Fin d, x i := by
    intro f hfs
    have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        ext j
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨k, rfl⟩ := hfs j
        exact h k
      · rintro rfl k; exact Finset.mem_univ _
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hfs, hfs⟩
    exact Fintype.prod_bijective f hbij _ _ (fun _ => rfl)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin d → Fin d => Function.Surjective f)]
  have hzero : (∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin d => ¬ Function.Surjective f),
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s), (-1 : R) ^ (d - s.card)) *
        ∏ k : Fin d, x (f k)) = 0 :=
    Finset.sum_eq_zero fun f hf => by rw [hnot_surj f (Finset.mem_filter.mp hf).2, zero_mul]
  rw [hzero, add_zero]
  have hconst : (∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin d => Function.Surjective f),
      (∑ s ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => ∀ k, f k ∈ s), (-1 : R) ^ (d - s.card)) *
        ∏ k : Fin d, x (f k)) =
      ∑ _f ∈ Finset.univ.filter (fun f : Fin d → Fin d => Function.Surjective f), ∏ i : Fin d, x i :=
    Finset.sum_congr rfl fun f hf => hsurj f (Finset.mem_filter.mp hf).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Card of surjective functions Fin d → Fin d equals d!
  have hcard : (Finset.univ.filter (fun f : Fin d → Fin d => Function.Surjective f)).card = Nat.factorial d := by
    have hbij_card : (Finset.univ.filter (fun f : Fin d → Fin d => Function.Surjective f)).card =
        Fintype.card (Equiv.Perm (Fin d)) := by
      symm
      rw [← Finset.card_univ]
      refine Finset.card_nbij (fun e : Equiv.Perm (Fin d) => (e : Fin d → Fin d)) ?_ ?_ ?_
      · intro e _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.surjective⟩
      · intro e₁ _ e₂ _ heq
        exact Equiv.ext (congrFun heq)
      · intro f hf
        have hfs := (Finset.mem_filter.mp hf).2
        have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hfs, hfs⟩
        exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    rw [hbij_card, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

private def SpanSuppPow (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (d : ℕ) :
    Submodule ℝ (PLAlg W) :=
  Submodule.span ℝ { g : PLAlg W | ∃ (S : Finset W) (hne : S.Nonempty), g = (suppFnAlg S hne) ^ d }

lemma prod_suppFn_mem_spanSuppPow (d : ℕ) (S : Fin d → Finset W) (hS : ∀ i, (S i).Nonempty) :
    (∏ i : Fin d, suppFnAlg (S i) (hS i)) ∈ SpanSuppPow W d := by
  cases d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine Submodule.subset_span ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
  | succ d =>
    have hpol := polarization_id (d + 1) (fun i => suppFnAlg (S i) (hS i))
    have hfact_ne : ((Nat.factorial (d + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
    have hsum_mem : (∑ s : Finset (Fin (d + 1)),
        (-1 : PLAlg W) ^ (d + 1 - s.card) * (∑ i ∈ s, suppFnAlg (S i) (hS i)) ^ (d + 1)) ∈
        SpanSuppPow W (d + 1) := by
      refine Submodule.sum_mem _ fun s _ => ?_
      have hsign : (-1 : PLAlg W) ^ (d + 1 - s.card) = algebraMap ℝ (PLAlg W) ((-1 : ℝ) ^ (d + 1 - s.card)) := by
        rw [map_pow, map_neg, map_one]
      rw [hsign, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hs : s.Nonempty
      · obtain ⟨T, hT, hTeq⟩ := finset_sum_suppFn s S (fun i _ => hS i)
        have hsum_eq : (∑ i ∈ s, suppFnAlg (S i) (hS i)) = suppFnAlg T hT := by
          apply Subtype.ext; funext z
          rw [plAlg_sum_val]
          change _ = suppFn T hT z
          rw [← hTeq z]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [dif_pos hi]; rfl
        rw [hsum_eq]
        exact Submodule.subset_span ⟨T, hT, rfl⟩
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        rw [hse, Finset.sum_empty, zero_pow (Nat.succ_ne_zero d)]
        exact Submodule.zero_mem _
    rw [hpol] at hsum_mem
    have hsmul : ((Nat.factorial (d + 1) : ℕ) : PLAlg W) * ∏ i : Fin (d + 1), suppFnAlg (S i) (hS i) =
        ((Nat.factorial (d + 1) : ℕ) : ℝ) • ∏ i : Fin (d + 1), suppFnAlg (S i) (hS i) := by
      rw [← map_natCast (algebraMap ℝ (PLAlg W)), Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsmul] at hsum_mem
    have hinv := Submodule.smul_mem _ (((Nat.factorial (d + 1) : ℕ) : ℝ)⁻¹) hsum_mem
    rwa [smul_smul, inv_mul_cancel₀ hfact_ne, one_smul] at hinv

lemma projDeg_mem_spanSuppPow (h : PLAlg W) : ∀ d : ℕ, projDeg d h ∈ SpanSuppPow W d := by
  rcases h with ⟨h, hh⟩
  induction hh using Algebra.adjoin_induction with
  | mem f hf =>
    intro d
    have hf1 : (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) ∈ Homog W 1 := gen_mem_homog1 hf
    by_cases hd : d = 1
    · subst hd
      have hp : projDeg 1 (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = ⟨f, Algebra.subset_adjoin hf⟩ := by
        simpa [projDeg] using projDeg_of_homog hf1 1
      rw [hp]
      obtain ⟨S₁, S₂, h₁, h₂, heq⟩ := plGen_eq_sub_suppFn hf
      have hsub : (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = suppFnAlg S₁ h₁ - suppFnAlg S₂ h₂ := by
        apply Subtype.ext; funext z; exact heq z
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨S₁, h₁, by simp⟩)
        (Submodule.subset_span ⟨S₂, h₂, by simp⟩)
    · have hp : projDeg d (⟨f, Algebra.subset_adjoin hf⟩ : PLAlg W) = 0 := by
        simpa [projDeg, hd] using projDeg_of_homog hf1 d
      rw [hp]; exact Submodule.zero_mem _
  | algebraMap r =>
    intro d
    have hreq : (⟨(algebraMap ℝ (W → ℝ)) r, algebraMap_mem _ r⟩ : PLAlg W) = algebraMap ℝ (PLAlg W) r :=
      Subtype.ext rfl
    rw [hreq]
    have hr0 : algebraMap ℝ (PLAlg W) r ∈ Homog W 0 := algebraMap_mem_homog0 r
    by_cases hd : d = 0
    · subst hd
      have hp : projDeg 0 (algebraMap ℝ (PLAlg W) r) = algebraMap ℝ (PLAlg W) r := by
        simpa [projDeg] using projDeg_of_homog hr0 0
      rw [hp, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨{0}, Finset.singleton_nonempty 0, by simp⟩)
    · have hp : projDeg d (algebraMap ℝ (PLAlg W) r) = 0 := by
        simpa [projDeg, hd] using projDeg_of_homog hr0 d
      rw [hp]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    intro d
    have hadd : (⟨x + y, add_mem hx hy⟩ : PLAlg W) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, map_add]
    exact Submodule.add_mem _ (ihx d) (ihy d)
  | mul x y hx hy ihx ihy =>
    intro d
    have hmul : (⟨x * y, mul_mem hx hy⟩ : PLAlg W) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hmul, projDeg_mul_eq_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    -- Show product of an element of SpanSuppPow W i and SpanSuppPow W (d - i) lies in SpanSuppPow W d
    have hbi : ∀ a ∈ SpanSuppPow W i, ∀ b ∈ SpanSuppPow W (d - i), a * b ∈ SpanSuppPow W d := by
      intro a ha b hb
      refine Submodule.span_induction (p := fun a _ => a * b ∈ SpanSuppPow W d) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨S₁, h₁, rfl⟩
        refine Submodule.span_induction (p := fun b _ => (suppFnAlg S₁ h₁) ^ i * b ∈ SpanSuppPow W d)
          ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨S₂, h₂, rfl⟩
          let T : Fin d → Finset W := fun k => if k.val < i then S₁ else S₂
          have hT : ∀ k, (T k).Nonempty := fun k => by dsimp only [T]; split_ifs <;> assumption
          have hprod : (suppFnAlg S₁ h₁) ^ i * (suppFnAlg S₂ h₂) ^ (d - i) =
              ∏ k : Fin d, suppFnAlg (T k) (hT k) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin d => k.val < i)]
            congr 1
            · have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin d => k.val < i), suppFnAlg (T k) (hT k)) =
                  ∏ _k ∈ Finset.univ.filter (fun k : Fin d => k.val < i), suppFnAlg S₁ h₁ :=
                Finset.prod_congr rfl fun k hk => by
                  have hlt : k.val < i := (Finset.mem_filter.mp hk).2
                  apply Subtype.ext; funext z; simp [T, hlt, suppFnAlg]
              rw [h1, Finset.prod_const]
              congr 1
              have hcard : (Finset.univ.filter (fun k : Fin d => k.val < i)).card = i := by
                have hbij : (Finset.univ.filter (fun k : Fin d => k.val < i)).card = (Finset.range i).card := by
                  refine Finset.card_nbij (fun k : Fin d => k.val) ?_ ?_ ?_
                  · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                  · intro k₁ _ k₂ _ heq; exact Fin.ext heq
                  · intro m hm
                    have hmi : m < i := Finset.mem_range.mp hm
                    exact ⟨⟨m, lt_of_lt_of_le hmi hid⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
                rw [hbij, Finset.card_range]
              exact hcard.symm
            · have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.val < i), suppFnAlg (T k) (hT k)) =
                  ∏ _k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.val < i), suppFnAlg S₂ h₂ :=
                Finset.prod_congr rfl fun k hk => by
                  have hge : ¬ k.val < i := (Finset.mem_filter.mp hk).2
                  apply Subtype.ext; funext z; simp [T, hge, suppFnAlg]
              rw [h2, Finset.prod_const]
              congr 1
              have hcard : (Finset.univ.filter (fun k : Fin d => ¬ k.val < i)).card = d - i := by
                have htot : (Finset.univ.filter (fun k : Fin d => k.val < i)).card +
                    (Finset.univ.filter (fun k : Fin d => ¬ k.val < i)).card = (Finset.univ : Finset (Fin d)).card := by
                  simpa using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
                    (fun k : Fin d => k.val < i) (fun _ => (1 : ℕ))
                have hc1 : (Finset.univ.filter (fun k : Fin d => k.val < i)).card = i := by
                  have hbij : (Finset.univ.filter (fun k : Fin d => k.val < i)).card = (Finset.range i).card := by
                    refine Finset.card_nbij (fun k : Fin d => k.val) ?_ ?_ ?_
                    · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                    · intro k₁ _ k₂ _ heq; exact Fin.ext heq
                    · intro m hm
                      have hmi : m < i := Finset.mem_range.mp hm
                      exact ⟨⟨m, lt_of_lt_of_le hmi hid⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
                  rw [hbij, Finset.card_range]
                simp only [Finset.card_univ, Fintype.card_fin] at htot
                omega
              exact hcard.symm
          rw [hprod]
          exact prod_suppFn_mem_spanSuppPow d T hT
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro b₁ b₂ _ _ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
        · intro r b₁ _ ih₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih₁
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a₁ a₂ _ _ ih₁ ih₂; rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
      · intro r a₁ _ ih₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih₁
    exact hbi _ (ihx i) _ (ihy (d - i))

lemma homog_mem_spanSuppPow {d : ℕ} {h : PLAlg W} (hh : h ∈ Homog W d) :
    h ∈ SpanSuppPow W d := by
  have hp : projDeg d h = h := by simpa [projDeg] using projDeg_of_homog hh d
  rw [← hp]
  exact projDeg_mem_spanSuppPow h d

end Part1

/- ### Part 4: Polytope volume, Weyl-Minkowski, Pyramid Volume Formula, and Minkowski Balancing -/

section Part4

private def polytope {k : ℕ} (S : Finset (E k)) : Set (E k) :=
  convexHull ℝ (S : Set (E k))

private noncomputable def polyVol {k : ℕ} (S : Finset (E k)) : ℝ :=
  (volume (polytope S)).toReal

lemma polytope_isCompact {k : ℕ} (S : Finset (E k)) : IsCompact (polytope S) :=
  S.finite_toSet.isCompact_convexHull ℝ

lemma polytope_measure_lt_top {k : ℕ} (S : Finset (E k)) : volume (polytope S) < ⊤ :=
  (polytope_isCompact S).measure_lt_top

lemma polyVol_nonneg {k : ℕ} (S : Finset (E k)) : 0 ≤ polyVol S :=
  ENNReal.toReal_nonneg

lemma polyVol_zero (S : Finset (E 0)) (hne : S.Nonempty) : polyVol S = 1 := by
  have huniv : polytope S = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨a, ha⟩ := hne
    have hxa : x = a := Subsingleton.elim x a
    rw [hxa]
    exact subset_convexHull ℝ (S : Set (E 0)) (Finset.mem_coe.mpr ha)
  have hpar : parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ) = (Set.univ : Set (E 0)) := by
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [mem_parallelepiped_iff]
    refine ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
    exact Subsingleton.elim _ _
  unfold polyVol
  rw [huniv, ← hpar, (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
  simp

lemma polyVol_translate {k : ℕ} (S : Finset (E k)) (v : E k) :
    polyVol (S.image (· + v)) = polyVol S := by
  unfold polyVol polytope
  have hcoe : ((S.image (· + v) : Finset (E k)) : Set (E k)) =
      (AffineEquiv.constVAdd ℝ (E k) v).toAffineMap '' (S : Set (E k)) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap,
      AffineEquiv.constVAdd_apply, vadd_eq_add]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm v a⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm a v⟩
  rw [hcoe, ← AffineMap.image_convexHull]
  have himg : (AffineEquiv.constVAdd ℝ (E k) v).toAffineMap '' convexHull ℝ (S : Set (E k)) =
      (fun x : E k => (-v) + x) ⁻¹' convexHull ℝ (S : Set (E k)) := by
    ext x
    simp only [Set.mem_image, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
      vadd_eq_add, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨(-v) + x, hx, by abel⟩
  rw [himg, MeasureTheory.measure_preimage_add]

lemma polyVol_eq_zero_of_finrank_lt {k : ℕ} {S : Finset (E k)}
    (h : Module.finrank ℝ (vectorSpan ℝ (S : Set (E k))) < k) : polyVol S = 0 := by
  unfold polyVol
  have hsub : polytope S ⊆ (affineSpan ℝ (S : Set (E k)) : Set (E k)) :=
    convexHull_subset_affineSpan (S : Set (E k))
  have hne_top : affineSpan ℝ (S : Set (E k)) ≠ ⊤ := by
    intro htop
    have hdir : (affineSpan ℝ (S : Set (E k))).direction = ⊤ := by
      rw [htop]; exact AffineSubspace.direction_top ℝ (E k) (E k)
    rw [direction_affineSpan] at hdir
    rw [hdir, finrank_top, finrank_euclideanSpace_fin] at h
    exact lt_irrefl k h
  have hzero : volume (affineSpan ℝ (S : Set (E k)) : Set (E k)) = 0 :=
    Measure.addHaar_affineSubspace volume _ hne_top
  have hle : volume (polytope S) = 0 := le_antisymm ((measure_mono hsub).trans hzero.le) bot_le
  rw [hle, ENNReal.toReal_zero]

lemma inner_le_suppFn_of_mem_polytope {k : ℕ} {S : Finset (E k)} (hne : S.Nonempty)
    {x : E k} (hx : x ∈ polytope S) (v : E k) : inner ℝ v x ≤ suppFn S hne v := by
  have hsub : polytope S ⊆ { y : E k | inner ℝ v y ≤ suppFn S hne v } := by
    refine (convex_halfSpace_le (innerSL ℝ v).toLinearMap.isLinear (suppFn S hne v)).convexHull_subset_iff.mpr ?_
    intro a ha
    exact Finset.le_sup' (f := fun b => inner ℝ v b) (Finset.mem_coe.mp ha)
  exact hsub hx

lemma inner_eq_suppFn_of_mem_face_polytope {k : ℕ} {S : Finset (E k)} (hne : S.Nonempty)
    (v : E k) {y : E k} (hy : y ∈ polytope (suppFnFace S hne v)) :
    inner ℝ v y = suppFn S hne v := by
  have hsub : polytope (suppFnFace S hne v) ⊆ { z : E k | inner ℝ v z = suppFn S hne v } := by
    have hconv : Convex ℝ { z : E k | inner ℝ v z = suppFn S hne v } := by
      intro x hx y hy a b _ _ hab
      show inner ℝ v (a • x + b • y) = suppFn S hne v
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
      rw [← add_mul, hab, one_mul]
    refine hconv.convexHull_subset_iff.mpr fun a ha => (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  exact hsub hy

lemma mem_face_polytope_of_inner_eq {k : ℕ} {S : Finset (E k)} (hne : S.Nonempty)
    (v : E k) {y : E k} (hy : y ∈ polytope S) (heq : inner ℝ v y = suppFn S hne v) :
    y ∈ polytope (suppFnFace S hne v) := by
  rw [polytope, _root_.convexHull_eq] at hy
  obtain ⟨ι, t, w, z, hw0, hwsum, hzS, rfl⟩ := hy
  have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
    rw [Finset.centerMass, hwsum, inv_one, one_smul]
  rw [hcm] at heq ⊢
  have hsum_zero : ∑ i ∈ t, w i * (suppFn S hne v - inner ℝ v (z i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum, one_mul]
    have hlin : inner ℝ v (∑ i ∈ t, w i • z i) = ∑ i ∈ t, w i * inner ℝ v (z i) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
    linarith
  have hterm_nonneg : ∀ i ∈ t, 0 ≤ w i * (suppFn S hne v - inner ℝ v (z i)) := by
    intro i hi
    have hle : inner ℝ v (z i) ≤ suppFn S hne v :=
      Finset.le_sup' (f := fun a => inner ℝ v a) (Finset.mem_coe.mp (hzS i hi))
    exact mul_nonneg (hw0 i hi) (by linarith)
  have hzero_each : ∀ i ∈ t, w i * (suppFn S hne v - inner ℝ v (z i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  let t' := t.filter (fun i => w i ≠ 0)
  have hwsum' : ∑ i ∈ t', w i = 1 := by
    rw [← hwsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    exact not_not.mp (fun hne0 => hnot (Finset.mem_filter.mpr ⟨hi, hne0⟩))
  have hsum_eq : ∑ i ∈ t, w i • z i = t'.centerMass w z := by
    rw [Finset.centerMass, hwsum', inv_one, one_smul]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    have hwi0 : w i = 0 := not_not.mp (fun hne0 => hnot (Finset.mem_filter.mpr ⟨hi, hne0⟩))
    rw [hwi0, zero_smul]
  rw [hsum_eq]
  refine Finset.centerMass_mem_convexHull t' (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
    (by linarith) fun i hi => ?_
  obtain ⟨hit, hwine⟩ := Finset.mem_filter.mp hi
  have hz_eq : inner ℝ v (z i) = suppFn S hne v := by
    rcases mul_eq_zero.mp (hzero_each i hit) with h1 | h2
    · exact absurd h1 hwine
    · linarith
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hzS i hit), hz_eq⟩)

-- Orthogonal hyperplane isometry `orthIso w : E k →ₗᵢ[ℝ] E (k + 1)`
private noncomputable def orthSubspace {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) : Submodule ℝ (E (k + 1)) :=
  (ℝ ∙ w.val)ᗮ

lemma sphere_norm_eq_one {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) : ‖w.val‖ = 1 := by
  have := Metric.mem_sphere.mp w.property
  rwa [dist_zero_right] at this

lemma sphere_ne_zero {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) : w.val ≠ 0 := by
  intro h; have := sphere_norm_eq_one w; simp [h] at this

lemma orthSubspace_finrank {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    Module.finrank ℝ (orthSubspace w) = k := by
  have h1 : Module.finrank ℝ (ℝ ∙ w.val) + Module.finrank ℝ (orthSubspace w) =
      Module.finrank ℝ (E (k + 1)) := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w.val)
  rw [finrank_span_singleton (sphere_ne_zero w), finrank_euclideanSpace_fin] at h1
  omega

private noncomputable def orthIso {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    E k →ₗᵢ[ℝ] E (k + 1) :=
  (orthSubspace w).subtypeₗᵢ.comp
    (((stdOrthonormalBasis ℝ (orthSubspace w)).reindex (finCongr (orthSubspace_finrank w))).repr.symm.toLinearIsometry)

lemma orthIso_mem_orthSubspace {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) (u : E k) :
    orthIso w u ∈ orthSubspace w :=
  (((stdOrthonormalBasis ℝ (orthSubspace w)).reindex (finCongr (orthSubspace_finrank w))).repr.symm u).property

lemma inner_orthIso {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) (u : E k) :
    inner ℝ w.val (orthIso w u) = 0 := by
  have hmem := orthIso_mem_orthSubspace w u
  rw [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  exact hmem

lemma orthIso_adjoint_self {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    LinearMap.adjoint (orthIso w).toLinearMap w.val = 0 := by
  refine ext_inner_left ℝ fun u => ?_
  rw [LinearMap.adjoint_inner_right, inner_zero_right, real_inner_comm]
  exact inner_orthIso w u

lemma orthIso_adjoint_comp {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) (u : E k) :
    LinearMap.adjoint (orthIso w).toLinearMap (orthIso w u) = u := by
  refine ext_inner_left ℝ fun v => ?_
  rw [LinearMap.adjoint_inner_right]
  exact (orthIso w).inner_map_map v u

lemma orthIso_surj_orthSubspace {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1)
    {z : E (k + 1)} (hz : z ∈ orthSubspace w) :
    ∃ u : E k, orthIso w u = z := by
  let b := (stdOrthonormalBasis ℝ (orthSubspace w)).reindex (finCongr (orthSubspace_finrank w))
  refine ⟨b.repr ⟨z, hz⟩, ?_⟩
  change (b.repr.symm (b.repr ⟨z, hz⟩) : E (k + 1)) = z
  simp

lemma orthIso_decomp {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) (z : E (k + 1)) :
    z = inner ℝ w.val z • w.val + orthIso w (LinearMap.adjoint (orthIso w).toLinearMap z) := by
  have hz' : z - inner ℝ w.val z • w.val ∈ orthSubspace w := by
    rw [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_norm_eq_one w]
    ring
  obtain ⟨u, hu⟩ := orthIso_surj_orthSubspace w hz'
  have hz_eq : z = inner ℝ w.val z • w.val + orthIso w u := by rw [hu]; abel
  have hu_eq : LinearMap.adjoint (orthIso w).toLinearMap z = u := by
    rw [hz_eq, map_add, map_smul, orthIso_adjoint_self, smul_zero, zero_add, orthIso_adjoint_comp]
  rw [hu_eq]
  exact hz_eq

private noncomputable def splitEquiv {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    WithLp 2 (ℝ × E k) ≃ₗᵢ[ℝ] E (k + 1) where
  toFun p := (WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2
  map_add' p q := by
    change ((WithLp.ofLp p).1 + (WithLp.ofLp q).1) • w.val +
      orthIso w ((WithLp.ofLp p).2 + (WithLp.ofLp q).2) = _
    rw [add_smul, map_add]; abel
  map_smul' r p := by
    change (r * (WithLp.ofLp p).1) • w.val + orthIso w (r • (WithLp.ofLp p).2) = _
    rw [mul_smul, map_smul, smul_add]; rfl
  invFun z := WithLp.toLp 2 (inner ℝ w.val z, LinearMap.adjoint (orthIso w).toLinearMap z)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change inner ℝ w.val ((WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2) = (WithLp.ofLp p).1
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_norm_eq_one w,
        inner_orthIso, add_zero, one_pow, mul_one]
    · change LinearMap.adjoint (orthIso w).toLinearMap ((WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2) = (WithLp.ofLp p).2
      rw [map_add, map_smul, orthIso_adjoint_self, smul_zero, zero_add, orthIso_adjoint_comp]
  right_inv z := by
    exact (orthIso_decomp w z).symm
  norm_map' p := by
    have hsq : ‖(WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, inner_orthIso, mul_zero, mul_zero, add_zero,
        norm_smul, sphere_norm_eq_one w, mul_one, (orthIso w).norm_map]
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    change ‖(WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2‖ = ‖p‖
    nlinarith [norm_nonneg ((WithLp.ofLp p).1 • w.val + orthIso w (WithLp.ofLp p).2), norm_nonneg p]

private noncomputable def splitMeasEquiv {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    (ℝ × E k) ≃ᵐ E (k + 1) :=
  (MeasurableEquiv.toLp 2 (ℝ × E k)).trans (splitEquiv w).toHomeomorph.toMeasurableEquiv

lemma splitMeasEquiv_apply {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) (p : ℝ × E k) :
    splitMeasEquiv w p = p.1 • w.val + orthIso w p.2 := rfl

lemma splitMeasEquiv_measurePreserving {k : ℕ} (w : Metric.sphere (0 : E (k + 1)) 1) :
    MeasurePreserving (splitMeasEquiv w) (volume.prod volume) volume :=
  (splitEquiv w).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (E k))

-- Facet volume and candidate facet directions
private noncomputable def facetVol {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) : ℝ :=
  polyVol ((suppFnFace S hne w.val).image (LinearMap.adjoint (orthIso w).toLinearMap))

private def facetCand {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) :
    Set (Metric.sphere (0 : E (k + 1)) 1) :=
  { w | Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) = k }

lemma vectorSpan_face_le_orthSubspace {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) :
    vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1))) ≤ orthSubspace w := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro x ⟨a, ha, b, hb, rfl⟩
  change a - b ∈ orthSubspace w
  rw [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
  rw [(Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2, (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2,
    sub_self]

lemma finrank_vectorSpan_face_le {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) :
    Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) ≤ k := by
  calc Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1))))
      ≤ Module.finrank ℝ (orthSubspace w) :=
        Submodule.finrank_mono (vectorSpan_face_le_orthSubspace S hne w)
    _ = k := orthSubspace_finrank w

lemma facetVol_eq_zero_of_not_mem_facetCand {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    {w : Metric.sphere (0 : E (k + 1)) 1} (hw : w ∉ facetCand S hne) :
    facetVol S hne w = 0 := by
  have hlt : Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) < k :=
    lt_of_le_of_ne (finrank_vectorSpan_face_le S hne w) hw
  refine polyVol_eq_zero_of_finrank_lt ?_
  have hmap : vectorSpan ℝ (((suppFnFace S hne w.val).image (LinearMap.adjoint (orthIso w).toLinearMap) :
      Finset (E k)) : Set (E k)) ≤
      Submodule.map (LinearMap.adjoint (orthIso w).toLinearMap)
        (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) := by
    rw [Finset.coe_image, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, vsub_mem_vectorSpan ℝ ha hb, map_sub _ a b⟩
  exact lt_of_le_of_lt ((Submodule.finrank_mono hmap).trans (Submodule.finrank_map_le _ _)) hlt

lemma unit_vectors_in_dim_one_finite {k : ℕ} (V : Submodule ℝ (E (k + 1)))
    (hV : Module.finrank ℝ V = k) :
    { w : Metric.sphere (0 : E (k + 1)) 1 | V ≤ orthSubspace w }.Finite := by
  have horth_dim : Module.finrank ℝ Vᗮ = 1 := by
    have h := V.finrank_add_finrank_orthogonal
    rw [hV, finrank_euclideanSpace_fin] at h
    omega
  have hne_bot : Vᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at horth_dim; omega
  obtain ⟨u₀, hu₀V, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let w₀ : E (k + 1) := ‖u₀‖⁻¹ • u₀
  have hw₀V : w₀ ∈ Vᗮ := Vᗮ.smul_mem _ hu₀V
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp only [w₀]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀ne)]
  have hspan : ℝ ∙ w₀ = Vᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hw₀V
    · rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hw₀_norm; norm_num at hw₀_norm), horth_dim]
  refine (Set.Finite.insert (⟨w₀, Metric.mem_sphere.mpr (by simpa using hw₀_norm)⟩ : Metric.sphere (0 : E (k + 1)) 1)
    (Set.finite_singleton ⟨-w₀, Metric.mem_sphere.mpr (by simpa using hw₀_norm)⟩)).subset ?_
  intro w hw
  have hwV : w.val ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have h1 := hw hv
    rw [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left] at h1
    exact h1
  rw [← hspan, Submodule.mem_span_singleton] at hwV
  obtain ⟨c, hc⟩ := hwV
  have hc_abs : |c| = 1 := by
    have h1 := sphere_norm_eq_one w
    rw [← hc, norm_smul, Real.norm_eq_abs, hw₀_norm, mul_one] at h1
    exact h1
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
  · left; apply Subtype.ext; simpa using hc.symm
  · right; apply Subtype.ext; simpa using hc.symm

lemma facetCand_finite {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) :
    (facetCand S hne).Finite := by
  let P : Finset (Finset (E (k + 1))) :=
    S.powerset.filter (fun T => Module.finrank ℝ (vectorSpan ℝ (T : Set (E (k + 1)))) = k)
  have hsub : facetCand S hne ⊆ ⋃ T ∈ (P : Set (Finset (E (k + 1)))),
      { w : Metric.sphere (0 : E (k + 1)) 1 | vectorSpan ℝ (T : Set (E (k + 1))) ≤ orthSubspace w } := by
    intro w hw
    refine Set.mem_biUnion ?_ (vectorSpan_face_le_orthSubspace S hne w)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hw⟩)
  refine (P.finite_toSet.biUnion fun T hT => ?_).subset hsub
  exact unit_vectors_in_dim_one_finite (vectorSpan ℝ (T : Set (E (k + 1))))
    (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2

lemma facetVol_support_finite {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) :
    (Function.support (fun w : Metric.sphere (0 : E (k + 1)) 1 => suppFn S hne w.val * facetVol S hne w)).Finite := by
  refine (facetCand_finite S hne).subset fun w hw => ?_
  by_contra hnot
  have hz : facetVol S hne w = 0 := facetVol_eq_zero_of_not_mem_facetCand hne hnot
  exact hw (by simp [hz])

lemma polyVol_orthIso_indep {k : ℕ} (w₁ w₂ : Metric.sphere (0 : E (k + 1)) 1)
    (horth : orthSubspace w₁ = orthSubspace w₂) (T : Finset (E (k + 1)))
    (hT : ∃ c : ℝ, ∀ a ∈ T, inner ℝ w₁.val a = c) :
    polyVol (T.image (LinearMap.adjoint (orthIso w₁).toLinearMap)) =
      polyVol (T.image (LinearMap.adjoint (orthIso w₂).toLinearMap)) := by
  -- Define LinearIsometryEquiv U : E k ≃ₗᵢ[ℝ] E k via (orthIso w₂)^* ∘ (orthIso w₁)
  have h12 : ∀ u : E k, orthIso w₁ u ∈ orthSubspace w₂ := fun u => horth ▸ orthIso_mem_orthSubspace w₁ u
  have h21 : ∀ u : E k, orthIso w₂ u ∈ orthSubspace w₁ := fun u => horth.symm ▸ orthIso_mem_orthSubspace w₂ u
  have hnorm12 : ∀ u : E k, ‖LinearMap.adjoint (orthIso w₂).toLinearMap (orthIso w₁ u)‖ = ‖u‖ := by
    intro u
    obtain ⟨v, hv⟩ := orthIso_surj_orthSubspace w₂ (h12 u)
    rw [← hv, orthIso_adjoint_comp]
    have := (orthIso w₁).norm_map u
    rw [← hv, (orthIso w₂).norm_map] at this
    exact this
  let U : E k ≃ₗᵢ[ℝ] E k :=
    { toLinearMap := (LinearMap.adjoint (orthIso w₂).toLinearMap).comp (orthIso w₁).toLinearMap
      invFun := fun v => LinearMap.adjoint (orthIso w₁).toLinearMap (orthIso w₂ v)
      left_inv := fun u => by
        obtain ⟨v, hv⟩ := orthIso_surj_orthSubspace w₂ (h12 u)
        change LinearMap.adjoint (orthIso w₁).toLinearMap
          (orthIso w₂ (LinearMap.adjoint (orthIso w₂).toLinearMap (orthIso w₁ u))) = u
        rw [← hv, orthIso_adjoint_comp, hv, orthIso_adjoint_comp]
      right_inv := fun v => by
        obtain ⟨u, hu⟩ := orthIso_surj_orthSubspace w₁ (h21 v)
        change LinearMap.adjoint (orthIso w₂).toLinearMap
          (orthIso w₁ (LinearMap.adjoint (orthIso w₁).toLinearMap (orthIso w₂ v))) = v
        rw [← hu, orthIso_adjoint_comp, hu, orthIso_adjoint_comp]
      norm_map' := hnorm12 }
  obtain ⟨c, hc⟩ := hT
  have hw1_in_span : w₁.val ∈ ℝ ∙ w₂.val := by
    have h1 : (orthSubspace w₁)ᗮ = (orthSubspace w₂)ᗮ := congrArg Submodule.orthogonal horth
    rw [orthSubspace, orthSubspace, Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h1
    rw [← h1]
    exact Submodule.mem_span_singleton_self w₁.val
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hw1_in_span
  have hadj_w1 : LinearMap.adjoint (orthIso w₂).toLinearMap w₁.val = 0 := by
    rw [← hs, map_smul, orthIso_adjoint_self, smul_zero]
  have himg : T.image (LinearMap.adjoint (orthIso w₂).toLinearMap) =
      (T.image (LinearMap.adjoint (orthIso w₁).toLinearMap)).image U := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, haT, rfl⟩
      refine ⟨LinearMap.adjoint (orthIso w₁).toLinearMap a, ⟨a, haT, rfl⟩, ?_⟩
      change LinearMap.adjoint (orthIso w₂).toLinearMap (orthIso w₁ (LinearMap.adjoint (orthIso w₁).toLinearMap a)) = _
      have hd := orthIso_decomp w₁ a
      have ha_eq : orthIso w₁ (LinearMap.adjoint (orthIso w₁).toLinearMap a) = a - inner ℝ w₁.val a • w₁.val :=
        eq_sub_of_add_eq' hd.symm
      rw [ha_eq, map_sub, map_smul, hadj_w1, smul_zero, sub_zero]
    · rintro ⟨x, ⟨a, haT, rfl⟩, rfl⟩
      refine ⟨a, haT, ?_⟩
      change LinearMap.adjoint (orthIso w₂).toLinearMap a =
        LinearMap.adjoint (orthIso w₂).toLinearMap (orthIso w₁ (LinearMap.adjoint (orthIso w₁).toLinearMap a))
      have hd := orthIso_decomp w₁ a
      have ha_eq : orthIso w₁ (LinearMap.adjoint (orthIso w₁).toLinearMap a) = a - inner ℝ w₁.val a • w₁.val :=
        eq_sub_of_add_eq' hd.symm
      rw [ha_eq, map_sub, map_smul, hadj_w1, smul_zero, sub_zero]
  rw [himg]
  unfold polyVol polytope
  have himg_coe : ((Finset.image (⇑U) (T.image (LinearMap.adjoint (orthIso w₁).toLinearMap)) : Finset (E k)) : Set (E k)) =
      U.toLinearMap '' ((T.image (LinearMap.adjoint (orthIso w₁).toLinearMap) : Finset (E k)) : Set (E k)) := by
    ext x; simp
  rw [himg_coe, ← U.toLinearMap.image_convexHull]
  have hpre : U.toLinearMap '' convexHull ℝ ((T.image (LinearMap.adjoint (orthIso w₁).toLinearMap) : Finset (E k)) : Set (E k)) =
      U.symm ⁻¹' convexHull ℝ ((T.image (LinearMap.adjoint (orthIso w₁).toLinearMap) : Finset (E k)) : Set (E k)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, heq⟩ => by rw [← heq]; simpa using hy, fun hx => ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩
  rw [hpre, U.symm.measurePreserving.measure_preimage
    (((T.image (LinearMap.adjoint (orthIso w₁).toLinearMap)).finite_toSet.isCompact_convexHull ℝ).measurableSet.nullMeasurableSet)]

-- Weyl-Minkowski when 0 ∈ interior (polytope S)
lemma weyl_minkowski {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (h0 : (0 : E (k + 1)) ∈ interior (polytope S)) (x : E (k + 1)) :
    x ∈ polytope S ↔ ∀ w ∈ facetCand S hne, inner ℝ w.val x ≤ suppFn S hne w.val := by
  constructor
  · intro hx w _
    exact inner_le_suppFn_of_mem_polytope hne hx w.val
  · intro hall
    by_contra hxnot
    have hclosed : IsClosed (polytope S) := (polytope_isCompact S).isClosed
    obtain ⟨l, c, hlc, hcx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hxnot
    let v₀ : E (k + 1) := (InnerProductSpace.toDual ℝ (E (k + 1))).symm l
    have hv₀_sep : suppFn S hne v₀ < inner ℝ v₀ x := by
      have hl_eq : ∀ z, l z = inner ℝ v₀ z := fun z => by
        dsimp only [v₀]
        exact (InnerProductSpace.toDual_symm_apply (y := l) (x := z)).symm
      have hsup : suppFn S hne v₀ < c := by
        obtain ⟨a, haS, hae⟩ := Finset.exists_mem_eq_sup' hne (fun a => inner ℝ v₀ a)
        change S.sup' hne _ < c
        rw [hae, ← hl_eq a]
        exact hlc a (subset_convexHull ℝ (S : Set (E (k + 1))) (Finset.mem_coe.mpr haS))
      rw [← hl_eq x]
      exact hsup.trans hcx
    -- Maximize finrank (vectorSpan (suppFnFace S hne v)) over separating vectors v
    let D : Finset ℕ := (Finset.range (k + 1)).filter (fun d =>
      ∃ v : E (k + 1), v ≠ 0 ∧ suppFn S hne v < inner ℝ v x ∧
        Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne v : Set (E (k + 1)))) = d)
    have hle_k : ∀ v : E (k + 1), v ≠ 0 →
        Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne v : Set (E (k + 1)))) ≤ k := by
      intro v hv
      let w : Metric.sphere (0 : E (k + 1)) 1 :=
        ⟨‖v‖⁻¹ • v, Metric.mem_sphere.mpr (by
          rw [dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩
      have hface_eq : suppFnFace S hne v = suppFnFace S hne w.val := by
        ext a
        simp only [suppFnFace, Finset.mem_filter, w]
        refine and_congr_right fun _ => ?_
        have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
        have hsup_eq : suppFn S hne (‖v‖⁻¹ • v) = ‖v‖⁻¹ * suppFn S hne v :=
          plGen_homog (suppFn_mem_PLGen S hne) ‖v‖⁻¹ hpos.le v
        rw [real_inner_smul_left, hsup_eq]
        exact (mul_right_inj' hpos.ne').symm
      rw [hface_eq]
      exact finrank_vectorSpan_face_le S hne w
    have hv₀_ne : v₀ ≠ 0 := by
      intro h; rw [h] at hv₀_sep; simp [suppFn] at hv₀_sep
    have hDne : D.Nonempty := by
      refine ⟨Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne v₀ : Set (E (k + 1)))),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_k v₀ hv₀_ne)),
          v₀, hv₀_ne, hv₀_sep, rfl⟩⟩
    let dmax := D.max' hDne
    obtain ⟨v, hv_ne, hv_sep, hv_dim⟩ := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
    by_cases hdk : dmax = k
    · let w : Metric.sphere (0 : E (k + 1)) 1 :=
        ⟨‖v‖⁻¹ • v, Metric.mem_sphere.mpr (by
          rw [dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])⟩
      have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv_ne)
      have hface_eq : suppFnFace S hne v = suppFnFace S hne w.val := by
        ext a
        simp only [suppFnFace, Finset.mem_filter, w]
        refine and_congr_right fun _ => ?_
        have hsup_eq : suppFn S hne (‖v‖⁻¹ • v) = ‖v‖⁻¹ * suppFn S hne v :=
          plGen_homog (suppFn_mem_PLGen S hne) ‖v‖⁻¹ hpos.le v
        rw [real_inner_smul_left, hsup_eq]
        exact (mul_right_inj' hpos.ne').symm
      have hw_cand : w ∈ facetCand S hne := by
        change Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) = k
        rw [← hface_eq, hv_dim]
        exact hdk
      have hle_w := hall w hw_cand
      have hsup_eq : suppFn S hne w.val = ‖v‖⁻¹ * suppFn S hne v :=
        plGen_homog (suppFn_mem_PLGen S hne) ‖v‖⁻¹ hpos.le v
      have hsep_w : suppFn S hne w.val < inner ℝ w.val x := by
        rw [hsup_eq]; change _ < inner ℝ (‖v‖⁻¹ • v) x
        rw [real_inner_smul_left]
        exact mul_lt_mul_of_pos_left hv_sep hpos
      linarith
    · -- dmax < k: tilt v in a direction u ∈ (V ⊔ (ℝ ∙ (x - a₀)))ᗮ to strictly increase face dimension!
      have hdlt : dmax < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.max'_mem D hDne)).1)) hdk
      let F := suppFnFace S hne v
      obtain ⟨a₀, ha₀F⟩ := suppFnFace_nonempty S hne v
      have ha₀S : a₀ ∈ S := (Finset.mem_filter.mp ha₀F).1
      have ha₀eq : inner ℝ v a₀ = suppFn S hne v := (Finset.mem_filter.mp ha₀F).2
      let V : Submodule ℝ (E (k + 1)) := vectorSpan ℝ (F : Set (E (k + 1)))
      let K : Submodule ℝ (E (k + 1)) := V ⊔ (ℝ ∙ (x - a₀))
      have hKdim : Module.finrank ℝ K < k + 1 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ (x - a₀))
        have h2 : Module.finrank ℝ (ℝ ∙ (x - a₀)) ≤ 1 := by
          by_cases h0x : x - a₀ = 0
          · rw [h0x, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
          · rw [finrank_span_singleton h0x]
        have h3 : Module.finrank ℝ V = dmax := hv_dim
        dsimp only [K]
        omega
      have hKorth_ne : Kᗮ ≠ ⊥ := by
        intro hbot
        have h := K.finrank_add_finrank_orthogonal
        rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
        omega
      obtain ⟨u₀, hu₀K, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth_ne
      -- Show ∃ b₀ ∈ S with inner u₀ (b₀ - a₀) ≠ 0 (using 0 ∈ interior (polytope S))
      have hex_ne : ∃ b₀ ∈ S, inner ℝ u₀ (b₀ - a₀) ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hconst : ∀ y ∈ polytope S, inner ℝ u₀ y = inner ℝ u₀ a₀ := by
          have hconv : Convex ℝ { y : E (k + 1) | inner ℝ u₀ y = inner ℝ u₀ a₀ } := by
            intro y₁ hy₁ y₂ hy₂ a b _ _ hab
            show inner ℝ u₀ (a • y₁ + b • y₂) = inner ℝ u₀ a₀
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy₁, hy₂,
              ← add_mul, hab, one_mul]
          refine hconv.convexHull_subset_iff.mpr fun b hb => ?_
          show inner ℝ u₀ b = inner ℝ u₀ a₀
          have h0b := hall0 b (Finset.mem_coe.mp hb)
          rw [inner_sub_right] at h0b
          linarith
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        have hun : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
        let y := (r / (2 * ‖u₀‖)) • u₀
        have hy_ball : y ∈ Metric.ball 0 r := by
          rw [Metric.mem_ball, dist_zero_right]
          dsimp only [y]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by linarith)),
            div_mul_eq_mul_div, mul_div_mul_right _ _ hun.ne']
          linarith
        have hny_ball : -y ∈ Metric.ball 0 r := by
          simpa [Metric.mem_ball, dist_zero_right] using hy_ball
        have hy1 := hconst y (hball hy_ball)
        have hy2 := hconst (-y) (hball hny_ball)
        rw [inner_neg_right] at hy2
        have hypos : 0 < inner ℝ u₀ y := by
          dsimp only [y]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          positivity
        linarith
      obtain ⟨b₀, hb₀S, hb₀ne⟩ := hex_ne
      -- Choose sign u = ± u₀ so inner u (b₀ - a₀) > 0
      have hu_ex : ∃ u : E (k + 1), u ∈ Kᗮ ∧ ∃ b₀ ∈ S, 0 < inner ℝ u (b₀ - a₀) := by
        rcases lt_or_gt_of_ne hb₀ne with hneg | hpos
        · exact ⟨-u₀, Kᗮ.neg_mem hu₀K, b₀, hb₀S, by rw [inner_neg_left]; linarith⟩
        · exact ⟨u₀, hu₀K, b₀, hb₀S, hpos⟩
      obtain ⟨u, huK, b₁, hb₁S, hb₁pos⟩ := hu_ex
      have huV : ∀ z ∈ V, inner ℝ u z = 0 := fun z hz => by
        rw [real_inner_comm]
        exact huK z (Submodule.mem_sup_left hz)
      have hux : inner ℝ u (x - a₀) = 0 := by
        rw [real_inner_comm]
        exact huK (x - a₀) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      let S_pos := S.filter (fun b => 0 < inner ℝ u (b - a₀))
      have hSpos_ne : S_pos.Nonempty := ⟨b₁, Finset.mem_filter.mpr ⟨hb₁S, hb₁pos⟩⟩
      have hnum_pos : ∀ b ∈ S_pos, 0 < inner ℝ v (a₀ - b) := by
        intro b hb
        obtain ⟨hbS, hbu⟩ := Finset.mem_filter.mp hb
        have hle : inner ℝ v b ≤ suppFn S hne v := Finset.le_sup' (f := fun a => inner ℝ v a) hbS
        have hne_b : inner ℝ v b ≠ suppFn S hne v := by
          intro heq
          have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbS, heq⟩
          have hsubV : b - a₀ ∈ V := vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hbF) (Finset.mem_coe.mpr ha₀F)
          linarith [huV (b - a₀) hsubV]
        rw [inner_sub_right, ha₀eq]
        linarith [lt_of_le_of_ne hle hne_b]
      let tstar := S_pos.inf' hSpos_ne (fun b => inner ℝ v (a₀ - b) / inner ℝ u (b - a₀))
      have htstar_pos : 0 < tstar := (Finset.lt_inf'_iff hSpos_ne).mpr fun b hb =>
        div_pos (hnum_pos b hb) (Finset.mem_filter.mp hb).2
      obtain ⟨bstar, hbstar_mem, hbstar_eq⟩ := Finset.exists_mem_eq_inf' hSpos_ne
        (fun b => inner ℝ v (a₀ - b) / inner ℝ u (b - a₀))
      let v' := v + tstar • u
      have hv'_le : ∀ b ∈ S, inner ℝ v' b ≤ inner ℝ v' a₀ := by
        intro b hbS
        suffices hsub : inner ℝ v' (b - a₀) ≤ 0 by rw [inner_sub_right] at hsub; linarith
        dsimp only [v']
        rw [inner_add_left, real_inner_smul_left]
        by_cases hbu : 0 < inner ℝ u (b - a₀)
        · have hbpos : b ∈ S_pos := Finset.mem_filter.mpr ⟨hbS, hbu⟩
          have htle : tstar ≤ inner ℝ v (a₀ - b) / inner ℝ u (b - a₀) :=
            Finset.inf'_le (f := fun c => inner ℝ v (a₀ - c) / inner ℝ u (c - a₀)) hbpos
          have hmul : tstar * inner ℝ u (b - a₀) ≤ inner ℝ v (a₀ - b) :=
            (le_div_iff₀ hbu).mp htle
          simp only [inner_sub_right] at hmul ⊢
          linarith
        · push Not at hbu
          have hsup_b : inner ℝ v b ≤ suppFn S hne v := Finset.le_sup' (f := fun c => inner ℝ v c) hbS
          have h1 : inner ℝ v (b - a₀) ≤ 0 := by rw [inner_sub_right, ha₀eq]; linarith
          nlinarith [htstar_pos]
      have hsup_v' : suppFn S hne v' = inner ℝ v' a₀ :=
        le_antisymm (Finset.sup'_le _ _ hv'_le) (Finset.le_sup' (f := fun c => inner ℝ v' c) ha₀S)
      have hv'_sep : suppFn S hne v' < inner ℝ v' x := by
        rw [hsup_v']
        suffices hpos : 0 < inner ℝ v' (x - a₀) by rw [inner_sub_right] at hpos; linarith
        dsimp only [v']
        rw [inner_add_left, real_inner_smul_left, hux, mul_zero, add_zero, inner_sub_right, ha₀eq]
        linarith
      have hv'_ne : v' ≠ 0 := by
        intro h; rw [h] at hv'_sep; simp [suppFn] at hv'_sep
      have hF_sub : F ⊆ suppFnFace S hne v' := by
        intro a haF
        have haS : a ∈ S := (Finset.mem_filter.mp haF).1
        have ha_v : inner ℝ v a = inner ℝ v a₀ := by rw [(Finset.mem_filter.mp haF).2, ha₀eq]
        have ha_u : inner ℝ u (a - a₀) = 0 :=
          huV (a - a₀) (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr haF) (Finset.mem_coe.mpr ha₀F))
        rw [inner_sub_right] at ha_u
        refine Finset.mem_filter.mpr ⟨haS, ?_⟩
        rw [hsup_v']
        dsimp only [v']
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha_v]
        have ha_u' : inner ℝ u a = inner ℝ u a₀ := by linarith
        rw [ha_u']
      have hbstar_in : bstar ∈ suppFnFace S hne v' := by
        obtain ⟨hbS, hbu⟩ := Finset.mem_filter.mp hbstar_mem
        refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
        rw [hsup_v']
        suffices h0 : inner ℝ v' (bstar - a₀) = 0 by rw [inner_sub_right] at h0; linarith
        dsimp only [v']
        rw [inner_add_left, real_inner_smul_left]
        have hteq : tstar = inner ℝ v (a₀ - bstar) / inner ℝ u (bstar - a₀) := hbstar_eq
        rw [hteq, div_mul_cancel₀ _ hbu.ne', inner_sub_right, inner_sub_right]
        ring
      let V' : Submodule ℝ (E (k + 1)) := vectorSpan ℝ (suppFnFace S hne v' : Set (E (k + 1)))
      have hV_lt : V < V' := by
        refine lt_of_le_of_ne (vectorSpan_mono ℝ (Finset.coe_subset.mpr hF_sub)) fun heq => ?_
        have hmemV : bstar - a₀ ∈ V := heq ▸ vsub_mem_vectorSpan ℝ
          (Finset.mem_coe.mpr hbstar_in) (Finset.mem_coe.mpr (hF_sub ha₀F))
        have h0 := huV (bstar - a₀) hmemV
        linarith [(Finset.mem_filter.mp hbstar_mem).2]
      have hdim_gt : dmax < Module.finrank ℝ V' := by
        dsimp only [dmax]
        rw [← hv_dim]
        exact Submodule.finrank_lt_finrank_of_lt hV_lt
      have hmemD : Module.finrank ℝ V' ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_k v' hv'_ne)),
          v', hv'_ne, hv'_sep, rfl⟩
      have hle_max := Finset.le_max' D (Module.finrank ℝ V') hmemD
      omega

-- Pyramid set and Pyramid Volume Formula when 0 ∈ interior (polytope S)
private def pyramidSet {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) : Set (E (k + 1)) :=
  { x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ polytope (suppFnFace S hne w.val), x = t • y }

lemma pyramidSet_isCompact {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) : IsCompact (pyramidSet S hne w) := by
  have heq : pyramidSet S hne w =
      (fun p : ℝ × E (k + 1) => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ polytope (suppFnFace S hne w.val)) := by
    ext x; simp only [pyramidSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩; exact ⟨t, y, ⟨ht, hy⟩, rfl⟩
    · rintro ⟨t, y, ⟨ht, hy⟩, rfl⟩; exact ⟨t, ht, y, hy, rfl⟩
  rw [heq]
  exact (isCompact_Icc.prod (polytope_isCompact _)).image (continuous_fst.smul continuous_snd)

lemma suppFn_pos_of_zero_mem_interior {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (h0 : (0 : E (k + 1)) ∈ interior (polytope S)) (w : Metric.sphere (0 : E (k + 1)) 1) :
    0 < suppFn S hne w.val := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : (r / 2) • w.val ∈ polytope S := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), sphere_norm_eq_one w, mul_one]; linarith)
  have hle := inner_le_suppFn_of_mem_polytope hne hmem w.val
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_norm_eq_one w, one_pow, mul_one] at hle
  linarith

lemma pyramid_measure_eq {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (w : Metric.sphere (0 : E (k + 1)) 1) (hh : 0 < suppFn S hne w.val) :
    (volume (pyramidSet S hne w)).toReal =
      (suppFn S hne w.val / ((k + 1 : ℕ) : ℝ)) * facetVol S hne w := by
  let h := suppFn S hne w.val
  let Pk : Set (E k) := polytope ((suppFnFace S hne w.val).image (LinearMap.adjoint (orthIso w).toLinearMap))
  let A : Set (ℝ × E k) := { p | p.1 ∈ Set.Icc (0 : ℝ) h ∧ p.2 ∈ (p.1 / h) • Pk }
  have hPk_eq : Pk = LinearMap.adjoint (orthIso w).toLinearMap '' polytope (suppFnFace S hne w.val) := by
    dsimp only [Pk, polytope]
    rw [Finset.coe_image, LinearMap.image_convexHull]
  have hpre : splitMeasEquiv w ⁻¹' pyramidSet S hne w = A := by
    ext ⟨s, u⟩
    simp only [Set.mem_preimage, splitMeasEquiv_apply, pyramidSet, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨t, ht, y, hy, heq⟩
      have hyw : inner ℝ w.val y = h := inner_eq_suppFn_of_mem_face_polytope hne w.val hy
      have hs : s = t * h := by
        have h1 := congrArg (inner ℝ w.val) heq
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sphere_norm_eq_one w,
          one_pow, mul_one, inner_orthIso, add_zero, real_inner_smul_right, hyw] at h1
        exact h1
      have hu : u = t • LinearMap.adjoint (orthIso w).toLinearMap y := by
        have h1 := congrArg (LinearMap.adjoint (orthIso w).toLinearMap) heq
        rw [map_add, map_smul, orthIso_adjoint_self, smul_zero, zero_add, orthIso_adjoint_comp,
          map_smul] at h1
        exact h1
      refine ⟨⟨by rw [hs]; exact mul_nonneg ht.1 hh.le, by rw [hs]; nlinarith [ht.2, hh]⟩, ?_⟩
      have hts : s / h = t := by rw [hs, mul_div_cancel_right₀ t hh.ne']
      rw [hts, hu]
      exact Set.smul_mem_smul_set (hPk_eq ▸ ⟨y, hy, rfl⟩)
    · rintro ⟨hs, v, hv, rfl⟩
      rw [hPk_eq] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      have hyw : inner ℝ w.val y = h := inner_eq_suppFn_of_mem_face_polytope hne w.val hy
      refine ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩, y, hy, ?_⟩
      have hd := orthIso_decomp w y
      rw [hyw] at hd
      conv_rhs => rw [hd]
      rw [smul_add, smul_smul, div_mul_cancel₀ s hh.ne', map_smul]
  have hA_meas : MeasurableSet A := by
    rw [← hpre]
    exact (splitMeasEquiv w).measurable ((pyramidSet_isCompact S hne w).isClosed.measurableSet)
  have hvol_eq : volume (pyramidSet S hne w) = (volume.prod volume) A := by
    rw [← hpre, (splitMeasEquiv_measurePreserving w).measure_preimage
      ((pyramidSet_isCompact S hne w).isClosed.measurableSet.nullMeasurableSet)]
  rw [hvol_eq, Measure.prod_apply hA_meas]
  have hslice : ∀ s : ℝ, volume (Prod.mk s ⁻¹' A) =
      Set.indicator (Set.Icc (0 : ℝ) h) (fun s => ENNReal.ofReal ((s / h) ^ k) * volume Pk) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) h
    · rw [Set.indicator_of_mem hs]
      have hset : Prod.mk s ⁻¹' A = (s / h) • Pk := by
        ext u; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, hs, true_and]
      rw [hset, Measure.addHaar_smul_of_nonneg volume (div_nonneg hs.1 hh.le), finrank_euclideanSpace_fin]
    · rw [Set.indicator_of_notMem hs]
      have hset : Prod.mk s ⁻¹' A = ∅ := by
        ext u; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, hs, false_and, Set.mem_empty_iff_false]
      rw [hset, measure_empty]
  simp_rw [hslice]
  have hmeas_f : Measurable (fun s : ℝ => ENNReal.ofReal ((s / h) ^ k)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_id.div_const h).pow k).measurable
  rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ hmeas_f]
  have hint_eq : ∫⁻ s in Set.Icc (0 : ℝ) h, ENNReal.ofReal ((s / h) ^ k) ∂volume =
      ENNReal.ofReal (h / ((k + 1 : ℕ) : ℝ)) := by
    have hcont_f : ContinuousOn (fun s : ℝ => (s / h) ^ k) (Set.Icc 0 h) :=
      ((continuous_id.div_const h).pow k).continuousOn
    have hintble : IntegrableOn (fun s : ℝ => (s / h) ^ k) (Set.Icc 0 h) volume :=
      hcont_f.integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) h)] (fun s : ℝ => (s / h) ^ k) := by
      change ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) h), 0 ≤ (s / h) ^ k
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun s hs => pow_nonneg (div_nonneg hs.1 hh.le) k
    rw [← ofReal_integral_eq_lintegral_ofReal hintble hnn]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
    simp_rw [div_pow, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero]
    have hpow : h ^ (k + 1) = h ^ k * h := pow_succ h k
    rw [hpow]
    have hhk : h ^ k ≠ 0 := pow_ne_zero k hh.ne'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp [hhk, hk1]
  rw [hint_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hh.le (Nat.cast_nonneg _))]
  rfl

lemma pyramid_vol_of_zero_mem_interior {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (h0 : (0 : E (k + 1)) ∈ interior (polytope S)) :
    ((k + 1 : ℕ) : ℝ) * polyVol S =
      ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S hne w.val * facetVol S hne w := by
  let F_fin : Finset (Metric.sphere (0 : E (k + 1)) 1) := (facetCand_finite S hne).toFinset
  have hF_mem : ∀ w, w ∈ F_fin ↔ w ∈ facetCand S hne := fun w => Set.Finite.mem_toFinset _
  -- Show F_fin is nonempty (polytope S is bounded so ∃ x ∉ polytope S)
  have hFne : F_fin.Nonempty := by
    obtain ⟨R, hR⟩ := (polytope_isCompact S).isBounded.subset_closedBall (0 : E (k + 1))
    let e0 : E (k + 1) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    let x := (|R| + 1) • e0
    have hx_not : x ∉ polytope S := by
      intro hx
      have h1 := Metric.mem_closedBall.mp (hR hx)
      rw [dist_zero_right] at h1
      dsimp only [x] at h1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he0_norm, mul_one] at h1
      linarith [le_abs_self R]
    by_contra hemp
    have hall : ∀ w ∈ facetCand S hne, inner ℝ w.val x ≤ suppFn S hne w.val := fun w hw =>
      absurd ⟨w, (hF_mem w).mpr hw⟩ hemp
    exact hx_not ((weyl_minkowski hne h0 x).mpr hall)
  -- Show polytope S = ⋃ w ∈ F_fin, pyramidSet S hne w
  have hunion : polytope S = ⋃ w ∈ F_fin, pyramidSet S hne w := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨w, hw⟩ := hFne
        obtain ⟨a, ha⟩ := suppFnFace_nonempty S hne w.val
        exact ⟨w, hw, 0, ⟨le_rfl, zero_le_one⟩, a, subset_convexHull ℝ _ (Finset.mem_coe.mpr ha), by simp⟩
      · let M := F_fin.sup' hFne (fun w => inner ℝ w.val x / suppFn S hne w.val)
        have hM_pos : 0 < M := by
          obtain ⟨R, hR⟩ := (polytope_isCompact S).isBounded.subset_closedBall (0 : E (k + 1))
          have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let s := (|R| + 1) / ‖x‖
          have hs_pos : 0 < s := div_pos (by positivity) hxn
          have hsx_not : s • x ∉ polytope S := by
            intro hsx
            have h1 := Metric.mem_closedBall.mp (hR hsx)
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at h1
            dsimp only [s] at h1
            rw [div_mul_cancel₀ _ hxn.ne'] at h1
            linarith [le_abs_self R]
          have hnot_all : ¬ (∀ w ∈ facetCand S hne, inner ℝ w.val (s • x) ≤ suppFn S hne w.val) :=
            fun h => hsx_not ((weyl_minkowski hne h0 (s • x)).mpr h)
          push Not at hnot_all
          obtain ⟨w, hw, hgt⟩ := hnot_all
          rw [real_inner_smul_right] at hgt
          have hhw := suppFn_pos_of_zero_mem_interior hne h0 w
          have hix_pos : 0 < inner ℝ w.val x := by nlinarith
          have hdiv_pos : 0 < inner ℝ w.val x / suppFn S hne w.val := div_pos hix_pos hhw
          exact hdiv_pos.trans_le (Finset.le_sup' (f := fun u => inner ℝ u.val x / suppFn S hne u.val)
            ((hF_mem w).mpr hw))
        have hM_le1 : M ≤ 1 := Finset.sup'_le _ _ fun w _ =>
          (div_le_one (suppFn_pos_of_zero_mem_interior hne h0 w)).mpr
            (inner_le_suppFn_of_mem_polytope hne hx w.val)
        obtain ⟨w₀, hw₀F, hw₀eq⟩ := Finset.exists_mem_eq_sup' hFne
          (fun w => inner ℝ w.val x / suppFn S hne w.val)
        let y := M⁻¹ • x
        have hy_mem : y ∈ polytope S := by
          rw [weyl_minkowski hne h0]
          intro w hw
          have hhw := suppFn_pos_of_zero_mem_interior hne h0 w
          have hleM : inner ℝ w.val x / suppFn S hne w.val ≤ M :=
            Finset.le_sup' (f := fun u => inner ℝ u.val x / suppFn S hne u.val) ((hF_mem w).mpr hw)
          have hmul : inner ℝ w.val x ≤ M * suppFn S hne w.val := (div_le_iff₀ hhw).mp hleM
          dsimp only [y]
          rw [real_inner_smul_right]
          have hinv_le := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hM_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hinv_le
        have hy_eq : inner ℝ w₀.val y = suppFn S hne w₀.val := by
          have hhw₀ := suppFn_pos_of_zero_mem_interior hne h0 w₀
          have hMeq : M = inner ℝ w₀.val x / suppFn S hne w₀.val := hw₀eq
          dsimp only [y]
          rw [real_inner_smul_right]
          have hix : inner ℝ w₀.val x = M * suppFn S hne w₀.val := by
            rw [hMeq, div_mul_cancel₀ _ hhw₀.ne']
          rw [hix, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
        have hy_face : y ∈ polytope (suppFnFace S hne w₀.val) :=
          mem_face_polytope_of_inner_eq hne w₀.val hy_mem hy_eq
        refine ⟨w₀, hw₀F, M, ⟨hM_pos.le, hM_le1⟩, y, hy_face, ?_⟩
        dsimp only [y]
        rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    · rintro ⟨w, _, t, ht, y, hy, rfl⟩
      have h0mem : (0 : E (k + 1)) ∈ polytope S := interior_subset h0
      have hymem : y ∈ polytope S := convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hy
      have hcomb := (convex_convexHull ℝ (S : Set (E (k + 1)))) h0mem hymem
        (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
      simpa [polytope] using hcomb
  -- Pairwise intersections of pyramids have measure 0
  have hdisj : Set.Pairwise (F_fin : Set (Metric.sphere (0 : E (k + 1)) 1))
      (Function.onFun (AEDisjoint volume) (pyramidSet S hne)) := by
    intro w₁ _ w₂ _ hne_w
    show volume (pyramidSet S hne w₁ ∩ pyramidSet S hne w₂) = 0
    have hh1 := suppFn_pos_of_zero_mem_interior hne h0 w₁
    have hh2 := suppFn_pos_of_zero_mem_interior hne h0 w₂
    let v : E (k + 1) := (suppFn S hne w₁.val)⁻¹ • w₁.val - (suppFn S hne w₂.val)⁻¹ • w₂.val
    have hv_ne : v ≠ 0 := by
      intro hv0
      have heq : (suppFn S hne w₁.val)⁻¹ • w₁.val = (suppFn S hne w₂.val)⁻¹ • w₂.val := sub_eq_zero.mp hv0
      have hn := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hh1), abs_of_pos (inv_pos.mpr hh2),
        sphere_norm_eq_one w₁, sphere_norm_eq_one w₂, mul_one, mul_one] at hn
      rw [hn] at heq
      have hw_eq : w₁.val = w₂.val := smul_right_injective (E (k + 1)) (inv_ne_zero hh2.ne') heq
      exact hne_w (Subtype.ext hw_eq)
    have hsub : pyramidSet S hne w₁ ∩ pyramidSet S hne w₂ ⊆ ((ℝ ∙ v)ᗮ : Set (E (k + 1))) := by
      rintro x ⟨⟨t₁, ht₁, y₁, hy₁, rfl⟩, ⟨t₂, ht₂, y₂, hy₂, hx2⟩⟩
      change t₁ • y₁ ∈ (ℝ ∙ v)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hy1_w1 : inner ℝ w₁.val y₁ = suppFn S hne w₁.val :=
        inner_eq_suppFn_of_mem_face_polytope hne w₁.val hy₁
      have hy2_w2 : inner ℝ w₂.val y₂ = suppFn S hne w₂.val :=
        inner_eq_suppFn_of_mem_face_polytope hne w₂.val hy₂
      have hy1_w2 : inner ℝ w₂.val y₁ ≤ suppFn S hne w₂.val :=
        inner_le_suppFn_of_mem_polytope hne
          (convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hy₁) w₂.val
      have hy2_w1 : inner ℝ w₁.val y₂ ≤ suppFn S hne w₁.val :=
        inner_le_suppFn_of_mem_polytope hne
          (convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hy₂) w₁.val
      have h1_le : inner ℝ w₂.val (t₁ • y₁) / suppFn S hne w₂.val ≤ t₁ := by
        rw [real_inner_smul_right]
        exact (div_le_iff₀ hh2).mpr (mul_le_mul_of_nonneg_left hy1_w2 ht₁.1)
      have h2_eq : inner ℝ w₂.val (t₁ • y₁) / suppFn S hne w₂.val = t₂ := by
        rw [hx2, real_inner_smul_right, hy2_w2, mul_div_cancel_right₀ t₂ hh2.ne']
      have h2_le : inner ℝ w₁.val (t₂ • y₂) / suppFn S hne w₁.val ≤ t₂ := by
        rw [real_inner_smul_right]
        exact (div_le_iff₀ hh1).mpr (mul_le_mul_of_nonneg_left hy2_w1 ht₂.1)
      have h1_eq : inner ℝ w₁.val (t₂ • y₂) / suppFn S hne w₁.val = t₁ := by
        rw [← hx2, real_inner_smul_right, hy1_w1, mul_div_cancel_right₀ t₁ hh1.ne']
      have ht_eq : t₁ = t₂ := le_antisymm (h1_eq ▸ h2_le) (h2_eq ▸ h1_le)
      dsimp only [v]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hy1_w1,
        hx2, real_inner_smul_right, hy2_w2, ht_eq]
      field_simp [hh1.ne', hh2.ne']
      ring
    have hne_top : (ℝ ∙ v)ᗮ ≠ ⊤ := by
      intro htop
      have hmem : v ∈ (ℝ ∙ v)ᗮ := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
      exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem))
    exact le_antisymm ((measure_mono hsub).trans (Measure.addHaar_submodule volume _ hne_top).le) bot_le
  have hmeas_sum : volume (polytope S) = ∑ w ∈ F_fin, volume (pyramidSet S hne w) := by
    rw [hunion]
    exact measure_biUnion_finset₀ hdisj fun w _ =>
      (pyramidSet_isCompact S hne w).isClosed.measurableSet.nullMeasurableSet
  have hvol_sum : polyVol S = ∑ w ∈ F_fin, (volume (pyramidSet S hne w)).toReal := by
    unfold polyVol
    rw [hmeas_sum, ENNReal.toReal_sum]
    intro w _
    exact (pyramidSet_isCompact S hne w).measure_lt_top.ne
  rw [hvol_sum, Finset.mul_sum]
  have hfin_eq : (∑ w ∈ F_fin, ((k + 1 : ℕ) : ℝ) * (volume (pyramidSet S hne w)).toReal) =
      ∑ w ∈ F_fin, suppFn S hne w.val * facetVol S hne w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [pyramid_measure_eq hne w (suppFn_pos_of_zero_mem_interior hne h0 w)]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  rw [hfin_eq]
  symm
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  rw [Finset.mem_coe, hF_mem]
  by_contra hnot
  exact hw (by simp [facetVol_eq_zero_of_not_mem_facetCand hne hnot])

-- Helper: translation properties of suppFn, suppFnFace, and facetVol
lemma suppFn_translate {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) (v w : E (k + 1)) :
    suppFn (S.image (· + v)) (hne.image _) w = suppFn S hne w + inner ℝ w v := by
  unfold suppFn
  rw [Finset.sup'_image]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha => ?_
    change inner ℝ w (a + v) ≤ _
    rw [inner_add_right]
    linarith [Finset.le_sup' (f := fun b => inner ℝ w b) ha]
  · obtain ⟨a, ha, hae⟩ := Finset.exists_mem_eq_sup' hne (fun b => inner ℝ w b)
    rw [hae, ← inner_add_right]
    exact Finset.le_sup' (f := fun b => inner ℝ w (b + v)) ha

lemma suppFnFace_translate {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) (v w : E (k + 1)) :
    suppFnFace (S.image (· + v)) (hne.image _) w = (suppFnFace S hne w).image (· + v) := by
  ext y
  simp only [suppFnFace, Finset.mem_filter, Finset.mem_image]
  rw [suppFn_translate S hne v w]
  constructor
  · rintro ⟨⟨a, haS, rfl⟩, heq⟩
    rw [inner_add_right] at heq
    exact ⟨a, ⟨haS, by linarith⟩, rfl⟩
  · rintro ⟨a, ⟨haS, haeq⟩, rfl⟩
    exact ⟨⟨a, haS, rfl⟩, by rw [inner_add_right, haeq]⟩

lemma facetVol_translate {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty)
    (v : E (k + 1)) (w : Metric.sphere (0 : E (k + 1)) 1) :
    facetVol (S.image (· + v)) (hne.image _) w = facetVol S hne w := by
  unfold facetVol
  rw [suppFnFace_translate S hne v w.val, Finset.image_image]
  have heq : (suppFnFace S hne w.val).image (LinearMap.adjoint (orthIso w).toLinearMap ∘ (· + v)) =
      ((suppFnFace S hne w.val).image (LinearMap.adjoint (orthIso w).toLinearMap)).image
        (· + LinearMap.adjoint (orthIso w).toLinearMap v) := by
    ext x
    simp only [Finset.mem_image, Function.comp_apply, map_add]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨LinearMap.adjoint (orthIso w).toLinearMap a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [heq]
  exact polyVol_translate _ _

-- Minkowski Balancing when 0 ∈ interior (polytope S)
lemma minkowski_balancing {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (h0 : (0 : E (k + 1)) ∈ interior (polytope S)) :
    ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, facetVol S hne w • w.val = 0 := by
  let F_fin : Finset (Metric.sphere (0 : E (k + 1)) 1) := (facetCand_finite S hne).toFinset
  have hF_mem : ∀ w, w ∈ F_fin ↔ w ∈ facetCand S hne := fun w => Set.Finite.mem_toFinset _
  have hfinsum_eq : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, facetVol S hne w • w.val) =
      ∑ w ∈ F_fin, facetVol S hne w • w.val := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, hF_mem]
    by_contra hnot
    exact hw (by simp [facetVol_eq_zero_of_not_mem_facetCand hne hnot])
  rw [hfinsum_eq]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hinner0 : ∀ v : E (k + 1), ‖v‖ < r →
      inner ℝ v (∑ w ∈ F_fin, facetVol S hne w • w.val) = 0 := by
    intro v hv
    let Sv := S.image (· + v)
    have h0v : (0 : E (k + 1)) ∈ interior (polytope Sv) := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r - ‖v‖, by linarith, fun x hx => ?_⟩
      have hxv : x - v ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢
        linarith [norm_sub_le x v]
      have hmem : x - v ∈ polytope S := hball hxv
      have hcoe : ((Sv : Finset (E (k + 1))) : Set (E (k + 1))) =
          (AffineEquiv.constVAdd ℝ (E (k + 1)) v).toAffineMap '' (S : Set (E (k + 1))) := by
        ext z
        simp only [Sv, Finset.coe_image, Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap,
          AffineEquiv.constVAdd_apply, vadd_eq_add]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm v a⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm a v⟩
      unfold polytope
      rw [hcoe, ← AffineMap.image_convexHull]
      exact ⟨x - v, hmem, by simp⟩
    have h1 := pyramid_vol_of_zero_mem_interior hne h0
    have h2 := pyramid_vol_of_zero_mem_interior (hne.image (· + v)) h0v
    rw [polyVol_translate S v] at h2
    have hsum1 : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S hne w.val * facetVol S hne w) =
        ∑ w ∈ F_fin, suppFn S hne w.val * facetVol S hne w :=
      finsum_eq_sum_of_support_subset _ fun w hw => by
        rw [Finset.mem_coe, hF_mem]; by_contra hnot
        exact hw (by simp [facetVol_eq_zero_of_not_mem_facetCand hne hnot])
    have hsum2 : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn Sv (hne.image _) w.val * facetVol Sv (hne.image _) w) =
        ∑ w ∈ F_fin, (suppFn S hne w.val + inner ℝ w.val v) * facetVol S hne w := by
      have hsupp : Function.support (fun w : Metric.sphere (0 : E (k + 1)) 1 =>
          suppFn Sv (hne.image _) w.val * facetVol Sv (hne.image _) w) ⊆ (F_fin : Set _) := by
        intro w hw
        rw [Finset.mem_coe, hF_mem]
        by_contra hnot
        exact hw (by
          dsimp only [Sv]
          rw [facetVol_translate S hne v w, facetVol_eq_zero_of_not_mem_facetCand hne hnot, mul_zero])
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [Sv]
      rw [suppFn_translate S hne v w.val, facetVol_translate S hne v w]
    rw [hsum1] at h1
    rw [hsum2] at h2
    have hdiff : ∑ w ∈ F_fin, inner ℝ w.val v * facetVol S hne w = 0 := by
      have hadd : (∑ w ∈ F_fin, (suppFn S hne w.val + inner ℝ w.val v) * facetVol S hne w) =
          (∑ w ∈ F_fin, suppFn S hne w.val * facetVol S hne w) +
          ∑ w ∈ F_fin, inner ℝ w.val v * facetVol S hne w := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      linarith
    rw [inner_sum]
    have hrew : (∑ w ∈ F_fin, inner ℝ v (facetVol S hne w • w.val)) =
        ∑ w ∈ F_fin, inner ℝ w.val v * facetVol S hne w :=
      Finset.sum_congr rfl fun w _ => by rw [real_inner_smul_right, real_inner_comm, mul_comm]
    rw [hrew, hdiff]
  let c := ∑ w ∈ F_fin, facetVol S hne w • w.val
  by_contra hc_ne
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let v := (r / (2 * ‖c‖)) • c
  have hv_lt : ‖v‖ < r := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by linarith)),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hcn.ne']
    linarith
  have h0c := hinner0 v hv_lt
  change inner ℝ v c = 0 at h0c
  dsimp only [v] at h0c
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h0c
  have hpos : 0 < r / (2 * ‖c‖) * ‖c‖ ^ 2 := by positivity
  linarith

-- Helper: if vectorSpan S = ⊤, then polytope S has nonempty interior
lemma interior_polytope_nonempty_of_vectorSpan_eq_top {k : ℕ} {S : Finset (E (k + 1))} (hne : S.Nonempty)
    (htop : vectorSpan ℝ (S : Set (E (k + 1))) = ⊤) :
    (interior (polytope S)).Nonempty := by
  obtain ⟨a₀, ha₀S⟩ := hne
  let Dset : Set (E (k + 1)) := (fun a => a - a₀) '' (S : Set (E (k + 1)))
  have hspan_D : Submodule.span ℝ Dset = ⊤ := by
    rw [← htop, vectorSpan_def]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact Submodule.subset_span (Set.vsub_mem_vsub ha (Finset.mem_coe.mpr ha₀S))
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hrew : a - b = (a - a₀) - (b - a₀) := by abel
      change a - b ∈ Submodule.span ℝ Dset
      rw [hrew]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
        (Submodule.subset_span ⟨b, hb, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent ℝ Dset
  rw [hspan_D] at ht_span
  let b : Module.Basis t ℝ (E (k + 1)) := Module.Basis.mk ht_indep (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span])
  let _ : Fintype t := ((S.finite_toSet.image (fun a => a - a₀)).subset ht_sub).fintype
  have ht_card : Fintype.card t = k + 1 := by
    have := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at this
    exact this.symm
  -- Open simplex U = { c : t → ℝ | (∀ i, 0 < c i) ∧ ∑ i, c i < 1 }
  let U : Set (t → ℝ) := (⋂ i : t, { c : t → ℝ | 0 < c i }) ∩ { c : t → ℝ | ∑ i : t, c i < 1 }
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  -- Map f : E (k + 1) → (t → ℝ) given by x ↦ b.repr (x - a₀) is continuous!
  let f : E (k + 1) → (t → ℝ) := fun x i => b.repr (x - a₀) i
  have hf_cont : Continuous f := by
    rw [continuous_pi_iff]
    intro i
    have hlin : Continuous (fun x : E (k + 1) => (b.repr (x - a₀)) i) :=
      ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    exact hlin
  have hpre_sub : f ⁻¹' U ⊆ polytope S := by
    intro x hx
    obtain ⟨hpos_c, hsum_lt⟩ := hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hpos_c hsum_lt
    -- Express x = (1 - ∑ c_i) • a₀ + ∑ c_i • (a₀ + i.val)
    let c : t → ℝ := fun i => b.repr (x - a₀) i
    have hrepr : ∑ i : t, c i • (i.val : E (k + 1)) = x - a₀ := by
      have h1 := b.sum_repr (x - a₀)
      simpa [b, c] using h1
    have hmem_a : ∀ i : t, a₀ + (i.val : E (k + 1)) ∈ S := fun i => by
      obtain ⟨a, haS, haeq⟩ := ht_sub i.property
      have heq : a₀ + i.val = a := by rw [← haeq]; dsimp only; abel
      rw [heq]; exact Finset.mem_coe.mp haS
    let T_idx : Finset (Option t) := Finset.univ
    let w : Option t → ℝ := fun o => match o with | none => 1 - ∑ i : t, c i | some i => c i
    let z : Option t → E (k + 1) := fun o => match o with | none => a₀ | some i => a₀ + i.val
    have hw_nn : ∀ o ∈ T_idx, 0 ≤ w o := by
      intro o _
      cases o with
      | none => dsimp only [w]; linarith
      | some i => exact (hpos_c i).le
    have hw_sum : ∑ o ∈ T_idx, w o = 1 := by
      dsimp only [T_idx]
      rw [Fintype.sum_option]
      dsimp only [w]; ring
    have hz_S : ∀ o ∈ T_idx, z o ∈ (S : Set (E (k + 1))) := by
      intro o _
      cases o with
      | none => exact Finset.mem_coe.mpr ha₀S
      | some i => exact Finset.mem_coe.mpr (hmem_a i)
    have hcm : T_idx.centerMass w z = x := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul]
      dsimp only [T_idx]
      rw [Fintype.sum_option]
      dsimp only [w, z]
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hrepr]
      rw [sub_smul, one_smul]; abel
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull T_idx hw_nn (by linarith) hz_S
  -- Nonempty point in f ⁻¹' U: x₀ = a₀ + ∑ i : t, (1 / (k + 2)) • i.val
  let x₀ : E (k + 1) := a₀ + ∑ i : t, (1 / ((k + 2 : ℕ) : ℝ)) • (i.val : E (k + 1))
  have hx₀_in : x₀ ∈ f ⁻¹' U := by
    have hfx₀ : ∀ i : t, f x₀ i = 1 / ((k + 2 : ℕ) : ℝ) := by
      intro i
      dsimp only [f, x₀]
      rw [add_sub_cancel_left, map_sum]
      simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hbi : ∀ j : t, (b.repr (j.val : E (k + 1))) i = if j = i then 1 else 0 := fun j => by
        have hb_eq : (j.val : E (k + 1)) = b j := by simp [b]
        rw [hb_eq, Module.Basis.repr_self, Finsupp.single_apply]
      simp_rw [hbi]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro i
      rw [hfx₀ i]
      positivity
    · simp only [Set.mem_ofPred_eq]
      have hsum : ∑ i : t, f x₀ i = ((k + 1 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) := by
        simp_rw [hfx₀, Finset.sum_const, Finset.card_univ, ht_card, nsmul_eq_mul]
      rw [hsum]
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [mul_one_div, div_lt_one hpos]
      exact_mod_cast Nat.lt_succ_self (k + 1)
  exact ⟨x₀, mem_interior.mpr ⟨f ⁻¹' U, hpre_sub, hU_open.preimage hf_cont, hx₀_in⟩⟩

-- Full Pyramid Volume Formula for ALL nonempty S : Finset (E (k + 1))!
lemma pyramid_vol_all {k : ℕ} (S : Finset (E (k + 1))) (hne : S.Nonempty) :
    ((k + 1 : ℕ) : ℝ) * polyVol S =
      ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S hne w.val * facetVol S hne w := by
  by_cases htop : vectorSpan ℝ (S : Set (E (k + 1))) = ⊤
  · -- Full-dimensional case: shift interior point to 0 and apply Minkowski Balancing!
    obtain ⟨x₀, hx₀⟩ := interior_polytope_nonempty_of_vectorSpan_eq_top hne htop
    let S' := S.image (· + (-x₀))
    have h0' : (0 : E (k + 1)) ∈ interior (polytope S') := by
      have hcoe : ((S' : Finset (E (k + 1))) : Set (E (k + 1))) =
          (AffineEquiv.constVAdd ℝ (E (k + 1)) (-x₀)).toAffineMap '' (S : Set (E (k + 1))) := by
        ext z
        simp only [S', Finset.coe_image, Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap,
          AffineEquiv.constVAdd_apply, vadd_eq_add]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm (-x₀) a⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, add_comm a (-x₀)⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, hr, fun y hy => ?_⟩
      have hyx : y + x₀ ∈ polytope S := hball (by
        rw [Metric.mem_ball] at hy ⊢; simpa [dist_eq_norm] using hy)
      unfold polytope
      rw [hcoe, ← AffineMap.image_convexHull]
      exact ⟨y + x₀, hyx, by simp⟩
    have hpyr' := pyramid_vol_of_zero_mem_interior (hne.image (· + (-x₀))) h0'
    have hbal' := minkowski_balancing (hne.image (· + (-x₀))) h0'
    let F_fin : Finset (Metric.sphere (0 : E (k + 1)) 1) := (facetCand_finite S hne).toFinset
    have hF_mem : ∀ w, w ∈ F_fin ↔ w ∈ facetCand S hne := fun w => Set.Finite.mem_toFinset _
    have hvol_eq : polyVol S = polyVol S' := (polyVol_translate S (-x₀)).symm
    rw [hvol_eq, hpyr']
    have hsum_S : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S hne w.val * facetVol S hne w) =
        ∑ w ∈ F_fin, suppFn S hne w.val * facetVol S hne w :=
      finsum_eq_sum_of_support_subset _ fun w hw => by
        rw [Finset.mem_coe, hF_mem]; by_contra hnot
        exact hw (by simp [facetVol_eq_zero_of_not_mem_facetCand hne hnot])
    have hsum_S' : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S' (hne.image _) w.val * facetVol S' (hne.image _) w) =
        ∑ w ∈ F_fin, suppFn S' (hne.image _) w.val * facetVol S hne w := by
      have hsupp : Function.support (fun w : Metric.sphere (0 : E (k + 1)) 1 =>
          suppFn S' (hne.image _) w.val * facetVol S' (hne.image _) w) ⊆ (F_fin : Set _) := by
        intro w hw
        rw [Finset.mem_coe, hF_mem]; by_contra hnot
        exact hw (by
          dsimp only [S']
          rw [facetVol_translate S hne (-x₀) w, facetVol_eq_zero_of_not_mem_facetCand hne hnot, mul_zero])
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [S']; rw [facetVol_translate S hne (-x₀) w]
    have hbal_fin : ∑ w ∈ F_fin, facetVol S hne w • w.val = 0 := by
      have hsupp : Function.support (fun w : Metric.sphere (0 : E (k + 1)) 1 =>
          facetVol S' (hne.image _) w • w.val) ⊆ (F_fin : Set _) := by
        intro w hw
        rw [Finset.mem_coe, hF_mem]; by_contra hnot
        exact hw (by
          dsimp only [S']
          rw [facetVol_translate S hne (-x₀) w, facetVol_eq_zero_of_not_mem_facetCand hne hnot, zero_smul])
      rw [finsum_eq_sum_of_support_subset _ hsupp] at hbal'
      have heq : (∑ w ∈ F_fin, facetVol S' (hne.image _) w • w.val) =
          ∑ w ∈ F_fin, facetVol S hne w • w.val :=
        Finset.sum_congr rfl fun w _ => by dsimp only [S']; rw [facetVol_translate S hne (-x₀) w]
      rwa [heq] at hbal'
    rw [hsum_S, hsum_S']
    have hdiff : (∑ w ∈ F_fin, suppFn S hne w.val * facetVol S hne w) -
        (∑ w ∈ F_fin, suppFn S' (hne.image _) w.val * facetVol S hne w) =
        inner ℝ x₀ (∑ w ∈ F_fin, facetVol S hne w • w.val) := by
      rw [← Finset.sum_sub_distrib, inner_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [S']
      rw [suppFn_translate S hne (-x₀) w.val, inner_neg_right, real_inner_smul_right, real_inner_comm]
      ring
    rw [hbal_fin, inner_zero_right] at hdiff
    linarith
  · -- Degenerate case: vectorSpan S ≠ ⊤, so polyVol S = 0 and RHS = 0!
    have hlt : Module.finrank ℝ (vectorSpan ℝ (S : Set (E (k + 1)))) < k + 1 := by
      have hle : Module.finrank ℝ (vectorSpan ℝ (S : Set (E (k + 1)))) ≤ k + 1 := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ (S : Set (E (k + 1))))
      refine lt_of_le_of_ne hle fun heq => htop ?_
      exact Submodule.eq_top_of_finrank_eq (by rw [heq, finrank_euclideanSpace_fin])
    have hlhs : polyVol S = 0 := polyVol_eq_zero_of_finrank_lt hlt
    rw [hlhs, mul_zero]
    symm
    by_cases hdimk : Module.finrank ℝ (vectorSpan ℝ (S : Set (E (k + 1)))) < k
    · -- Every face has finrank < k, so every facetVol = 0!
      refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
      have hnot : w ∉ facetCand S hne := by
        intro hw
        have hle : Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) ≤
            Module.finrank ℝ (vectorSpan ℝ (S : Set (E (k + 1)))) :=
          Submodule.finrank_mono (vectorSpan_mono ℝ
            (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        change Module.finrank ℝ (vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1)))) = k at hw
        omega
      rw [facetVol_eq_zero_of_not_mem_facetCand hne hnot, mul_zero]
    · -- finrank (vectorSpan S) = k: S lies in a single affine hyperplane with normals ±w₀!
      have hdim_eq : Module.finrank ℝ (vectorSpan ℝ (S : Set (E (k + 1)))) = k := by omega
      let V := vectorSpan ℝ (S : Set (E (k + 1)))
      have horth_dim : Module.finrank ℝ Vᗮ = 1 := by
        have h := V.finrank_add_finrank_orthogonal
        rw [hdim_eq, finrank_euclideanSpace_fin] at h
        omega
      have hne_bot : Vᗮ ≠ ⊥ := by intro h; rw [h, finrank_bot] at horth_dim; omega
      obtain ⟨u₀, hu₀V, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let w₀_val : E (k + 1) := ‖u₀‖⁻¹ • u₀
      have hw₀_norm : ‖w₀_val‖ = 1 := by
        dsimp only [w₀_val]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
      let w₀ : Metric.sphere (0 : E (k + 1)) 1 := ⟨w₀_val, Metric.mem_sphere.mpr (by simpa using hw₀_norm)⟩
      let nw₀ : Metric.sphere (0 : E (k + 1)) 1 := ⟨-w₀_val, Metric.mem_sphere.mpr (by simpa using hw₀_norm)⟩
      have hw₀_ne : w₀ ≠ nw₀ := by
        intro h
        have hv : w₀_val = -w₀_val := congrArg Subtype.val h
        have hv0 : w₀_val = 0 := by
          have : (2 : ℝ) • w₀_val = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv
          exact (smul_eq_zero.mp this).resolve_left (by norm_num)
        rw [hv0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
      have hw₀V : w₀_val ∈ Vᗮ := Vᗮ.smul_mem _ hu₀V
      have hspan : ℝ ∙ w₀_val = Vᗮ := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_singleton_le_iff_mem]; exact hw₀V
        · rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hw₀_norm; norm_num at hw₀_norm), horth_dim]
      -- Constant inner product on S
      obtain ⟨a₀, ha₀S⟩ := id hne
      have hconst_w₀ : ∀ a ∈ S, inner ℝ w₀_val a = inner ℝ w₀_val a₀ := fun a ha => by
        have hsub : a - a₀ ∈ V := vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr ha₀S)
        have h0 := hw₀V (a - a₀) hsub
        rw [real_inner_comm, inner_sub_right] at h0
        linarith
      have hsup_w₀ : suppFn S hne w₀.val = inner ℝ w₀_val a₀ := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun a ha => (hconst_w₀ a ha).le
        · exact Finset.le_sup' (f := fun a => inner ℝ w₀_val a) ha₀S
      have hsup_nw₀ : suppFn S hne nw₀.val = -inner ℝ w₀_val a₀ := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun a ha => by change inner ℝ (-w₀_val) a ≤ _; rw [inner_neg_left, hconst_w₀ a ha]
        · change -inner ℝ w₀_val a₀ ≤ S.sup' hne (fun a => inner ℝ (-w₀_val) a)
          rw [← inner_neg_left]
          exact Finset.le_sup' (f := fun a => inner ℝ (-w₀_val) a) ha₀S
      have hface_w₀ : suppFnFace S hne w₀.val = S := by
        ext a; simp only [suppFnFace, Finset.mem_filter, hsup_w₀, and_iff_left_iff_imp]
        exact hconst_w₀ a
      have hface_nw₀ : suppFnFace S hne nw₀.val = S := by
        ext a; simp only [suppFnFace, Finset.mem_filter, hsup_nw₀, and_iff_left_iff_imp]
        intro ha; change inner ℝ (-w₀_val) a = _; rw [inner_neg_left, hconst_w₀ a ha]
      -- Support of the finsum is contained in {w₀, nw₀}
      have hsupp : Function.support (fun w : Metric.sphere (0 : E (k + 1)) 1 =>
          suppFn S hne w.val * facetVol S hne w) ⊆ ({w₀, nw₀} : Finset (Metric.sphere (0 : E (k + 1)) 1)) := by
        intro w hw
        have hcand : w ∈ facetCand S hne := by
          by_contra hnot
          exact hw (by simp [facetVol_eq_zero_of_not_mem_facetCand hne hnot])
        have hVeq : vectorSpan ℝ (suppFnFace S hne w.val : Set (E (k + 1))) = V :=
          Submodule.eq_of_le_of_finrank_eq
            (vectorSpan_mono ℝ (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
            (by rw [hcand, hdim_eq])
        have hw_orth : w.val ∈ Vᗮ := by
          rw [Submodule.mem_orthogonal]
          intro v hv
          rw [← hVeq] at hv
          have h1 := vectorSpan_face_le_orthSubspace S hne w hv
          rw [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left] at h1
          exact h1
        rw [← hspan, Submodule.mem_span_singleton] at hw_orth
        obtain ⟨c, hc⟩ := hw_orth
        have hc_abs : |c| = 1 := by
          have h1 := sphere_norm_eq_one w
          rw [← hc, norm_smul, Real.norm_eq_abs, hw₀_norm, mul_one] at h1
          exact h1
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc_abs with rfl | rfl
        · left; apply Subtype.ext; simpa using hc.symm
        · right; apply Subtype.ext; simpa using hc.symm
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hw₀_ne]
      have hfv_eq : facetVol S hne w₀ = facetVol S hne nw₀ := by
        unfold facetVol
        rw [hface_w₀, hface_nw₀]
        refine polyVol_orthIso_indep w₀ nw₀ ?_ S ⟨inner ℝ w₀_val a₀, hconst_w₀⟩
        ext z
        simp only [orthSubspace, Submodule.mem_orthogonal_singleton_iff_inner_right, nw₀, w₀,
          inner_neg_left, neg_eq_zero]
      rw [hsup_w₀, hsup_nw₀, hfv_eq]
      ring

end Part4

/- ### Part 5: Inductive degree functional `deg k : PLAlg (E k) →ₗ[ℝ] ℝ` -/

section Part5

private def linFormAlg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : W) : PLAlg W :=
  ⟨fun z => inner ℝ z a, Algebra.subset_adjoin (linear_form_mem_PLGen a)⟩

private def hingeAlg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : W) : PLAlg W :=
  ⟨fun z => max 0 (inner ℝ z v), Algebra.subset_adjoin (hinge_mem_PLGen v)⟩

lemma linFormAlg_mem_homog1 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : W) :
    linFormAlg a ∈ Homog W 1 :=
  gen_mem_homog1 (linear_form_mem_PLGen a)

lemma projDeg_idem {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (d : ℕ) (f : PLAlg W) :
    projDeg d (projDeg d f) = projDeg d f := by
  have hmem : projDeg d f ∈ Homog W d := (projDeg_spec f).1 d
  simpa [projDeg] using projDeg_of_homog hmem d

private noncomputable def degFun : (k : ℕ) → PLAlg (E k) → ℝ
  | 0, f => (projDeg 0 f).val 0
  | k + 1, f => (1 / ((k + 1 : ℕ) : ℝ)) *
      ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1,
        degFun k (restrictAlg (orthIso w) (derivDir w.val (projDeg (k + 1) f)))

lemma degFun_props (k : ℕ) :
    (∀ f g : PLAlg (E k), degFun k (f + g) = degFun k f + degFun k g) ∧
    (∀ (r : ℝ) (f : PLAlg (E k)), degFun k (r • f) = r * degFun k f) ∧
    (∀ (S : Finset (E k)) (hne : S.Nonempty),
      degFun k ((suppFnAlg S hne) ^ k) = (Nat.factorial k : ℝ) * polyVol S) := by
  induction k with
  | zero =>
    refine ⟨fun f g => ?_, fun r f => ?_, fun S hne => ?_⟩
    · simp only [degFun, map_add]; rfl
    · simp only [degFun, map_smul]; rfl
    · simp only [degFun, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      have hp : projDeg 0 (1 : PLAlg (E 0)) = 1 := by
        simpa [projDeg] using projDeg_of_homog (one_mem_homog0 (W := E 0)) 0
      rw [hp, polyVol_zero S hne]; rfl
  | succ k ih =>
    obtain ⟨ih_add, ih_smul, ih_supp⟩ := ih
    let T : Metric.sphere (0 : E (k + 1)) 1 → PLAlg (E (k + 1)) → ℝ :=
      fun w f => degFun k (restrictAlg (orthIso w) (derivDir w.val (projDeg (k + 1) f)))
    have hT_add : ∀ w f g, T w (f + g) = T w f + T w g := fun w f g => by
      dsimp only [T]; rw [map_add, map_add, map_add, ih_add]
    have hT_smul : ∀ w (r : ℝ) f, T w (r • f) = r * T w f := fun w r f => by
      dsimp only [T]; rw [map_smul, map_smul, map_smul, ih_smul]
    have hT_zero : ∀ w, T w 0 = 0 := fun w => by
      have := hT_smul w 0 0; simpa using this
    have hT_supp : ∀ (S : Finset (E (k + 1))) (hne : S.Nonempty)
        (w : Metric.sphere (0 : E (k + 1)) 1),
        T w ((suppFnAlg S hne) ^ (k + 1)) =
          (Nat.factorial (k + 1) : ℝ) * (suppFn S hne w.val * facetVol S hne w) := by
      intro S hne w
      dsimp only [T]
      have hhom : (suppFnAlg S hne) ^ (k + 1) ∈ Homog (E (k + 1)) (k + 1) := by
        simpa using pow_mem_homog (m := k + 1) (suppFnAlg_mem_homog1 S hne)
      have hp : projDeg (k + 1) ((suppFnAlg S hne) ^ (k + 1)) = (suppFnAlg S hne) ^ (k + 1) := by
        simpa [projDeg] using projDeg_of_homog hhom (k + 1)
      rw [hp, derivDir_suppFn_pow, map_smul, map_pow, restrictAlg_suppFn, ih_smul, ih_supp]
      have halg : ∀ (S₁ S₂ : Finset (E k)), S₁ = S₂ →
          (((k + 1 : ℕ) : ℝ) * suppFn S hne w.val) * ((Nat.factorial k : ℝ) * polyVol S₁) =
            (Nat.factorial (k + 1) : ℝ) * (suppFn S hne w.val * polyVol S₂) := by
        rintro _ _ rfl; rw [Nat.factorial_succ, Nat.cast_mul]; ring
      exact halg _ _ (by ext x; simp)
    have hT_fin : ∀ f : PLAlg (E (k + 1)), (Function.support (fun w => T w f)).Finite := by
      intro f
      have hproj_eq : (fun w => T w f) = (fun w => T w (projDeg (k + 1) f)) := by
        funext w; dsimp only [T]; rw [projDeg_idem]
      rw [hproj_eq]
      refine Submodule.span_induction
        (p := fun h _ => (Function.support (fun w => T w h)).Finite) ?_ ?_ ?_ ?_
        (projDeg_mem_spanSuppPow f (k + 1))
      · rintro _ ⟨S, hne, rfl⟩
        refine (facetVol_support_finite S hne).subset fun w hw => ?_
        rw [Function.mem_support, hT_supp S hne w] at hw
        exact right_ne_zero_of_mul hw
      · have hemp : Function.support (fun w => T w 0) = ∅ := by
          ext w; simp [hT_zero]
        rw [hemp]; exact Set.finite_empty
      · intro h₁ h₂ _ _ ih₁ ih₂
        refine (ih₁.union ih₂).subset fun w hw => ?_
        rw [Function.mem_support, hT_add] at hw
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
        exact hw (by rw [hnot.1, hnot.2, add_zero])
      · intro r h _ ihh
        refine ihh.subset fun w hw => ?_
        rw [Function.mem_support, hT_smul] at hw
        exact right_ne_zero_of_mul hw
    refine ⟨fun f g => ?_, fun r f => ?_, fun S hne => ?_⟩
    · simp only [degFun]
      change (1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w (f + g)) =
        (1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w f) + (1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w g)
      simp_rw [hT_add]
      rw [finsum_add_distrib (hT_fin f) (hT_fin g), mul_add]
    · simp only [degFun]
      change (1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w (r • f)) =
        r * ((1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w f))
      let F : Finset (Metric.sphere (0 : E (k + 1)) 1) := (hT_fin f).toFinset
      have h1 : (∑ᶠ w, T w (r • f)) = ∑ w ∈ F, r * T w f := by
        rw [finsum_eq_sum_of_support_subset _ fun w hw => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          rw [Function.mem_support, hT_smul] at hw
          exact right_ne_zero_of_mul hw]
        exact Finset.sum_congr rfl fun w _ => hT_smul w r f
      have h2 : (∑ᶠ w, T w f) = ∑ w ∈ F, T w f :=
        finsum_eq_sum_of_support_subset _ fun w hw => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hw
      rw [h1, h2, ← Finset.mul_sum]; ring
    · simp only [degFun]
      change (1 / ((k + 1 : ℕ) : ℝ)) * (∑ᶠ w, T w ((suppFnAlg S hne) ^ (k + 1))) = _
      simp_rw [hT_supp S hne]
      let F : Finset (Metric.sphere (0 : E (k + 1)) 1) := (facetVol_support_finite S hne).toFinset
      have h1 : (∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1,
          (Nat.factorial (k + 1) : ℝ) * (suppFn S hne w.val * facetVol S hne w)) =
          (Nat.factorial (k + 1) : ℝ) *
            ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1, suppFn S hne w.val * facetVol S hne w := by
        rw [finsum_eq_sum_of_support_subset (s := F) _ fun w hw => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact right_ne_zero_of_mul hw]
        rw [finsum_eq_sum_of_support_subset (s := F) _ fun w hw => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hw]
        rw [Finset.mul_sum]
      rw [h1, ← pyramid_vol_all S hne]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk1]

private noncomputable def deg (k : ℕ) : PLAlg (E k) →ₗ[ℝ] ℝ where
  toFun := degFun k
  map_add' := (degFun_props k).1
  map_smul' r f := by simpa using (degFun_props k).2.1 r f

lemma deg_suppFn_pow (k : ℕ) (S : Finset (E k)) (hne : S.Nonempty) :
    deg k ((suppFnAlg S hne) ^ k) = (Nat.factorial k : ℝ) * polyVol S :=
  (degFun_props k).2.2 S hne

lemma deg_projDeg (k : ℕ) (f : PLAlg (E k)) : deg k (projDeg k f) = deg k f := by
  cases k with
  | zero =>
    change (projDeg 0 (projDeg 0 f)).val 0 = (projDeg 0 f).val 0
    rw [projDeg_idem]
  | succ k =>
    change (1 / ((k + 1 : ℕ) : ℝ)) * ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1,
      degFun k (restrictAlg (orthIso w) (derivDir w.val (projDeg (k + 1) (projDeg (k + 1) f)))) =
      (1 / ((k + 1 : ℕ) : ℝ)) * ∑ᶠ w : Metric.sphere (0 : E (k + 1)) 1,
        degFun k (restrictAlg (orthIso w) (derivDir w.val (projDeg (k + 1) f)))
    simp_rw [projDeg_idem]

-- Vanishing of `deg k` on multiples of any global linear form!
lemma deg_linear_form_mul (k : ℕ) (v : E k) (q : PLAlg (E k)) :
    deg k (linFormAlg v * q) = 0 := by
  rw [← deg_projDeg]
  cases k with
  | zero =>
    rw [projDeg_zero_mul_homog1 (linFormAlg_mem_homog1 v), map_zero]
  | succ m =>
    rw [projDeg_mul_homog1 (linFormAlg_mem_homog1 v) m]
    refine Submodule.span_induction
      (p := fun h _ => deg (m + 1) (linFormAlg v * h) = 0) ?_ ?_ ?_ ?_
      (projDeg_mem_spanSuppPow q m)
    · rintro _ ⟨S, hne, rfl⟩
      -- Expand deg (m+1) ((lam • linFormAlg v + suppFnAlg S hne)^(m+1)) = (m+1)! * polyVol S!
      let P : Polynomial ℝ := ∑ j ∈ Finset.range (m + 2),
        Polynomial.C ((((m + 1).choose j : ℕ) : ℝ) *
          deg (m + 1) ((linFormAlg v) ^ j * (suppFnAlg S hne) ^ (m + 1 - j))) * Polynomial.X ^ j
      have hPeval : ∀ lam : ℝ, P.eval lam = (Nat.factorial (m + 1) : ℝ) * polyVol S := by
        intro lam
        have hshift : suppFnAlg (S.image (· + lam • v)) (hne.image _) =
            lam • linFormAlg v + suppFnAlg S hne := by
          apply Subtype.ext; funext z
          change suppFn (S.image (· + lam • v)) (hne.image _) z = lam * inner ℝ z v + suppFn S hne z
          rw [suppFn_translate S hne (lam • v) z, real_inner_smul_right]; ring
        have hvol_eq : deg (m + 1) ((lam • linFormAlg v + suppFnAlg S hne) ^ (m + 1)) =
            (Nat.factorial (m + 1) : ℝ) * polyVol S := by
          rw [← hshift, deg_suppFn_pow (m + 1), polyVol_translate S (lam • v)]
        rw [← hvol_eq, add_pow, map_sum]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_pow]
        have hcast : ((lam ^ j • (linFormAlg v) ^ j) * (suppFnAlg S hne) ^ (m + 1 - j)) *
            (((m + 1).choose j : ℕ) : PLAlg (E (m + 1))) =
            ((((m + 1).choose j : ℕ) : ℝ) * lam ^ j) •
              ((linFormAlg v) ^ j * (suppFnAlg S hne) ^ (m + 1 - j)) := by
          rw [← map_natCast (algebraMap ℝ (PLAlg (E (m + 1)))), Algebra.algebraMap_eq_smul_one,
            mul_smul_comm, mul_one, smul_mul_assoc, smul_smul]
        rw [hcast, map_smul, smul_eq_mul]
        ring
      have hPeq : P = Polynomial.C ((Nat.factorial (m + 1) : ℝ) * polyVol S) :=
        poly_eq_of_eq_on_univ fun lam => by rw [hPeval lam, Polynomial.eval_C]
      have hcoeff1 : P.coeff 1 = 0 := by rw [hPeq, Polynomial.coeff_C_of_ne_zero one_ne_zero]
      have hcoeff1' : P.coeff 1 = (((m + 1).choose 1 : ℕ) : ℝ) *
          deg (m + 1) ((linFormAlg v) ^ 1 * (suppFnAlg S hne) ^ (m + 1 - 1)) := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hj1; simp [Ne.symm hj1]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hcoeff1', Nat.choose_one_right, pow_one, Nat.add_sub_cancel] at hcoeff1
      exact (mul_eq_zero.mp hcoeff1).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    · rw [mul_zero, map_zero]
    · intro h₁ h₂ _ _ ih₁ ih₂; rw [mul_add, map_add, ih₁, ih₂, add_zero]
    · intro r h _ ihh; rw [mul_smul_comm, map_smul, ihh, smul_zero]

-- Normalization of `deg k` on the product of unit hinges!
private noncomputable def cubeVerts {k : ℕ} (s : Finset (Fin k)) : Finset (E k) :=
  s.powerset.image (fun t => ∑ j ∈ t, EuclideanSpace.single j (1 : ℝ))

lemma cubeVerts_nonempty {k : ℕ} (s : Finset (Fin k)) : (cubeVerts s).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset s, by simp⟩⟩

lemma suppFn_cubeVerts {k : ℕ} (s : Finset (Fin k)) (z : E k) :
    suppFn (cubeVerts s) (cubeVerts_nonempty s) z =
      ∑ j ∈ s, max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ))) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    rw [inner_sum]
    calc ∑ j ∈ t, inner ℝ z (EuclideanSpace.single j (1 : ℝ))
        ≤ ∑ j ∈ t, max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ))) :=
          Finset.sum_le_sum fun j _ => le_max_right _ _
      _ ≤ ∑ j ∈ s, max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hts fun j _ _ => le_max_left _ _
  · let t := s.filter (fun j => 0 ≤ inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    have ht_mem : (∑ j ∈ t, EuclideanSpace.single j (1 : ℝ)) ∈ cubeVerts s :=
      Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩
    have heq : (∑ j ∈ s, max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ)))) =
        inner ℝ z (∑ j ∈ t, EuclideanSpace.single j (1 : ℝ)) := by
      rw [inner_sum, ← Finset.sum_filter_add_sum_filter_not s
        (fun j => 0 ≤ inner ℝ z (EuclideanSpace.single j (1 : ℝ)))]
      have hpos : (∑ j ∈ t, max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ)))) =
          ∑ j ∈ t, inner ℝ z (EuclideanSpace.single j (1 : ℝ)) :=
        Finset.sum_congr rfl fun j hj => max_eq_right (Finset.mem_filter.mp hj).2
      have hneg : (∑ j ∈ s.filter (fun j => ¬ 0 ≤ inner ℝ z (EuclideanSpace.single j (1 : ℝ))),
          max 0 (inner ℝ z (EuclideanSpace.single j (1 : ℝ)))) = 0 :=
        Finset.sum_eq_zero fun j hj => max_eq_left (le_of_not_ge (Finset.mem_filter.mp hj).2)
      rw [hpos, hneg, add_zero]
    rw [heq]
    exact Finset.le_sup' (f := fun a => inner ℝ z a) ht_mem

lemma polyVol_cubeVerts_of_ne_univ {k : ℕ} {s : Finset (Fin k)} (hs : s ≠ Finset.univ) :
    polyVol (cubeVerts s) = 0 := by
  have hex : ∃ j₀ : Fin k, j₀ ∉ s := by
    by_contra hall; push Not at hall
    exact hs (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hex
  refine polyVol_eq_zero_of_finrank_lt ?_
  let e0 : E k := EuclideanSpace.single j₀ (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrArg (fun x : E k => x j₀) h; simp [e0] at this
  have hle : vectorSpan ℝ (cubeVerts s : Set (E k)) ≤ (ℝ ∙ e0)ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ (ℝ ∙ e0)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
    have hzero : ∀ c ∈ cubeVerts s, inner ℝ e0 c = 0 := by
      intro c hc
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjne : j₀ ≠ j := fun heq => hj₀ (heq ▸ Finset.mem_powerset.mp ht hj)
      dsimp only [e0]
      rw [EuclideanSpace.inner_single_left]
      simp [hjne]
    rw [hzero a (Finset.mem_coe.mp ha), hzero b (Finset.mem_coe.mp hb), sub_self]
  have hdim_orth : Module.finrank ℝ ((ℝ ∙ e0)ᗮ : Submodule ℝ (E k)) < k := by
    have h := (ℝ ∙ e0).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton he0_ne, finrank_euclideanSpace_fin] at h
    omega
  exact lt_of_le_of_lt (Submodule.finrank_mono hle) hdim_orth

lemma polyVol_cubeVerts_univ (k : ℕ) : polyVol (cubeVerts (Finset.univ : Finset (Fin k))) = 1 := by
  have heq : polytope (cubeVerts (Finset.univ : Finset (Fin k))) =
      parallelepiped (EuclideanSpace.basisFun (Fin k) ℝ) := by
    apply le_antisymm
    · -- Every vertex is in parallelepiped, which is convex
      have hconv : Convex ℝ (parallelepiped (EuclideanSpace.basisFun (Fin k) ℝ)) := by
        intro x hx y hy a b ha hb hab
        rw [mem_parallelepiped_iff] at hx hy ⊢
        obtain ⟨cx, hcx, rfl⟩ := hx
        obtain ⟨cy, hcy, rfl⟩ := hy
        refine ⟨fun i => a * cx i + b * cy i, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
        · exact add_nonneg (mul_nonneg ha (hcx.1 i)) (mul_nonneg hb (hcy.1 i))
        · have h1 : cx i ≤ 1 := hcx.2 i
          have h2 : cy i ≤ 1 := hcy.2 i
          show a * cx i + b * cy i ≤ 1
          nlinarith
        · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      refine hconv.convexHull_subset_iff.mpr fun a ha => ?_
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      rw [mem_parallelepiped_iff]
      refine ⟨fun i => if i ∈ t then 1 else 0,
        ⟨fun i => by show (0 : ℝ) ≤ if i ∈ t then 1 else 0; split_ifs <;> norm_num,
         fun i => by show (if i ∈ t then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num⟩, ?_⟩
      symm
      simp_rw [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun i _ => ?_
      simp [EuclideanSpace.basisFun_apply]
    · -- Every point in parallelepiped is a convex combination of cube vertices via product weights!
      intro x hx
      rw [mem_parallelepiped_iff] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      let w : Finset (Fin k) → ℝ := fun t => ∏ i : Fin k, if i ∈ t then c i else (1 - c i)
      let z : Finset (Fin k) → E k := fun t => ∑ j ∈ t, EuclideanSpace.single j (1 : ℝ)
      have hw_nn : ∀ t ∈ (Finset.univ : Finset (Finset (Fin k))), 0 ≤ w t := fun t _ =>
        Finset.prod_nonneg fun i _ => by
          split_ifs
          · exact hc.1 i
          · have h2 : c i ≤ 1 := hc.2 i; linarith
      have hprod_sum : ∀ (S : Finset (Fin k)) (f g : Fin k → ℝ),
          ∑ t ∈ S.powerset, ∏ i ∈ S, (if i ∈ t then f i else g i) = ∏ i ∈ S, (f i + g i) := by
        intro S f g
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
          · have h1 : (∑ t ∈ S.powerset, ∏ i ∈ insert a S, (if i ∈ t then f i else g i)) =
                g a * ∑ t ∈ S.powerset, ∏ i ∈ S, (if i ∈ t then f i else g i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t ht => ?_
              have ha_not : a ∉ t := fun hm => ha (Finset.mem_powerset.mp ht hm)
              rw [Finset.prod_insert ha, if_neg ha_not]
            have h2 : (∑ t ∈ S.powerset.image (insert a), ∏ i ∈ insert a S, (if i ∈ t then f i else g i)) =
                f a * ∑ t ∈ S.powerset, ∏ i ∈ S, (if i ∈ t then f i else g i) := by
              rw [Finset.sum_image, Finset.mul_sum]
              · refine Finset.sum_congr rfl fun t ht => ?_
                rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a t)]
                congr 1
                refine Finset.prod_congr rfl fun i hi => ?_
                have hia : i ≠ a := fun h => ha (h ▸ hi)
                simp [hia]
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1n : a ∉ t₁ := fun hm => ha (Finset.mem_powerset.mp ht₁ hm)
                have h2n : a ∉ t₂ := fun hm => ha (Finset.mem_powerset.mp ht₂ hm)
                have e1 : (insert a t₁).erase a = t₁ := Finset.erase_insert h1n
                have e2 : (insert a t₂).erase a = t₂ := Finset.erase_insert h2n
                rw [← e1, ← e2, heq]
            rw [h1, h2, ih]; ring
          · rw [Finset.disjoint_left]
            intro t ht1 ht2
            obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht2
            exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a t'))
      have hw_sum : ∑ t : Finset (Fin k), w t = 1 := by
        have h := hprod_sum Finset.univ c (fun i => 1 - c i)
        simp only [Finset.powerset_univ, add_sub_cancel, Finset.prod_const_one] at h
        exact h
      have hcm : (Finset.univ : Finset (Finset (Fin k))).centerMass w z =
          ∑ i : Fin k, c i • EuclideanSpace.basisFun (Fin k) ℝ i := by
        rw [Finset.centerMass, hw_sum, inv_one, one_smul]
        ext j
        have hcoord : ∀ {ι : Type} (s : Finset ι) (F : ι → E k),
            (∑ i ∈ s, F i).ofLp j = ∑ i ∈ s, (F i).ofLp j := by
          intro ι s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        simp_rw [EuclideanSpace.basisFun_apply]
        rw [hcoord Finset.univ (fun t => w t • z t),
          hcoord Finset.univ (fun i => c i • EuclideanSpace.single i (1 : ℝ))]
        simp only [PiLp.smul_apply, smul_eq_mul]
        -- RHS at coordinate j is c j
        have hrhs : (∑ i : Fin k, c i * (EuclideanSpace.single i (1 : ℝ)).ofLp j) = c j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Ne.symm hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hrhs]
        -- LHS at coordinate j is ∑ t with j ∈ t, w t = c j
        have hlhs : (∑ t : Finset (Fin k), w t * (z t).ofLp j) =
            ∑ t ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun t => j ∈ t), w t := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hzt : (z t).ofLp j = if j ∈ t then 1 else 0 := by
            dsimp only [z]
            rw [hcoord]
            by_cases hj : j ∈ t
            · rw [if_pos hj, Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro h; exact absurd hj h
            · rw [if_neg hj]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hij : i ≠ j := fun h => hj (h ▸ hi)
              simp [Ne.symm hij]
          rw [hzt]; split_ifs <;> ring
        rw [hlhs]
        let S' := Finset.univ.erase j
        have hbij : (∑ t ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun t => j ∈ t), w t) =
            c j * ∑ t ∈ S'.powerset, ∏ i ∈ S', (if i ∈ t then c i else (1 - c i)) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun t => insert j t) ?_ ?_ ?_ ?_
          · intro t _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j t⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1n : j ∉ t₁ := fun hm => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp ht₁ hm)
            have h2n : j ∉ t₂ := fun hm => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp ht₂ hm)
            dsimp only at heq
            have e1 : (insert j t₁).erase j = t₁ := Finset.erase_insert h1n
            have e2 : (insert j t₂).erase j = t₂ := Finset.erase_insert h2n
            rw [← e1, ← e2, heq]
          · intro t ht
            have hjt : j ∈ t := (Finset.mem_filter.mp ht).2
            refine ⟨t.erase j, Finset.mem_powerset.mpr ?_, Finset.insert_erase hjt⟩
            intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
          · intro t _
            dsimp only [w]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos (Finset.mem_insert_self j t)]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [hij]
        rw [hbij, hprod_sum S' c (fun i => 1 - c i)]
        simp
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith) fun t _ =>
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr (Finset.subset_univ t), rfl⟩)
  unfold polyVol
  rw [heq, (EuclideanSpace.basisFun (Fin k) ℝ).volume_parallelepiped]
  simp

lemma deg_prod_unit_hinges (k : ℕ) :
    deg k (∏ j : Fin k, hingeAlg (EuclideanSpace.single j (1 : ℝ))) = 1 := by
  cases k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    change (projDeg 0 (1 : PLAlg (E 0))).val 0 = 1
    have hp : projDeg 0 (1 : PLAlg (E 0)) = 1 := by
      simpa [projDeg] using projDeg_of_homog (one_mem_homog0 (W := E 0)) 0
    rw [hp]; rfl
  | succ m =>
    have hpol := polarization_id (m + 1) (fun j : Fin (m + 1) => hingeAlg (EuclideanSpace.single j (1 : ℝ)))
    have hdeg := congrArg (deg (m + 1)) hpol
    have hrhs : deg (m + 1) (((Nat.factorial (m + 1) : ℕ) : PLAlg (E (m + 1))) *
        ∏ j : Fin (m + 1), hingeAlg (EuclideanSpace.single j (1 : ℝ))) =
        (Nat.factorial (m + 1) : ℝ) *
          deg (m + 1) (∏ j : Fin (m + 1), hingeAlg (EuclideanSpace.single j (1 : ℝ))) := by
      rw [← map_natCast (algebraMap ℝ (PLAlg (E (m + 1)))), Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rw [hrhs, map_sum] at hdeg
    have hterm : ∀ s : Finset (Fin (m + 1)),
        deg (m + 1) ((-1 : PLAlg (E (m + 1))) ^ (m + 1 - s.card) *
          (∑ j ∈ s, hingeAlg (EuclideanSpace.single j (1 : ℝ))) ^ (m + 1)) =
        if s = Finset.univ then (Nat.factorial (m + 1) : ℝ) else 0 := by
      intro s
      have hsign : (-1 : PLAlg (E (m + 1))) ^ (m + 1 - s.card) =
          algebraMap ℝ (PLAlg (E (m + 1))) ((-1 : ℝ) ^ (m + 1 - s.card)) := by
        rw [map_pow, map_neg, map_one]
      rw [hsign, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      have hsum_eq : (∑ j ∈ s, hingeAlg (EuclideanSpace.single j (1 : ℝ))) =
          suppFnAlg (cubeVerts s) (cubeVerts_nonempty s) := by
        apply Subtype.ext; funext z
        rw [plAlg_sum_val]
        exact (suppFn_cubeVerts s z).symm
      rw [hsum_eq, deg_suppFn_pow (m + 1)]
      by_cases hs : s = Finset.univ
      · subst hs
        rw [if_pos rfl, polyVol_cubeVerts_univ, Finset.card_univ, Fintype.card_fin,
          Nat.sub_self, pow_zero, one_mul, mul_one]
      · rw [if_neg hs, polyVol_cubeVerts_of_ne_univ hs, mul_zero, mul_zero]
    simp_rw [hterm] at hdeg
    rw [Finset.sum_ite_eq' Finset.univ Finset.univ, if_pos (Finset.mem_univ _)] at hdeg
    have hfact : (Nat.factorial (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (Nat.factorial (m + 1) : ℝ) *
        deg (m + 1) (∏ j : Fin (m + 1), hingeAlg (EuclideanSpace.single j (1 : ℝ))) =
        (Nat.factorial (m + 1) : ℝ) * 1 := by linarith
    exact mul_left_cancel₀ hfact h1

end Part5

/- ### Part 6: Iterated leading-term hom `iterLw` and final assembly of `H2` -/

section Part6

private noncomputable def iterLw {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    (r : ℕ) → (Fin r → W) → (PLAlg W →ₐ[ℝ] PLAlg W)
  | 0, _ => AlgHom.id ℝ (PLAlg W)
  | r + 1, v => (iterLw r (fun i => v i.succ)).comp (Lw (v 0))

lemma iterLw_linForm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ∀ (r : ℕ) (v : Fin r → W) (a : W), iterLw r v (linFormAlg a) = linFormAlg a := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro v a
    change iterLw r (fun i => v i.succ) (Lw (v 0) (linFormAlg a)) = linFormAlg a
    rw [show Lw (v 0) (linFormAlg a) = linFormAlg a from Lw_linear_form (v 0) a]
    exact ih (fun i => v i.succ) a

lemma iterLw_hinge_orth {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ∀ (r : ℕ) (v : Fin r → W) (x : W), (∀ i, inner ℝ (v i) x = 0) →
      iterLw r v (hingeAlg x) = hingeAlg x := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro v x horth
    change iterLw r (fun i => v i.succ) (Lw (v 0) (hingeAlg x)) = hingeAlg x
    rw [show Lw (v 0) (hingeAlg x) = hingeAlg x from Lw_hinge_orth (v 0) x (horth 0)]
    exact ih (fun i => v i.succ) x (fun i => horth i.succ)

lemma iterLw_hinge_nonorth {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ∀ (r : ℕ) (v : Fin r → W) (x : W), (∃ i, inner ℝ (v i) x ≠ 0) →
      iterLw r v (hingeAlg x) = 0 ∨ iterLw r v (hingeAlg x) = linFormAlg x := by
  intro r
  induction r with
  | zero => intro _ _ ⟨i, _⟩; exact Fin.elim0 i
  | succ r ih =>
    intro v x ⟨i, hi⟩
    change iterLw r (fun j => v j.succ) (Lw (v 0) (hingeAlg x)) = 0 ∨
      iterLw r (fun j => v j.succ) (Lw (v 0) (hingeAlg x)) = linFormAlg x
    rcases lt_trichotomy (inner ℝ (v 0) x) 0 with hneg | hzero | hpos
    · left
      rw [show Lw (v 0) (hingeAlg x) = 0 from Lw_hinge_neg (v 0) x hneg, map_zero]
    · rw [show Lw (v 0) (hingeAlg x) = hingeAlg x from Lw_hinge_orth (v 0) x hzero]
      have hex : ∃ j : Fin r, inner ℝ (v j.succ) x ≠ 0 := by
        refine Fin.cases ?_ (fun j => fun hj => ⟨j, hj⟩) i hi
        intro h0; exact absurd hzero h0
      exact ih (fun j => v j.succ) x hex
    · right
      rw [show Lw (v 0) (hingeAlg x) = linFormAlg x from Lw_hinge_pos (v 0) x hpos]
      exact iterLw_linForm r (fun j => v j.succ) x

end Part6

end LefschetzH2Proof

private theorem volumeTests : VolumeTestsStmt := by
  intro n A hA R _ _ φ hsurj hker s hs h U
  subst hA
  open LefschetzH2Proof in
  let k : ℕ := Module.finrank ℝ U
  let m : ℕ := Module.finrank ℝ Uᗮ
  let bU := stdOrthonormalBasis ℝ U
  let bPerp := stdOrthonormalBasis ℝ Uᗮ
  let Φ : PLAlg (E n) →ₐ[ℝ] PLAlg (E n) := iterLw m (fun i => (bPerp i : E n))
  let ιU : E k →ₗᵢ[ℝ] E n := U.subtypeₗᵢ.comp bU.repr.symm.toLinearIsometry
  let Ψ : PLAlg (E n) →ₐ[ℝ] PLAlg (E k) := (restrictAlg ιU).comp Φ
  let L : PLAlg (E n) →ₗ[ℝ] ℝ := (deg k).comp Ψ.toLinearMap
  have hΨ_lin : ∀ w : E n, Ψ (linFormAlg w) = linFormAlg (LinearMap.adjoint ιU.toLinearMap w) := by
    intro w
    change restrictAlg ιU (Φ (linFormAlg w)) = _
    rw [iterLw_linForm]
    apply Subtype.ext; funext u
    change inner ℝ (ιU u) w = inner ℝ u (LinearMap.adjoint ιU.toLinearMap w)
    exact (LinearMap.adjoint_inner_right ιU.toLinearMap u w).symm
  -- L vanishes on the ideal J generated by global linear forms
  let J : Ideal (PLAlg (E n)) := Ideal.span { g : PLAlg (E n) | ∃ w : E n, ∀ z, g.val z = inner ℝ z w }
  have hL_J : ∀ f ∈ J, L f = 0 := by
    have hall : ∀ f ∈ J, ∀ q : PLAlg (E n), L (q * f) = 0 := by
      intro f hf
      refine Submodule.span_induction
        (p := fun x _ => ∀ q : PLAlg (E n), L (q * x) = 0) ?_ ?_ ?_ ?_ hf
      · rintro g ⟨w, hw⟩ q
        have hgw : g = linFormAlg w := Subtype.ext (funext hw)
        rw [hgw]
        change deg k (Ψ (q * linFormAlg w)) = 0
        rw [map_mul, hΨ_lin w, mul_comm]
        exact deg_linear_form_mul k (LinearMap.adjoint ιU.toLinearMap w) (Ψ q)
      · intro q; rw [mul_zero, map_zero]
      · intro x y _ _ ihx ihy q; rw [mul_add, map_add, ihx q, ihy q, add_zero]
      · intro r x _ ihx q
        change L (q * (r * x)) = 0
        rw [← mul_assoc]
        exact ihx (q * r)
    intro f hf
    simpa using hall f hf 1
  -- Descend L along surjective φ to D : R →ₗ[ℝ] ℝ
  have hL_well : ∀ f₁ f₂ : PLAlg (E n), φ f₁ = φ f₂ → L f₁ = L f₂ := by
    intro f₁ f₂ heq
    have h0 : φ (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    have hmem : f₁ - f₂ ∈ J := (hker (f₁ - f₂)).mp h0
    have hL0 : L (f₁ - f₂) = 0 := hL_J (f₁ - f₂) hmem
    rw [map_sub] at hL0
    linarith
  let D : R →ₗ[ℝ] ℝ :=
    { toFun := fun y => L (hsurj y).choose
      map_add' := fun y₁ y₂ => by
        rw [← map_add L]
        refine hL_well _ _ ?_
        rw [map_add, (hsurj (y₁ + y₂)).choose_spec, (hsurj y₁).choose_spec, (hsurj y₂).choose_spec]
      map_smul' := fun r y => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← smul_eq_mul, ← map_smul L]
        refine hL_well _ _ ?_
        rw [map_smul, (hsurj (r • y)).choose_spec, (hsurj y).choose_spec] }
  have hD_φ : ∀ f : PLAlg (E n), D (φ f) = L f := fun f =>
    hL_well (hsurj (φ f)).choose f (hsurj (φ f)).choose_spec
  have hs_eq : ∀ v : E n, s v = hingeAlg v := fun v => Subtype.ext (funext (hs v))
  refine ⟨D, ?_, ?_⟩
  · -- D (∏ j, h (bU j)) = 1
    have hprod : (∏ j : Fin k, h (bU j : E n)) = φ (∏ j : Fin k, hingeAlg (bU j : E n)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => by simp only [h, Function.comp_apply, hs_eq]
    rw [hprod, hD_φ]
    change deg k (Ψ (∏ j : Fin k, hingeAlg (bU j : E n))) = 1
    rw [map_prod]
    have hterm : ∀ j : Fin k, Ψ (hingeAlg (bU j : E n)) = hingeAlg (EuclideanSpace.single j (1 : ℝ)) := by
      intro j
      change restrictAlg ιU (Φ (hingeAlg (bU j : E n))) = _
      have horth : ∀ i : Fin m, inner ℝ (bPerp i : E n) (bU j : E n) = 0 := fun i => by
        rw [real_inner_comm]
        exact (bPerp i).property (bU j : E n) (bU j).property
      rw [iterLw_hinge_orth m (fun i => (bPerp i : E n)) (bU j : E n) horth]
      apply Subtype.ext; funext u
      change max 0 (inner ℝ (ιU u) (bU j : E n)) = max 0 (inner ℝ u (EuclideanSpace.single j (1 : ℝ)))
      congr 1
      change inner ℝ ((bU.repr.symm u : U) : E n) ((bU j : U) : E n) = _
      change inner ℝ (bU.repr.symm u) (bU j) = _
      rw [← bU.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply, bU.repr_self]
    simp_rw [hterm]
    exact deg_prod_unit_hinges k
  · -- ∀ v ∉ U, ∀ y, D (h v * y) = 0
    intro v hv y
    obtain ⟨q, rfl⟩ := hsurj y
    have hmul : h v * φ q = φ (hingeAlg v * q) := by
      rw [map_mul]; simp only [h, Function.comp_apply, hs_eq]
    rw [hmul, hD_φ]
    change deg k (Ψ (hingeAlg v * q)) = 0
    rw [map_mul]
    have hnonorth : ∃ i : Fin m, inner ℝ (bPerp i : E n) v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hvU : v ∈ Uᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hrepr := bPerp.sum_repr ⟨u, hu⟩
        have hu_eq : u = ∑ i : Fin m, (bPerp.repr ⟨u, hu⟩ i) • (bPerp i : E n) := by
          have := congrArg (Subtype.val : Uᗮ → E n) hrepr
          simpa using this.symm
        rw [hu_eq, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left, hall i, mul_zero]
      rw [Submodule.orthogonal_orthogonal] at hvU
      exact hv hvU
    rcases iterLw_hinge_nonorth m (fun i => (bPerp i : E n)) v hnonorth with h0 | hlin
    · change deg k (restrictAlg ιU (Φ (hingeAlg v)) * Ψ q) = 0
      rw [h0, map_zero, zero_mul, map_zero]
    · change deg k (restrictAlg ιU (Φ (hingeAlg v)) * Ψ q) = 0
      rw [hlin]
      have hrl : restrictAlg ιU (linFormAlg v) = linFormAlg (LinearMap.adjoint ιU.toLinearMap v) := by
        apply Subtype.ext; funext u
        change inner ℝ (ιU u) v = inner ℝ u (LinearMap.adjoint ιU.toLinearMap v)
        exact (LinearMap.adjoint_inner_right ιU.toLinearMap u v).symm
      rw [hrl]
      exact deg_linear_form_mul k (LinearMap.adjoint ιU.toLinearMap v) (Ψ q)

end H3Reference
end Mod_H3Reference

section Mod_H3ConcreteMin
namespace H3Transfer
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
end H3Transfer

namespace H3Signs
open H3Transfer
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {n : ℕ} (v : ι → E n)

private def marks (z : E n) : Finset (ι × Bool) :=
  Finset.univ.filter fun p => if p.2 then 0 < inner ℝ z (v p.1) else inner ℝ z (v p.1) < 0

private def wall (z w : E n) := ∃ i, 0 < inner ℝ z (v i) ∧ inner ℝ w (v i) < 0

private def F (a : ι → ℝ) (z : E n) := ∑ i, a i * max 0 (inner ℝ z (v i))

private theorem perturb (z w : E n) : ∃ t : ℝ, marks v z ⊆ marks v (t • z + w) := by
  let f (i : ι) := |inner ℝ w (v i) / inner ℝ z (v i)|
  let t := (∑ i, f i) + 1
  refine ⟨t, ?_⟩
  rintro ⟨i, b⟩ hb
  have hi : f i < t := lt_add_of_le_of_pos
    (Finset.single_le_sum (f := f) (fun j _ => abs_nonneg _) (Finset.mem_univ i)) zero_lt_one
  have zero : inner ℝ z (v i) ≠ 0 := by
    intro e
    cases b <;> simp [marks, e] at hb
  have hp : 0 < t + inner ℝ w (v i) / inner ℝ z (v i) := by
    have hl := (abs_lt.mp hi).1
    linarith
  have eq : inner ℝ (t • z + w) (v i) =
      (t + inner ℝ w (v i) / inner ℝ z (v i)) * inner ℝ z (v i) := by
    rw [inner_add_left, real_inner_smul_left, add_mul t (_ / _), div_mul_cancel₀ _ zero]
  cases b <;> simp [marks, eq] at hb ⊢
  · exact mul_neg_of_pos_of_neg hp hb
  · exact mul_pos hp hb
end
end H3Signs

namespace H3Concrete
open H3Transfer
noncomputable section
private abbrev FunR (n : ℕ) := E n → ℝ
private def PL {n : ℕ} (f : E n → ℝ) := Continuous f ∧
  ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w
private def allPP (n : ℕ) := Algebra.adjoin ℝ {f : FunR n | PL f}
private abbrev PP (n : ℕ) := ↥(allPP n)
private def Lin (n : ℕ) : Set (PP n) := {g | ∃ w : E n, ∀ z, g.val z = inner ℝ z w}
end
end H3Concrete
end Mod_H3ConcreteMin

section Mod_H3Inclusion
/- Full column rank of the unsigned inclusion matrix, over the reals.
First extend the row equations to all larger sets, by counting deletions.
Then take finite differences to require an arbitrary subset of the column. -/

open scoped Classical
namespace H3Boolean
variable {ι J : Type} [Fintype J] {k l : ℕ}
  (S : J → Finset ι) (a : J → ℝ)

private noncomputable def row (T : Finset ι) := ∑ j, if S j ⊆ T then a j else 0

private theorem larger (size : ∀ j, (S j).card = k) (kl : k ≤ l)
    (hz : ∀ T : Finset ι, T.card = l → row S a T = 0)
    (T : Finset ι) (ht : l ≤ T.card) : row S a T = 0 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases ht.eq_or_lt with he|he
    · exact hz T he.symm
    have zero : ∑ i ∈ T, row S a (T.erase i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ih _ (Finset.erase_ssubset hi) (by rw [Finset.card_erase_of_mem hi]; omega)
    have count (j : J) : (∑ i ∈ T, if S j ⊆ T.erase i then a j else 0) =
        ((T.card - k : ℕ) : ℝ) * (if S j ⊆ T then a j else 0) := by
      by_cases h : S j ⊆ T
      · rw [if_pos h]
        have hf : T.filter (fun i => S j ⊆ T.erase i) = T \ S j := by
          ext i
          rw [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨hi,e⟩ => ⟨hi,fun bad => Finset.notMem_erase _ _ (e bad)⟩,
            fun ⟨hi,e⟩ => ⟨hi,fun x hx => Finset.mem_erase.mpr ⟨fun hxi => e (hxi ▸ hx),h hx⟩⟩⟩
        rw [← Finset.sum_filter,hf,Finset.sum_const,Finset.card_sdiff_of_subset h,size,nsmul_eq_mul]
      rw [if_neg h,mul_zero]
      exact Finset.sum_eq_zero fun i _ => if_neg fun sub => h (sub.trans (Finset.erase_subset i T))
    unfold row at zero ⊢
    rw [Finset.sum_comm] at zero
    simp_rw [count] at zero
    rw [← Finset.mul_sum] at zero
    have nz : ((T.card - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp zero).resolve_left nz

private theorem differences (size : ∀ j, (S j).card = k) (kl : k ≤ l)
    (hz : ∀ T : Finset ι, T.card = l → row S a T = 0)
    (U T : Finset ι) (sub : U ⊆ T) (ht : l + U.card ≤ T.card) :
    (∑ j, if U ⊆ S j ∧ S j ⊆ T then a j else 0) = 0 := by
  induction U using Finset.induction_on generalizing T with
  | empty => simpa [row] using larger S a size kl hz T (by simpa using ht)
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi] at ht
    obtain ⟨hit,hu⟩ := Finset.insert_subset_iff.mp sub
    have h₁ := ih T hu (by omega)
    have h₂ := ih (T.erase i) (fun x hx => Finset.mem_erase.mpr
      ⟨fun e => hi (e ▸ hx),hu hx⟩) (by rw [Finset.card_erase_of_mem hit]; omega)
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h₁ h₂).trans (sub_self 0))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have he : S j ⊆ T.erase i ↔ S j ⊆ T ∧ i ∉ S j := by
      exact ⟨fun h => ⟨h.trans (Finset.erase_subset _ _),fun bad => Finset.notMem_erase _ _ (h bad)⟩,
        fun ⟨h,e⟩ x hx => Finset.mem_erase.mpr ⟨fun hxi => e (hxi ▸ hx),h hx⟩⟩
    simp only [he,Finset.insert_subset_iff]
    by_cases h : i ∈ S j <;> simp [h]

theorem inclusion_injective [Fintype ι] (inj : Function.Injective S) (size : ∀ j, (S j).card = k)
    (kl : k ≤ l) (cap : l+k ≤ Fintype.card ι)
    (hz : ∀ T : Finset ι, T.card = l → row S a T = 0) (j : J) : a j = 0 := by
  have h := differences S a size kl hz (S j) Finset.univ (Finset.subset_univ _)
    (by rw [size,Finset.card_univ]; exact cap)
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ ne
    apply if_neg
    exact fun h => ne (inj (Finset.eq_of_subset_of_card_le h.1 (by rw [size,size])).symm)
  · simp

end H3Boolean
end Mod_H3Inclusion

section Mod_H3Boolean
/- Boolean powers in a commutative algebra with square-zero generators.
The tests see one l-set each and annihilate all factors outside it. -/
noncomputable section
open scoped Classical Pointwise
namespace H3Boolean
variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℝ R] (b : ι → R)
  (sq : ∀ i, b i * b i = 0)

include sq

omit [Fintype ι] [Algebra ℝ R] in
private theorem repeat_zero (S : Finset ι) (i : ι) (hi : i ∈ S) :
    b i * (∏ j ∈ S, b j) = 0 := by
  rw [← Finset.mul_prod_erase _ b hi,← mul_assoc,sq,zero_mul]

private theorem represent (k : ℕ) (x : R) (hx : x ∈ (Submodule.span ℝ (Set.range b))^k) :
    ∃ c : {S : Finset ι // S.card = k} → ℝ,
      (∑ S, c S • (∏ i ∈ S.val, b i)) = x := by
  let f := fun S : {S : Finset ι // S.card = k} => ∏ i ∈ S.val, b i
  apply (Submodule.mem_span_range_iff_exists_fun (R := ℝ) (v := f) (x := x)).mp
  rw [Submodule.span_pow] at hx
  refine Submodule.span_le.mpr ?_ hx
  intro y hy
  change y ∈ (Set.range b)^k at hy
  suffices y = 0 ∨ ∃ S : Finset ι, S.card = k ∧ ∏ i ∈ S, b i = y by
    rcases this with rfl|⟨S,hS,he⟩
    · exact zero_mem _
    exact Submodule.subset_span ⟨⟨S,hS⟩,he⟩
  clear hx f
  induction k generalizing y with
  | zero =>
    rw [pow_zero,Set.mem_one] at hy
    exact Or.inr ⟨∅,rfl,by simp [hy]⟩
  | succ k ih =>
    rw [pow_succ'] at hy
    obtain ⟨_,⟨i,rfl⟩,z,hz,rfl⟩ := Set.mem_mul.mp hy
    rcases ih hz with rfl|⟨S,hS,rfl⟩
    · exact Or.inl (mul_zero _)
    by_cases hi : i ∈ S
    · exact Or.inl (repeat_zero b sq S i hi)
    exact Or.inr ⟨insert i S,by rw [Finset.card_insert_of_notMem hi,hS],Finset.prod_insert hi⟩

private theorem reading (T : Finset ι) (D : R →ₗ[ℝ] ℝ)
    (off : ∀ i ∉ T, ∀ y, D (b i * y) = 0)
    (m : ℕ) (S : Finset ι) (card : S.card + m = T.card) :
    D ((∑ i, b i)^m * (∏ i ∈ S, b i)) =
      if S ⊆ T then (m.factorial : ℝ) * D (∏ i ∈ T, b i) else 0 := by
  induction m generalizing S with
  | zero =>
    rw [pow_zero,one_mul]
    by_cases sub : S ⊆ T
    · have e := Finset.eq_of_subset_of_card_le sub (by omega)
      simp [e]
    rw [if_neg sub]
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp sub
    rw [← Finset.mul_prod_erase _ b hi,off _ hn]
  | succ m ih =>
    rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum,map_sum]
    have term (i : ι) :
        D ((∑ j, b j)^m * (b i * (∏ j ∈ S, b j))) =
        if i ∈ T \ S then (if S ⊆ T then (m.factorial : ℝ) * D (∏ j ∈ T, b j) else 0) else 0 := by
      by_cases hi : i ∈ S
      · simp [repeat_zero b sq S i hi,hi]
      rw [← Finset.prod_insert hi,ih _ (by rw [Finset.card_insert_of_notMem hi];omega)]
      simp only [Finset.insert_subset_iff,Finset.mem_sdiff]
      by_cases h : i ∈ T <;> simp [hi,h]
    simp_rw [term]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    split
    · rename_i sub
      rw [Finset.card_sdiff_of_subset sub,show T.card-S.card = m+1 by omega,
        Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    · rw [mul_zero]

theorem injective {k m : ℕ} (cap : (k+m)+k ≤ Fintype.card ι)
    (tests : ∀ T : Finset ι, T.card = k+m → ∃ D : R →ₗ[ℝ] ℝ,
      D (∏ i ∈ T, b i) ≠ 0 ∧ ∀ i ∉ T, ∀ y, D (b i * y) = 0)
    (x : R) (hx : x ∈ (Submodule.span ℝ (Set.range b))^k)
    (hz : (∑ i, b i)^m * x = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := represent b sq k x hx
  let S := fun j : {S : Finset ι // S.card = k} => j.val
  have hzrow (T : Finset ι) (ht : T.card = k+m) : row S c T = 0 := by
    obtain ⟨D,hn,off⟩ := tests T ht
    have e := congrArg D hz
    rw [Finset.mul_sum,map_sum,map_zero] at e
    have nz : (m.factorial : ℝ) * D (∏ i ∈ T, b i) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hn
    apply (mul_eq_zero.mp _).resolve_right nz
    unfold row
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro j _
    rw [mul_smul_comm,map_smul,smul_eq_mul,reading b sq T D off m j.val (by rw [j.property,ht])]
    by_cases h : j.val ⊆ T <;> simp [S,h]
  have cz := inclusion_injective S c Subtype.val_injective (fun j => j.property)
    (Nat.le_add_right k m) cap hzrow
  exact Finset.sum_eq_zero fun j _ => by rw [cz,zero_smul]

end H3Boolean
end
end Mod_H3Boolean

section Mod_H3General
/- The general-position case of R1.H3, for every allowed k.
The only additional hypothesis is independence up to size n-k+1.
The sign condition on the original sum is used, not positivity of the input list. -/

open scoped Classical InnerProductSpace
open H3Transfer H3Signs
noncomputable section
namespace H3Concrete
variable {n k : ℕ} {ι : Type} [Fintype ι] (v : ι → E n)

private def GeneralPosition (l : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ l+1 → LinearIndepOn ℝ v (S : Set ι)

omit [Fintype ι] in
theorem outside_span {l : ℕ} (gp : GeneralPosition v l) (S : Finset ι) (hS : S.card ≤ l)
    {i : ι} (hi : i ∉ S) : v i ∉ Submodule.span ℝ (v '' (S : Set ι)) := by
  have h := gp (insert i S) (by rw [Finset.card_insert_of_notMem hi];omega)
  rw [Finset.coe_insert] at h
  exact ((linearIndepOn_insert (show i ∉ (S : Set ι) from hi)).mp h).2

/-- Find a point on just the desired wall. -/
theorem isolate {l : ℕ} (gp : GeneralPosition v l) (hl : 1 ≤ l) (i : ι) :
    ∃ z : E n, inner ℝ z (v i) = 0 ∧ ∀ j, j ≠ i → inner ℝ z (v j) ≠ 0 := by
  let W := (ℝ ∙ v i)ᗮ
  let p := fun j : {j : ι // j ≠ i} => ((ℝ ∙ v j.val)ᗮ).comap W.subtype
  have proper (j : {j : ι // j ≠ i}) : p j ≠ ⊤ := by
    intro h
    have le : W ≤ (ℝ ∙ v j.val)ᗮ := by
      intro x hx
      change (⟨x,hx⟩ : W) ∈ p j
      rw [h]; trivial
    have he := Submodule.orthogonal_le le
    unfold W at he
    rw [Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal] at he
    have bad := outside_span v gp {i} (by simpa using hl) (i := j.val) (by simpa using j.property)
    simp only [Finset.coe_singleton,Set.image_singleton] at bad
    exact bad ((Submodule.span_singleton_le_iff_mem _ _).mp he)
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p proper
  refine ⟨z.val,Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property,fun j ne e => ?_⟩
  exact hz ⟨j,ne⟩ (show z.val ∈ (ℝ ∙ v j)ᗮ from
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr e)

theorem strict_positive {l : ℕ} (gp : GeneralPosition v l) (hl : 1 ≤ l) (a : ι → ℝ)
    (strict : ∀ z w, wall v z w → F v a (z+w) < F v a z + F v a w) (i : ι) : 0 < a i := by
  obtain ⟨z,hz,hn⟩ := isolate v gp hl i
  have nv : v i ≠ 0 := (gp {i} (by simp)).ne_zero (by simp)
  have pos := real_inner_self_pos.mpr nv
  obtain ⟨t,ht⟩ := perturb v z (v i)
  obtain ⟨u,hu⟩ := perturb v z (-v i)
  let p := t • z + v i
  let q := u • z + -v i
  have hp : inner ℝ p (v i) = inner ℝ (v i) (v i) := by
    simp [p,inner_add_left,real_inner_smul_left,hz]
  have hq : inner ℝ q (v i) = -inner ℝ (v i) (v i) := by
    simp [q,inner_add_left,real_inner_smul_left,hz,inner_neg_left]
  have lt := sub_pos.mpr (strict p q ⟨i,by rw [hp]; exact pos,by rw [hq]; exact neg_neg_of_pos pos⟩)
  unfold F at lt
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_eq_single i] at lt
  · rw [inner_add_left p q (v i),hp,hq,add_neg_cancel,max_self,max_eq_right pos.le,
      max_eq_left (neg_nonpos.mpr pos.le),mul_zero,add_zero,sub_zero] at lt
    exact pos_of_mul_pos_left lt pos.le
  · intro j _ ne
    rw [inner_add_left p q (v j)]
    rcases lt_or_gt_of_ne (hn j ne) with h|h
    · have h₁ : inner ℝ p (v j) < 0 := by
        have he := @ht (j,false) (by simp [marks,h]);simpa [marks,p] using he
      have h₂ : inner ℝ q (v j) < 0 := by
        have he := @hu (j,false) (by simp [marks,h]);simpa [marks,q] using he
      rw [max_eq_left h₁.le,max_eq_left h₂.le,max_eq_left (add_nonpos h₁.le h₂.le)]
      simp
    have h₁ : 0 < inner ℝ p (v j) := by
      have he := @ht (j,true) (by simp [marks,h]);simpa [marks,p] using he
    have h₂ : 0 < inner ℝ q (v j) := by
      have he := @hu (j,true) (by simp [marks,h]);simpa [marks,q] using he
    rw [max_eq_right h₁.le,max_eq_right h₂.le,max_eq_right (add_nonneg h₁.le h₂.le),
      mul_add,sub_self]
  · simp

variable {R : Type} [CommRing R] [Algebra ℝ R] (φ : PP n →ₐ[ℝ] R)
  (sur : Function.Surjective φ) (ker : ∀ f, φ f = 0 ↔ f ∈ Ideal.span (Lin n))
  (s : E n → PP n) (hs : ∀ u z, (s u).val z = max 0 (inner ℝ z u))

include ker hs in
theorem hinge_square (u : E n) : φ (s u) * φ (s u) = 0 := by
  have eq : φ (s u - s (-u)) = 0 := by
    refine (ker _).mpr (Ideal.subset_span ⟨u,fun x => ?_⟩)
    change (s u).val x - (s (-u)).val x = _
    rw [hs,hs,inner_neg_right,max_comm,max_comm 0,max_zero_sub_max_neg_zero_eq_self]
  rw [map_sub,sub_eq_zero] at eq
  have z : s u * s (-u) = 0 := by
    apply Subtype.ext
    funext x
    change (s u).val x * (s (-u)).val x = 0
    rw [hs,hs,inner_neg_right]
    rcases le_total (inner ℝ x u) 0 with h|h
    · rw [max_eq_left h,zero_mul]
    rw [max_eq_left (neg_nonpos.mpr h),mul_zero]
  exact (congrArg (φ (s u) * ·) eq).trans (by rw [← map_mul,z,map_zero])

include sur ker hs in
theorem generalPositionTest {l : ℕ} (gp : GeneralPosition v l) (a : ι → ℝ)
    (ha : ∀ i, a i ≠ 0) (T : Finset ι) (hT : T.card = l) :
    ∃ D : R →ₗ[ℝ] ℝ, D (∏ i ∈ T, a i • φ (s (v i))) ≠ 0 ∧
      ∀ i ∉ T, ∀ y, D ((a i • φ (s (v i))) * y) = 0 := by
  let U := Submodule.span ℝ (v '' (T : Set ι))
  let w := fun i : T => v i.val
  have hi : LinearIndependent ℝ w := gp T (by omega)
  have hw : Submodule.span ℝ (Set.range w) = U := by
    congr 1
    ext x
    exact ⟨fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩, fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩
  obtain ⟨D,one,van⟩ := H3Reference.volumeTests n (allPP n) rfl R φ sur ker s hs U
  have vol := H3Frames.frameLaw n (allPP n) rfl R φ sur ker s hs T w hi U hw
  simp only [Function.comp_apply] at vol one van
  refine ⟨D,?_,?_⟩
  · have eq : (∏ i ∈ T, a i • φ (s (v i))) = (∏ i ∈ T, a i) • ∏ i : T, φ (s (w i)) := by
      rw [show (∏ i : T, φ (s (w i))) = ∏ i ∈ T, φ (s (v i)) from
        Finset.prod_coe_sort T (fun i => φ (s (v i)))]
      simp only [Algebra.smul_def,Finset.prod_mul_distrib,map_prod]
    rw [eq,vol,map_smul,map_smul,one,smul_eq_mul,smul_eq_mul,mul_one]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
      (Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hi).det_pos).ne'
  intro i h y
  rw [smul_mul_assoc,map_smul,van _ (outside_span v gp T hT.le h),smul_zero]

include sur ker hs in
theorem generalPositionInjective (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (a : ι → ℝ) (strict : ∀ z w, wall v z w → F v a (z+w) < F v a z + F v a w)
    (hk : 0 < k) (hkn : 2*k < n) (gp : GeneralPosition v (n-k))
    (x : R) (hx : x ∈ (Submodule.span ℝ (Set.range fun i => φ (s (v i))))^k)
    (hz : (∑ i, a i • φ (s (v i)))^(n-2*k)*x = 0) : x = 0 := by
  have ha (i) := (strict_positive v gp (by omega) a strict i).ne'
  let b := fun i => a i • φ (s (v i))
  have eq : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (Set.range fun i => φ (s (v i))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem := (Submodule.span ℝ (Set.range b)).smul_mem (a i)⁻¹
      (Submodule.subset_span (Set.mem_range_self i))
    change φ (s (v i)) ∈ Submodule.span ℝ (Set.range b)
    simpa only [b,inv_smul_smul₀ (ha i)] using mem
  have sq (i : ι) : b i * b i = 0 := by
    unfold b; rw [smul_mul_assoc,mul_smul_comm,hinge_square φ ker s hs,smul_zero,smul_zero]
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Fintype.card ι :=
    finrank_range_le_card (R := ℝ) v
  rw [hv,finrank_top,finrank_euclideanSpace,Fintype.card_fin] at hcard
  rw [← eq] at hx
  refine H3Boolean.injective b sq (k := k) (m := n-2*k) (by omega) ?_ x hx hz
  intro T hT
  exact generalPositionTest v φ sur ker s hs gp a ha T (by omega)

end H3Concrete
end
end Mod_H3General

section Mod_H3Lines
/- Remove zero vectors and combine all parallel classes, including opposite
orientations and signed input coefficients. This preserves the strict wall
condition and the element acting by multiplication, not just its span. -/

noncomputable section
open scoped Classical InnerProductSpace
open H3Transfer H3Signs
namespace H3Concrete
variable {n k : ℕ} {ι : Type} [Fintype ι] (v : ι → E n)

private abbrev Lines := ↥((Finset.univ.image (fun i => ℝ ∙ v i)).erase ⊥)

theorem hasRep (j : Lines v) : ∃ i, (ℝ ∙ v i) = j.val := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp j.property).2
  exact ⟨i,hi⟩

private def reps (j : Lines v) := v (hasRep v j).choose

theorem repSpan (j : Lines v) : (ℝ ∙ reps v j) = j.val := (hasRep v j).choose_spec

theorem repNe (j : Lines v) : reps v j ≠ 0 := by
  intro h
  exact (Finset.mem_erase.mp j.property).1 ((repSpan v j).symm.trans
    (Submodule.span_singleton_eq_bot.mpr h))

theorem repsSimple : GeneralPosition (reps v) 1 := by
  intro S hS
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h|h|h
  · rw [Finset.card_eq_zero.mp h, Finset.coe_empty]; exact linearIndepOn_empty ℝ _
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.coe_singleton,linearIndepOn_singleton_iff]; exact repNe v i
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
  rw [Finset.coe_insert,Finset.coe_singleton,linearIndepOn_insert (by simpa using ne),
    linearIndepOn_singleton_iff,Set.image_singleton]
  refine ⟨repNe v j,fun bad => ?_⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp bad
  have cn : c ≠ (0 : ℝ) := fun e => repNe v i (by rw [← hc,e,zero_smul])
  apply ne; apply Subtype.ext
  rw [← repSpan v i,← repSpan v j,← hc,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr cn)]

theorem toRep (i : ι) (hi : v i ≠ 0) : ∃ (j : Lines v) (c : ℝ), c • reps v j = v i := by
  let j : Lines v := ⟨ℝ ∙ v i,Finset.mem_erase.mpr ⟨mt Submodule.span_singleton_eq_bot.mp hi,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩⟩
  refine ⟨j,Submodule.mem_span_singleton.mp ?_⟩
  rw [repSpan]; exact Submodule.mem_span_singleton_self _

theorem repsSpanning (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    Submodule.span ℝ (Set.range (reps v)) = ⊤ := by
  apply top_unique; rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : v i = 0
  · rw [h]; exact zero_mem _
  obtain ⟨j,c,e⟩ := toRep v i h
  rw [← e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- A common list of new coefficients works for every absolutely homogeneous observable. -/
theorem regroup (a : ι → ℝ) :
    ∃ d : Lines v → ℝ, ∀ (B : Type) [AddCommGroup B] [Module ℝ B] (f : E n → B),
      (∀ (c : ℝ) u, f (c • u) = |c| • f u) →
      (∑ i, a i • f (v i)) = ∑ j, d j • f (reps v j) := by
  have each (i : ι) : ∃ t : Lines v → ℝ,
      ∀ (B : Type) [AddCommGroup B] [Module ℝ B] (f : E n → B),
        (∀ (c : ℝ) u, f (c • u) = |c| • f u) →
        a i • f (v i) = ∑ j, t j • f (reps v j) := by
    by_cases h : v i = 0
    · refine ⟨fun _ => 0, ?_⟩
      intro B _ _ f scale
      have hz : f 0 = 0 := by simpa using scale 0 0
      simp [h,hz]
    obtain ⟨j,c,e⟩ := toRep v i h
    refine ⟨fun l => if l = j then a i * |c| else 0,?_⟩
    intro B _ _ f scale
    rw [← e,scale,smul_smul,Finset.sum_eq_single j]
    · simp
    · intro l _ ne; simp [ne]
    · simp
  choose t ht using each
  refine ⟨fun j => ∑ i, t i j,?_⟩
  intro B _ _ f scale
  simp_rw [fun i => ht i B f scale,Finset.sum_smul]
  rw [Finset.sum_comm]

private def gap (z w u : E n) := max 0 (inner ℝ z u) + max 0 (inner ℝ w u) -
  max 0 (inner ℝ (z+w) u)

private theorem scaleGap (z w : E n) (c : ℝ) (u : E n) :
    gap z w (c • u) = |c| • gap z w u := by
  have pos (t : ℝ) (ht : 0 ≤ t) (x : E n) : gap z w (t • x) = t * gap z w x := by
    simp only [gap,real_inner_smul_right,mul_max_of_nonneg _ _ ht,mul_zero,mul_sub,mul_add]
  have neg : gap z w (-u) = gap z w u := by
    have h (x : ℝ) : max 0 (-x) = max 0 x - x := by
      rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
      rw [max_comm, max_comm 0, max_zero_sub_max_neg_zero_eq_self]
    simp only [gap,inner_neg_right,h,inner_add_left]
    ring
  rw [smul_eq_mul]
  rcases le_total 0 c with e|e
  · rw [pos c e,abs_of_nonneg e]
  rw [← neg_smul_neg c u,pos _ (neg_nonneg.mpr e),neg,abs_of_nonpos e]

private theorem gapSum (a : ι → ℝ) (z w : E n) :
    F v a z + F v a w - F v a (z+w) = ∑ i, a i • gap z w (v i) := by
  unfold F gap
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,smul_eq_mul,mul_add,mul_sub]

variable {R : Type} [CommRing R] [Algebra ℝ R] (φ : PP n →ₐ[ℝ] R)
  (sur : Function.Surjective φ) (ker : ∀ f, φ f = 0 ↔ f ∈ Ideal.span (Lin n))
  (s : E n → PP n) (hs : ∀ u z, (s u).val z = max 0 (inner ℝ z u))

/- Absolute homogeneity, as in the scaling part of R1.H1 (@sashaMSU). -/
include ker hs in
theorem hinge_scale (c : ℝ) (x : E n) : φ (s (c • x)) = |c| • φ (s x) := by
  have neg : φ (s x - s (-x)) = 0 := by
    refine (ker _).mpr (Ideal.subset_span ⟨x,fun z => ?_⟩)
    change (s x).val z - (s (-x)).val z = _
    rw [hs,hs,inner_neg_right,max_comm,max_comm 0,max_zero_sub_max_neg_zero_eq_self]
  have pos (r : ℝ) (hr : 0 ≤ r) (u : E n) : s (r • u) = r • s u := by
    apply Subtype.ext; funext z
    change (s _).val z = r * (s u).val z
    rw [hs,hs,inner_smul_right,mul_max_of_nonneg _ _ hr,mul_zero]
  rcases le_total 0 c with hc|hc
  · rw [pos c hc,map_smul,abs_of_nonneg hc]
  rw [map_sub,sub_eq_zero] at neg
  rw [← neg_smul_neg c x,pos (-c) (neg_nonneg.mpr hc),map_smul,← neg,abs_of_nonpos hc]

include ker hs in
theorem compress (a : ι → ℝ)
    (strict : ∀ z w, wall v z w → F v a (z+w) < F v a z + F v a w) :
    ∃ d : Lines v → ℝ, (∀ j, 0 < d j) ∧
      (∀ z w, wall (reps v) z w → F (reps v) d (z+w) < F (reps v) d z + F (reps v) d w) ∧
      (∑ i, a i • φ (s (v i))) = (∑ j, d j • φ (s (reps v j))) ∧
      Submodule.span ℝ (Set.range fun i => φ (s (v i))) =
        Submodule.span ℝ (Set.range fun j => φ (s (reps v j))) := by
  obtain ⟨d,hd⟩ := regroup v a
  have st (z w : E n) (opp : wall (reps v) z w) :
      F (reps v) d (z+w) < F (reps v) d z + F (reps v) d w := by
    obtain ⟨j,hj,hj'⟩ := opp
    have h := strict z w ⟨(hasRep v j).choose,hj,hj'⟩
    apply sub_pos.mp
    rw [gapSum,← hd ℝ (gap z w) (scaleGap z w),← gapSum]
    exact sub_pos.mpr h
  refine ⟨d,strict_positive _ (repsSimple v) le_rfl d st,st,
    hd R (fun u => φ (s u)) (hinge_scale φ ker s hs),?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (s (v i)) ∈ Submodule.span ℝ (Set.range fun j => φ (s (reps v j)))
    by_cases h : v i = 0
    · have e := hinge_scale φ ker s hs 0 0
      simp only [zero_smul,abs_zero] at e
      rw [h,e]; exact zero_mem _
    obtain ⟨j,c,e⟩ := toRep v i h
    rw [← e,hinge_scale φ ker s hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨(hasRep v j).choose,rfl⟩

include sur ker hs in
theorem projectiveInjective (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (a : ι → ℝ) (strict : ∀ z w, wall v z w → F v a (z+w) < F v a z + F v a w)
    (hk : 0 < k) (hkn : 2*k < n) (gp : GeneralPosition (reps v) (n-k))
    (x : R) (hx : x ∈ (Submodule.span ℝ (Set.range fun i => φ (s (v i))))^k)
    (hz : (∑ i, a i • φ (s (v i)))^(n-2*k)*x = 0) : x = 0 := by
  obtain ⟨d,_,st,eq,sp⟩ := compress v φ ker s hs a strict
  rw [eq] at hz
  rw [sp] at hx
  exact generalPositionInjective _ φ sur ker s hs (repsSpanning v hv) d st hk hkn gp x hx hz

end H3Concrete
end
end Mod_H3Lines

section Mod_H3Gram
/- Finite tests in fixed degree. For a list of frames of the same length,
collect their (signed coefficient) × (unsigned Gram volume) by span.
The hinge sum vanishes precisely when these finite real sums vanish.
The auxiliary lemmas below are from @Qwert-ly, upstream R1, PR 408741. -/

noncomputable section
open H3Transfer H3Concrete Module
open scoped Classical Pointwise
namespace H3Gram
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]

private lemma frame_span (U : Submodule ℝ (E n)) :
    Submodule.span ℝ (Set.range fun i => (stdOrthonormalBasis ℝ U i : E n)) = U := by
  let b := stdOrthonormalBasis ℝ U
  change Submodule.span ℝ (Set.range (U.subtype ∘ b)) = U
  rw [Set.range_comp, ← Submodule.map_span, show Submodule.span ℝ (Set.range b) = ⊤ from b.toBasis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

private lemma dependent_zero {A : Subalgebra ℝ (E n → ℝ)} (s : E n → A)
    (hs : ∀ v z, (s v).val z = max 0 (inner ℝ z v))
    (φ : A →ₐ[ℝ] R) (hφ : ∀ v, φ (s v) = φ (s (-v)))
    {ι : Type} [Fintype ι] (v : ι → E n) (hd : ¬ LinearIndependent ℝ v) :
    (∏ i, φ (s (v i))) = 0 := by
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  let w := fun i => if c i < 0 then -v i else v i
  have he (i) : φ (s (v i)) = φ (s (w i)) := by
    unfold w
    split
    · exact hφ _
    · rfl
  simp_rw [he]
  rw [← map_prod]
  suffices (∏ i, s (w i)) = 0 by rw [this, map_zero]
  apply Subtype.ext
  funext z
  change (A.val (∏ i, s (w i))) z = 0
  rw [map_prod, Finset.prod_apply]
  by_contra hn
  have hp (i) : 0 < inner ℝ z (w i) := by
    by_contra! h
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (by
      change (s (w i)).val z = 0
      rw [hs, max_eq_left h]))
  have hpos : 0 < ∑ i, |c i| * inner ℝ z (w i) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (abs_nonneg _) (hp i).le)
      ⟨j, Finset.mem_univ _, mul_pos (abs_pos.mpr hj) (hp j)⟩
  have eq (i) : |c i| * inner ℝ z (w i) = inner ℝ z (c i • v i) := by
    rw [real_inner_smul_right]
    unfold w
    split
    · rw [abs_of_neg ‹_›, inner_neg_right, neg_mul_neg]
    · rw [abs_of_nonneg (le_of_not_gt ‹_›)]
  simp_rw [eq] at hpos
  rw [← inner_sum, hc, inner_zero_right] at hpos
  exact lt_irrefl _ hpos

private lemma detect (h : E n → R) (U V : Submodule ℝ (E n))
    (D : R →ₗ[ℝ] ℝ) (hd : ∀ v : E n, v ∉ U → ∀ y, D (h v * y) = 0)
    (hne : ¬ V ≤ U) :
    D (∏ i, h (stdOrthonormalBasis ℝ V i : E n)) = 0 := by
  have hex : ∃ i, (stdOrthonormalBasis ℝ V i : E n) ∉ U := by
    by_contra! hn
    apply hne
    rw [← frame_span V]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hn)
  obtain ⟨i, hi⟩ := hex
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact hd _ hi _

private lemma strict_support {ι : Type} [Fintype ι] (v : ι → E n) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) :
    let F := fun z : E n => ∑ i, a i * max 0 (inner ℝ z (v i))
    ∀ z w, (∃ i, 0 < inner ℝ z (v i) ∧ inner ℝ w (v i) < 0) →
      F (z + w) < F z + F w := by
  rintro F z w ⟨i, hz, hw⟩
  unfold F
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    rw [inner_add_left, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ha j).le
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [inner_add_left, max_eq_right hz.le, max_eq_left hw.le, mul_zero, add_zero]
    exact mul_lt_mul_of_pos_left (max_lt hz (add_lt_of_neg_right _ hw)) (ha i)

private lemma realize {n : ℕ} (A : Subalgebra ℝ (E n → ℝ))
    (hA : A = Algebra.adjoin ℝ {f : E n → ℝ | Continuous f ∧
      ∃ t : Finset (E n), ∀ z, ∃ w ∈ t, f z = inner ℝ z w}) :
    ∃ s : E n → A, ∀ v z, (s v).val z = max 0 (inner ℝ z v) := by
  have hm (v : E n) : (fun z : E n => max 0 (inner ℝ z v)) ∈ A := by
    rw [hA]
    apply Algebra.subset_adjoin
    refine ⟨continuous_const.max (continuous_id.inner continuous_const), {0, v}, ?_⟩
    intro z
    rcases le_total 0 (inner ℝ z v) with hp | hn
    · exact ⟨v, by simp, max_eq_right hp⟩
    · exact ⟨0, by simp, by simp only [max_eq_left hn, inner_zero_right]⟩
  exact ⟨fun v => ⟨_, hm v⟩, fun _ _ => rfl⟩

private lemma reverse_edge {n : ℕ} (A : Subalgebra ℝ (E n → ℝ))
    {R : Type} [CommRing R] [Algebra ℝ R] (φ : A →ₐ[ℝ] R)
    (ker : ∀ f : A, φ f = 0 ↔ f ∈ Ideal.span {g : A | ∃ w : E n, ∀ z, g.val z = inner ℝ z w})
    (s : E n → A) (hs : ∀ v z, (s v).val z = max 0 (inner ℝ z v)) (v : E n) :
    φ (s v) = φ (s (-v)) := by
  rw [← sub_eq_zero, ← map_sub]
  apply (ker _).mpr
  apply Ideal.subset_span
  refine ⟨v, fun z => ?_⟩
  change (s v).val z - (s (-v)).val z = _
  rw [hs, hs, inner_neg_right]
  rcases le_total 0 (inner ℝ z v) with hp | hn
  · rw [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp), sub_zero]
  · rw [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), zero_sub, neg_neg]

section Rows
variable {J σ : Type} [Fintype J] [Fintype σ] [DecidableEq σ]
  (w : J → σ → E n) (c : J → ℝ)

private def flat (u : σ → E n) := Submodule.span ℝ (Set.range u)

private def volume (u : σ → E n) := Real.sqrt (Matrix.gram ℝ u).det

private def row (U : Submodule ℝ (E n)) :=
  ∑ j, if flat (w j) = U then c j * volume (w j) else 0

private def NullRows : Prop := ∀ j, row w c (flat (w j)) = 0

variable (φ : PP n →ₐ[ℝ] R) (sur : Function.Surjective φ)
  (ker : ∀ f, φ f = 0 ↔ f ∈ Ideal.span (Lin n)) (s : E n → PP n)
  (hs : ∀ u z, (s u).val z = max 0 (inner ℝ z u))

private def evaluate := ∑ j, c j • ∏ i, φ (s (w j i))

include sur ker hs in
theorem zero_iff : evaluate w c φ s = 0 ↔ NullRows w c := by
  let b := fun U : Submodule ℝ (E n) => ∏ i, φ (s (stdOrthonormalBasis ℝ U i : E n))
  have formula (j : J) : (∏ i, φ (s (w j i))) = volume (w j) • b (flat (w j)) := by
    by_cases hi : LinearIndependent ℝ (w j)
    · exact H3Frames.frameLaw n (allPP n) rfl R φ sur ker s hs σ (w j) hi _ rfl
    have det : (Matrix.gram ℝ (w j)).det = 0 := by
      by_contra bad
      exact hi (Matrix.det_gram_ne_zero_iff_linearIndependent.mp bad)
    rw [dependent_zero s hs φ (reverse_edge _ φ ker s hs) (w j) hi,volume,det,Real.sqrt_zero,zero_smul]
  unfold evaluate
  simp_rw [formula,smul_smul]
  constructor
  · intro zero t
    let U := flat (w t)
    obtain ⟨D,one,off⟩ := H3Reference.volumeTests n (allPP n) rfl R φ sur ker s hs U
    have eq := congrArg D zero
    rw [map_sum,map_zero] at eq
    refine Eq.trans (Finset.sum_congr rfl ?_) eq
    intro j _
    rw [map_smul,smul_eq_mul]
    by_cases e : flat (w j) = U
    · have h : D (b U) = 1 := one
      rw [if_pos e,e,h,mul_one]
    rw [if_neg e]
    by_cases hi : LinearIndependent ℝ (w j)
    · have ne : ¬ flat (w j) ≤ U := by
        intro le
        apply e
        apply Submodule.eq_of_le_of_finrank_le le
        unfold flat
        rw [finrank_span_eq_card hi]
        exact finrank_range_le_card (R := ℝ) (w t)
      have h : D (b (flat (w j))) = 0 := detect (φ ∘ s) U _ D off ne
      rw [h,mul_zero]
    have z : (Matrix.gram ℝ (w j)).det = 0 := by
      by_contra bad; exact hi (Matrix.det_gram_ne_zero_iff_linearIndependent.mp bad)
    rw [volume,z,Real.sqrt_zero,mul_zero,zero_mul]
  intro h
  let L := Finset.univ.image (fun j => flat (w j))
  have grouped : (∑ U ∈ L, row w c U • b U) = 0 := by
    apply Finset.sum_eq_zero
    intro U hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    rw [h j,zero_smul]
  unfold row at grouped
  simp only [Finset.sum_smul] at grouped
  rw [Finset.sum_comm] at grouped
  refine Eq.trans (Finset.sum_congr rfl ?_) grouped
  intro j _
  rw [Finset.sum_eq_single (flat (w j)),if_pos rfl]
  · intro U _ ne; rw [if_neg ne.symm,zero_smul]
  · exact fun bad => (bad (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim

end Rows

section Powers
variable {ι : Type} [Fintype ι] (v : ι → E n) (a : ι → ℝ) (k m : ℕ)
  (c : (Fin k → ι) → ℝ)

private def source (p : Fin k → ι) (i : Fin k) := v (p i)

private def raised (r : (Fin m → ι) × (Fin k → ι)) : Fin m ⊕ Fin k → E n :=
  Sum.elim (source v m r.1) (source v k r.2)

private def coeff (r : (Fin m → ι) × (Fin k → ι)) := (∏ i, a (r.1 i)) * c r.2

/-- Both tests are real sums indexed only by finite sets. -/
private def RankTest : Prop :=
  ∀ d : (Fin k → ι) → ℝ, NullRows (raised v k m) (coeff a k m d) → NullRows (source v k) d

variable (φ : PP n →ₐ[ℝ] R) (sur : Function.Surjective φ)
  (ker : ∀ f, φ f = 0 ↔ f ∈ Ideal.span (Lin n)) (s : E n → PP n)
  (hs : ∀ u z, (s u).val z = max 0 (inner ℝ z u))

theorem expansion :
    evaluate (raised v k m) (coeff a k m c) φ s =
      (∑ i, a i • φ (s (v i))) ^ m * evaluate (source v k) c φ s := by
  unfold evaluate
  rw [Fintype.sum_prod_type,Fintype.sum_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.prod_sum_type,Finset.prod_smul,smul_mul_smul_comm]
  rfl

theorem represented (x : R) :
    x ∈ (Submodule.span ℝ (Set.range fun i => φ (s (v i)))) ^ k ↔
    ∃ d : (Fin k → ι) → ℝ, evaluate (source v k) d φ s = x := by
  let f := fun p : Fin k → ι => ∏ i, φ (s (v (p i)))
  have eq : (Set.range fun i => φ (s (v i))) ^ k = Set.range f := by
    ext y
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨g,hg,rfl⟩
      choose u hu using hg
      exact ⟨u,Finset.prod_congr rfl fun j _ => hu j⟩
    rintro ⟨p,rfl⟩
    exact ⟨fun j => φ (s (v (p j))),fun j => ⟨p j,rfl⟩,rfl⟩
  rw [Submodule.span_pow,eq]
  exact Submodule.mem_span_range_iff_exists_fun ℝ

include sur ker hs in
theorem rankTest_iff : RankTest v a k m ↔
    ∀ x ∈ (Submodule.span ℝ (Set.range fun i => φ (s (v i)))) ^ k,
      (∑ i, a i • φ (s (v i))) ^ m * x = 0 → x = 0 := by
  have src := fun d => zero_iff (source v k) d φ sur ker s hs
  have dst := fun d => zero_iff (raised v k m) (coeff a k m d) φ sur ker s hs
  constructor
  · intro h x hx hz
    obtain ⟨d,rfl⟩ := (represented v k φ s x).mp hx
    apply (src d).mpr
    apply h d
    apply (dst d).mp
    rw [expansion]; exact hz
  intro h d hd
  apply (src d).mp
  apply h _ ((represented v k φ s _).mpr ⟨d,rfl⟩)
  rw [← expansion]
  exact (dst d).mpr hd

end Powers

/-- The remaining class has no zero or parallel indices; it has a dependent
subset of size between 3 and n-k+1, and every weight is strictly positive. -/
private def Remaining : Prop :=
  ∀ {n k : ℕ} {ι : Type} [Fintype ι] (v : ι → E n),
    Submodule.span ℝ (Set.range v) = ⊤ → 0 < k → 2*k < n →
    GeneralPosition v 1 → ¬ GeneralPosition v (n-k) →
    ∀ a : ι → ℝ, (∀ i, 0 < a i) → RankTest v a k (n-2*k)

private theorem remaining_imp (h : Remaining) :
    OMA.R_injective_lefschetz_polytope_intersection_algebras_R1.H3 := by
  intro n A hA
  change A = allPP n at hA
  subst A
  intro R _ _ φ sur ker s hs b ι _ v hv a F0 strict k hk hkn x hx hz
  by_cases gp : GeneralPosition (reps v) (n - k)
  · exact projectiveInjective v φ sur ker s hs hv a strict hk hkn gp x hx hz
  obtain ⟨d, hd, _, eq, sp⟩ := compress v φ ker s hs a strict
  have test := h (reps v) (repsSpanning v hv) hk hkn (repsSimple v) gp d hd
  apply (rankTest_iff (reps v) d k (n - 2 * k) φ sur ker s hs).mp test x
  · rw [← sp]; exact hx
  rw [← eq]; exact hz

end H3Gram
end
end Mod_H3Gram

theorem main : H1 → H2 → OMA.R_injective_lefschetz_polytope_intersection_algebras_R1.H3 := by
  intro h1 h2
  apply H3Gram.remaining_imp
  intro n k ι _ v hv hk hkn gp1 ngp a ha
  by_cases hk1 : k = 1
  · subst hk1
    intro d hd
    have hngp' : ¬ (∀ S : Finset ι, S.card ≤ n → LinearIndepOn ℝ v (S : Set ι)) := by
      intro h
      apply ngp
      intro S hS
      exact h S (by omega)
    have hd0 : ∀ i : ι, d (fun _ : Fin 1 => i) = 0 := by
      refine h1 n ι v hv (by omega) gp1 hngp' a ha (fun i => d (fun _ => i)) ?_
      intro q₀ i₀
      have h0 := hd (q₀, fun _ : Fin 1 => i₀)
      let e : ((Fin (n - 2) → ι) × (Fin 1 → ι)) ≃ ((Fin (n - 2) → ι) × ι) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) ι)
      have heq :
          (∑ r : (Fin (n - 2) → ι) × ι,
            if Submodule.span ℝ (Set.range (Sum.elim (v ∘ r.1) (fun _ : Fin 1 => v r.2))) =
               Submodule.span ℝ (Set.range (Sum.elim (v ∘ q₀) (fun _ : Fin 1 => v i₀)))
            then (∏ j, a (r.1 j)) * d (fun _ => r.2) *
              Real.sqrt (Matrix.gram ℝ (Sum.elim (v ∘ r.1) (fun _ : Fin 1 => v r.2))).det
            else 0) =
          H3Gram.row (H3Gram.raised v 1 (n - 2 * 1)) (H3Gram.coeff a 1 (n - 2 * 1) d)
            (H3Gram.flat (H3Gram.raised v 1 (n - 2 * 1) (q₀, fun _ : Fin 1 => i₀))) := by
        symm
        refine Fintype.sum_equiv e _ _ fun r => ?_
        have hr2 : r.2 = fun _ : Fin 1 => r.2 0 := funext fun j => congrArg r.2 (Subsingleton.elim j 0)
        have hsrc : H3Gram.source v 1 r.2 = fun _ : Fin 1 => v (r.2 0) := by
          funext j
          change v (r.2 j) = v (r.2 0)
          rw [Subsingleton.elim j 0]
        change (if Submodule.span ℝ (Set.range (Sum.elim (v ∘ r.1) (H3Gram.source v 1 r.2))) =
            Submodule.span ℝ (Set.range (Sum.elim (v ∘ q₀) (fun _ : Fin 1 => v i₀)))
          then (∏ j, a (r.1 j)) * d r.2 *
            Real.sqrt (Matrix.gram ℝ (Sum.elim (v ∘ r.1) (H3Gram.source v 1 r.2))).det
          else 0) = _
        rw [hsrc]
        conv_lhs => rw [hr2]
        rfl
      rw [heq]
      exact h0
    intro p₀
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p = fun _ : Fin 1 => p 0 := funext fun j => congrArg p (Subsingleton.elim j 0)
    change (if _ then d p * _ else 0) = 0
    rw [hp, hd0 (p 0), zero_mul, ite_self]
  · intro d hd
    exact h2 n k ι v hv (by omega) hkn gp1 ngp a ha d (fun q₀ p₀ => hd (q₀, p₀))

end OMA.R_injective_lefschetz_polytope_intersection_algebras_R1_H3_R1
