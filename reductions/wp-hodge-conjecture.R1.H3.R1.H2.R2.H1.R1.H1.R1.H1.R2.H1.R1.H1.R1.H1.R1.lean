import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Reduction wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @William7743

/-!
# Separating one period and testing one edge at a time

For the Hodge statement of @Hennyrick, following the reductions by
@AnilAlapati, @jimmyvosika and @William7743, in particular #402732.

H1 is open. Fix a family T of forms with nonzero periods on c and with
periods represented by rational cochains killing boundaries in X.
H1 asks for a detector for each individual β in T. The detector v is a complex linear combination of period
readings on smooth cycles in X. The set K only has to meet the nonzero
locus of each test that v detects. There is no algebraicity assumption
on K and no cycle is prescribed on it. It must have arbitrarily
fine nets in X with a lower mass bound and the following scalar test.

At a center p the player chooses a finite budget B, then faces any
convex mixture of row challenges. A response is a single ordered pair,
evaluated at both endpoints. A pair outside the mesh contributes zero
before subtracting the row bound. The player may choose a new pair for
each mixture. There is no unknown walk or matrix in the test.
We require the test even at external centers in X. This strengthening
allows different samples to be combined. The size bound M in H1 can
depend on β. There is no assertion that the geometry is easy or that
the implication reverses.

H2 concerns finite rank of simultaneous evaluations on singular cycles.
H3 is the Stokes extension from smooth periods, including continuous
fillings. For relevant earlier arguments see the finite_reps and
PeriodDescent.extension lemmas in @William7743's proof of
wp-hodge-conjecture.R3.H2.R1.H2. No proof module is imported here.

Separation from the open positive orthant gives a common probability
on pairs, even for the infinite collection of directions. Adding the
two endpoint contributions gives all row bounds for one symmetric
matrix. Finite rank extracts a fixed family of the original detectors
before the panel is known. Their constants fix one mass budget for all
panels. Continuity selects one positive margin for each finite panel.
We then combine disjoint samples with diagonal blocks and no loss in h.
The empty test space allows an empty family and needs no point of X.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
namespace ReversibleSampling
/-- An arbitrary set of scalar tests on a finite action space has a
common mixed response if every convex combination has a pure response.
The test set can be infinite, empty, or unbounded. -/
lemma common_response {P : Type} [Fintype P] (D : Set (P → ℝ))
  (h : ∀ g ∈ convexHull ℝ (insert 0 D), ∃ p, g p ≤ 0) :
  ∃ μ : P → ℝ, (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p) = 1 ∧
    ∀ g ∈ D, (∑ p, μ p * g p) ≤ 0 := by
  classical
  let O : Set (P → ℝ) := {x | ∀ p, 0 < x p}
  have ho : IsOpen O := by
    have hh : O = ⋂ p : P, {x : P → ℝ | 0 < x p} := by
      ext x
      simp only [O, Set.mem_setOf_eq, Set.mem_iInter]
    rw [hh]
    exact isOpen_iInter_of_finite fun p => isOpen_lt continuous_const (continuous_apply p)
  have hc : Convex ℝ O := by
    intro x hx y hy a b ha hb hab p
    exact convex_Ioi (𝕜 := ℝ) (0 : ℝ) (hx p) (hy p) ha hb hab
  have hd : Disjoint O (convexHull ℝ (insert 0 D)) := by
    refine Set.disjoint_left.mpr ?_
    intro g hg gg
    obtain ⟨p, hp⟩ := h g gg
    exact (hg p).not_ge hp
  obtain ⟨f, c, hf, hl⟩ := geometric_hahn_banach_open hc ho (convex_convexHull ℝ (insert 0 D)) hd
  have sep (x : P → ℝ) (hx : x ∈ O) (y : P → ℝ) (hy : y ∈ insert 0 D) : f x < f y :=
    lt_of_lt_of_le (hf x hx) (hl y (subset_convexHull ℝ (insert 0 D) hy))
  have neg (x : P → ℝ) (hx : x ∈ O) : f x < 0 := by
    simpa using sep x hx 0 (Set.mem_insert _ _)
  have h1 : f 1 < 0 := neg 1 (fun _ => zero_lt_one)
  have nn (g) (hg : g ∈ D) : 0 ≤ f g := by
    by_contra! hfg
    have ht := sep ((f g / f 1) • (1 : P → ℝ))
      (fun _ => mul_pos (div_pos_of_neg_of_neg hfg h1) zero_lt_one) g (Set.mem_insert_of_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1.ne] at ht
    exact (lt_irrefl _) ht
  let e := fun i : P => Pi.single (M := fun _ => ℝ) i 1
  have he (i) : f (e i) ≤ 0 := by
    by_contra! hi
    have hn' := neg (1 + (-f 1 / f (e i)) • e i) (by
      intro p
      change 0 < 1 + (-f 1 / f (e i)) * e i p
      have hv : 0 ≤ e i p := by simp [e, Pi.single_apply]; split <;> norm_num
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (div_nonneg (neg_nonneg.mpr h1.le) hi.le) hv))
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne'] at hn'
    linarith
  have expn (g : P → ℝ) : (∑ i, f (e i) / f 1 * g i) = f g / f 1 := by
    have hh : ∑ i, g i • e i = g := by
      ext p
      simp [Finset.sum_apply, e, Pi.single_apply, mul_ite]
    calc
      _ = (∑ i, f (g i • e i)) / f 1 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
      _ = _ := by rw [← map_sum, hh]
  refine ⟨fun i => f (e i) / f 1, fun i => div_nonneg_of_nonpos (he i) h1.le, ?_, ?_⟩
  · simpa [h1.ne] using expn 1
  · intro g hg
    rw [expn]
    exact div_nonpos_of_nonneg_of_nonpos (nn g hg) h1.le

/-- The score of one unordered edge charges each of its endpoints.
A score for every test gives *one* symmetric, nonnegative matrix. -/
lemma symmetric_rows {J : Type} [Fintype J] [DecidableEq J]
    (G : J → J → ℝ) (nn : ∀ x y, 0 ≤ G x y)
    (D : Set (J × J → ℝ))
    (h : ∀ g ∈ convexHull ℝ (insert 0 D), ∃ p, g p ≤ 0) :
    ∃ A : J → J → ℝ, (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      (∀ j y, A j y ≠ 0 → G j y ≠ 0 ∨ G y j ≠ 0) ∧
      ∀ (j : J) (f : J → ℝ) (b : ℝ),
        (fun p : J × J =>
          G p.1 p.2 * (if p.1 = j then f p.2 else 0) +
          G p.1 p.2 * (if p.2 = j then f p.1 else 0) - b) ∈ D →
        (∑ y, A j y * f y) ≤ b := by
  obtain ⟨μ, hp, hμ, bound⟩ := common_response D h
  refine ⟨fun j y => μ (j, y) * G j y + μ (y, j) * G y j,
    fun j y => add_nonneg (mul_nonneg (hp _) (nn _ _)) (mul_nonneg (hp _) (nn _ _)),
    fun _ _ => add_comm _ _, ?_, ?_⟩
  · intro j y hne
    by_contra! hh
    exact hne (by simp [hh.1, hh.2])
  · intro j f b hb
    have hr := bound _ hb
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hμ, one_mul, sub_nonpos] at hr
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hr
    have hleft :
        (∑ x, ∑ y, μ (x,y) * (G x y * if x = j then f y else 0)) =
        (∑ y, μ (j,y) * (G j y * f y)) := by
      rw [Finset.sum_comm]
      simp [mul_ite]
    have hright :
        (∑ x, ∑ y, μ (x,y) * (G x y * if y = j then f x else 0)) =
        (∑ y, μ (y,j) * (G y j * f y)) := by
      simp [mul_ite]
    rw [hleft, hright] at hr
    simpa only [add_mul, Finset.sum_add_distrib, mul_assoc] using hr

/-- Arbitrary scalar directions recover the exact complex norm. There
is no factor depending on the number of coordinates. -/
lemma complex_total {J : Type} [Fintype J] (a : J → ℝ) (f : J → ℂ) (C : ℝ)
    (h : ∀ z : ℂ, (∑ y, a y * (f y * z).re) ≤ ‖z‖ * C) :
    ‖∑ y, (a y : ℂ) * f y‖ ≤ C := by
  let b := ∑ y, (a y : ℂ) * f y
  have hh (z : ℂ) : (b * z).re ≤ ‖z‖ * C := by
    simpa [b, Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.mul_re] using h z
  have hc := hh 1
  by_cases hz : b = 0
  · change ‖b‖ ≤ C
    simpa [hz] using hc
  have hm := hh ((starRingEnd ℂ) b)
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.norm_conj, sq] at hm
  exact le_of_mul_le_mul_left hm (norm_pos_iff.mpr hz)

/-- It suffices to take finitely many of the original separating
functions, even when their witnesses have unrelated constants. -/
lemma finite_detection {T : Type} (V : Submodule ℂ (T → ℂ)) [FiniteDimensional ℂ V]
    (D : Set (T → ℂ)) (sub : D ⊆ V) (hit : ∀ t, ∃ f ∈ D, f t ≠ 0) :
    ∃ S : Finset (T → ℂ), (↑S : Set (T → ℂ)) ⊆ D ∧ ∀ t : T, ∃ f ∈ S, f t ≠ 0 := by
  classical
  let W (s : Finset (T → ℂ)) := Submodule.span ℂ (↑s : Set (T → ℂ))
  have inc (s : Finset (T → ℂ)) (hs : (↑s : Set (T → ℂ)) ⊆ D) : W s ≤ V :=
    Submodule.span_le.mpr (Set.Subset.trans hs sub)
  let r (s : Finset (T → ℂ)) := Module.finrank ℂ (W s)
  let n := Module.finrank ℂ V
  have ex : ∃ a, ∃ s : Finset (T → ℂ), (↑s : Set (T → ℂ)) ⊆ D ∧ n - r s = a :=
    ⟨_, ∅, by simp, rfl⟩
  obtain ⟨s, hs, eq⟩ := Nat.find_spec ex
  refine ⟨s, hs, fun t => ?_⟩
  obtain ⟨f, hf, hn⟩ := hit t
  have hi : (↑(insert f s) : Set (T → ℂ)) ⊆ D := by
    simpa only [Finset.coe_insert] using Set.insert_subset hf hs
  have hp : W s ≤ W (insert f s) :=
    Submodule.span_mono (by simp)
  haveI := Submodule.finiteDimensional_of_le (inc _ hi)
  have lh : r (insert f s) ≤ n := Submodule.finrank_mono (inc _ hi)
  have lo : Nat.find ex ≤ n - r (insert f s) := Nat.find_min' ex ⟨_, hi, rfl⟩
  have eq' : W s = W (insert f s) := Submodule.eq_of_le_of_finrank_le hp
    (show r (insert f s) ≤ r s by omega)
  have hmem : f ∈ W s := eq'.symm ▸
    (show f ∈ W (insert f s) from Submodule.subset_span (by simp))
  by_contra! h
  have hker : W s ≤ LinearMap.ker (LinearMap.proj t : (T → ℂ) →ₗ[ℂ] ℂ) :=
    Submodule.span_le.mpr (fun g hg => LinearMap.mem_ker.mpr (h g hg))
  exact hn (LinearMap.mem_ker.mp (hker hmem))

lemma chart_bound {n : ℕ} (p u : Fin (n+1) → ℂ)
    (hp : ∑ a, p a * star (p a) = 1)
    (hs : ‖u - p‖ ^ 2 / 2 ≤ 1 / 2) : ‖u‖ ≤ 2 := by
  have ht : (∑ a, ‖p a‖ ^ 2) = 1 := by
    have he := congrArg Complex.re hp
    change (∑ a, p a * (starRingEnd ℂ) (p a)).re = (1 : ℂ).re at he
    simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.one_re] using he
  have hh : ‖p‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    have hm : ‖p a‖ ^ 2 ≤ 1 := calc
      _ ≤ ∑ i, ‖p i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖p i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ _)
      _ = 1 := ht
    nlinarith [sq_nonneg (‖p a‖ - 1)]
  have hm : ‖u - p‖ ≤ 1 := by nlinarith [sq_nonneg (‖u - p‖ - 1)]
  calc
    ‖u‖ = ‖u - p + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖u - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

/-- Stable finite detection follows from the continuity of the given
forms at finitely many points. No topology is needed on the test space. -/
lemma positive_margin {A X V : Type} [PseudoMetricSpace X] [NormedAddCommGroup V]
    (F : Finset A) (v : A → X → V) (x : A → X)
    (hv : ∀ a ∈ F, Continuous (v a)) (hx : ∀ a ∈ F, v a (x a) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ F, ∀ y, dist y (x a) < δ → δ ≤ ‖v a y‖ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨δ, hd, hr⟩ := ih
      (fun b hb => hv b (Finset.mem_insert_of_mem hb))
      (fun b hb => hx b (Finset.mem_insert_of_mem hb))
    have ha' := Finset.mem_insert_self a F
    have hpos := norm_pos_iff.mpr (hx a ha')
    obtain ⟨ε, he, hp⟩ := Metric.continuousAt_iff.mp
      (hv _ ha').norm.continuousAt _ (half_pos hpos)
    refine ⟨min δ (min ε (‖v a (x a)‖ / 2)), lt_min hd (lt_min he (half_pos hpos)), ?_⟩
    intro b hb y hy
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · have qt := hp (lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at qt
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (by linarith [(abs_lt.mp qt).1]))
    · exact (min_le_left _ _).trans (hr b hb' y (lt_of_lt_of_le hy (min_le_left _ _)))

/-- Turn endpoint inequalities into simultaneous moment bounds.
The angular projection is tested in every real direction. -/
lemma convert_rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N k : ℕ} {M h : ℝ} {w s r : Fin N → ℝ} {u : Fin N → E}
    {B : ℝ} (hB : 0 ≤ B)
    (game :
    let G := fun x y => if |s y - s x| ≤ h ∧ ‖u y - u x‖ ≤ h then B else 0
    let score := fun (j : Fin N) (f : Fin N → ℝ) (b : ℝ) (p : Fin N × Fin N) =>
      G p.1 p.2 * (if p.1 = j then f p.2 else 0) +
      G p.1 p.2 * (if p.2 = j then f p.1 else 0) - b
    let D : Set (Fin N × Fin N → ℝ) := {v | ∃ j, s j ≤ 1/2 ∧ (
      v = score j (fun y => -(s y - s j)) (-(((k:ℝ) - ((k:ℝ)+1) * s j) * w j - h*r j)) ∨
      v = score j (fun y => s y - s j) (((k:ℝ)+1) * w j) ∨
      v = score j (fun y => (s y - s j)/(1-s j) +
        (s y - s j)^2/(2*(1-s j)*(1-s j-h))) ((k:ℝ)*w j + h*r j) ∨
      v = score j (fun y => ‖u y - u j‖^2) (M * r j) ∨
      ∃ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ) (t : ℂ),
        v = score j (fun y =>
          ((L (u y - u j) + Q (u y - u j) (u y - u j)) * t).re)
          (‖t‖ * (h*r j*(‖L‖+‖Q‖))))}
    ∀ g ∈ convexHull ℝ (insert 0 D), ∃ p, g p ≤ 0) :
    ∃ A : Fin N → Fin N → ℝ,
      (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      ∀ j, s j ≤ 1/2 →
        (∀ y, A j y ≠ 0 → |s y - s j| ≤ h ∧ ‖u y - u j‖ ≤ h) ∧
        ((k:ℝ) - ((k:ℝ)+1) * s j) * w j - h*r j ≤ (∑ y, A j y * (s y - s j)) ∧
        (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * w j ∧
        (∑ y, A j y * ((s y - s j)/(1-s j) +
          (s y - s j)^2/(2*(1-s j)*(1-s j-h)))) ≤ (k:ℝ)*w j + h*r j ∧
        (∑ y, A j y * ‖u y - u j‖^2) ≤ M * r j ∧
        ∀ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ),
          ‖∑ y, (A j y : ℂ) * (L (u y - u j) +
               Q (u y - u j) (u y - u j))‖ ≤ h*r j*(‖L‖+‖Q‖) := by
  classical
  let G := fun x y => if |s y - s x| ≤ h ∧ ‖u y - u x‖ ≤ h then B else 0
  let score := fun (j : Fin N) (f : Fin N → ℝ) (b : ℝ) (p : Fin N × Fin N) =>
    G p.1 p.2 * (if p.1 = j then f p.2 else 0) +
    G p.1 p.2 * (if p.2 = j then f p.1 else 0) - b
  let D : Set (Fin N × Fin N → ℝ) := {v | ∃ j, s j ≤ 1/2 ∧ (
    v = score j (fun y => -(s y - s j)) (-(((k:ℝ) - ((k:ℝ)+1) * s j) * w j - h*r j)) ∨
    v = score j (fun y => s y - s j) (((k:ℝ)+1) * w j) ∨
    v = score j (fun y => (s y - s j)/(1-s j) +
      (s y - s j)^2/(2*(1-s j)*(1-s j-h))) ((k:ℝ)*w j + h*r j) ∨
    v = score j (fun y => ‖u y - u j‖^2) (M * r j) ∨
    ∃ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ) (t : ℂ),
      v = score j (fun y =>
        ((L (u y - u j) + Q (u y - u j) (u y - u j)) * t).re)
        (‖t‖ * (h*r j*(‖L‖+‖Q‖))))}
  have hg : ∀ x y, 0 ≤ G x y := by
    intro x y
    unfold G
    split
    · exact hB
    · exact le_rfl
  obtain ⟨A, ha, he, hs, hr⟩ := symmetric_rows G hg D game
  refine ⟨A, ha, he, ?_⟩
  intro j hj
  have row (f : Fin N → ℝ) (b : ℝ) (q : score j f b ∈ D) :
      (∑ y, A j y * f y) ≤ b := hr _ _ _ q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_contra bad
    have aux : ¬ (|s j - s y| ≤ h ∧ ‖u j - u y‖ ≤ h) := by
      rw [abs_sub_comm, norm_sub_rev]
      exact bad
    rcases hs j y hy with hv | hv
    · exact hv (if_neg bad)
    · exact hv (if_neg aux)
  · have hb := row (fun y => -(s y - s j))
        (-(((k:ℝ) - ((k:ℝ)+1) * s j) * w j - h*r j)) ⟨j, hj, .inl rfl⟩
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hb
  · exact row _ _ ⟨j, hj, .inr (.inl rfl)⟩
  · exact row _ _ ⟨j, hj, .inr (.inr (.inl rfl))⟩
  · exact row _ _ ⟨j, hj, .inr (.inr (.inr (.inl rfl)))⟩
  · intro L Q
    refine complex_total (A j) (fun y => L (u y - u j) +
      Q (u y - u j) (u y - u j)) _ ?_
    exact fun t => row _ _ ⟨j, hj, .inr (.inr (.inr (.inr ⟨L, Q, t, rfl⟩)))⟩

section
variable {I P : Type} [Fintype I] [Fintype P] {N : I → ℕ}

/-- Sum in flattened coordinates. -/
lemma flat_sum {V : Type} [AddCommMonoid V]
    (π : P ≃ (Σ i : I, Fin (N i))) (g : P → V) :
    ∑ x, g x = ∑ i, ∑ j : Fin (N i), g (π.symm ⟨i,j⟩) := by
  rw [← Equiv.sum_comp π.symm g]
  exact Fintype.sum_sigma _

lemma flat_repr (π : P ≃ (Σ i : I, Fin (N i))) (x : P) :
    ∃ (i : I) (j : Fin (N i)), x = π.symm ⟨i, j⟩ :=
  ⟨(π x).1, (π x).2, (π.symm_apply_apply x).symm⟩

lemma flat_budget (π : P ≃ (Σ i : I, Fin (N i)))
    (w : ∀ i, Fin (N i) → ℝ) (v : P → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : (Fintype.card I : ℝ) * q ≤ 1)
    (hw : ∀ i, ∑ j, w i j ≤ 1)
    (he : ∀ i j, v (π.symm ⟨i,j⟩) = q * w i j) :
    ∑ x, v x ≤ 1 := by
  rw [flat_sum π]
  calc
    _ ≤ ∑ _i : I, q := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [he, ← Finset.mul_sum]
      exact mul_le_of_le_one_right hq (hw i)
    _ ≤ 1 := by simpa using hq'

lemma flat_mass (π : P ≃ (Σ i : I, Fin (N i)))
    (w : ∀ i, Fin (N i) → ℝ) (v s : P → ℝ)
    {q m M e t : ℝ} (hv : ∀ x, 0 ≤ v x) (hM : 0 ≤ M) (hm : m ≤ M*q)
    (he : ∀ i j, v (π.symm ⟨i,j⟩) = q * w i j) (i : I)
    (hn : ∀ j, 0 ≤ w i j)
    (hb : t ≤ m * ∑ j with s (π.symm ⟨i,j⟩) ≤ e, w i j) :
    t ≤ M * ∑ x with s x ≤ e, v x := by
  have hnn : 0 ≤ ∑ j with s (π.symm ⟨i,j⟩) ≤ e, w i j :=
    Finset.sum_nonneg fun j _ => hn j
  refine (hb.trans (mul_le_mul_of_nonneg_right hm hnn)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [flat_sum π]
  simp only [he]
  simpa only [he] using Finset.single_le_sum
    (s := Finset.univ) (f := fun b : I =>
      ∑ j : Fin (N b), if s (π.symm ⟨b,j⟩) ≤ e then v (π.symm ⟨b,j⟩) else 0)
    (fun b _ => Finset.sum_nonneg (fun _ _ => ite_nonneg (hv _) le_rfl))
    (Finset.mem_univ i)

/-- A lossless block sum. The relation outside each block is zero,
also when the blocks have different numbers of points. -/
lemma flat_matrix (π : P ≃ (Σ i : I, Fin (N i)))
    (a : ∀ i, Fin (N i) → Fin (N i) → ℝ) (q : ℝ) :
    ∃ A : P → P → ℝ,
    (∀ i x y, A (π.symm ⟨i,x⟩) (π.symm ⟨i,y⟩) = q * a i x y) ∧
    (∀ i l, l ≠ i → ∀ x y, A (π.symm ⟨i,x⟩) (π.symm ⟨l,y⟩) = 0) := by
  classical
  let B := fun u v : (Σ i : I, Fin (N i)) =>
    if e : v.1 = u.1 then q * a u.1 u.2 (cast (congrArg (fun j => Fin (N j)) e) v.2) else 0
  refine ⟨fun x y => B (π x) (π y), ?_, ?_⟩
  · intro i x y
    simp [B]
  · intro i l h x y
    simp [B, h]

lemma flat_row {V : Type} [AddCommGroup V] [Module ℝ V]
    (π : P ≃ (Σ i : I, Fin (N i))) (a : ∀ i, Fin (N i) → Fin (N i) → ℝ)
    (q : ℝ) (A : P → P → ℝ)
    (ha : ∀ i x y, A (π.symm ⟨i,x⟩) (π.symm ⟨i,y⟩) = q * a i x y)
    (hz : ∀ i l, l ≠ i → ∀ x y, A (π.symm ⟨i,x⟩) (π.symm ⟨l,y⟩) = 0)
    (i : I) (x : Fin (N i)) (f : P → V) :
    (∑ y, A (π.symm ⟨i,x⟩) y • f y) =
      q • ∑ y, a i x y • f (π.symm ⟨i,y⟩) := by
  rw [flat_sum π, Finset.sum_eq_single i]
  · simp only [ha, mul_smul, Finset.smul_sum]
  · intro l _ hl
    exact Finset.sum_eq_zero fun j _ => by rw [hz i l hl, zero_smul]
  · simp

/-- At any fixed external center, paste the reversible systems. Only
the common normalization is needed, with no loss in the mesh size. -/
lemma flat_coupling {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : P ≃ (Σ i : I, Fin (N i)))
    (w : ∀ i, Fin (N i) → ℝ) (v s : P → ℝ) (u : P → E)
    (k : ℕ) (h : ℝ) (m : I → ℝ) (M q : ℝ)
    (hq : 0 ≤ q) (hq' : (Fintype.card I : ℝ) * q ≤ 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (he : ∀ i j, v (π.symm ⟨i,j⟩) = q * w i j)
    (hm : ∀ i, m i ≤ M)
    (localRows : ∀ i,
    let s := fun j => s (π.symm ⟨i,j⟩)
    let u := fun j => u (π.symm ⟨i,j⟩)
    ∃ (A : Fin (N i) → Fin (N i) → ℝ) (r : Fin (N i) → ℝ),
      (∀ j, w i j ≤ r j) ∧ (∑ j, r j) ≤ 1 ∧
      (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      ∀ j, s j ≤ 1/2 →
        (∀ y, A j y ≠ 0 → |s y - s j| ≤ h ∧ ‖u y - u j‖ ≤ h) ∧
        ((k:ℝ) - ((k:ℝ)+1) * s j) * w i j - h*r j ≤ (∑ y, A j y * (s y - s j)) ∧
        (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * w i j ∧
        (∑ y, A j y * ((s y - s j)/(1-s j) +
          (s y - s j)^2/(2*(1-s j)*(1-s j-h)))) ≤ (k:ℝ)*w i j + h*r j ∧
        (∑ y, A j y * ‖u y - u j‖^2) ≤ m i * r j ∧
        ∀ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ),
          ‖∑ y, (A j y : ℂ) * (L (u y - u j) +
               Q (u y - u j) (u y - u j))‖ ≤ h*r j*(‖L‖+‖Q‖)) :
    ∃ (A : P → P → ℝ) (r : P → ℝ),
      (∀ j, v j ≤ r j) ∧ (∑ j, r j) ≤ 1 ∧
      (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
      ∀ j, s j ≤ 1/2 →
        (∀ y, A j y ≠ 0 → |s y - s j| ≤ h ∧ ‖u y - u j‖ ≤ h) ∧
        ((k:ℝ) - ((k:ℝ)+1) * s j) * v j - h*r j ≤ (∑ y, A j y * (s y - s j)) ∧
        (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * v j ∧
        (∑ y, A j y * ((s y - s j)/(1-s j) +
          (s y - s j)^2/(2*(1-s j)*(1-s j-h)))) ≤ (k:ℝ)*v j + h*r j ∧
        (∑ y, A j y * ‖u y - u j‖^2) ≤ M * r j ∧
        ∀ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ),
          ‖∑ y, (A j y : ℂ) * (L (u y - u j) +
               Q (u y - u j) (u y - u j))‖ ≤ h*r j*(‖L‖+‖Q‖) := by
  classical
  choose a b hb hbs han has hr using localRows
  obtain ⟨A, ha, hz⟩ := flat_matrix π a q
  let B : (Σ i : I, Fin (N i)) → ℝ := fun z => b z.1 z.2
  let r := fun y : P => q * B (π y)
  have rEq (i) (j) : r (π.symm ⟨i,j⟩) = q * b i j := by
    unfold r
    rw [π.apply_symm_apply]
  refine ⟨A, r, ?_, flat_budget π b r hq hq' hbs rEq, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, j, rfl⟩ := flat_repr π x
    rw [rEq, he]
    exact mul_le_mul_of_nonneg_left (hb i j) hq
  · intro x y
    obtain ⟨i, j, rfl⟩ := flat_repr π x
    obtain ⟨l, t, rfl⟩ := flat_repr π y
    by_cases hl : l = i
    · subst l
      rw [ha]
      exact mul_nonneg hq (han _ _ _)
    · exact (hz _ _ hl _ _).symm.le
  · intro x y
    obtain ⟨i, j, rfl⟩ := flat_repr π x
    obtain ⟨l, t, rfl⟩ := flat_repr π y
    by_cases hl : l = i
    · subst l
      rw [ha, ha, has]
    · rw [hz i l hl, hz l i (Ne.symm hl)]
  · intro x hx
    obtain ⟨i, j, rfl⟩ := flat_repr π x
    obtain ⟨lad, lo, hi, ht, he2, hj⟩ := hr i j hx
    let c := π.symm ⟨i,j⟩
    have scalar (f : P → ℝ) :
        (∑ y, A (π.symm ⟨i,j⟩) y * f y) =
          q * ∑ y, a i j y * f (π.symm ⟨i,y⟩) :=
      flat_row π a q A ha hz i j f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hn
      obtain ⟨l, t, rfl⟩ := flat_repr π y
      have hl : l = i := by
        by_contra hne
        exact hn (hz _ _ hne _ _)
      subst l
      exact lad t (fun ht' => hn (by rw [ha, ht', mul_zero]))
    · rw [scalar (fun y => s y - s c), he, rEq]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left lo hq)
    · rw [scalar (fun y => s y - s c), he]
      exact le_trans (mul_le_mul_of_nonneg_left hi hq) (le_of_eq (by ring))
    · rw [scalar (fun y => (s y - s c)/(1-s c) +
          (s y - s c)^2/(2*(1-s c)*(1-s c-h))), he, rEq]
      exact le_trans (mul_le_mul_of_nonneg_left ht hq) (le_of_eq (by ring))
    · rw [scalar (fun y => ‖u y - u c‖^2), rEq]
      have hh := mul_le_mul_of_nonneg_right (hm i) ((hw i j).trans (hb i j))
      exact le_trans (mul_le_mul_of_nonneg_left (he2.trans hh) hq) (le_of_eq (by ring))
    · intro L Q
      let f := fun y => L (u y - u c) + Q (u y - u c) (u y - u c)
      have ht' := flat_row π a q A ha hz i j f
      simp only [Complex.real_smul] at ht'
      rw [ht', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq, rEq]
      exact le_trans (mul_le_mul_of_nonneg_left (hj L Q) hq) (le_of_eq (by ring))

end

end ReversibleSampling

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
open ReversibleSampling

def H1 : Prop :=
  ∀ (n d: ℕ) (X: Set (HSpace n)), SmoothProj n d X →
  ∀ k, d≤2*k → k+2≤d →
  let C := Chain (2*k) (HSpace n)
  ∀ c: C, ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ α, OffDiagonalTest X d k α → period α c=0) →
  ∀ T: Set (AmbientForm (HSpace n) (2*k)), (∀ β ∈ T,
    period β c≠0 ∧ ∃ L: C →ₗ[ℚ] ℂ, (∀ b, ChainIn X b → L (boundary (2*k) b)=0) ∧
    ∀ a, ChainIn X a → IsSmoothChain a → IsCycle a → L a=period β a) →
  ∀ β: T, ∃ v ∈ Submodule.span ℂ {f: T → ℂ | ∃ a: C, ChainIn X a ∧
    IsSmoothChain a ∧ IsCycle a ∧ ∀ γ: T, f γ=period γ.1 a}, v β≠0 ∧
  ∃ K ⊆ X, (∀ γ: T, v γ≠0 → ∃ x ∈ K, γ.1 x≠0) ∧
  ∃ M: ℝ, 1≤M ∧ ∀ δ: ℝ, 0<δ →
  ∀ e: ℝ, 0<e → e≤1/4 → ∀ h: ℝ, 0<h → h≤1/16 →
  let E := Fin (n+1) → ℂ
  ∃ (N: ℕ) (z: Fin N → E) (w: Fin N → ℝ),
    (∀ i, (∑ l, z i l*star (z i l))=1 ∧ projPt (z i) ∈ X) ∧
    (∀ x ∈ K, ∃ i, dist (projPt (z i)) x<δ) ∧
    (∀ i, 0≤w i) ∧ (∑ i, w i)≤1 ∧
    ∀ p: E, (∑ l, p l*star (p l))=1 → projPt p ∈ X →
    let b := fun j => ∑ l, star (p l)*z j l
    let u := fun j => (b j)⁻¹ • z j
    let s := fun j => max (1-‖b j‖^2) (‖u j-p‖^2/2)
    ((∃ i, z i=p) → e^k≤M*∑ j with s j≤e, w j) ∧
    ∃ r: Fin N → ℝ, (∀ j, w j≤r j) ∧ (∑ j, r j)≤1 ∧
    ∃ B: ℝ, 0≤B ∧
    let l: ℝ := k
    let G := fun x y => if |s y-s x|≤h ∧ ‖u y-u x‖≤h then B else 0
    let J := Fin N
    let A := fun (j:J) (f:J → ℝ) (b:ℝ) (p:J × J) =>
      G p.1 p.2*(if p.1=j then f p.2 else 0) +
      G p.1 p.2*(if p.2=j then f p.1 else 0) - b
    let D: Set (J × J → ℝ) := {v | ∃ j, s j≤1/2 ∧ (
      v=A j (fun y => -(s y-s j)) (-((l-(l+1)*s j)*w j-h*r j)) ∨
      v=A j (fun y => s y-s j) ((l+1)*w j) ∨
      v=A j (fun y => (s y-s j)/(1-s j)+
        (s y-s j)^2/(2*(1-s j)*(1-s j-h))) (l*w j+h*r j) ∨
      v=A j (fun y => ‖u y-u j‖^2) (M*r j) ∨
      ∃ (P: E →L[ℂ] ℂ) (Q: E →L[ℂ] E →L[ℂ] ℂ) (t: ℂ),
        v=A j (fun y => ((P (u y-u j)+Q (u y-u j) (u y-u j))*t).re)
          (‖t‖*(h*r j*(‖P‖+‖Q‖))))}
    ∀ g ∈ convexHull ℝ (insert 0 D), ∃ p, g p≤0

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ (j : ℕ) (T : Type) (L : T → Chain j (HSpace n) →ₗ[ℚ] ℂ),
    (∀ t b, ChainIn X b → L t (boundary j b) = 0) →
    FiniteDimensional ℂ (Submodule.span ℂ
      {v : T → ℂ | ∃ a : Chain j (HSpace n), ChainIn X a ∧
        IsCycle a ∧ ∀ t, v t = L t a})

def H3 : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ β : AmbientForm (HSpace n) j, ContDiff ℝ 1 β →
  (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
      extDeriv β (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0) →
  ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℂ,
    (∀ b, ChainIn X b → L (boundary j b) = 0) ∧
    ∀ a, ChainIn X a → IsSmoothChain a → IsCycle a → L a = period β a

set_option maxHeartbeats 4800000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  classical
  intro geometry readings extension n d X hx k hk hk' c hc hs hc' hoff
  let T : Set (AmbientForm (HSpace n) (2*k)) := {β |
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0}
  let V := (Submodule.span ℂ
    {v : T → ℂ | ∃ a : Chain (2*k) (HSpace n), ChainIn X a ∧ IsSmoothChain a ∧
      IsCycle a ∧ ∀ γ : T, v γ = period γ.1 a})
  let E := Fin (n+1) → ℂ
  choose L closed agree using fun t : T =>
    extension n d (2*k) X hx t.val (t.property.2.1 1) t.property.2.2.1
  haveI := readings n d X hx (2*k) T L closed
  haveI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ {v : T → ℂ | ∃ a : Chain (2*k) (HSpace n),
      ChainIn X a ∧ IsCycle a ∧ ∀ t, v t = L t a}) (by
    apply Submodule.span_le.mpr
    rintro f ⟨a, ia, sa, za, eq⟩
    exact Submodule.subset_span ⟨a, ia, za, fun t =>
      (eq t).trans (agree t a ia sa za).symm⟩)
  choose v hv hit rem using geometry n d X hx k hk hk' c hc hs hc' hoff T
    (fun β hβ => ⟨hβ.2.2.2, L ⟨β,hβ⟩, closed _, agree _⟩)
  obtain ⟨S, sub, detects⟩ := finite_detection V (Set.range v)
    (by rintro _ ⟨t, rfl⟩; exact hv t)
    (fun t => ⟨v t, Set.mem_range_self _, hit t⟩)
  choose label hl using fun i : S => sub i.property
  choose K _sub reads rest using fun i : S => rem (label i)
  choose m hm sample using rest
  let d₀ : ℝ := (Fintype.card S : ℝ) + 1
  let M := (1 + ∑ i : S, m i) * d₀
  let q := d₀⁻¹
  have hd : 1 ≤ d₀ := by simp [d₀]
  have pd : 0 < d₀ := zero_lt_one.trans_le hd
  have mq : M * q = 1 + ∑ i : S, m i := mul_inv_cancel_right₀ pd.ne' _
  have hq : 0 ≤ q := inv_nonneg.mpr pd.le
  have qsmall : (Fintype.card S : ℝ) * q ≤ 1 := by
    rw [show q = d₀⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ pd, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have mn (i) : 0 ≤ m i := zero_le_one.trans (hm i)
  have hb : 1 ≤ 1 + ∑ i : S, m i :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mn i)
  have mc : (1 + ∑ i : S, m i) ≤ M := le_mul_of_one_le_right (zero_le_one.trans hb) hd
  have bq (i) : m i ≤ M * q := by
    rw [mq]
    exact (Finset.single_le_sum (f := m) (fun i _ => mn i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have bM (i) : m i ≤ M := (bq i).trans (mq.le.trans mc)
  refine ⟨M, hb.trans mc, ?_⟩
  intro F hF
  have detect (γ : F) : ∃ x, γ.val x ≠ 0 ∧ ∃ i : S, x ∈ K i := by
    let t : T := ⟨γ.val, hF γ.val γ.property⟩
    obtain ⟨g, hg, hgt⟩ := detects t
    let i : S := ⟨g, hg⟩
    have hne : v (label i) t ≠ 0 := by rw [hl]; exact hgt
    obtain ⟨x, hK, hγ⟩ := reads i t hne
    exact ⟨x, hγ, i, hK⟩
  choose x xne belongs using detect
  obtain ⟨δ, hd', nearby⟩ := positive_margin (Finset.univ : Finset ↥F)
    (fun γ => γ.val) x (fun γ _ => ((hF γ.val γ.property).2.1 0).continuous)
    (fun γ _ => xne γ)
  refine ⟨δ, hd', ?_⟩
  intro e pe le h ph lh
  choose N z w unit net nn mass game using
    fun i => sample i δ hd' e pe le h ph lh
  let P := Fin (Fintype.card (Σ i : S, Fin (N i)))
  let π : P ≃ (Σ i : S, Fin (N i)) := (Fintype.equivFin _).symm
  let Z₀ : (Σ i : S, Fin (N i)) → E := fun v => z v.1 v.2
  let W₀ : (Σ i : S, Fin (N i)) → ℝ := fun v => w v.1 v.2
  let Z : P → E := fun y => Z₀ (π y)
  let W : P → ℝ := fun y => q * W₀ (π y)
  have zw (i) (j) : Z (π.symm ⟨i,j⟩) = z i j := by
    unfold Z
    rw [π.apply_symm_apply]
  have we (i) (j) : W (π.symm ⟨i,j⟩) = q * w i j := by
    unfold W
    rw [π.apply_symm_apply]
  have pos (y) : 0 ≤ W y := mul_nonneg hq (nn _ _)
  have hz (y : P) : (∑ a, Z y a * star (Z y a)) = 1 ∧ projPt (Z y) ∈ X :=
    unit (π y).1 (π y).2
  refine ⟨_, Z, W, hz, ?_, pos, flat_budget π w W hq qsmall mass we, ?_⟩
  · intro β hβ
    let γ : F := ⟨β, hβ⟩
    obtain ⟨i, hKi⟩ := belongs γ
    obtain ⟨j, hj⟩ := net i (x γ) hKi
    refine ⟨π.symm ⟨i,j⟩, ?_⟩
    rw [zw]
    exact nearby γ (Finset.mem_univ _) _ hj
  intro y
  let p := Z y
  let b := fun j : P => ∑ a, star (p a) * Z j a
  let u := fun j : P => (b j)⁻¹ • Z j
  let s := fun j : P => max (1-‖b j‖^2) (‖u j - p‖^2/2)
  constructor
  · obtain ⟨i, j, eq⟩ := flat_repr π y
    refine flat_mass π w W s pos (zero_le_one.trans (hb.trans mc)) (bq i) we i (nn i) ?_
    have hi := unit i j
    have balls := (game i (z i j) hi.1 hi.2).1 ⟨j, rfl⟩
    simpa only [s, u, b, p, eq, zw] using balls
  have loc (i : S) :
      let s := fun j => s (π.symm ⟨i,j⟩)
      let u := fun j => u (π.symm ⟨i,j⟩)
      ∃ (A : Fin (N i) → Fin (N i) → ℝ) (r : Fin (N i) → ℝ),
        (∀ j, w i j ≤ r j) ∧ (∑ j, r j) ≤ 1 ∧
        (∀ j y, 0 ≤ A j y) ∧ (∀ j y, A j y = A y j) ∧
        ∀ j, s j ≤ 1/2 →
          (∀ y, A j y ≠ 0 → |s y - s j| ≤ h ∧ ‖u y - u j‖ ≤ h) ∧
          ((k:ℝ) - ((k:ℝ)+1) * s j) * w i j - h*r j ≤ (∑ y, A j y * (s y - s j)) ∧
          (∑ y, A j y * (s y - s j)) ≤ ((k:ℝ)+1) * w i j ∧
          (∑ y, A j y * ((s y - s j)/(1-s j) +
            (s y - s j)^2/(2*(1-s j)*(1-s j-h)))) ≤ (k:ℝ)*w i j + h*r j ∧
          (∑ y, A j y * ‖u y - u j‖^2) ≤ m i * r j ∧
          ∀ (L : E →L[ℂ] ℂ) (Q : E →L[ℂ] E →L[ℂ] ℂ),
            ‖∑ y, (A j y : ℂ) * (L (u y - u j) +
                 Q (u y - u j) (u y - u j))‖ ≤ h*r j*(‖L‖+‖Q‖) := by
    obtain ⟨r, rb, rs, B, hp, hg⟩ := (game i p (hz y).1 (hz y).2).2
    let b' := fun j => ∑ a, star (p a) * z i j a
    let u' := fun j => (b' j)⁻¹ • z i j
    let s' := fun j => max (1-‖b' j‖^2) (‖u' j - p‖^2/2)
    obtain ⟨A, ha, eq, rows⟩ := convert_rows (k := k) (M := m i) (h := h) (w := w i)
      (s := s') (r := r) (u := u') hp hg
    refine ⟨A, r, rb, rs, ha, eq, ?_⟩
    simpa only [s, u, b, zw, s', u', b'] using rows
  obtain ⟨A, r, rb, rs, ha, eq, rows⟩ :=
    flat_coupling π w W s u k h m M q hq qsmall nn we bM loc
  refine ⟨A, r, rb, rs, ha, eq, ?_⟩
  intro j hj
  exact ⟨chart_bound p (u j) (hz y).1 ((le_max_right _ _).trans hj), rows j hj⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
