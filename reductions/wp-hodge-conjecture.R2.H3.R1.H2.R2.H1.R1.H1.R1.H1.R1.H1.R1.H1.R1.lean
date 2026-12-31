import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413571
/-!
# Finite cochain tests with no prices

In the price criterion under #413571 one must respond to every finitely
additive probability on a possibly infinite set. It suffices to test
arbitrary finite lists of individual cochains. For each list only the
first vertices of the chosen responses have to have small absolute
minors. The vertices need neither form a cycle nor cover any cochains
outside the list. The statement uses the full homogeneous system and all
projector columns (compare @William7743's coordinate probes).

H2 is a uniform geometric compression theorem. At a prescribed mesh one
finite list of tests, chosen before any vertex constraint A, suffices to
produce a bounded cardinality cover for ALL cochains with first vertices
in A itself. One can use a finite partition of X, one obstruction per
subset of cells, and retraction of rounded affine simplices with centers
chosen inside the occupied cells of A. This uniformity removes all prices
and measures from H1. H1 still needs geometric input.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module
open scoped Classical
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

private lemma charge {I S : Type} (μ : Set I → ℝ) (nn : ∀ D, 0 ≤ μ D)
    (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (D : S → Set I) (T : Finset S) :
    μ (⋃ s ∈ T, D s) ≤ ∑ s ∈ T, μ (D s) := by
  induction T using Finset.induction_on with
  | empty =>
    have e := add ∅ ∅ (by simp)
    simp at e
    simp [e]
  | @insert s T hs ih =>
    let U := ⋃ i ∈ T, D i
    have h : μ (D s \ U) ≤ μ (D s) := by
      have e : D s = (D s \ U) ∪ (D s ∩ U) := by ext; simp
      conv_rhs => rw [e, add _ _ (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2)]
      exact le_add_of_nonneg_right (nn _)
    rw [Finset.sum_insert hs,Finset.set_biUnion_insert]
    change μ (D s ∪ U) ≤ _
    rw [show D s ∪ U = (D s \ U) ∪ U by ext; simp,
      add _ _ (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy)]
    exact add_le_add h ih

private lemma inflate {S : Type} [DecidableEq S] {N : ℕ} (T : Finset S) {a ε C : ℝ} (pa : 0 < a)
    (pe : 0 < ε) (K : (Fin N → S) → ℝ) (bounded : ∀ s, K s ≤ C)
    (small : ∀ s, (∀ i, s i ∈ T) → K s ≤ ε * a^N)
    (s : Fin N → S) :
    K s ≤ ε * ∏ i, a * (if s i ∈ T then 1 else max 1 (C / (ε * a^N))) := by
  let b := max 1 (C / (ε * a^N))
  let r (i : Fin N) : ℝ := if s i ∈ T then 1 else b
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  change K s ≤ ε * a^N * ∏ i, r i
  by_cases h : ∀ i, s i ∈ T
  · simpa [r,h] using small s h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have lo : ∀ i, 1 ≤ r i := fun i => by unfold r; split; exact le_rfl; exact le_max_left _ _
  apply (bounded s).trans
  rw [mul_comm,← div_le_iff₀ (show 0 < ε * a^N by positivity)]
  calc
    _ ≤ r i := by simp only [r,if_neg hi]; exact le_max_right _ _
    _ ≤ ∏ j, r j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (lo i)) (Finset.one_le_prod fun j _ => lo j)

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2*k → j + 1 ≤ n →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y ⊆ X, SmallSupport n (j+1) Y ∧ ∃ a, ChainIn Y a ∧ IsCycle a ∧
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ e m : ℕ, ∃ B : Basis (Fin m) ℂ (homogeneousSubmodule (Fin (n+1)) ℂ e),
    let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    let I := {f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
    ∀ G : Finset I, ∃ A : Set (HSpace n),
      (∀ f ∈ G, ∃ s : Simplex (2*k) (HSpace n),
        (∀ t, s t ∈ X ∧ dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ) ∧
        s (_root_.stdSimplex.vertex 0) ∈ A ∧
        f.val (Finsupp.single s 1) ≠ φ (Finsupp.single s 1)) ∧
      ∀ (x : Fin N → HSpace n), (∀ i, x i ∈ A) → ∀ h : Fin N → Fin (n+1),
        (∑ y : Fin N → Fin m, ‖(Matrix.of fun i l =>
          eval (fun r => x i (r,h i)) (B (y l)).val).det‖) ≤ ε

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ (q : ℕ) (φ : Chain q (HSpace n) →ₗ[ℚ] ℚ),
    (∀ b, ChainIn X b → φ (boundary q b) = 0) →
    ∀ δ : ℝ, 0 < δ →
    let I := {f : Chain q (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
    let S := {s : Simplex q (HSpace n) // ∀ t, s t ∈ X ∧
      dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ}
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∃ G : Finset I, ∀ A : Set (HSpace n),
      (∀ f ∈ G, ∃ s : Simplex q (HSpace n),
        (∀ t, s t ∈ X ∧ dist (s t) (s (_root_.stdSimplex.vertex 0)) < η) ∧
        s (_root_.stdSimplex.vertex 0) ∈ A ∧
        f.val (Finsupp.single s 1) ≠ φ (Finsupp.single s 1)) →
      ∃ T : Finset S, T.card ≤ M ∧ (∀ s ∈ T, s.val (_root_.stdSimplex.vertex 0) ∈ A) ∧
        ∀ f : I, ∃ s ∈ T, f.val (Finsupp.single s.val 1) ≠ φ (Finsupp.single s.val 1)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom compress n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  obtain ⟨e,m,B,test⟩ := geom n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  let N := finrank ℂ (homogeneousSubmodule (Fin (j+2)) ℂ e)
  refine ⟨e,m,B,?_⟩
  intro N1 δ ε hd he
  dsimp only [N1]
  let S := {s : Simplex (2*k) (HSpace n) // ∀ t, s t ∈ X ∧
    dist (s t) (s (_root_.stdSimplex.vertex 0)) < δ}
  let I := {f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → f a = 0}
  let x (s : S) : X := ⟨s.val (_root_.stdSimplex.vertex 0),(s.property _).1⟩
  let K (h : Fin N → Fin (n+1)) (v : Fin N → X) := ∑ y : Fin N → Fin m,
    ‖(Matrix.of fun i l => eval (fun r => (v i).val (r,h i)) (B (y l)).val).det‖
  have ck (h) : Continuous (K h) := by
    unfold K
    apply continuous_finsetSum
    intro y _
    apply Continuous.norm
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i l
    exact (B (y l)).val.continuous_eval.comp (continuous_pi fun r =>
      (continuous_apply (r,h i)).comp (continuous_subtype_val.comp (continuous_apply i)))
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2.projective_compact sx.1)
  choose C hC using fun h => isCompact_univ.exists_bound_of_continuousOn (ck h).continuousOn
  let L := ∑ h, |C h|
  have bound (h) (s : Fin N → S) : K h (x ∘ s) ≤ L := by
    exact (le_abs_self _).trans ((hC h _ (Set.mem_univ _)).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ h))))
  obtain ⟨η,hη,M,G,cut⟩ := compress n d X sx (2*k) φ cl δ hd
  let a : ℝ := 1 / (((M:ℝ)+1) * (n+1:ℕ))
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨A,hit,det⟩ := test η (ε * a ^ N) hη (by positivity) G
  obtain ⟨T,size,keep,cover⟩ := cut A hit
  let P (s : S) (_h : Fin (n+1)) := a * (if s ∈ T then 1 else max 1 (L / (ε * a^N)))
  refine ⟨P,fun s h => mul_nonneg pa.le (by split; exact zero_le_one; exact le_max_of_le_left zero_le_one),?_,?_⟩
  · intro s h
    exact inflate T pa he _ (bound h) (fun u hu =>
      det (fun i => (x (u i)).val) (fun i => keep _ (hu i)) h) s
  intro μ mass nn add
  let D (s : S) := {f : I | f.val (Finsupp.single s.val 1) ≠ φ (Finsupp.single s.val 1)}
  have eq : (⋃ s ∈ T, D s) = Set.univ := Set.eq_univ_of_forall fun f => by
    obtain ⟨s,hs,ne⟩ := cover f
    exact Set.mem_iUnion₂.mpr ⟨s,hs,ne⟩
  have b := charge μ nn add D T
  rw [eq,mass] at b
  by_contra! bad
  have v : 1 ≤ ∑ _s ∈ T, (∑ _h : Fin (n+1), a) := b.trans (Finset.sum_le_sum fun s hs => by
    simpa only [P,if_pos hs,mul_one] using bad s)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at v
  have hsize : (T.card : ℝ) ≤ M := by exact_mod_cast size

  have e' : (T.card : ℝ) * ((n+1:ℕ) * a) = T.card / ((M:ℝ)+1) := by
    unfold a
    field_simp
  rw [e', le_div_iff₀ (by positivity)] at v
  linarith

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
