import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.Positivity

-- Credit: @drdedge. Sampling target by @William7743.
/-!
# A probability threshold for affine projections

Given finitely many detecting forms, find one sample and a finite
alphabet S for the coefficients of k+1 affine forms. The geometric
input H1 only asks for linear dependence of the box of monomials with
probability greater than the sum of their degrees divided by |S|.
The alphabet and the sample count may depend on the detecting forms.

An independent family anywhere gives a nonzero minor polynomial.
Its degree is at most the sum of the column bounds, so Schwartz-Zippel
would contradict H1. Thus every complex projection works. The finite
algebra problem H2 then gives monic equations of uniform degree.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set
open scoped Classical

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∃ r : ℕ,
    ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ ω ∈ F,
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∃ (N m : ℕ) (x : Fin N → HSpace n) (y c : Fin N → Fin (n+1) → ℂ)
      (e : Fin (k+1) × Option (Fin (n+1)) ≃ Fin m) (S : Finset ℂ),
      (∀ i, x i ∈ X) ∧ (∀ ω ∈ F, ∃ i, ω (x i) ≠ 0) ∧
      (∀ i j l, c i j * y i l = x i (l,j)) ∧ 0 < S.card ∧
      (∑ p : Fin (k+1) → Fin (r+1), ∑ j, (p j).val) * S.card ^ m <
      ((Fintype.piFinset fun _ : Fin m => S).filter (fun b =>
        ¬LinearIndependent ℂ (fun p : Fin (k+1) → Fin (r+1) => fun i =>
          ∏ j, (∑ t : Option (Fin (n+1)), b (e (j,t)) * t.elim 1 (y i)) ^ (p j).val))).card *
        S.card

def H2 : Prop :=
  ∀ n k r : ℕ, ∃ D : ℕ, ∀ (N : ℕ) (y : Fin N → Fin (n+1) → ℂ),
    (∀ b : Fin (k+1) → Option (Fin (n+1)) → ℂ,
      ¬LinearIndependent ℂ (fun p : Fin (k+1) → Fin (r+1) =>
          ∏ j, (∑ t : Option (Fin (n+1)), b j t • t.elim 1 (fun l i => y i l)) ^ (p j).val)) →
    ∃ (m : ℕ) (v : Fin N → Fin k → ℂ) (a : Fin (n+1) → Fin m → ℂ)
      (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ),
      (∀ r, (q r).val + ∑ t, p r t ≤ D+1) ∧
      ∀ i l, (y i l)^(D+1) =
        ∑ r, a l r * (∏ t, v i t ^ p r t) * y i l ^ (q r).val

namespace FiniteTests
open Set MvPolynomial
open scoped Classical NNRat

lemma separating_minor {M N : Type} [Fintype M] [Fintype N] [DecidableEq M]
    (f : M → N → ℂ) (h : LinearIndependent ℂ f) :
    ∃ a : M → N, (Matrix.of (fun i j => f j (a i))).det ≠ 0 := by
  classical
  let A : Matrix N M ℂ := Matrix.of (fun i j => f j i)
  obtain ⟨I, a, inj, span, indep⟩ := exists_linearIndependent' ℂ A.row
  let _ := Fintype.ofInjective a inj
  have card : Fintype.card M = Fintype.card I := by
    have hm : LinearIndependent ℂ A.col := h
    rw [linearIndependent_iff_card_eq_finrank_span.mp hm,
      linearIndependent_iff_card_eq_finrank_span.mp indep, Set.finrank, Set.finrank, span,
      ← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq card
  refine ⟨a ∘ e, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (indep.comp e e.injective)

lemma dense_tests {d : ℕ} {M N : Type} [Fintype M] [Fintype N] [DecidableEq M]
    (P : M → N → MvPolynomial (Fin d) ℂ) (D : M → ℕ)
    (deg : ∀ j i, (P j i).totalDegree ≤ D j)
    (S : Finset ℂ) (pos : 0 < S.card)
    (good :
      (∑ j, D j) * S.card ^ d <
      ((Fintype.piFinset fun _ : Fin d => S).filter (fun b =>
        ¬LinearIndependent ℂ (fun j i => eval b (P j i)))).card * S.card) :
    ∀ b : Fin d → ℂ, ¬LinearIndependent ℂ (fun j i => eval b (P j i)) := by
  classical
  intro b bad
  obtain ⟨a, ne⟩ := separating_minor _ bad
  let Q := (Matrix.of (fun i j => P j (a i))).det
  have val (x : Fin d → ℂ) : eval x Q =
      (Matrix.of (fun i j => eval x (P j (a i)))).det := by
    unfold Q
    rw [RingHom.map_det]
    rfl
  have h : Q ≠ 0 := by
    intro z
    apply ne
    rw [← val,z,map_zero]
  have degree : Q.totalDegree ≤ ∑ j, D j := by
    unfold Q
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro σ _
    rw [Units.smul_def]
    apply (totalDegree_smul_le _ _).trans
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun i _ => deg _ _
  have cnt := schwartz_zippel_totalDegree h S
  have pos' : 0 < (S.card : ℚ≥0) := by exact_mod_cast pos
  have ct := (div_le_div_iff₀ (pow_pos pos' d) pos').mp cnt
  have bound :
      ((Fintype.piFinset fun _ : Fin d => S).filter (fun b => eval b Q = 0)).card * S.card ≤
      Q.totalDegree * S.card ^ d := by exact_mod_cast ct
  apply good.not_ge
  refine le_trans ?_ (bound.trans (Nat.mul_le_mul_right _ degree))
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨hx,?_⟩
  rw [val]
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hi
  exact ho (hi.of_comp (LinearMap.funLeft ℂ ℂ a))

lemma random_project {n k r d N : ℕ}
    (y : Fin N → Fin (n+1) → ℂ)
    (e : Fin (k+1) × Option (Fin (n+1)) ≃ Fin d)
    (S : Finset ℂ) (pos : 0 < S.card)
    (good :
      (∑ p : Fin (k+1) → Fin (r+1), ∑ j, (p j).val) * S.card ^ d <
      ((Fintype.piFinset fun _ : Fin d => S).filter (fun b =>
        ¬LinearIndependent ℂ (fun p : Fin (k+1) → Fin (r+1) => fun i =>
          ∏ j, (∑ t : Option (Fin (n+1)), b (e (j,t)) * t.elim 1 (y i)) ^ (p j).val))).card *
        S.card) :
    ∀ b : Fin (k+1) → Option (Fin (n+1)) → ℂ,
        ¬LinearIndependent ℂ (fun p : Fin (k+1) → Fin (r+1) =>
          ∏ j, (∑ t : Option (Fin (n+1)), b j t • t.elim 1 (fun l i => y i l)) ^ (p j).val) := by
  classical
  intro b
  let M := Fin (k+1) → Fin (r+1)
  let P : M → Fin N → MvPolynomial (Fin d) ℂ :=
    fun p i => ∏ j, (∑ t : Option (Fin (n+1)), X (e (j,t)) * C (t.elim 1 (y i))) ^ (p j).val
  have deg : ∀ p i, (P p i).totalDegree ≤ ∑ j, (p j).val := by
    intro p i
    unfold P
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro j _
    apply (totalDegree_pow _ _).trans
    refine (Nat.mul_le_mul_left _ ?_).trans (Nat.mul_one _).le
    apply totalDegree_finsetSum_le
    intro t _
    apply (totalDegree_mul _ _).trans
    simp
  have h := dense_tests P (fun p => ∑ j, (p j).val) deg S pos
  simp only [P,map_prod,map_pow,map_sum,map_mul,eval_X,eval_C] at h
  have z := h good (fun i => b (e.symm i).1 (e.symm i).2)
  have app (t : Option (Fin (n+1))) (i : Fin N) :
      t.elim (1 : Fin N → ℂ) (fun l i => y i l) i = t.elim 1 (y i) := by
    cases t <;> rfl
  convert z using 2
  ext p i
  simp only [Finset.prod_apply,Pi.pow_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,app,
    Equiv.symm_apply_apply]

end FiniteTests

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n d X hX k hd hk
  obtain ⟨r, geom⟩ := h1 n d X hX k hd hk
  obtain ⟨D, normalize⟩ := h2 n k r
  refine ⟨D, ?_⟩
  intro F hF
  obtain ⟨N,m,x,y,c,e,S,hx,hdet,he,pos,small⟩ := geom F hF
  obtain ⟨l,v,a,q,p,hq,hp⟩ := normalize N y
    (FiniteTests.random_project (r := r) y e S pos small)
  exact ⟨N,l,x,v,y,c,a,q,p,hx,hdet,he,hq,hp⟩

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
