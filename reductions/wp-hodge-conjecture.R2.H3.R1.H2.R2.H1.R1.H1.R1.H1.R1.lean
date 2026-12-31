import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Credit: @drdedge
/-!
# Averaging determinants in one homogeneous degree

H1 asks for arbitrarily small *total* determinantal mass on weighted
fine simplices. The homogeneous basis is fixed once per detector.
There is no pointwise condition on any sample. For the normalization,
every cochain trivial on cycles must disagree on weight at least one.
Neither the number of simplices nor the total weight is bounded.

H2 turns a bound on the absolute minors into a simultaneous low-rank
approximation in weighted L¹. H3 transports this approximation through
all polynomials in a finite dictionary. Discarding simplices of large
error leaves an obstruction on which the requested conclusion holds.

The geometric existence assertion H1 remains open. This refines the
finite tests of @William7743 on @Hennyrick's Hodge problem.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1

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
    ∃ (r : ℕ) (s : Fin r → Simplex (2*k) (HSpace n)) (w : Fin r → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ i t, s i t ∈ X ∧ dist (s i t) (s i (_root_.stdSimplex.vertex 0)) < δ) ∧
      (∀ f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → f a = 0) →
        1 ≤ ∑ i, if f (Finsupp.single (s i) 1) = φ (Finsupp.single (s i) 1)
          then 0 else w i) ∧
      let V := fun (i : Fin r × Fin (n+1)) (b : Fin m) =>
        eval (fun l => s i.1 (_root_.stdSimplex.vertex 0) (l,i.2)) (B b).val
      (∑ x : Fin N → Fin r × Fin (n+1), (∏ i, w (x i).1) *
        ∑ y : Fin N → Fin m, ‖(Matrix.of fun i l => V (x i) (y l)).det‖) < ε

def H2 : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (N : ℕ) (V : I → J → ℂ)
    (w : I → ℝ), (∀ i, 0 ≤ w i) → ∀ ε : ℝ, 0 < ε →
    (∑ x : Fin N → I, (∏ i, w (x i)) *
      ∑ y : Fin N → J, ‖(Matrix.of fun i l => V (x i) (y l)).det‖) < ε ^ N →
    ∃ t < N, ∃ (a : I → Fin t → ℂ) (b : Fin t → J → ℂ),
      (∑ i, w i * ∑ l, ‖V i l - ∑ h, a i h * b h l‖) < ε

def H3 : Prop :=
  ∀ (n e m N : ℕ) (B : Basis (Fin m) ℂ (homogeneousSubmodule (Fin (n+1)) ℂ e))
    (Q : Finset (MvPolynomial (Fin (n+1)) ℂ)), ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (z : Fin N → Fin (n+1) → ℂ) (p : Fin N → MvPolynomial (Fin (n+1)) ℂ),
      (∀ l, p l ∈ Q ∧ (p l).IsHomogeneous e) →
      ∀ t < N, ∀ (a : Fin N → Fin t → ℂ) (b : Fin t → Fin m → ℂ),
      (∀ i, (∑ l, ‖eval (z i) (B l).val - ∑ h, a i h * b h l‖) < ρ) →
      ∃ (M : Fin N → Fin N → ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
        (∀ i, ∑ l, M i l * u l = 0) ∧
        ∀ i l, dist (M i l) (eval (z i) (p l)) ≤ 1 / ((N:ℝ)+1)^2

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro geo compress transport n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  obtain ⟨e,m,B,test⟩ := geo n d X sx k j hk kj jd jk jn c hc sc zc pc old φ cl nz
  refine ⟨e,?_⟩
  intro N δ hd Q
  obtain ⟨ρ,hρ,read⟩ := transport n e m N B Q
  obtain ⟨r,s,w,hw,hs,disagree,small⟩ := test δ (ρ^N) hd (pow_pos hρ N)
  let V (i : Fin r × Fin (n+1)) (b : Fin m) :=
    eval (fun l => s i.1 (_root_.stdSimplex.vertex 0) (l,i.2)) (B b).val
  obtain ⟨t,ht,a,b,low⟩ := compress _ _ N V (fun i => w i.1) (fun i => hw i.1) ρ hρ small
  let cost (i : Fin r) (k : Fin (n+1)) :=
    ∑ l, ‖V (i,k) l - ∑ h, a (i,k) h * b h l‖
  let keep := {i | (∑ k, cost i k) < ρ}
  rw [Fintype.sum_prod_type] at low
  refine ⟨s '' keep,?_,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact hs i
  · intro f vanish
    by_contra! agree
    apply (not_le_of_gt low)
    calc
      ρ = 1 * ρ := (one_mul ρ).symm
      _ ≤ (∑ i, if f (Finsupp.single (s i) 1) = φ (Finsupp.single (s i) 1)
            then 0 else w i) * ρ :=
        mul_le_mul_of_nonneg_right (disagree f vanish) hρ.le
      _ ≤ ∑ i, ∑ k, w i * cost i k := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        split
        · rw [zero_mul]
          exact mul_nonneg (hw i) (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _)
        · rename_i ne
          exact mul_le_mul_of_nonneg_left (le_of_not_gt fun h =>
            ne (agree (s i) ⟨i,h,rfl⟩)) (hw i)
  intro u hu k p hp
  choose x hx eq using hu
  refine read (fun i l => u i (_root_.stdSimplex.vertex 0) (l,k i)) p hp t ht
    (fun i => a (x i,k i)) b ?_
  intro i
  rw [← eq i]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := cost (x i))
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ (k i))) (hx i)

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
