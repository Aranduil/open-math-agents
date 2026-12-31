import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Single-prime certificates for the finite support test of #413822

Use the coordinate-wise bounded equations of @drdedge and the dual tests
of @William7743. The new geometric input H2 asks only for a finite table
of simplices and faces, and failure of the face equations over **one**
finite field. The common scalar clears the denominators in the test column.
There are no cycle equations to solve in this hypothesis.

A small prime could give a false positive from torsion. H1 is a uniform
good-prime estimate for integer systems, independent of the right side.
Eliminating one unknown without division squares the entry bound with a
factor two. This explains the deliberately generous cutoff in H2.

We use separation over the rationals on the finite table, then assemble
an actual detected cycle with the required support. No smoothness or
compatibility across scales of the chosen simplices is needed.
-/

open OMA.S_wp_hodge_conjecture Module Submodule MvPolynomial

private lemma separate {l r : ℕ} (A : Fin l → Fin r → ℚ) (b : Fin l → ℚ)
    (h : ¬ ∃ x : Fin r → ℚ, ∀ i, (∑ j, A i j * x j) = b i) :
    ∃ y : Fin l → ℚ, (∀ j, (∑ i, y i * A i j) = 0) ∧ (∑ i, y i * b i) ≠ 0 := by
  let M : (Fin r → ℚ) →ₗ[ℚ] (Fin l → ℚ) :=
    { toFun := fun x i => ∑ j, A i j * x j
      map_add' := by intro x y; ext i; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        ext i
        simp [Finset.mul_sum,mul_left_comm] }
  have hb : b ∉ LinearMap.range M := by
    rintro ⟨x,hx⟩
    exact h ⟨x,fun i => congrFun hx i⟩
  obtain ⟨g,hg,hb'⟩ := LinearMap.exists_extend_of_notMem
    (0 : LinearMap.range M →ₗ[ℚ] ℚ) hb 1
  let y := fun i : Fin l => g (Pi.single i 1)
  have val (v : Fin l → ℚ) : (∑ i, y i * v i) = g v := by
    have eq : (∑ i, v i • (Pi.single i 1 : Fin l → ℚ)) = v := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← eq,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨y,fun j => ?_,by rw [val,hb']; exact one_ne_zero⟩
  have col : (fun i => A i j) = M (Pi.single j 1) := by
    ext i
    simp [M,Pi.single_apply]
  have hx := DFunLike.congr_fun hg ⟨_,LinearMap.mem_range_self M (Pi.single j 1)⟩
  exact (val (fun i => A i j)).trans ((congrArg g col).trans hx)

private noncomputable def bd0 {E : Type} [TopologicalSpace E] :
    (m : ℕ) → Chain m E →ₗ[ℚ] Chain (m-1) E
  | 0 => 0
  | j+1 => boundary j

private lemma cycle {E : Type} [TopologicalSpace E] (m : ℕ)
    (z : Chain m E) (hz : bd0 m z = 0) : IsCycle z := by
  cases m with
  | zero => trivial
  | succ j => exact hz

def H1 : Prop :=
  ∀ l r B p : ℕ, Nat.Prime p → (2*B+1)^(2^r) < p →
  ∀ (A : Fin l → Fin r → ℤ) (b : Fin l → ℤ),
    (∀ i j, (A i j).natAbs ≤ B) →
    (∃ x : Fin r → ℚ, ∀ i, (∑ j, (A i j : ℚ) * x j) = (b i : ℚ)) →
    ∃ x : Fin r → ZMod p, ∀ i, (∑ j, (A i j : ZMod p) * x j) = (b i : ZMod p)

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∀ O : Set V, IsOpen O → X ⊆ O →
  ∀ F : Fin (d+1) → Dual ℚ (Chain (2*k) V),
    (∀ i b, ChainIn O b → F i (boundary (2*k) b) = 0) →
    (∀ i j, F i (c j) = if i = j then 1 else 0) →
  ∃ D : ℕ, ∀ δ : ℝ, 0 < δ →
  ∃ Z : Finset (Fin (n+1) → ℂ),
    (∀ z ∈ Z, ‖z‖=1 ∧ projPt z ∈ X) ∧
    (∀ S : Finset (Fin (n+1)), k+2 ≤ S.card →
      ∃ (r : ℕ) (P : MvPolynomial (Fin (n+1)) ℂ), r ≤ D ∧ P ≠ 0 ∧
        P.IsHomogeneous r ∧ (∀ u ∈ P.support, u.support ⊆ S) ∧
        ∀ z ∈ Z, MvPolynomial.eval z P = 0) ∧
      let bd : (m : ℕ) → Chain m V →ₗ[ℚ] Chain (m-1) V
        | 0 => 0
        | j+1 => boundary j
      ∃ (l r B p : ℕ) (σ : Fin l → Simplex (2*k) V)
        (τ : Fin r → Simplex (2*k-1) V) (e : Fin (d+1))
        (q : ℚ) (A : Fin l → Fin r → ℤ) (b : Fin l → ℤ),
        Nat.Prime p ∧ (2*B+1)^(2^r) < p ∧
        (∀ i u, σ i u ∈ O ∧ ∃ z ∈ Z, dist (σ i u) (projPt z) < δ) ∧
        (∀ i j, (A i j).natAbs ≤ B) ∧
        (∀ i, bd (2*k) (Finsupp.single (σ i) 1) =
          ∑ j, (A i j : ℚ) • Finsupp.single (τ j) (1 : ℚ)) ∧
        (∀ i, q * F e (Finsupp.single (σ i) 1) = (b i : ℚ)) ∧
        ¬ ∃ x : Fin r → ZMod p, ∀ i, (∑ j, (A i j : ZMod p) * x j) = (b i : ZMod p)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro transfer sample n d X sm k hk V W c hc O opO sub F van dual
  obtain ⟨D,hD⟩ := sample n d X sm k hk c hc O opO sub F van dual
  refine ⟨D,fun δ hδ => ?_⟩
  obtain ⟨Z,hZ,eqs,l,r,B,p,σ,τ,e,q,A,b,prime,large,inside,small,faces,test,obst⟩ :=
    hD δ hδ
  have fail := mt (transfer l r B p prime large A b small) obst
  obtain ⟨y,hy,det⟩ := separate (fun i j => (A i j : ℚ)) (fun i => (b i : ℚ)) fail
  let z : Chain (2*k) V := ∑ i, y i • Finsupp.single (σ i) (1 : ℚ)
  refine ⟨Z,hZ,eqs,z,?_,?_,e,?_⟩
  · apply cycle
    change ∀ i, bd0 (2*k) (Finsupp.single (σ i) 1) =
      ∑ j, (A i j : ℚ) • Finsupp.single (τ j) (1 : ℚ) at faces
    simp only [z,map_sum,map_smul,faces,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul,hy j,zero_smul]
  · intro s hs u
    by_contra h
    apply hs
    unfold z
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have ne : σ i ≠ s := by
      intro he
      subst s
      exact h (inside i u)
    simp [ne]
  · intro hz
    apply det
    have eq : (∑ i, y i * (b i : ℚ)) = q * F e z := by
      simp only [z,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← test i,mul_left_comm]
    rw [eq,hz,mul_zero]

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
