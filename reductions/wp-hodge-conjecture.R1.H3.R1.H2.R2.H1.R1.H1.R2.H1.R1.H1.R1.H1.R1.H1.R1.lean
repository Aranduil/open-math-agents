import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Sampling target by @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405436
/-!
The geometric question becomes a countable selection problem. After the
lifts are chosen an adversary takes just ONE incident matrix at each.
Require that every such stream fails to be Zariski dense. The equation
and its degree may depend on the entire matrix stream.

H2 extracts a uniform degree and a single equation on all incident
matrices of a finite sample. For each candidate degree repeat a bad
finite challenge. In successive copies one matrix at a time can cut
the residual space of equations down to zero.

H3 uses the same degree for every projection, including projections
at which the specialized incidence polynomial vanishes identically.
-/
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ (ι : Type), Countable ι → ∀ f : ι → AmbientForm (HSpace n) (2*k),
    (∀ i, let ω := f i
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∃ z : ι → Fin (n+1) → ℂ, (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ X ∧ f i (projPt (z i)) ≠ 0) ∧
      ∀ A : ι → Fin (k+1) × Fin (n+1) → ℂ, (∀ i j, ∑ l, A i (j,l) * z i l = 0) →
        ∃ Q : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, Q ≠ 0 ∧ ∀ i, eval (A i) Q = 0

def H2 : Prop :=
  ∀ (n k : ℕ) (W : Type) (P : W → (Fin (n+1) → ℂ) → Prop),
    (∀ (ι : Type), Countable ι → ∀ f : ι → W,
      ∃ z : ι → Fin (n+1) → ℂ, (∀ i, P (f i) (z i)) ∧
        ∀ A : ι → Fin (k+1) × Fin (n+1) → ℂ, (∀ i j, ∑ l, A i (j,l) * z i l = 0) →
          ∃ Q : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, Q ≠ 0 ∧ ∀ i, eval (A i) Q = 0) →
    ∃ r : ℕ, ∀ F : Finset W,
      ∃ z : ↥F → Fin (n+1) → ℂ, (∀ i : ↥F, P i.val (z i)) ∧
        ∃ Q : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ r ∧
          ∀ i, ∀ A : Fin (k+1) × Fin (n+1) → ℂ, (∀ j, ∑ l, A (j,l) * z i l = 0) →
            eval A Q = 0

def H3 : Prop :=
  ∀ (n k N r : ℕ) (z : Fin N → Fin (n+1) → ℂ), (∀ i, z i ≠ 0) →
    ∀ Q : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, Q ≠ 0 → Q.totalDegree ≤ r →
      (∀ i, ∀ A : Fin (k+1) × Fin (n+1) → ℂ, (∀ j, ∑ l, A (j,l) * z i l = 0) →
        eval A Q = 0) →
    ∃ y c : Fin N → Fin (n+1) → ℂ, (∀ i j l, c i j * y i l = projPt (z i) (l,j)) ∧
      ∀ b : Fin (k+1) → Option (Fin (n+1)) → ℂ,
        ¬LinearIndependent ℂ (fun p : Fin (k+1) → Fin (r+1) => fun i =>
          ∏ j, (∑ t : Option (Fin (n+1)), b j t * t.elim 1 (y i)) ^ (p j).val)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom diagonal project n d X hx k hd hk
  let W := {ω : AmbientForm (HSpace n) (2*k) |
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0}
  let P := fun (ω : ↥W) (z : Fin (n+1) → ℂ) =>
    z ≠ 0 ∧ projPt z ∈ X ∧ ω.val (projPt z) ≠ 0
  obtain ⟨r,uniform⟩ := diagonal n k ↥W P (fun ι h f =>
    geom n d X hx k hd hk ι h (fun i => (f i).val) (fun i => (f i).property))
  refine ⟨r,fun F hF => ?_⟩
  let w := fun i : ↥F => (⟨i.val,hF i.val i.property⟩ : ↥W)
  let B := F.attach.image w
  obtain ⟨z,hz,Q,hQ,deg,van⟩ := uniform B
  let e := (Fintype.equivFin ↥B).symm
  obtain ⟨y,c,lift,dep⟩ := project n k _ r (fun i => z (e i)) (fun i => (hz (e i)).1)
    Q hQ deg (fun i => van (e i))
  let m := Fintype.card (Fin (k+1) × Option (Fin (n+1)))
  let g := Fintype.equivFin (Fin (k+1) × Option (Fin (n+1)))
  let D := ∑ p : Fin (k+1) → Fin (r+1), ∑ j, (p j).val
  let S := (Finset.range (D+1)).image (fun a : ℕ => (a : ℂ))
  have sz : S.card = D+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℂ)),
        Finset.card_range]
  have pos : 0 < S.card := by omega
  refine ⟨_,m,fun i => projPt (z (e i)),y,c,g,S,fun i => (hz (e i)).2.1,?_,lift,pos,?_⟩
  · intro ω hω
    let a : ↥F := ⟨ω,hω⟩
    let b : ↥B := ⟨w a,Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩⟩
    refine ⟨e.symm b,?_⟩
    simp only [e.apply_symm_apply]
    exact (hz b).2.2
  · rw [Finset.filter_true_of_mem (fun b _ => dep (fun j t => b (g (j,t)))),
        Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm D]
    exact Nat.mul_lt_mul_of_pos_left (show D < S.card by omega) (pow_pos pos _)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
