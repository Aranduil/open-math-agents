import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# Interpolation growth and evaluation minors

For the obstruction in @William7743's #405135. H1 asks only for
many independent evaluations on the ambient variety, with no period
data. H2 is a dimension bound in determinant form on obstructing
samples. In H2 there is no fixed interpolation point, coefficient
bound, or choice of a polynomial vanishing approximately on the sample.

The exponent s, one less than the complex dimension, separates the
expected growth on a divisor from growth on the ambient variety.
Only the top minors of a rectangular evaluation matrix are tested.
Both the matrix and its number of rows can depend on the tolerances.

We replace identity rows by samples. Unless a linear combination is
uniformly small with a maximal coefficient equal to one, at each
replacement a suitable sample loses at most a factor of the tolerance
in absolute determinant. Interpolation and a finite minimum then
give a single normalization point valid at every scale.
-/

open OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)
open scoped BigOperators Matrix Classical

private theorem row_bound {a l : ℕ} (ha : 0 < a) (u : Fin l → Fin a → ℂ)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ f : Fin a → Fin l,
      ‖(Matrix.of fun i j => u (f i) j).det‖ < ε ^ a) :
    ∃ (j : Fin a) (b : Fin a → ℂ), ‖b‖ ≤ 1 ∧ b j = 1 ∧
      ∀ i, ‖∑ k, b k * u i k‖ < ε := by
  let : NeZero a := ⟨ha.ne'⟩
  by_contra! bad
  have sample (F : (Fin a → ℂ) →ₗ[ℂ] ℂ) (j : Fin a) :
      ∃ i, ε * ‖F (Pi.single j 1)‖ ≤ ‖F (u i)‖ := by
    let c := fun k => F (Pi.single k 1)
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ
      (fun k => ‖c k‖) Finset.univ_nonempty
    by_cases hz : c m = 0
    · obtain ⟨i, _⟩ := bad j (fun _ => 1)
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)) rfl
      have hj := hm j (Finset.mem_univ j)
      rw [hz, norm_zero] at hj
      change ∃ i, ε * ‖c j‖ ≤ ‖F (u i)‖
      exact ⟨i, (mul_nonpos_of_nonneg_of_nonpos he.le hj).trans (norm_nonneg _)⟩
    let b := fun k => (c m)⁻¹ * c k
    have hb : ‖b‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      change ‖(c m)⁻¹ * c k‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hz), mul_one]
      exact hm k (Finset.mem_univ k)
    obtain ⟨i, hi⟩ := bad m b hb (inv_mul_cancel₀ hz)
    refine ⟨i, ?_⟩
    have fac : (∑ k, b k * u i k) = (c m)⁻¹ * F (u i) := by
      have dec : (∑ k, u i k • (Pi.single k 1 : Fin a → ℂ)) = u i := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have eq := congrArg F dec
      rw [map_sum] at eq
      rw [← eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_smul, smul_eq_mul]
        change ((c m)⁻¹ * c k) * u i k = (c m)⁻¹ * (u i k * c k)
        ring
    rw [fac, norm_mul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hz)] at hi
    exact (mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) he.le).trans
      ((mul_comm ε ‖c m‖).le.trans hi)
  have grow (s : Finset (Fin a)) :
      ∃ A : Matrix (Fin a) (Fin a) ℂ, ε ^ s.card ≤ ‖A.det‖ ∧
        (∀ j ∈ s, ∃ i, A j = u i) ∧ ∀ j ∉ s, A j = Pi.single j 1 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp, by simp, fun j _ => ?_⟩
      ext k
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    | @insert j s hj ih =>
      obtain ⟨A, ha', hs, ht⟩ := ih
      let F := (LinearMap.proj j).comp (Matrix.cramer Aᵀ)
      obtain ⟨i, hi⟩ := sample F j
      change ε * ‖Aᵀ.cramer (Pi.single j 1) j‖ ≤ ‖Aᵀ.cramer (u i) j‖ at hi
      rw [← ht j hj, Matrix.cramer_transpose_row_self, Pi.single_eq_same,
        Matrix.cramer_transpose_apply] at hi
      refine ⟨A.updateRow j (u i), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, pow_succ', mul_comm ε]
        exact (mul_le_mul_of_nonneg_right ha' he.le).trans ((mul_comm _ ε).le.trans hi)
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact ⟨i, Matrix.updateRow_self⟩
        have hne : k ≠ j := by rintro rfl; contradiction
        rw [Matrix.updateRow_ne hne]
        exact hs k hks
      · intro k hk
        simp only [Finset.mem_insert, not_or] at hk
        rw [Matrix.updateRow_ne hk.1]
        exact ht k hk.2
  obtain ⟨A, hA, hs, _⟩ := grow Finset.univ
  choose f hf using fun j => hs j (Finset.mem_univ j)
  have hAf : A = Matrix.of fun i j => u (f i) j := by
    ext i j
    exact congrFun (hf i) j
  rw [hAf, Finset.card_univ, Fintype.card_fin] at hA
  exact (h f).not_ge hA

private theorem fixed_node {a : ℕ} (ha : 0 < a) (P : Fin a → ℝ → Prop)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ j, P j ε) :
    ∃ j, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ P j δ := by
  let : NeZero a := ⟨ha.ne'⟩
  by_contra! hn
  choose r hr hbad using hn
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j, hj⟩ := hp _ (hr m)
  exact hbad j _ (hr m) (hm j (Finset.mem_univ j)) hj



def H1 : Prop :=
  ∀ n s X, SmoothProj n (s+1) X → ∀ C : ℕ,
    ∃ (e a : ℕ) (P : Fin a → MvPolynomial (Fin (n+1)) ℂ)
      (w : Fin a → (Fin (n+1) → ℂ)),
      C * (e+1)^s < a ∧ (∀ j, (P j).IsHomogeneous e) ∧
      (∀ j, w j ≠ 0 ∧ projPt (w j) ∈ X) ∧
      ∀ i j, eval (w i) (P j) = if j = i then 1 else 0

def H2 : Prop :=
  ∀ n s k X, 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
    ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
    ∀ η : AmbientForm (HSpace n) (2*k),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (s+1))) g,
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (s+1),
            extDeriv η (f u) (D ∘ v) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (D ∘ v)) →
    (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
    0 < (period η c).re →
    (∀ Y ⊆ X, SmoothProj n s Y →
      ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
    ∀ (R : C(HSpace n,HSpace n)) r, 0 < r →
      (∀ m : ℕ, ContDiff ℝ m R) → (∀ x ∈ X, R x = x) →
      (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) →
    ∀ (m : ℕ) (u : Fin m → HSpace n), (∀ i, u i ∈ X) →
      (∀ x ∈ X, ∃ i, dist (u i) x < r) →
    ∀ D : (Fin (2*k+1) → Fin m) → Simplex (2*k) (HSpace n),
      (∀ v t, D v t = R (∑ i, t.val i • u (v i))) →
    ∀ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 →
    ∃ C : ℕ, ∀ e a : ℕ, C * (e+1)^s < a →
    ∀ P : Fin a → MvPolynomial (Fin (n+1)) ℂ, (∀ j, (P j).IsHomogeneous e) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)) (h : Fin l → Fin m),
      (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ X) ∧
      (∀ f : Fin a → Fin l,
        ‖(Matrix.of fun i j => eval (z (f i)) (P j)).det‖ < δ) ∧
      (∀ i, dist (u (h i)) (projPt (z i)) < r) ∧
      ¬ ∃ A : (Fin (2*k) → Fin l) → ℚ,
        ∀ v : Fin (2*k+1) → Fin l,
        (∀ i j, dist (projPt (z (v i))) (projPt (z (v j))) < ε) →
          (∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) =
            L (simplexPeriod η (D (h ∘ v))).re

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H1 := by
  intro interp obstruct n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD L hL
  obtain ⟨C, hC⟩ := obstruct n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD L hL
  obtain ⟨e, a, P, w, ha, hh, hw, ev⟩ := interp n s X sm C
  have ha' : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  let Q := fun (j : Fin a) (ε : ℝ) =>
    ∃ (b : Fin a → ℂ) (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)) (h : Fin l → Fin m),
      ‖b‖ ≤ 1 ∧ b j = 1 ∧
      (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ X ∧
        ‖∑ k, b k * eval (z i) (P k)‖ < ε) ∧
      (∀ i, dist (u (h i)) (projPt (z i)) < r) ∧
      ¬ ∃ A : (Fin (2*k) → Fin l) → ℚ,
        ∀ v : Fin (2*k+1) → Fin l,
        (∀ i j, dist (projPt (z (v i))) (projPt (z (v j))) < ε) →
          (∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) =
            L (simplexPeriod η (D (h ∘ v))).re
  have hQ : ∀ ε : ℝ, 0 < ε → ∃ j, Q j ε := by
    intro ε he
    obtain ⟨l, z, h, hz, hdet, hd, hn⟩ := hC e a ha P hh ε (ε ^ a) he (pow_pos he _)
    obtain ⟨j, b, hb, hj, hsmall⟩ := row_bound ha'
      (fun i k => eval (z i) (P k)) he hdet
    exact ⟨j, b, l, z, h, hb, hj, fun i => ⟨(hz i).1, (hz i).2, hsmall i⟩, hd, hn⟩
  obtain ⟨j, hj⟩ := fixed_node ha' Q hQ
  refine ⟨e, a, P, w j, 1, hh, (hw j).1, (hw j).2, ?_⟩
  intro ε he
  obtain ⟨δ, _, hδε, b, l, z, h, hb, hbj, hz, hd, hn⟩ := hj ε he
  refine ⟨b, l, z, h, hb, ?_, ?_, hd, ?_⟩
  · simp [ev, hbj]
  · exact fun i => ⟨(hz i).1, (hz i).2.1, (hz i).2.2.trans_le hδε⟩
  · rintro ⟨A, hA⟩
    exact hn ⟨A, fun v hv => hA v fun x y => (hv x y).trans_le hδε⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1
