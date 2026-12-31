import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406501
/-!
# One bounded relation per coordinate set

For @William7743's dual tests it suffices to find a detected cycle
near points satisfying a bounded-degree equation on each set of k+2
coordinates. The equations can depend on the resolution, the coordinate
set and the tuple. No choice of generic projection is required.

H1 is the remaining geometric input. H2 is independent of the variety,
the tests and the number of points. Its uniform bound follows by excluding
standard monomials with k+2 large exponents. To compare with the full
system we exhibit a box of independent monomials below.
-/

open OMA.S_wp_hodge_conjecture Module Submodule MvPolynomial
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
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
    ∃ a : Chain (2*k) V, IsCycle a ∧
      ChainIn {x ∈ O | ∃ z∈Z, dist x (projPt z) < δ} a ∧ ∃ i, F i a ≠ 0

def H2 : Prop :=
  ∀ n k D : ℕ, ∃ C : ℕ, ∀ Z : Finset (Fin (n+1) → ℂ),
    (∀ S : Finset (Fin (n+1)), k+2 ≤ S.card →
      ∃ (r : ℕ) (P : MvPolynomial (Fin (n+1)) ℂ), r ≤ D ∧ P ≠ 0 ∧
        P.IsHomogeneous r ∧ (∀ u ∈ P.support, u.support ⊆ S) ∧
        ∀ z ∈ Z, MvPolynomial.eval z P = 0) →
    ∀ b : ℕ, finrank ℂ (span ℂ {v : ↥Z → ℂ | ∃ p : MvPolynomial (Fin (n+1)) ℂ,
      p.IsHomogeneous b ∧ ∀ z, MvPolynomial.eval z.val p = v z}) ≤ C * (b+1)^k

/-- A box of monomials. The first coordinate absorbs the leftover degree. -/
lemma system_lower (k b : ℕ) :
    (b/(k+1)+1)^(k+1) ≤
      finrank ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) := by
  let W := homogeneousSubmodule (Fin (k+2)) ℂ b
  have : Module.Finite ℂ W :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  let T := Fin (k+1) → Fin (b/(k+1)+1)
  let f : T → Fin (k+2) →₀ ℕ := fun x =>
    Finsupp.equivFunOnFinite.symm
      (Fin.cons (α := fun _ => ℕ) (b - ∑ j, (x j).val) fun j => (x j).val)
  have fs (x : T) (j : Fin (k+1)) : f x j.succ = (x j).val := by
    simp [f]
  have fi : Function.Injective f := by
    intro x y e
    funext j
    apply Fin.ext
    rw [← fs, ← fs, e]
  have deg (x : T) : (f x).degree = b := by
    have bound : ∑ j, (x j).val ≤ b := calc
      _ ≤ ∑ _ : Fin (k+1), b/(k+1) :=
        Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (x j).isLt
      _ ≤ b := by
        simpa [mul_comm] using Nat.div_mul_le_self b (k+1)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simpa [f] using Nat.sub_add_cancel bound
  let g : T → W := fun x => ⟨monomial (f x) (1:ℂ), isHomogeneous_monomial _ (deg x)⟩
  have li : LinearIndependent ℂ g :=
    LinearIndependent.of_comp W.subtype
      ((basisMonomials (Fin (k+2)) ℂ).linearIndependent.comp f fi)
  simpa only [T, W, Fintype.card_fun, Fintype.card_fin] using li.fintype_card_le_finrank

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro hcloud hbound n d X hX k hk V W c hc O ho hs F hf hdual M
  obtain ⟨D, hD⟩ := hcloud n d X hX k hk c hc O ho hs F hf hdual
  obtain ⟨C, hC⟩ := hbound n k D
  refine ⟨M*C*(k+1)^k*(k+1), fun δ hδ => ?_⟩
  obtain ⟨Z, hZ, hrel, ha⟩ := hD δ hδ
  refine ⟨Z, hZ, fun b hb => ?_, ha⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left M (hC Z hrel b))
  apply lt_of_lt_of_le _ (system_lower k b)
  have hstep := Nat.lt_mul_div_succ b (Nat.succ_pos k)
  have hcoef := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hb
  calc
    _ ≤ M * (C * ((k+1)*(b/(k+1)+1))^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep k))
    _ = (M*C*(k+1)^k) * (b/(k+1)+1)^k := by rw [mul_pow]; ring
    _ < (b/(k+1)+1) * (b/(k+1)+1)^k :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hcoef) (by positivity)
    _ = _ := (pow_succ' _ _).symm

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
