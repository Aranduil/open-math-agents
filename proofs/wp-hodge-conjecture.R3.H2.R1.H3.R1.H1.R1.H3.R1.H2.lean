import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402145
/-!
# Sampling polynomial evaluation determinants
Following @William7743's suggestion in the parent, use the full integer
grid with B*D+1 entries on each axis, where D bounds all determinants.
Schwartz-Zippel then works on any prescribed fraction 1/B of the grid.
The final linear relation is obtained from the annihilator of the row span.
-/

noncomputable section
namespace IntegerGrid
open MvPolynomial Finset
open scoped NNReal NNRat

theorem grid (N D B : ℕ) :
    ∃ T : ℕ, 0 < T ∧ ∃ L : Fin T → Fin N → ℕ,
      ∀ G : Finset (Fin T), T ≤ B * G.card →
      ∀ p : MvPolynomial (Fin N) ℂ, p.totalDegree ≤ D →
      (∀ i ∈ G, eval (fun j => (L i j : ℂ)) p = 0) → p = 0 := by
  classical
  let S := (range (B*D+1)).image (fun n : ℕ => (n : ℂ))
  have hS : S.card = B*D+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℂ)),
      Finset.card_range]
  let W := Fintype.piFinset (fun _ : Fin N => S)
  have hW : W.card = S.card ^ N := by simp [W, Fintype.card_piFinset]
  let a : Fin W.card ≃ W := W.equivFin.symm
  have ex (i : Fin W.card) (j : Fin N) : ∃ u : ℕ, (u : ℂ) = (a i).val j := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp ((Fintype.mem_piFinset.mp (a i).property) j)
    exact ⟨u,hu⟩
  choose L hl using ex
  refine ⟨W.card, by rw [hW,hS]; positivity, L, ?_⟩
  intro G big p deg van
  by_contra hp
  let Z := W.filter fun x => eval x p = 0
  have count : G.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun i => (a i).val)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨(a i).property, ?_⟩
      simpa only [hl] using van i hi
    · intro i _ j _ eq
      exact a.injective (Subtype.ext eq)
  have pos : 0 < (S.card : ℚ≥0) := by rw [hS]; positivity
  have bound : (Z.card : ℚ≥0) * S.card ≤ p.totalDegree * (S.card : ℚ≥0)^N :=
    (div_le_div_iff₀ (pow_pos pos N) pos).mp (schwartz_zippel_totalDegree hp S)
  have bound' : Z.card * S.card ≤ p.totalDegree * W.card := by
    rw [hW]
    exact_mod_cast bound
  have bad : W.card * S.card ≤ B*D*W.card := by
    calc
      _ ≤ (B*Z.card)*S.card := Nat.mul_le_mul_right _ (big.trans (Nat.mul_le_mul_left B count))
      _ = B*(Z.card*S.card) := Nat.mul_assoc ..
      _ ≤ B*(D*W.card) := Nat.mul_le_mul_left _ (bound'.trans (Nat.mul_le_mul_right _ deg))
      _ = _ := (Nat.mul_assoc ..).symm
  rw [Nat.mul_comm W.card, hS] at bad
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (B*D))
    (by rw [hW,hS]; positivity))) bad
end IntegerGrid
namespace IntegerGrid
open MvPolynomial Finset
variable {N k n m : ℕ}

theorem uniform (N : ℕ) (p : MvPolynomial (Fin k) ℂ) :
    ∃ b : ℕ, ∀ f : Fin k → MvPolynomial (Fin N) ℂ,
      (∀ h, (f h).totalDegree ≤ 1) → (bind₁ f p).totalDegree ≤ b := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by intros; simp⟩
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨max a b, fun f h => ?_⟩
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le_max (ha f h) (hb f h))
  | mul_X p i ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+1, fun f h => ?_⟩
    rw [map_mul, bind₁_X_right]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (ha f h) (h i))

def lin (e : (Fin k × Fin n) ≃ Fin N) (z : Fin n → ℂ) (h : Fin k) :
    MvPolynomial (Fin N) ℂ := ∑ l, X (e (h,l)) * C (z l)

lemma lin_deg (e : (Fin k × Fin n) ≃ Fin N) (z : Fin n → ℂ) (h : Fin k) :
    (lin e z h).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro l _
  exact (totalDegree_mul ..).trans (by simp)

def poly (e : (Fin k × Fin n) ≃ Fin N) (P : Fin m → MvPolynomial (Fin k) ℂ)
    (z : Fin m → Fin n → ℂ) :=
  (Matrix.of fun i j => bind₁ (lin e (z i)) (P j)).det

lemma det_bound (e : (Fin k × Fin n) ≃ Fin N) (P : Fin m → MvPolynomial (Fin k) ℂ) :
    ∃ D : ℕ, ∀ z : Fin m → Fin n → ℂ, (poly e P z).totalDegree ≤ D := by
  choose b hb using fun j => uniform N (P j)
  refine ⟨∑ i, b i, fun z => ?_⟩
  rw [poly, Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul ..).trans ?_
  have hc (u : ℤ) : (u : MvPolynomial (Fin N) ℂ).totalDegree = 0 := by
    simpa using totalDegree_C (σ := Fin N) (u : ℂ)
  rw [hc, zero_add]
  apply (totalDegree_finsetProd ..).trans
  exact Finset.sum_le_sum fun j _ => hb j _ (lin_deg e (z (σ j)))

lemma specialization (e : (Fin k × Fin n) ≃ Fin N)
    (P : Fin m → MvPolynomial (Fin k) ℂ) (z : Fin m → Fin n → ℂ) (x : Fin N → ℂ) :
    eval x (poly e P z) = (Matrix.of fun i j =>
      eval (fun h => ∑ l, x (e (h,l)) * z i l) (P j)).det := by
  rw [poly, RingHom.map_det]
  congr 1
  ext i j
  change eval x (bind₁ (lin e (z i)) (P j)) = _
  change eval x (eval₂ C (lin e (z i)) (P j)) = _
  have hc : (eval x).comp C = RingHom.id ℂ := by ext u; simp
  rw [eval_eval₂, hc, eval₂_id]
  simp [lin]
end IntegerGrid

namespace IntegerGrid

/-- Vanishing of every maximal evaluation determinant gives one common
normalized linear relation, including when the evaluation set is empty. -/
theorem normalize {m : ℕ} {X : Type} (A : Set X) (f : X → Fin (m+1) → ℂ)
    (h : ∀ z : Fin (m+1) → X, (∀ i, z i ∈ A) →
      (Matrix.of (fun i j => f (z i) j)).det = 0) :
    ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧ ∀ z ∈ A, ∑ i, v i * f z i = 0 := by
  classical
  let W := Submodule.span ℂ (f '' A)
  have hW : W ≠ ⊤ := by
    intro htop
    obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ (f '' A)
    let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp]; exact htop.ge)
    let : Finite s := hli.finite
    let := Fintype.ofFinite s
    let e : Fin (m+1) ≃ s :=
      Fintype.equivOfCardEq ((Module.finrank_pi ℂ).symm.trans (Module.finrank_eq_card_basis b))
    choose z hz hf using fun i => hs (e i).property
    let M := Matrix.of (fun i j => f (z i) j)
    have hM : LinearIndependent ℂ M.row := by
      change LinearIndependent ℂ (fun i => f (z i))
      simp_rw [hf]
      exact hli.comp e e.injective
    exact ((M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hM)).ne_zero)
      (h z hz)
  have hAnn : W.dualAnnihilator ≠ ⊥ :=
    fun h0 => hW (Submodule.dualAnnihilator_eq_bot_iff.mp h0)
  obtain ⟨φ, hφ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnn
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Fin (m+1))).surjective φ
  have hv : v ≠ 0 := by
    intro h0
    exact hne (by rw [h0, map_zero])
  refine ⟨(‖v‖ : ℂ)⁻¹ • v, norm_smul_inv_norm (𝕜 := ℂ) hv, ?_⟩
  intro z hz
  have hz' : v ⬝ᵥ f z = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  change ((‖v‖ : ℂ)⁻¹ • v) ⬝ᵥ f z = 0
  rw [smul_dotProduct, hz', smul_zero]

end IntegerGrid
end

open IntegerGrid in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro n k m B P _hB
  let e := Fintype.equivFin (Fin (k+2) × Fin (n+1))
  obtain ⟨D,hd⟩ := det_bound e P
  obtain ⟨T,hT,L,van⟩ := grid (Fintype.card (Fin (k+2) × Fin (n+1))) D B
  refine ⟨T,hT,fun i h l => L i (e (h,l)),?_⟩
  intro G big A test M
  apply IntegerGrid.normalize A (fun z j =>
    MvPolynomial.eval (fun h => ∑ l, M h l * z l) (P j))
  intro z hz
  have zero : poly e P z = 0 := by
    apply van G big _ (hd z)
    intro i hi
    rw [specialization]
    exact test i hi z hz
  let x := fun i => M (e.symm i).1 (e.symm i).2
  have eq := specialization e P z x
  rw [zero, map_zero] at eq
  simpa only [x, Equiv.symm_apply_apply] using eq.symm
