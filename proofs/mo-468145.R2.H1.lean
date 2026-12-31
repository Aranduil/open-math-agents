import OMAReductions.R_mo_468145_R2
import Mathlib

open Finset renaming univ → Ω, mem_filter → iF, mem_univ → iU, sum_congr → sQ, mem_product → iP, mem_image → iI
open Pi renaming add_apply → aA, single_apply → eA, single → eV, smul_apply → sA
open Fintype renaming card_fin → cfN, card → fc, linearIndependent_iff → LI, card_pos → nP
open Nat renaming cast_sum → cS
open Matrix renaming smul_apply → sC, transpose_transpose → tT, mulVecLin_apply → vT, transpose_smul → tS, mulVec_mulVec → mV, cons_val_zero → row0, transpose_mul → tM, transpose_add → tA, cons_val_one → row1, cons_val_two → row2, mulVec_smul → vS, smul_mulVec → uV, mulVec_zero → mvZ, zero_mulVec → zMv, mulVec_add → vA, one_mulVec → iV, add_mulVec → aV, sub_mulVec → sV, mulVec_sum → vU, mul_apply → mA, head_cons → hdC, tail_cons → tlC, of_apply → oA, mulVec → mv

open Submodule renaming smul_mem → sM, span_singleton_le_iff_mem → lL, finrank_lt_finrank_of_lt → dT, eq_of_le_of_finrank_eq → sT, mem_span_singleton → iL, mem_span_pair → iT, finrank_mono → dM, subset_span → iS, add_mem → aI, finrank_le → dL
open Function renaming ne_iff → fN, Injective → Inj

-- Step mo-468145.R2.H1: hypothesis H1 of reduction mo-468145.R2
-- Credit: @scipher888

namespace OMA.P_mo_468145_R2_H1
-- rO forms a rank-one matrix, d3 is the dot product, and Ct is the
-- centralizer. pS denotes the polynomial subspace. IR, D2 and IS are
-- the regular, degree-two and scalar predicates.

open scoped BigOperators Matrix
open Finset
open Matrix (diagonal)
open Fin renaming sum_univ_three → sum3, sum_univ_two → sum2
open Submodule (span span_le)
open Module renaming finrank_pos_iff_exists_ne_zero → dP, finrank_pi_fintype → dI, finrank_self → dS, finrank → dK
open LinearMap (ker)
open LinearMap renaming finrank_range_add_finrank_ker → rN, ker_eq_bot → kB, mem_ker → iK, range → ran

open Finset renaming card_union_of_disjoint → sU, disjoint_filter → sf, card_erase_of_mem → sE, sum_card_fiberwise_eq_card_filter → sz, mem_singleton → iO, sum_add_distrib → uA, sum_filter → sF, sum_comm → sumC, mul_sum → mS, card_product → sp, sum_sub_distrib → uS
open _root_.Nat renaming cast_one → nO, cast_zero → nZ, cast_add → nA, cast_mul → nM, cast_sub → nS
open _root_.Subtype renaming ext → sB
open Prod renaming ext → pE

alias eN := eq_neg_of_add_eq_zero_right
alias mI := inv_mul_cancel₀
alias smA := smul_mul_assoc
alias msC := mul_smul_comm
alias mN := smul_ne_zero
alias nE := nsmul_eq_mul
alias smZ := smul_eq_zero
alias mulZ := mul_eq_zero
alias smE := smul_eq_mul
alias subZ := sub_eq_zero
alias mZ := mul_ne_zero
alias mulA := mul_assoc
alias smS := smul_smul
alias zSm := zero_smul
alias cf := congrFun
alias andT := true_and
alias addZ := add_zero
alias ca := congrArg
alias iSm := one_smul
alias addC := add_comm
alias mulC := mul_comm
alias sD := smul_add
alias subS := sub_self
alias aS := add_smul
alias zMul := zero_mul
alias zAdd := zero_add
alias mD := mul_add
alias aM := add_mul
alias mulI := mul_one
alias iMul := one_mul
section Basic

variable {K : Type} [Field K]

abbrev V3 (K : Type) := Fin 3 → K

abbrev M3 (K : Type) := Matrix (Fin 3) (Fin 3) K

lemma bE {A B : M3 K} :
    A 0 0 = B 0 0 → A 0 1 = B 0 1 → A 0 2 = B 0 2 → A 1 0 = B 1 0 → A 1 1 = B 1 1 → A 1 2 = B 1 2 → A 2 0 = B 2 0 → A 2 1 = B 2 1 → A 2 2 = B 2 2 →
    A = B := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  ext i j; fin_cases i <;> fin_cases j <;> assumption

lemma bC {A B : V3 K} :
    A 0 = B 0 → A 1 = B 1 → A 2 = B 2 →
    A = B := by
  intro h0 h1 h2
  ext i; fin_cases i <;> assumption

/-- Commutator `[A, B] = A * B - B * A`. -/
def cm (A B : M3 K) : M3 K := A * B - B * A

lemma comm_self (A : M3 K) : cm A A = 0 := subS _
lemma comm_antisymm (A B : M3 K) : cm A B = -cm B A := by simp [cm]
lemma comm_one_left (B : M3 K) : cm (1 : M3 K) B = 0 := by simp [cm]
lemma comm_one_right (A : M3 K) : cm A (1 : M3 K) = 0 := by simp [cm]
lemma comm_add_left (A₁ A₂ B : M3 K) : cm (A₁ + A₂) B = cm A₁ B + cm A₂ B := by
  simp only [cm, aM, mD]; abel
lemma cAR (A B₁ B₂ : M3 K) : cm A (B₁ + B₂) = cm A B₁ + cm A B₂ := by
  simp only [cm, aM, mD]; abel
lemma comm_sub_left (A₁ A₂ B : M3 K) : cm (A₁ - A₂) B = cm A₁ B - cm A₂ B := by
  simp only [cm, sub_mul, mul_sub]; abel
lemma comm_sub_right (A B₁ B₂ : M3 K) : cm A (B₁ - B₂) = cm A B₁ - cm A B₂ := by
  simp only [cm, sub_mul, mul_sub]; abel
lemma cSL (c : K) (A B : M3 K) : cm (c • A) B = c • cm A B := by
  simp only [cm, smA, msC, smul_sub]
lemma cSR (c : K) (A B : M3 K) : cm A (c • B) = c • cm A B := by
  simp only [cm, smA, msC, smul_sub]
lemma comm_add_scalar_left (c : K) (A B : M3 K) : cm (A + c • 1) B = cm A B := by
  rw [comm_add_left, cSL, comm_one_left, smul_zero, addZ]
lemma comm_add_scalar_right (c : K) (A B : M3 K) : cm A (B + c • 1) = cm A B := by
  rw [cAR, cSR, comm_one_right, smul_zero, addZ]
lemma comm_anticomm_left (A B : M3 K) : cm A (A * B + B * A) = cm (A ^ 2) B := by
  simp only [cm, sq, mD, aM, mulA]; abel
lemma comm_anticomm_right (A B : M3 K) : cm B (A * B + B * A) = cm (B ^ 2) A := by
  simp only [cm, sq, mD, aM, mulA]; abel
lemma comm_sq_sub (A B : M3 K) (β : K) :
    cm A ((B - β • A) ^ 2) = cm A (B ^ 2) - β • cm (A ^ 2) B := by
  have h1 : (B - β • A) ^ 2 = B ^ 2 - β • (A * B + B * A) + (β * β) • A ^ 2 := by
    simp only [sq, sub_mul, mul_sub, smA, msC, smul_sub, sD, smS]
    abel
  rw [h1, cAR, comm_sub_right, cSR, cSR,
    comm_anticomm_left]
  have hA : cm A (A ^ 2) = 0 := by simp only [cm, sq, mulA, subS]
  rw [hA, smul_zero, addZ]

/-- The Manin linear fiber submodule at `(A, B)`. -/
def Mn (A B : M3 K) : Submodule K (M3 K × M3 K) where
  carrier := {Y | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧ A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}
  zero_mem' := by simp
  add_mem' := by
    rintro Y Z ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨by simp [mD, aM, h1, k1], by simp [mD, aM, h2, k2], ?_⟩
    change A * (Y.2 + Z.2) - (Y.2 + Z.2) * A = (Y.1 + Z.1) * B - B * (Y.1 + Z.1)
    have hL : A * (Y.2 + Z.2) - (Y.2 + Z.2) * A = (A * Y.2 - Y.2 * A) + (A * Z.2 - Z.2 * A) := by
      simp only [mD, aM]; abel
    have hR : (Y.1 + Z.1) * B - B * (Y.1 + Z.1) = (Y.1 * B - B * Y.1) + (Z.1 * B - B * Z.1) := by
      simp only [mD, aM]; abel
    rw [hL, hR, h3, k3]
  smul_mem' := by
    rintro s Y ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    change A * (s • Y.2) - (s • Y.2) * A = (s • Y.1) * B - B * (s • Y.1)
    rw [msC, smA, smA, msC, ← smul_sub, ← smul_sub, h3]

noncomputable def md (A B : M3 K) : ℕ := dK K (Mn A B)

lemma span_eq_maninSub (A B : M3 K) :
    dK K (span K {Y : M3 K × M3 K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
      A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}) = md A B :=
  ca (λ S : Submodule K _ ↦ dK K S) (Submodule.span_eq (Mn A B))

/-- Centralizer submodule of `A` in `M_3(K)`. -/
def Ct (A : M3 K) : Submodule K (M3 K) where
  carrier := {C | A * C = C * A}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change A * X = X * A at hX
    change A * Y = Y * A at hY
    change A * (X + Y) = (X + Y) * A
    rw [mD, aM, hX, hY]
  smul_mem' := by
    intro s X hX
    change A * X = X * A at hX
    change A * (s • X) = (s • X) * A
    rw [msC, smA, hX]

/-- Polynomial subalgebra `K[A] = span {1, A, A^2}` in `M_3(K)`. -/
def pS (A : M3 K) : Submodule K (M3 K) :=
  span K ({(1 : M3 K), A, A ^ 2} : Set (M3 K))

lemma pSC (A : M3 K) : pS A ≤ Ct A := by
  rw [pS, span_le]
  intro X hX
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · simp [Ct]
  · simp [Ct]
  · simp [Ct, sq, mulA]

/-! ### Section 1: Symmetries of `mdim` -/

lemma mdim_symm (A B : M3 K) : md A B = md B A := by
  unfold md
  let e : Mn A B ≃ₗ[K] Mn B A :=
    { toFun := λ Y ↦ ⟨(Y.1.2, Y.1.1), ⟨Y.2.2.1, Y.2.1, by
        have h := Y.2.2.2
        calc B * Y.1.1 - Y.1.1 * B = -(Y.1.1 * B - B * Y.1.1) := by abel
          _ = -(A * Y.1.2 - Y.1.2 * A) := by rw [h]
          _ = Y.1.2 * A - A * Y.1.2 := by abel⟩⟩
      invFun := λ Y ↦ ⟨(Y.1.2, Y.1.1), ⟨Y.2.2.1, Y.2.1, by
        have h := Y.2.2.2
        calc A * Y.1.1 - Y.1.1 * A = -(Y.1.1 * A - A * Y.1.1) := by abel
          _ = -(B * Y.1.2 - Y.1.2 * B) := by rw [h]
          _ = Y.1.2 * B - B * Y.1.2 := by abel⟩⟩
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl
      left_inv := λ ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := λ ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact e.finrank_eq

lemma maninSub_add_scalar_left (c : K) (A B : M3 K) :
    Mn (A + c • 1) B = Mn A B := by
  ext ⟨C, D⟩
  simp only [Mn, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  have h1 : (A + c • 1) * C = C * (A + c • 1) ↔ A * C = C * A := by
    simp only [aM, mD, smA, msC, iMul, mulI]
    constructor <;> intro h <;> [exact add_right_cancel h; rw [h]]
  have h3 : (A + c • 1) * D - D * (A + c • 1) = A * D - D * A := comm_add_scalar_left c A D
  rw [h1, h3]

lemma mAS (c : K) (A B : M3 K) : md (A + c • 1) B = md A B := by
  unfold md; rw [maninSub_add_scalar_left]

lemma maR (c : K) (A B : M3 K) : md A (B + c • 1) = md A B := by
  rw [mdim_symm, mAS, mdim_symm]

lemma mdim_smul_left {c : K} (hc : c ≠ 0) (A B : M3 K) : md (c • A) B = md A B := by
  unfold md
  let e : Mn (c • A) B ≃ₗ[K] Mn A B :=
    { toFun := λ Y ↦ ⟨(Y.1.1, c • Y.1.2), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · have h' : c • (A * C) = c • (C * A) := by
            simpa only [smA, msC] using h1
          exact smul_right_injective (M3 K) hc h'
        · simp only [msC, smA, h2]
        · simpa only [msC, smA] using h3⟩
      invFun := λ Y ↦ ⟨(Y.1.1, c⁻¹ • Y.1.2), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [smA, msC, h1]
        · simp only [msC, smA, h2]
        · change (c • A) * (c⁻¹ • D) - (c⁻¹ • D) * (c • A) = C * B - B * C
          rw [smA, msC, smS, mul_inv_cancel₀ hc, iSm,
            msC, smA, smS, mul_inv_cancel₀ hc, iSm]
          exact h3⟩
      map_add' := λ _ _ ↦ sB (pE rfl (sD _ _ _))
      map_smul' := λ r _ ↦ sB (pE rfl (smul_comm _ _ _))
      left_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE rfl (by simp [smS, mI hc]))
      right_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE rfl (by simp [smS, mul_inv_cancel₀ hc])) }
  exact e.finrank_eq

lemma mdim_conj (g : GL (Fin 3) K) (A B : M3 K) :
    md (g.1 * A * g.2) (g.1 * B * g.2) = md A B := by
  unfold md
  have hg12 : g.1 * g.2 = 1 := g.val_inv
  have hg21 : g.2 * g.1 = 1 := g.inv_val
  have conj_mul (X Y : M3 K) : (g.1 * X * g.2) * (g.1 * Y * g.2) = g.1 * (X * Y) * g.2 := by
    calc g.1 * X * g.2 * (g.1 * Y * g.2) = g.1 * X * (g.2 * g.1) * Y * g.2 := by simp only [mulA]
      _ = g.1 * (X * Y) * g.2 := by rw [hg21, mulI]; simp only [mulA]
  have unconj_mul (X Y : M3 K) : (g.2 * X * g.1) * (g.2 * Y * g.1) = g.2 * (X * Y) * g.1 := by
    calc g.2 * X * g.1 * (g.2 * Y * g.1) = g.2 * X * (g.1 * g.2) * Y * g.1 := by simp only [mulA]
      _ = g.2 * (X * Y) * g.1 := by rw [hg12, mulI]; simp only [mulA]
  have unconj_conj (X : M3 K) : g.2 * (g.1 * X * g.2) * g.1 = X := by
    calc g.2 * (g.1 * X * g.2) * g.1 = (g.2 * g.1) * X * (g.2 * g.1) := by simp only [mulA]
      _ = X := by rw [hg21, iMul, mulI]
  have conj_unconj (X : M3 K) : g.1 * (g.2 * X * g.1) * g.2 = X := by
    calc g.1 * (g.2 * X * g.1) * g.2 = (g.1 * g.2) * X * (g.1 * g.2) := by simp only [mulA]
      _ = X := by rw [hg12, iMul, mulI]
  let e : Mn A B ≃ₗ[K] Mn (g.1 * A * g.2) (g.1 * B * g.2) :=
    { toFun := λ Y ↦ ⟨(g.1 * Y.1.1 * g.2, g.1 * Y.1.2 * g.2), by
        have h1 : A * Y.1.1 = Y.1.1 * A := Y.2.1
        have h2 : B * Y.1.2 = Y.1.2 * B := Y.2.2.1
        have h3 : A * Y.1.2 - Y.1.2 * A = Y.1.1 * B - B * Y.1.1 := Y.2.2.2
        change (g.1 * A * g.2) * (g.1 * Y.1.1 * g.2) = (g.1 * Y.1.1 * g.2) * (g.1 * A * g.2) ∧
          (g.1 * B * g.2) * (g.1 * Y.1.2 * g.2) = (g.1 * Y.1.2 * g.2) * (g.1 * B * g.2) ∧
          (g.1 * A * g.2) * (g.1 * Y.1.2 * g.2) - (g.1 * Y.1.2 * g.2) * (g.1 * A * g.2) =
          (g.1 * Y.1.1 * g.2) * (g.1 * B * g.2) - (g.1 * B * g.2) * (g.1 * Y.1.1 * g.2)
        refine ⟨by rw [conj_mul, conj_mul, h1], by rw [conj_mul, conj_mul, h2], ?_⟩
        rw [conj_mul, conj_mul, conj_mul, conj_mul]
        calc g.1 * (A * Y.1.2) * g.2 - g.1 * (Y.1.2 * A) * g.2
            = g.1 * (A * Y.1.2 - Y.1.2 * A) * g.2 := by rw [mul_sub, sub_mul]
          _ = g.1 * (Y.1.1 * B - B * Y.1.1) * g.2 := by rw [h3]
          _ = g.1 * (Y.1.1 * B) * g.2 - g.1 * (B * Y.1.1) * g.2 := by rw [mul_sub, sub_mul]⟩
      invFun := λ Y ↦ ⟨(g.2 * Y.1.1 * g.1, g.2 * Y.1.2 * g.1), by
        have h1 : (g.1 * A * g.2) * Y.1.1 = Y.1.1 * (g.1 * A * g.2) := Y.2.1
        have h2 : (g.1 * B * g.2) * Y.1.2 = Y.1.2 * (g.1 * B * g.2) := Y.2.2.1
        have h3 : (g.1 * A * g.2) * Y.1.2 - Y.1.2 * (g.1 * A * g.2) =
          Y.1.1 * (g.1 * B * g.2) - (g.1 * B * g.2) * Y.1.1 := Y.2.2.2
        change A * (g.2 * Y.1.1 * g.1) = (g.2 * Y.1.1 * g.1) * A ∧
          B * (g.2 * Y.1.2 * g.1) = (g.2 * Y.1.2 * g.1) * B ∧
          A * (g.2 * Y.1.2 * g.1) - (g.2 * Y.1.2 * g.1) * A =
          (g.2 * Y.1.1 * g.1) * B - B * (g.2 * Y.1.1 * g.1)
        refine ⟨?_, ?_, ?_⟩
        · calc A * (g.2 * Y.1.1 * g.1) = (g.2 * (g.1 * A * g.2) * g.1) * (g.2 * Y.1.1 * g.1) := by rw [unconj_conj]
            _ = g.2 * ((g.1 * A * g.2) * Y.1.1) * g.1 := unconj_mul _ _
            _ = g.2 * (Y.1.1 * (g.1 * A * g.2)) * g.1 := by rw [h1]
            _ = (g.2 * Y.1.1 * g.1) * (g.2 * (g.1 * A * g.2) * g.1) := (unconj_mul _ _).symm
            _ = (g.2 * Y.1.1 * g.1) * A := by rw [unconj_conj]
        · calc B * (g.2 * Y.1.2 * g.1) = (g.2 * (g.1 * B * g.2) * g.1) * (g.2 * Y.1.2 * g.1) := by rw [unconj_conj]
            _ = g.2 * ((g.1 * B * g.2) * Y.1.2) * g.1 := unconj_mul _ _
            _ = g.2 * (Y.1.2 * (g.1 * B * g.2)) * g.1 := by rw [h2]
            _ = (g.2 * Y.1.2 * g.1) * (g.2 * (g.1 * B * g.2) * g.1) := (unconj_mul _ _).symm
            _ = (g.2 * Y.1.2 * g.1) * B := by rw [unconj_conj]
        · have hL : A * (g.2 * Y.1.2 * g.1) - (g.2 * Y.1.2 * g.1) * A =
              g.2 * ((g.1 * A * g.2) * Y.1.2 - Y.1.2 * (g.1 * A * g.2)) * g.1 := by
            rw [mul_sub, sub_mul]
            congr 1
            · rw [← unconj_mul, unconj_conj]
            · rw [← unconj_mul, unconj_conj]
          have hR : (g.2 * Y.1.1 * g.1) * B - B * (g.2 * Y.1.1 * g.1) =
              g.2 * (Y.1.1 * (g.1 * B * g.2) - (g.1 * B * g.2) * Y.1.1) * g.1 := by
            rw [mul_sub, sub_mul]
            congr 1
            · rw [← unconj_mul, unconj_conj]
            · rw [← unconj_mul, unconj_conj]
          rw [hL, hR, h3]⟩
      map_add' := λ _ _ ↦ sB (pE (by simp [mD, aM])
        (by simp [mD, aM]))
      map_smul' := λ r _ ↦ sB (pE (by simp) (by simp))
      left_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE (unconj_conj C) (unconj_conj D))
      right_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE (conj_unconj C) (conj_unconj D)) }
  exact e.finrank_eq.symm

lemma mdim_scalar_left (c : K) (B : M3 K) : md (c • 1) B = 2 * dK K (Ct B) := by
  have h0 : md (c • 1) B = md 0 B := by
    simpa only [zAdd] using mAS c (0 : M3 K) B
  rw [h0]
  unfold md
  let e : Mn (0 : M3 K) B ≃ₗ[K] Ct B × Ct B :=
    { toFun := λ Y ↦ (⟨Y.1.1, by
        have h := Y.2.2.2
        simp only [zMul, mul_zero, subS] at h
        exact (subZ.1 h.symm).symm⟩, ⟨Y.1.2, Y.2.2.1⟩)
      invFun := λ Z ↦ ⟨(Z.1.1, Z.2.1), ⟨by simp, Z.2.2, by
        simp only [zMul, mul_zero, subS, eq_comm, subZ]
        exact Z.1.2⟩⟩
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl
      left_inv := λ ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := λ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, two_mul]

/-! ### Section 2: Rank-1 matrices and classification of `M_3(K)` -/

def rO (u v : V3 K) : M3 K := Matrix.of λ i j ↦ u i * v j

def d3 (v u : V3 K) : K := ∑ i : Fin 3, v i * u i

lemma dotLeft1 (a : K) (x w : V3 K) :
    d3 (a • x) w = a * d3 x w := by
  simp only [d3, sA, smE, sum3]; ring

lemma dotRight1 (a : K) (x w : V3 K) :
    d3 w (a • x) = a * d3 w x := by
  simp only [d3, sA, smE, sum3]; ring

lemma dotLeft2 (a b : K) (x y w : V3 K) :
    d3 (a • x + b • y) w = a * d3 x w + b * d3 y w := by
  simp only [d3, aA, sA, smE, sum3]; ring

lemma dotRight2 (a b : K) (x y w : V3 K) :
    d3 w (a • x + b • y) = a * d3 w x + b * d3 w y := by
  simp only [d3, aA, sA, smE, sum3]; ring

lemma dotLeft3 (a b c : K) (x y z w : V3 K) :
    d3 (a • x + b • y + c • z) w = a * d3 x w + b * d3 y w + c * d3 z w := by
  simp only [d3, aA, sA, smE, sum3]; ring

lemma dotRight3 (a b c : K) (x y z w : V3 K) :
    d3 w (a • x + b • y + c • z) = a * d3 w x + b * d3 w y + c * d3 w z := by
  simp only [d3, aA, sA, smE, sum3]; ring

lemma rmV (u v w : V3 K) :
    (rO u v).mulVec w = (d3 v w) • u := by
  ext i
  simp only [mv, dotProduct, rO, oA, sA, smE,
    d3, sum_mul]
  refine sQ rfl λ j _ ↦ ?_
  ring

lemma rankOne_mul_rankOne (u₁ v₁ u₂ v₂ : V3 K) :
    rO u₁ v₁ * rO u₂ v₂ = (d3 v₁ u₂) • rO u₁ v₂ := by
  ext i j
  simp only [mA, rO, oA, sC, smE,
    d3, sum_mul]
  refine sQ rfl λ k _ ↦ ?_
  ring

lemma rankOne_sq (u v : V3 K) :
    rO u v ^ 2 = (d3 v u) • rO u v := by
  rw [sq, rankOne_mul_rankOne]

lemma rankOne_ne_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) : rO u v ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 hu
  have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
  intro h
  have h0 := cf (cf h i) j
  simp only [rO, oA, Matrix.zero_apply] at h0
  exact mZ hi hj h0

lemma rankOne_eq_iff {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    rO u₁ v₁ = rO u₂ v₂ ↔ ∃ c : K, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  constructor
  · intro h
    have ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := fN.1 hu₁
    have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
    have hij : u₂ i * v₂ j = u₁ i * v₁ j := by
      have := cf (cf h.symm i) j
      simpa only [rO, oA] using this
    have hu₂i : u₂ i ≠ 0 := λ hz ↦ mZ hi hj (by rw [hz, zMul] at hij; exact hij.symm)
    have hv₂j : v₂ j ≠ 0 := λ hz ↦ mZ hi hj (by rw [hz, mul_zero] at hij; exact hij.symm)
    refine ⟨u₂ i * (u₁ i)⁻¹, mZ hu₂i (inv_ne_zero hi), ?_, ?_⟩
    · ext k
      have hkj : u₂ k * v₂ j = u₁ k * v₁ j := by
        have := cf (cf h.symm k) j
        simpa only [rO, oA] using this
      simp only [sA, smE]
      apply mul_right_cancel₀ hv₂j
      calc u₂ k * v₂ j = u₁ k * v₁ j := hkj
        _ = u₂ i * (u₁ i)⁻¹ * u₁ k * v₂ j := by
          have hv : v₁ j = u₂ i * (u₁ i)⁻¹ * v₂ j := by
            field_simp [hi]
            linear_combination -hij
          rw [hv]; ring
    · ext k
      have hik : u₂ i * v₂ k = u₁ i * v₁ k := by
        have := cf (cf h.symm i) k
        simpa only [rO, oA] using this
      simp only [sA, smE]
      apply mul_left_cancel₀ hu₂i
      rw [hik]
      field_simp [hi, hu₂i]
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j
    simp only [rO, oA, sA, smE]
    field_simp [hc]

/-- Three classification predicates on `M_3(K)`. -/
def IS (A : M3 K) : Prop := ∃ c : K, A = c • 1

def D2 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : V3 K), u ≠ 0 ∧ v ≠ 0 ∧ A = c • 1 + rO u v

def N1 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : V3 K), u ≠ 0 ∧ v ≠ 0 ∧ d3 v u = 0 ∧ A = c • 1 + rO u v

def I1 (A : M3 K) : Prop :=
  ∃ (c : K) (u v : V3 K), u ≠ 0 ∧ v ≠ 0 ∧ d3 v u ≠ 0 ∧ A = c • 1 + rO u v

def IR (A : M3 K) : Prop := ¬ IS A ∧ ¬ D2 A

lemma rankOne_sub_rankOne_ne_scalar {u₁ v₁ u₂ v₂ : Fin 3 → K} {c : K} (hc : c ≠ 0) :
    rO u₂ v₂ - rO u₁ v₁ ≠ c • (1 : M3 K) := by
  intro h
  -- The image of `c • 1` is all of `Fin 3 → K` (dim 3), while `rankOne u₂ v₂ - rankOne u₁ v₁`
  -- maps into `span {u₁, u₂}` (dim ≤ 2).
  have hle : (⊤ : Submodule K (V3 K)) ≤ span K ({u₁, u₂} : Set (V3 K)) := by
    intro w _
    have hw : (c • (1 : M3 K)).mulVec w = c • w := by
      simp [uV]
    have hmul : (rO u₂ v₂ - rO u₁ v₁).mulVec w =
        (d3 v₂ w) • u₂ - (d3 v₁ w) • u₁ := by
      rw [sV, rmV, rmV]
    rw [h, hw] at hmul
    have hw' : w = c⁻¹ • ((d3 v₂ w) • u₂ - (d3 v₁ w) • u₁) := by
      rw [← hmul, smS, mI hc, iSm]
    rw [hw']
    exact sM _ _ (Submodule.sub_mem _
      (sM _ _ (iS (by simp)))
      (sM _ _ (iS (by simp))))
  have hfin := dM hle
  rw [finrank_top, dI K] at hfin
  simp only [dS, sum_const, card_univ, cfN,
    smE, mulI] at hfin
  have hspan : dK K (span K ({u₁, u₂} : Set (V3 K))) ≤ 2 := by
    classical
    have hcard : ({u₁, u₂} : Set (V3 K)).toFinset.card ≤ 2 := by
      have hsub : ({u₁, u₂} : Set (V3 K)).toFinset ⊆ ({u₁, u₂} : Finset (V3 K)) := by
        intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp [hx]
      exact (card_le_card hsub).trans card_le_two
    have hle2 := finrank_span_le_card (R := K) ({u₁, u₂} : Set (V3 K))
    exact hle2.trans hcard
  omega

lemma dSU {c₁ c₂ : K} {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (h : c₁ • (1 : M3 K) + rO u₁ v₁ = c₂ • 1 + rO u₂ v₂) :
    c₁ = c₂ ∧ rO u₁ v₁ = rO u₂ v₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    exact ⟨rfl, add_left_cancel h⟩
  · exfalso
    apply rankOne_sub_rankOne_ne_scalar (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂) (sub_ne_zero.2 hc)
    rw [sub_smul]
    exact eq_sub_of_add_eq (by
      calc rO u₂ v₂ - rO u₁ v₁ + c₂ • (1 : M3 K)
          = (c₂ • 1 + rO u₂ v₂) - rO u₁ v₁ := by abel
        _ = (c₁ • 1 + rO u₁ v₁) - rO u₁ v₁ := by rw [← h]
        _ = c₁ • 1 := add_sub_cancel_right _ _)

lemma not_isScalar_of_isDeg2 {A : M3 K} (h : D2 A) : ¬ IS A := by
  rintro ⟨c₂, rfl⟩
  rcases h with ⟨c₁, u, v, hu, hv, heq⟩
  have hr0 : rO (0 : V3 K) 0 = 0 := by ext i j; simp [rO]
  have h' : c₂ • (1 : M3 K) + rO 0 0 = c₁ • 1 + rO u v := by
    rw [hr0, addZ]; exact heq
  have ⟨_, hR⟩ := dSU h'
  exact rankOne_ne_zero hu hv (hr0 ▸ hR.symm)

lemma isDeg2_iff_nilp1_or_idem1 (A : M3 K) : D2 A ↔ N1 A ∨ I1 A := by
  constructor
  · rintro ⟨c, u, v, hu, hv, rfl⟩
    by_cases hd : d3 v u = 0
    · exact Or.inl ⟨c, u, v, hu, hv, hd, rfl⟩
    · exact Or.inr ⟨c, u, v, hu, hv, hd, rfl⟩
  · rintro (⟨c, u, v, hu, hv, _, rfl⟩ | ⟨c, u, v, hu, hv, _, rfl⟩) <;>
      exact ⟨c, u, v, hu, hv, rfl⟩

lemma not_nilp1_and_idem1 {A : M3 K} (h1 : N1 A) (h2 : I1 A) : False := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hd₁, rfl⟩
  rcases h2 with ⟨c₂, u₂, v₂, hu₂, hv₂, hd₂, heq⟩
  have ⟨_, hR⟩ := dSU heq
  rw [rankOne_eq_iff hu₁ hv₁ hu₂ hv₂] at hR
  rcases hR with ⟨a, ha, rfl, rfl⟩
  apply hd₂
  have hdot : d3 (a⁻¹ • v₁) (a • u₁) = d3 v₁ u₁ := by
    simp only [d3, sA, smE]
    refine sQ rfl λ i _ ↦ ?_
    field_simp [ha]
  rw [hdot, hd₁]

/-! ### Section 2b: Canonical forms `E00`, `E02`, `deg2_of_dep`, and `cent_eq_polySub_of_regular` -/

def E00 : M3 K := rO (eV 0 1) (eV 0 1)
def E02 : M3 K := rO (eV 0 1) (eV 2 1)

lemma dot3_linear (v : V3 K) :
    ∃ φ : (V3 K) →ₗ[K] K, ∀ w, φ w = d3 v w := by
  refine ⟨{
    toFun := d3 v
    map_add' := λ x y ↦ by simp [d3, mD, uA]
    map_smul' := λ c x ↦ by
      simp only [d3, sA, smE, RingHom.id_apply, mS]
      refine sQ rfl λ i _ ↦ by ring }, λ _ ↦ rfl⟩

lemma fr3 : dK K (V3 K) = 3 := by
  rw [dI K]
  simp

lemma meV {A B : M3 K} (h : ∀ x, A.mulVec x = B.mulVec x) : A = B := by
  ext i j
  have hij := cf (h (eV j 1)) i
  simpa [mv, dotProduct, eA] using hij

lemma gl3_of_basis (b : Module.Basis (Fin 3) K (V3 K)) :
    ∃ g : GL (Fin 3) K, ∀ i : Fin 3, g.2.mulVec (eV i 1) = b i := by
  let P : M3 K := Matrix.of λ r c ↦ b c r
  have hPmul (i : Fin 3) : P.mulVec (eV i 1) = b i := by
    ext r
    simp [P, mv, dotProduct, eA]
  have hPinj : Inj P.mulVecLin := by
    rw [← kB]
    ext x
    simp only [iK, Submodule.mem_bot, vT]
    constructor
    · intro hx
      have hsum : P.mulVec x = ∑ i : Fin 3, x i • b i := by
        have hx' : x = ∑ i : Fin 3, x i • (eV i (1 : K) : V3 K) := by
          ext j; simp [eA]
        conv_lhs => rw [hx']
        rw [vU]
        refine sQ rfl λ i _ ↦ ?_
        rw [vS, hPmul]
      rw [hsum] at hx
      have hli := b.linearIndependent
      rw [LI] at hli
      ext i
      exact hli x hx i
    · rintro rfl; simp
  have hPunit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hsurj : Function.Surjective P.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hPinj
    let e : (V3 K) ≃ₗ[K] (V3 K) := LinearEquiv.ofBijective P.mulVecLin ⟨hPinj, hsurj⟩
    let hQ := LinearMap.toMatrix' e.symm.toLinearMap
    have hPQ : P * hQ = 1 := by
      apply meV
      intro x
      rw [← mV, iV]
      change P.mulVec (hQ.mulVec x) = x
      have hhQ : hQ.mulVec x = e.symm x := LinearMap.toMatrix'_mulVec e.symm.toLinearMap x
      rw [hhQ]
      exact e.apply_symm_apply x
    have hdet : P.det * hQ.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  let uP : GL (Fin 3) K := hPunit.unit
  refine ⟨uP⁻¹, λ i ↦ ?_⟩
  change uP.1.mulVec (eV i 1) = b i
  exact hPmul i

lemma exists_conj_E00 {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hdot : d3 v u ≠ 0) :
    ∃ g : GL (Fin 3) K, g.1 * rO u v * g.2 = (d3 v u) • E00 := by
  classical
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hne : φ ≠ 0 := by
    intro h0
    have := hφ u
    rw [h0, LinearMap.zero_apply] at this
    exact hdot this.symm
  have hsurj : ran φ = ⊤ := by
    have hle := dL (ran φ)
    rw [dS] at hle
    have hpos : 0 < dK K (ran φ) := by
      rw [Module.finrank_pos_iff]
      have ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
        by_contra! hall; exact hne (LinearMap.ext hall)
      exact ⟨⟨φ x, x, rfl⟩, ⟨0, 0, map_zero φ⟩, λ heq ↦ hx (ca Subtype.val heq)⟩
    exact Submodule.eq_top_of_finrank_eq (by rw [dS]; omega)
  have hker_dim : dK K (ker φ) = 2 := by
    have hrt := rN φ
    rw [hsurj, finrank_top, dS, fr3] at hrt
    omega
  let bker : Module.Basis (Fin 2) K (ker φ) :=
    (Module.finBasisOfFinrankEq K (ker φ) hker_dim)
  let vecs : Fin 3 → (V3 K) := ![u, (bker 0).1, (bker 1).1]
  have hli : LinearIndependent K vecs := by
    rw [LI]
    intro c hc
    have hφc := ca φ hc
    rw [map_sum] at hφc
    simp only [sum3, map_smul, vecs, row0, row1,
      row2, hdC, tlC, smE, map_zero] at hφc
    have hb0 : φ (bker 0).1 = 0 := (bker 0).2
    have hb1 : φ (bker 1).1 = 0 := (bker 1).2
    rw [hb0, hb1, mul_zero, mul_zero, addZ, addZ, hφ u] at hφc
    have hc0 : c 0 = 0 := (mulZ.1 hφc).resolve_right hdot
    simp only [sum3, vecs, row0, row1,
      row2, hdC, tlC, hc0, zSm, zAdd] at hc
    have hcomb : c 1 • bker 0 + c 2 • bker 1 = 0 := sB hc
    have hli2 := bker.linearIndependent
    rw [LI] at hli2
    have hc12 := hli2 ![c 1, c 2] (by simpa [sum2] using hcomb)
    intro i
    fin_cases i
    · exact hc0
    · exact hc12 0
    · exact hc12 1
  let b : Module.Basis (Fin 3) K (V3 K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [cfN, fr3])
  obtain ⟨g, hg⟩ := gl3_of_basis b
  refine ⟨g, ?_⟩
  apply meV
  intro x
  have hbasis_eq : ∀ i : Fin 3,
      (g.1 * rO u v * g.2).mulVec (eV i 1) =
        ((d3 v u) • E00).mulVec (eV i 1) := by
    intro i
    have hgi : g.2.mulVec (eV i 1) = vecs i := by simpa [b] using hg i
    have hg12 (w : V3 K) : g.1.mulVec (g.2.mulVec w) = w := by
      rw [mV, g.val_inv, iV]
    rw [← mV, ← mV, hgi, rmV, vS]
    fin_cases i
    · have hu0 : g.1.mulVec u = eV 0 1 := by
        have h0 := ca g.1.mulVec (hg 0)
        rw [hg12] at h0
        simpa [b, vecs] using h0.symm
      change d3 v u • g.1.mulVec u = ((d3 v u) • E00).mulVec (eV 0 1)
      rw [hu0]
      ext r
      simp [E00, rO, mv, dotProduct, eA, d3]
    · have h0 : d3 v (bker 0).1 = 0 := by rw [← hφ]; exact (bker 0).2
      change d3 v (bker 0).1 • g.1.mulVec u = ((d3 v u) • E00).mulVec (eV 1 1)
      rw [h0, zSm]
      ext r
      simp [E00, rO, mv, dotProduct, eA]
    · have h0 : d3 v (bker 1).1 = 0 := by rw [← hφ]; exact (bker 1).2
      change d3 v (bker 1).1 • g.1.mulVec u = ((d3 v u) • E00).mulVec (eV 2 1)
      rw [h0, zSm]
      ext r
      simp [E00, rO, mv, dotProduct, eA]
  have hx : x = ∑ i : Fin 3, x i • (eV i (1 : K) : V3 K) := by
    ext j; simp [eA]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [vU, vU]
  refine sQ rfl λ i _ ↦ ?_
  rw [vS, vS, hbasis_eq]

lemma exists_conj_E02 {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hdot : d3 v u = 0) :
    ∃ g : GL (Fin 3) K, g.1 * rO u v * g.2 = E02 := by
  classical
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hne : φ ≠ 0 := by
    intro h0
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
    have := hφ (eV j 1)
    rw [h0, LinearMap.zero_apply] at this
    simp [d3, eA] at this
    exact hj this.symm
  have ⟨w2', hw2'⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  let w2 : Fin 3 → K := (φ w2')⁻¹ • w2'
  have hw2 : φ w2 = 1 := by simp [w2, map_smul, mI hw2']
  have hsurj : ran φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y; exact ⟨y • w2, by simp [map_smul, hw2]⟩
  have hker_dim : dK K (ker φ) = 2 := by
    have hrt := rN φ
    rw [hsurj, finrank_top, dS, fr3] at hrt
    omega
  have hu_ker : u ∈ ker φ := by rw [iK, hφ, hdot]
  -- Pick `w1 ∈ ker φ` not in `K • u`
  have ⟨w1, hw1_ker, hw1_not⟩ : ∃ w1 ∈ ker φ, ∀ c : K, w1 ≠ c • u := by
    by_contra! hall
    have hle : ker φ ≤ span K {u} := by
      intro x hx
      obtain ⟨c, rfl⟩ := hall x hx
      exact sM _ _ (iS rfl)
    have hfin := dM hle
    rw [hker_dim] at hfin
    have h1 : dK K (span K ({u} : Set (V3 K))) ≤ 1 := by
      simpa using finrank_span_le_card ({u} : Set (V3 K))
    omega
  let vecs : Fin 3 → (V3 K) := ![u, w1, w2]
  have hli : LinearIndependent K vecs := by
    rw [LI]
    intro c hc
    have hφc := ca φ hc
    rw [map_sum] at hφc
    simp only [sum3, map_smul, vecs, row0, row1,
      row2, hdC, tlC, smE, map_zero,
      iK.mp hu_ker, iK.mp hw1_ker, hw2, mul_zero, zAdd,
      mulI] at hφc
    simp only [sum3, vecs, row0, row1,
      row2, hdC, tlC, hφc, zSm, addZ] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hw1_not (-(c 1)⁻¹ * c 0)
      have h' : c 1 • w1 = -(c 0 • u) := eN hc
      calc w1 = (c 1)⁻¹ • (c 1 • w1) := by rw [smS, mI h1, iSm]
        _ = (c 1)⁻¹ • (-(c 0 • u)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • u := by rw [smul_neg, smS]; simp [neg_mul]
    rw [hc1, zSm, addZ] at hc
    have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hu
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) K (V3 K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [cfN, fr3])
  obtain ⟨g, hg⟩ := gl3_of_basis b
  refine ⟨g, ?_⟩
  apply meV
  intro x
  have hbasis_eq : ∀ i : Fin 3,
      (g.1 * rO u v * g.2).mulVec (eV i 1) = E02.mulVec (eV i 1) := by
    intro i
    have hgi : g.2.mulVec (eV i 1) = vecs i := by simpa [b] using hg i
    have hg12 (w : V3 K) : g.1.mulVec (g.2.mulVec w) = w := by
      rw [mV, g.val_inv, iV]
    rw [← mV, ← mV, hgi, rmV, vS]
    fin_cases i
    · change d3 v u • g.1.mulVec u = E02.mulVec (eV 0 1)
      rw [hdot, zSm]
      ext r
      simp [E02, rO, mv, dotProduct, eA]
    · have h0 : d3 v w1 = 0 := by rw [← hφ]; exact iK.mp hw1_ker
      change d3 v w1 • g.1.mulVec u = E02.mulVec (eV 1 1)
      rw [h0, zSm]
      ext r
      simp [E02, rO, mv, dotProduct, eA]
    · have h1 : d3 v w2 = 1 := by rw [← hφ]; exact hw2
      have hu0 : g.1.mulVec u = eV 0 1 := by
        have h0 := ca g.1.mulVec (hg 0)
        rw [hg12] at h0
        simpa [b, vecs] using h0.symm
      change d3 v w2 • g.1.mulVec u = E02.mulVec (eV 2 1)
      rw [h1, iSm, hu0]
      ext r
      simp [E02, rO, mv, dotProduct, eA]
  have hx : x = ∑ i : Fin 3, x i • (eV i (1 : K) : V3 K) := by
    ext j; simp [eA]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [vU, vU]
  refine sQ rfl λ i _ ↦ ?_
  rw [vS, vS, hbasis_eq]

lemma erF {M : M3 K}
    (h : dK K (ran M.mulVecLin) = 1) :
    ∃ u v : Fin 3 → K, u ≠ 0 ∧ v ≠ 0 ∧ M = rO u v := by
  classical
  have hpos : 0 < dK K (ran M.mulVecLin) := by omega
  obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := (dP (R := K)).mp hpos
  have hu : u ≠ 0 := λ h0 ↦ hu_ne (sB h0)
  have hspan : span K ({u} : Set (V3 K)) = ran M.mulVecLin := by
    apply sT
    · rw [lL]; exact hu_mem
    · rw [finrank_span_singleton hu, h]
  have hcol : ∀ j : Fin 3, ∃ c : K, M.mulVec (eV j 1) = c • u := by
    intro j
    have hmem : M.mulVec (eV j 1) ∈ span K ({u} : Set (V3 K)) := by
      rw [hspan]; exact ⟨eV j 1, rfl⟩
    obtain ⟨c, hc⟩ := iL.mp hmem
    exact ⟨c, hc.symm⟩
  choose v hv using hcol
  have hM : M = rO u v := by
    ext i j
    have h1 := cf (hv j) i
    simp only [mv, dotProduct, eA, mul_ite, mulI, mul_zero,
      sum_ite_eq', iU, ↓reduceIte, sA, smE] at h1
    simp only [rO, oA]
    rw [h1, mulC]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hM0 : M = 0 := by rw [hM, hv0]; ext i j; simp [rO]
    rw [hM0] at h
    have h0 : ran (0 : M3 K).mulVecLin = ⊥ := by
      ext x; simp
    rw [h0, finrank_bot] at h
    omega
  exact ⟨u, v, hu, hv_ne, hM⟩

/-- If `A` is non-scalar and `{1, A, A^2}` is linearly dependent, then `IsDeg2 A`. -/
lemma isDeg2_of_sq_mem_span {A : M3 K} (hns : ¬ IS A) {t s : K}
    (hsq : A ^ 2 = t • A + s • 1) : D2 A := by
  classical
  -- First show `A` has an eigenvalue `λ ∈ K` (since dim K^3 = 3 is odd, a 2D A-invariant subspace
  -- and another 2D A-invariant subspace intersect in a 1D A-invariant subspace!).
  have heig : ∃ μ : K, ∃ w : Fin 3 → K, w ≠ 0 ∧ A.mulVec w = μ • w := by
    by_contra! hno
    have hinv (x : V3 K) : ∀ y ∈ span K ({x, A.mulVec x} : Set (V3 K)),
        A.mulVec y ∈ span K ({x, A.mulVec x} : Set (V3 K)) := by
      intro y hy
      rw [iT] at hy ⊢
      obtain ⟨a, b, rfl⟩ := hy
      refine ⟨b * s, a + b * t, ?_⟩
      have hA2 : A.mulVec (A.mulVec x) = (A ^ 2).mulVec x := by rw [sq, mV]
      rw [vA, vS, vS, hA2, hsq,
        aV, uV, uV, iV]
      ext i; simp; ring
    have hdim2 (x : V3 K) (hx : x ≠ 0) :
        dK K (span K ({x, A.mulVec x} : Set (V3 K))) = 2 := by
      have hli : LinearIndependent K ![x, A.mulVec x] := by
        rw [LI]
        intro c hc
        simp only [sum2, row0, row1] at hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          apply hno (-(c 1)⁻¹ * c 0) x hx
          have h' : c 1 • A.mulVec x = -(c 0 • x) := eN hc
          calc A.mulVec x = (c 1)⁻¹ • (c 1 • A.mulVec x) := by
                rw [smS, mI h1, iSm]
            _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smS]; simp [neg_mul]
        rw [hc1, zSm, addZ] at hc
        have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hx
        intro i; fin_cases i <;> assumption
      have hset : ({x, A.mulVec x} : Set (V3 K)) = Set.range ![x, A.mulVec x] := by
        ext y; simp [Fin.exists_fin_two, or_comm]
      rw [hset, finrank_span_eq_card hli, cfN]
    let x1 : Fin 3 → K := eV 0 1
    have hx1 : x1 ≠ 0 := by intro h; simpa [x1] using cf h 0
    let S1 := span K ({x1, A.mulVec x1} : Set (V3 K))
    have hS1 : dK K S1 = 2 := hdim2 x1 hx1
    have hne_top : S1 ≠ ⊤ := by
      intro htop; rw [htop, finrank_top, fr3] at hS1; omega
    obtain ⟨x2, hx2_not⟩ : ∃ x2, x2 ∉ S1 := by
      by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    have hx2 : x2 ≠ 0 := λ h0 ↦ hx2_not (h0 ▸ S1.zero_mem)
    let S2 := span K ({x2, A.mulVec x2} : Set (V3 K))
    have hS2 : dK K S2 = 2 := hdim2 x2 hx2
    have hsup : dK K (S1 ⊔ S2 : Submodule K (V3 K)) ≤ 3 := by
      simpa [fr3] using dL (S1 ⊔ S2)
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
    have hinf_pos : 0 < dK K (S1 ⊓ S2 : Submodule K (V3 K)) := by omega
    have hinf_le : dK K (S1 ⊓ S2 : Submodule K (V3 K)) ≤ 1 := by
      have hlt : S1 ⊓ S2 < S2 := lt_of_le_of_ne inf_le_right λ heq ↦ by
        have hx2_S2 : x2 ∈ S2 := iS (Set.mem_insert x2 _)
        have hx2_inf : x2 ∈ S1 ⊓ S2 := heq.symm ▸ hx2_S2
        exact hx2_not hx2_inf.1
      have hlt' := dT hlt
      omega
    obtain ⟨⟨w, hw⟩, hw_ne⟩ := (dP (R := K)).mp hinf_pos
    have hw0 : w ≠ 0 := λ h0 ↦ hw_ne (sB h0)
    have hAw : A.mulVec w ∈ S1 ⊓ S2 := ⟨hinv x1 w hw.1, hinv x2 w hw.2⟩
    have hspan_w : span K ({w} : Set (V3 K)) = S1 ⊓ S2 := by
      apply sT
      · rw [lL]; exact hw
      · rw [finrank_span_singleton hw0]; omega
    have hmem : A.mulVec w ∈ span K ({w} : Set (V3 K)) := hspan_w ▸ hAw
    obtain ⟨μ, hμ⟩ := iL.mp hmem
    exact hno μ w hw0 hμ.symm
  -- Now shift by eigenvalue `μ`: `B = A - μ • 1` satisfies `B * (B - (t - 2μ) • 1) = 0`.
  obtain ⟨μ, w, hw0, hAw⟩ := heig
  have hquad : μ ^ 2 = t * μ + s := by
    have h1 : (A ^ 2).mulVec w = (μ ^ 2) • w := by
      rw [sq, ← mV, hAw, vS, hAw, smS, ← sq]
    have h2 : (A ^ 2).mulVec w = (t * μ + s) • w := by
      rw [hsq, aV, uV, uV, iV,
        hAw, smS, ← aS]
    have h3 : (μ ^ 2 - (t * μ + s)) • w = 0 := by
      rw [sub_smul, ← h1, ← h2, subS]
    exact subZ.1 ((smZ.1 h3).resolve_right hw0)
  let B : M3 K := A - μ • 1
  let δ : K := t - (μ + μ)
  have hB_eq : B * (B - δ • 1) = 0 := by
    have hB2 : B ^ 2 = δ • B := by
      have hs : s = μ * μ - t * μ := by linear_combination -hquad
      ext i j
      have hsq_ij := cf (cf hsq i) j
      simp only [B, δ, sq, mA, Matrix.sub_apply, Matrix.add_apply, sC,
        Matrix.one_apply, smE] at hsq_ij ⊢
      simp only [sub_mul, mul_sub, uS, uA,
        mul_ite, ite_mul, mul_zero, zMul, mulI, iMul, sum_ite_eq,
        sum_ite_eq', iU, ↓reduceIte]
      rw [hsq_ij, hs]
      split_ifs <;> ring
    rw [mul_sub, ← sq, hB2, msC, mulI, subS]
  have hB_ne : B ≠ 0 := λ h0 ↦ hns ⟨μ, eq_of_sub_eq_zero h0⟩
  have hBδ_ne : B - δ • 1 ≠ 0 := λ h0 ↦ hns ⟨μ + δ, by
    have : A = (μ + δ) • 1 := by
      have h1 : A - μ • 1 = δ • 1 := eq_of_sub_eq_zero h0
      rw [aS]; exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, addC] using h1)
    exact this⟩
  have hrank_add : dK K (ran B.mulVecLin) +
      dK K (ran (B - δ • 1).mulVecLin) ≤ 3 := by
    have hle : ran (B - δ • 1).mulVecLin ≤ ker B.mulVecLin := by
      rintro y ⟨x, rfl⟩
      rw [iK, vT, vT,
        mV, hB_eq, zMv]
    have hrt := rN B.mulVecLin
    rw [fr3] at hrt
    have hmono := dM hle
    omega
  have hpos1 : 0 < dK K (ran B.mulVecLin) := by
    rw [dP]
    have ⟨x, hx⟩ : ∃ x, B.mulVec x ≠ 0 := by
      by_contra! hall; exact hB_ne (meV λ x ↦ by simp [hall x])
    exact ⟨⟨B.mulVec x, x, rfl⟩, λ h0 ↦ hx (ca Subtype.val h0)⟩
  have hpos2 : 0 < dK K (ran (B - δ • 1).mulVecLin) := by
    rw [dP]
    have ⟨x, hx⟩ : ∃ x, (B - δ • 1).mulVec x ≠ 0 := by
      by_contra! hall; exact hBδ_ne (meV λ x ↦ by simp [hall x])
    exact ⟨⟨(B - δ • 1).mulVec x, x, rfl⟩, λ h0 ↦ hx (ca Subtype.val h0)⟩
  have hcases : dK K (ran B.mulVecLin) = 1 ∨
      dK K (ran (B - δ • 1).mulVecLin) = 1 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨u, v, hu, hv, hBuv⟩ := erF h1
    exact ⟨μ, u, v, hu, hv, by rw [← hBuv]; simp [B]⟩
  · obtain ⟨u, v, hu, hv, hBuv⟩ := erF h2
    exact ⟨μ + δ, u, v, hu, hv, by
      rw [← hBuv, aS]
      simp only [B]; abel⟩

lemma liP {A : M3 K} (hreg : IR A) :
    LinearIndependent K ![(1 : M3 K), A, A ^ 2] := by
  rw [LI]
  intro c hc
  simp only [sum3, row0, row1, row2,
    hdC, tlC] at hc
  have hc2 : c 2 = 0 := by
    by_contra h2
    apply hreg.2
    refine isDeg2_of_sq_mem_span hreg.1 (t := -(c 2)⁻¹ * c 1) (s := -(c 2)⁻¹ * c 0) ?_
    have h' : c 2 • A ^ 2 = -(c 0 • (1 : M3 K) + c 1 • A) := eN hc
    calc A ^ 2 = (c 2)⁻¹ • (c 2 • A ^ 2) := by rw [smS, mI h2, iSm]
      _ = (c 2)⁻¹ • (-(c 0 • (1 : M3 K) + c 1 • A)) := by rw [h']
      _ = (-(c 2)⁻¹ * c 1) • A + (-(c 2)⁻¹ * c 0) • (1 : M3 K) := by
          rw [smul_neg, sD, smS, smS]; simp only [neg_mul, neg_smul]; abel
  rw [hc2, zSm, addZ] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hreg.1
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have h' : c 1 • A = -(c 0 • (1 : M3 K)) := eN hc
    calc A = (c 1)⁻¹ • (c 1 • A) := by rw [smS, mI h1, iSm]
      _ = (c 1)⁻¹ • (-(c 0 • (1 : M3 K))) := by rw [h']
      _ = (-(c 1)⁻¹ * c 0) • (1 : M3 K) := by rw [smul_neg, smS]; simp [neg_mul]
  rw [hc1, zSm, addZ] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have h10 : (1 : M3 K) = 0 := (smZ.1 hc).resolve_left h0
    exact one_ne_zero h10
  intro i; fin_cases i <;> assumption

lemma finrank_polySub_of_regular {A : M3 K} (hreg : IR A) :
    dK K (pS A) = 3 := by
  have hli := liP hreg
  have hset : ({(1 : M3 K), A, A ^ 2} : Set (M3 K)) = Set.range ![(1 : M3 K), A, A ^ 2] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [pS, hset, finrank_span_eq_card hli, cfN]

/-- Every regular `3 × 3` matrix has a cyclic vector `v` (so `{v, A v, A^2 v}` is a basis). -/
lemma exists_cyclic_of_regular {A : M3 K} (hreg : IR A) :
    ∃ v : Fin 3 → K, LinearIndependent K ![v, A.mulVec v, (A ^ 2).mulVec v] := by
  classical
  -- First check if `A` has an eigenvalue `μ`.
  by_cases heig : ∃ μ : K, ∃ u : Fin 3 → K, u ≠ 0 ∧ A.mulVec u = μ • u
  · obtain ⟨μ, u, hu0, hAu⟩ := heig
    -- Shift to `B = A - μ • 1` (which is still regular and has `B u = 0`).
    let B : M3 K := A - μ • 1
    have hBreg : IR B := by
      refine ⟨λ ⟨c, hc⟩ ↦ hreg.1 ⟨c + μ, by rw [aS]; exact eq_add_of_sub_eq hc⟩,
        λ ⟨c, x, y, hx, hy, hc⟩ ↦ hreg.2 ⟨c + μ, x, y, hx, hy, by
          rw [aS]; calc A = B + μ • 1 := (sub_add_cancel A (μ • 1)).symm
            _ = (c • 1 + rO x y) + μ • 1 := by rw [hc]
            _ = c • 1 + μ • 1 + rO x y := by abel⟩⟩
    suffices ∃ v : Fin 3 → K, LinearIndependent K ![v, B.mulVec v, (B ^ 2).mulVec v] by
      obtain ⟨v, hli⟩ := this
      refine ⟨v, ?_⟩
      rw [LI] at hli ⊢
      intro c hc
      simp only [sum3, row0, row1, row2,
        hdC, tlC] at hc
      have hAv : ∀ w, A.mulVec w = B.mulVec w + μ • w := λ w ↦ by
        simp [B, sV, uV]
      have hA2v : (A ^ 2).mulVec v = (B ^ 2).mulVec v + (μ + μ) • B.mulVec v + (μ * μ) • v := by
        rw [sq, ← mV, hAv v, vA, vS,
          hAv (B.mulVec v), hAv v, mV, ← sq, sD, smS, aS]
        abel
      rw [hAv v, hA2v] at hc
      have hcomb : (c 0 + c 1 * μ + c 2 * (μ * μ)) • v +
          (c 1 + c 2 * (μ + μ)) • B.mulVec v + c 2 • (B ^ 2).mulVec v = 0 := by
        rw [← hc]
        simp only [sD, smS, aS, mD]
        abel
      have h012 := hli ![c 0 + c 1 * μ + c 2 * (μ * μ), c 1 + c 2 * (μ + μ), c 2] (by
        simpa [sum3] using hcomb)
      have h2 : c 2 = 0 := h012 2
      have h1 : c 1 = 0 := by have := h012 1; simp [h2] at this; exact this
      have h0 : c 0 = 0 := by have := h012 0; simp [h1, h2] at this; exact this
      intro i; fin_cases i <;> assumption
    -- Now `B` is regular and `B.mulVec u = 0`, `u ≠ 0`.
    have hBu : B.mulVec u = 0 := by
      simp [B, sV, uV, hAu]
    have hker_pos : 0 < dK K (ker B.mulVecLin) :=
      (dP (R := K)).mpr ⟨⟨u, hBu⟩, λ h ↦ hu0 (ca Subtype.val h)⟩
    have hrank_lt3 : dK K (ran B.mulVecLin) ≤ 2 := by
      have hrt := rN B.mulVecLin
      rw [fr3] at hrt; omega
    have hrank_ne0 : dK K (ran B.mulVecLin) ≠ 0 := by
      intro h0
      have hB0 : B = 0 := meV λ x ↦ by
        have hmem : B.mulVec x ∈ ran B.mulVecLin := ⟨x, rfl⟩
        have hbot : ran B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
        rw [hbot, Submodule.mem_bot] at hmem; simpa using hmem
      exact hBreg.1 ⟨0, by simpa using hB0⟩
    have hrank_ne1 : dK K (ran B.mulVecLin) ≠ 1 := by
      intro h1
      obtain ⟨x, y, hx, hy, hBxy⟩ := erF h1
      exact hBreg.2 ⟨0, x, y, hx, hy, by simpa using hBxy⟩
    have hrank2 : dK K (ran B.mulVecLin) = 2 := by omega
    have hker1 : dK K (ker B.mulVecLin) = 1 := by
      have hrt := rN B.mulVecLin
      rw [fr3, hrank2] at hrt; omega
    have hker_eq : ker B.mulVecLin = span K ({u} : Set (V3 K)) := by
      apply (sT _ _).symm
      · rw [lL]; exact hBu
      · rw [finrank_span_singleton hu0, hker1]
    by_cases hu_mem : u ∈ ran B.mulVecLin
    · -- Case 1: `ker B ⊆ im B`
      obtain ⟨z, hz⟩ := hu_mem
      change B.mulVec z = u at hz
      have hB2_ne : B ^ 2 ≠ 0 := by
        intro h0
        exact hBreg.2 (isDeg2_of_sq_mem_span hBreg.1 (t := 0) (s := 0) (by simpa using h0))
      -- Check if `B ^ 3 = 0`:
      by_cases hB3 : B * B ^ 2 = 0
      · obtain ⟨v, hv⟩ : ∃ v, (B ^ 2).mulVec v ≠ 0 := by
          by_contra! hall; exact hB2_ne (meV λ x ↦ by simp [hall x])
        refine ⟨v, ?_⟩
        rw [LI]
        intro c hc
        simp only [sum3, row0, row1, row2,
          hdC, tlC] at hc
        have hB2_mul : (B ^ 2).mulVec (c 0 • v + c 1 • B.mulVec v + c 2 • (B ^ 2).mulVec v) = 0 := by
          rw [hc, mvZ]
        have hB3_0 : (B ^ 2 * B) = 0 := by rw [sq, mulA, ← sq]; exact hB3
        have hB4_0 : (B ^ 2 * B ^ 2) = 0 := by
          calc B ^ 2 * B ^ 2 = (B ^ 2 * B) * B := by simp only [sq, mulA]
            _ = 0 := by rw [hB3_0, zMul]
        have hB2B : (B ^ 2).mulVec (B.mulVec v) = 0 := by
          rw [mV, hB3_0, zMv]
        have hB2B2 : (B ^ 2).mulVec ((B ^ 2).mulVec v) = 0 := by
          rw [mV, hB4_0, zMv]
        rw [vA, vA, vS, vS,
          vS, hB2B, hB2B2, smul_zero, smul_zero, addZ, addZ] at hB2_mul
        have hc0 : c 0 = 0 := (smZ.1 hB2_mul).resolve_right hv
        rw [hc0, zSm, zAdd] at hc
        have hB1_mul : B.mulVec (c 1 • B.mulVec v + c 2 • (B ^ 2).mulVec v) = 0 := by
          rw [hc, mvZ]
        have hBB2 : B.mulVec ((B ^ 2).mulVec v) = 0 := by
          rw [mV, hB3, zMv]
        have hBB : B.mulVec (B.mulVec v) = (B ^ 2).mulVec v := by rw [sq, mV]
        rw [vA, vS, vS, hBB, hBB2, smul_zero,
          addZ] at hB1_mul
        have hc1 : c 1 = 0 := (smZ.1 hB1_mul).resolve_right hv
        rw [hc1, zSm, zAdd] at hc
        have hc2 : c 2 = 0 := (smZ.1 hc).resolve_right hv
        intro i; fin_cases i <;> assumption
      · -- `B * B^2 ≠ 0`: `im(B^2)` is 1D and `B` acts on it by a nonzero scalar `ν ≠ 0`!
        have hB2_rank : dK K (ran (B ^ 2).mulVecLin) = 1 := by
          have hle : ran (B ^ 2).mulVecLin ≤ ran B.mulVecLin := by
            rintro y ⟨x, rfl⟩; exact ⟨B.mulVec x, by simp [sq, mV]⟩
          have hlt : ran (B ^ 2).mulVecLin < ran B.mulVecLin := by
            apply lt_of_le_of_ne hle
            intro heq
            have hker_eq2 : ker (B ^ 2).mulVecLin = ker B.mulVecLin := by
              apply (sT _ _).symm
              · intro x hx
                rw [iK, vT, sq, ← mV]
                change B.mulVec x = 0 at hx; rw [hx, mvZ]
              · have h1 := rN (B ^ 2).mulVecLin
                have h2 := rN B.mulVecLin
                rw [heq] at h1; omega
            have hz_ker : z ∈ ker (B ^ 2).mulVecLin := by
              rw [iK, vT, sq, ← mV, hz, hBu]
            rw [hker_eq2] at hz_ker
            exact hu0 (hz.symm.trans hz_ker)
          have hpos : 0 < dK K (ran (B ^ 2).mulVecLin) := by
            rw [dP]
            have ⟨x, hx⟩ : ∃ x, (B ^ 2).mulVec x ≠ 0 := by
              by_contra! hall; exact hB2_ne (meV λ x ↦ by simp [hall x])
            exact ⟨⟨(B ^ 2).mulVec x, x, rfl⟩, λ h ↦ hx (ca Subtype.val h)⟩
          have hlt' := dT hlt
          omega
        obtain ⟨⟨w, hw_mem⟩, hw_ne⟩ := (dP (R := K)).mp
          (show 0 < dK K (ran (B ^ 2).mulVecLin) by omega)
        have hw0 : w ≠ 0 := λ h ↦ hw_ne (sB h)
        have hspan_w : span K ({w} : Set (V3 K)) = ran (B ^ 2).mulVecLin := by
          apply sT
          · rw [lL]; exact hw_mem
          · rw [finrank_span_singleton hw0, hB2_rank]
        have hBw_mem : B.mulVec w ∈ span K ({w} : Set (V3 K)) := by
          rw [hspan_w]
          obtain ⟨x, rfl⟩ := hw_mem
          exact ⟨B.mulVec x, by simp [sq, mV]⟩
        obtain ⟨ν, hν⟩ := iL.mp hBw_mem
        have hν0 : ν ≠ 0 := by
          intro h0
          apply hB3
          apply meV
          intro x
          have hx : (B ^ 2).mulVec x ∈ span K ({w} : Set (V3 K)) := by
            rw [hspan_w]; exact ⟨x, rfl⟩
          obtain ⟨a, ha⟩ := iL.mp hx
          rw [← mV, ← ha, vS, ← hν, h0, zSm, smul_zero,
            zMv]
        -- Now `z + w` is cyclic: `B(z + w) = u + ν w`, `B^2(z + w) = ν^2 w`!
        refine ⟨z + w, ?_⟩
        rw [LI]
        intro c hc
        simp only [sum3, row0, row1, row2,
          hdC, tlC] at hc
        have hBzw : B.mulVec (z + w) = u + ν • w := by
          rw [vA, hz, ← hν]
        have hB2zw : (B ^ 2).mulVec (z + w) = (ν * ν) • w := by
          rw [sq, ← mV, hBzw, vA, hBu, zAdd,
            vS, ← hν, smS]
        rw [hBzw, hB2zw] at hc
        -- Apply `B` to `hc`: `c 0 • (u + ν w) + c 1 • (ν^2 w) + c 2 • (ν^3 w) = 0`,
        -- and `u, w` are linearly independent since `B u = 0` while `B w = ν w ≠ 0`!
        have huw_li : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          have hB' := ca B.mulVec hab
          rw [vA, vS, vS, hBu, smul_zero,
            zAdd, ← hν, smS, mvZ] at hB'
          have hb : b = 0 := by
            have := (smZ.1 hB').resolve_right hw0
            exact (mulZ.1 this).resolve_right hν0
          rw [hb, zSm, addZ] at hab
          exact ⟨(smZ.1 hab).resolve_right hu0, hb⟩
        have hB_hc := ca B.mulVec hc
        simp only [vA, vS, hBzw, hBu, ← hν, smul_zero, zAdd,
          smS, mvZ] at hB_hc
        have hB_hc' : c 0 • u + (c 0 * ν + c 1 * (ν * ν) + c 2 * (ν * ν * ν)) • w = 0 := by
          rw [← hB_hc]; simp only [sD, smS, aS, mulA]; abel
        have hc0 : c 0 = 0 := (huw_li _ _ hB_hc').1
        rw [hc0, zSm, zAdd] at hc
        have hc' : c 1 • u + (c 1 * ν + c 2 * (ν * ν)) • w = 0 := by
          rw [← hc]; simp only [sD, smS, aS]; abel
        have ⟨hc1, h2⟩ := huw_li _ _ hc'
        have hc2 : c 2 = 0 := by
          rw [hc1, zMul, zAdd] at h2
          exact (mulZ.1 h2).resolve_right (mZ hν0 hν0)
        intro i; fin_cases i <;> assumption
    · -- Case 2: `u ∉ im B`, so `K^3 = span{u} ⊕ im B` and `B` is injective on `im B`!
      have hB_inj_im : ∀ x ∈ ran B.mulVecLin, B.mulVec x = 0 → x = 0 := by
        intro x hx hBx
        have hxker : x ∈ span K ({u} : Set (V3 K)) := hker_eq ▸ hBx
        obtain ⟨a, rfl⟩ := iL.mp hxker
        by_cases ha : a = 0
        · simp [ha]
        · exfalso; apply hu_mem
          have := sM _ a⁻¹ hx
          simpa [smS, mI ha] using this
      -- If `B` is scalar on `im B`, then `B - μ' I` has rank 1, contradicting `IsRegular B`!
      have ⟨w, hw_im, hw_li⟩ : ∃ w ∈ ran B.mulVecLin,
          LinearIndependent K ![w, B.mulVec w] := by
        by_contra! hall
        -- Every `w ∈ im B` is an eigenvector of `B`! Since `dim(im B) = 2`, `B` is scalar on `im B`!
        let bIm : Module.Basis (Fin 2) K (ran B.mulVecLin) :=
          Module.finBasisOfFinrankEq K (ran B.mulVecLin) hrank2
        have hscal (x : V3 K) (hx : x ∈ ran B.mulVecLin) (hx0 : x ≠ 0) :
            ∃ ν : K, B.mulVec x = ν • x := by
          have hdep := hall x hx
          rw [LI] at hdep
          push_neg at hdep
          obtain ⟨c, hc, j, hj⟩ := hdep
          simp only [sum2, row0, row1,
            hdC] at hc
          have hc1 : c 1 ≠ 0 := by
            intro h1
            rw [h1, zSm, addZ] at hc
            have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hx0
            fin_cases j <;> contradiction
          refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
          have h' : c 1 • B.mulVec x = -(c 0 • x) := eN hc
          calc B.mulVec x = (c 1)⁻¹ • (c 1 • B.mulVec x) := by
                rw [smS, mI hc1, iSm]
            _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smS]; simp [neg_mul]
        have hb0_ne : (bIm 0).1 ≠ 0 := λ h ↦ bIm.ne_zero 0 (sB h)
        have hb1_ne : (bIm 1).1 ≠ 0 := λ h ↦ bIm.ne_zero 1 (sB h)
        have hb01_ne : (bIm 0).1 + (bIm 1).1 ≠ 0 := by
          intro h
          have h0 : bIm 0 + bIm 1 = 0 := sB h
          have hli := bIm.linearIndependent
          rw [LI] at hli
          have := hli ![1, 1] (by simpa [sum2] using h0) 0
          exact one_ne_zero this
        obtain ⟨ν0, hν0⟩ := hscal (bIm 0).1 (bIm 0).2 hb0_ne
        obtain ⟨ν1, hν1⟩ := hscal (bIm 1).1 (bIm 1).2 hb1_ne
        obtain ⟨ν2, hν2⟩ := hscal ((bIm 0).1 + (bIm 1).1) (aI _ (bIm 0).2 (bIm 1).2) hb01_ne
        have hν01 : ν0 = ν1 := by
          have h1 : (ν0 - ν2) • (bIm 0).1 + (ν1 - ν2) • (bIm 1).1 = 0 := by
            have hadd : B.mulVec ((bIm 0).1 + (bIm 1).1) = ν0 • (bIm 0).1 + ν1 • (bIm 1).1 := by
              rw [vA, hν0, hν1]
            rw [hν2, sD] at hadd
            calc (ν0 - ν2) • (bIm 0).1 + (ν1 - ν2) • (bIm 1).1
                = (ν0 • (bIm 0).1 + ν1 • (bIm 1).1) - (ν2 • (bIm 0).1 + ν2 • (bIm 1).1) := by
                    simp only [sub_smul]; abel
              _ = 0 := subZ.2 hadd.symm
          have hli := bIm.linearIndependent
          rw [LI] at hli
          have h01 := hli ![ν0 - ν2, ν1 - ν2] (sB (by simpa [sum2] using h1))
          have e0 : ν0 - ν2 = 0 := h01 0
          have e1 : ν1 - ν2 = 0 := h01 1
          exact (subZ.1 e0).trans (subZ.1 e1).symm
        -- Thus `B * (B - ν0 • 1) = 0`, contradicting `IsRegular B`!
        have hsq : B ^ 2 = ν0 • B + (0 : K) • (1 : M3 K) := by
          apply meV
          intro x
          have hBx : B.mulVec x ∈ ran B.mulVecLin := ⟨x, rfl⟩
          have hrepr := bIm.sum_repr ⟨B.mulVec x, hBx⟩
          let a0 := bIm.repr ⟨B.mulVec x, hBx⟩ 0
          let a1 := bIm.repr ⟨B.mulVec x, hBx⟩ 1
          have hBx_eq : B.mulVec x = a0 • (bIm 0).1 + a1 • (bIm 1).1 := by
            have := ca Subtype.val hrepr
            simp only [sum2, Submodule.coe_add, Submodule.coe_smul] at this
            exact this.symm
          rw [sq, ← mV, hBx_eq, vA, vS,
            vS, hν0, hν1, ← hν01, zSm, addZ, uV,
            hBx_eq, sD, smS, smS, smS, smS,
            mulC a0 ν0, mulC a1 ν0]
        exact hBreg.2 (isDeg2_of_sq_mem_span hBreg.1 hsq)
      -- Now `v = u + w` is cyclic for `B`!
      refine ⟨u + w, ?_⟩
      rw [LI]
      intro c hc
      simp only [sum3, row0, row1, row2,
        hdC, tlC] at hc
      have hBuw : B.mulVec (u + w) = B.mulVec w := by rw [vA, hBu, zAdd]
      have hB2uw : (B ^ 2).mulVec (u + w) = (B ^ 2).mulVec w := by
        rw [sq, ← mV, hBuw, mV, ← sq]
      rw [hBuw, hB2uw] at hc
      have hcomb_im : c 0 • w + c 1 • B.mulVec w + c 2 • (B ^ 2).mulVec w ∈
          ran B.mulVecLin := by
        refine aI _ (aI _ (sM _ _ hw_im)
          (sM _ _ ⟨w, rfl⟩)) (sM _ _ ⟨B.mulVec w, by simp [sq, mV]⟩)
      have hc0 : c 0 = 0 := by
        by_contra h0
        apply hu_mem
        have h1 : c 0 • u = -(c 0 • w + c 1 • B.mulVec w + c 2 • (B ^ 2).mulVec w) := by
          rw [sD] at hc
          exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hc)
        have hmem : c 0 • u ∈ ran B.mulVecLin := h1 ▸ Submodule.neg_mem _ hcomb_im
        have := sM _ (c 0)⁻¹ hmem
        simpa [smS, mI h0] using this
      rw [hc0, zSm, zAdd] at hc
      have hB_in : B.mulVec (c 1 • w + c 2 • B.mulVec w) = 0 := by
        simpa [vA, vS, sq, mV] using hc
      have hzero : c 1 • w + c 2 • B.mulVec w = 0 :=
        hB_inj_im _ (aI _ (sM _ _ hw_im)
          (sM _ _ ⟨w, rfl⟩)) hB_in
      rw [LI] at hw_li
      have hc12 := hw_li ![c 1, c 2] (by simpa [sum2] using hzero)
      intro i
      fin_cases i
      · exact hc0
      · exact hc12 0
      · exact hc12 1
  · -- No eigenvalue in `K`: pick any `v ≠ 0`! If `v, A v, A^2 v` were dependent, then `span {v, A v}`
    -- is 2D and `A`-invariant; picking `w ∉ span {v, A v}` gives another 2D `A`-invariant subspace
    -- whose intersection with `span {v, A v}` is 1D and `A`-invariant → eigenvalue!
    push_neg at heig
    let v : Fin 3 → K := eV 0 1
    have hv : v ≠ 0 := by intro h; simpa [v] using cf h 0
    refine ⟨v, ?_⟩
    by_contra hdep
    -- If `v, A v, A^2 v` are dependent, then since `v, A v` are independent (no eigenvalue!),
    -- `A^2 v ∈ span {v, A v}` so `S1 = span {v, A v}` is 2D and `A`-invariant!
    have hli2 (x : V3 K) (hx : x ≠ 0) : LinearIndependent K ![x, A.mulVec x] := by
      rw [LI]
      intro c hc
      simp only [sum2, row0, row1,
        hdC] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply heig (-(c 1)⁻¹ * c 0) x hx
        have h' : c 1 • A.mulVec x = -(c 0 • x) := eN hc
        calc A.mulVec x = (c 1)⁻¹ • (c 1 • A.mulVec x) := by
              rw [smS, mI h1, iSm]
          _ = (c 1)⁻¹ • (-(c 0 • x)) := by rw [h']
          _ = (-(c 1)⁻¹ * c 0) • x := by rw [smul_neg, smS]; simp [neg_mul]
      rw [hc1, zSm, addZ] at hc
      have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hx
      intro i; fin_cases i <;> assumption
    have hinv_of_dep (x : V3 K) (hx : x ≠ 0)
        (hd : ¬ LinearIndependent K ![x, A.mulVec x, (A ^ 2).mulVec x]) :
        ∀ y ∈ span K ({x, A.mulVec x} : Set (V3 K)),
          A.mulVec y ∈ span K ({x, A.mulVec x} : Set (V3 K)) := by
      rw [LI] at hd
      push_neg at hd
      obtain ⟨c, hc, j, hj⟩ := hd
      simp only [sum3, row0, row1, row2,
        hdC, tlC] at hc
      have hc2 : c 2 ≠ 0 := by
        intro h2
        rw [h2, zSm, addZ] at hc
        have h12 := (LI.1 (hli2 x hx)) ![c 0, c 1]
          (by simpa [sum2] using hc)
        fin_cases j
        · exact hj (h12 0)
        · exact hj (h12 1)
        · exact hj h2
      have hA2x : (A ^ 2).mulVec x ∈ span K ({x, A.mulVec x} : Set (V3 K)) := by
        have h' : c 2 • (A ^ 2).mulVec x = -(c 0 • x + c 1 • A.mulVec x) :=
          eN hc
        have h'' : (A ^ 2).mulVec x = (c 2)⁻¹ • (-(c 0 • x + c 1 • A.mulVec x)) := by
          rw [← h', smS, mI hc2, iSm]
        rw [h'']
        exact sM _ _ (Submodule.neg_mem _ (aI _
          (sM _ _ (iS (by simp)))
          (sM _ _ (iS (by simp)))))
      intro y hy
      rw [iT] at hy
      obtain ⟨a, b, rfl⟩ := hy
      rw [vA, vS, vS, mV, ← sq]
      exact aI _ (sM _ _ (iS (by simp)))
        (sM _ _ hA2x)
    have hdim2 (x : V3 K) (hx : x ≠ 0) :
        dK K (span K ({x, A.mulVec x} : Set (V3 K))) = 2 := by
      have hset : ({x, A.mulVec x} : Set (V3 K)) = Set.range ![x, A.mulVec x] := by
        ext y; simp [Fin.exists_fin_two, or_comm]
      rw [hset, finrank_span_eq_card (hli2 x hx), cfN]
    let S1 := span K ({v, A.mulVec v} : Set (V3 K))
    have hS1_dim : dK K S1 = 2 := hdim2 v hv
    have hS1_inv := hinv_of_dep v hv hdep
    have hne_top : S1 ≠ ⊤ := by intro ht; rw [ht, finrank_top, fr3] at hS1_dim; omega
    obtain ⟨w, hw_not⟩ : ∃ w, w ∉ S1 := by
      by_contra! hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
    have hw : w ≠ 0 := λ h0 ↦ hw_not (h0 ▸ S1.zero_mem)
    have htop : S1 ⊔ span K ({w} : Set (V3 K)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hinf : S1 ⊓ span K ({w} : Set (V3 K)) = ⊥ := by
        rw [eq_bot_iff]; intro y ⟨hy1, hy2⟩
        obtain ⟨a, rfl⟩ := iL.mp hy2
        by_cases ha : a = 0
        · simp [ha]
        · exfalso; apply hw_not
          have := sM _ a⁻¹ hy1
          simpa [smS, mI ha] using this
      have h := Submodule.finrank_sup_add_finrank_inf_eq S1 (span K ({w} : Set (V3 K)))
      rw [hinf, finrank_bot, addZ, hS1_dim, finrank_span_singleton hw] at h
      rw [fr3]; exact h
    have hAw_mem : A.mulVec w ∈ S1 ⊔ span K ({w} : Set (V3 K)) := by
      rw [htop]; trivial
    obtain ⟨s, hs, t_vec, ht_vec, hAw_eq⟩ := Submodule.mem_sup.mp hAw_mem
    obtain ⟨μ, rfl⟩ := iL.mp ht_vec
    have hrange_le : ran (A - μ • 1).mulVecLin ≤ S1 := by
      rintro _ ⟨x, rfl⟩
      have hx_mem : x ∈ S1 ⊔ span K ({w} : Set (V3 K)) := by rw [htop]; trivial
      obtain ⟨y, hy, z_vec, hz_vec, rfl⟩ := Submodule.mem_sup.mp hx_mem
      obtain ⟨a, rfl⟩ := iL.mp hz_vec
      rw [vT, sV, uV, iV,
        vA, vS, sD, ← hAw_eq]
      have h1 : A.mulVec y + a • (s + μ • w) - (μ • y + μ • (a • w)) =
          (A.mulVec y - μ • y) + a • s := by
        rw [sD, smS, smS, mulC a μ]; abel
      rw [h1]
      exact aI _ (Submodule.sub_mem _ (hS1_inv y hy) (sM _ _ hy))
        (sM _ _ hs)
    have hker_pos : 0 < dK K (ker (A - μ • 1).mulVecLin) := by
      have hrt := rN (A - μ • 1).mulVecLin
      have hmono := (dM hrange_le).trans hS1_dim.le
      rw [fr3] at hrt; omega
    obtain ⟨⟨z, hz⟩, hz_ne⟩ := (dP (R := K)).mp hker_pos
    have hz0 : z ≠ 0 := λ h ↦ hz_ne (sB h)
    rw [iK, vT, sV, uV,
      iV, subZ] at hz
    exact heig μ z hz0 hz

/-- For every regular `3 × 3` matrix `A`, `cent A = polySub A`. -/
lemma cpR {A : M3 K} (hreg : IR A) : Ct A = pS A := by
  classical
  apply le_antisymm _ (pSC A)
  obtain ⟨v, hli⟩ := exists_cyclic_of_regular hreg
  let b : Module.Basis (Fin 3) K (V3 K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [cfN, fr3])
  intro C hC
  change A * C = C * A at hC
  let r := b.repr (C.mulVec v)
  have hCv : C.mulVec v = r 0 • v + r 1 • A.mulVec v + r 2 • (A ^ 2).mulVec v := by
    have h := b.sum_repr (C.mulVec v)
    simpa [r, b, sum3, add_assoc] using h.symm
  let P : M3 K := r 0 • 1 + r 1 • A + r 2 • A ^ 2
  have hP_mem : P ∈ pS A := by
    refine aI _ (aI _
      (sM _ _ (iS (by simp)))
      (sM _ _ (iS (by simp))))
      (sM _ _ (iS (by simp)))
  have hCP : C = P := by
    apply meV
    intro x
    have hx := b.sum_repr x
    have hx' : x = b.repr x 0 • v + b.repr x 1 • A.mulVec v + b.repr x 2 • (A ^ 2).mulVec v := by
      simpa [b, sum3, add_assoc] using hx.symm
    have h0 : C.mulVec v = P.mulVec v := by
      simp [P, hCv, aV, uV]
    have hPcomm : A * P = P * A := pSC A hP_mem
    have h1 : C.mulVec (A.mulVec v) = P.mulVec (A.mulVec v) := by
      rw [mV, ← hC, ← mV, h0, mV,
        hPcomm, ← mV]
    have h2 : C.mulVec ((A ^ 2).mulVec v) = P.mulVec ((A ^ 2).mulVec v) := by
      rw [sq, ← mV, mV, ← hC, ← mV, h1,
        mV, hPcomm, ← mV]
    rw [hx', vA, vA, vA, vA,
      vS, vS, vS,
      vS, vS, vS, h0, h1, h2]
  rw [hCP]
  exact hP_mem

lemma finrank_cent_of_regular {A : M3 K} (hreg : IR A) :
    dK K (Ct A) = 3 := by
  rw [cpR hreg, finrank_polySub_of_regular hreg]

/-! ### Section 3: Master formula for regular `A` -/

lemma mpS (A X : M3 K) :
    X ∈ pS A ↔ ∃ c0 c1 c2 : K, X = c0 • 1 + c1 • A + c2 • A ^ 2 := by
  constructor
  · intro hX
    rw [pS, Submodule.mem_span_insert] at hX
    obtain ⟨c0, Y, hY, rfl⟩ := hX
    rw [iT] at hY
    obtain ⟨c1, c2, rfl⟩ := hY
    exact ⟨c0, c1, c2, by abel⟩
  · rintro ⟨c0, c1, c2, rfl⟩
    refine aI _ (aI _
      (sM _ _ (iS (by simp)))
      (sM _ _ (iS (by simp))))
      (sM _ _ (iS (by simp)))

lemma cEn {M : M3 K} (hM : M ∈ Ct (E00 : M3 K)) :
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 := by
  change E00 * M = M * E00 at hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := cf (cf hM 0) 1
    simpa [E00, rO, mA, sum3, eA] using h
  · have h := cf (cf hM 0) 2
    simpa [E00, rO, mA, sum3, eA] using h
  · have h := cf (cf hM 1) 0
    simpa [E00, rO, mA, sum3, eA] using h.symm
  · have h := cf (cf hM 2) 0
    simpa [E00, rO, mA, sum3, eA] using h.symm

lemma cent_E02_entries {M : M3 K} (hM : M ∈ Ct (E02 : M3 K)) :
    M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 2 2 := by
  change E02 * M = M * E02 at hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := cf (cf hM 1) 2
    simpa [E02, rO, mA, sum3, eA] using h.symm
  · have h := cf (cf hM 0) 0
    simpa [E02, rO, mA, sum3, eA] using h
  · have h := cf (cf hM 0) 1
    simpa [E02, rO, mA, sum3, eA] using h
  · have h := cf (cf hM 0) 2
    simpa [E02, rO, mA, sum3, eA] using h.symm

lemma comm_sq_of_mem_cent_E00 {A B : M3 K} (hA : A ∈ Ct (E00 : M3 K))
    (hB : B ∈ Ct (E00 : M3 K)) :
    cm A (B ^ 2) = (B 1 1 + B 2 2) • cm A B := by
  obtain ⟨hA01, hA02, hA10, hA20⟩ := cEn hA
  obtain ⟨hB01, hB02, hB10, hB20⟩ := cEn hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cm, sq, mA, sum3, hA01, hA02, hA10, hA20,
      hB01, hB02, hB10, hB20] <;> ring

lemma comm_sq_of_mem_cent_E02 {A B : M3 K} (hA : A ∈ Ct (E02 : M3 K))
    (hB : B ∈ Ct (E02 : M3 K)) :
    cm A (B ^ 2) = (B 0 0 + B 1 1) • cm A B := by
  obtain ⟨hA10, hA20, hA21, hA00⟩ := cent_E02_entries hA
  obtain ⟨hB10, hB20, hB21, hB00⟩ := cent_E02_entries hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cm, sq, mA, sum3, hA10, hA20, hA21, hA00,
      hB10, hB20, hB21, hB00] <;> ring

lemma comm_sq_of_mem_cent_deg2 {P A B : M3 K} (hP : D2 P)
    (hA : A ∈ Ct P) (hB : B ∈ Ct P) :
    ∃ t : K, cm A (B ^ 2) = t • cm A B := by
  rcases hP with ⟨c, u, v, hu, hv, rfl⟩
  have hcomm_iff (X : M3 K) : X ∈ Ct (c • 1 + rO u v) ↔ X ∈ Ct (rO u v) := by
    change (c • 1 + rO u v) * X = X * (c • 1 + rO u v) ↔ rO u v * X = X * rO u v
    simp only [aM, mD, smA, msC, iMul, mulI]
    constructor <;> intro h <;> [exact add_left_cancel h; rw [h]]
  rw [hcomm_iff] at hA hB
  have hconj (g : GL (Fin 3) K) (X Y : M3 K) :
      (g.1 * X * g.2) * (g.1 * Y * g.2) = g.1 * (X * Y) * g.2 := by
    calc g.1 * X * g.2 * (g.1 * Y * g.2) = g.1 * X * (g.2 * g.1) * Y * g.2 := by simp only [mulA]
      _ = g.1 * (X * Y) * g.2 := by rw [g.inv_val, mulI]; simp only [mulA]
  have hconj_eq (g : GL (Fin 3) K) {X Y : M3 K} (h : g.1 * X * g.2 = g.1 * Y * g.2) : X = Y := by
    have h1 := ca (λ Z ↦ g.2 * Z * g.1) h
    have hsimp (Z : M3 K) : g.2 * (g.1 * Z * g.2) * g.1 = Z := by
      calc g.2 * (g.1 * Z * g.2) * g.1 = (g.2 * g.1) * Z * (g.2 * g.1) := by simp only [mulA]
        _ = Z := by rw [g.inv_val, iMul, mulI]
    simpa only [hsimp] using h1
  by_cases hdot : d3 v u = 0
  · obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    let A' := g.1 * A * g.2
    let B' := g.1 * B * g.2
    have hA' : A' ∈ Ct (E02 : M3 K) := by
      change E02 * A' = A' * E02
      rw [← hg, hconj, hconj, hA]
    have hB' : B' ∈ Ct (E02 : M3 K) := by
      change E02 * B' = B' * E02
      rw [← hg, hconj, hconj, hB]
    refine ⟨B' 0 0 + B' 1 1, ?_⟩
    have hc' := comm_sq_of_mem_cent_E02 hA' hB'
    apply hconj_eq g
    have hL : g.1 * cm A (B ^ 2) * g.2 = cm A' (B' ^ 2) := by
      simp only [cm, sq, A', B', hconj, mul_sub, sub_mul]
    have hR : g.1 * ((B' 0 0 + B' 1 1) • cm A B) * g.2 = (B' 0 0 + B' 1 1) • cm A' B' := by
      simp only [cm, A', B', hconj, msC, smA, mul_sub, sub_mul]
    rw [hL, hR, hc']
  · obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
    let A' := g.1 * A * g.2
    let B' := g.1 * B * g.2
    have hA' : A' ∈ Ct (E00 : M3 K) := by
      change E00 * A' = A' * E00
      have h1 : ((d3 v u) • E00) * A' = A' * ((d3 v u) • E00) := by
        rw [← hg, hconj, hconj, hA]
      simp only [smA, msC] at h1
      exact smul_right_injective (M3 K) hdot h1
    have hB' : B' ∈ Ct (E00 : M3 K) := by
      change E00 * B' = B' * E00
      have h1 : ((d3 v u) • E00) * B' = B' * ((d3 v u) • E00) := by
        rw [← hg, hconj, hconj, hB]
      simp only [smA, msC] at h1
      exact smul_right_injective (M3 K) hdot h1
    refine ⟨B' 1 1 + B' 2 2, ?_⟩
    have hc' := comm_sq_of_mem_cent_E00 hA' hB'
    apply hconj_eq g
    have hL : g.1 * cm A (B ^ 2) * g.2 = cm A' (B' ^ 2) := by
      simp only [cm, sq, A', B', hconj, mul_sub, sub_mul]
    have hR : g.1 * ((B' 1 1 + B' 2 2) • cm A B) * g.2 = (B' 1 1 + B' 2 2) • cm A' B' := by
      simp only [cm, A', B', hconj, msC, smA, mul_sub, sub_mul]
    rw [hL, hR, hc']

/-- Master dimension formula for regular `A`: `mdim A B + dimK span {[A,B], [A^2,B], [A,B^2]} = 6`. -/
lemma mrF {A : M3 K} (hreg : IR A) (B : M3 K) :
    md A B + dK K
      (span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K))) = 6 := by
  classical
  let Φ : (Fin 6 → K) →ₗ[K] (M3 K × M3 K) :=
    { toFun := λ x ↦
        (x 0 • 1 + x 1 • A + x 2 • A ^ 2,
         x 3 • 1 + x 4 • A + x 5 • A ^ 2 + x 1 • B + x 2 • (A * B + B * A))
      map_add' := λ x y ↦ pE (by simp only [Prod.fst_add, aA, aS]; abel)
        (by simp only [Prod.snd_add, aA, aS]; abel)
      map_smul' := λ r x ↦ by
        ext <;> simp only [sA, smE, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd, sD, smS] }
  let Ψ : (Fin 6 → K) →ₗ[K] M3 K :=
    { toFun := λ x ↦ x 4 • cm A B + x 5 • cm (A ^ 2) B + x 2 • cm A (B ^ 2)
      map_add' := λ x y ↦ by simp only [aA, aS]; abel
      map_smul' := λ r x ↦ by
        simp only [sA, smE, RingHom.id_apply, sD, smS] }
  have hli := liP hreg
  have hΦ_inj : Inj Φ := by
    rw [← kB]
    ext x
    simp only [iK, Submodule.mem_bot]
    constructor
    · intro hx
      have h1 : x 0 • (1 : M3 K) + x 1 • A + x 2 • A ^ 2 = 0 := ca Prod.fst hx
      have h012 := (LI.1 hli) ![x 0, x 1, x 2]
        (by simpa [sum3] using h1)
      have hx0 : x 0 = 0 := h012 0
      have hx1 : x 1 = 0 := h012 1
      have hx2 : x 2 = 0 := h012 2
      have h2 : x 3 • (1 : M3 K) + x 4 • A + x 5 • A ^ 2 = 0 := by
        have h2' := ca Prod.snd hx
        simpa [Φ, hx1, hx2] using h2'
      have h345 := (LI.1 hli) ![x 3, x 4, x 5]
        (by simpa [sum3] using h2)
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
      · exact h345 0
      · exact h345 1
      · exact h345 2
    · rintro rfl; simp
  have hcomm_D (x : Fin 6 → K) :
      cm B (Φ x).2 = -Ψ x := by
    dsimp [Φ, Ψ]
    rw [cAR, cAR, cAR, cAR,
      cSR, cSR, cSR, cSR, cSR,
      comm_one_right, comm_self, comm_anticomm_right, smul_zero, smul_zero, zAdd, addZ]
    rw [comm_antisymm B A, comm_antisymm B (A ^ 2), comm_antisymm (B ^ 2) A]
    simp only [smul_neg]; abel
  have hΦ_mem (x : Fin 6 → K) : Φ x ∈ Mn A B ↔ x ∈ ker Ψ := by
    rw [iK]
    constructor
    · intro hmem
      have hB : cm B (Φ x).2 = 0 := subZ.2 hmem.2.1
      rw [hcomm_D] at hB
      exact neg_eq_zero.mp hB
    · intro hΨ
      refine ⟨?_, ?_, ?_⟩
      · exact pSC A ((mpS A _).mpr ⟨x 0, x 1, x 2, rfl⟩)
      · exact subZ.1 (by rw [← cm, hcomm_D, hΨ, neg_zero])
      · change cm A (Φ x).2 = cm (Φ x).1 B
        rw [comm_antisymm (Φ x).1 B]
        dsimp [Φ]
        rw [cAR, cAR, cAR, cAR,
          cSR, cSR, cSR, cSR, cSR,
          comm_one_right, comm_self, show cm A (A ^ 2) = 0 by simp [cm, sq, mulA],
          comm_anticomm_left, smul_zero, smul_zero, smul_zero, zAdd, zAdd, zAdd]
        rw [cAR, cAR, cSR, cSR, cSR,
          comm_one_right, smul_zero, zAdd, comm_antisymm B A, comm_antisymm B (A ^ 2)]
        simp only [smul_neg]; abel
  have hsurj : ∀ Y ∈ Mn A B, ∃ x ∈ ker Ψ, Φ x = Y := by
    rintro ⟨C, D⟩ hmem
    have hC : C ∈ pS A := cpR hreg ▸ hmem.1
    obtain ⟨c0, c1, c2, rfl⟩ := (mpS A C).mp hC
    let R : M3 K := D - c1 • B - c2 • (A * B + B * A)
    have hR : R ∈ Ct A := by
      change A * R = R * A
      apply subZ.1
      change cm A R = 0
      dsimp [R]
      rw [comm_sub_right, comm_sub_right, cSR, cSR, comm_anticomm_left]
      have h3 : cm A D = (c0 • 1 + c1 • A + c2 • A ^ 2) * B - B * (c0 • 1 + c1 • A + c2 • A ^ 2) :=
        hmem.2.2
      rw [h3]
      change cm (c0 • 1 + c1 • A + c2 • A ^ 2) B - c1 • cm A B - c2 • cm (A ^ 2) B = 0
      rw [comm_add_left, comm_add_left, cSL, cSL, cSL,
        comm_one_left, smul_zero, zAdd]
      abel
    have hRpoly : R ∈ pS A := cpR hreg ▸ hR
    obtain ⟨d0, d1, d2, hReq⟩ := (mpS A R).mp hRpoly
    let x : Fin 6 → K := ![c0, c1, c2, d0, d1, d2]
    have hΦx : Φ x = (c0 • 1 + c1 • A + c2 • A ^ 2, D) := by
      apply pE
      · rfl
      · change d0 • 1 + d1 • A + d2 • A ^ 2 + c1 • B + c2 • (A * B + B * A) = D
        rw [← hReq]; dsimp [R]; abel
    exact ⟨x, (hΦ_mem x).mp (hΦx.symm ▸ hmem), hΦx⟩
  have hker_eq : dK K (Mn A B) = dK K (ker Ψ) := by
    let f : ker Ψ →ₗ[K] Mn A B :=
      { toFun := λ x ↦ ⟨Φ x.1, (hΦ_mem x.1).mpr x.2⟩
        map_add' := λ x y ↦ sB (map_add Φ x.1 y.1)
        map_smul' := λ r x ↦ sB (map_smul Φ r x.1) }
    let e : ker Ψ ≃ₗ[K] Mn A B := LinearEquiv.ofBijective f
      ⟨λ x y h ↦ sB (hΦ_inj (ca Subtype.val h)),
       λ Y ↦ let ⟨x, hx, hΦx⟩ := hsurj Y.1 Y.2; ⟨⟨x, hx⟩, sB hΦx⟩⟩
    exact e.finrank_eq.symm
  have hrange_eq : ran Ψ =
      span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine aI _ (aI _
        (sM _ _ (iS (by simp)))
        (sM _ _ (iS (by simp))))
        (sM _ _ (iS (by simp)))
    · rw [span_le]
      intro Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl | rfl
      · exact ⟨![0, 0, 0, 0, 1, 0], by simp [Ψ]⟩
      · exact ⟨![0, 0, 0, 0, 0, 1], by simp [Ψ]⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by simp [Ψ]⟩
  have hrt := rN Ψ
  have hfin6 : dK K (Fin 6 → K) = 6 := by
    rw [dI K]; simp
  rw [hrange_eq, ← hker_eq, hfin6] at hrt
  unfold md
  omega

lemma mdim_regular_mem {A : M3 K} (hreg : IR A) (B : M3 K) :
    md A B ∈ ({3, 4, 5, 6} : Finset ℕ) := by
  classical
  have h := mrF hreg B
  have hle : dK K (span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K))) ≤ 3 := by
    have hcard : ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)).toFinset.card ≤ 3 := by
      have hsub : ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)).toFinset ⊆
          ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Finset (M3 K)) := by
        intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp [hx]
      exact (card_le_card hsub).trans (by
        calc ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Finset (M3 K)).card
            ≤ ({cm (A ^ 2) B, cm A (B ^ 2)} : Finset (M3 K)).card + 1 := card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
          _ = 3 := rfl)
    exact (finrank_span_le_card (R := K) _).trans hcard
  have hm : md A B = 3 ∨ md A B = 4 ∨ md A B = 5 ∨ md A B = 6 := by omega
  rcases hm with hm | hm | hm | hm <;> simp [hm]

lemma mr6 {A : M3 K} (hreg : IR A) (B : M3 K) :
    md A B = 6 ↔ B ∈ pS A := by
  have h := mrF hreg B
  constructor
  · intro h6
    have h0 : dK K
        (span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K))) = 0 := by omega
    have hbot : span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hcomm0 : cm A B = 0 := by
      have hmem : cm A B ∈ (⊥ : Submodule K (M3 K)) := hbot ▸ iS (by simp)
      exact (Submodule.mem_bot K).mp hmem
    rw [← cpR hreg]
    exact subZ.1 hcomm0
  · intro hB
    have hAB : cm A B = 0 := subZ.2 (pSC A hB)
    have hA2B : cm (A ^ 2) B = 0 := by
      have h1 : A * B = B * A := pSC A hB
      change A ^ 2 * B - B * A ^ 2 = 0
      rw [sq, mulA, h1, ← mulA, h1, mulA, subS]
    have hAB2 : cm A (B ^ 2) = 0 := by
      have h1 : A * B = B * A := pSC A hB
      change A * B ^ 2 - B ^ 2 * A = 0
      rw [sq, ← mulA, h1, mulA, h1, ← mulA, subS]
    have hbot : span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) = ⊥ := by
      rw [hAB, hA2B, hAB2, Submodule.span_eq_bot]; simp
    rw [hbot, finrank_bot, addZ] at h
    exact h

lemma mdim_regular_eq_five_iff {A : M3 K} (hreg : IR A) (B : M3 K) :
    md A B = 5 ↔ B ∉ pS A ∧ ∃ P ∈ pS A, D2 P ∧ B ∈ Ct P := by
  have h := mrF hreg B
  constructor
  · intro h5
    have hB_not : B ∉ pS A := λ hB ↦ by
      have := (mr6 hreg B).mpr hB; omega
    refine ⟨hB_not, ?_⟩
    have h1 : dK K
        (span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K))) = 1 := by omega
    have hAB_ne : cm A B ≠ 0 := λ h0 ↦ hB_not (cpR hreg ▸ subZ.1 h0)
    have hspan_eq : span K ({cm A B} : Set (M3 K)) =
        span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) := by
      apply sT
      · rw [lL]; exact iS (by simp)
      · rw [finrank_span_singleton hAB_ne, h1]
    have hA2B_mem : cm (A ^ 2) B ∈ span K ({cm A B} : Set (M3 K)) :=
      hspan_eq.symm ▸ iS (by simp)
    obtain ⟨t, ht⟩ := iL.mp hA2B_mem
    let P : M3 K := A ^ 2 - t • A
    have hP_poly : P ∈ pS A :=
      (mpS A P).mpr ⟨0, -t, 1, by simp [P]; abel⟩
    have hP_not_scal : ¬ IS P := by
      rintro ⟨s, hs⟩
      have hli := liP hreg
      have hcomb : (-s) • (1 : M3 K) + (-t) • A + (1 : K) • A ^ 2 = 0 := by
        have h0 : A ^ 2 - t • A - s • (1 : M3 K) = 0 := subZ.2 hs
        calc (-s) • (1 : M3 K) + (-t) • A + (1 : K) • A ^ 2
            = A ^ 2 - t • A - s • (1 : M3 K) := by simp only [neg_smul, iSm]; abel
          _ = 0 := h0
      have h2 := (LI.1 hli) ![-s, -t, 1]
        (by simpa [sum3] using hcomb) 2
      exact one_ne_zero h2
    have hPB : B ∈ Ct P := by
      change P * B = B * P
      apply subZ.1
      change cm P B = 0
      dsimp [P]
      rw [comm_sub_left, cSL, ← ht, subS]
    have hP_deg2 : D2 P := by
      by_contra hP_ndeg2
      have hPreg : IR P := ⟨hP_not_scal, hP_ndeg2⟩
      have hA_centP : A ∈ Ct P := by
        have hPA : P ∈ Ct A := pSC A hP_poly
        exact hPA.symm
      have hA_in_polyP : A ∈ pS P := cpR hPreg ▸ hA_centP
      obtain ⟨a0, a1, a2, hAeq⟩ := (mpS P A).mp hA_in_polyP
      have hAB0 : A * B = B * A := by
        have hPB' : P * B = B * P := hPB
        have hP2B : P ^ 2 * B = B * P ^ 2 := by
          rw [sq, mulA, hPB', ← mulA, hPB', mulA]
        rw [hAeq]
        simp only [aM, mD, smA, msC, iMul, mulI, hPB', hP2B]
      exact hB_not (cpR hreg ▸ hAB0)
    exact ⟨P, hP_poly, hP_deg2, hPB⟩
  · rintro ⟨hB_not, P, hP_poly, hP_deg2, hPB⟩
    obtain ⟨c0, c1, c2, hPeq⟩ := (mpS A P).mp hP_poly
    have hAB_ne : cm A B ≠ 0 := λ h0 ↦ hB_not (cpR hreg ▸ subZ.1 h0)
    have hc2 : c2 ≠ 0 := by
      intro h0
      rw [h0, zSm, addZ] at hPeq
      have hc1 : c1 ≠ 0 := by
        intro h1
        rw [h1, zSm, addZ] at hPeq
        exact not_isScalar_of_isDeg2 hP_deg2 ⟨c0, hPeq⟩
      have hPB0 : cm P B = 0 := subZ.2 hPB
      rw [hPeq, comm_add_left, cSL, cSL, comm_one_left, smul_zero, zAdd] at hPB0
      exact hAB_ne ((smZ.1 hPB0).resolve_left hc1)
    have hA2B_mem : cm (A ^ 2) B ∈ span K ({cm A B} : Set (M3 K)) := by
      have hPB0 : cm P B = 0 := subZ.2 hPB
      rw [hPeq, comm_add_left, comm_add_left, cSL, cSL, cSL,
        comm_one_left, smul_zero, zAdd] at hPB0
      have h' : cm (A ^ 2) B = (-(c2⁻¹ * c1)) • cm A B := by
        have h1 : c2 • cm (A ^ 2) B = -(c1 • cm A B) := eN hPB0
        calc cm (A ^ 2) B = c2⁻¹ • (c2 • cm (A ^ 2) B) := by
              rw [smS, mI hc2, iSm]
          _ = c2⁻¹ • (-(c1 • cm A B)) := by rw [h1]
          _ = (-(c2⁻¹ * c1)) • cm A B := by rw [smul_neg, smS, neg_smul]
      rw [h']; exact sM _ _ (iS rfl)
    have hA_centP : A ∈ Ct P := (pSC A hP_poly).symm
    obtain ⟨t, ht⟩ := comm_sq_of_mem_cent_deg2 hP_deg2 hA_centP hPB
    have hAB2_mem : cm A (B ^ 2) ∈ span K ({cm A B} : Set (M3 K)) := by
      rw [ht]; exact sM _ _ (iS rfl)
    have hspan_eq : span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) =
        span K ({cm A B} : Set (M3 K)) := by
      apply le_antisymm
      · rw [span_le]
        intro Y hY
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
        rcases hY with rfl | rfl | rfl
        · exact iS rfl
        · exact hA2B_mem
        · exact hAB2_mem
      · rw [lL]; exact iS (by simp)
    rw [hspan_eq, finrank_span_singleton hAB_ne] at h
    omega

lemma mdim_regular_eq_four_iff {A : M3 K} (hreg : IR A) (B : M3 K) :
    (md A B = 4 → ∃! β : K, D2 (B - β • A)) ∧ ∀ β : K, D2 (B - β • A) → 4 ≤ md A B := by
  have h := mrF hreg B
  have hdep_iff : ¬ LinearIndependent K ![cm A B, cm (A ^ 2) B] ↔ 5 ≤ md A B := by
    constructor
    · intro hdep
      rw [LI] at hdep
      push Not at hdep
      obtain ⟨c, hc, j, hj⟩ := hdep
      simp only [sum2, row0, row1] at hc
      by_cases hB : B ∈ pS A
      · rw [(mr6 hreg B).mpr hB]; omega
      · have hAB_ne : cm A B ≠ 0 := λ h0 ↦ hB (cpR hreg ▸ subZ.1 h0)
        have hc1 : c 1 ≠ 0 := by
          intro h1
          rw [h1, zSm, addZ] at hc
          have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hAB_ne
          fin_cases j <;> contradiction
        let P : M3 K := c 0 • A + c 1 • A ^ 2
        have hP_poly : P ∈ pS A := (mpS A P).mpr ⟨0, c 0, c 1, by simp [P]⟩
        have hPB : B ∈ Ct P := by
          change P * B = B * P
          apply subZ.1
          change cm P B = 0
          dsimp [P]; rw [comm_add_left, cSL, cSL]; exact hc
        have hP_nscal : ¬ IS P := by
          rintro ⟨s, hs⟩
          have hli := liP hreg
          have hcomb : (-s) • (1 : M3 K) + c 0 • A + c 1 • A ^ 2 = 0 := by
            have h0 : c 0 • A + c 1 • A ^ 2 - s • (1 : M3 K) = 0 := subZ.2 hs
            calc (-s) • (1 : M3 K) + c 0 • A + c 1 • A ^ 2
                = c 0 • A + c 1 • A ^ 2 - s • (1 : M3 K) := by simp only [neg_smul]; abel
              _ = 0 := h0
          exact hc1 ((LI.1 hli) ![-s, c 0, c 1]
            (by simpa [sum3] using hcomb) 2)
        have hP_deg2 : D2 P := by
          by_contra hnd
          have hPreg : IR P := ⟨hP_nscal, hnd⟩
          have hA_in : A ∈ pS P := cpR hPreg ▸ (pSC A hP_poly).symm
          obtain ⟨a0, a1, a2, hAeq⟩ := (mpS P A).mp hA_in
          have hPB' : P * B = B * P := hPB
          have hP2B : P ^ 2 * B = B * P ^ 2 := by
            rw [sq, mulA, hPB', ← mulA, hPB', mulA]
          exact hB (cpR hreg ▸ by
            change A * B = B * A; rw [hAeq]
            simp only [aM, mD, smA, msC, iMul, mulI, hPB', hP2B])
        rw [(mdim_regular_eq_five_iff hreg B).mpr ⟨hB, P, hP_poly, hP_deg2, hPB⟩]
    · intro hge5 hli2
      have hspan2 : dK K (span K ({cm A B, cm (A ^ 2) B} : Set (M3 K))) = 2 := by
        have hset : ({cm A B, cm (A ^ 2) B} : Set (M3 K)) = Set.range ![cm A B, cm (A ^ 2) B] := by
          ext x; simp [or_comm]
        rw [hset, finrank_span_eq_card hli2, cfN]
      have hmono : dK K (span K ({cm A B, cm (A ^ 2) B} : Set (M3 K))) ≤
          dK K (span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K))) :=
        dM (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
      omega
  have hdeg2_rel (β : K) (hM : D2 (B - β • A)) :
      ∃ α : K, cm A (B ^ 2) = α • cm A B + β • cm (A ^ 2) B := by
    rcases hM with ⟨c, u, v, hu, hv, hMeq⟩
    let M := B - β • A
    have hMsq : M ^ 2 = (c + c + d3 v u) • M + (-(c * c + c * d3 v u)) • (1 : M3 K) := by
      have hR : M - c • 1 = rO u v := by dsimp [M]; rw [hMeq]; abel
      have hR2 : (M - c • 1) ^ 2 = (d3 v u) • (M - c • 1) := by rw [hR, rankOne_sq]
      ext i j
      have h2 := cf (cf hR2 i) j
      simp only [sq, mA, Matrix.sub_apply, Matrix.add_apply, sC,
        Matrix.one_apply, smE] at h2 ⊢
      simp only [sub_mul, mul_sub, uS, mul_ite, ite_mul, mul_zero, zMul,
        mulI, sum_ite_eq, sum_ite_eq', iU, ↓reduceIte] at h2
      split_ifs at h2 ⊢ <;> linear_combination h2
    refine ⟨c + c + d3 v u, ?_⟩
    have h1 := comm_sq_sub A B β
    change cm A (M ^ 2) = cm A (B ^ 2) - β • cm (A ^ 2) B at h1
    rw [hMsq, cAR, cSR, cSR, comm_one_right, smul_zero, addZ] at h1
    have hAM : cm A M = cm A B := by
      dsimp [M]; rw [comm_sub_right, cSR, comm_self, smul_zero, sub_zero]
    rw [hAM] at h1
    exact eq_add_of_sub_eq h1.symm
  constructor
  · intro h4
    have hli2 : LinearIndependent K ![cm A B, cm (A ^ 2) B] := by
      by_contra hdep; have := hdep_iff.mp hdep; omega
    have hspan2 : dK K (span K ({cm A B, cm (A ^ 2) B} : Set (M3 K))) = 2 := by
      have hset : ({cm A B, cm (A ^ 2) B} : Set (M3 K)) = Set.range ![cm A B, cm (A ^ 2) B] := by
        ext x; simp [or_comm]
      rw [hset, finrank_span_eq_card hli2, cfN]
    have hspan_eq : span K ({cm A B, cm (A ^ 2) B} : Set (M3 K)) =
        span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) := by
      apply sT
      · exact Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)
      · omega
    have hAB2_mem : cm A (B ^ 2) ∈ span K ({cm A B, cm (A ^ 2) B} : Set (M3 K)) :=
      hspan_eq.symm ▸ iS (by simp)
    rw [iT] at hAB2_mem
    obtain ⟨α, β, hαβ⟩ := hAB2_mem
    let M : M3 K := B - β • A
    have hM_centA : M ^ 2 - α • M ∈ Ct A := by
      change A * (M ^ 2 - α • M) = (M ^ 2 - α • M) * A
      apply subZ.1
      change cm A (M ^ 2 - α • M) = 0
      rw [comm_sub_right, cSR, comm_sq_sub]
      have hAM : cm A M = cm A B := by
        dsimp [M]; rw [comm_sub_right, cSR, comm_self, smul_zero, sub_zero]
      rw [hAM, ← hαβ]; abel
    have hM_polyA : M ^ 2 - α • M ∈ pS A := cpR hreg ▸ hM_centA
    have hM_scal : IS (M ^ 2 - α • M) := by
      by_contra hns
      obtain ⟨c0, c1, c2, hQeq⟩ := (mpS A (M ^ 2 - α • M)).mp hM_polyA
      have hQ_comm_M : cm (M ^ 2 - α • M) M = 0 := by
        simp only [cm, sub_mul, mul_sub, sq, smA, msC, mulA]; abel
      have hQ_comm_B : cm (M ^ 2 - α • M) B = 0 := by
        have hQA : cm (M ^ 2 - α • M) A = 0 := (subZ.2 hM_centA.symm)
        have hB_eq : B = M + β • A := by dsimp [M]; abel
        rw [hB_eq, cAR, cSR, hQ_comm_M, hQA, smul_zero, addZ]
      rw [hQeq, comm_add_left, comm_add_left, cSL, cSL, cSL,
        comm_one_left, smul_zero, zAdd] at hQ_comm_B
      have hc12 := (LI.1 hli2) ![c1, c2]
        (by simpa [sum2] using hQ_comm_B)
      have hc1_0 : c1 = 0 := hc12 0
      have hc2_0 : c2 = 0 := hc12 1
      exact hns ⟨c0, by rw [hQeq, hc1_0, hc2_0, zSm, zSm, addZ, addZ]⟩
    obtain ⟨γ, hγ⟩ := hM_scal
    have hM_nscal : ¬ IS M := by
      rintro ⟨s, hs⟩
      have hB_poly : B ∈ pS A := (mpS A B).mpr ⟨s, β, 0, by
        have : B = M + β • A := by dsimp [M]; abel
        rw [this, hs, zSm, addZ]⟩
      have := (mr6 hreg B).mpr hB_poly; omega
    have hM_deg2 : D2 M := isDeg2_of_sq_mem_span hM_nscal (t := α) (s := γ) (by
      calc M ^ 2 = (M ^ 2 - α • M) + α • M := (sub_add_cancel _ _).symm
        _ = γ • 1 + α • M := by rw [hγ]
        _ = α • M + γ • 1 := addC _ _)
    refine ⟨β, hM_deg2, λ β' hM' ↦ ?_⟩
    obtain ⟨α', hα'β'⟩ := hdeg2_rel β' hM'
    have hdiff : (α - α') • cm A B + (β - β') • cm (A ^ 2) B = 0 := by
      simp only [sub_smul]
      calc α • cm A B - α' • cm A B + (β • cm (A ^ 2) B - β' • cm (A ^ 2) B)
          = (α • cm A B + β • cm (A ^ 2) B) - (α' • cm A B + β' • cm (A ^ 2) B) := by abel
        _ = cm A (B ^ 2) - cm A (B ^ 2) := by rw [hαβ, ← hα'β']
        _ = 0 := subS _
    have h01 := (LI.1 hli2) ![α - α', β - β']
      (by simpa [sum2] using hdiff)
    exact (subZ.1 (h01 1)).symm
  · intro β hM
    obtain ⟨α, hαβ⟩ := hdeg2_rel β hM
    have hspan_le : span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) ≤
        span K ({cm A B, cm (A ^ 2) B} : Set (M3 K)) := by
      rw [span_le]
      intro Y hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl | rfl
      · exact iS (by simp)
      · exact iS (by simp)
      · rw [hαβ]
        exact aI _ (sM _ _ (iS (by simp)))
          (sM _ _ (iS (by simp)))
    have hle2 : dK K (span K ({cm A B, cm (A ^ 2) B} : Set (M3 K))) ≤ 2 := by
      classical
      have hcard : ({cm A B, cm (A ^ 2) B} : Set (M3 K)).toFinset.card ≤ 2 := by
        have hsub : ({cm A B, cm (A ^ 2) B} : Set (M3 K)).toFinset ⊆
            ({cm A B, cm (A ^ 2) B} : Finset (M3 K)) := by
          intro x hx; simp only [Set.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          simp [hx]
        exact (card_le_card hsub).trans card_le_two
      exact (finrank_span_le_card (R := K) _).trans hcard
    have hmono := dM hspan_le
    omega

/-! ### Section 4: Unified Region II classification (`mdim` of two rank-1 matrices) -/

def PL (x y : V3 K) : Prop := ∃ c : K, c ≠ 0 ∧ y = c • x

lemma dMV (v : V3 K) (M : M3 K) (u : V3 K) :
    d3 v (M.mulVec u) = d3 (Mᵀ.mulVec v) u := by
  simp only [d3, mv, dotProduct, Matrix.transpose_apply, mS,
    sum_mul]
  rw [sumC]
  refine sQ rfl λ i _ ↦ sQ rfl λ j _ ↦ ?_
  ring

lemma rmA (u v : V3 K) (M : M3 K) :
    rO u v * M = rO u (Mᵀ.mulVec v) := by
  ext i j
  simp only [mA, rO, oA, mv, dotProduct,
    Matrix.transpose_apply, mS]
  refine sQ rfl λ k _ ↦ ?_
  ring

lemma amR (M : M3 K) (u v : V3 K) :
    M * rO u v = rO (M.mulVec u) v := by
  ext i j
  simp only [mA, rO, oA, mv, dotProduct,
    sum_mul]
  refine sQ rfl λ k _ ↦ ?_
  ring

lemma mcR {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (C : M3 K) :
    C ∈ Ct (rO u v) ↔ ∃ α : K, C.mulVec u = α • u ∧ Cᵀ.mulVec v = α • v := by
  change rO u v * C = C * rO u v ↔ _
  rw [rmA, amR]
  constructor
  · intro h
    have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 hu
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
    let α : K := (C.mulVec u) i * (u i)⁻¹
    refine ⟨α, ?_, ?_⟩
    · ext k
      have hkj : u k * (Cᵀ.mulVec v) j = (C.mulVec u) k * v j := by
        have := cf (cf h k) j
        simpa [rO] using this
      have hij : u i * (Cᵀ.mulVec v) j = (C.mulVec u) i * v j := by
        have := cf (cf h i) j
        simpa [rO] using this
      simp only [sA, smE, α]
      apply mul_right_cancel₀ hj
      apply mul_left_cancel₀ hi
      calc u i * ((C.mulVec u) k * v j) = u i * (u k * (Cᵀ.mulVec v) j) := by rw [← hkj]
        _ = u k * (u i * (Cᵀ.mulVec v) j) := by ring
        _ = u k * ((C.mulVec u) i * v j) := by rw [hij]
        _ = u i * ((C.mulVec u) i * (u i)⁻¹ * u k * v j) := by field_simp [hi]
    · ext k
      have hik : u i * (Cᵀ.mulVec v) k = (C.mulVec u) i * v k := by
        have := cf (cf h i) k
        simpa [rO] using this
      simp only [sA, smE, α]
      apply mul_left_cancel₀ hi
      rw [hik]; field_simp [hi]
  · rintro ⟨α, h1, h2⟩
    rw [h1, h2]
    ext i j
    simp only [rO, oA, sA, smE]
    ring

lemma finrank_cent_E00 : dK K (Ct (E00 : M3 K)) = 5 := by
  let e : Ct (E00 : M3 K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := λ C ↦ ![C.1 0 0, C.1 1 1, C.1 1 2, C.1 2 1, C.1 2 2]
      invFun := λ x ↦ ⟨Matrix.of ![![x 0, 0, 0], ![0, x 1, x 2], ![0, x 3, x 4]], by
        change E00 * _ = _ * E00
        apply bE <;>
          simp [E00, rO, mA, sum3, eA]⟩
      map_add' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := λ C ↦ by
        obtain ⟨h01, h02, h10, h20⟩ := cEn C.2
        apply sB; ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]
      right_inv := λ x ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, dI K]; simp

lemma finrank_cent_E02 : dK K (Ct (E02 : M3 K)) = 5 := by
  let e : Ct (E02 : M3 K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := λ C ↦ ![C.1 0 0, C.1 0 1, C.1 0 2, C.1 1 1, C.1 1 2]
      invFun := λ x ↦ ⟨Matrix.of ![![x 0, x 1, x 2], ![0, x 3, x 4], ![0, 0, x 0]], by
        change E02 * _ = _ * E02
        apply bE <;>
          simp [E02, rO, mA, sum3, eA]⟩
      map_add' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := λ C ↦ by
        obtain ⟨h10, h20, h21, h00⟩ := cent_E02_entries C.2
        apply sB; ext i j
        fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00]
      right_inv := λ x ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, dI K]; simp

lemma finrank_cent_of_isScalar {A : M3 K} (h : IS A) :
    dK K (Ct A) = 9 := by
  rcases h with ⟨c, rfl⟩
  have htop : Ct (c • (1 : M3 K)) = ⊤ := by
    ext X; simp [Ct]
  rw [htop, finrank_top]
  have e : M3 K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
    { toFun := λ M p ↦ M p.1 p.2
      invFun := λ f ↦ Matrix.of λ i j ↦ f (i, j)
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl
      left_inv := λ _ ↦ rfl
      right_inv := λ _ ↦ rfl }
  rw [e.finrank_eq, dI K]; simp

lemma fcD {A : M3 K} (h : D2 A) :
    dK K (Ct A) = 5 := by
  rcases h with ⟨c, u, v, hu, hv, rfl⟩
  have hshift : Ct (c • 1 + rO u v) = Ct (rO u v) := by
    ext X
    change (c • 1 + rO u v) * X = X * (c • 1 + rO u v) ↔ rO u v * X = X * rO u v
    simp only [aM, mD, smA, msC, iMul, mulI]
    constructor <;> intro hX <;> [exact add_left_cancel hX; rw [hX]]
  rw [hshift]
  have hconj (g : GL (Fin 3) K) (X : M3 K) :
      dK K (Ct (g.1 * X * g.2)) = dK K (Ct X) := by
    have h1 := mdim_conj g (0 : M3 K) X
    have h0 : g.1 * (0 : M3 K) * g.2 = 0 := by simp
    rw [h0] at h1
    have hL := mdim_scalar_left (0 : K) (g.1 * X * g.2)
    have hR := mdim_scalar_left (0 : K) X
    simp only [zSm] at hL hR
    omega
  by_cases hdot : d3 v u = 0
  · obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    rw [← hconj g, hg, finrank_cent_E02]
  · obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
    have hsmul : Ct ((d3 v u) • (E00 : M3 K)) = Ct E00 := by
      ext X
      change ((d3 v u) • E00) * X = X * ((d3 v u) • E00) ↔ E00 * X = X * E00
      simp only [smA, msC]
      exact ⟨λ hX ↦ smul_right_injective (M3 K) hdot hX, λ hX ↦ by rw [hX]⟩
    rw [← hconj g, hg, hsmul, finrank_cent_E00]

lemma mdim_transpose (A B : M3 K) : md Aᵀ Bᵀ = md A B := by
  unfold md
  let e : Mn A B ≃ₗ[K] Mn Aᵀ Bᵀ :=
    { toFun := λ Y ↦ ⟨(Y.1.1ᵀ, Y.1.2ᵀ), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨by change Aᵀ * Cᵀ = Cᵀ * Aᵀ; rw [← tM, ← tM, h1],
          by change Bᵀ * Dᵀ = Dᵀ * Bᵀ; rw [← tM, ← tM, h2], ?_⟩
        change Aᵀ * Dᵀ - Dᵀ * Aᵀ = Cᵀ * Bᵀ - Bᵀ * Cᵀ
        have h3' := ca Matrix.transpose h3
        simp only [Matrix.transpose_sub, tM] at h3'
        calc Aᵀ * Dᵀ - Dᵀ * Aᵀ = -(Dᵀ * Aᵀ - Aᵀ * Dᵀ) := by abel
          _ = -(Bᵀ * Cᵀ - Cᵀ * Bᵀ) := by rw [← h3']
          _ = Cᵀ * Bᵀ - Bᵀ * Cᵀ := by abel⟩
      invFun := λ Y ↦ ⟨(Y.1.1ᵀ, Y.1.2ᵀ), by
        rcases Y with ⟨⟨C, D⟩, h1, h2, h3⟩
        refine ⟨by
            have h1' := ca Matrix.transpose h1
            simpa only [tM, tT] using h1'.symm,
          by
            have h2' := ca Matrix.transpose h2
            simpa only [tM, tT] using h2'.symm,
          ?_⟩
        have h3' := ca Matrix.transpose h3
        simp only [Matrix.transpose_sub, tM, tT] at h3'
        change A * Dᵀ - Dᵀ * A = Cᵀ * B - B * Cᵀ
        calc A * Dᵀ - Dᵀ * A = -(Dᵀ * A - A * Dᵀ) := by abel
          _ = -(B * Cᵀ - Cᵀ * B) := by rw [← h3']
          _ = Cᵀ * B - B * Cᵀ := by abel⟩
      map_add' := λ _ _ ↦ sB (pE (tA _ _) (tA _ _))
      map_smul' := λ _ _ ↦ sB (pE (tS _ _) (tS _ _))
      left_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE (tT C) (tT D))
      right_inv := λ ⟨⟨C, D⟩, _⟩ ↦ sB (pE (tT C) (tT D)) }
  exact e.finrank_eq.symm

/-- Case `d = 10` of Region II: `B = c • A` with `c ≠ 0` and `IsDeg2 A`. -/
lemma mdim_rankOne_parallel_both {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hpu : PL u₁ u₂) (hpv : PL v₁ v₂) :
    md (rO u₁ v₁) (rO u₂ v₂) = 10 := by
  rcases hpu with ⟨a, ha, rfl⟩
  rcases hpv with ⟨b, hb, rfl⟩
  have hB : rO (a • u₁) (b • v₁) = (a * b) • rO u₁ v₁ := by
    ext i j; simp [rO]; ring
  rw [hB, mdim_symm, mdim_smul_left (mZ ha hb), mdim_symm]
  unfold md
  let A := rO u₁ v₁
  let e : Mn A A ≃ₗ[K] Ct A × Ct A :=
    { toFun := λ Y ↦ (⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, Y.2.2.1⟩)
      invFun := λ Z ↦ ⟨(Z.1.1, Z.2.1), ⟨Z.1.2, Z.2.2, by
        have h1 : A * Z.2.1 = Z.2.1 * A := Z.2.2
        have h2 : A * Z.1.1 = Z.1.1 * A := Z.1.2
        rw [h1, subS, ← h2, subS]⟩⟩
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl
      left_inv := λ ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := λ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod,
    fcD (show D2 A from ⟨0, u₁, v₁, hu₁, hv₁, by simp [A]⟩)]

/-- Case `d = 8` of Region II: `u₁ ∥ u₂` and `v₁ ∦ v₂` (or vice versa via transpose). -/
lemma mdim_rankOne_parallel_u {u v₁ v₂ : Fin 3 → K}
    (hu : u ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hnp : ¬ PL v₁ v₂) :
    md (rO u v₁) (rO u v₂) = 8 := by
  classical
  -- Map `(C, D) ∈ cent (u v₁^T) × cent (u v₂^T)` to `Cᵀ v₂ + Dᵀ v₁ - α v₂ - β v₁ ∈ u^⊥` (dim 2)!
  let A := rO u v₁
  let B := rO u v₂
  have hα_uniq (C : M3 K) (α₁ α₂ : K) (h1 : C.mulVec u = α₁ • u) (h2 : C.mulVec u = α₂ • u) : α₁ = α₂ :=
    smul_left_injective K hu (h1.symm.trans h2)
  have hα_fun : ∃ α : Ct A →ₗ[K] K, ∀ C : Ct A, C.1.mulVec u = α C • u ∧ C.1ᵀ.mulVec v₁ = α C • v₁ := by
    have hex : ∀ C : Ct A, ∃ a : K, C.1.mulVec u = a • u ∧ C.1ᵀ.mulVec v₁ = a • v₁ :=
      λ C ↦ (mcR hu hv₁ C.1).mp C.2
    choose f hf using hex
    refine ⟨{
      toFun := f
      map_add' := λ C₁ C₂ ↦ hα_uniq (C₁.1 + C₂.1) _ _ (hf (C₁ + C₂)).1 (by
        change (C₁.1 + C₂.1).mulVec u = (f C₁ + f C₂) • u
        rw [aV, (hf C₁).1, (hf C₂).1, aS])
      map_smul' := λ r C ↦ hα_uniq (r • C.1) _ _ (hf (r • C)).1 (by
        change (r • C.1).mulVec u = (r * f C) • u
        rw [uV, (hf C).1, smS]) }, hf⟩
  have hβ_fun : ∃ β : Ct B →ₗ[K] K, ∀ D : Ct B, D.1.mulVec u = β D • u ∧ D.1ᵀ.mulVec v₂ = β D • v₂ := by
    have hex : ∀ D : Ct B, ∃ b : K, D.1.mulVec u = b • u ∧ D.1ᵀ.mulVec v₂ = b • v₂ :=
      λ D ↦ (mcR hu hv₂ D.1).mp D.2
    choose f hf using hex
    refine ⟨{
      toFun := f
      map_add' := λ D₁ D₂ ↦ hα_uniq (D₁.1 + D₂.1) _ _ (hf (D₁ + D₂)).1 (by
        change (D₁.1 + D₂.1).mulVec u = (f D₁ + f D₂) • u
        rw [aV, (hf D₁).1, (hf D₂).1, aS])
      map_smul' := λ r D ↦ hα_uniq (r • D.1) _ _ (hf (r • D)).1 (by
        change (r • D.1).mulVec u = (r * f D) • u
        rw [uV, (hf D).1, smS]) }, hf⟩
  obtain ⟨α, hα⟩ := hα_fun
  obtain ⟨β, hβ⟩ := hβ_fun
  let L : (Ct A × Ct B) →ₗ[K] (V3 K) :=
    { toFun := λ Z ↦ Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁
      map_add' := λ Z₁ Z₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, tA,
          aV, map_add, aS]; abel
      map_smul' := λ r Z ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, tS,
          uV, map_smul, smE, smS, RingHom.id_apply, smul_sub,
          sD] }
  -- `maninSub A B` is linearly equivalent to `ker L`!
  have hker_eq : dK K (Mn A B) = dK K (ker L) := by
    have hmem_iff (Z : Ct A × Ct B) :
        (Z.1.1, Z.2.1) ∈ Mn A B ↔ Z ∈ ker L := by
      rw [iK]
      have h3 : A * Z.2.1 - Z.2.1 * A = Z.1.1 * B - B * Z.1.1 ↔
          rO u (Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁) = rO u (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by
        dsimp [A, B]
        rw [rmA, amR, (hβ Z.2).1,
          amR, rmA, (hα Z.1).1]
        have hsub (w₁ w₂ : V3 K) : rO u w₁ - rO u w₂ = rO u (w₁ - w₂) := by
          ext i j; simp [rO, mul_sub]
        have hsmul (c : K) (w : V3 K) : rO (c • u) w = rO u (c • w) := by
          ext i j; simp [rO]; ring
        rw [hsmul, hsmul, hsub, hsub]
      have hcancel (w₁ w₂ : V3 K) : rO u w₁ = rO u w₂ ↔ w₁ = w₂ := by
        constructor
        · intro h
          have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 hu
          ext j
          have hij := cf (cf h i) j
          simp only [rO, oA] at hij
          exact mul_left_cancel₀ hi hij
        · rintro rfl; rfl
      constructor
      · intro hm
        have := h3.mp hm.2.2
        rw [hcancel] at this
        change Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁ = 0
        calc Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁
            = (Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁) - (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by abel
          _ = 0 := subZ.2 this
      · intro hL
        refine ⟨Z.1.2, Z.2.2, h3.mpr ((hcancel _ _).mpr ?_)⟩
        change Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁ = 0 at hL
        calc Z.2.1ᵀ.mulVec v₁ - β Z.2 • v₁
            = (Z.1.1ᵀ.mulVec v₂ + Z.2.1ᵀ.mulVec v₁ - α Z.1 • v₂ - β Z.2 • v₁) +
                (α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂) := by abel
          _ = α Z.1 • v₂ - Z.1.1ᵀ.mulVec v₂ := by rw [hL, zAdd]
    let f : Mn A B →ₗ[K] ker L :=
      { toFun := λ Y ↦ ⟨(⟨Y.1.1, Y.2.1⟩, ⟨Y.1.2, Y.2.2.1⟩), (hmem_iff _).mp Y.2⟩
        map_add' := λ _ _ ↦ rfl
        map_smul' := λ _ _ ↦ rfl }
    let g : ker L →ₗ[K] Mn A B :=
      { toFun := λ Z ↦ ⟨(Z.1.1.1, Z.1.2.1), (hmem_iff Z.1).mpr Z.2⟩
        map_add' := λ _ _ ↦ rfl
        map_smul' := λ _ _ ↦ rfl }
    let e : Mn A B ≃ₗ[K] ker L := LinearEquiv.ofLinear f g
      (LinearMap.ext λ _ ↦ rfl) (LinearMap.ext λ _ ↦ rfl)
    exact e.finrank_eq
  -- Show `range L = ker (dot3 u)` (dimension 2)!
  obtain ⟨φ, hφ⟩ := dot3_linear u
  have hrange_eq : ran L = ker φ := by
    apply le_antisymm
    · rintro _ ⟨⟨C, D⟩, rfl⟩
      rw [iK, hφ]
      dsimp [L]
      have hdot_add (x y : V3 K) : d3 u (x + y) = d3 u x + d3 u y := by
        simp [d3, mD, uA]
      have hdot_sub (x y : V3 K) : d3 u (x - y) = d3 u x - d3 u y := by
        simp [d3, mul_sub, uS]
      have hdot_smul (c : K) (x : V3 K) : d3 u (c • x) = c * d3 u x := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ i _ ↦ by ring
      have hdot_smul_any (x y : V3 K) (c : K) : d3 x (c • y) = c * d3 x y := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ i _ ↦ by ring
      have hdot_symm (x y : V3 K) : d3 x y = d3 y x := by
        simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
      rw [hdot_sub, hdot_sub, hdot_add, hdot_smul, hdot_smul]
      have h1 : d3 u (C.1ᵀ.mulVec v₂) = α C * d3 u v₂ := by
        rw [hdot_symm u, ← dMV, (hα C).1, hdot_smul_any, hdot_symm v₂]
      have h2 : d3 u (D.1ᵀ.mulVec v₁) = β D * d3 u v₁ := by
        rw [hdot_symm u, ← dMV, (hβ D).1, hdot_smul_any, hdot_symm v₁]
      rw [h1, h2]; ring
    · -- For any `w ∈ ker φ` (i.e. `dot3 u w = 0`), since `v₁, v₂` are linearly independent,
      -- there exists `z : Fin 3 → K` with `dot3 v₁ z = 0` and `dot3 v₂ z = 1`.
      -- Wait: `C = rankOne z w` satisfies `C u = (dot3 w u) z = 0` and `Cᵀ v₁ = (dot3 z v₁) w = 0`,
      -- so `C ∈ cent A` with `α C = 0`, and `Cᵀ v₂ = (dot3 z v₂) w = w`!!
      -- OH! THAT'S A 3-LINE PROOF THAT `L (C, 0) = w`!!
      intro w hw
      rw [iK, hφ] at hw
      have ⟨z, hz1, hz2⟩ : ∃ z : Fin 3 → K, d3 v₁ z = 0 ∧ d3 v₂ z = 1 := by
        obtain ⟨φ₁, hφ₁⟩ := dot3_linear v₁
        obtain ⟨φ₂, hφ₂⟩ := dot3_linear v₂
        have ⟨z', hz'1, hz'2⟩ : ∃ z', φ₁ z' = 0 ∧ φ₂ z' ≠ 0 := by
          by_contra! hall
          -- Every `z ∈ ker φ₁` is in `ker φ₂`, so `ker φ₁ ≤ ker φ₂`, hence `v₂ ∥ v₁`!
          have hker_le : ker φ₁ ≤ ker φ₂ := λ x hx ↦
            iK.mpr (hall x (iK.mp hx))
          -- Pick `x0` with `φ₁ x0 = 1`: then `φ₂ = (φ₂ x0) • φ₁`, so `v₂ = (φ₂ x0) • v₁`!
          have ⟨x0', hx0'⟩ : ∃ x, φ₁ x ≠ 0 := by
            have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
            refine ⟨eV j 1, ?_⟩
            rw [hφ₁]; simpa [d3, eA] using hj
          let x0 := (φ₁ x0')⁻¹ • x0'
          have hx0 : φ₁ x0 = 1 := by simp [x0, map_smul, mI hx0']
          have hveq : v₂ = (φ₂ x0) • v₁ := by
            ext j
            have hmem : eV j 1 - φ₁ (eV j 1) • x0 ∈ ker φ₁ := by
              rw [iK, map_sub, map_smul, hx0, smE, mulI, subS]
            have h0 := iK.mp (hker_le hmem)
            rw [map_sub, map_smul, smE, subZ, hφ₂, hφ₁] at h0
            simpa [d3, eA, mulC] using h0
          have hc0 : φ₂ x0 ≠ 0 := λ h0 ↦ hv₂ (by rw [hveq, h0, zSm])
          exact hnp ⟨φ₂ x0, hc0, hveq⟩
        exact ⟨(φ₂ z')⁻¹ • z', by rw [← hφ₁, map_smul, hz'1, smul_zero],
          by rw [← hφ₂, map_smul, smE, mI hz'2]⟩
      let C : M3 K := rO z w
      have hCu : C.mulVec u = 0 := by
        rw [rmV]
        have hwu : d3 w u = 0 := by
          rw [← hw]; simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
        rw [hwu, zSm]
      have hCv1 : Cᵀ.mulVec v₁ = 0 := by
        have hCt : Cᵀ = rO w z := by ext i j; simp [C, rO, mulC]
        have hzv1 : d3 z v₁ = 0 := by
          rw [← hz1]; simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
        rw [hCt, rmV, hzv1, zSm]
      have hC_cent : C ∈ Ct A :=
        (mcR hu hv₁ C).mpr ⟨0, by simp [hCu], by simp [hCv1]⟩
      have hαC : α ⟨C, hC_cent⟩ = 0 := hα_uniq C _ 0 (hα ⟨C, hC_cent⟩).1 (by simp [hCu])
      refine ⟨(⟨C, hC_cent⟩, 0), ?_⟩
      change Cᵀ.mulVec v₂ + (0 : M3 K)ᵀ.mulVec v₁ - α ⟨C, hC_cent⟩ • v₂ - β 0 • v₁ = w
      have hCt : Cᵀ = rO w z := by ext i j; simp [C, rO, mulC]
      have hzv2 : d3 z v₂ = 1 := by
        rw [← hz2]; simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
      rw [hCt, rmV, hzv2, iSm, hαC, map_zero, Matrix.transpose_zero,
        zMv, zSm, zSm, addZ, sub_zero, sub_zero]
  have hker_phi : dK K (ker φ) = 2 := by
    have hsurj : ran φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      have ⟨j, hj⟩ : ∃ j, u j ≠ 0 := fN.1 hu
      intro y
      refine ⟨(y * (u j)⁻¹) • eV j 1, ?_⟩
      rw [map_smul, hφ]; simp [d3, eA, hj]
    have hrt := rN φ
    rw [hsurj, finrank_top, dS, fr3] at hrt
    omega
  have hrtL := rN L
  rw [hrange_eq, hker_phi, ← hker_eq, Module.finrank_prod,
    fcD (show D2 A from ⟨0, u, v₁, hu, hv₁, by simp [A]⟩),
    fcD (show D2 B from ⟨0, u, v₂, hu, hv₂, by simp [B]⟩)] at hrtL
  change dK K (Mn A B) = 8
  omega

def psiMap (g11 g12 g21 g22 : K) : (Fin 4 → K) →ₗ[K] (Fin 5 → K) :=
  { toFun := λ z ↦
      ![z 0 * g12 + z 3 * g11,
        z 0 * g21 + z 2 * g11,
        z 1 * g12 + z 3 * g22,
        z 1 * g21 + z 2 * g22,
        z 3 * g21 - z 2 * g12]
    map_add' := λ a b ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := λ r a ↦ by ext i; fin_cases i <;> simp <;> ring }

lemma finrank_ker_psiMap [DecidableEq K] (g11 g12 g21 g22 : K)
    (h : g12 = 0 ∧ g21 = 0 → g11 ≠ 0 ∨ g22 ≠ 0) :
    dK K (ker (psiMap g11 g12 g21 g22)) =
      if g12 = 0 ∧ g21 = 0 then 2 else 1 := by
  split_ifs with h0
  · obtain ⟨hg12, hg21⟩ := h0
    have hg11_or_22 := h ⟨hg12, hg21⟩
    let e2 : ker (psiMap g11 g12 g21 g22) ≃ₗ[K] (Fin 2 → K) :=
      { toFun := λ z ↦ ![z.1 0, z.1 1]
        invFun := λ a ↦ ⟨![a 0, a 1, 0, 0], by
          rw [iK]; ext i; fin_cases i <;> simp [psiMap, hg12, hg21]⟩
        map_add' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := λ _ _ ↦ by ext i; fin_cases i <;> rfl
        left_inv := λ z ↦ by
          have hker := z.2; rw [iK] at hker
          have h0' : z.1 3 * g11 = 0 := by simpa [psiMap, hg12] using cf hker 0
          have h1' : z.1 2 * g11 = 0 := by simpa [psiMap, hg21] using cf hker 1
          have h2' : z.1 3 * g22 = 0 := by simpa [psiMap, hg12] using cf hker 2
          have h3' : z.1 2 * g22 = 0 := by simpa [psiMap, hg21] using cf hker 3
          have hz23 : z.1 2 = 0 ∧ z.1 3 = 0 := by
            rcases hg11_or_22 with h11 | h22
            · exact ⟨(mulZ.1 h1').resolve_right h11, (mulZ.1 h0').resolve_right h11⟩
            · exact ⟨(mulZ.1 h3').resolve_right h22, (mulZ.1 h2').resolve_right h22⟩
          apply sB; ext i; fin_cases i
          · rfl
          · rfl
          · exact hz23.1.symm
          · exact hz23.2.symm
        right_inv := λ a ↦ by ext i; fin_cases i <;> rfl }
    rw [e2.finrank_eq, dI K]; simp
  · have hor : g12 ≠ 0 ∨ g21 ≠ 0 := by tauto
    rcases hor with hg12 | hg21
    · let e1 : ker (psiMap g11 g12 g21 g22) ≃ₗ[K] K :=
        { toFun := λ z ↦ z.1 3
          invFun := λ t ↦ ⟨![-(t * g11) * g12⁻¹, -(t * g22) * g12⁻¹, t * g21 * g12⁻¹, t], by
            rw [iK]; ext i; fin_cases i <;> simp [psiMap] <;> field_simp [hg12] <;> ring⟩
          map_add' := λ _ _ ↦ rfl
          map_smul' := λ _ _ ↦ rfl
          left_inv := λ z ↦ by
            have hker := z.2; rw [iK] at hker
            have h0' : z.1 0 * g12 + z.1 3 * g11 = 0 := cf hker 0
            have h2' : z.1 1 * g12 + z.1 3 * g22 = 0 := cf hker 2
            have h4' : z.1 3 * g21 - z.1 2 * g12 = 0 := cf hker 4
            apply sB; ext i; fin_cases i
            · simp; field_simp [hg12]; linear_combination -h0'
            · simp; field_simp [hg12]; linear_combination -h2'
            · simp; field_simp [hg12]; linear_combination h4'
            · rfl
          right_inv := λ _ ↦ rfl }
      rw [e1.finrank_eq, dS]
    · let e1 : ker (psiMap g11 g12 g21 g22) ≃ₗ[K] K :=
        { toFun := λ z ↦ z.1 2
          invFun := λ t ↦ ⟨![-(t * g11) * g21⁻¹, -(t * g22) * g21⁻¹, t, t * g12 * g21⁻¹], by
            rw [iK]; ext i; fin_cases i <;> simp [psiMap] <;> field_simp [hg21] <;> ring⟩
          map_add' := λ _ _ ↦ rfl
          map_smul' := λ _ _ ↦ rfl
          left_inv := λ z ↦ by
            have hker := z.2; rw [iK] at hker
            have h1' : z.1 0 * g21 + z.1 2 * g11 = 0 := cf hker 1
            have h3' : z.1 1 * g21 + z.1 2 * g22 = 0 := cf hker 3
            have h4' : z.1 3 * g21 - z.1 2 * g12 = 0 := cf hker 4
            apply sB; ext i; fin_cases i
            · simp; field_simp [hg21]; linear_combination -h1'
            · simp; field_simp [hg21]; linear_combination -h3'
            · rfl
            · simp; field_simp [hg21]; linear_combination -h4'
          right_inv := λ _ ↦ rfl }
      rw [e1.finrank_eq, dS]

set_option maxHeartbeats 1200000 in
lemma mdim_rankOne_nonparallel_core {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hliV2 : LinearIndependent K ![v₁, v₂])
    (bU bV : Module.Basis (Fin 3) K (V3 K))
    (hbU0 : bU 0 = u₁) (hbU1 : bU 1 = u₂) (hbV0 : bV 0 = v₁) (hbV1 : bV 1 = v₂)
    (eCoord : M3 K ≃ₗ[K] M3 K)
    (heCoord : ∀ M i j, eCoord M i j = d3 (bV i) (M.mulVec (bU j))) :
    md (rO u₁ v₁) (rO u₂ v₂) =
      4 + dK K (ker (psiMap (d3 v₁ u₁) (d3 v₁ u₂) (d3 v₂ u₁) (d3 v₂ u₂))) := by
  classical
  let g11 := d3 v₁ u₁
  let g12 := d3 v₁ u₂
  let g21 := d3 v₂ u₁
  let g22 := d3 v₂ u₂
  let A := rO u₁ v₁
  let B := rO u₂ v₂
  let Ψ := psiMap g11 g12 g21 g22
  let coord : M3 K → M3 K := λ M ↦ eCoord M
  have hcoord_eq : ∀ M i j, coord M i j = d3 (bV i) (M.mulVec (bU j)) := heCoord
  -- Show `maninSub A B ≃ₗ[K] (Fin 4 → K) × ker Ψ` (where `Fin 4 → K` is `(p₁, q₂, c33, d33)`)!
  let CmatFun : ((Fin 4 → K) × ker Ψ) → M3 K := λ w ↦
    Matrix.of λ i j ↦
      match i, j with
      | 0, j => (w.1 1 - w.2.1 0) * d3 (bV 0) (bU j)
      | 1, j => w.2.1 2 * d3 (bV 0) (bU j) + w.1 1 * d3 (bV 1) (bU j)
      | 2, 0 => (w.1 1 - w.2.1 0) * d3 (bV 2) (bU 0)
      | 2, 1 => w.2.1 3 * d3 (bV 2) (bU 0) + w.1 1 * d3 (bV 2) (bU 1)
      | 2, 2 => w.1 2
  let DmatFun : ((Fin 4 → K) × ker Ψ) → M3 K := λ w ↦
    Matrix.of λ i j ↦
      match i, j with
      | 0, j => w.1 0 * d3 (bV 0) (bU j) + w.2.1 3 * d3 (bV 1) (bU j)
      | 1, j => (w.1 0 - w.2.1 1) * d3 (bV 1) (bU j)
      | 2, 0 => w.1 0 * d3 (bV 2) (bU 0) + w.2.1 2 * d3 (bV 2) (bU 1)
      | 2, 1 => (w.1 0 - w.2.1 1) * d3 (bV 2) (bU 1)
      | 2, 2 => w.1 3
  let Φ : ((Fin 4 → K) × ker Ψ) →ₗ[K] (M3 K × M3 K) :=
    { toFun := λ w ↦ (eCoord.symm (CmatFun w), eCoord.symm (DmatFun w))
      map_add' := λ w₁ w₂ ↦ by
        apply pE <;> simp only [Prod.fst_add, Prod.snd_add] <;> rw [← map_add] <;> congr 1 <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [CmatFun, DmatFun, Matrix.add_apply, oA, Prod.fst_add, Prod.snd_add,
            aA, Submodule.coe_add] <;> ring
      map_smul' := λ r w ↦ by
        apply pE <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;>
          rw [← map_smul] <;> congr 1 <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [CmatFun, DmatFun, sC, oA, Prod.smul_fst, Prod.smul_snd,
            sA, Submodule.coe_smul_of_tower, smE] <;> ring }
  have hΦ1 (w) : eCoord (Φ w).1 = CmatFun w := eCoord.apply_symm_apply (CmatFun w)
  have hΦ2 (w) : eCoord (Φ w).2 = DmatFun w := eCoord.apply_symm_apply (DmatFun w)
  -- Helper: `M.mulVec (bU j) = w` iff `∀ i, coord M i j = dot3 (bV i) w`, and similarly for `Mᵀ.mulVec (bV i)`.
  have hmul_iff (M : M3 K) (j : Fin 3) (w : V3 K) :
      M.mulVec (bU j) = w ↔ ∀ i : Fin 3, coord M i j = d3 (bV i) w := by
    constructor
    · rintro rfl i; exact hcoord_eq M i j
    · intro h
      ext r
      have hrepr := bV.sum_repr (eV r (1 : K))
      have hdot_eq : d3 (eV r (1 : K)) (M.mulVec (bU j)) = d3 (eV r (1 : K)) w := by
        rw [← hrepr]
        simp only [sum3]
        rw [dotLeft3, dotLeft3, ← hcoord_eq M 0 j, ← hcoord_eq M 1 j, ← hcoord_eq M 2 j, h 0, h 1, h 2]
      simpa [d3, eA] using hdot_eq
  have htmul_iff (M : M3 K) (i : Fin 3) (w : V3 K) :
      Mᵀ.mulVec (bV i) = w ↔ ∀ j : Fin 3, coord M i j = d3 w (bU j) := by
    constructor
    · rintro rfl j; rw [hcoord_eq]; exact dMV (bV i) M (bU j)
    · intro h
      ext r
      have hrepr := bU.sum_repr (eV r (1 : K))
      have hdot_eq : d3 (Mᵀ.mulVec (bV i)) (eV r (1 : K)) = d3 w (eV r (1 : K)) := by
        rw [← hrepr]
        simp only [sum3]
        rw [dotRight3, dotRight3, ← dMV, ← dMV, ← dMV,
          ← hcoord_eq M i 0, ← hcoord_eq M i 1, ← hcoord_eq M i 2, h 0, h 1, h 2]
      simpa [d3, eA] using hdot_eq
  -- Check that `Φ` maps into `maninSub A B`
  have hΦ_mem (w : (Fin 4 → K) × ker Ψ) : Φ w ∈ Mn A B := by
    have hker := w.2.2
    rw [iK] at hker
    have he0 : w.2.1 0 * g12 + w.2.1 3 * g11 = 0 := cf hker 0
    have he1 : w.2.1 0 * g21 + w.2.1 2 * g11 = 0 := cf hker 1
    have he2 : w.2.1 1 * g12 + w.2.1 3 * g22 = 0 := cf hker 2
    have he3 : w.2.1 1 * g21 + w.2.1 2 * g22 = 0 := cf hker 3
    have he4 : w.2.1 3 * g21 - w.2.1 2 * g12 = 0 := cf hker 4
    let p₁ := w.1 0; let q₂ := w.1 1; let x := w.2.1 0; let y := w.2.1 1
    let p₂ := w.2.1 2; let q₁ := w.2.1 3; let α := q₂ - x; let β := p₁ - y
    have hCu1 : (Φ w).1.mulVec u₁ = α • u₁ := by
      rw [← hbU0, hmul_iff]
      intro i
      have h : coord (Φ w).1 i 0 = CmatFun w i 0 := cf (cf (hΦ1 w) i) 0
      rw [h, hbU0]
      rw [dotRight1]
      fin_cases i
      · simp only [Fin.zero_eta, CmatFun, oA, hbV0, hbU0, α, q₂, x]
      · simp only [Fin.mk_one, CmatFun, oA, hbV0, hbV1, hbU0]
        dsimp [α, p₂, q₂, x, g11, g21] at he1 ⊢; linear_combination he1
      · change α * d3 (bV 2) (bU 0) = α * d3 (bV 2) u₁; rw [hbU0]
    have hCv1 : (Φ w).1ᵀ.mulVec v₁ = α • v₁ := by
      rw [← hbV0, htmul_iff]
      intro j
      have h : coord (Φ w).1 0 j = CmatFun w 0 j := cf (cf (hΦ1 w) 0) j
      rw [h, hbV0]
      simp only [CmatFun, oA, hbV0, α, q₂, x, d3, sA, smE,
        sum3]; ring
    have hCu2 : (Φ w).1.mulVec u₂ = q₁ • u₁ + q₂ • u₂ := by
      rw [← hbU1, hmul_iff]
      intro i
      have h : coord (Φ w).1 i 1 = CmatFun w i 1 := cf (cf (hΦ1 w) i) 1
      rw [h, hbU1]
      rw [dotRight2]
      fin_cases i
      · simp only [Fin.zero_eta, CmatFun, oA, hbV0, hbU1]
        dsimp [α, q₁, q₂, x, g11, g12] at he0 ⊢; linear_combination -he0
      · simp only [Fin.mk_one, CmatFun, oA, hbV0, hbV1, hbU1]
        dsimp [p₂, q₁, q₂, g12, g21] at he4 ⊢; linear_combination -he4
      · change q₁ * d3 (bV 2) (bU 0) + q₂ * d3 (bV 2) (bU 1) = q₁ * d3 (bV 2) u₁ + q₂ * d3 (bV 2) u₂
        rw [hbU0, hbU1]
    have hCv2 : (Φ w).1ᵀ.mulVec v₂ = p₂ • v₁ + q₂ • v₂ := by
      rw [← hbV1, htmul_iff]
      intro j
      have h : coord (Φ w).1 1 j = CmatFun w 1 j := cf (cf (hΦ1 w) 1) j
      rw [h, hbV1]
      rw [dotLeft2]; simp only [CmatFun, oA, hbV0, hbV1, p₂, q₂]
    have hDu2 : (Φ w).2.mulVec u₂ = β • u₂ := by
      rw [← hbU1, hmul_iff]
      intro i
      have h : coord (Φ w).2 i 1 = DmatFun w i 1 := cf (cf (hΦ2 w) i) 1
      rw [h, hbU1]
      rw [dotRight1]
      fin_cases i
      · simp only [Fin.zero_eta, DmatFun, oA, hbV0, hbV1, hbU1]
        dsimp [β, p₁, q₁, y, g12, g22] at he2 ⊢; linear_combination he2
      · simp only [Fin.mk_one, DmatFun, oA, hbV1, hbU1, β, p₁, y]
      · change β * d3 (bV 2) (bU 1) = β * d3 (bV 2) u₂; rw [hbU1]
    have hDv2 : (Φ w).2ᵀ.mulVec v₂ = β • v₂ := by
      rw [← hbV1, htmul_iff]
      intro j
      have h : coord (Φ w).2 1 j = DmatFun w 1 j := cf (cf (hΦ2 w) 1) j
      rw [h, hbV1]
      rw [dotLeft1]; simp only [DmatFun, oA, hbV1, β, p₁, y]
    have hDu1 : (Φ w).2.mulVec u₁ = p₁ • u₁ + p₂ • u₂ := by
      rw [← hbU0, hmul_iff]
      intro i
      have h : coord (Φ w).2 i 0 = DmatFun w i 0 := cf (cf (hΦ2 w) i) 0
      rw [h, hbU0]
      rw [dotRight2]
      fin_cases i
      · simp only [Fin.zero_eta, DmatFun, oA, hbV0, hbV1, hbU0]
        dsimp [p₁, p₂, q₁, g12, g21] at he4 ⊢; linear_combination he4
      · simp only [Fin.mk_one, DmatFun, oA, hbV1, hbU0]
        dsimp [β, p₁, p₂, y, g21, g22] at he3 ⊢; linear_combination -he3
      · change p₁ * d3 (bV 2) (bU 0) + p₂ * d3 (bV 2) (bU 1) = p₁ * d3 (bV 2) u₁ + p₂ * d3 (bV 2) u₂
        rw [hbU0, hbU1]
    have hDv1 : (Φ w).2ᵀ.mulVec v₁ = p₁ • v₁ + q₁ • v₂ := by
      rw [← hbV0, htmul_iff]
      intro j
      have h : coord (Φ w).2 0 j = DmatFun w 0 j := cf (cf (hΦ2 w) 0) j
      rw [h, hbV0]
      rw [dotLeft2]; simp only [DmatFun, oA, hbV0, hbV1, p₁, q₁]
    refine ⟨(mcR hu₁ hv₁ _).mpr ⟨α, hCu1, hCv1⟩,
      (mcR hu₂ hv₂ _).mpr ⟨β, hDu2, hDv2⟩, ?_⟩
    dsimp [A, B]
    rw [rmA, amR, amR, rmA,
      hDv1, hDu1, hCu2, hCv2]
    ext i j
    simp only [Matrix.sub_apply, rO, oA, aA, sA, smE]
    ring
  -- Check `Φ` is injective
  have hΦ_inj : Inj Φ := by
    rw [← kB]
    ext w
    simp only [iK, Submodule.mem_bot]
    constructor
    · intro hw
      have hC0 : (Φ w).1 = 0 := ca Prod.fst hw
      have hD0 : (Φ w).2 = 0 := ca Prod.snd hw
      have hCm : eCoord (Φ w).1 = 0 := by rw [hC0, map_zero]
      have hDm : eCoord (Φ w).2 = 0 := by rw [hD0, map_zero]
      -- From `hC0 = 0`, `c33 = 0` and `Cmat = 0`; from `hD0 = 0`, `d33 = 0` and `Dmat = 0`.
      have hCmat : ∀ i j, CmatFun w i j = 0 := λ i j ↦ by
        rw [← hΦ1 w]; exact cf (cf hCm i) j
      have hDmat : ∀ i j, DmatFun w i j = 0 := λ i j ↦ by
        rw [← hΦ2 w]; exact cf (cf hDm i) j
      have hα0 : w.1 1 - w.2.1 0 = 0 := by
        -- `α • v₁ = 0` since `∀ j, α * dot3 v₁ (bU j) = 0`!
        by_contra hne
        have hdot0 : ∀ j : Fin 3, d3 v₁ (bU j) = 0 := λ j ↦ by
          have := hCmat 0 j
          simp only [CmatFun, oA, hbV0] at this
          exact (mulZ.1 this).resolve_left hne
        have ⟨r, hr⟩ : ∃ r, v₁ r ≠ 0 := fN.1 hv₁
        have h0 : d3 v₁ (eV r (1 : K)) = 0 := by
          rw [← bU.sum_repr (eV r (1 : K))]
          simp only [sum3]
          rw [dotRight3, hdot0 0, hdot0 1, hdot0 2]; ring
        exact hr (by simpa [d3, eA] using h0)
      have hβ0 : w.1 0 - w.2.1 1 = 0 := by
        by_contra hne
        have hdot0 : ∀ j : Fin 3, d3 v₂ (bU j) = 0 := λ j ↦ by
          have := hDmat 1 j
          simp only [DmatFun, oA, hbV1] at this
          exact (mulZ.1 this).resolve_left hne
        have ⟨r, hr⟩ : ∃ r, v₂ r ≠ 0 := fN.1 hv₂
        have h0 : d3 v₂ (eV r (1 : K)) = 0 := by
          rw [← bU.sum_repr (eV r (1 : K))]
          simp only [sum3]
          rw [dotRight3, hdot0 0, hdot0 1, hdot0 2]; ring
        exact hr (by simpa [d3, eA] using h0)
      have hp2q2 : w.2.1 2 = 0 ∧ w.1 1 = 0 := by
        have hcomb : w.2.1 2 • v₁ + w.1 1 • v₂ = 0 := by
          ext r
          have hdot0 : ∀ j : Fin 3, d3 (w.2.1 2 • v₁ + w.1 1 • v₂) (bU j) = 0 := λ j ↦ by
            have := hCmat 1 j
            simp only [CmatFun, oA, hbV0, hbV1] at this
            rw [dotLeft2]; exact this
          have h0 : d3 (w.2.1 2 • v₁ + w.1 1 • v₂) (eV r (1 : K)) = 0 := by
            rw [← bU.sum_repr (eV r (1 : K))]
            simp only [sum3]
            rw [dotRight3, hdot0 0, hdot0 1, hdot0 2]; ring
          simpa [d3, eA] using h0
        have h01 := (LI.1 hliV2) ![w.2.1 2, w.1 1]
          (by simpa [sum2] using hcomb)
        exact ⟨h01 0, h01 1⟩
      have hp1q1 : w.1 0 = 0 ∧ w.2.1 3 = 0 := by
        have hcomb : w.1 0 • v₁ + w.2.1 3 • v₂ = 0 := by
          ext r
          have hdot0 : ∀ j : Fin 3, d3 (w.1 0 • v₁ + w.2.1 3 • v₂) (bU j) = 0 := λ j ↦ by
            have := hDmat 0 j
            simp only [DmatFun, oA, hbV0, hbV1] at this
            rw [dotLeft2]; exact this
          have h0 : d3 (w.1 0 • v₁ + w.2.1 3 • v₂) (eV r (1 : K)) = 0 := by
            rw [← bU.sum_repr (eV r (1 : K))]
            simp only [sum3]
            rw [dotRight3, hdot0 0, hdot0 1, hdot0 2]; ring
          simpa [d3, eA] using h0
        have h01 := (LI.1 hliV2) ![w.1 0, w.2.1 3]
          (by simpa [sum2] using hcomb)
        exact ⟨h01 0, h01 1⟩
      have hc33 : w.1 2 = 0 := hCmat 2 2
      have hd33 : w.1 3 = 0 := hDmat 2 2
      have hx0 : w.2.1 0 = 0 := by linear_combination -hα0 + hp2q2.2
      have hy0 : w.2.1 1 = 0 := by linear_combination -hβ0 + hp1q1.1
      apply pE
      · ext i; fin_cases i
        · exact hp1q1.1
        · exact hp2q2.2
        · exact hc33
        · exact hd33
      · apply sB; ext i; fin_cases i
        · exact hx0
        · exact hy0
        · exact hp2q2.1
        · exact hp1q1.2
    · rintro rfl; simp
  -- Check `Φ` is surjective onto `maninSub A B`
  have hΦ_surj : ∀ Y ∈ Mn A B, ∃ w, Φ w = Y := by
    rintro ⟨C, D⟩ ⟨hC, hD, h3⟩
    obtain ⟨α, hCu1, hCv1⟩ := (mcR hu₁ hv₁ C).mp hC
    obtain ⟨β, hDu2, hDv2⟩ := (mcR hu₂ hv₂ D).mp hD
    -- Expand `D u₁, C u₂` in `bU` and `Dᵀ v₁, Cᵀ v₂` in `bV`
    let rDu := bU.repr (D.mulVec u₁)
    let rCu := bU.repr (C.mulVec u₂)
    let rDv := bV.repr (Dᵀ.mulVec v₁)
    let rCv := bV.repr (Cᵀ.mulVec v₂)
    -- In `h3 : rankOne u₁ (Dᵀ v₁) - rankOne (D u₁) v₁ = rankOne (C u₂) v₂ - rankOne u₂ (Cᵀ v₂)`,
    -- apply `bU.repr` on left and `bV.repr` on right! Actually just compute `dot3 (bV_dual) ...`
    -- Even simpler: construct dual vectors `u_dual` and `v_dual` from `bU` and `bV`!
    -- Wait: `bU.coord k (M.mulVec w)` is linear! Even simpler: apply `M.mulVec` to `v_dual`!
    have hex_dual (b : Module.Basis (Fin 3) K (V3 K)) (k : Fin 3) :
        ∃ w : Fin 3 → K, ∀ i : Fin 3, d3 w (b i) = if i = k then 1 else 0 := by
      let f : (V3 K) →ₗ[K] K := b.coord k
      refine ⟨λ r ↦ f (eV r 1), λ i ↦ ?_⟩
      have hbi : b i = ∑ r : Fin 3, (b i r) • (eV r (1 : K) : V3 K) := by
        ext s; simp [eA]
      have h1 : f (b i) = ∑ r : Fin 3, (b i r) * f (eV r 1) := by
        conv_lhs => rw [hbi]
        rw [map_sum]
        refine sQ rfl λ r _ ↦ by rw [map_smul, smE]
      have h2 : f (b i) = if i = k then 1 else 0 := by
        dsimp [f]; rw [b.coord_apply, b.repr_self, Finsupp.single_apply, eq_comm]
      rw [← h2, h1]
      simp only [d3]
      refine sQ rfl λ r _ ↦ mulC _ _
    obtain ⟨u'0, hu'0⟩ := hex_dual bU 0
    obtain ⟨u'1, hu'1⟩ := hex_dual bU 1
    obtain ⟨u'2, hu'2⟩ := hex_dual bU 2
    obtain ⟨v'0, hv'0⟩ := hex_dual bV 0
    obtain ⟨v'1, hv'1⟩ := hex_dual bV 1
    obtain ⟨v'2, hv'2⟩ := hex_dual bV 2
    -- For any `M = rankOne a b`, `dot3 w1 (M.mulVec w2) = (dot3 w1 a) * (dot3 b w2)`!
    have hpair (a b w1 w2 : V3 K) :
        d3 w1 ((rO a b).mulVec w2) = d3 w1 a * d3 b w2 := by
      rw [rmV]
      simp only [d3, sA, smE, mS, sum_mul]
      rw [sumC]
      refine sQ rfl λ i _ ↦ sQ rfl λ j _ ↦ by ring
    have hdot_symm (x y : V3 K) : d3 x y = d3 y x := by
      simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
    have heval (w1 w2 : V3 K) :
        d3 w1 u₁ * d3 (Dᵀ.mulVec v₁) w2 - d3 w1 (D.mulVec u₁) * d3 v₁ w2 =
          d3 w1 (C.mulVec u₂) * d3 v₂ w2 - d3 w1 u₂ * d3 (Cᵀ.mulVec v₂) w2 := by
      have h3' : rO u₁ (Dᵀ.mulVec v₁) - rO (D.mulVec u₁) v₁ =
          rO (C.mulVec u₂) v₂ - rO u₂ (Cᵀ.mulVec v₂) := by
        simpa [A, B, rmA, amR] using h3
      have h := ca (λ M : M3 K ↦ d3 w1 (M.mulVec w2)) h3'
      have hsub (M₁ M₂ : M3 K) : d3 w1 ((M₁ - M₂).mulVec w2) =
          d3 w1 (M₁.mulVec w2) - d3 w1 (M₂.mulVec w2) := by
        simp [sV, d3, mul_sub, uS]
      rw [hsub, hsub, hpair, hpair, hpair, hpair] at h
      exact h
    -- Extract `rDu 2 = 0`, `rCu 2 = 0`, `rDv 2 = 0`, `rCv 2 = 0`, and the 4 tensor equations!
    have hdot_bU (w : V3 K) (k : Fin 3) (hk : ∀ i, d3 w (bU i) = if i = k then 1 else 0)
        (x : V3 K) : d3 w x = bU.repr x k := by
      rw [← bU.sum_repr x]
      simp only [sum3]
      rw [dotRight3, hk 0, hk 1, hk 2]
      fin_cases k <;> simp
    have hdot_bV (w : V3 K) (k : Fin 3) (hk : ∀ i, d3 w (bV i) = if i = k then 1 else 0)
        (x : V3 K) : d3 x w = bV.repr x k := by
      rw [hdot_symm, ← bV.sum_repr x]
      simp only [sum3]
      rw [dotRight3, hk 0, hk 1, hk 2]
      fin_cases k <;> simp
    have hrDu2 : rDu 2 = 0 := by
      have h := heval u'2 v'0
      simp only [hdot_bU u'2 2 hu'2, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDu, hbU0] using h
    have hrCu2 : rCu 2 = 0 := by
      have h := heval u'2 v'1
      simp only [hdot_bU u'2 2 hu'2, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCu, hbU1] using h.symm
    have hrDv2 : rDv 2 = 0 := by
      have h := heval u'0 v'2
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'2 2 hv'2, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, hbV0] using h
    have hrCv2 : rCv 2 = 0 := by
      have h := heval u'1 v'2
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'2 2 hv'2, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCv, hbV1] using h.symm
    have heq00 : rDv 0 = rDu 0 := by
      have h := heval u'0 v'0
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, rDu, hbU0, hbV0, subZ] using h
    have heq01 : rDv 1 = rCu 0 := by
      have h := heval u'0 v'1
      simp only [hdot_bU u'0 0 hu'0, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rDv, rCu, hbU1, hbV0] using h
    have heq10 : rCv 0 = rDu 1 := by
      have h := heval u'1 v'0
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'0 0 hv'0, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      simpa [rCv, rDu, hbU0, hbV1] using h.symm
    have heq11 : rCv 1 = rCu 1 := by
      have h := heval u'1 v'1
      simp only [hdot_bU u'1 1 hu'1, hdot_bV v'1 1 hv'1, ← hbU0, ← hbU1, ← hbV0, ← hbV1,
        bU.repr_self, bV.repr_self, Finsupp.single_apply] at h
      have h' : 0 = rCu 1 - rCv 1 := by simpa [rCu, rCv, hbU1, hbV1] using h
      exact (subZ.1 h'.symm).symm
    have hDu1 : D.mulVec u₁ = rDu 0 • u₁ + rDu 1 • u₂ := by
      have h := bU.sum_repr (D.mulVec u₁)
      rw [sum3] at h
      rw [← h, show bU.repr (D.mulVec u₁) 2 = 0 from hrDu2, zSm, addZ, hbU0, hbU1]
    have hCu2 : C.mulVec u₂ = rCu 0 • u₁ + rCu 1 • u₂ := by
      have h := bU.sum_repr (C.mulVec u₂)
      rw [sum3] at h
      rw [← h, show bU.repr (C.mulVec u₂) 2 = 0 from hrCu2, zSm, addZ, hbU0, hbU1]
    have hDv1 : Dᵀ.mulVec v₁ = rDu 0 • v₁ + rCu 0 • v₂ := by
      have h := bV.sum_repr (Dᵀ.mulVec v₁)
      rw [sum3] at h
      rw [← h, show bV.repr (Dᵀ.mulVec v₁) 2 = 0 from hrDv2, zSm, addZ, hbV0, hbV1,
        show bV.repr (Dᵀ.mulVec v₁) 0 = rDu 0 from heq00,
        show bV.repr (Dᵀ.mulVec v₁) 1 = rCu 0 from heq01]
    have hCv2 : Cᵀ.mulVec v₂ = rDu 1 • v₁ + rCu 1 • v₂ := by
      have h := bV.sum_repr (Cᵀ.mulVec v₂)
      rw [sum3] at h
      rw [← h, show bV.repr (Cᵀ.mulVec v₂) 2 = 0 from hrCv2, zSm, addZ, hbV0, hbV1,
        show bV.repr (Cᵀ.mulVec v₂) 0 = rDu 1 from heq10,
        show bV.repr (Cᵀ.mulVec v₂) 1 = rCu 1 from heq11]
    -- Now check `z = ![rCu 1 - α, rDu 0 - β, rDu 1, rCu 0] ∈ ker Ψ`!
    let z : Fin 4 → K := ![rCu 1 - α, rDu 0 - β, rDu 1, rCu 0]
    have hz_ker : z ∈ ker Ψ := by
      rw [iK]
      have hlinR (a b : K) (w : V3 K) : d3 w (a • u₁ + b • u₂) = a * d3 w u₁ + b * d3 w u₂ := by
        simp only [d3, aA, sA, smE, mD, uA,
          mS]; congr 1 <;> refine sQ rfl λ k _ ↦ by ring
      have hlinL (a b : K) (w : V3 K) : d3 (a • v₁ + b • v₂) w = a * d3 v₁ w + b * d3 v₂ w := by
        simp only [d3, aA, sA, smE, aM, uA,
          mS]; congr 1 <;> refine sQ rfl λ k _ ↦ by ring
      have hlinS (c : K) (x y : V3 K) : d3 (c • x) y = c * d3 x y := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ k _ ↦ by ring
      have hlinSR (c : K) (x y : V3 K) : d3 x (c • y) = c * d3 x y := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ k _ ↦ by ring
      have hc12 : α * g12 = rCu 0 * g11 + rCu 1 * g12 := by
        have h := dMV v₁ C u₂
        rw [hCu2, hCv1, hlinR, hlinS] at h; exact h.symm
      have hc21 : α * g21 = rDu 1 * g11 + rCu 1 * g21 := by
        have h := dMV v₂ C u₁
        rw [hCu1, hCv2, hlinSR, hlinL] at h; exact h
      have hd12 : β * g12 = rDu 0 * g12 + rCu 0 * g22 := by
        have h := dMV v₁ D u₂
        rw [hDu2, hDv1, hlinSR, hlinL] at h; exact h
      have hd21 : β * g21 = rDu 0 * g21 + rDu 1 * g22 := by
        have h := dMV v₂ D u₁
        rw [hDu1, hDv2, hlinR, hlinS] at h; exact h.symm
      have hc22 : rCu 0 * g21 = rDu 1 * g12 := by
        have h := dMV v₂ C u₂
        rw [hCu2, hCv2, hlinR, hlinL] at h; linear_combination h
      ext i; fin_cases i
      · change (rCu 1 - α) * g12 + rCu 0 * g11 = 0; linear_combination -hc12
      · change (rCu 1 - α) * g21 + rDu 1 * g11 = 0; linear_combination -hc21
      · change (rDu 0 - β) * g12 + rCu 0 * g22 = 0; linear_combination -hd12
      · change (rDu 0 - β) * g21 + rDu 1 * g22 = 0; linear_combination -hd21
      · change rCu 0 * g21 - rDu 1 * g12 = 0; linear_combination hc22
    refine ⟨(![rDu 0, rCu 1, coord C 2 2, coord D 2 2], ⟨z, hz_ker⟩), ?_⟩
    apply pE
    · apply eCoord.injective; rw [hΦ1]; ext i j
      rw [heCoord C i j]
      fin_cases i
      · change (rCu 1 - (rCu 1 - α)) * d3 (bV 0) (bU j) = d3 (bV 0) (C.mulVec (bU j))
        rw [hbV0, dMV, hCv1]
        simp only [sub_sub_cancel, d3, sA, smE, sum3]; ring
      · change rDu 1 * d3 (bV 0) (bU j) + rCu 1 * d3 (bV 1) (bU j) = d3 (bV 1) (C.mulVec (bU j))
        rw [hbV1, dMV, hCv2]
        simp only [hbV0, hbV1, d3, aA, sA, smE, sum3]; ring
      · fin_cases j
        · change (rCu 1 - (rCu 1 - α)) * d3 (bV 2) (bU 0) = d3 (bV 2) (C.mulVec (bU 0))
          rw [hbU0, hCu1]
          simp only [sub_sub_cancel, d3, sA, smE, sum3]; ring
        · change rCu 0 * d3 (bV 2) (bU 0) + rCu 1 * d3 (bV 2) (bU 1) = d3 (bV 2) (C.mulVec (bU 1))
          rw [hbU1, hCu2]
          simp only [hbU0, d3, aA, sA, smE, sum3]; ring
        · change coord C 2 2 = d3 (bV 2) (C.mulVec (bU 2)); exact heCoord C 2 2
    · apply eCoord.injective; rw [hΦ2]; ext i j
      rw [heCoord D i j]
      fin_cases i
      · change rDu 0 * d3 (bV 0) (bU j) + rCu 0 * d3 (bV 1) (bU j) = d3 (bV 0) (D.mulVec (bU j))
        rw [hbV0, dMV, hDv1]
        simp only [hbV0, hbV1, d3, aA, sA, smE, sum3]; ring
      · change (rDu 0 - (rDu 0 - β)) * d3 (bV 1) (bU j) = d3 (bV 1) (D.mulVec (bU j))
        rw [hbV1, dMV, hDv2]
        simp only [sub_sub_cancel, d3, sA, smE, sum3]; ring
      · fin_cases j
        · change rDu 0 * d3 (bV 2) (bU 0) + rDu 1 * d3 (bV 2) (bU 1) = d3 (bV 2) (D.mulVec (bU 0))
          rw [hbU0, hDu1]
          simp only [hbU1, d3, aA, sA, smE, sum3]; ring
        · change (rDu 0 - (rDu 0 - β)) * d3 (bV 2) (bU 1) = d3 (bV 2) (D.mulVec (bU 1))
          rw [hbU1, hDu2]
          simp only [sub_sub_cancel, d3, sA, smE, sum3]; ring
        · change coord D 2 2 = d3 (bV 2) (D.mulVec (bU 2)); exact heCoord D 2 2
  -- Hence `mdim A B = 4 + dimK (ker Ψ)`!
  let f : ((Fin 4 → K) × ker Ψ) →ₗ[K] Mn A B :=
    { toFun := λ w ↦ ⟨Φ w, hΦ_mem w⟩
      map_add' := λ w₁ w₂ ↦ sB (map_add Φ w₁ w₂)
      map_smul' := λ r w ↦ sB (map_smul Φ r w) }
  let e : ((Fin 4 → K) × ker Ψ) ≃ₗ[K] Mn A B := LinearEquiv.ofBijective f
    ⟨λ w₁ w₂ h ↦ hΦ_inj (ca Subtype.val h),
     λ Y ↦ let ⟨w, hw⟩ := hΦ_surj Y.1 Y.2; ⟨w, sB hw⟩⟩
  unfold md
  rw [← e.finrank_eq, Module.finrank_prod, dI K]; simp; rfl

/-- Unified proof of `d = 6` and `d = 5` in Region II (`u₁ ∦ u₂` and `v₁ ∦ v₂`). -/
lemma mdim_rankOne_nonparallel [DecidableEq K] {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hnpu : ¬ PL u₁ u₂) (hnpv : ¬ PL v₁ v₂) :
    md (rO u₁ v₁) (rO u₂ v₂) = if d3 v₁ u₂ = 0 ∧ d3 v₂ u₁ = 0 then 6 else 5 := by
  classical
  have hli_pair (x₁ x₂ : V3 K) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hnp : ¬ PL x₁ x₂) :
      LinearIndependent K ![x₁, x₂] := by
    rw [LI]
    intro c hc
    simp only [sum2, row0, row1] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hnp ⟨-(c 1)⁻¹ * c 0, by
        intro h0
        have hc0 : c 0 = 0 := by
          have := mulZ.1 h0
          exact this.resolve_left (neg_ne_zero.mpr (inv_ne_zero h1))
        rw [hc0, zSm, zAdd] at hc
        exact h1 ((smZ.1 hc).resolve_right hx₂), ?_⟩
      have h' : c 1 • x₂ = -(c 0 • x₁) := eN hc
      calc x₂ = (c 1)⁻¹ • (c 1 • x₂) := by rw [smS, mI h1, iSm]
        _ = (c 1)⁻¹ • (-(c 0 • x₁)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • x₁ := by rw [smul_neg, smS]; simp [neg_mul]
    rw [hc1, zSm, addZ] at hc
    have hc0 : c 0 = 0 := (smZ.1 hc).resolve_right hx₁
    intro i; fin_cases i <;> assumption
  have extend_pair (x₁ x₂ : V3 K) (hli : LinearIndependent K ![x₁, x₂]) :
      ∃ x₃ : Fin 3 → K, LinearIndependent K ![x₁, x₂, x₃] := by
    have hdim2 : dK K (span K ({x₁, x₂} : Set (V3 K))) = 2 := by
      have hset : ({x₁, x₂} : Set (V3 K)) = Set.range ![x₁, x₂] := by ext y; simp [or_comm]
      rw [hset, finrank_span_eq_card hli, cfN]
    have hne : span K ({x₁, x₂} : Set (V3 K)) ≠ ⊤ := by
      intro ht; rw [ht, finrank_top, fr3] at hdim2; omega
    obtain ⟨x₃, hx₃⟩ : ∃ x₃, x₃ ∉ span K ({x₁, x₂} : Set (V3 K)) := by
      by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
    refine ⟨x₃, ?_⟩
    rw [LI]
    intro c hc
    simp only [sum3, row0, row1, row2,
      hdC, tlC] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hx₃
      have h' : c 2 • x₃ = -(c 0 • x₁ + c 1 • x₂) := eN hc
      have hx3' : x₃ = (c 2)⁻¹ • (-(c 0 • x₁ + c 1 • x₂)) := by
        rw [← h', smS, mI h2, iSm]
      rw [hx3']
      exact sM _ _ (Submodule.neg_mem _ (aI _
        (sM _ _ (iS (by simp)))
        (sM _ _ (iS (by simp)))))
    rw [hc2, zSm, addZ] at hc
    have h01 := (LI.1 hli) ![c 0, c 1]
      (by simpa [sum2] using hc)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  have hliU2 := hli_pair u₁ u₂ hu₁ hu₂ hnpu
  have hliV2 := hli_pair v₁ v₂ hv₁ hv₂ hnpv
  obtain ⟨u₃, hliU⟩ := extend_pair u₁ u₂ hliU2
  obtain ⟨v₃, hliV⟩ := extend_pair v₁ v₂ hliV2
  let bU : Module.Basis (Fin 3) K (V3 K) :=
    basisOfLinearIndependentOfCardEqFinrank hliU (by rw [cfN, fr3])
  let bV : Module.Basis (Fin 3) K (V3 K) :=
    basisOfLinearIndependentOfCardEqFinrank hliV (by rw [cfN, fr3])
  let coord : M3 K →ₗ[K] M3 K :=
    { toFun := λ M ↦ Matrix.of λ i j ↦ d3 (bV i) (M.mulVec (bU j))
      map_add' := λ M₁ M₂ ↦ by
        ext i j; simp [aV, d3, mD, uA]
      map_smul' := λ r M ↦ by
        ext i j; simp only [uV, d3, sA, smE,
          oA, sC, RingHom.id_apply, mS]
        refine sQ rfl λ k _ ↦ by ring }
  have hcoord_bij : Function.Bijective coord := by
    have hinj : Inj coord := by
      rw [← kB]
      ext M
      simp only [iK, Submodule.mem_bot]
      constructor
      · intro hM
        have hdot0 (i j : Fin 3) : d3 (bV i) (M.mulVec (bU j)) = 0 := cf (cf hM i) j
        have hmul0 (j : Fin 3) : M.mulVec (bU j) = 0 := by
          ext r
          have hrepr := bV.sum_repr (eV r (1 : K))
          have h0 : d3 (eV r (1 : K)) (M.mulVec (bU j)) = 0 := by
            rw [← hrepr]
            simp only [sum3]
            rw [dotLeft3, hdot0 0 j, hdot0 1 j, hdot0 2 j]; ring
          simpa [d3, eA] using h0
        apply meV
        intro x
        rw [← bU.sum_repr x, vU]
        simp [vS, hmul0]
      · rintro rfl; ext i j; simp [coord, d3]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eCoord : M3 K ≃ₗ[K] M3 K := LinearEquiv.ofBijective coord hcoord_bij
  have hcore := mdim_rankOne_nonparallel_core hu₁ hv₁ hu₂ hv₂ hliV2 bU bV
    (by simp [bU]) (by simp [bU]) (by simp [bV]) (by simp [bV]) eCoord (λ _ _ _ ↦ rfl)
  rw [hcore, finrank_ker_psiMap]
  · split_ifs <;> rfl
  · rintro ⟨hg12, hg21⟩
    by_contra! hall
    obtain ⟨hg11, hg22⟩ := hall
    obtain ⟨φ₁, hφ₁⟩ := dot3_linear v₁
    obtain ⟨φ₂, hφ₂⟩ := dot3_linear v₂
    have hle : span K ({u₁, u₂} : Set (V3 K)) ≤ ker φ₁ ⊓ ker φ₂ := by
      rw [span_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨by change φ₁ x = 0; rw [hφ₁]; exact hg11, by change φ₂ x = 0; rw [hφ₂]; exact hg21⟩
      · exact ⟨by change φ₁ x = 0; rw [hφ₁]; exact hg12, by change φ₂ x = 0; rw [hφ₂]; exact hg22⟩
    have hdim_span : dK K (span K ({u₁, u₂} : Set (V3 K))) = 2 := by
      have hset : ({u₁, u₂} : Set (V3 K)) = Set.range ![u₁, u₂] := by ext y; simp [or_comm]
      rw [hset, finrank_span_eq_card hliU2, cfN]
    have hker1 : dK K (ker φ₁) = 2 := by
      have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
      have hsurj : ran φ₁ = ⊤ := by
        rw [Submodule.eq_top_iff']; intro y; refine ⟨(y * (v₁ j)⁻¹) • eV j 1, ?_⟩
        rw [map_smul, hφ₁]; simp [d3, eA, hj]
      have hrt := rN φ₁
      rw [hsurj, finrank_top, dS, fr3] at hrt; omega
    have hker_ne : ker φ₁ ≠ ker φ₂ := by
      intro heq
      have ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
      let x0 := (v₁ j)⁻¹ • (eV j (1 : K) : V3 K)
      have hx0 : φ₁ x0 = 1 := by rw [map_smul, hφ₁]; simp [x0, d3, eA, hj]
      have hveq : v₂ = (φ₂ x0) • v₁ := by
        ext r
        have hmem : eV r 1 - φ₁ (eV r 1) • x0 ∈ ker φ₁ := by
          rw [iK, map_sub, map_smul, hx0, smE, mulI, subS]
        rw [heq] at hmem
        have h0 := iK.mp hmem
        rw [map_sub, map_smul, smE, subZ, hφ₂, hφ₁] at h0
        simpa [d3, eA, mulC] using h0
      exact hnpv ⟨φ₂ x0, λ h0 ↦ hv₂ (by rw [hveq, h0, zSm]), hveq⟩
    have hinf_lt : ker φ₁ ⊓ ker φ₂ < ker φ₁ := by
      apply lt_of_le_of_ne inf_le_left
      intro heq
      have hle2 : ker φ₁ ≤ ker φ₂ := heq ▸ inf_le_right
      have hker2 : dK K (ker φ₂) = 2 := by
        have ⟨j, hj⟩ : ∃ j, v₂ j ≠ 0 := fN.1 hv₂
        have hsurj : ran φ₂ = ⊤ := by
          rw [Submodule.eq_top_iff']; intro y; refine ⟨(y * (v₂ j)⁻¹) • eV j 1, ?_⟩
          rw [map_smul, hφ₂]; simp [d3, eA, hj]
        have hrt := rN φ₂
        rw [hsurj, finrank_top, dS, fr3] at hrt; omega
      exact hker_ne (sT hle2 (by omega))
    have h1 := dM hle
    have h2 := dT hinf_lt
    omega

lemma mdim_rankOne_parallel_v {u₁ u₂ v : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv : v ≠ 0) (hnp : ¬ PL u₁ u₂) :
    md (rO u₁ v) (rO u₂ v) = 8 := by
  have h1 : (rO u₁ v)ᵀ = rO v u₁ := by ext i j; simp [rO, mulC]
  have h2 : (rO u₂ v)ᵀ = rO v u₂ := by ext i j; simp [rO, mulC]
  rw [← mdim_transpose, h1, h2]
  exact mdim_rankOne_parallel_u hv hu₁ hu₂ hnp

open Classical in
lemma mdim_deg2 {c₁ c₂ : K} {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    md (c₁ • 1 + rO u₁ v₁) (c₂ • 1 + rO u₂ v₂) =
      if PL u₁ u₂ then if PL v₁ v₂ then 10 else 8 else
      if PL v₁ v₂ then 8 else if d3 v₁ u₂ = 0 ∧ d3 v₂ u₁ = 0 then 6 else 5 := by
  rw [addC, mAS, addC, maR]
  split_ifs with hu hv hv h
  · exact mdim_rankOne_parallel_both hu₁ hv₁ hu hv
  · obtain ⟨a, ha, rfl⟩ := hu
    rw [show rO (a • u₁) v₂ = a • rO u₁ v₂ by ext; simp [rO, mulA], mdim_symm,
      mdim_smul_left ha, mdim_symm, mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hv]
  · obtain ⟨a, ha, rfl⟩ := hv
    rw [show rO u₂ (a • v₁) = a • rO u₂ v₁ by ext; simp [rO, mul_left_comm], mdim_symm,
      mdim_smul_left ha, mdim_symm, mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hu]
  all_goals rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hu hv]; simp [h]

lemma mdim_deg2_mem {A B : M3 K} (hA : D2 A) (hB : D2 B) :
    md A B = 5 ∨ md A B = 6 ∨ md A B = 8 ∨ md A B = 10 := by
  obtain ⟨_, _, _, h₁, h₂, rfl⟩ := hA
  obtain ⟨_, _, _, h₃, h₄, rfl⟩ := hB
  rw [mdim_deg2 h₁ h₂ h₃ h₄]
  split_ifs <;> simp

/-- Complete support theorem: for ALL `A, B ∈ M_3(K)`, `mdim A B ∈ {3, 4, 5, 6, 8, 10, 18}`. -/
lemma mdim_mem_support (A B : M3 K) :
    md A B ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ) := by
  have s (A B : M3 K) (h : ¬ D2 A) : md A B ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ) := by
    by_cases hA : IS A
    · obtain ⟨c, rfl⟩ := hA
      rw [mdim_scalar_left]
      by_cases hs : IS B
      · rw [finrank_cent_of_isScalar hs]; decide
      by_cases hd : D2 B
      · rw [fcD hd]; decide
      · rw [finrank_cent_of_regular ⟨hs, hd⟩]; decide
    · have := mdim_regular_mem ⟨hA, h⟩ B
      simp at this ⊢; omega
  by_cases hA : D2 A
  · by_cases hB : D2 B
    · have := mdim_deg2_mem hA hB
      simp; omega
    · exact mdim_symm A B ▸ s B A hB
  · exact s A B hA

/-! ### Section 4B: Algebraic helpers for exact counting -/

lemma reR {u₁ v₁ u₂ v₂ : Fin 3 → K}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    rO u₁ v₁ = rO u₂ v₂ ↔ ∃ c : K, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := fN.1 hu₁
    obtain ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
    have hij : u₁ i * v₁ j = u₂ i * v₂ j := cf (cf h i) j
    have hu2i : u₂ i ≠ 0 := λ h0 ↦ mZ hi hj (by rw [hij, h0, zMul])
    let c : K := u₂ i * (u₁ i)⁻¹
    have hc : c ≠ 0 := mZ hu2i (inv_ne_zero hi)
    refine ⟨c, hc, ?_, ?_⟩
    · ext r
      have hrj : u₁ r * v₁ j = u₂ r * v₂ j := cf (cf h r) j
      have hv2j : v₂ j = c⁻¹ * v₁ j := by
        have h1 : c * v₂ j = v₁ j := by
          dsimp [c]; field_simp [hi]; linear_combination -hij
        rw [← h1, inv_mul_cancel_left₀ hc]
      simp only [sA, smE]
      rw [hv2j] at hrj
      have h2 : u₂ r * v₁ j = (c * u₁ r) * v₁ j := by
        have := ca (c * ·) hrj
        have h3 : c * (u₂ r * (c⁻¹ * v₁ j)) = u₂ r * v₁ j := by field_simp [hc]
        rw [h3] at this; linear_combination -this
      exact mul_right_cancel₀ hj h2
    · ext s
      have his : u₁ i * v₁ s = u₂ i * v₂ s := cf (cf h i) s
      simp only [sA, smE]
      dsimp [c]; field_simp [hi, hu2i]; linear_combination -his
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j; simp only [rO, oA, sA, smE]
    field_simp [hc]

lemma dNI {A : M3 K} : D2 A ↔ N1 A ∨ I1 A := by
  constructor
  · rintro ⟨c, u, v, hu, hv, rfl⟩
    by_cases h : d3 v u = 0
    · exact Or.inl ⟨c, u, v, hu, hv, h, rfl⟩
    · exact Or.inr ⟨c, u, v, hu, hv, h, rfl⟩
  · rintro (⟨c, u, v, hu, hv, _, rfl⟩ | ⟨c, u, v, hu, hv, _, rfl⟩) <;> exact ⟨c, u, v, hu, hv, rfl⟩

lemma nDI {A : M3 K} : ¬ (N1 A ∧ I1 A) := by
  rintro ⟨⟨c₁, u₁, v₁, hu₁, hv₁, h0, rfl⟩, ⟨c₂, u₂, v₂, hu₂, hv₂, hne, heq⟩⟩
  have hR := (dSU heq).2
  obtain ⟨c, hc, rfl, rfl⟩ := (reR hu₁ hv₁ hu₂ hv₂).mp hR
  apply hne
  have hdot : d3 (c⁻¹ • v₁) (c • u₁) = d3 v₁ u₁ := by
    simp only [d3, sA, smE]
    refine sQ rfl λ i _ ↦ by field_simp [hc]
  rw [hdot, h0]

lemma sDD {A : M3 K} : ¬ (IS A ∧ D2 A) := by
  rintro ⟨⟨c₁, rfl⟩, ⟨c₂, u, v, hu, hv, heq⟩⟩
  have h1 := (dSU (c₁ := c₁) (c₂ := c₂) (u₁ := 0) (v₁ := 0) (u₂ := u) (v₂ := v)
    (by rw [heq]; ext i j; simp [rO])).2
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 hu
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
  have hij := cf (cf h1 i) j
  simp [rO] at hij
  exact hij.elim hi hj

lemma isDeg2_conj (g : GL (Fin 3) K) {A : M3 K} (h : D2 A) :
    D2 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · intro h0; apply hv
    have hg : (g.1 * g.2)ᵀ = 1 := by simp
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← tM]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · rw [mD, aM, msC, smA, mulI, mulA, g.val_inv,
      ← mulA, amR, rmA]

lemma isNilp1_conj (g : GL (Fin 3) K) {A : M3 K} (h : N1 A) :
    N1 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, hdot, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · intro h0; apply hv
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← tM]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · rw [← dMV, mV, g.inv_val, iV, hdot]
  · rw [mD, aM, msC, smA, mulI, mulA, g.val_inv,
      ← mulA, amR, rmA]

lemma isIdem1_conj (g : GL (Fin 3) K) {A : M3 K} (h : I1 A) :
    I1 (g.1 * A * g.2) := by
  rcases h with ⟨c, u, v, hu, hv, hdot, rfl⟩
  refine ⟨c, g.1.mulVec u, g.2ᵀ.mulVec v, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hu
    calc u = (g.2 * g.1).mulVec u := by simp
      _ = g.2.mulVec (g.1.mulVec u) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · intro h0; apply hv
    calc v = (g.1ᵀ * g.2ᵀ).mulVec v := by rw [← tM]; simp
      _ = g.1ᵀ.mulVec (g.2ᵀ.mulVec v) := (mV _ _ _).symm
      _ = 0 := by rw [h0, mvZ]
  · rw [← dMV, mV, g.inv_val, iV]; exact hdot
  · rw [mD, aM, msC, smA, mulI, mulA, g.val_inv,
      ← mulA, amR, rmA]

lemma isScalar_conj (g : GL (Fin 3) K) {A : M3 K} (h : IS A) :
    IS (g.1 * A * g.2) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, by rw [msC, smA, mulI, g.val_inv]⟩

lemma isRegular_conj (g : GL (Fin 3) K) {A : M3 K} (h : IR A) :
    IR (g.1 * A * g.2) := by
  refine ⟨λ hs ↦ h.1 ?_, λ hd ↦ h.2 ?_⟩
  · have := isScalar_conj g⁻¹ hs
    simpa [mulA] using this
  · have := isDeg2_conj g⁻¹ hd
    simpa [mulA] using this

/-- Shifting `B` by `β • A` preserves `mdim A B` whenever `A` is regular. -/
lemma mdim_regular_add_smul {A : M3 K} (hreg : IR A) (B : M3 K) (β : K) :
    md A (B + β • A) = md A B := by
  have h1 := mrF hreg (B + β • A)
  have h2 := mrF hreg B
  have hc1 : cm A (B + β • A) = cm A B := by
    simp [cm, mD, aM, msC, smA]
  have hc2 : cm (A ^ 2) (B + β • A) = cm (A ^ 2) B := by
    simp only [cm, mD, aM, msC, smA, sq]
    rw [mulA A A A]; abel
  have hc3 : cm A ((B + β • A) ^ 2) = cm A (B ^ 2) + β • cm (A ^ 2) B := by
    simp only [cm, sq, mD, aM, msC, smA, smul_sub, sD,
      mulA]
    abel
  have hspan : span K ({cm A (B + β • A), cm (A ^ 2) (B + β • A),
        cm A ((B + β • A) ^ 2)} : Set (M3 K)) =
      span K ({cm A B, cm (A ^ 2) B, cm A (B ^ 2)} : Set (M3 K)) := by
    rw [hc1, hc2, hc3]
    apply le_antisymm
    · rw [span_le]
      rintro x (rfl | rfl | rfl)
      · exact iS (by simp)
      · exact iS (by simp)
      · exact aI _ (iS (by simp))
          (sM _ _ (iS (by simp)))
    · rw [span_le]
      rintro x (rfl | rfl | rfl)
      · exact iS (by simp)
      · exact iS (by simp)
      · have heq : cm A (B ^ 2) = (cm A (B ^ 2) + β • cm (A ^ 2) B) - β • cm (A ^ 2) B := by
          abel
        rw [heq]
        exact Submodule.sub_mem _ (iS (by simp))
          (sM _ _ (iS (by simp)))
  rw [hspan] at h1
  omega

/-- For any `IsDeg2 P`, `polySub P = span {1, P}` and every `Q ∈ polySub P` has the form `a • 1 + b • P`. -/
lemma mD2 {P : M3 K} (hP : D2 P) (Q : M3 K) :
    Q ∈ pS P ↔ ∃ a b : K, Q = a • 1 + b • P := by
  rcases hP with ⟨c, u, v, hu, hv, rfl⟩
  constructor
  · intro hQ
    rw [mpS] at hQ
    rcases hQ with ⟨a, b, d, rfl⟩
    have hsq : (c • (1 : M3 K) + rO u v) ^ 2 =
        (-(c * c + c * d3 v u)) • (1 : M3 K) + (2 * c + d3 v u) • (c • 1 + rO u v) := by
      have hR2 : rO u v * rO u v = d3 v u • rO u v := rankOne_mul_rankOne u v u v
      simp only [sq, mD, aM, msC, smA, mulI, iMul, hR2,
        sD, smS]
      ext i j; simp only [Matrix.add_apply, sC, smE]; ring
    refine ⟨a + d * (-(c * c + c * d3 v u)), b + d * (2 * c + d3 v u), ?_⟩
    rw [hsq]
    ext i j; simp only [Matrix.add_apply, sC, smE]; ring
  · rintro ⟨a, b, rfl⟩
    rw [mpS]
    exact ⟨a, b, 0, by simp⟩

lemma cent_eq_of_mem_polySub {P₁ P₂ : M3 K} (hD1 : D2 P₁) (hD2 : D2 P₂)
    (hmem : P₂ ∈ pS P₁) : Ct P₂ = Ct P₁ := by
  obtain ⟨a, b, rfl⟩ := (mD2 hD1 P₂).mp hmem
  have hb : b ≠ 0 := by
    rintro rfl; simp only [zSm, addZ] at hD2
    exact sDD ⟨⟨a, rfl⟩, hD2⟩
  ext M
  change (a • 1 + b • P₁) * M = M * (a • 1 + b • P₁) ↔ P₁ * M = M * P₁
  simp only [aM, mD, smA, msC, iMul, mulI, add_right_inj]
  exact ⟨λ h ↦ smul_right_injective (M3 K) hb h, λ h ↦ by rw [h]⟩

/-- Disjointness of `cent P \ polySub A` across distinct 2D subalgebras in `polySub A`! -/
lemma cent_inter_eq_polySub {A P₁ P₂ : M3 K} (hreg : IR A)
    (hP1 : P₁ ∈ pS A) (hP2 : P₂ ∈ pS A) (hD1 : D2 P₁) (hD2 : D2 P₂)
    (hnot : P₂ ∉ pS P₁) : Ct P₁ ⊓ Ct P₂ = pS A := by
  classical
  have hli : LinearIndependent K ![(1 : M3 K), P₁, P₂] := by
    rw [LI]
    intro c hc
    simp only [sum3, row0, row1, row2,
      hdC, tlC] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hnot
      rw [mD2 hD1]
      refine ⟨-(c 2)⁻¹ * c 0, -(c 2)⁻¹ * c 1, ?_⟩
      have h' : c 2 • P₂ = -(c 0 • 1 + c 1 • P₁) := eN hc
      calc P₂ = (c 2)⁻¹ • (c 2 • P₂) := by rw [smS, mI h2, iSm]
        _ = (c 2)⁻¹ • (-(c 0 • 1 + c 1 • P₁)) := by rw [h']
        _ = (-(c 2)⁻¹ * c 0) • 1 + (-(c 2)⁻¹ * c 1) • P₁ := by
            rw [smul_neg, sD, neg_add, smS, smS]; simp [neg_mul]
    rw [hc2, zSm, addZ] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply sDD ⟨⟨-(c 1)⁻¹ * c 0, ?_⟩, hD1⟩
      have h' : c 1 • P₁ = -(c 0 • (1 : M3 K)) := eN hc
      calc P₁ = (c 1)⁻¹ • (c 1 • P₁) := by rw [smS, mI h1, iSm]
        _ = (c 1)⁻¹ • (-(c 0 • 1)) := by rw [h']
        _ = (-(c 1)⁻¹ * c 0) • 1 := by rw [smul_neg, smS]; simp [neg_mul]
    rw [hc1, zSm, addZ] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have h10 := cf (cf hc 0) 0
      simp [h0] at h10
    intro i; fin_cases i <;> assumption
  have hspan_le : span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) ≤ pS A := by
    rw [span_le]
    rintro x (rfl | rfl | rfl)
    · change (1 : M3 K) ∈ pS A; rw [mpS]; exact ⟨1, 0, 0, by simp⟩
    · exact hP1
    · exact hP2
  have hdim_span : dK K (span K ({(1 : M3 K), P₁, P₂} : Set (M3 K))) = 3 := by
    have hset : ({(1 : M3 K), P₁, P₂} : Set (M3 K)) = Set.range ![(1 : M3 K), P₁, P₂] := by
      ext y; simp [Fin.exists_fin_succ, or_comm, or_left_comm, or_assoc]
    rw [hset, finrank_span_eq_card hli, cfN]
  have hdim_poly : dK K (pS A) = 3 := by
    rw [← cpR hreg, finrank_cent_of_regular hreg]
  have hspan_eq : span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) = pS A :=
    sT hspan_le (by omega)
  apply le_antisymm
  · intro B ⟨hB1, hB2⟩
    rw [← cpR hreg]
    have hA_mem : A ∈ span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)) := by
      rw [hspan_eq, mpS]; exact ⟨0, 1, 0, by simp⟩
    have hcomm_span : ∀ X ∈ span K ({(1 : M3 K), P₁, P₂} : Set (M3 K)), X * B = B * X := by
      intro X hX
      refine Submodule.span_induction ?_ (by simp) (λ x y _ _ hx hy ↦ by
        rw [aM, mD, hx, hy]) (λ r x _ hx ↦ by
        rw [smA, msC, hx]) hX
      rintro y (rfl | rfl | rfl)
      · simp
      · exact hB1
      · exact hB2
    exact hcomm_span A hA_mem
  · intro B hB
    rw [mpS] at hB hP1 hP2
    rcases hB with ⟨a, b, c, rfl⟩
    have hcomm_poly (X : M3 K) (hX : ∃ x y z : K, X = x • 1 + y • A + z • A ^ 2) :
        X * (a • 1 + b • A + c • A ^ 2) = (a • 1 + b • A + c • A ^ 2) * X := by
      rcases hX with ⟨x, y, z, rfl⟩
      simp only [aM, mD, smA, msC, sD, mulI, iMul, sq,
        mulA, smS]
      have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mulC]
      rw [hmc x a, hmc x b, hmc x c, hmc y a, hmc y b, hmc y c, hmc z a, hmc z b, hmc z c]
      abel
    exact ⟨hcomm_poly P₁ hP1, hcomm_poly P₂ hP2⟩

def E11 : M3 K := rO (eV 1 1) (eV 1 1)
def E12 : M3 K := rO (eV 1 1) (eV 2 1)

/-- Explicit conjugation fixing `E00` and sending a bottom-right idempotent rank-1 matrix to `Δ • E11`. -/
lemma exists_conj_block2_E11 {u v : Fin 3 → K}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hdot : d3 v u ≠ 0) :
    ∃ g : GL (Fin 3) K, g.1 * E00 * g.2 = E00 ∧ g.1 * rO u v * g.2 = d3 v u • E11 := by
  let a := u 1; let b := u 2; let c := v 1; let d := v 2
  let Δ := d3 v u
  have hΔ : Δ = a * c + b * d := by
    simp only [Δ, d3, sum3, hu0, hv0, mul_zero, zAdd]; ring
  have hΔ0 : Δ ≠ 0 := hdot
  let M : M3 K := Matrix.of λ i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => c | 1, 2 => d | 2, 1 => -b | 2, 2 => a | _, _ => 0
  let N : M3 K := Matrix.of λ i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => a * Δ⁻¹ | 1, 2 => -d * Δ⁻¹ | 2, 1 => b * Δ⁻¹ | 2, 2 => c * Δ⁻¹ | _, _ => 0
  have hMN : M * N = 1 := by
    apply bE <;>
      simp [M, N, mA, sum3] <;>
      (try (field_simp [hΔ0]; linear_combination -hΔ)) <;> (try ring)
  refine ⟨⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩, ?_, ?_⟩
  · apply bE <;>
      simp [M, N, E00, rO, mA, eA]
  · have hMu : M.mulVec u = Δ • eV 1 1 := by
      ext i; fin_cases i
      · simp [M, mv, dotProduct, sum3, hu0]
      · simp [M, mv, dotProduct, sum3, hu0]
        simp only [a, b, c, d] at hΔ; linear_combination -hΔ
      · simp [M, mv, dotProduct, sum3, hu0, a, b]; ring
    have hNv : Nᵀ.mulVec v = eV 1 1 := by
      ext i; fin_cases i
      · simp [N, mv, dotProduct, sum3, hv0]
      · simp [N, mv, dotProduct, sum3, hv0]
        field_simp [hΔ0]; simp only [a, b, c, d] at hΔ; linear_combination -hΔ
      · simp [N, mv, dotProduct, sum3, hv0, c, d]; ring
    rw [amR, rmA, hMu, hNv]
    ext i j; simp [E11, rO, Δ, mulA]

/-- Explicit conjugation fixing `E00` and sending a bottom-right nilpotent rank-1 matrix to `E12`. -/
lemma exists_conj_block2_E12 {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hdot : d3 v u = 0) :
    ∃ g : GL (Fin 3) K, g.1 * E00 * g.2 = E00 ∧ g.1 * rO u v * g.2 = E12 := by
  have hrel : u 1 * v 1 + u 2 * v 2 = 0 := by
    have := hdot; simp only [d3, sum3, hu0, hv0, mul_zero, zAdd] at this
    linear_combination this
  by_cases ha : u 1 = 0
  · have hb : u 2 ≠ 0 := by
      intro hb; apply hu; apply bC <;> assumption
    have hd : v 2 = 0 := by
      rw [ha, zMul, zAdd] at hrel; exact (mulZ.1 hrel).resolve_left hb
    have hc : v 1 ≠ 0 := by
      intro hc; apply hv; apply bC <;> assumption
    let M : M3 K := Matrix.of λ i j ↦ match i, j with
      | 0, 0 => 1 | 1, 2 => (u 2)⁻¹ | 2, 1 => v 1 | _, _ => 0
    let N : M3 K := Matrix.of λ i j ↦ match i, j with
      | 0, 0 => 1 | 1, 2 => (v 1)⁻¹ | 2, 1 => u 2 | _, _ => 0
    have hMN : M * N = 1 := by
      apply bE <;>
        simp [M, N, mA, sum3, hb, hc]
    refine ⟨⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩, ?_, ?_⟩
    · apply bE <;>
        simp [M, N, E00, rO, mA, sum3, eA]
    · apply bE <;>
        simp [M, N, E12, rO, mA, sum3, eA,
          hu0, hv0, ha, hd, hb, hc]
  · have hd : v 2 ≠ 0 := by
      intro hd
      rw [hd, mul_zero, addZ] at hrel
      have hc : v 1 = 0 := (mulZ.1 hrel).resolve_left ha
      apply hv; apply bC <;> assumption
    let M : M3 K := Matrix.of λ i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => (u 1)⁻¹ | 2, 1 => v 1 | 2, 2 => v 2 | _, _ => 0
    let N : M3 K := Matrix.of λ i j ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => u 1 | 2, 1 => -(u 1 * v 1 * (v 2)⁻¹) | 2, 2 => (v 2)⁻¹ | _, _ => 0
    have hMN : M * N = 1 := by
      apply bE <;>
        simp [M, N, mA, sum3, ha, hd] <;>
        (try (field_simp [ha, hd]; ring))
    refine ⟨⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩, ?_, ?_⟩
    · have hMe : M.mulVec (eV 0 1) = eV 0 1 := by
        apply bC <;> simp [M, mv, dotProduct, sum3]
      have hNe : Nᵀ.mulVec (eV 0 1) = eV 0 1 := by
        apply bC <;> simp [N, mv, dotProduct, sum3]
      change M * rO (eV 0 1) (eV 0 1) * N = rO (eV 0 1) (eV 0 1)
      rw [amR, rmA, hMe, hNe]
    · have hMu : M.mulVec u = eV 1 1 := by
        ext i; fin_cases i
        · simp [M, mv, dotProduct, sum3, hu0]
        · simp [M, mv, dotProduct, sum3, hu0, ha]
        · simp [M, mv, dotProduct, sum3, hu0]
          linear_combination hrel
      have hNv : Nᵀ.mulVec v = eV 2 1 := by
        ext i; fin_cases i
        · simp [N, mv, dotProduct, sum3, hv0]
        · simp [N, mv, dotProduct, sum3, hv0]
          field_simp [hd]; ring
        · simp [N, mv, dotProduct, sum3, hv0, hd]
      rw [amR, rmA, hMu, hNv]; rfl

/-- No regular matrix commutes with both `E02` and a nilpotent `P₂ ∈ cent E02 \ polySub E02`. -/
lemma no_regular_in_cent_E02_nilp {P₂ : M3 K} (hP2c : P₂ ∈ Ct (E02 : M3 K))
    (hP2n : N1 P₂) (hnot : P₂ ∉ pS (E02 : M3 K))
    {A : M3 K} (hA1 : A ∈ Ct (E02 : M3 K)) (hA2 : A ∈ Ct P₂) : ¬ IR A := by
  intro hreg
  rcases hP2n with ⟨c₂, u, v, hu, hv, hdot, rfl⟩
  have hR_cent : rO u v ∈ Ct (E02 : M3 K) := by
    change E02 * rO u v = rO u v * E02
    have h := hP2c; change E02 * (c₂ • 1 + rO u v) = (c₂ • 1 + rO u v) * E02 at h
    simp only [mD, aM, msC, smA, mulI, iMul,
      add_right_inj] at h
    exact h
  have hE := cent_E02_entries hR_cent
  have h10 : u 1 * v 0 = 0 := hE.1
  have h20 : u 2 * v 0 = 0 := hE.2.1
  have h21 : u 2 * v 1 = 0 := hE.2.2.1
  have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
  have hdot' : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by
    simpa [d3, sum3] using hdot
  -- Show `u 2 = 0` and `v 0 = 0`
  have hv0 : v 0 = 0 := by
    by_contra hv0
    have hu1 : u 1 = 0 := (mulZ.1 h10).resolve_right hv0
    have hu2 : u 2 = 0 := (mulZ.1 h20).resolve_right hv0
    rw [hu2, zMul] at h0022
    have hu0 : u 0 = 0 := (mulZ.1 h0022).resolve_right hv0
    exact hu (by apply bC <;> assumption)
  have hu2 : u 2 = 0 := by
    by_contra hu2
    have hv1 : v 1 = 0 := (mulZ.1 h21).resolve_left hu2
    rw [hv0, mul_zero] at h0022
    have hv2 : v 2 = 0 := (mulZ.1 h0022.symm).resolve_left hu2
    exact hv (by apply bC <;> assumption)
  -- Now `v 1 * u 1 = 0`, so either `u 1 = 0` or `v 1 = 0`!
  rw [hv0, hu2, zMul, mul_zero, zAdd, addZ] at hdot'
  have hA1E := cent_E02_entries hA1
  have hA_R : rO u v * A = A * rO u v := by
    have h := hA2; change (c₂ • 1 + rO u v) * A = A * (c₂ • 1 + rO u v) at h
    simp only [aM, mD, smA, msC, iMul, mulI,
      add_right_inj] at h
    exact h
  rcases mulZ.1 hdot' with hv1 | hu1
  · -- `v 1 = 0`, so `v 2 ≠ 0` and `u 1 ≠ 0` (else `rankOne u v = (u 0 * v 2) • E02`)
    have hv2 : v 2 ≠ 0 := by
      intro hv2; apply hv; apply bC <;> assumption
    have hu1 : u 1 ≠ 0 := by
      intro hu1; apply hnot
      rw [mD2 ⟨0, eV 0 1, eV 2 1, by simp, by simp, by simp [E02]⟩]
      refine ⟨c₂, u 0 * v 2, ?_⟩
      apply bE <;>
        simp [E02, rO, eA, hu1, hu2, hv0, hv1]
    have h01 := cf (cf hA_R 0) 2
    have h12 := cf (cf hA_R 1) 2
    simp only [mA, sum3, rO, oA,
      hu2, hv0, hv1, hA1E.1, hA1E.2.1, hA1E.2.2.1, mul_zero, zMul, addZ, zAdd] at h01 h12
    have hA01 : A 0 1 = 0 := by
      have h1 : A 0 1 * (u 1 * v 2) = 0 := by
        linear_combination -h01 - (u 0 * v 2) * hA1E.2.2.2
      exact (mulZ.1 h1).resolve_right (mZ hu1 hv2)
    have hA11 : A 1 1 = A 0 0 := by
      have h1 : (A 1 1 - A 0 0) * (u 1 * v 2) = 0 := by
        linear_combination -h12 - (u 1 * v 2) * hA1E.2.2.2
      exact subZ.1 ((mulZ.1 h1).resolve_right (mZ hu1 hv2))
    -- Now `A = A 0 0 • 1 + rankOne ![A 0 2, A 1 2, 0] (eV 2 1)`, so `IsScalar A ∨ IsDeg2 A`!
    by_cases h0 : A 0 2 = 0 ∧ A 1 2 = 0
    · apply hreg.1; refine ⟨A 0 0, ?_⟩
      apply bE <;>
        simp [hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA01, hA11, h0.1, h0.2]
    · apply hreg.2; refine ⟨A 0 0, ![A 0 2, A 1 2, 0], eV 2 1, ?_, by simp, ?_⟩
      · intro hvec; apply h0
        exact ⟨by simpa using cf hvec 0, by simpa using cf hvec 1⟩
      · apply bE <;>
          simp [rO, eA, hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA01, hA11]
  · -- `u 1 = 0`, so `u 0 ≠ 0` and `v 1 ≠ 0`
    have hu0 : u 0 ≠ 0 := by
      intro hu0; apply hu; apply bC <;> assumption
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hnot
      rw [mD2 ⟨0, eV 0 1, eV 2 1, by simp, by simp, by simp [E02]⟩]
      refine ⟨c₂, u 0 * v 2, ?_⟩
      apply bE <;>
        simp [E02, rO, eA, hu1, hu2, hv0, hv1]
    have h01 := cf (cf hA_R 0) 1
    have h02 := cf (cf hA_R 0) 2
    simp only [mA, sum3, rO, oA,
      hu1, hu2, hv0, hA1E.1, hA1E.2.1, hA1E.2.2.1, mul_zero, zMul, addZ, zAdd] at h01 h02
    have hA11 : A 1 1 = A 0 0 := by
      have h1 : (A 1 1 - A 0 0) * (u 0 * v 1) = 0 := by linear_combination h01
      exact subZ.1 ((mulZ.1 h1).resolve_right (mZ hu0 hv1))
    have hA12 : A 1 2 = 0 := by
      have h1 : A 1 2 * (u 0 * v 1) = 0 := by
        linear_combination h02 + (u 0 * v 2) * hA1E.2.2.2
      exact (mulZ.1 h1).resolve_right (mZ hu0 hv1)
    by_cases h0 : A 0 1 = 0 ∧ A 0 2 = 0
    · apply hreg.1; refine ⟨A 0 0, ?_⟩
      apply bE <;>
        simp [hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA11, hA12, h0.1, h0.2]
    · apply hreg.2; refine ⟨A 0 0, eV 0 1, ![0, A 0 1, A 0 2], by simp, ?_, ?_⟩
      · intro hvec; apply h0
        exact ⟨by simpa using cf hvec 1, by simpa using cf hvec 2⟩
      · apply bE <;>
          simp [rO, eA, hA1E.1, hA1E.2.1, hA1E.2.2.1, ← hA1E.2.2.2, hA11, hA12]

/-- Regular matrices in `cent E00 ∩ cent E11` are precisely `diag(a, b, c)` with `a, b, c` pairwise distinct. -/
lemma isRegular_mem_cent_E00_E11_iff (A : M3 K) :
    (A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E11 : M3 K) ∧ IR A) ↔
      ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A = diagonal ![a, b, c] := by
  constructor
  · rintro ⟨h0, h1, hreg⟩
    have h0E := cEn h0
    have h12 : A 1 2 = 0 := by
      have := cf (cf h1 1) 2
      simp [E11, rO, mA, sum3, eA] at this
      exact this
    have h21 : A 2 1 = 0 := by
      have := cf (cf h1 2) 1
      simp [E11, rO, mA, sum3, eA] at this
      exact this.symm
    have hdiag : A = diagonal ![A 0 0, A 1 1, A 2 2] := by
      apply bE <;>
        simp [diagonal, h0E.1, h0E.2.1, h0E.2.2.1, h0E.2.2.2, h12, h21]
    refine ⟨A 0 0, A 1 1, A 2 2, ?_, ?_, ?_, hdiag⟩
    · intro hab
      by_cases hac : A 0 0 = A 2 2
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; apply bE <;> simp [diagonal, ← hab, ← hac]
      · apply hreg.2; refine ⟨A 0 0, (A 2 2 - A 0 0) • eV 2 1, eV 2 1, ?_, by simp, ?_⟩
        · intro hvec; exact hac (subZ.1 (by simpa using cf hvec 2)).symm
        · rw [hdiag]; apply bE <;>
            simp [diagonal, rO, eA, ← hab]
    · intro hac
      by_cases hab : A 0 0 = A 1 1
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; apply bE <;> simp [diagonal, ← hab, ← hac]
      · apply hreg.2; refine ⟨A 0 0, (A 1 1 - A 0 0) • eV 1 1, eV 1 1, ?_, by simp, ?_⟩
        · intro hvec; exact hab (subZ.1 (by simpa using cf hvec 1)).symm
        · rw [hdiag]; apply bE <;>
            simp [diagonal, rO, eA, ← hac]
    · intro hbc
      by_cases hab : A 0 0 = A 1 1
      · apply hreg.1; refine ⟨A 0 0, ?_⟩
        rw [hdiag]; apply bE <;> simp [diagonal, ← hab, ← hbc]
      · apply hreg.2; refine ⟨A 1 1, (A 0 0 - A 1 1) • eV 0 1, eV 0 1, ?_, by simp, ?_⟩
        · intro hvec; exact hab (subZ.1 (by simpa using cf hvec 0))
        · rw [hdiag]; apply bE <;>
            simp [diagonal, rO, eA, ← hbc]
  · rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change E00 * _ = _ * E00
      apply bE <;>
        simp [E00, rO, mA, sum3, eA, diagonal]
    · change E11 * _ = _ * E11
      apply bE <;>
        simp [E11, rO, mA, sum3, eA, diagonal]
    · rintro ⟨s, hs⟩
      have h0 := cf (cf hs 0) 0
      have h1 := cf (cf hs 1) 1
      simp [diagonal] at h0 h1
      exact hab (h0.trans h1.symm)
    · rintro ⟨s, u, v, _, _, hs⟩
      -- Diagonal entries `a - s, b - s, c - s` are `u 0 * v 0, u 1 * v 1, u 2 * v 2`;
      -- off-diagonal entries `u i * v j = 0` for `i ≠ j` implies at most ONE of `a-s, b-s, c-s` is nonzero!
      have hdiag : ∀ i : Fin 3, (![a, b, c] i) - s = u i * v i := λ i ↦ by
        have := cf (cf hs i) i
        simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, sC, Matrix.one_apply_eq,
          smE, mulI, rO, oA] at this
        linear_combination this
      have hoff : ∀ i j : Fin 3, i ≠ j → u i * v j = 0 := λ i j hij ↦ by
        have := cf (cf hs i) j
        simp only [Matrix.diagonal_apply_ne _ hij, Matrix.add_apply, sC,
          Matrix.one_apply_ne hij, smul_zero, zAdd, rO, oA] at this
        exact this.symm
      have h01 : (a - s) * (b - s) = 0 := by
        rw [show a - s = u 0 * v 0 from hdiag 0, show b - s = u 1 * v 1 from hdiag 1]
        have := hoff 0 1 (by decide)
        linear_combination (v 0 * u 1) * this
      have h02 : (a - s) * (c - s) = 0 := by
        rw [show a - s = u 0 * v 0 from hdiag 0, show c - s = u 2 * v 2 from hdiag 2]
        have := hoff 0 2 (by decide)
        linear_combination (v 0 * u 2) * this
      have h12 : (b - s) * (c - s) = 0 := by
        rw [show b - s = u 1 * v 1 from hdiag 1, show c - s = u 2 * v 2 from hdiag 2]
        have := hoff 1 2 (by decide)
        linear_combination (v 1 * u 2) * this
      rcases mulZ.1 h01 with ha' | hb'
      · rcases mulZ.1 h12 with hb'' | hc''
        · exact hab (subZ.1 ha' |>.trans (subZ.1 hb'').symm)
        · exact hac (subZ.1 ha' |>.trans (subZ.1 hc'').symm)
      · rcases mulZ.1 h02 with ha'' | hc''
        · exact hab (subZ.1 ha'' |>.trans (subZ.1 hb').symm)
        · exact hbc (subZ.1 hb' |>.trans (subZ.1 hc'').symm)

/-- Regular matrices in `cent E00 ∩ cent E12` are precisely `a • 1 + b • E00 + c • E12` with `b ≠ 0 ∧ c ≠ 0`. -/
lemma isRegular_mem_cent_E00_E12_iff (A : M3 K) :
    (A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E12 : M3 K) ∧ IR A) ↔
      ∃ a b c : K, b ≠ 0 ∧ c ≠ 0 ∧ A = a • 1 + b • E00 + c • E12 := by
  constructor
  · rintro ⟨h0, h1, hreg⟩
    have h0E := cEn h0
    have h21 : A 2 1 = 0 := by
      have := cf (cf h1 1) 1
      simp [E12, rO, mA, sum3, eA] at this
      exact this
    have h1122 : A 1 1 = A 2 2 := by
      have := cf (cf h1 1) 2
      simp [E12, rO, mA, sum3, eA] at this
      exact this.symm
    have hAeq : A = A 1 1 • 1 + (A 0 0 - A 1 1) • E00 + A 1 2 • E12 := by
      apply bE <;>
        simp [E00, E12, rO, eA, h0E.1, h0E.2.1, h0E.2.2.1, h0E.2.2.2, h21, ← h1122]
    refine ⟨A 1 1, A 0 0 - A 1 1, A 1 2, ?_, ?_, hAeq⟩
    · intro hb
      by_cases hc : A 1 2 = 0
      · apply hreg.1; exact ⟨A 1 1, by rw [hAeq, hb, hc]; simp⟩
      · apply hreg.2; refine ⟨A 1 1, A 1 2 • eV 1 1, eV 2 1, ?_, by simp, ?_⟩
        · intro hvec; exact hc (by simpa using cf hvec 1)
        · rw [hAeq, hb]; apply bE <;> simp [E12, rO, eA]
    · intro hc
      by_cases hb : A 0 0 - A 1 1 = 0
      · apply hreg.1; exact ⟨A 1 1, by rw [hAeq, hb, hc]; simp⟩
      · apply hreg.2; refine ⟨A 1 1, (A 0 0 - A 1 1) • eV 0 1, eV 0 1, ?_, by simp, ?_⟩
        · intro hvec; exact hb (by simpa using cf hvec 0)
        · rw [hAeq, hc]; apply bE <;> simp [E00, rO, eA]
  · rintro ⟨a, b, c, hb, hc, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change E00 * _ = _ * E00
      apply bE <;>
        simp [E00, E12, rO, mA, sum3, eA]
    · change E12 * _ = _ * E12
      apply bE <;>
        simp [E00, E12, rO, mA, sum3, eA]
    · rintro ⟨s, hs⟩
      have h12 := cf (cf hs 1) 2
      simp [E00, E12, rO, eA] at h12
      exact hc h12
    · rintro ⟨s, u, v, _, _, hs⟩
      have h00 : a + b = s + u 0 * v 0 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 0) 0
      have h11 : a = s + u 1 * v 1 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 1) 1
      have h22 : a = s + u 2 * v 2 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 2) 2
      have h12 : c = u 1 * v 2 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 1) 2
      have h02 : 0 = u 0 * v 2 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 0) 2
      have h10 : 0 = u 1 * v 0 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 1) 0
      have h21 : 0 = u 2 * v 1 := by
        simpa [E00, E12, rO, eA] using cf (cf hs 2) 1
      have hu1 : u 1 ≠ 0 := λ h ↦ hc (by rw [h12, h, zMul])
      have hv2 : v 2 ≠ 0 := λ h ↦ hc (by rw [h12, h, mul_zero])
      have hu0 : u 0 = 0 := (mulZ.1 h02.symm).resolve_right hv2
      have hv0 : v 0 = 0 := (mulZ.1 h10.symm).resolve_left hu1
      have h00' : a + b = s := by simpa [hu0, hv0] using h00
      -- Also `u 2 * v 1 = 0`, so `u 2 = 0` (then `a = s`, contradicting `b ≠ 0`!) or `v 1 = 0` (then `a = s`, contradicting `b ≠ 0`!)
      rcases mulZ.1 h21.symm with hu2 | hv1
      · have : a = s := by simpa [hu2] using h22
        exact hb (by linear_combination h00' - this)
      · have : a = s := by simpa [hv1] using h11
        exact hb (by linear_combination h00' - this)

end Basic

/-! ### Section 5: Exact strata counting and double-counting in `ℚ` -/

section Counting

open scoped Classical

variable {K : Type} [Field K] [Fintype K]

abbrev Q (K : Type) [Fintype K] : ℚ := (fc K : ℚ)

lemma Q_ge_two : (2 : ℚ) ≤ Q K := by
  have h : 1 < fc K := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  exact_mod_cast h

lemma Q_ne_zero : Q K ≠ 0 := by linarith [Q_ge_two (K := K)]
lemma q1N : Q K - 1 ≠ 0 := by linarith [Q_ge_two (K := K)]

lemma card_fin3 : (fc (V3 K) : ℚ) = (Q K) ^ 3 := by
  simp [Q, Fintype.card_pi, prod_const]

lemma card_M3 : (fc (M3 K) : ℚ) = (Q K) ^ 9 := by
  change (fc (Fin 3 → Fin 3 → K) : ℚ) = (Q K) ^ 9
  simp [Q, Fintype.card_pi, prod_const]; ring

lemma card_M3_prod : (fc (M3 K × M3 K) : ℚ) = (Q K) ^ 18 := by
  rw [Fintype.card_prod, nM, card_M3]; ring

lemma card_filter_submodule {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    (W : Submodule K V) :
    ((Ω.filter λ x : V ↦ x ∈ W).card : ℚ) = (Q K) ^ dK K W := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K) (V := W), Nat.cast_pow]

lemma card_ker_dot3 {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Ω.filter λ u : V3 K ↦ d3 v u = 0).card : ℚ) = (Q K) ^ 2 := by
  obtain ⟨φ, hφ⟩ := dot3_linear v
  have hker : dK K (ker φ) = 2 := by
    have ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
    have hsurj : ran φ = ⊤ := by
      rw [Submodule.eq_top_iff']; intro y
      refine ⟨(y * (v j)⁻¹) • eV j 1, ?_⟩
      rw [map_smul, hφ]; simp [d3, eA, hj]
    have hrt := rN φ
    rw [hsurj, finrank_top, dS, fr3] at hrt; omega
  have hset : (Ω.filter λ u : V3 K ↦ d3 v u = 0) =
      (Ω.filter λ u : V3 K ↦ u ∈ ker φ) := by
    ext u; simp [iK, hφ]
  rw [hset, card_filter_submodule, hker]

lemma card_ker_dot3_left {u : Fin 3 → K} (hu : u ≠ 0) :
    ((Ω.filter λ v : V3 K ↦ d3 v u = 0).card : ℚ) = (Q K) ^ 2 := by
  have h : (Ω.filter λ v : V3 K ↦ d3 v u = 0) =
      (Ω.filter λ v : V3 K ↦ d3 u v = 0) := by
    ext v
    have hsym : d3 v u = d3 u v := by
      simp only [d3]; refine sQ rfl λ i _ ↦ mulC _ _
    simp [hsym]
  rw [h, card_ker_dot3 hu]

lemma card_nonzero_fin3 :
    ((Ω.filter λ u : V3 K ↦ u ≠ 0).card : ℚ) = (Q K) ^ 3 - 1 := by
  have h : (Ω.filter λ u : V3 K ↦ u ≠ 0) = Ω.erase (0 : V3 K) := by
    ext u; simp
  rw [h, sE (iU _), card_univ]
  have hpos : 1 ≤ fc (V3 K) := nP
  rw [nS hpos, card_fin3, nO]

lemma card_parallel_fin3 {u : Fin 3 → K} (hu : u ≠ 0) :
    ((Ω.filter λ x : V3 K ↦ PL u x).card : ℚ) = Q K - 1 := by
  have hbij : (Ω.filter λ x : V3 K ↦ PL u x).card =
      (Ω.filter λ c : K ↦ c ≠ 0).card := by
    symm
    refine card_bij (λ c _ ↦ c • u) ?_ ?_ ?_
    · intro c hc; simp only [iF, iU, andT] at hc ⊢
      exact ⟨c, hc, rfl⟩
    · intro c₁ _ c₂ _ h; exact smul_left_injective K hu h
    · intro x hx; simp only [iF, iU, andT] at hx
      rcases hx with ⟨c, hc, rfl⟩; exact ⟨c, by simp [hc], rfl⟩
  rw [hbij]
  have h : (Ω.filter λ c : K ↦ c ≠ 0) = Ω.erase (0 : K) := by ext c; simp
  rw [h, sE (iU _), card_univ]
  have hpos : 1 ≤ fc K := nP
  rw [nS hpos, nO]

/-- Fiber counting lemma: if `f : S → T` maps `S` onto `T` with every fiber of size `m`, then `|S| = m * |T|`. -/
lemma card_eq_mul_of_fiber_card {α β : Type} [Fintype α] [Fintype β]
    (S : Finset α) (T : Finset β) (f : α → β) (m : ℕ)
    (hmaps : ∀ a ∈ S, f a ∈ T)
    (hfiber : ∀ b ∈ T, (S.filter λ a ↦ f a = b).card = m) :
    S.card = T.card * m := by
  have h1 : S.filter (λ a ↦ f a ∈ T) = S := filter_true_of_mem hmaps
  rw [← h1, ← sz (s := S) (t := T) (g := f)]
  have h2 : ∑ b ∈ T, (S.filter λ a ↦ f a = b).card = ∑ _b ∈ T, m :=
    sQ rfl hfiber
  rw [h2, sum_const, smE]

/-- General rank-1 counting: for any `U, V : Finset (V3 K)` closed under nonzero scaling and excluding `0`,
    `{rankOne u v | u ∈ U, v ∈ V}` has cardinality `(|U| * |V|) / (q - 1)` in `ℚ`. -/
lemma card_image_rankOne (U V : Finset (V3 K))
    (hU0 : ∀ u ∈ U, u ≠ 0) (hV0 : ∀ v ∈ V, v ≠ 0)
    (hUsc : ∀ c : K, c ≠ 0 → ∀ u ∈ U, c • u ∈ U)
    (hVsc : ∀ c : K, c ≠ 0 → ∀ v ∈ V, c • v ∈ V) :
    (((U ×ˢ V).image (λ p ↦ rO p.1 p.2)).card : ℚ) * (Q K - 1) =
      (U.card : ℚ) * (V.card : ℚ) := by
  have hfib : (U ×ˢ V).card =
      ((U ×ˢ V).image (λ p ↦ rO p.1 p.2)).card * (fc K - 1) := by
    refine card_eq_mul_of_fiber_card (U ×ˢ V) ((U ×ˢ V).image (λ p ↦ rO p.1 p.2))
      (λ p ↦ rO p.1 p.2) (fc K - 1) (λ p hp ↦ mem_image_of_mem _ hp) ?_
    intro R hR
    rcases iI.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hu₀ : u₀ ∈ U := (iP.1 hp₀).1
    have hv₀ : v₀ ∈ V := (iP.1 hp₀).2
    have hbij : ((U ×ˢ V).filter λ p ↦ rO p.1 p.2 = rO u₀ v₀).card =
        (Ω.filter λ c : K ↦ c ≠ 0).card := by
      symm
      refine card_bij (λ c _ ↦ (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [iF, iU, andT, iP] at hc ⊢
        refine ⟨⟨hUsc c hc u₀ hu₀, hVsc c⁻¹ (inv_ne_zero hc) v₀ hv₀⟩, ?_⟩
        exact ((reR (hU0 u₀ hu₀) (hV0 v₀ hv₀)
          (hU0 _ (hUsc c hc u₀ hu₀)) (hV0 _ (hVsc c⁻¹ (inv_ne_zero hc) v₀ hv₀))).mpr
          ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq
        exact smul_left_injective K (hU0 u₀ hu₀) (ca Prod.fst heq)
      · intro p hp
        simp only [iF, iP] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (reR (hU0 u₀ hu₀) (hV0 v₀ hv₀)
          (hU0 p.1 hp.1.1) (hV0 p.2 hp.1.2)).mp hp.2.symm
        exact ⟨c, by simp [hc], pE hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Ω.filter λ c : K ↦ c ≠ 0) = Ω.erase (0 : K) := by ext c; simp
    rw [h, sE (iU _), card_univ]
  have hcast := ca (Nat.cast (R := ℚ)) hfib
  rw [sp, nM, nM,
    nS (nP : 1 ≤ fc K), nO] at hcast
  exact hcast.symm

/-- Matrix type counts in `M_3(K)`. -/
lemma card_isScalar :
    ((Ω.filter λ A : M3 K ↦ IS A).card : ℚ) = Q K := by
  have hbij : (Ω.filter λ A : M3 K ↦ IS A).card = fc K := by
    rw [← card_univ]; symm
    refine card_bij (λ c _ ↦ c • (1 : M3 K)) ?_ ?_ ?_
    · intro c _; exact iF.2 ⟨iU _, c, rfl⟩
    · intro c₁ _ c₂ _ h
      have h00 := cf (cf h 0) 0; simpa using h00
    · intro A hA; simp only [iF, iU, andT] at hA
      rcases hA with ⟨c, rfl⟩; exact ⟨c, iU _, rfl⟩
  rw [hbij]

lemma scalarRankInj (S : Finset (V3 K × V3 K)) :
    ∀ p₁ ∈ (Ω : Finset K) ×ˢ S.image (λ p ↦ rO p.1 p.2),
    ∀ p₂ ∈ (Ω : Finset K) ×ˢ S.image (λ p ↦ rO p.1 p.2),
    p₁.1 • (1 : M3 K) + p₁.2 = p₂.1 • 1 + p₂.2 → p₁ = p₂ := by
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [iP, iU, andT, iI] at hp₁ hp₂
  rcases hp₁ with ⟨⟨u₁, v₁⟩, _, hR1⟩
  rcases hp₂ with ⟨⟨u₂, v₂⟩, _, hR2⟩
  rw [← hR1, ← hR2] at heq
  have ⟨hc, hReq⟩ := dSU heq
  exact pE hc (by rw [← hR1, ← hR2, hReq])

lemma card_isDeg2 :
    ((Ω.filter λ A : M3 K ↦ D2 A).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
  let U : Finset (V3 K) := Ω.filter λ u ↦ u ≠ 0
  let Rset : Finset (M3 K) := (U ×ˢ U).image (λ p ↦ rO p.1 p.2)
  have hR : (Rset.card : ℚ) * (Q K - 1) = ((Q K) ^ 3 - 1) * ((Q K) ^ 3 - 1) := by
    have h := card_image_rankOne U U (λ u hu ↦ (iF.1 hu).2)
      (λ v hv ↦ (iF.1 hv).2)
      (λ c hc u hu ↦ iF.2 ⟨iU _, mN hc (iF.1 hu).2⟩)
      (λ c hc v hv ↦ iF.2 ⟨iU _, mN hc (iF.1 hv).2⟩)
    rw [card_nonzero_fin3] at h; exact h
  have hbij : (Ω.filter λ A : M3 K ↦ D2 A).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, U, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [iF, iU, andT, iP] at huv ⊢
      exact ⟨p.1, u, v, huv.1, huv.2, rfl⟩
    · exact scalarRankInj (U ×ˢ U)
    · intro A hA
      simp only [iF, iU, andT] at hA
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      refine ⟨(c, rO u v), iP.2 ⟨iU _, ?_⟩, rfl⟩
      exact iI.mpr ⟨(u, v), iP.2
        ⟨iF.2 ⟨iU _, hu⟩,
         iF.2 ⟨iU _, hv⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM]
  have h1 : (Rset.card : ℚ) = ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
    apply mul_right_cancel₀ (q1N (K := K))
    rw [hR]; ring
  rw [h1]; ring

lemma card_isNilp1 :
    ((Ω.filter λ A : M3 K ↦ N1 A).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) := by
  let S : Finset ((V3 K) × (V3 K)) :=
    Ω.filter λ p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ d3 p.2 p.1 = 0
  let Rset : Finset (M3 K) := S.image (λ p ↦ rO p.1 p.2)
  have hS : (S.card : ℚ) = ((Q K) ^ 3 - 1) * ((Q K) ^ 2 - 1) := by
    have hsum : S.card = ∑ v ∈ Ω.filter (λ v : V3 K ↦ v ≠ 0),
        (Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ d3 v u = 0).card := by
      have h1 : S.filter (λ p ↦ p.2 ∈ Ω.filter (λ v : V3 K ↦ v ≠ 0)) = S :=
        filter_true_of_mem λ p hp ↦ by simp [(iF.1 hp).2.2.1]
      rw [← h1, ← sz (s := S)
        (t := Ω.filter λ v : V3 K ↦ v ≠ 0) (g := Prod.snd)]
      refine sQ rfl λ v hv ↦ ?_
      have hv0 : v ≠ 0 := (iF.1 hv).2
      refine card_bij (λ p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp; simp only [iF, iU, andT, S] at hp ⊢
        exact ⟨hp.1.1, hp.2 ▸ hp.1.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [iF] at hp₁ hp₂
        exact pE h (hp₁.2.trans hp₂.2.symm)
      · intro u hu; simp only [iF, iU, andT] at hu
        exact ⟨(u, v), by simp [S, hu.1, hv0, hu.2], rfl⟩
    rw [hsum, cS]
    have heach : ∀ v ∈ Ω.filter (λ v : V3 K ↦ v ≠ 0),
        ((Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ d3 v u = 0).card : ℚ) = (Q K) ^ 2 - 1 := by
      intro v hv
      have hv0 : v ≠ 0 := (iF.1 hv).2
      have hset : (Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ d3 v u = 0) =
          (Ω.filter λ u : V3 K ↦ d3 v u = 0).erase 0 := by
        ext u; simp [and_comm]
      have h0mem : (0 : V3 K) ∈ Ω.filter (λ u : V3 K ↦ d3 v u = 0) :=
        iF.2 ⟨iU _, by simp [d3]⟩
      rw [hset, sE h0mem,
        nS (one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3 hv0, nO]
    rw [sQ rfl heach, sum_const, nE, card_nonzero_fin3]
  have hfib : S.card = Rset.card * (fc K - 1) := by
    refine card_eq_mul_of_fiber_card S Rset (λ p ↦ rO p.1 p.2) (fc K - 1)
      (λ p hp ↦ mem_image_of_mem _ hp) ?_
    intro R hR
    rcases iI.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hp₀' := (iF.1 hp₀).2
    have hbij : (S.filter λ p ↦ rO p.1 p.2 = rO u₀ v₀).card =
        (Ω.filter λ c : K ↦ c ≠ 0).card := by
      symm
      refine card_bij (λ c _ ↦ (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [iF, iU, andT, S] at hc ⊢
        have hdot : d3 (c⁻¹ • v₀) (c • u₀) = 0 := by
          have : d3 (c⁻¹ • v₀) (c • u₀) = d3 v₀ u₀ := by
            simp only [d3, sA, smE]
            refine sQ rfl λ i _ ↦ by field_simp [hc]
          rw [this, hp₀'.2.2]
        refine ⟨⟨mN hc hp₀'.1, mN (inv_ne_zero hc) hp₀'.2.1, hdot⟩, ?_⟩
        exact ((reR hp₀'.1 hp₀'.2.1 (mN hc hp₀'.1)
          (mN (inv_ne_zero hc) hp₀'.2.1)).mpr ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq; exact smul_left_injective K hp₀'.1 (ca Prod.fst heq)
      · intro p hp; simp only [iF, iU, andT, S] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (reR hp₀'.1 hp₀'.2.1
          hp.1.1 hp.1.2.1).mp hp.2.symm
        exact ⟨c, by simp [hc], pE hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Ω.filter λ c : K ↦ c ≠ 0) = Ω.erase (0 : K) := by ext c; simp
    rw [h, sE (iU _), card_univ]
  have hR : (Rset.card : ℚ) = ((Q K) ^ 3 - 1) * (Q K + 1) := by
    apply mul_right_cancel₀ (q1N (K := K))
    have hcast := ca (Nat.cast (R := ℚ)) hfib
    rw [nM, nS (nP : 1 ≤ fc K), nO] at hcast
    rw [← hcast, hS]; ring
  have hbij : (Ω.filter λ A : M3 K ↦ N1 A).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, S, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [iF, iU, andT] at huv ⊢
      exact ⟨p.1, u, v, huv.1, huv.2.1, huv.2.2, rfl⟩
    · exact scalarRankInj S
    · intro A hA
      simp only [iF, iU, andT] at hA
      rcases hA with ⟨c, u, v, hu, hv, hdot, rfl⟩
      exact ⟨(c, rO u v), iP.2 ⟨iU _,
        iI.mpr ⟨(u, v), by simp [S, hu, hv, hdot], rfl⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM, hR]; ring

lemma card_isIdem1 :
    ((Ω.filter λ A : M3 K ↦ I1 A).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) := by
  have hunion : (Ω.filter λ A : M3 K ↦ D2 A) =
      (Ω.filter λ A : M3 K ↦ N1 A) ∪
      (Ω.filter λ A : M3 K ↦ I1 A) := by
    ext A; simp [dNI]
  have hdisj : Disjoint (Ω.filter λ A : M3 K ↦ N1 A)
      (Ω.filter λ A : M3 K ↦ I1 A) := by
    rw [sf]
    intro A _ h1 h2; exact nDI ⟨h1, h2⟩
  have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
  rw [sU hdisj, nA, card_isDeg2, card_isNilp1] at hcard
  linear_combination hcard.symm

lemma card_isRegular :
    ((Ω.filter λ A : M3 K ↦ IR A).card : ℚ) =
      (Q K) ^ 9 - Q K - Q K * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 + Q K + 1) := by
  have hunion : (Ω : Finset (M3 K)) =
      (Ω.filter λ A : M3 K ↦ IS A) ∪
      ((Ω.filter λ A : M3 K ↦ D2 A) ∪
       (Ω.filter λ A : M3 K ↦ IR A)) := by
    ext A; simp only [iU, mem_union, iF, andT]
    by_cases h1 : IS A <;> by_cases h2 : D2 A <;> simp [IR, h1, h2]
  have hdisj1 : Disjoint (Ω.filter λ A : M3 K ↦ IS A)
      ((Ω.filter λ A : M3 K ↦ D2 A) ∪
       (Ω.filter λ A : M3 K ↦ IR A)) := by
    rw [disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [sf]; intro A _ h1 h2; exact sDD ⟨h1, h2⟩
    · rw [sf]; intro A _ h1 h2; exact h2.1 h1
  have hdisj2 : Disjoint (Ω.filter λ A : M3 K ↦ D2 A)
      (Ω.filter λ A : M3 K ↦ IR A) := by
    rw [sf]; intro A _ h1 h2; exact h2.2 h1
  have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
  rw [sU hdisj1, sU hdisj2,
    nA, nA, card_univ, card_M3, card_isScalar, card_isDeg2] at hcard
  linear_combination hcard.symm

/-- For any `IsDeg2 A`, `#{B | IsDeg2 B ∧ B ∈ polySub A} = q * (q - 1)`. -/
lemma card_deg2_in_polySub {A : M3 K} (hA : D2 A) :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS A).card : ℚ) =
      Q K * (Q K - 1) := by
  have hbij : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS A).card =
      ((Ω : Finset K) ×ˢ (Ω.filter λ b : K ↦ b ≠ 0)).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2 • A) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iF] at hp ⊢
      refine ⟨?_, (mD2 hA _).mpr ⟨p.1, p.2, rfl⟩⟩
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      refine ⟨p.1 + p.2 * c, p.2 • u, v, mN hp hu, hv, ?_⟩
      ext i j; simp [rO]; ring
    · intro p₁ _ p₂ _ heq
      rcases hA with ⟨c, u, v, hu, hv, rfl⟩
      have h1 : (p₁.1 + p₁.2 * c) • (1 : M3 K) + rO (p₁.2 • u) v =
          (p₂.1 + p₂.2 * c) • (1 : M3 K) + rO (p₂.2 • u) v := by
        calc _ = p₁.1 • 1 + p₁.2 • (c • 1 + rO u v) := by
                ext i j; simp [rO]; ring
          _ = p₂.1 • 1 + p₂.2 • (c • 1 + rO u v) := heq
          _ = _ := by ext i j; simp [rO]; ring
      obtain ⟨hsum, hR⟩ := dSU h1
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 hu
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 hv
      have hij := cf (cf hR i) j
      simp only [rO, oA, sA, smE] at hij
      have hb : p₁.2 = p₂.2 := mul_right_cancel₀ (mZ hi hj) (by linear_combination hij)
      have ha : p₁.1 = p₂.1 := by linear_combination hsum - c * hb
      exact pE ha hb
    · intro B hB
      simp only [iF, iU, andT] at hB
      obtain ⟨a, b, rfl⟩ := (mD2 hA B).mp hB.2
      have hb : b ≠ 0 := by
        rintro rfl; simp only [zSm, addZ] at hB
        exact sDD ⟨⟨a, rfl⟩, hB.1⟩
      exact ⟨(a, b), by simp [hb], rfl⟩
  rw [hbij, sp, card_univ, nM]
  have h : (Ω.filter λ b : K ↦ b ≠ 0) = Ω.erase (0 : K) := by ext b; simp
  rw [h, sE (iU _), card_univ,
    nS (nP : 1 ≤ fc K), nO]

/-- Exact characterization of `mdim` on two degree-2 matrices `A = c₁•1 + u₁v₁ᵀ`, `B = c₂•1 + u₂v₂ᵀ`. -/
lemma mdim_deg2_eq_ten_iff {A B : M3 K} (hA : D2 A) (hB : D2 B) :
    md A B = 10 ↔ B ∈ pS A := by
  obtain ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩ := hA
  obtain ⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩ := hB
  rw [mdim_deg2 hu₁ hv₁ hu₂ hv₂, mD2 ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩]
  trans PL u₁ u₂ ∧ PL v₁ v₂
  · split_ifs <;> simp [*]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨c₂ - a * b * c₁, a * b, by ext; simp [rO]; ring⟩
  · rintro ⟨a, b, h⟩
    have h1 : (a + b * c₁) • 1 + rO (b • u₁) v₁ = c₂ • 1 + rO u₂ v₂ := by
      rw [h]; ext; simp [rO]; ring
    have hR := (dSU h1).2
    have hb : b ≠ 0 := by
      rintro rfl; exact rankOne_ne_zero hu₂ hv₂ (by rw [← hR]; ext; simp [rO])
    obtain ⟨t, ht, h1, h2⟩ := (reR (mN hb hu₁) hv₁ hu₂ hv₂).1 hR
    exact ⟨⟨t * b, mZ ht hb, by rw [h1, smS]⟩, _, inv_ne_zero ht, h2⟩

lemma card_deg2_mdim8 {A : M3 K} (hA : D2 A) :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ md A B = 8).card : ℚ) =
      2 * (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  rcases hA with ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  let S1 : Finset (M3 K) :=
    ((Ω : Finset K) ×ˢ (Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂)).image
      (λ p ↦ p.1 • (1 : M3 K) + rO u₁ p.2)
  let S2 : Finset (M3 K) :=
    ((Ω : Finset K) ×ˢ (Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂)).image
      (λ p ↦ p.1 • (1 : M3 K) + rO p.2 v₁)
  have hS1_eq : (Ω.filter λ B : M3 K ↦ D2 B ∧ md (c₁ • 1 + rO u₁ v₁) B = 8) =
      S1 ∪ S2 := by
    ext B
    simp only [iF, iU, andT, mem_union, iI,
      iP, S1, S2]
    constructor
    · rintro ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h8⟩
      rw [addC (c₁ • 1), mAS, addC (c₂ • 1), maR] at h8
      by_cases hpu : PL u₁ u₂
      · by_cases hpv : PL v₁ v₂
        · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h8; omega
        · left
          rcases hpu with ⟨a, ha, rfl⟩
          refine ⟨(c₂, a • v₂), ⟨mN ha hv₂, λ ⟨t, ht, htv⟩ ↦ hpv ⟨a⁻¹ * t,
            mZ (inv_ne_zero ha) ht, by
              dsimp only at htv
              calc v₂ = a⁻¹ • (a • v₂) := by rw [smS, mI ha, iSm]
                _ = a⁻¹ • (t • v₁) := by rw [htv]
                _ = (a⁻¹ * t) • v₁ := by rw [smS]⟩⟩, ?_⟩
          ext i j; simp [rO]; ring
      · by_cases hpv : PL v₁ v₂
        · right
          rcases hpv with ⟨b, hb, rfl⟩
          refine ⟨(c₂, b • u₂), ⟨mN hb hu₂, λ ⟨t, ht, htu⟩ ↦ hpu ⟨b⁻¹ * t,
            mZ (inv_ne_zero hb) ht, by
              dsimp only at htu
              calc u₂ = b⁻¹ • (b • u₂) := by rw [smS, mI hb, iSm]
                _ = b⁻¹ • (t • u₁) := by rw [htu]
                _ = (b⁻¹ * t) • u₁ := by rw [smS]⟩⟩, ?_⟩
          ext i j; simp [rO]; ring
        · rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h8
          split_ifs at h8 <;> omega
    · rintro (⟨⟨c₂, v₂⟩, ⟨hv₂, hnpv⟩, rfl⟩ | ⟨⟨c₂, u₂⟩, ⟨hu₂, hnpu⟩, rfl⟩)
      · refine ⟨⟨c₂, u₁, v₂, hu₁, hv₂, rfl⟩, ?_⟩
        rw [addC (c₁ • 1), mAS, addC (c₂ • 1), maR]
        exact mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hnpv
      · refine ⟨⟨c₂, u₂, v₁, hu₂, hv₁, rfl⟩, ?_⟩
        rw [addC (c₁ • 1), mAS, addC (c₂ • 1), maR]
        exact mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hnpu
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro B h1 h2
    simp only [iI, iP, iU, andT,
      iF, S1, S2] at h1 h2
    rcases h1 with ⟨⟨c₂, v₂⟩, ⟨hv₂, hnpv⟩, rfl⟩
    rcases h2 with ⟨⟨c₃, u₂⟩, ⟨hu₂, hnpu⟩, heq⟩
    have hR := (dSU heq).2
    obtain ⟨t, ht, hu_eq, _⟩ := (reR hu₂ hv₁ hu₁ hv₂).mp hR
    exact hnpu ⟨t⁻¹, inv_ne_zero ht, by rw [hu_eq, smS, mI ht, iSm]⟩
  have hS1_card : (S1.card : ℚ) = (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
    have hinj : Set.InjOn (λ p : K × (V3 K) ↦ p.1 • (1 : M3 K) + rO u₁ p.2)
        ↑((Ω : Finset K) ×ˢ (Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂)) := by
      intro p₁ _ p₂ _ heq
      obtain ⟨hc, hR⟩ := dSU heq
      obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := fN.1 hu₁
      have hv : p₁.2 = p₂.2 := by
        ext j; exact mul_left_cancel₀ hi (cf (cf hR i) j)
      exact pE hc hv
    rw [card_image_of_injOn hinj, sp, card_univ, nM]
    have hcomp : (Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0) =
        (Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂) ∪
        (Ω.filter λ v₂ : V3 K ↦ PL v₁ v₂) := by
      ext v₂; simp only [iF, iU, andT, mem_union]
      constructor
      · intro h; by_cases hp : PL v₁ v₂ <;> tauto
      · rintro (h | ⟨c, hc, rfl⟩); exact h.1; exact mN hc hv₁
    have hcd : Disjoint (Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂)
        (Ω.filter λ v₂ : V3 K ↦ PL v₁ v₂) := by
      rw [sf]; intro v₂ _ h1 h2; exact h1.2 h2
    have hcard := ca (λ s : Finset (V3 K) ↦ (s.card : ℚ)) hcomp
    rw [sU hcd, nA, card_nonzero_fin3, card_parallel_fin3 hv₁] at hcard
    have hsub : ((Ω.filter λ v₂ : V3 K ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂).card : ℚ) =
        (Q K) ^ 3 - Q K := by linear_combination hcard.symm
    rw [hsub]; ring
  have hS2_card : (S2.card : ℚ) = (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
    have hinj : Set.InjOn (λ p : K × (V3 K) ↦ p.1 • (1 : M3 K) + rO p.2 v₁)
        ↑((Ω : Finset K) ×ˢ (Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂)) := by
      intro p₁ _ p₂ _ heq
      obtain ⟨hc, hR⟩ := dSU heq
      obtain ⟨j, hj⟩ : ∃ j, v₁ j ≠ 0 := fN.1 hv₁
      have hu : p₁.2 = p₂.2 := by
        ext i; exact mul_right_cancel₀ hj (cf (cf hR i) j)
      exact pE hc hu
    rw [card_image_of_injOn hinj, sp, card_univ, nM]
    have hcomp : (Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0) =
        (Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂) ∪
        (Ω.filter λ u₂ : V3 K ↦ PL u₁ u₂) := by
      ext u₂; simp only [iF, iU, andT, mem_union]
      constructor
      · intro h; by_cases hp : PL u₁ u₂ <;> tauto
      · rintro (h | ⟨c, hc, rfl⟩); exact h.1; exact mN hc hu₁
    have hcd : Disjoint (Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂)
        (Ω.filter λ u₂ : V3 K ↦ PL u₁ u₂) := by
      rw [sf]; intro u₂ _ h1 h2; exact h1.2 h2
    have hcard := ca (λ s : Finset (V3 K) ↦ (s.card : ℚ)) hcomp
    rw [sU hcd, nA, card_nonzero_fin3, card_parallel_fin3 hu₁] at hcard
    have hsub : ((Ω.filter λ u₂ : V3 K ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂).card : ℚ) =
        (Q K) ^ 3 - Q K := by linear_combination hcard.symm
    rw [hsub]; ring
  rw [hS1_eq, sU hdisj, nA, hS1_card, hS2_card]; ring

/-- Helper: count of `B` with `IsDeg2 B` and `mdim A B = 6` for `IsNilp1 A` or `IsIdem1 A`. -/
lemma card_deg2_mdim6_aux {c₁ : K} {u₁ v₁ : Fin 3 → K} (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ md (c₁ • 1 + rO u₁ v₁) B = 6).card : ℚ) =
      if d3 v₁ u₁ = 0 then (Q K) ^ 3 * (Q K - 1) else Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  let U : Finset (V3 K) := Ω.filter λ u₂ ↦ u₂ ≠ 0 ∧ ¬ PL u₁ u₂ ∧ d3 v₁ u₂ = 0
  let V : Finset (V3 K) := Ω.filter λ v₂ ↦ v₂ ≠ 0 ∧ ¬ PL v₁ v₂ ∧ d3 v₂ u₁ = 0
  let Rset : Finset (M3 K) := (U ×ˢ V).image (λ p ↦ rO p.1 p.2)
  have hUsc : ∀ c : K, c ≠ 0 → ∀ u ∈ U, c • u ∈ U := by
    intro c hc u hu
    simp only [iF, iU, andT, U] at hu ⊢
    refine ⟨mN hc hu.1, λ ⟨t, ht, htu⟩ ↦ hu.2.1 ⟨c⁻¹ * t, mZ (inv_ne_zero hc) ht, ?_⟩, ?_⟩
    · calc u = c⁻¹ • (c • u) := by rw [smS, mI hc, iSm]
        _ = c⁻¹ • (t • u₁) := by rw [htu]
        _ = (c⁻¹ * t) • u₁ := by rw [smS]
    · have : d3 v₁ (c • u) = c * d3 v₁ u := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ i _ ↦ by ring
      rw [this, hu.2.2, mul_zero]
  have hVsc : ∀ c : K, c ≠ 0 → ∀ v ∈ V, c • v ∈ V := by
    intro c hc v hv
    simp only [iF, iU, andT, V] at hv ⊢
    refine ⟨mN hc hv.1, λ ⟨t, ht, htv⟩ ↦ hv.2.1 ⟨c⁻¹ * t, mZ (inv_ne_zero hc) ht, ?_⟩, ?_⟩
    · calc v = c⁻¹ • (c • v) := by rw [smS, mI hc, iSm]
        _ = c⁻¹ • (t • v₁) := by rw [htv]
        _ = (c⁻¹ * t) • v₁ := by rw [smS]
    · have : d3 (c • v) u₁ = c * d3 v u₁ := by
        simp only [d3, sA, smE, mS]
        refine sQ rfl λ i _ ↦ by ring
      rw [this, hv.2.2, mul_zero]
  have hR := card_image_rankOne U V (λ u hu ↦ (iF.1 hu).2.1)
    (λ v hv ↦ (iF.1 hv).2.1) hUsc hVsc
  have hbij : (Ω.filter λ B : M3 K ↦ D2 B ∧ md (c₁ • 1 + rO u₁ v₁) B = 6).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, Rset] at hp
      rcases hp with ⟨⟨u₂, v₂⟩, huv, hR⟩
      rw [← hR]
      simp only [iP, iF, iU, andT, U, V] at huv
      simp only [iF, iU, andT]
      refine ⟨⟨p.1, u₂, v₂, huv.1.1, huv.2.1, rfl⟩, ?_⟩
      rw [addC (c₁ • 1), mAS, addC (p.1 • 1), maR,
        mdim_rankOne_nonparallel hu₁ hv₁ huv.1.1 huv.2.1 huv.1.2.1 huv.2.2.1]
      simp [huv.1.2.2, huv.2.2.2]
    · exact scalarRankInj (U ×ˢ V)
    · intro B hB
      simp only [iF, iU, andT] at hB
      rcases hB with ⟨⟨c₂, u₂, v₂, hu₂, hv₂, rfl⟩, h6⟩
      rw [addC (c₁ • 1), mAS, addC (c₂ • 1), maR] at h6
      have hpu : ¬ PL u₁ u₂ := by
        intro hpu
        by_cases hpv : PL v₁ v₂
        · rw [mdim_rankOne_parallel_both hu₁ hv₁ hpu hpv] at h6; omega
        · rcases hpu with ⟨a, ha, rfl⟩
          have hB' : rO (a • u₁) v₂ = a • rO u₁ v₂ := by ext i j; simp [rO]; ring
          rw [hB', mdim_symm, mdim_smul_left ha, mdim_symm,
            mdim_rankOne_parallel_u hu₁ hv₁ hv₂ hpv] at h6; omega
      have hpv : ¬ PL v₁ v₂ := by
        intro hpv
        rcases hpv with ⟨b, hb, rfl⟩
        have hB' : rO u₂ (b • v₁) = b • rO u₂ v₁ := by ext i j; simp [rO]; ring
        rw [hB', mdim_symm, mdim_smul_left hb, mdim_symm,
          mdim_rankOne_parallel_v hu₁ hu₂ hv₁ hpu] at h6; omega
      rw [mdim_rankOne_nonparallel hu₁ hv₁ hu₂ hv₂ hpu hpv] at h6
      have hdots : d3 v₁ u₂ = 0 ∧ d3 v₂ u₁ = 0 := by split_ifs at h6 with hd; exact hd; omega
      exact ⟨(c₂, rO u₂ v₂), iP.2 ⟨iU _,
        iI.mpr ⟨(u₂, v₂), iP.2
          ⟨iF.2 ⟨iU _, hu₂, hpu, hdots.1⟩,
           iF.2 ⟨iU _, hv₂, hpv, hdots.2⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM]
  split_ifs with hdot
  · -- `dot3 v₁ u₁ = 0`: `|U| = q^2 - q`, `|V| = q^2 - q`
    have hU : (U.card : ℚ) = (Q K) ^ 2 - Q K := by
      have hpart : (Ω.filter λ u₂ : V3 K ↦ d3 v₁ u₂ = 0) =
          U ∪ (Ω.filter λ u₂ : V3 K ↦ PL u₁ u₂) ∪ {0} := by
        ext u₂; simp only [iF, iU, andT, mem_union,
          iO, U]
        constructor
        · intro h; by_cases h0 : u₂ = 0; · right; exact h0
          by_cases hp : PL u₁ u₂; · left; right; exact hp
          · left; left; exact ⟨h0, hp, h⟩
        · rintro ((⟨_, _, h⟩ | ⟨c, _, rfl⟩) | rfl)
          · exact h
          · have : d3 v₁ (c • u₁) = c * d3 v₁ u₁ := by
              simp only [d3, sA, smE, mS]
              refine sQ rfl λ i _ ↦ by ring
            rw [this, hdot, mul_zero]
          · simp [d3]
      have hd1 : Disjoint U (Ω.filter λ u₂ : V3 K ↦ PL u₁ u₂) := by
        rw [sf]; intro u₂ _ h1 h2; exact h1.2.1 h2
      have hd2 : Disjoint (U ∪ Ω.filter λ u₂ : V3 K ↦ PL u₁ u₂) {0} := by
        rw [disjoint_singleton_right, mem_union, not_or]
        exact ⟨by simp [U], by simp only [iF, iU, andT]; rintro ⟨c, hc, h0⟩; exact mN hc hu₁ h0.symm⟩
      have hcard := ca (λ s : Finset (V3 K) ↦ (s.card : ℚ)) hpart
      rw [sU hd2, sU hd1, card_singleton,
        nA, nA, nO, card_ker_dot3 hv₁, card_parallel_fin3 hu₁] at hcard
      linear_combination hcard.symm
    have hV : (V.card : ℚ) = (Q K) ^ 2 - Q K := by
      have hpart : (Ω.filter λ v₂ : V3 K ↦ d3 v₂ u₁ = 0) =
          V ∪ (Ω.filter λ v₂ : V3 K ↦ PL v₁ v₂) ∪ {0} := by
        ext v₂; simp only [iF, iU, andT, mem_union,
          iO, V]
        constructor
        · intro h; by_cases h0 : v₂ = 0; · right; exact h0
          by_cases hp : PL v₁ v₂; · left; right; exact hp
          · left; left; exact ⟨h0, hp, h⟩
        · rintro ((⟨_, _, h⟩ | ⟨c, _, rfl⟩) | rfl)
          · exact h
          · have : d3 (c • v₁) u₁ = c * d3 v₁ u₁ := by
              simp only [d3, sA, smE, mS]
              refine sQ rfl λ i _ ↦ by ring
            rw [this, hdot, mul_zero]
          · simp [d3]
      have hd1 : Disjoint V (Ω.filter λ v₂ : V3 K ↦ PL v₁ v₂) := by
        rw [sf]; intro v₂ _ h1 h2; exact h1.2.1 h2
      have hd2 : Disjoint (V ∪ Ω.filter λ v₂ : V3 K ↦ PL v₁ v₂) {0} := by
        rw [disjoint_singleton_right, mem_union, not_or]
        exact ⟨by simp [V], by simp only [iF, iU, andT]; rintro ⟨c, hc, h0⟩; exact mN hc hv₁ h0.symm⟩
      have hcard := ca (λ s : Finset (V3 K) ↦ (s.card : ℚ)) hpart
      rw [sU hd2, sU hd1, card_singleton,
        nA, nA, nO, card_ker_dot3_left hu₁, card_parallel_fin3 hv₁] at hcard
      linear_combination hcard.symm
    have hR' : (Rset.card : ℚ) = (Q K) ^ 2 * (Q K - 1) := by
      apply mul_right_cancel₀ (q1N (K := K))
      rw [hR, hU, hV]; ring
    rw [hR']; ring
  · -- `dot3 v₁ u₁ ≠ 0`: `|U| = q^2 - 1`, `|V| = q^2 - 1`
    have hU : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
      have heq : U = (Ω.filter λ u₂ : V3 K ↦ d3 v₁ u₂ = 0).erase 0 := by
        ext u₂; simp only [iF, iU, andT, mem_erase, U]
        constructor
        · rintro ⟨h0, _, hd⟩; exact ⟨h0, hd⟩
        · rintro ⟨h0, hd⟩; refine ⟨h0, ?_, hd⟩
          rintro ⟨c, hc, rfl⟩
          have : d3 v₁ (c • u₁) = c * d3 v₁ u₁ := by
            simp only [d3, sA, smE, mS]
            refine sQ rfl λ i _ ↦ by ring
          rw [this] at hd; exact mZ hc hdot hd
      have h0mem : (0 : V3 K) ∈ Ω.filter (λ u₂ : V3 K ↦ d3 v₁ u₂ = 0) :=
        iF.2 ⟨iU _, by simp [d3]⟩
      rw [heq, sE h0mem,
        nS (one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3 hv₁, nO]
    have hV : (V.card : ℚ) = (Q K) ^ 2 - 1 := by
      have heq : V = (Ω.filter λ v₂ : V3 K ↦ d3 v₂ u₁ = 0).erase 0 := by
        ext v₂; simp only [iF, iU, andT, mem_erase, V]
        constructor
        · rintro ⟨h0, _, hd⟩; exact ⟨h0, hd⟩
        · rintro ⟨h0, hd⟩; refine ⟨h0, ?_, hd⟩
          rintro ⟨c, hc, rfl⟩
          have : d3 (c • v₁) u₁ = c * d3 v₁ u₁ := by
            simp only [d3, sA, smE, mS]
            refine sQ rfl λ i _ ↦ by ring
          rw [this] at hd; exact mZ hc hdot hd
      have h0mem : (0 : V3 K) ∈ Ω.filter (λ v₂ : V3 K ↦ d3 v₂ u₁ = 0) :=
        iF.2 ⟨iU _, by simp [d3]⟩
      rw [heq, sE h0mem,
        nS (one_le_card.mpr ⟨0, h0mem⟩), card_ker_dot3_left hu₁, nO]
    have hR' : (Rset.card : ℚ) = (Q K + 1) * ((Q K) ^ 2 - 1) := by
      apply mul_right_cancel₀ (q1N (K := K))
      rw [hR, hU, hV]; ring
    rw [hR']; ring

/-- Exact counts of `deg2` and `reg` matrices in `cent A` for `IsNilp1 A` and `IsIdem1 A`. -/
lemma card_deg2_in_cent_E02 :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E02 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  -- Every `B = c•1 + rankOne u v ∈ cent E02` satisfies `u 2 = 0 ∧ v 0 = 0`!
  let U : Finset (V3 K) := Ω.filter λ u ↦ u ≠ 0 ∧ u 2 = 0
  let V : Finset (V3 K) := Ω.filter λ v ↦ v ≠ 0 ∧ v 0 = 0
  let Rset : Finset (M3 K) := (U ×ˢ V).image (λ p ↦ rO p.1 p.2)
  have hUcard : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Ω.filter λ u : V3 K ↦ u 2 = 0) =
        (Ω.filter λ u : V3 K ↦ d3 (eV 2 1) u = 0) := by
      ext u; simp [d3, eA]
    have h2 : U = (Ω.filter λ u : V3 K ↦ u 2 = 0).erase 0 := by
      ext u; simp [U]
    have h0mem : (0 : V3 K) ∈ Ω.filter (λ u : V3 K ↦ u 2 = 0) := by simp
    rw [h2, sE h0mem, nS (one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (eV 2 (1 : K) : V3 K) ≠ 0), nO]
  have hVcard : (V.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Ω.filter λ v : V3 K ↦ v 0 = 0) =
        (Ω.filter λ v : V3 K ↦ d3 (eV 0 1) v = 0) := by
      ext v; simp [d3, eA]
    have h2 : V = (Ω.filter λ v : V3 K ↦ v 0 = 0).erase 0 := by
      ext v; simp [V]
    have h0mem : (0 : V3 K) ∈ Ω.filter (λ v : V3 K ↦ v 0 = 0) := by simp
    rw [h2, sE h0mem, nS (one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (eV 0 (1 : K) : V3 K) ≠ 0), nO]
  have hR := card_image_rankOne U V (λ u hu ↦ (iF.1 hu).2.1)
    (λ v hv ↦ (iF.1 hv).2.1)
    (λ c hc u hu ↦ by simp only [iF, iU, andT, U] at hu ⊢; exact ⟨mN hc hu.1, by simp [hu.2]⟩)
    (λ c hc v hv ↦ by simp only [iF, iU, andT, V] at hv ⊢; exact ⟨mN hc hv.1, by simp [hv.2]⟩)
  have hR' : (Rset.card : ℚ) = (Q K - 1) * (Q K + 1) ^ 2 := by
    apply mul_right_cancel₀ (q1N (K := K))
    rw [hR, hUcard, hVcard]; ring
  have hbij : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E02 : M3 K)).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [iP, iF, iU, andT, U, V] at huv
      simp only [iF, iU, andT]
      refine ⟨⟨p.1, u, v, huv.1.1, huv.2.1, rfl⟩, ?_⟩
      change E02 * (p.1 • 1 + rO u v) = (p.1 • 1 + rO u v) * E02
      apply bE <;>
        simp [E02, rO, mA, sum3, eA, huv.1.2, huv.2.2]
    · exact scalarRankInj (U ×ˢ V)
    · intro B hB
      simp only [iF, iU, andT] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, rfl⟩, hcent⟩
      have hRc : rO u v ∈ Ct (E02 : M3 K) := by
        change E02 * rO u v = rO u v * E02
        have h := hcent; change E02 * (c • 1 + rO u v) = (c • 1 + rO u v) * E02 at h
        simp only [mD, aM, msC, smA, mulI, iMul, add_right_inj] at h
        exact h
      have hE := cent_E02_entries hRc
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mulZ.1 hE.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mulZ.1 hE.2.1).resolve_right hv0
        have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
        rw [hu2, zMul] at h0022
        have hu0 : u 0 = 0 := (mulZ.1 h0022).resolve_right hv0
        exact hu (by apply bC <;> assumption)
      have hu2 : u 2 = 0 := by
        by_contra hu2
        have hv1 : v 1 = 0 := (mulZ.1 hE.2.2.1).resolve_left hu2
        have h0022 : u 0 * v 0 = u 2 * v 2 := hE.2.2.2
        rw [hv0, mul_zero] at h0022
        have hv2 : v 2 = 0 := (mulZ.1 h0022.symm).resolve_left hu2
        exact hv (by apply bC <;> assumption)
      exact ⟨(c, rO u v), iP.2 ⟨iU _,
        iI.mpr ⟨(u, v), iP.2
          ⟨iF.2 ⟨iU _, hu, hu2⟩,
           iF.2 ⟨iU _, hv, hv0⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM, hR']; ring

lemma card_deg2_in_cent_E00_not_poly :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card : ℚ) =
      Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  let U : Finset (V3 K) := Ω.filter λ u ↦ u ≠ 0 ∧ u 0 = 0
  let Rset : Finset (M3 K) := (U ×ˢ U).image (λ p ↦ rO p.1 p.2)
  have hUcard : (U.card : ℚ) = (Q K) ^ 2 - 1 := by
    have h1 : (Ω.filter λ u : V3 K ↦ u 0 = 0) =
        (Ω.filter λ u : V3 K ↦ d3 (eV 0 1) u = 0) := by
      ext u; simp [d3, eA]
    have h2 : U = (Ω.filter λ u : V3 K ↦ u 0 = 0).erase 0 := by ext u; simp [U]
    have h0mem : (0 : V3 K) ∈ Ω.filter (λ u : V3 K ↦ u 0 = 0) := by simp
    rw [h2, sE h0mem, nS (one_le_card.mpr ⟨0, h0mem⟩),
      h1, card_ker_dot3 (by simp : (eV 0 (1 : K) : V3 K) ≠ 0), nO]
  have hR := card_image_rankOne U U (λ u hu ↦ (iF.1 hu).2.1)
    (λ v hv ↦ (iF.1 hv).2.1)
    (λ c hc u hu ↦ by simp only [iF, iU, andT, U] at hu ⊢; exact ⟨mN hc hu.1, by simp [hu.2]⟩)
    (λ c hc v hv ↦ by simp only [iF, iU, andT, U] at hv ⊢; exact ⟨mN hc hv.1, by simp [hv.2]⟩)
  have hR' : (Rset.card : ℚ) = (Q K + 1) * ((Q K) ^ 2 - 1) := by
    apply mul_right_cancel₀ (q1N (K := K))
    rw [hR, hUcard]; ring
  have hbij : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [iP, iF, iU, andT, U] at huv
      simp only [iF, iU, andT]
      refine ⟨⟨p.1, u, v, huv.1.1, huv.2.1, rfl⟩, ?_, ?_⟩
      · change E00 * (p.1 • 1 + rO u v) = (p.1 • 1 + rO u v) * E00
        apply bE <;>
          simp [E00, rO, mA, sum3, eA, huv.1.2, huv.2.2]
      · intro hpoly
        obtain ⟨a, b, heq⟩ := (mD2 ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩ _).mp hpoly
        have h1 : p.1 • (1 : M3 K) + rO u v = a • (1 : M3 K) + rO (b • eV 0 1) (eV 0 1) := by
          rw [heq]; ext i j; simp [E00, rO, eA]
        have hR := (dSU h1).2
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 huv.1.1
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 huv.2.1
        have hi0 : i ≠ 0 := λ h ↦ hi (h ▸ huv.1.2)
        have hij := cf (cf hR i) j
        simp [rO, eA, hi0] at hij
        exact hij.elim hi hj
    · exact scalarRankInj (U ×ˢ U)
    · intro B hB
      simp only [iF, iU, andT] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, rfl⟩, hcent, hnot⟩
      have hRc : rO u v ∈ Ct (E00 : M3 K) := by
        change E00 * rO u v = rO u v * E00
        have h := hcent; change E00 * (c • 1 + rO u v) = (c • 1 + rO u v) * E00 at h
        simp only [mD, aM, msC, smA, mulI, iMul, add_right_inj] at h
        exact h
      have hE := cEn hRc
      have hu0 : u 0 = 0 := by
        by_contra hu0
        have hv1 : v 1 = 0 := (mulZ.1 hE.1).resolve_left hu0
        have hv2 : v 2 = 0 := (mulZ.1 hE.2.1).resolve_left hu0
        have hv0 : v 0 ≠ 0 := λ hv0 ↦ hv (by apply bC <;> assumption)
        have hu1 : u 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
        apply hnot
        rw [mD2 ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩]
        refine ⟨c, u 0 * v 0, ?_⟩
        apply bE <;> simp [E00, rO, eA, hu1, hu2, hv1, hv2]
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
        exact hu (by apply bC <;> assumption)
      exact ⟨(c, rO u v), iP.2 ⟨iU _,
        iI.mpr ⟨(u, v), iP.2
          ⟨iF.2 ⟨iU _, hu, hu0⟩,
           iF.2 ⟨iU _, hv, hv0⟩⟩, rfl⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM, hR']; ring

lemma card_nilp1_in_cent_E00_not_poly :
    ((Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card : ℚ) =
      Q K * ((Q K) ^ 2 - 1) := by
  let S : Finset ((V3 K) × (V3 K)) :=
    Ω.filter λ p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 0 = 0 ∧ p.2 0 = 0 ∧ d3 p.2 p.1 = 0
  let Rset : Finset (M3 K) := S.image (λ p ↦ rO p.1 p.2)
  have hS : (S.card : ℚ) = ((Q K) ^ 2 - 1) * (Q K - 1) := by
    let V0 : Finset (V3 K) := Ω.filter λ v ↦ v ≠ 0 ∧ v 0 = 0
    have hV0 : (V0.card : ℚ) = (Q K) ^ 2 - 1 := by
      have h1 : (Ω.filter λ v : V3 K ↦ v 0 = 0) =
          (Ω.filter λ v : V3 K ↦ d3 (eV 0 1) v = 0) := by
        ext v; simp [d3, eA]
      have h2 : V0 = (Ω.filter λ v : V3 K ↦ v 0 = 0).erase 0 := by ext v; simp [V0]
      have h0mem : (0 : V3 K) ∈ Ω.filter (λ v : V3 K ↦ v 0 = 0) := by simp
      rw [h2, sE h0mem, nS (one_le_card.mpr ⟨0, h0mem⟩),
        h1, card_ker_dot3 (by simp : (eV 0 (1 : K) : V3 K) ≠ 0), nO]
    have hsum : S.card = ∑ v ∈ V0, (Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ u 0 = 0 ∧ d3 v u = 0).card := by
      have h1 : S.filter (λ p ↦ p.2 ∈ V0) = S :=
        filter_true_of_mem λ p hp ↦ by
          have := (iF.1 hp).2; exact iF.2 ⟨iU _, this.2.1, this.2.2.2.1⟩
      rw [← h1, ← sz (s := S) (t := V0) (g := Prod.snd)]
      refine sQ rfl λ v hv ↦ ?_
      have hv' := (iF.1 hv).2
      refine card_bij (λ p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp; simp only [iF, iU, andT, S] at hp ⊢
        exact ⟨hp.1.1, hp.1.2.2.1, hp.2 ▸ hp.1.2.2.2.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [iF] at hp₁ hp₂
        exact pE h (hp₁.2.trans hp₂.2.symm)
      · intro u hu; simp only [iF, iU, andT] at hu
        exact ⟨(u, v), by simp [S, hu.1, hv'.1, hu.2.1, hv'.2, hu.2.2], rfl⟩
    rw [hsum, cS]
    have heach : ∀ v ∈ V0,
        ((Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ u 0 = 0 ∧ d3 v u = 0).card : ℚ) = Q K - 1 := by
      intro v hv
      have hv' := (iF.1 hv).2
      -- Explicit orthogonal vector `u₀ = ![0, -v 2, v 1] ≠ 0`: every `u` with `u 0 = 0 ∧ dot3 v u = 0` is `c • u₀`!
      let u₀ : Fin 3 → K := ![0, -v 2, v 1]
      have hu₀ : u₀ ≠ 0 := by
        intro h0; apply hv'.1; ext i; fin_cases i
        · exact hv'.2
        · simpa [u₀] using cf h0 2
        · have := cf h0 1; simp [u₀] at this; exact this
      have hset : (Ω.filter λ u : V3 K ↦ u ≠ 0 ∧ u 0 = 0 ∧ d3 v u = 0) =
          (Ω.filter λ u : V3 K ↦ PL u₀ u) := by
        ext u; simp only [iF, iU, andT]
        constructor
        · rintro ⟨hu, hu0, hdot⟩
          have hrel : v 1 * u 1 + v 2 * u 2 = 0 := by
            simpa [d3, sum3, hu0, hv'.2] using hdot
          by_cases hv1 : v 1 = 0
          · have hv2 : v 2 ≠ 0 := λ h2 ↦ hv'.1 (by apply bC <;> simp [hv'.2, hv1, h2])
            have hu2 : u 2 = 0 := by
              rw [hv1, zMul, zAdd] at hrel; exact (mulZ.1 hrel).resolve_left hv2
            have hu1 : u 1 ≠ 0 := λ h1 ↦ hu (by apply bC <;> assumption)
            refine ⟨-(u 1 * (v 2)⁻¹), neg_ne_zero.mpr (mZ hu1 (inv_ne_zero hv2)), ?_⟩
            apply bC <;> simp [u₀, hu0, hu2, hv1, hv2]
          · refine ⟨u 2 * (v 1)⁻¹, ?_, ?_⟩
            · intro h0
              have hu2 : u 2 = 0 := (mulZ.1 h0).resolve_right (inv_ne_zero hv1)
              have hu1 : u 1 = 0 := by
                rw [hu2, mul_zero, addZ] at hrel; exact (mulZ.1 hrel).resolve_left hv1
              exact hu (by apply bC <;> assumption)
            · ext i; fin_cases i
              · simp [u₀, hu0]
              · change u 1 = (u 2 * (v 1)⁻¹) * (-v 2)
                field_simp [hv1]; linear_combination hrel
              · simp [u₀, hv1]
        · rintro ⟨c, hc, rfl⟩
          refine ⟨mN hc hu₀, by simp [u₀], ?_⟩
          simp [d3, sum3, u₀, hv'.2]; ring
      rw [hset, card_parallel_fin3 hu₀]
    rw [sQ rfl heach, sum_const, nE, hV0]
  have hfib : S.card = Rset.card * (fc K - 1) := by
    refine card_eq_mul_of_fiber_card S Rset (λ p ↦ rO p.1 p.2) (fc K - 1)
      (λ p hp ↦ mem_image_of_mem _ hp) ?_
    intro R hR
    rcases iI.mp hR with ⟨⟨u₀, v₀⟩, hp₀, rfl⟩
    have hp₀' := (iF.1 hp₀).2
    have hbij : (S.filter λ p ↦ rO p.1 p.2 = rO u₀ v₀).card =
        (Ω.filter λ c : K ↦ c ≠ 0).card := by
      symm
      refine card_bij (λ c _ ↦ (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
      · intro c hc
        simp only [iF, iU, andT, S] at hc ⊢
        have hdot : d3 (c⁻¹ • v₀) (c • u₀) = 0 := by
          have : d3 (c⁻¹ • v₀) (c • u₀) = d3 v₀ u₀ := by
            simp only [d3, sA, smE]
            refine sQ rfl λ i _ ↦ by field_simp [hc]
          rw [this, hp₀'.2.2.2.2]
        refine ⟨⟨mN hc hp₀'.1, mN (inv_ne_zero hc) hp₀'.2.1,
          by simp only [sA, smE]; rw [show u₀ 0 = 0 from hp₀'.2.2.1, mul_zero],
          by simp only [sA, smE]; rw [show v₀ 0 = 0 from hp₀'.2.2.2.1, mul_zero], hdot⟩, ?_⟩
        exact ((reR hp₀'.1 hp₀'.2.1 (mN hc hp₀'.1)
          (mN (inv_ne_zero hc) hp₀'.2.1)).mpr ⟨c, hc, rfl, rfl⟩).symm
      · intro c₁ _ c₂ _ heq; exact smul_left_injective K hp₀'.1 (ca Prod.fst heq)
      · intro p hp; simp only [iF, iU, andT, S] at hp
        obtain ⟨c, hc, hu_eq, hv_eq⟩ := (reR hp₀'.1 hp₀'.2.1
          hp.1.1 hp.1.2.1).mp hp.2.symm
        exact ⟨c, by simp [hc], pE hu_eq.symm hv_eq.symm⟩
    convert hbij
    have h : (Ω.filter λ c : K ↦ c ≠ 0) = Ω.erase (0 : K) := by ext c; simp
    rw [h, sE (iU _), card_univ]
  have hR' : (Rset.card : ℚ) = (Q K) ^ 2 - 1 := by
    apply mul_right_cancel₀ (q1N (K := K))
    have hcast := ca (Nat.cast (R := ℚ)) hfib
    rw [nM, nS (nP : 1 ≤ fc K), nO] at hcast
    rw [← hcast, hS]
  have hbij : (Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card =
      ((Ω : Finset K) ×ˢ Rset).card := by
    symm
    refine card_bij (λ p _ ↦ p.1 • (1 : M3 K) + p.2) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iI, S, Rset] at hp
      rcases hp with ⟨⟨u, v⟩, huv, hR⟩
      rw [← hR]
      simp only [iF, iU, andT] at huv ⊢
      refine ⟨⟨p.1, u, v, huv.1, huv.2.1, huv.2.2.2.2, rfl⟩, ?_, ?_⟩
      · change E00 * (p.1 • 1 + rO u v) = (p.1 • 1 + rO u v) * E00
        apply bE <;>
          simp [E00, rO, mA, sum3, eA, huv.2.2.1, huv.2.2.2.1]
      · intro hpoly
        obtain ⟨a, b, heq⟩ := (mD2 ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩ _).mp hpoly
        have h1 : p.1 • (1 : M3 K) + rO u v = a • (1 : M3 K) + rO (b • eV 0 1) (eV 0 1) := by
          rw [heq]; ext i j; simp [E00, rO, eA]
        have hR := (dSU h1).2
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := fN.1 huv.1
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := fN.1 huv.2.1
        have hi0 : i ≠ 0 := λ h ↦ hi (h ▸ huv.2.2.1)
        have hij := cf (cf hR i) j
        simp [rO, eA, hi0] at hij
        exact hij.elim hi hj
    · exact scalarRankInj S
    · intro B hB
      simp only [iF, iU, andT] at hB
      rcases hB with ⟨⟨c, u, v, hu, hv, hdot, rfl⟩, hcent, hnot⟩
      have hRc : rO u v ∈ Ct (E00 : M3 K) := by
        change E00 * rO u v = rO u v * E00
        have h := hcent; change E00 * (c • 1 + rO u v) = (c • 1 + rO u v) * E00 at h
        simp only [mD, aM, msC, smA, mulI, iMul, add_right_inj] at h
        exact h
      have hE := cEn hRc
      have hu0 : u 0 = 0 := by
        by_contra hu0
        have hv1 : v 1 = 0 := (mulZ.1 hE.1).resolve_left hu0
        have hv2 : v 2 = 0 := (mulZ.1 hE.2.1).resolve_left hu0
        have hv0 : v 0 ≠ 0 := λ hv0 ↦ hv (by apply bC <;> assumption)
        have hu1 : u 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
        apply hnot
        rw [mD2 ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩]
        refine ⟨c, u 0 * v 0, ?_⟩
        apply bE <;> simp [E00, rO, eA, hu1, hu2, hv1, hv2]
      have hv0 : v 0 = 0 := by
        by_contra hv0
        have hu1 : u 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
        have hu2 : u 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
        exact hu (by apply bC <;> assumption)
      exact ⟨(c, rO u v), iP.2 ⟨iU _,
        iI.mpr ⟨(u, v), by simp [S, hu, hv, hu0, hv0, hdot], rfl⟩⟩, rfl⟩
  rw [hbij, sp, card_univ, nM, hR']

lemma card_idem1_in_cent_E00_not_poly :
    ((Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card : ℚ) =
      (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  have hunion : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) =
      (Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) ∪
      (Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) := by
    ext B; simp only [iF, iU, andT, mem_union,
      dNI]; tauto
  have hdisj : Disjoint
      (Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K))
      (Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) := by
    rw [sf]; intro B _ h1 h2; exact nDI ⟨h1.1, h2.1⟩
  have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
  rw [sU hdisj, nA, card_deg2_in_cent_E00_not_poly,
    card_nilp1_in_cent_E00_not_poly] at hcard
  linear_combination hcard.symm

lemma card_deg2_in_cent_E00 :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  have hunion : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K)) =
      (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS (E00 : M3 K)) ∪
      (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) := by
    ext B; simp only [iF, iU, andT, mem_union]
    constructor
    · rintro ⟨hD, hC⟩; by_cases hp : B ∈ pS (E00 : M3 K); exact Or.inl ⟨hD, hp⟩; exact Or.inr ⟨hD, hC, hp⟩
    · rintro (⟨hD, hp⟩ | ⟨hD, hC, _⟩)
      · refine ⟨hD, ?_⟩
        obtain ⟨a, b, rfl⟩ := (mD2 ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩ B).mp hp
        change E00 * (a • 1 + b • E00) = (a • 1 + b • E00) * E00
        simp [mD, aM, msC, smA]
      · exact ⟨hD, hC⟩
  have hdisj : Disjoint
      (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS (E00 : M3 K))
      (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)) := by
    rw [sf]; intro B _ h1 h2; exact h2.2.2 h1.2
  rw [hunion, sU hdisj, nA,
    card_deg2_in_polySub ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩,
    card_deg2_in_cent_E00_not_poly]

/-- Conjugation bijection `M ↦ g.1 * M * g.2` transports `cent` and `polySub`. -/
lemma cCI (g : GL (Fin 3) K) (A M : M3 K) :
    g.1 * M * g.2 ∈ Ct (g.1 * A * g.2) ↔ M ∈ Ct A := by
  change (g.1 * A * g.2) * (g.1 * M * g.2) = (g.1 * M * g.2) * (g.1 * A * g.2) ↔ A * M = M * A
  have hL : (g.1 * A * g.2) * (g.1 * M * g.2) = g.1 * (A * M) * g.2 := by
    calc (g.1 * A * g.2) * (g.1 * M * g.2) = g.1 * A * (g.2 * g.1) * M * g.2 := by simp [mulA]
      _ = g.1 * (A * M) * g.2 := by simp [mulA]
  have hR : (g.1 * M * g.2) * (g.1 * A * g.2) = g.1 * (M * A) * g.2 := by
    calc (g.1 * M * g.2) * (g.1 * A * g.2) = g.1 * M * (g.2 * g.1) * A * g.2 := by simp [mulA]
      _ = g.1 * (M * A) * g.2 := by simp [mulA]
  rw [hL, hR]
  constructor
  · intro h
    have h' := ca (λ X ↦ g.2 * X * g.1) h
    simpa [mulA] using h'
  · intro h; rw [h]

lemma polySub_conj_iff (g : GL (Fin 3) K) {A : M3 K} (hA : D2 A) (M : M3 K) :
    g.1 * M * g.2 ∈ pS (g.1 * A * g.2) ↔ M ∈ pS A := by
  rw [mD2 (isDeg2_conj g hA), mD2 hA]
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    have h' := ca (λ X ↦ g.2 * X * g.1) h
    simpa [mD, aM, msC, smA, mulA] using h'
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, ?_⟩
    simp [mD, aM, msC, smA, mulA]

lemma cAS (A : M3 K) (c t : K) (ht : t ≠ 0) :
    Ct (c • (1 : M3 K) + t • A) = Ct A := by
  ext M
  change (c • 1 + t • A) * M = M * (c • 1 + t • A) ↔ A * M = M * A
  simp only [aM, mD, smA, msC, iMul, mulI, add_right_inj]
  exact ⟨λ h ↦ smul_right_injective (M3 K) ht h, λ h ↦ by rw [h]⟩

lemma pAS {A : M3 K} (hA : D2 A) (c t : K) (ht : t ≠ 0) :
    pS (c • (1 : M3 K) + t • A) = pS A := by
  have hA' : D2 (c • (1 : M3 K) + t • A) := by
    rcases hA with ⟨c₀, u, v, hu, hv, rfl⟩
    refine ⟨c + t * c₀, t • u, v, mN ht hu, hv, ?_⟩
    ext i j; simp [rO]; ring
  ext M
  rw [mD2 hA', mD2 hA]
  constructor
  · rintro ⟨a, b, rfl⟩; refine ⟨a + b * c, b * t, ?_⟩; ext i j; simp; ring
  · rintro ⟨a, b, rfl⟩; refine ⟨a - b * t⁻¹ * c, b * t⁻¹, ?_⟩
    ext i j; simp only [Matrix.add_apply, sC, smE]; field_simp [ht]; ring

lemma card_conj_filter (g : GL (Fin 3) K) (P Q : M3 K → Prop)
    (hPQ : ∀ M, P (g.1 * M * g.2) ↔ Q M) :
    (Ω.filter P).card = (Ω.filter Q).card := by
  symm
  refine card_bij (λ M _ ↦ g.1 * M * g.2) ?_ ?_ ?_
  · intro M hM; simp only [iF, iU, andT] at hM ⊢; exact (hPQ M).mpr hM
  · intro M₁ _ M₂ _ h
    have h' := ca (λ X ↦ g.2 * X * g.1) h
    simpa [mulA] using h'
  · intro M hM
    simp only [iF, iU, andT] at hM
    refine ⟨g.2 * M * g.1, ?_, by simp [mulA]⟩
    simp only [iF, iU, andT]
    rw [← hPQ]; simpa [mulA] using hM

lemma card_deg2_in_cent_nilp {P : M3 K} (hP : N1 P) :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
      Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
  have hconj : g.1 * (c • 1 + rO u v) * g.2 = c • 1 + E02 := by
    rw [mD, aM, msC, smA, mulI, mulA, g.val_inv,
      ← mulA, hg]
  have h := card_conj_filter g (λ B ↦ D2 B ∧ B ∈ Ct (E02 : M3 K))
    (λ B ↦ D2 B ∧ B ∈ Ct (c • 1 + rO u v)) (λ M ↦ by
      have hc : g.1 * M * g.2 ∈ Ct (E02 : M3 K) ↔ M ∈ Ct (c • 1 + rO u v) := by
        rw [← cCI g (c • 1 + rO u v) M, hconj]
        have := cAS (E02 : M3 K) c 1 one_ne_zero
        simp only [iSm] at this; rw [this]
      exact ⟨λ ⟨h1, h2⟩ ↦ ⟨by simpa [mulA] using isDeg2_conj g⁻¹ h1, hc.mp h2⟩,
        λ ⟨h1, h2⟩ ↦ ⟨isDeg2_conj g h1, hc.mpr h2⟩⟩)
  have hq : ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (c • 1 + rO u v)).card : ℚ) =
      ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E02 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_deg2_in_cent_E02]

lemma card_deg2_in_cent_idem {P : M3 K} (hP : I1 P) :
    ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
      Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hconj : g.1 * (c • 1 + rO u v) * g.2 = c • 1 + d3 v u • E00 := by
    rw [mD, aM, msC, smA, mulI, mulA, g.val_inv,
      ← mulA, hg]
  have h := card_conj_filter g (λ B ↦ D2 B ∧ B ∈ Ct (E00 : M3 K))
    (λ B ↦ D2 B ∧ B ∈ Ct (c • 1 + rO u v)) (λ M ↦ by
      have hc : g.1 * M * g.2 ∈ Ct (E00 : M3 K) ↔ M ∈ Ct (c • 1 + rO u v) := by
        rw [← cCI g (c • 1 + rO u v) M, hconj, cAS _ c (d3 v u) hdot]
      exact ⟨λ ⟨h1, h2⟩ ↦ ⟨by simpa [mulA] using isDeg2_conj g⁻¹ h1, hc.mp h2⟩,
        λ ⟨h1, h2⟩ ↦ ⟨isDeg2_conj g h1, hc.mpr h2⟩⟩)
  have hq : ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (c • 1 + rO u v)).card : ℚ) =
      ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_deg2_in_cent_E00]

lemma card_reg_in_cent_of_isDeg2 {P : M3 K} (hP : D2 P) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) =
      (Q K) ^ 5 - Q K - ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) := by
  have hunion : (Ω.filter λ A : M3 K ↦ A ∈ Ct P) =
      (Ω.filter λ A : M3 K ↦ IS A) ∪
      ((Ω.filter λ A : M3 K ↦ D2 A ∧ A ∈ Ct P) ∪
       (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P)) := by
    ext A; simp only [iF, iU, andT, mem_union]
    constructor
    · intro hC; by_cases hs : IS A; · exact Or.inl hs
      by_cases hd : D2 A; · exact Or.inr (Or.inl ⟨hd, hC⟩)
      · exact Or.inr (Or.inr ⟨⟨hs, hd⟩, hC⟩)
    · rintro (⟨c, rfl⟩ | ⟨_, hC⟩ | ⟨_, hC⟩)
      · change P * (c • 1) = (c • 1) * P; simp [msC, smA]
      · exact hC
      · exact hC
  have hdisj1 : Disjoint (Ω.filter λ A : M3 K ↦ IS A)
      ((Ω.filter λ A : M3 K ↦ D2 A ∧ A ∈ Ct P) ∪
       (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P)) := by
    rw [disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [sf]; intro A _ h1 h2; exact sDD ⟨h1, h2.1⟩
    · rw [sf]; intro A _ h1 h2; exact h2.1.1 h1
  have hdisj2 : Disjoint (Ω.filter λ A : M3 K ↦ D2 A ∧ A ∈ Ct P)
      (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P) := by
    rw [sf]; intro A _ h1 h2; exact h2.1.2 h1.1
  have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
  rw [sU hdisj1, sU hdisj2,
    nA, nA, card_filter_submodule (Ct P), fcD hP,
    card_isScalar] at hcard
  linear_combination hcard.symm

lemma card_reg_in_cent_nilp {P : M3 K} (hP : N1 P) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) =
      (Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2 := by
  rw [card_reg_in_cent_of_isDeg2 (dNI.mpr (Or.inl hP)),
    card_deg2_in_cent_nilp hP]

lemma card_reg_in_cent_idem {P : M3 K} (hP : I1 P) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) =
      (Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) := by
  rw [card_reg_in_cent_of_isDeg2 (dNI.mpr (Or.inr hP)),
    card_deg2_in_cent_idem hP]

lemma card_nilp1_in_cent_idem_not_poly {P : M3 K} (hP : I1 P) :
    ((Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct P ∧ B ∉ pS P).card : ℚ) =
      Q K * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hE00 : D2 (E00 : M3 K) := ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : D2 (c • 1 + rO u v) := ⟨c, u, v, hu, hv, rfl⟩
  have hconj : g.1 * (c • 1 + rO u v) * g.2 = c • 1 + d3 v u • E00 := by
    rw [mD, aM, msC, smA, mulI, mulA, g.val_inv, ← mulA, hg]
  have h := card_conj_filter g
    (λ B ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K))
    (λ B ↦ N1 B ∧ B ∈ Ct (c • 1 + rO u v) ∧ B ∉ pS (c • 1 + rO u v))
    (λ M ↦ by
      have hc : g.1 * M * g.2 ∈ Ct (E00 : M3 K) ↔ M ∈ Ct (c • 1 + rO u v) := by
        rw [← cCI g (c • 1 + rO u v) M, hconj, cAS _ c (d3 v u) hdot]
      have hp : g.1 * M * g.2 ∈ pS (E00 : M3 K) ↔ M ∈ pS (c • 1 + rO u v) := by
        rw [← polySub_conj_iff g hP0 M, hconj, pAS hE00 c (d3 v u) hdot]
      exact ⟨λ ⟨h1, h2, h3⟩ ↦ ⟨by simpa [mulA] using isNilp1_conj g⁻¹ h1, hc.mp h2, mt hp.mpr h3⟩,
        λ ⟨h1, h2, h3⟩ ↦ ⟨isNilp1_conj g h1, hc.mpr h2, mt hp.mp h3⟩⟩)
  have hq : ((Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (c • 1 + rO u v) ∧ B ∉ pS (c • 1 + rO u v)).card : ℚ) =
      ((Ω.filter λ B : M3 K ↦ N1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_nilp1_in_cent_E00_not_poly]

lemma card_idem1_in_cent_idem_not_poly {P : M3 K} (hP : I1 P) :
    ((Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct P ∧ B ∉ pS P).card : ℚ) =
      (Q K) ^ 2 * ((Q K) ^ 2 - 1) := by
  rcases hP with ⟨c, u, v, hu, hv, hdot, rfl⟩
  obtain ⟨g, hg⟩ := exists_conj_E00 hu hv hdot
  have hE00 : D2 (E00 : M3 K) := ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : D2 (c • 1 + rO u v) := ⟨c, u, v, hu, hv, rfl⟩
  have hconj : g.1 * (c • 1 + rO u v) * g.2 = c • 1 + d3 v u • E00 := by
    rw [mD, aM, msC, smA, mulI, mulA, g.val_inv, ← mulA, hg]
  have h := card_conj_filter g
    (λ B ↦ I1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K))
    (λ B ↦ I1 B ∧ B ∈ Ct (c • 1 + rO u v) ∧ B ∉ pS (c • 1 + rO u v))
    (λ M ↦ by
      have hc : g.1 * M * g.2 ∈ Ct (E00 : M3 K) ↔ M ∈ Ct (c • 1 + rO u v) := by
        rw [← cCI g (c • 1 + rO u v) M, hconj, cAS _ c (d3 v u) hdot]
      have hp : g.1 * M * g.2 ∈ pS (E00 : M3 K) ↔ M ∈ pS (c • 1 + rO u v) := by
        rw [← polySub_conj_iff g hP0 M, hconj, pAS hE00 c (d3 v u) hdot]
      exact ⟨λ ⟨h1, h2, h3⟩ ↦ ⟨by simpa [mulA] using isIdem1_conj g⁻¹ h1, hc.mp h2, mt hp.mpr h3⟩,
        λ ⟨h1, h2, h3⟩ ↦ ⟨isIdem1_conj g h1, hc.mpr h2, mt hp.mp h3⟩⟩)
  have hq : ((Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct (c • 1 + rO u v) ∧ B ∉ pS (c • 1 + rO u v)).card : ℚ) =
      ((Ω.filter λ B : M3 K ↦ I1 B ∧ B ∈ Ct (E00 : M3 K) ∧ B ∉ pS (E00 : M3 K)).card : ℚ) := by
    congr 1; convert h.symm
  rw [hq, card_idem1_in_cent_E00_not_poly]

/-- Counts of regular `A ∈ cent P₁ ∩ cent P₂` for commuting `P₁, P₂` with `P₂ ∉ polySub P₁`. -/
lemma card_reg_in_cent_inter_nilp_nilp {P₁ P₂ : M3 K}
    (h1 : N1 P₁) (h2 : N1 P₂) (hcomm : P₂ ∈ Ct P₁) (hnot : P₂ ∉ pS P₁) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) = 0 := by
  have hempty : (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro A _ ⟨hreg, hA1, hA2⟩
    rcases h1 with ⟨c, u, v, hu, hv, hdot, rfl⟩
    obtain ⟨g, hg⟩ := exists_conj_E02 hu hv hdot
    have hE02 : D2 (E02 : M3 K) := ⟨0, eV 0 1, eV 2 1, by simp, by simp, by simp [E02]⟩
    have hP0 : D2 (c • 1 + rO u v) := ⟨c, u, v, hu, hv, rfl⟩
    have hconj : g.1 * (c • 1 + rO u v) * g.2 = c • 1 + E02 := by
      rw [mD, aM, msC, smA, mulI, mulA, g.val_inv, ← mulA, hg]
    have hP2c' : g.1 * P₂ * g.2 ∈ Ct (E02 : M3 K) := by
      have := (cCI g _ P₂).mpr hcomm
      rw [hconj] at this
      have hc := cAS (E02 : M3 K) c 1 one_ne_zero
      simp only [iSm] at hc; rwa [hc] at this
    have hP2not' : g.1 * P₂ * g.2 ∉ pS (E02 : M3 K) := by
      intro hp; apply hnot
      rw [← polySub_conj_iff g hP0, hconj]
      have hp' := pAS hE02 c 1 one_ne_zero
      simp only [iSm] at hp'; rwa [hp']
    have hA1' : g.1 * A * g.2 ∈ Ct (E02 : M3 K) := by
      have := (cCI g _ A).mpr hA1
      rw [hconj] at this
      have hc := cAS (E02 : M3 K) c 1 one_ne_zero
      simp only [iSm] at hc; rwa [hc] at this
    have hA2' : g.1 * A * g.2 ∈ Ct (g.1 * P₂ * g.2) := (cCI g P₂ A).mpr hA2
    exact no_regular_in_cent_E02_nilp hP2c' (isNilp1_conj g h2) hP2not' hA1' hA2' (isRegular_conj g hreg)
  rw [hempty, card_empty, nZ]

lemma card_reg_in_cent_E00_E11 :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E11 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) * (Q K - 2) := by
  let T : Finset (K × K × K) := Ω.filter λ t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hbij : (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E11 : M3 K)).card =
      T.card := by
    symm
    refine card_bij (λ t _ ↦ diagonal ![t.1, t.2.1, t.2.2]) ?_ ?_ ?_
    · intro t ht
      simp only [iF, iU, andT, T] at ht ⊢
      have h := (isRegular_mem_cent_E00_E11_iff (diagonal ![t.1, t.2.1, t.2.2])).mpr
        ⟨t.1, t.2.1, t.2.2, ht.1, ht.2.1, ht.2.2, rfl⟩
      exact ⟨h.2.2, h.1, h.2.1⟩
    · intro t₁ _ t₂ _ heq
      have h0 : t₁.1 = t₂.1 := by simpa [diagonal] using cf (cf heq 0) 0
      have h1 : t₁.2.1 = t₂.2.1 := by simpa [diagonal] using cf (cf heq 1) 1
      have h2 : t₁.2.2 = t₂.2.2 := by simpa [diagonal] using cf (cf heq 2) 2
      exact pE h0 (pE h1 h2)
    · intro A hA
      simp only [iF, iU, andT] at hA
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := (isRegular_mem_cent_E00_E11_iff A).mp ⟨hA.2.1, hA.2.2, hA.1⟩
      exact ⟨(a, b, c), by simp [T, hab, hac, hbc], rfl⟩
  rw [hbij]
  have hT : (T.card : ℚ) = Q K * (Q K - 1) * (Q K - 2) := by
    have hsum : T.card = ∑ a : K, ∑ b ∈ Ω.erase a, ((Ω.erase a).erase b).card := by
      have h1 : T.card = ∑ a : K, (Ω.filter λ p : K × K ↦ a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2).card := by
        have ht : T.filter (λ t ↦ t.1 ∈ (Ω : Finset K)) = T := by simp
        rw [← ht, ← sz (s := T) (t := Ω) (g := Prod.fst)]
        refine sQ rfl λ a _ ↦ ?_
        refine card_bij (λ t _ ↦ t.2) ?_ ?_ ?_
        · intro t ht; simp only [iF, iU, andT, T] at ht ⊢
          rw [← ht.2]; exact ht.1
        · intro t₁ ht₁ t₂ ht₂ h
          simp only [iF] at ht₁ ht₂
          exact pE (ht₁.2.trans ht₂.2.symm) h
        · intro p hp; simp only [iF, iU, andT] at hp
          exact ⟨(a, p), by simp [T, hp], rfl⟩
      rw [h1]
      refine sQ rfl λ a _ ↦ ?_
      have h2 : (Ω.filter λ p : K × K ↦ a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2).filter
          (λ p ↦ p.1 ∈ Ω.erase a) =
          Ω.filter λ p : K × K ↦ a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2 :=
        filter_true_of_mem λ p hp ↦ by simp [Ne.symm (iF.1 hp).2.1]
      rw [← h2, ← sz
        (s := Ω.filter λ p : K × K ↦ a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2)
        (t := Ω.erase a) (g := Prod.fst)]
      refine sQ rfl λ b hb ↦ ?_
      have hba : b ≠ a := (mem_erase.mp hb).1
      refine card_bij (λ p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp; simp only [iF, iU, andT] at hp
        simp only [mem_erase, iU, and_true]
        exact ⟨Ne.symm (hp.2 ▸ hp.1.2.2), Ne.symm hp.1.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [iF] at hp₁ hp₂
        exact pE (hp₁.2.trans hp₂.2.symm) h
      · intro c hc; simp only [mem_erase, iU, and_true] at hc
        exact ⟨(b, c), by simp [Ne.symm hba, Ne.symm hc.1, Ne.symm hc.2], rfl⟩
    rw [hsum, cS]
    have hinner : ∀ a : K, ((∑ b ∈ Ω.erase a, ((Ω.erase a).erase b).card : ℕ) : ℚ) =
        (Q K - 1) * (Q K - 2) := by
      intro a
      rw [cS]
      have heach : ∀ b ∈ Ω.erase a, (((Ω.erase a).erase b).card : ℚ) = Q K - 2 := by
        intro b hb
        rw [sE hb, sE (iU a), card_univ]
        have h2 : 2 ≤ fc K := by exact_mod_cast (Q_ge_two (K := K))
        have h1 : 1 ≤ fc K - 1 := by omega
        rw [nS h1, nS (by omega : 1 ≤ fc K), nO]
        ring
      rw [sQ rfl heach, sum_const, nE,
        sE (iU a), card_univ,
        nS (nP : 1 ≤ fc K), nO]
    rw [sQ rfl (λ a _ ↦ hinner a), sum_const, card_univ, nE]; ring
  exact hT

lemma card_reg_in_cent_E00_E12 :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E12 : M3 K)).card : ℚ) =
      Q K * (Q K - 1) ^ 2 := by
  let S : Finset (K × K × K) := Ω.filter λ t ↦ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0
  have hbij : (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E12 : M3 K)).card =
      S.card := by
    symm
    refine card_bij (λ t _ ↦ t.1 • (1 : M3 K) + t.2.1 • E00 + t.2.2 • E12) ?_ ?_ ?_
    · intro t ht
      simp only [iF, iU, andT, S] at ht ⊢
      have h := (isRegular_mem_cent_E00_E12_iff (t.1 • 1 + t.2.1 • E00 + t.2.2 • E12)).mpr
        ⟨t.1, t.2.1, t.2.2, ht.1, ht.2, rfl⟩
      exact ⟨h.2.2, h.1, h.2.1⟩
    · intro t₁ _ t₂ _ heq
      have h11 : t₁.1 = t₂.1 := by simpa [E00, E12, rO, eA] using cf (cf heq 1) 1
      have h00 : t₁.1 + t₁.2.1 = t₂.1 + t₂.2.1 := by
        simpa [E00, E12, rO, eA] using cf (cf heq 0) 0
      have h12 : t₁.2.2 = t₂.2.2 := by
        simpa [E00, E12, rO, eA] using cf (cf heq 1) 2
      exact pE h11 (pE (by linear_combination h00 - h11) h12)
    · intro A hA
      simp only [iF, iU, andT] at hA
      obtain ⟨a, b, c, hb, hc, rfl⟩ := (isRegular_mem_cent_E00_E12_iff A).mp ⟨hA.2.1, hA.2.2, hA.1⟩
      exact ⟨(a, b, c), by simp [S, hb, hc], rfl⟩
  rw [hbij]
  have hS : S = (Ω : Finset K) ×ˢ ((Ω.erase (0 : K)) ×ˢ (Ω.erase (0 : K))) := by
    ext ⟨a, b, c⟩; simp [S]
  rw [hS, sp, sp, card_univ,
    sE (iU _), card_univ,
    nM, nM, nS (nP : 1 ≤ fc K), nO]
  ring

lemma card_reg_in_cent_inter_idem_idem {P₁ P₂ : M3 K}
    (h1 : I1 P₁) (h2 : I1 P₂) (hcomm : P₂ ∈ Ct P₁) (hnot : P₂ ∉ pS P₁) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
      Q K * (Q K - 1) * (Q K - 2) := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hdot₁, rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_conj_E00 hu₁ hv₁ hdot₁
  have hE00 : D2 (E00 : M3 K) := ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : D2 (c₁ • 1 + rO u₁ v₁) := ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  have hconj1 : g₁.1 * (c₁ • 1 + rO u₁ v₁) * g₁.2 = c₁ • 1 + d3 v₁ u₁ • E00 := by
    rw [mD, aM, msC, smA, mulI, mulA, g₁.val_inv, ← mulA, hg₁]
  -- Conjugate `P₂` by `g₁`: it is `IsIdem1`, in `cent E00`, not in `polySub E00`!
  have hP2' : I1 (g₁.1 * P₂ * g₁.2) := isIdem1_conj g₁ h2
  have hP2c' : g₁.1 * P₂ * g₁.2 ∈ Ct (E00 : M3 K) := by
    have := (cCI g₁ _ P₂).mpr hcomm
    rw [hconj1, cAS _ c₁ (d3 v₁ u₁) hdot₁] at this; exact this
  have hP2not' : g₁.1 * P₂ * g₁.2 ∉ pS (E00 : M3 K) := by
    intro hp; apply hnot
    rw [← polySub_conj_iff g₁ hP0, hconj1, pAS hE00 c₁ (d3 v₁ u₁) hdot₁]; exact hp
  rcases hP2' with ⟨c₂, u₂, v₂, hu₂, hv₂, hdot₂, hP2eq⟩
  have hRc : rO u₂ v₂ ∈ Ct (E00 : M3 K) := by
    change E00 * rO u₂ v₂ = rO u₂ v₂ * E00
    have h := hP2c'; rw [hP2eq] at h
    change E00 * (c₂ • 1 + rO u₂ v₂) = (c₂ • 1 + rO u₂ v₂) * E00 at h
    simp only [mD, aM, msC, smA, mulI, iMul, add_right_inj] at h
    exact h
  have hE := cEn hRc
  have hu₂0 : u₂ 0 = 0 := by
    by_contra hu0
    have hv1 : v₂ 1 = 0 := (mulZ.1 hE.1).resolve_left hu0
    have hv2 : v₂ 2 = 0 := (mulZ.1 hE.2.1).resolve_left hu0
    have hv0 : v₂ 0 ≠ 0 := λ hv0 ↦ hv₂ (by apply bC <;> assumption)
    have hu1 : u₂ 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
    apply hP2not'; rw [hP2eq, mD2 hE00]
    refine ⟨c₂, u₂ 0 * v₂ 0, ?_⟩
    apply bE <;> simp [E00, rO, eA, hu1, hu2, hv1, hv2]
  have hv₂0 : v₂ 0 = 0 := by
    by_contra hv0
    have hu1 : u₂ 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
    exact hu₂ (by apply bC <;> assumption)
  obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_conj_block2_E11 hu₂0 hv₂0 hdot₂
  let g : GL (Fin 3) K := g₂ * g₁
  have hcard := card_conj_filter g
    (λ A ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E11 : M3 K))
    (λ A ↦ IR A ∧ A ∈ Ct (c₁ • 1 + rO u₁ v₁) ∧ A ∈ Ct P₂)
    (λ M ↦ by
      have hM : g.1 * M * g.2 = g₂.1 * (g₁.1 * M * g₁.2) * g₂.2 := by
        simp [g, mulA]
      have h1' : g.1 * M * g.2 ∈ Ct (E00 : M3 K) ↔ M ∈ Ct (c₁ • 1 + rO u₁ v₁) := by
        rw [hM, ← hg₂0, cCI g₂, ← cCI g₁ (c₁ • 1 + rO u₁ v₁) M, hconj1,
          cAS _ c₁ (d3 v₁ u₁) hdot₁]
      have h2' : g.1 * M * g.2 ∈ Ct (E11 : M3 K) ↔ M ∈ Ct P₂ := by
        have hP2g2 : g₂.1 * (g₁.1 * P₂ * g₁.2) * g₂.2 = c₂ • 1 + d3 v₂ u₂ • E11 := by
          rw [hP2eq, mD, aM, msC, smA, mulI, mulA, g₂.val_inv,
            ← mulA, hg₂1]
        rw [← cAS (E11 : M3 K) c₂ (d3 v₂ u₂) hdot₂, ← hP2g2, hM,
          cCI g₂, cCI g₁]
      exact ⟨λ ⟨hr, hc1, hc2⟩ ↦ ⟨by simpa [mulA] using isRegular_conj g⁻¹ hr, h1'.mp hc1, h2'.mp hc2⟩,
        λ ⟨hr, hc1, hc2⟩ ↦ ⟨isRegular_conj g hr, h1'.mpr hc1, h2'.mpr hc2⟩⟩)
  have hq : ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (c₁ • 1 + rO u₁ v₁) ∧ A ∈ Ct P₂).card : ℚ) =
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E11 : M3 K)).card : ℚ) := by
    congr 1; convert hcard.symm
  rw [hq, card_reg_in_cent_E00_E11]

lemma card_reg_in_cent_inter_idem_nilp {P₁ P₂ : M3 K}
    (h1 : I1 P₁) (h2 : N1 P₂) (hcomm : P₂ ∈ Ct P₁) (hnot : P₂ ∉ pS P₁) :
    ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
      Q K * (Q K - 1) ^ 2 := by
  rcases h1 with ⟨c₁, u₁, v₁, hu₁, hv₁, hdot₁, rfl⟩
  obtain ⟨g₁, hg₁⟩ := exists_conj_E00 hu₁ hv₁ hdot₁
  have hE00 : D2 (E00 : M3 K) := ⟨0, eV 0 1, eV 0 1, by simp, by simp, by simp [E00]⟩
  have hP0 : D2 (c₁ • 1 + rO u₁ v₁) := ⟨c₁, u₁, v₁, hu₁, hv₁, rfl⟩
  have hconj1 : g₁.1 * (c₁ • 1 + rO u₁ v₁) * g₁.2 = c₁ • 1 + d3 v₁ u₁ • E00 := by
    rw [mD, aM, msC, smA, mulI, mulA, g₁.val_inv, ← mulA, hg₁]
  have hP2' : N1 (g₁.1 * P₂ * g₁.2) := isNilp1_conj g₁ h2
  have hP2c' : g₁.1 * P₂ * g₁.2 ∈ Ct (E00 : M3 K) := by
    have := (cCI g₁ _ P₂).mpr hcomm
    rw [hconj1, cAS _ c₁ (d3 v₁ u₁) hdot₁] at this; exact this
  have hP2not' : g₁.1 * P₂ * g₁.2 ∉ pS (E00 : M3 K) := by
    intro hp; apply hnot
    rw [← polySub_conj_iff g₁ hP0, hconj1, pAS hE00 c₁ (d3 v₁ u₁) hdot₁]; exact hp
  rcases hP2' with ⟨c₂, u₂, v₂, hu₂, hv₂, hdot₂, hP2eq⟩
  have hRc : rO u₂ v₂ ∈ Ct (E00 : M3 K) := by
    change E00 * rO u₂ v₂ = rO u₂ v₂ * E00
    have h := hP2c'; rw [hP2eq] at h
    change E00 * (c₂ • 1 + rO u₂ v₂) = (c₂ • 1 + rO u₂ v₂) * E00 at h
    simp only [mD, aM, msC, smA, mulI, iMul, add_right_inj] at h
    exact h
  have hE := cEn hRc
  have hu₂0 : u₂ 0 = 0 := by
    by_contra hu0
    have hv1 : v₂ 1 = 0 := (mulZ.1 hE.1).resolve_left hu0
    have hv2 : v₂ 2 = 0 := (mulZ.1 hE.2.1).resolve_left hu0
    have hv0 : v₂ 0 ≠ 0 := λ hv0 ↦ hv₂ (by apply bC <;> assumption)
    have hu1 : u₂ 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
    apply hP2not'; rw [hP2eq, mD2 hE00]
    refine ⟨c₂, u₂ 0 * v₂ 0, ?_⟩
    apply bE <;> simp [E00, rO, eA, hu1, hu2, hv1, hv2]
  have hv₂0 : v₂ 0 = 0 := by
    by_contra hv0
    have hu1 : u₂ 1 = 0 := (mulZ.1 hE.2.2.1).resolve_right hv0
    have hu2 : u₂ 2 = 0 := (mulZ.1 hE.2.2.2).resolve_right hv0
    exact hu₂ (by apply bC <;> assumption)
  obtain ⟨g₂, hg₂0, hg₂1⟩ := exists_conj_block2_E12 hu₂ hv₂ hu₂0 hv₂0 hdot₂
  let g : GL (Fin 3) K := g₂ * g₁
  have hcard := card_conj_filter g
    (λ A ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E12 : M3 K))
    (λ A ↦ IR A ∧ A ∈ Ct (c₁ • 1 + rO u₁ v₁) ∧ A ∈ Ct P₂)
    (λ M ↦ by
      have hM : g.1 * M * g.2 = g₂.1 * (g₁.1 * M * g₁.2) * g₂.2 := by
        simp [g, mulA]
      have h1' : g.1 * M * g.2 ∈ Ct (E00 : M3 K) ↔ M ∈ Ct (c₁ • 1 + rO u₁ v₁) := by
        rw [hM, ← hg₂0, cCI g₂, ← cCI g₁ (c₁ • 1 + rO u₁ v₁) M, hconj1,
          cAS _ c₁ (d3 v₁ u₁) hdot₁]
      have h2' : g.1 * M * g.2 ∈ Ct (E12 : M3 K) ↔ M ∈ Ct P₂ := by
        have hP2g2 : g₂.1 * (g₁.1 * P₂ * g₁.2) * g₂.2 = c₂ • 1 + E12 := by
          rw [hP2eq, mD, aM, msC, smA, mulI, mulA, g₂.val_inv,
            ← mulA, hg₂1]
        have hc1 := cAS (E12 : M3 K) c₂ 1 one_ne_zero
        simp only [iSm] at hc1
        rw [← hc1, ← hP2g2, hM, cCI g₂, cCI g₁]
      exact ⟨λ ⟨hr, hc1, hc2⟩ ↦ ⟨by simpa [mulA] using isRegular_conj g⁻¹ hr, h1'.mp hc1, h2'.mp hc2⟩,
        λ ⟨hr, hc1, hc2⟩ ↦ ⟨isRegular_conj g hr, h1'.mpr hc1, h2'.mpr hc2⟩⟩)
  have hq : ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (c₁ • 1 + rO u₁ v₁) ∧ A ∈ Ct P₂).card : ℚ) =
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct (E00 : M3 K) ∧ A ∈ Ct (E12 : M3 K)).card : ℚ) := by
    congr 1; convert hcard.symm
  rw [hq, card_reg_in_cent_E00_E12]

/-- Double-counting sums `S1` and `S2` for `m(A) = #{P | IsDeg2 P ∧ P ∈ polySub A}` over regular `A`. -/
lemma sum_m_reg :
    ∑ A ∈ Ω.filter (λ A : M3 K ↦ IR A),
      ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) =
    Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
      ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
  have hswap :
      ∑ A ∈ Ω.filter (λ A : M3 K ↦ IR A),
        ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) =
      ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P),
        ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) := by
    simp only [card_filter, cS, Nat.cast_ite, nO, nZ]
    rw [sumC]
    have hL : ∀ A ∈ Ω.filter (λ A : M3 K ↦ IR A),
        ∑ P : M3 K, (if D2 P ∧ P ∈ pS A then (1 : ℚ) else 0) =
        ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P), if A ∈ Ct P then (1 : ℚ) else 0 := by
      intro A hA
      have hreg : IR A := (iF.1 hA).2
      rw [sF]
      refine sQ rfl λ P _ ↦ ?_
      have hiff : P ∈ pS A ↔ A ∈ Ct P := by
        rw [← cpR hreg]
        change A * P = P * A ↔ P * A = A * P; exact eq_comm
      by_cases hD : D2 P <;> simp [hD, hiff]
    rw [sumC, sQ rfl hL, sumC]
    refine sQ rfl λ P _ ↦ ?_
    rw [sF]
    refine sQ rfl λ A _ ↦ by by_cases hR : IR A <;> simp [hR]
  rw [hswap]
  have hunion : (Ω.filter λ P : M3 K ↦ D2 P) =
      (Ω.filter λ P : M3 K ↦ N1 P) ∪
      (Ω.filter λ P : M3 K ↦ I1 P) := by
    ext P; simp [dNI]
  have hdisj : Disjoint (Ω.filter λ P : M3 K ↦ N1 P)
      (Ω.filter λ P : M3 K ↦ I1 P) := by
    rw [sf]; intro P _ h1 h2; exact nDI ⟨h1, h2⟩
  rw [hunion, sum_union hdisj]
  have h1 : ∑ P ∈ Ω.filter (λ P : M3 K ↦ N1 P),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) := by
    rw [sQ rfl (λ P hP ↦ card_reg_in_cent_nilp (iF.1 hP).2),
      sum_const, nE, card_isNilp1]
  have h2 : ∑ P ∈ Ω.filter (λ P : M3 K ↦ I1 P),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
    rw [sQ rfl (λ P hP ↦ card_reg_in_cent_idem (iF.1 hP).2),
      sum_const, nE, card_isIdem1]
  rw [h1, h2]

lemma sum_m_sq_reg :
    ∑ A ∈ Ω.filter (λ A : M3 K ↦ IR A),
      (((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) ^ 2) =
    Q K * (Q K - 1) *
      (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
       (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
         ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
    2 * ((Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2)) := by
  let Reg : Finset (M3 K) := Ω.filter λ A ↦ IR A
  let Deg2 : Finset (M3 K) := Ω.filter λ P ↦ D2 P
  let Nilp : Finset (M3 K) := Ω.filter λ P ↦ N1 P
  let Idem : Finset (M3 K) := Ω.filter λ P ↦ I1 P
  -- Rewrite `∑_{A reg} m(A)^2 = ∑_{P₁ deg2} ∑_{P₂ deg2} #{A reg | A ∈ cent P₁ ∩ cent P₂}`
  have hswap :
      ∑ A ∈ Reg, (((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) ^ 2) =
      ∑ P₁ ∈ Deg2, ∑ P₂ ∈ Deg2,
        ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) := by
    have hL : ∀ A ∈ Reg,
        (((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) ^ 2) =
        ∑ P₁ ∈ Deg2, ∑ P₂ ∈ Deg2, if A ∈ Ct P₁ ∧ A ∈ Ct P₂ then (1 : ℚ) else 0 := by
      intro A hA
      have hreg : IR A := (iF.1 hA).2
      have hcard : ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) =
          ∑ P ∈ Deg2, if A ∈ Ct P then (1 : ℚ) else 0 := by
        simp only [Deg2, card_filter, cS, Nat.cast_ite, nO, nZ,
          sF]
        refine sQ rfl λ P _ ↦ ?_
        have hiff : P ∈ pS A ↔ A ∈ Ct P := by
          rw [← cpR hreg]
          change A * P = P * A ↔ P * A = A * P; exact eq_comm
        by_cases hD : D2 P <;> simp [hD, hiff]
      rw [hcard, sq, sum_mul]
      refine sQ rfl λ P₁ _ ↦ ?_
      rw [mS]
      refine sQ rfl λ P₂ _ ↦ ?_
      by_cases h1 : A ∈ Ct P₁ <;> by_cases h2 : A ∈ Ct P₂ <;> simp [h1, h2]
    rw [sQ rfl hL, sumC]
    refine sQ rfl λ P₁ _ ↦ ?_
    rw [sumC]
    refine sQ rfl λ P₂ _ ↦ ?_
    simp only [Reg, card_filter, cS, Nat.cast_ite, nO, nZ,
      sF]
    refine sQ rfl λ A _ ↦ by by_cases hR : IR A <;> simp [hR]
  rw [hswap]
  -- Split `P₂ ∈ Deg2` into `P₂ ∈ polySub P₁` vs `P₂ ∉ polySub P₁`!
  have hsplit : ∀ P₁ ∈ Deg2,
      ∑ P₂ ∈ Deg2, ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
      Q K * (Q K - 1) * ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁).card : ℚ) +
      ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
        ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) := by
    intro P₁ hP1
    have hD1 : D2 P₁ := (iF.1 hP1).2
    rw [← sum_filter_add_sum_filter_not Deg2 (λ P₂ ↦ P₂ ∈ pS P₁)]
    congr 1
    · have heq : Deg2.filter (λ P₂ ↦ P₂ ∈ pS P₁) =
          Ω.filter (λ P₂ ↦ D2 P₂ ∧ P₂ ∈ pS P₁) := by
        ext P₂; simp [Deg2]
      rw [heq]
      have hconst : ∀ P₂ ∈ Ω.filter (λ P₂ : M3 K ↦ D2 P₂ ∧ P₂ ∈ pS P₁),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁).card : ℚ) := by
        intro P₂ hP2
        have hP2' := (iF.1 hP2).2
        have hc := cent_eq_of_mem_polySub hD1 hP2'.1 hP2'.2
        congr 2; ext A; simp [hc]
      rw [sQ rfl hconst, sum_const, nE, card_deg2_in_polySub hD1]
    · -- For `P₂ ∉ cent P₁`, no regular `A` is in `cent P₁ ∩ cent P₂` (since `P₁, P₂ ∈ cent A = polySub A` commute!)
      rw [← sum_filter_add_sum_filter_not (Deg2.filter λ P₂ ↦ P₂ ∉ pS P₁) (λ P₂ ↦ P₂ ∈ Ct P₁)]
      have hzero : ∑ P₂ ∈ (Deg2.filter λ P₂ ↦ P₂ ∉ pS P₁).filter (λ P₂ ↦ P₂ ∉ Ct P₁),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) = 0 := by
        refine sum_eq_zero λ P₂ hP2 ↦ ?_
        have hnc : P₂ ∉ Ct P₁ := (iF.1 hP2).2
        have hempty : (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro A _ ⟨hreg, hA1, hA2⟩
          apply hnc
          have hP1A : P₁ ∈ pS A := by
            rw [← cpR hreg]; exact hA1.symm
          have hP2A : P₂ ∈ pS A := by
            rw [← cpR hreg]; exact hA2.symm
          rw [mpS] at hP1A hP2A
          rcases hP1A with ⟨a₁, b₁, c₁, rfl⟩
          rcases hP2A with ⟨a₂, b₂, c₂, rfl⟩
          change (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2) =
            (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2)
          simp only [aM, mD, smA, msC, sD, mulI, iMul, sq,
            mulA, smS]
          have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mulC]
          rw [hmc a₁ a₂, hmc a₁ b₂, hmc a₁ c₂, hmc b₁ a₂, hmc b₁ b₂, hmc b₁ c₂, hmc c₁ a₂, hmc c₁ b₂, hmc c₁ c₂]
          abel
        rw [hempty, card_empty, nZ]
      rw [hzero, addZ]
      refine sQ (by ext P₂; simp [and_comm, and_left_comm]) (λ _ _ ↦ rfl)
  rw [sQ rfl hsplit, uA, ← mS]
  -- Term 1: `q*(q-1) * ∑_{P₁ deg2} #{A reg | A ∈ cent P₁}`
  have hterm1 : ∑ P₁ ∈ Deg2, ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) := by
    have hunion : Deg2 = Nilp ∪ Idem := by ext P; simp [Deg2, Nilp, Idem, dNI]
    have hdisj : Disjoint Nilp Idem := by
      rw [sf]; intro P _ h1 h2; exact nDI ⟨h1, h2⟩
    rw [hunion, sum_union hdisj,
      sQ rfl (λ P hP ↦ card_reg_in_cent_nilp (iF.1 hP).2),
      sQ rfl (λ P hP ↦ card_reg_in_cent_idem (iF.1 hP).2),
      sum_const, sum_const, nE, nE, card_isNilp1, card_isIdem1]
  rw [hterm1]
  -- Term 2: split `(P₁, P₂)` into `(Nilp, Nilp)`, `(Nilp, Idem)`, `(Idem, Nilp)`, `(Idem, Idem)`!
  have hunion : Deg2 = Nilp ∪ Idem := by ext P; simp [Deg2, Nilp, Idem, dNI]
  have hdisj : Disjoint Nilp Idem := by
    rw [sf]; intro P _ h1 h2; exact nDI ⟨h1, h2⟩
  -- For `P₁ ∈ Idem`: split `P₂` into `Idem` and `Nilp`
  have hIdem_sum : ∑ P₁ ∈ Idem, ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
    have heach : ∀ P₁ ∈ Idem,
        ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
        ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
        (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
      intro P₁ hP1
      have hI1 : I1 P₁ := (iF.1 hP1).2
      have hsp : Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) =
          (Ω.filter λ P₂ ↦ I1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) ∪
          (Ω.filter λ P₂ ↦ N1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) := by
        ext P₂; simp only [iF, iU, andT, mem_union,
          Deg2, dNI]; tauto
      have hsp_d : Disjoint
          (Ω.filter λ P₂ ↦ I1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁)
          (Ω.filter λ P₂ ↦ N1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) := by
        rw [sf]; intro P₂ _ h1 h2; exact nDI ⟨h2.1, h1.1⟩
      rw [hsp, sum_union hsp_d]
      have hs1 : ∑ P₂ ∈ Ω.filter (λ P₂ : M3 K ↦ I1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
          ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) := by
        rw [sQ rfl (λ P₂ hP2 ↦ by
              have h := (iF.1 hP2).2
              exact card_reg_in_cent_inter_idem_idem hI1 h.1 h.2.1 h.2.2),
            sum_const, nE, card_idem1_in_cent_idem_not_poly hI1]
      have hs2 : ∑ P₂ ∈ Ω.filter (λ P₂ : M3 K ↦ N1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
          (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
        rw [sQ rfl (λ P₂ hP2 ↦ by
              have h := (iF.1 hP2).2
              exact card_reg_in_cent_inter_idem_nilp hI1 h.1 h.2.1 h.2.2),
            sum_const, nE, card_nilp1_in_cent_idem_not_poly hI1]
      rw [hs1, hs2]
    rw [sQ rfl heach, sum_const, nE, card_isIdem1]; ring
  -- For `P₁ ∈ Nilp`: `(Nilp, Nilp)` is 0, and `(Nilp, Idem)` equals `(Idem, Nilp)` by swapping `P₁, P₂`!
  have hNilp_sum : ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
    have h1 : ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
        ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
        ∑ P₁ ∈ Nilp, ∑ P₂ ∈ Idem,
          if P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁ then
            ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ)
          else 0 := by
      refine sQ rfl λ P₁ hP1 ↦ ?_
      have hN1 : N1 P₁ := (iF.1 hP1).2
      have hsp : Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) =
          (Ω.filter λ P₂ ↦ N1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) ∪
          (Ω.filter λ P₂ ↦ I1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) := by
        ext P₂; simp only [iF, iU, andT, mem_union,
          Deg2, dNI]; tauto
      have hsp_d : Disjoint
          (Ω.filter λ P₂ ↦ N1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁)
          (Ω.filter λ P₂ ↦ I1 P₂ ∧ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) := by
        rw [sf]; intro P₂ _ h1 h2; exact nDI ⟨h1.1, h2.1⟩
      rw [hsp, sum_union hsp_d,
        sum_eq_zero (λ P₂ hP2 ↦ by
          have h := (iF.1 hP2).2
          exact card_reg_in_cent_inter_nilp_nilp hN1 h.1 h.2.1 h.2.2),
        zAdd, ← sF]
      refine sQ (by ext P₂; simp [Idem]) (λ _ _ ↦ rfl)
    rw [h1, sumC]
    have h2 : ∀ P₂ ∈ Idem,
        ∑ P₁ ∈ Nilp, (if P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁ then
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) else 0) =
        (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2) := by
      intro P₂ hP2
      have hI2 : I1 P₂ := (iF.1 hP2).2
      have hcond : ∀ P₁ ∈ Nilp, (P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁) ↔ (P₁ ∈ Ct P₂ ∧ P₁ ∉ pS P₂) := by
        intro P₁ hP1
        have hN1 : N1 P₁ := (iF.1 hP1).2
        have hcomm_iff : P₂ ∈ Ct P₁ ↔ P₁ ∈ Ct P₂ := by
          change P₁ * P₂ = P₂ * P₁ ↔ P₂ * P₁ = P₁ * P₂; exact eq_comm
        have hnot1 : P₂ ∉ pS P₁ := by
          intro hmem
          obtain ⟨a, b, rfl⟩ := (mD2 (dNI.mpr (Or.inl hN1)) P₂).mp hmem
          rcases hN1 with ⟨c, u, v, hu, hv, hdot, rfl⟩
          have hb : b ≠ 0 := by
            rintro rfl; simp only [zSm, addZ] at hI2
            exact sDD ⟨⟨a, rfl⟩, dNI.mpr (Or.inr hI2)⟩
          have hN2 : N1 (a • 1 + b • (c • 1 + rO u v)) := by
            refine ⟨a + b * c, b • u, v, mN hb hu, hv, ?_, ?_⟩
            · have : d3 v (b • u) = b * d3 v u := by
                simp only [d3, sA, smE, mS]
                refine sQ rfl λ i _ ↦ by ring
              rw [this, hdot, mul_zero]
            · ext i j; simp [rO]; ring
          exact nDI ⟨hN2, hI2⟩
        have hnot2 : P₁ ∉ pS P₂ := by
          intro hmem
          obtain ⟨a, b, rfl⟩ := (mD2 (dNI.mpr (Or.inr hI2)) P₁).mp hmem
          rcases hI2 with ⟨c, u, v, hu, hv, hdot, rfl⟩
          have hb : b ≠ 0 := by
            rintro rfl; simp only [zSm, addZ] at hN1
            exact sDD ⟨⟨a, rfl⟩, dNI.mpr (Or.inl hN1)⟩
          have hI1 : I1 (a • 1 + b • (c • 1 + rO u v)) := by
            refine ⟨a + b * c, b • u, v, mN hb hu, hv, ?_, ?_⟩
            · have : d3 v (b • u) = b * d3 v u := by
                simp only [d3, sA, smE, mS]
                refine sQ rfl λ i _ ↦ by ring
              rw [this]; exact mZ hb hdot
            · ext i j; simp [rO]; ring
          exact nDI ⟨hN1, hI1⟩
        simp [hcomm_iff, hnot1, hnot2]
      rw [sQ rfl (λ P₁ hP1 ↦ by
        rw [if_congr (hcond P₁ hP1) rfl rfl]), ← sF]
      have hfilt : Nilp.filter (λ P₁ ↦ P₁ ∈ Ct P₂ ∧ P₁ ∉ pS P₂) =
          Ω.filter (λ P₁ ↦ N1 P₁ ∧ P₁ ∈ Ct P₂ ∧ P₁ ∉ pS P₂) := by
        ext P₁; simp [Nilp]
      rw [hfilt]
      have heach : ∀ P₁ ∈ Ω.filter (λ P₁ : M3 K ↦ N1 P₁ ∧ P₁ ∈ Ct P₂ ∧ P₁ ∉ pS P₂),
          ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ) =
          Q K * (Q K - 1) ^ 2 := by
        intro P₁ hP1
        have h := (iF.1 hP1).2
        have hswapA : (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂) =
            (Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₂ ∧ A ∈ Ct P₁) := by
          ext A; simp [and_comm, and_left_comm]
        rw [hswapA, card_reg_in_cent_inter_idem_nilp hI2 h.1 h.2.1 h.2.2]
      rw [sQ rfl heach, sum_const, nE, card_nilp1_in_cent_idem_not_poly hI2]
    rw [sQ rfl h2, sum_const, nE, card_isIdem1]; ring
  have houter := sum_union
    (f := λ P₁ ↦ ∑ P₂ ∈ Deg2.filter (λ P₂ ↦ P₂ ∈ Ct P₁ ∧ P₂ ∉ pS P₁),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P₁ ∧ A ∈ Ct P₂).card : ℚ)) hdisj
  rw [← hunion] at houter
  rw [houter, hNilp_sum, hIdem_sum]; ring

/-- Helper: for regular `A` and `B ∉ polySub A`, the number of `P ∈ polySub A` with `IsDeg2 P ∧ B ∈ cent P`
    is `q * (q - 1)` if `mdim A B = 5`, and `0` otherwise. -/
lemma card_deg2_witness_of_regular {A : M3 K} (hreg : IR A) {B : M3 K}
    (hBnot : B ∉ pS A) :
    ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A ∧ B ∈ Ct P).card : ℚ) =
      if md A B = 5 then Q K * (Q K - 1) else 0 := by
  split_ifs with h5
  · obtain ⟨_, P₀, hP0_poly, hP0_deg, hB_P0⟩ := (mdim_regular_eq_five_iff hreg B).mp h5
    have hset : (Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A ∧ B ∈ Ct P) =
        (Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS P₀) := by
      ext P
      simp only [iF, iU, andT]
      constructor
      · rintro ⟨hD, hP_poly, hBP⟩
        refine ⟨hD, ?_⟩
        by_contra hnot
        have hinter := cent_inter_eq_polySub hreg hP0_poly hP_poly hP0_deg hD hnot
        have hmem : B ∈ Ct P₀ ⊓ Ct P := ⟨hB_P0, hBP⟩
        rw [hinter] at hmem
        exact hBnot hmem
      · rintro ⟨hD, hP_sub⟩
        refine ⟨hD, ?_, ?_⟩
        · obtain ⟨a, b, rfl⟩ := (mD2 hP0_deg P).mp hP_sub
          have h1 : (1 : M3 K) ∈ pS A := by rw [mpS]; exact ⟨1, 0, 0, by simp⟩
          exact (pS A).add_mem ((pS A).smul_mem a h1) ((pS A).smul_mem b hP0_poly)
        · rw [cent_eq_of_mem_polySub hP0_deg hD hP_sub]; exact hB_P0
    rw [hset, card_deg2_in_polySub hP0_deg]
  · have hempty : (Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A ∧ B ∈ Ct P) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro P _ ⟨hD, hP_poly, hBP⟩
      exact h5 ((mdim_regular_eq_five_iff hreg B).mpr ⟨hBnot, P, hP_poly, hD, hBP⟩)
    rw [hempty, card_empty, nZ]

/-- Exact count of pairs `(A reg, B)` with `mdim A B = 5`. -/
lemma card_reg_d5 :
    ((Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ md X.1 X.2 = 5).card : ℚ) *
      (Q K * (Q K - 1)) =
    (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
     (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
       ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) *
    ((Q K) ^ 5 - (Q K) ^ 3) := by
  let Reg : Finset (M3 K) := Ω.filter λ A ↦ IR A
  have hL : ((Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ md X.1 X.2 = 5).card : ℚ) =
      ∑ A ∈ Reg, ((Ω.filter λ B : M3 K ↦ md A B = 5).card : ℚ) := by
    have h1 : (Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ md X.1 X.2 = 5).filter
        (λ X ↦ X.1 ∈ Reg) =
        Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ md X.1 X.2 = 5 :=
      filter_true_of_mem λ X hX ↦ iF.2 ⟨iU _, (iF.1 hX).2.1⟩
    rw [← h1, ← sz
      (s := Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ md X.1 X.2 = 5)
      (t := Reg) (g := Prod.fst), cS]
    refine sQ rfl λ A hA ↦ ?_
    congr 1
    refine card_bij (λ X _ ↦ X.2) ?_ ?_ ?_
    · intro X hX; simp only [iF, iU, andT] at hX ⊢; rw [← hX.2]; exact hX.1.2
    · intro X₁ hX₁ X₂ hX₂ h; simp only [iF] at hX₁ hX₂; exact pE (hX₁.2.trans hX₂.2.symm) h
    · intro B hB; simp only [iF, iU, andT] at hB
      exact ⟨(A, B), by simp [(iF.1 hA).2, hB], rfl⟩
  rw [hL, sum_mul]
  have heach : ∀ A ∈ Reg,
      ((Ω.filter λ B : M3 K ↦ md A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
      ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) * ((Q K) ^ 5 - (Q K) ^ 3) := by
    intro A hA
    have hreg : IR A := (iF.1 hA).2
    -- Double-count pairs `(B, P)` with `B ∉ polySub A`, `IsDeg2 P`, `P ∈ polySub A`, `B ∈ cent P`!
    have h1 : ((Ω.filter λ B : M3 K ↦ md A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
        ∑ B ∈ Ω.filter (λ B : M3 K ↦ B ∉ pS A),
          ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A ∧ B ∈ Ct P).card : ℚ) := by
      rw [sQ rfl (λ B hB ↦ card_deg2_witness_of_regular hreg (iF.1 hB).2),
        ← sF, sum_const, nE]
      have hfeq : (Ω.filter λ B : M3 K ↦ md A B = 5) =
          (Ω.filter λ B : M3 K ↦ B ∉ pS A).filter (λ B ↦ md A B = 5) := by
        ext B; simp only [iF, iU, andT]
        exact ⟨λ h5 ↦ ⟨λ hmem ↦ by have := (mr6 hreg B).mpr hmem; omega, h5⟩, And.right⟩
      rw [hfeq]
    rw [h1]
    conv_lhs => simp only [card_filter, cS, Nat.cast_ite, nO, nZ]
    rw [sumC]
    have h2 : ∑ P : M3 K, ∑ B ∈ Ω.filter (λ B : M3 K ↦ B ∉ pS A),
        (if D2 P ∧ P ∈ pS A ∧ B ∈ Ct P then (1 : ℚ) else 0) =
        ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
          ((Ω.filter λ B : M3 K ↦ B ∈ Ct P ∧ B ∉ pS A).card : ℚ) := by
      rw [sF]
      refine sQ rfl λ P _ ↦ ?_
      by_cases hP : D2 P ∧ P ∈ pS A
      · simp only [hP, andT, ↓reduceIte, card_filter, cS, Nat.cast_ite,
          nO, nZ]
        rw [sF]
        refine sQ rfl λ B _ ↦ by by_cases hB : B ∉ pS A <;> simp [hB, and_comm]
      · simp only [hP, ↓reduceIte]
        exact sum_eq_zero λ B _ ↦ by
          simp [show ¬ (D2 P ∧ P ∈ pS A ∧ B ∈ Ct P) from λ h ↦ hP ⟨h.1, h.2.1⟩]
    rw [h2]
    have h3 : ∀ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
        ((Ω.filter λ B : M3 K ↦ B ∈ Ct P ∧ B ∉ pS A).card : ℚ) =
        (Q K) ^ 5 - (Q K) ^ 3 := by
      intro P hP
      have hP' := (iF.1 hP).2
      have hsub : pS A ≤ Ct P := by
        intro B hB
        rw [mpS] at hB
        have hP'' := hP'.2; rw [mpS] at hP''
        rcases hB with ⟨a₁, b₁, c₁, rfl⟩
        rcases hP'' with ⟨a₂, b₂, c₂, rfl⟩
        change (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2) =
          (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2)
        simp only [aM, mD, smA, msC, sD, mulI, iMul, sq,
          mulA, smS]
        have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mulC]
        rw [hmc a₂ a₁, hmc a₂ b₁, hmc a₂ c₁, hmc b₂ a₁, hmc b₂ b₁, hmc b₂ c₁, hmc c₂ a₁, hmc c₂ b₁, hmc c₂ c₁]
        abel
      have hunion : (Ω.filter λ B : M3 K ↦ B ∈ Ct P) =
          (Ω.filter λ B : M3 K ↦ B ∈ pS A) ∪
          (Ω.filter λ B : M3 K ↦ B ∈ Ct P ∧ B ∉ pS A) := by
        ext B; simp only [iF, iU, andT, mem_union]
        constructor
        · intro hC; by_cases hB : B ∈ pS A; exact Or.inl hB; exact Or.inr ⟨hC, hB⟩
        · rintro (hB | ⟨hC, _⟩); exact hsub hB; exact hC
      have hdisj : Disjoint (Ω.filter λ B : M3 K ↦ B ∈ pS A)
          (Ω.filter λ B : M3 K ↦ B ∈ Ct P ∧ B ∉ pS A) := by
        rw [sf]; intro B _ h1 h2; exact h2.2 h1
      have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
      have hfin : dK K (pS A) = 3 := by
        rw [← cpR hreg, finrank_cent_of_regular hreg]
      rw [sU hdisj, nA, card_filter_submodule (Ct P),
        fcD hP'.1, card_filter_submodule (pS A), hfin] at hcard
      linear_combination hcard.symm
    rw [sQ rfl h3, sum_const, nE]
  rw [sQ rfl heach, ← sum_mul, sum_m_reg]

/-- Exact count of pairs `(A reg, B deg2)` with `mdim A B = 5`. -/
lemma card_reg_d5_deg2 :
    ((Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ D2 X.2 ∧ md X.1 X.2 = 5).card : ℚ) *
      (Q K * (Q K - 1)) =
    Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) *
      (Q K * (Q K - 1) * (Q K + 1) ^ 2) +
    (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
      ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) *
      (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) -
    (Q K * (Q K - 1) *
      (Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) +
       (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
         ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)))) +
     (Q K) ^ 3 * ((Q K) ^ 3 - 1) * ((Q K) ^ 2 * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) * (Q K - 2)) +
     2 * ((Q K) ^ 3 * ((Q K) ^ 3 - 1) * (Q K * ((Q K) ^ 2 - 1)) * (Q K * (Q K - 1) ^ 2))) := by
  let Reg : Finset (M3 K) := Ω.filter λ A ↦ IR A
  have hL : ((Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ D2 X.2 ∧ md X.1 X.2 = 5).card : ℚ) =
      ∑ A ∈ Reg, ((Ω.filter λ B : M3 K ↦ D2 B ∧ md A B = 5).card : ℚ) := by
    have h1 : (Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ D2 X.2 ∧ md X.1 X.2 = 5).filter
        (λ X ↦ X.1 ∈ Reg) =
        Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ D2 X.2 ∧ md X.1 X.2 = 5 :=
      filter_true_of_mem λ X hX ↦ iF.2 ⟨iU _, (iF.1 hX).2.1⟩
    rw [← h1, ← sz
      (s := Ω.filter λ X : M3 K × M3 K ↦ IR X.1 ∧ D2 X.2 ∧ md X.1 X.2 = 5)
      (t := Reg) (g := Prod.fst), cS]
    refine sQ rfl λ A hA ↦ ?_
    congr 1
    refine card_bij (λ X _ ↦ X.2) ?_ ?_ ?_
    · intro X hX; simp only [iF, iU, andT] at hX ⊢; rw [← hX.2]; exact hX.1.2
    · intro X₁ hX₁ X₂ hX₂ h; simp only [iF] at hX₁ hX₂; exact pE (hX₁.2.trans hX₂.2.symm) h
    · intro B hB; simp only [iF, iU, andT] at hB
      exact ⟨(A, B), by simp [(iF.1 hA).2, hB], rfl⟩
  rw [hL, sum_mul]
  have heach : ∀ A ∈ Reg,
      ((Ω.filter λ B : M3 K ↦ D2 B ∧ md A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
      (∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ)) -
      (((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A).card : ℚ) ^ 2) := by
    intro A hA
    have hreg : IR A := (iF.1 hA).2
    have h1 : ((Ω.filter λ B : M3 K ↦ D2 B ∧ md A B = 5).card : ℚ) * (Q K * (Q K - 1)) =
        ∑ B ∈ Ω.filter (λ B : M3 K ↦ D2 B ∧ B ∉ pS A),
          ((Ω.filter λ P : M3 K ↦ D2 P ∧ P ∈ pS A ∧ B ∈ Ct P).card : ℚ) := by
      rw [sQ rfl (λ B hB ↦ card_deg2_witness_of_regular hreg (iF.1 hB).2.2),
        ← sF, sum_const, nE]
      have hfeq : (Ω.filter λ B : M3 K ↦ D2 B ∧ md A B = 5) =
          (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∉ pS A).filter (λ B ↦ md A B = 5) := by
        ext B; simp only [iF, iU, andT]
        exact ⟨λ ⟨hD, h5⟩ ↦ ⟨⟨hD, λ hmem ↦ by have := (mr6 hreg B).mpr hmem; omega⟩, h5⟩,
          λ ⟨⟨hD, _⟩, h5⟩ ↦ ⟨hD, h5⟩⟩
      rw [hfeq]
    rw [h1]
    conv_lhs => simp only [card_filter, cS, Nat.cast_ite, nO, nZ]
    rw [sumC]
    have h2 : ∑ P : M3 K, ∑ B ∈ Ω.filter (λ B : M3 K ↦ D2 B ∧ B ∉ pS A),
        (if D2 P ∧ P ∈ pS A ∧ B ∈ Ct P then (1 : ℚ) else 0) =
        ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
          ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P ∧ B ∉ pS A).card : ℚ) := by
      rw [sF]
      refine sQ rfl λ P _ ↦ ?_
      by_cases hP : D2 P ∧ P ∈ pS A
      · simp only [hP, andT, ↓reduceIte, card_filter, cS, Nat.cast_ite,
          nO, nZ]
        rw [sF]
        refine sQ rfl λ B _ ↦ by
          by_cases hBd : D2 B <;> by_cases hBn : B ∉ pS A <;> simp [hBd, hBn]
      · simp only [hP, ↓reduceIte]
        exact sum_eq_zero λ B _ ↦ by
          simp [show ¬ (D2 P ∧ P ∈ pS A ∧ B ∈ Ct P) from λ h ↦ hP ⟨h.1, h.2.1⟩]
    rw [h2]
    have h3 : ∀ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P ∧ B ∉ pS A).card : ℚ) =
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) -
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS A).card : ℚ) := by
      intro P hP
      have hP' := (iF.1 hP).2
      have hsub : pS A ≤ Ct P := by
        intro B hB
        rw [mpS] at hB
        have hP'' := hP'.2; rw [mpS] at hP''
        rcases hB with ⟨a₁, b₁, c₁, rfl⟩
        rcases hP'' with ⟨a₂, b₂, c₂, rfl⟩
        change (a₂ • 1 + b₂ • A + c₂ • A ^ 2) * (a₁ • 1 + b₁ • A + c₁ • A ^ 2) =
          (a₁ • 1 + b₁ • A + c₁ • A ^ 2) * (a₂ • 1 + b₂ • A + c₂ • A ^ 2)
        simp only [aM, mD, smA, msC, sD, mulI, iMul, sq,
          mulA, smS]
        have hmc (r s : K) (M : M3 K) : (r * s) • M = (s * r) • M := by rw [mulC]
        rw [hmc a₂ a₁, hmc a₂ b₁, hmc a₂ c₁, hmc b₂ a₁, hmc b₂ b₁, hmc b₂ c₁, hmc c₂ a₁, hmc c₂ b₁, hmc c₂ c₁]
        abel
      have hunion : (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P) =
          (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS A) ∪
          (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P ∧ B ∉ pS A) := by
        ext B; simp only [iF, iU, andT, mem_union]
        constructor
        · rintro ⟨hD, hC⟩; by_cases hB : B ∈ pS A; exact Or.inl ⟨hD, hB⟩; exact Or.inr ⟨hD, hC, hB⟩
        · rintro (⟨hD, hB⟩ | ⟨hD, hC, _⟩); exact ⟨hD, hsub hB⟩; exact ⟨hD, hC⟩
      have hdisj : Disjoint (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ pS A)
          (Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P ∧ B ∉ pS A) := by
        rw [sf]; intro B _ h1 h2; exact h2.2.2 h1.2
      have hcard := ca (λ s : Finset (M3 K) ↦ (s.card : ℚ)) hunion
      rw [sU hdisj, nA] at hcard
      linear_combination hcard.symm
    rw [sQ rfl h3, uS, sum_const, nE, sq]
  rw [sQ rfl heach, uS, sum_m_sq_reg]
  congr 1
  -- Swap `∑_{A reg} ∑_{P deg2, P ∈ polySub A} deg2_in_Z(P) = ∑_{P deg2} reg_in_Z(P) * deg2_in_Z(P)`!
  have hswap :
      ∑ A ∈ Reg, ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
      ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P),
        ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) *
        ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) := by
    have hL' : ∀ A ∈ Reg,
        ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P ∧ P ∈ pS A),
          ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
        ∑ P ∈ Ω.filter (λ P : M3 K ↦ D2 P),
          if A ∈ Ct P then ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) else 0 := by
      intro A hA
      have hreg : IR A := (iF.1 hA).2
      rw [sF, sF]
      refine sQ rfl λ P _ ↦ ?_
      have hiff : P ∈ pS A ↔ A ∈ Ct P := by
        rw [← cpR hreg]
        change A * P = P * A ↔ P * A = A * P; exact eq_comm
      by_cases hD : D2 P <;> simp [hD, hiff]
    rw [sQ rfl hL', sumC]
    refine sQ rfl λ P _ ↦ ?_
    rw [← sF, sum_const, nE]
    have hfeq : Reg.filter (λ A ↦ A ∈ Ct P) = Ω.filter (λ A : M3 K ↦ IR A ∧ A ∈ Ct P) := by
      ext A; simp [Reg]
    rw [hfeq]
  rw [hswap]
  have hunion : (Ω.filter λ P : M3 K ↦ D2 P) =
      (Ω.filter λ P : M3 K ↦ N1 P) ∪
      (Ω.filter λ P : M3 K ↦ I1 P) := by
    ext P; simp [dNI]
  have hdisj : Disjoint (Ω.filter λ P : M3 K ↦ N1 P)
      (Ω.filter λ P : M3 K ↦ I1 P) := by
    rw [sf]; intro P _ h1 h2; exact nDI ⟨h1, h2⟩
  rw [hunion, sum_union hdisj]
  have h1 : ∑ P ∈ Ω.filter (λ P : M3 K ↦ N1 P),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) *
      ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
      Q K * ((Q K) ^ 3 - 1) * (Q K + 1) * ((Q K) ^ 5 - Q K - Q K * (Q K - 1) * (Q K + 1) ^ 2) *
        (Q K * (Q K - 1) * (Q K + 1) ^ 2) := by
    rw [sQ rfl (λ P hP ↦ by
      have h := (iF.1 hP).2
      rw [card_reg_in_cent_nilp h, card_deg2_in_cent_nilp h]),
      sum_const, nE, card_isNilp1]; ring
  have h2 : ∑ P ∈ Ω.filter (λ P : M3 K ↦ I1 P),
      ((Ω.filter λ A : M3 K ↦ IR A ∧ A ∈ Ct P).card : ℚ) *
      ((Ω.filter λ B : M3 K ↦ D2 B ∧ B ∈ Ct P).card : ℚ) =
      (Q K) ^ 3 * ((Q K) ^ 3 - 1) *
        ((Q K) ^ 5 - Q K - (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1))) *
        (Q K * (Q K - 1) + Q K * (Q K + 1) * ((Q K) ^ 2 - 1)) := by
    rw [sQ rfl (λ P hP ↦ by
      have h := (iF.1 hP).2
      rw [card_reg_in_cent_idem h, card_deg2_in_cent_idem h]),
      sum_const, nE, card_isIdem1]; ring
  rw [h1, h2]

/-- Exact `q`-to-1 bijection for `d = 4` when `A` is regular! -/
lemma card_reg_d4_fiber {A : M3 K} (hreg : IR A) :
    ((Ω.filter λ B : M3 K ↦ md A B = 4).card : ℚ) =
      Q K * ((Ω.filter λ M : M3 K ↦ D2 M ∧ md A M = 4).card : ℚ) := by
  have hbij : (Ω.filter λ B : M3 K ↦ md A B = 4).card =
      ((Ω : Finset K) ×ˢ (Ω.filter λ M : M3 K ↦ D2 M ∧ md A M = 4)).card := by
    symm
    refine card_bij (λ p _ ↦ p.2 + p.1 • A) ?_ ?_ ?_
    · intro p hp
      simp only [iP, iU, andT, iF] at hp ⊢
      rw [mdim_regular_add_smul hreg, hp.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [iP, iU, andT, iF] at hp₁ hp₂
      let B := p₁.2 + p₁.1 • A
      have hB4 : md A B = 4 := by dsimp [B]; rw [mdim_regular_add_smul hreg, hp₁.2]
      obtain ⟨β₀, _, huniq⟩ := (mdim_regular_eq_four_iff hreg B).1 hB4
      have hβ1 : p₁.1 = β₀ := huniq p₁.1 (by dsimp [B]; simpa using hp₁.1)
      have hβ2 : p₂.1 = β₀ := huniq p₂.1 (by
        dsimp only
        have : B - p₂.1 • A = p₂.2 := by dsimp [B]; rw [heq]; abel
        rw [this]; exact hp₂.1)
      have hβ : p₁.1 = p₂.1 := hβ1.trans hβ2.symm
      have hM : p₁.2 = p₂.2 := by
        rw [hβ] at heq; exact add_right_cancel heq
      exact pE hβ hM
    · intro B hB
      simp only [iF, iU, andT] at hB
      obtain ⟨β, hM_deg, _⟩ := (mdim_regular_eq_four_iff hreg B).1 hB
      have hM4 : md A (B - β • A) = 4 := by
        have : B - β • A = B + (-β) • A := by rw [neg_smul, sub_eq_add_neg]
        rw [this, mdim_regular_add_smul hreg, hB]
      refine ⟨(β, B - β • A), ?_, by rw [sub_add_cancel]⟩
      simp only [iP, iU, andT, iF]
      exact ⟨hM_deg, hM4⟩
  rw [hbij, sp, card_univ, nM]

noncomputable def pr (K : Type) [Field K] [Fintype K] (P R : M3 K → Prop) (m : ℕ) : ℚ :=
  (Ω.filter λ X : M3 K × M3 K ↦ P X.1 ∧ R X.2 ∧ md X.1 X.2 = m).card

lemma pr_symm (P R : M3 K → Prop) (m : ℕ) : pr K P R m = pr K R P m := by
  unfold pr
  congr 1
  exact card_equiv (Equiv.prodComm _ _) (by simp [mdim_symm, and_left_comm])

lemma pr_sum (P R : M3 K → Prop) (m : ℕ) : pr K P R m =
    ∑ A ∈ Ω.filter P, ((Ω.filter λ B ↦ R B ∧ md A B = m).card : ℚ) := by
  simp [pr, card_filter, Fintype.sum_prod_type, ite_and, sF, apply_ite]

lemma pr_fib {P R : M3 K → Prop} {m : ℕ} {c : ℚ}
    (h : ∀ A, P A → ((Ω.filter λ B ↦ R B ∧ md A B = m).card : ℚ) = c) :
    pr K P R m = (Ω.filter P).card * c := by
  rw [pr_sum, sQ rfl λ A hA ↦ h A (iF.1 hA).2, sum_const, nE]

lemma pr_const {P R : M3 K → Prop} {t : ℕ} (h : ∀ A B, P A → R B → md A B = t) (m : ℕ) :
    pr K P R m = if m = t then ((Ω.filter P).card * (Ω.filter R).card : ℚ) else 0 := by
  rw [← mul_ite_zero]
  refine pr_fib λ A hA ↦ ?_
  split_ifs with hm
  · congr 2; ext B; simp +contextual [hm, h A B hA]
  · simp +contextual [h A _ hA, Ne.symm hm]

lemma pr_zero {P R : M3 K → Prop} {m : ℕ} (h : ∀ A B, P A → R B → md A B ≠ m) : pr K P R m = 0 := by
  simp +contextual [pr, h]

lemma pr_or {P P₁ P₂ : M3 K → Prop} (h : ∀ A, P A ↔ P₁ A ∨ P₂ A) (h' : ∀ A, P₁ A → ¬ P₂ A) (R : M3 K → Prop) (m : ℕ) :
    pr K P R m = pr K P₁ R m + pr K P₂ R m := by
  simp only [pr, h, or_and_right, filter_or]
  rw [sU (sf.2 λ X _ a b ↦ h' _ a.1 b.1), nA]

lemma pr_tot (P R : M3 K → Prop) : ((Ω.filter P).card * (Ω.filter R).card : ℚ) =
    ∑ m ∈ ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ), pr K P R m := by
  unfold pr
  rw [← cS, ← nM, ← sp, card_eq_sum_card_fiberwise λ X _ ↦ mdim_mem_support X.1 X.2]
  simp [filter_filter, ← filter_product, and_assoc]


lemma strata (m : ℕ) :
    ((Ω.filter λ X : M3 K × M3 K ↦ md X.1 X.2 = m).card : ℚ) =
      pr K IS IS m + 2 * pr K IS D2 m + pr K IS IR m +
        pr K D2 D2 m + pr K IR D2 m + pr K IR (λ _ ↦ True) m := by
  have h (R : M3 K → Prop) : pr K (λ _ ↦ True) R m = pr K IS R m + (pr K D2 R m + pr K IR R m) := by
    rw [← pr_or (P := λ A ↦ ¬ IS A), ← pr_or]
    · simp [em]
    · simp
    · intro A
      have := @sDD K _ A
      unfold IR; tauto
    · exact λ A a b ↦ b.2 a
  trans pr K (λ _ ↦ True) (λ _ ↦ True) m
  · simp [pr]
  rw [h, pr_symm IS λ _ ↦ True, pr_symm D2 λ _ ↦ True, h, h, pr_symm D2 IS,
    pr_symm IR IS]
  ring

lemma main : OMA.R_mo_468145_R2.H1 := by
  intro K _ _
  refine ⟨λ X ↦ by simp only [span_eq_maninSub, mdim_mem_support], λ k hk ↦
    (?_ : (_ : ℚ) = _).trans ((strata (K := K) k).trans ?_)⟩
  · simp only [span_eq_maninSub]
  have s (t : ℕ) (R : M3 K → Prop) (h : ∀ B, R B → dK K (Ct B) = t) :=
    pr_const (P := IS) (R := R) (t := 2 * t) (by rintro _ B ⟨c, rfl⟩ hB; rw [mdim_scalar_left, h B hB])
  have s1 := s 9 IS λ B ↦ finrank_cent_of_isScalar
  have s2 := s 5 D2 λ B ↦ fcD
  have s3 := s 3 IR λ B ↦ finrank_cent_of_regular
  have d {m} (h : m ≠ 5 ∧ m ≠ 6 ∧ m ≠ 8 ∧ m ≠ 10) : pr K D2 D2 m = 0 :=
    pr_zero λ A B a b ↦ by have := mdim_deg2_mem a b; omega
  have g {m} (R : M3 K → Prop) (h : m ∉ ({3, 4, 5, 6} : Finset ℕ)) : pr K IR R m = 0 :=
    pr_zero λ A B a _ e ↦ h (e ▸ mdim_regular_mem a B)
  have g3 : pr K IR D2 3 = 0 :=
    pr_zero λ A B a b e ↦ by have := (mdim_regular_eq_four_iff a B).2 0 (by simpa); omega
  have d8 := pr_fib λ A ↦ card_deg2_mdim8 (K := K) (A := A)
  have d10 : pr K D2 D2 10 = _ * (Q K * (Q K - 1)) := pr_fib λ A hA ↦ by
    simpa only [and_congr_right (mdim_deg2_eq_ten_iff hA)] using card_deg2_in_polySub hA
  have d6 := pr_or (λ A ↦ dNI (K := K) (A := A)) (λ A h h' ↦ nDI ⟨h, h'⟩) D2 6
  rw [pr_fib (P := N1) (K := K) λ A ⟨c, u, v, hu, hv, h, e⟩ ↦ e ▸ (card_deg2_mdim6_aux hu hv).trans (if_pos h),
    pr_fib (P := I1) (K := K) λ A ⟨c, u, v, hu, hv, h, e⟩ ↦ e ▸ (card_deg2_mdim6_aux hu hv).trans (if_neg h)] at d6
  have g6 := (pr_sum IR D2 6).trans ((sQ rfl λ A h ↦ by
    simp [mr6 (iF.1 h).2]).trans (sum_m_reg (K := K)))
  have t6 : pr K IR (λ _ ↦ True) 6 = _ * Q K ^ 3 := pr_fib λ A h ↦ by
    simp only [andT, mr6 h]
    rw [card_filter_submodule, finrank_polySub_of_regular h]
  have t4 : pr K IR (λ _ ↦ True) 4 = Q K * pr K IR D2 4 := by
    rw [pr_sum, pr_sum, mS]
    exact sQ rfl λ A h ↦ by simpa using card_reg_d4_fiber (iF.1 h).2
  have g5 := card_reg_d5_deg2 (K := K)
  have t5 := card_reg_d5 (K := K)
  have a := pr_tot (K := K) D2 D2
  have b := pr_tot (K := K) IR D2
  have c := pr_tot (K := K) IR λ _ ↦ True
  have q0 := Q_ne_zero (K := K)
  have q1 := q1N (K := K)
  rw [show ((Ω.filter _).card : ℚ) = pr K IR D2 5 from rfl, ← eq_div_iff (mZ q0 q1)] at g5
  rw [show ((Ω.filter _).card : ℚ) = pr K IR (λ _ ↦ True) 5 by simp [pr], ← eq_div_iff (mZ q0 q1)] at t5
  simp [d, g, g3, d8, d10, d6, g6, t6, t4, card_isDeg2, card_isRegular, card_isNilp1, card_isIdem1, card_M3, ← sub_eq_iff_eq_add] at a b c
  delta OMA.R_mo_468145_R2.H1.match_1
  simp only [mem_insert, iO] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s1, s2, s3, d, g, g3, d8, d10, d6, g6, t6, t4, ← a, ← b, ← c, g5, t5, card_isScalar, card_isDeg2, card_isRegular, card_isNilp1, card_isIdem1]
  all_goals field_simp
  all_goals ring

end Counting

end OMA.P_mo_468145_R2_H1

theorem OMA.solution : OMA.R_mo_468145_R2.H1 := OMA.P_mo_468145_R2_H1.main
