import OMAStatements.S_flagged_hesse_ququart_projective_simulability
import Mathlib

-- Credit: @Qwert-ly
namespace OMA.R_flagged_hesse_ququart_projective_simulability_R2

open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix
open scoped ComplexOrder

/-- The integer basis selection problem at the algebraic endpoint. -/
def H1 : Prop :=
  ∀ x : ℝ, 48368 / 100000 < x → x < 48370 / 100000 →
    8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0 →
  ∀ (n : ℕ), 0 < n → ∀ A K : Fin 16 → M4,
    (∀ i j k, ∃ a b c d : ℤ,
      (A i j k).re = (a : ℝ) ∧ (A i j k).im = (b : ℝ) ∧
      (K i j k).re = (c : ℝ) ∧ (K i j k).im = (d : ℝ)) →
    (∀ i, (A i).PosSemidef ∧ A i * A i = (A i).trace • A i ∧
      (K i).PosSemidef ∧ K i * A i = 0 ∧ (K i + A i).PosDef) →
    (∑ i, A i) = (n : ℂ) • (1 : M4) →
    (∀ d : Fin 16 → ℝ, (∑ i, (d i : ℂ) • A i) = 0 → ∀ i, d i = 0) →
    ∃ (U : M4) (b : Fin 4 → Fin 16), Uᴴ * U = 1 ∧
      (∑ j, ((Uᴴ * K (b j) * U) j j).re) ≤
        ((1 - (6 - 3 * x ^ 2) / (3 - x) ^ 2) / 3) *
          ∑ j, ((K (b j)).trace).re

/-- The sharp upper witness, calibrated on the flagged line (Section 3).
The constant term of the affine score is moved to the right. -/
def H2 : Prop :=
  ∀ x : ℝ, 48368 / 100000 < x → x < 48370 / 100000 →
    8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0 →
  ∃ f : (Fin 10 → M4) →ₗ[ℝ] ℝ,
    (∀ v : ℝ, f (depolarize v flaggedHesse) =
      x + (3 - x) * ((1 + 3 * v) / 4) + 237 / 1000) ∧
    ∀ P : Fin 10 → M4,
      (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) →
      (∀ a b, a ≠ b → P a * P b = 0) → ∑ a, P a = 1 →
      f P ≤ x + (3 - x) * ((6 - 3 * x ^ 2) / (3 - x) ^ 2) + 237 / 1000

/-- Supporting costs and a compressed contact frame (Sections 7.1 and 7.2).
For a real functional take Hermitian representatives on Hermitian inputs.
Here c is the trace of the common dual bound and K consists of the slacks. -/
def H3 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ f : (Fin N → M4) →ₗ[ℝ] ℝ,
  ∃ (c : ℝ) (K : Fin N → M4) (a : Fin 16 → Fin N) (z : Fin 16 → Fin 4 → ℂ),
    (∀ E, IsPOVM E → f E ≤ c) ∧
    (∀ r : ℝ, ∀ M : Fin N → M4, (∀ i, (M i)ᴴ = M i) → ∑ i, M i = (r : ℂ) • (1 : M4) →
      f M + ∑ i, (K i * M i).trace.re = r * c) ∧
    (∀ i, (K i).PosSemidef) ∧
    (∀ i, z i ≠ 0 ∧ K (a i) * vecMulVec (z i) (star (z i)) = 0) ∧
    ∑ i, vecMulVec (z i) (star (z i)) = (1 : M4)

/-- Density of rescaled integer costs on contact frames (Section 7.3). -/
def H4 : Prop :=
  ∀ (z : Fin 16 → Fin 4 → ℂ) (K : Fin 16 → M4),
    (∀ i, z i ≠ 0 ∧ (K i).PosSemidef ∧ K i * vecMulVec (z i) (star (z i)) = 0) →
    ∑ i, vecMulVec (z i) (star (z i)) = (1 : M4) →
    K ∈ closure {L | ∃ (s : ℝ) (n : ℕ) (A B : Fin 16 → M4),
      0 < s ∧ L = s • B ∧ 0 < n ∧
      (∀ i j k, ∃ a b c d : ℤ,
        (A i j k).re = (a : ℝ) ∧ (A i j k).im = (b : ℝ) ∧
        (B i j k).re = (c : ℝ) ∧ (B i j k).im = (d : ℝ)) ∧
      (∀ i, (A i).PosSemidef ∧ A i * A i = (A i).trace • A i ∧
        (B i).PosSemidef ∧ B i * A i = 0 ∧ (B i + A i).PosDef) ∧
      (∑ i, A i) = (n : ℂ) • (1 : M4) ∧
      (∀ d : Fin 16 → ℝ, (∑ i, (d i : ℂ) • A i) = 0 → ∀ i, d i = 0)}

section

open scoped Matrix.Norms.L2Operator

private lemma compactU : CompactSpace (unitary M4) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_sphere (0 : M4) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  simpa [Metric.mem_sphere] using CStarRing.norm_coe_unitary (⟨U, hU⟩ : unitary M4)

end

private lemma cost_closed (δ : ℝ) :
    IsClosed {K : Fin 16 → M4 | ∃ (U : M4) (b : Fin 4 → Fin 16), Uᴴ * U = 1 ∧
      (∑ j, ((Uᴴ * K (b j) * U) j j).re) ≤ δ * ∑ j, (K (b j)).trace.re} := by
  let _ := compactU
  have closed (b : Fin 4 → Fin 16) :
      IsClosed {K : Fin 16 → M4 | ∃ U : M4, Uᴴ * U = 1 ∧
        (∑ j, ((Uᴴ * K (b j) * U) j j).re) ≤ δ * ∑ j, (K (b j)).trace.re} := by
    let S : Set ((Fin 16 → M4) × unitary M4) :=
      {p | (∑ j, ((p.2.valᴴ * p.1 (b j) * p.2.val) j j).re) ≤
         δ * ∑ j, (p.1 (b j)).trace.re}
    have hc : IsClosed S := by
      unfold S
      exact isClosed_le (by fun_prop) (by fun_prop)
    convert isClosedMap_fst_of_compactSpace S hc using 1
    ext K
    constructor
    · rintro ⟨U, hU, h⟩
      exact ⟨(K, ⟨U, hU, mul_eq_one_comm.mp hU⟩), h, rfl⟩
    · rintro ⟨⟨L, U⟩, h, rfl⟩
      exact ⟨U.val, U.property.1, h⟩
  convert isClosed_iUnion_of_finite closed using 1
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact exists_comm

private lemma real_cost (h1 : H1) (h4 : H4)
    {x : ℝ} (lo : 48368 / 100000 < x) (hi : x < 48370 / 100000)
    (root : 8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0)
    (z : Fin 16 → Fin 4 → ℂ) (K : Fin 16 → M4)
    (hz : ∀ i, z i ≠ 0 ∧ (K i).PosSemidef ∧ K i * vecMulVec (z i) (star (z i)) = 0)
    (hs : ∑ i, vecMulVec (z i) (star (z i)) = (1 : M4)) :
    ∃ (U : M4) (b : Fin 4 → Fin 16), Uᴴ * U = 1 ∧
      (∑ j, ((Uᴴ * K (b j) * U) j j).re) ≤
        ((1 - (6 - 3 * x ^ 2) / (3 - x) ^ 2) / 3) * ∑ j, (K (b j)).trace.re := by
  refine closure_minimal ?_ (cost_closed ((1 - (6 - 3 * x ^ 2) / (3 - x) ^ 2) / 3))
    (h4 z K hz hs)
  rintro _ ⟨s, n, A, B, hs', rfl, hn, hg, hp, he, hd⟩
  obtain ⟨U, b, hu, h⟩ := h1 x lo hi root n hn A B hg hp he hd
  refine ⟨U, b, hu, ?_⟩
  simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← Finset.mul_sum]
  rw [mul_left_comm _ s]
  exact mul_le_mul_of_nonneg_left h hs'.le

-- Carathéodory gives a finite union of compact parameter spaces.
private lemma compact_hull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hs : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let mix (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → S)) :=
    ∑ i, p.1.val i • (p.2 i).val
  have hc (n : ℕ) : IsCompact (Set.range (mix n)) := by
    apply isCompact_range
    unfold mix
    refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ ?_
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have he : convexHull ℝ S =
      ⋃ n : Fin (Module.finrank ℝ V + 2), Set.range (mix n.val) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, t, z, w, hz, hi, hw, hsum, heq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le
        (hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))⟩,
        (⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hsum⟩,
         fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩), ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans heq
    · rintro ⟨n, ⟨w, z⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
        w.property.1 w.property.2 (fun i => (z i).property) rfl
  rw [he]
  exact isCompact_iUnion fun n => hc n.val

variable {N : ℕ}

section
open scoped Matrix.Norms.L2Operator

private lemma compact_pvm (N : ℕ) :
    IsCompact {P : Fin N → M4 | (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1} := by
  apply (isCompact_closedBall (0 : Fin N → M4) 1).of_isClosed_subset
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro i
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    · apply IsClosed.inter
      · apply isClosed_iInter
        intro i
        apply isClosed_iInter
        intro j
        apply isClosed_iInter
        intro _
        exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
  · intro P hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : star (P i) * P i = P i := by
      change (P i)ᴴ * P i = P i
      rw [(hp.1 i).1, (hp.1 i).2]
    have hn := congrArg norm h
    rw [CStarRing.norm_star_mul_self] at hn
    nlinarith [sq_nonneg (‖P i‖ - 1)]

private lemma sim_of_tests (M : Fin N → M4)
    (test : ∀ f : (Fin N → M4) →ₗ[ℝ] ℝ, ∃ P : Fin N → M4,
      (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 ∧ f M ≤ f P) :
    IsProjSimulable M := by
  let S := {P : Fin N → M4 | (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
    (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}
  have hm : M ∈ convexHull ℝ S := by
    by_contra h
    obtain ⟨f, u, hlt, hu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) (compact_hull (compact_pvm N)).isClosed h
    obtain ⟨P, hp, ho, hs, hf⟩ := test f.toLinearMap
    exact (not_lt_of_ge hf) ((hlt P (subset_convexHull ℝ S ⟨hp, ho, hs⟩)).trans hu)
  obtain ⟨ι, t, w, P, hw, hs, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hm
  let e := (Fintype.equivFin ι).symm
  have hpos : 0 < Fintype.card ι := by
    by_contra! hn
    have _ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp at hs
  refine ⟨Fintype.card ι, fun i => w (e i), fun i => P (e i), hpos,
    fun i => hw _, (e.sum_comp w).trans hs, fun i => (hp _).1,
    fun i => (hp _).2.1, fun i => (hp _).2.2, ?_⟩
  intro a
  rw [← e.sum_comp (fun i => w i • P i), Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end

private lemma bound_mixture {M : Fin N → M4} (hM : IsProjSimulable M)
    (f : (Fin N → M4) →ₗ[ℝ] ℝ) (c : ℝ)
    (hb : ∀ P : Fin N → M4, (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) →
      (∀ i j, i ≠ j → P i * P j = 0) → ∑ i, P i = 1 → f P ≤ c) : f M ≤ c := by
  obtain ⟨L, p, P, _, hpos, hsum, hp, ho, hs, hm⟩ := hM
  have he : M = ∑ i, p i • P i := by
    funext a
    rw [hm a, Finset.sum_apply]
    rfl
  rw [he, map_sum]
  calc
    _ ≤ ∑ i, p i * c := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hb _ (hp i) (ho i) (hs i)) (hpos i)
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

-- Columns of the selected unitary, with their original labels restored.
private lemma columns (U : M4) (hu : Uᴴ * U = 1) :
    ∃ R : Fin 4 → M4,
      (∀ j, (R j)ᴴ = R j) ∧
      (∀ j k, R j * R k = if j = k then R j else 0) ∧
      (∑ j, R j) = 1 ∧ (∀ j, (R j).trace = 1) ∧
      ∀ (K : M4) j, (K * R j).trace = (Uᴴ * K * U) j j := by
  let D : Fin 4 → M4 := fun j => Matrix.single j j 1
  refine ⟨fun j => U * D j * Uᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp [D, Matrix.mul_assoc, conjTranspose_single]
  · intro j k
    have hd : D j * D k = if j = k then D j else 0 := by
      by_cases h : j = k
      · subst k
        simp [D, single_mul_single_same]
      · rw [if_neg h]
        exact single_mul_single_of_ne 1 j j k h 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * D j) Uᴴ U,
      hu, Matrix.mul_one, Matrix.mul_assoc U (D j), hd]
    split <;> simp
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hd : ∑ j, D j = 1 := Matrix.sum_single_one
    rw [hd, Matrix.mul_one, mul_eq_one_comm.mp hu]
  · intro j
    rw [trace_mul_cycle, hu, Matrix.one_mul]
    exact trace_single_eq_same j 1
  · intro K j
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc Uᴴ]
    simp [D, trace_mul_single]

private lemma group_columns (R : Fin 4 → M4) (b : Fin 4 → Fin N)
    (hr : ∀ j, (R j)ᴴ = R j)
    (hm : ∀ j k, R j * R k = if j = k then R j else 0)
    (hs : ∑ j, R j = 1) :
    let P := fun i => ∑ j, if b j = i then R j else 0
    (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
    (∀ i k, i ≠ k → P i * P k = 0) ∧ ∑ i, P i = 1 := by
  intro P
  have act (i j) : P i * R j = if b j = i then R j else 0 := by
    unfold P
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · split <;> simp [hm]
    · intro k _ hk
      split <;> simp [hm, hk]
    · simp
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold P
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [hr]
  · change P i * (∑ j, if b j = i then R j else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : b j = i <;> simp [act, h]
  · intro i k hik
    change P i * (∑ j, if b j = k then R j else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hj
      simp [act, hj, Ne.symm hik]
    · simp
  · unfold P
    rw [Finset.sum_comm]
    simpa using hs

-- Apply the adjoint noise map to the separating functional.
private lemma linear_noise (v : ℝ) :
    ∃ D : (Fin N → M4) →ₗ[ℝ] (Fin N → M4), ∀ E, D E = depolarize v E := by
  refine ⟨{ toFun := depolarize v
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro A B
    funext i
    simp only [depolarize, Pi.add_apply, trace_add, add_div, add_smul, smul_add]
    abel
  · intro r A
    funext i
    simp only [RingHom.id_apply, depolarize, Pi.smul_apply, trace_smul,
      Complex.real_smul, mul_div_assoc, mul_smul, smul_add]
    rw [smul_comm (v : ℂ) r, smul_comm ((1 - v : ℝ) : ℂ) (r : ℂ)]
    rfl

private lemma pullback (v δ : ℝ) (hv : v + 4 * δ = 1)
    (R : Fin 4 → M4) (b : Fin 4 → Fin N) (K : Fin N → M4)
    (hr : ∀ j, (R j)ᴴ = R j) (hs : ∑ j, R j = 1)
    (ht : ∀ j, (R j).trace = 1)
    (hc : (∑ j, (K (b j) * R j).trace.re) ≤ δ * ∑ j, (K (b j)).trace.re) :
    ∃ M : Fin N → M4, (∀ i, (M i)ᴴ = M i) ∧ ∑ i, M i = (v : ℂ) • (1 : M4) ∧
      (∑ i, (K i * M i).trace.re) ≤ 0 ∧
      depolarize v M = v • (fun i => ∑ j, if b j = i then R j else 0) := by
  let T := fun j => R j - (δ : ℂ) • (1 : M4)
  let M := fun i => ∑ j, if b j = i then T j else 0
  have hv' : (v : ℂ) + 4 * δ = 1 := by exact_mod_cast hv
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold M
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [T, hr]
  · unfold M
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, T, Finset.sum_sub_distrib,
      hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hvv : (v : ℂ) = 1 - 4 * δ := eq_sub_of_add_eq hv'
    rw [hvv, sub_smul, one_smul, mul_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  · have he (i : Fin N) : (K i * M i).trace.re =
        ∑ j, if b j = i then (K i * T j).trace.re else 0 := by
      unfold M
      rw [Finset.mul_sum, trace_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    simp_rw [he]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, T, Matrix.mul_one, Complex.sub_re, smul_eq_mul, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.re_ofReal_mul]
    exact sub_nonpos.mpr hc
  · obtain ⟨D, hD⟩ := linear_noise (N := N) v
    have ht' (j) : (v : ℂ) • T j + ((1 - v : ℝ) : ℂ) •
        (((T j).trace / 4) • (1 : M4)) = v • R j := by
      have tr : (T j).trace = (v : ℂ) := by
        simp [T, ht, trace_smul, trace_one]
        linear_combination -hv'
      rw [tr, smul_smul, show ((1 - v : ℝ) : ℂ) * (v / 4) = (v : ℂ) * δ by
        push_cast
        linear_combination -(v : ℂ) / 4 * hv', mul_smul]
      unfold T
      rw [smul_sub, sub_add_cancel]
      rfl
    have he : M = ∑ j, fun i => if b j = i then T j else 0 := by
      funext i
      rw [Finset.sum_apply]
    rw [← hD, he, map_sum]
    funext i
    rw [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hD]
    simp only [depolarize]
    split
    · exact ht' j
    · simp

-- Deterministic branches at zero visibility, as in R1.
private lemma base_v_zero {N : ℕ} (hN : 1 ≤ N) (E : Fin N → M4) (hE : IsPOVM E) :
    IsProjSimulable (depolarize 0 E) := by
  obtain ⟨hpsd, hsum⟩ := hE
  let p : Fin N → ℝ := fun a => ((E a).trace).re / 4
  let P : Fin N → Fin N → M4 := fun j a => if j = a then 1 else 0
  have htr_nonneg : ∀ a, 0 ≤ ((E a).trace).re := fun a => by
    have hnn : 0 ≤ (E a).trace := (hpsd a).trace_nonneg
    exact (Complex.nonneg_iff.mp hnn).1
  have htr_real : ∀ a, (E a).trace = (((E a).trace).re : ℂ) := fun a => by
    have hnn : 0 ≤ (E a).trace := (hpsd a).trace_nonneg
    have him : ((E a).trace).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    exact Complex.ext rfl (by simpa using him)
  have hsum_tr : ∑ a : Fin N, (E a).trace = 4 := by
    calc ∑ a : Fin N, (E a).trace = (∑ a : Fin N, E a).trace := by rw [← Matrix.trace_sum]
      _ = (1 : M4).trace := by rw [hsum]
      _ = 4 := by simp [Matrix.trace_one]
  refine ⟨N, p, P, by omega, fun a => div_nonneg (htr_nonneg a) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · have hre : ∑ a : Fin N, ((E a).trace).re = 4 := by
      have := congrArg Complex.re hsum_tr
      simpa using this
    dsimp only [p]
    rw [← Finset.sum_div, hre]
    norm_num
  · intro j a
    dsimp only [P]
    split_ifs <;> simp
  · intro j a b hab
    dsimp only [P]
    by_cases hja : j = a
    · subst hja; simp [hab]
    · simp [hja]
  · intro j
    dsimp only [P]
    simp
  · intro a
    unfold depolarize
    simp only [Complex.ofReal_zero, zero_smul, zero_add, sub_zero, Complex.ofReal_one, one_smul]
    rw [htr_real a]
    have hrhs : ∑ j : Fin N, (p j : ℂ) • P j a = (p a : ℂ) • (1 : M4) := by
      rw [Finset.sum_eq_single a]
      · simp [P]
      · intro j _ hne; simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrhs]
    congr 1
    dsimp only [p]
    push_cast
    ring

private lemma endpoint_test (h1 : H1) (h3 : H3) (h4 : H4)
    {x : ℝ} (lo : 48368 / 100000 < x) (hi : x < 48370 / 100000)
    (root : 8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0)
    (v : ℝ) (hv : 0 < v)
    (he : v + 4 * ((1 - (6 - 3 * x ^ 2) / (3 - x) ^ 2) / 3) = 1)
    (hN : 1 ≤ N) (E : Fin N → M4) (hE : IsPOVM E)
    (f : (Fin N → M4) →ₗ[ℝ] ℝ) :
    ∃ P : Fin N → M4, (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 ∧ f (depolarize v E) ≤ f P := by
  obtain ⟨D, hD⟩ := linear_noise (N := N) v
  obtain ⟨c, K, a, z, hmax, hdual, hpos, hz, hs⟩ := h3 N hN (f.comp D)
  obtain ⟨U, b, hu, hcost⟩ := real_cost h1 h4 lo hi root z (fun i => K (a i))
    (fun i => ⟨(hz i).1, hpos _, (hz i).2⟩) hs
  obtain ⟨R, hr, hm, hsum, ht, htr⟩ := columns U hu
  let l := fun j => a (b j)
  let P := fun i => ∑ j, if l j = i then R j else 0
  obtain ⟨hp, ho, hp1⟩ := group_columns R l hr hm hsum
  obtain ⟨M, hh, htot, hneg, hnoise⟩ := pullback v _ he R l K hr hsum ht
    (by simp_rw [htr]; exact hcost)
  refine ⟨P, hp, ho, hp1, ?_⟩
  have h := hdual v M hh htot
  change f (D M) + _ = _ at h
  rw [hD, hnoise, map_smul, smul_eq_mul] at h
  rw [← hD]
  apply (hmax E hE).trans
  apply le_of_mul_le_mul_left _ hv
  change v * c ≤ v * f P
  exact h.symm.le.trans (add_le_of_nonpos_right hneg)

private lemma cutoff (h2 : H2) {x : ℝ} (lo : 48368 / 100000 < x)
    (hi : x < 48370 / 100000) (root : 8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0)
    (v : ℝ) (hf : IsProjSimulable (depolarize v flaggedHesse)) :
    v ≤ (4 * ((6 - 3 * x ^ 2) / (3 - x) ^ 2) - 1) / 3 := by
  obtain ⟨f, hcal, htest⟩ := h2 x lo hi root
  have h := bound_mixture hf f _ htest
  rw [hcal] at h
  have hx : 0 < 3 - x := by linarith
  have hl : (1 + 3 * v) / 4 ≤ (6 - 3 * x ^ 2) / (3 - x) ^ 2 := by
    apply le_of_mul_le_mul_left _ hx
    linarith
  linarith

private lemma parameter :
    ∃ x : ℝ, 48368 / 100000 < x ∧ x < 48370 / 100000 ∧
      8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3 = 0 := by
  let g := fun x : ℝ => 8 * x ^ 6 - 24 * x ^ 4 + 18 * x ^ 2 - 3
  have h₀ : g (48368 / 100000) < 0 := by norm_num [g]
  have h₁ : 0 < g (48370 / 100000) := by norm_num [g]
  obtain ⟨x, h, hx⟩ := intermediate_value_Icc (f := g)
    (show (48368 / 100000 : ℝ) ≤ 48370 / 100000 by norm_num)
    (by unfold g; fun_prop) (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h₀.le, h₁.le⟩)
  exact ⟨x, h.1.lt_of_ne (by rintro rfl; exact h₀.ne hx),
    h.2.lt_of_ne (by rintro rfl; exact h₁.ne hx.symm), hx⟩

private lemma interpolate (v w : ℝ) (hw : 0 < w) (E : Fin N → M4) :
    depolarize v E = (v / w) • depolarize w E + (1 - v / w) • depolarize 0 E := by
  funext i
  apply Matrix.ext
  intro j k
  simp only [depolarize, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  have hn : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  ring

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_flagged_hesse_ququart_projective_simulability.main := by
  intro h1 h2 h3 h4 v hv _ hf N hN E hE
  obtain ⟨x, lo, hi, root⟩ := parameter
  let t := (6 - 3 * x ^ 2) / (3 - x) ^ 2
  let w := (4 * t - 1) / 3
  have hle : v ≤ w := cutoff h2 lo hi root v hf
  have hw : 0 < w := by
    have ht : 1 / 4 < t := by
      unfold t
      have hx : 0 < 3 - x := by linarith
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos (show 0 < x by linarith) (show 0 < 1 - x by linarith)]
    unfold w
    linarith
  have he : w + 4 * ((1 - t) / 3) = 1 := by unfold w; ring
  apply sim_of_tests
  intro f
  obtain ⟨P, hp, ho, hs, htop⟩ := endpoint_test h1 h3 h4 lo hi root w hw he hN E hE f
  have hr : v / w ≤ 1 := (div_le_one hw).mpr hle
  have hav : f (depolarize v E) ≤ max (f P) (f (depolarize 0 E)) := by
    rw [interpolate v w hw E, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let m := max (f P) (f (depolarize 0 E))
    have htop' : f (depolarize w E) ≤ m := htop.trans (le_max_left _ _)
    have hzero : f (depolarize 0 E) ≤ m := le_max_right _ _
    exact (add_le_add (mul_le_mul_of_nonneg_left htop' (div_nonneg hv hw.le))
      (mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr hr))).trans_eq
        (show v / w * m + (1 - v / w) * m = m by ring)
  obtain h | h := le_max_iff.mp hav
  · exact ⟨P, hp, ho, hs, h⟩
  · obtain ⟨L, p, Q, hL, hpos, hsum, hq, hqo, hqs, hm⟩ := base_v_zero hN E hE
    have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => f (Q i))
      Finset.univ_nonempty
    refine ⟨Q k, hq k, hqo k, hqs k, h.trans ?_⟩
    have hz : depolarize 0 E = ∑ i, p i • Q i := by
      funext a
      rw [hm a, Finset.sum_apply]
      rfl
    rw [hz, map_sum]
    calc
      _ ≤ ∑ i, p i * f (Q k) := by
        apply Finset.sum_le_sum
        intro i hi'
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hk i hi') (hpos i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end OMA.R_flagged_hesse_ququart_projective_simulability_R2
