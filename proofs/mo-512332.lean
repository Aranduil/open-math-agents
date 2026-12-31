import OMAStatements.S_mo_512332
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Fin

open Module Set Filter Topology OMA.S_mo_512332
open scoped Manifold ContDiff

namespace OMA.P_mo_512332

private theorem total {n : ℕ} (D : EndSpace n) :
    finrank ℝ (LinearMap.range D.toLinearMap) + finrank ℝ (Hzero D) = n := by
  simpa [Hzero, finrank_pi] using D.toLinearMap.finrank_range_add_finrank_ker

private theorem upper {M : Type*} [TopologicalSpace M] {n : ℕ} {D : M → EndSpace n}
    (h : Continuous D) : UpperSemicontinuous (fun x => finrank ℝ (Hzero (D x))) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro j
  have ho := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin n → ℝ)
    (F := Fin n → ℝ) (n+1-j)
  convert ho.preimage h using 1
  ext x
  change finrank ℝ (Hzero (D x)) < j ↔
    (↑(n+1-j) : Cardinal) ≤ (D x).toLinearMap.rank
  rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
  have := total (D x)
  omega

private noncomputable def diag (n : ℕ) : (Fin n → ℝ) →L[ℝ] EndSpace n :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin'.toLinearMap.comp (Matrix.diagonalLinearMap (Fin n) ℝ ℝ)))

private theorem diag_rank {n : ℕ} (v : Fin n → ℝ) :
    finrank ℝ (LinearMap.range (diag n v).toLinearMap) =
    Fintype.card {i // v i ≠ 0} := by
  change finrank ℝ (LinearMap.range (Matrix.toLin' (Matrix.diagonal v))) = _
  exact Nat.cast_injective (R := Cardinal) (by
    rw [finrank_eq_rank]
    exact LinearMap.rank_diagonal v)

private theorem classify {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] (n : ℕ) (k : M → ℕ) :
    (∃ D : M → EndSpace n, ContMDiff I 𝓘(ℝ, EndSpace n) ∞ D ∧
      ∀ x, finrank ℝ (Hzero (D x)) = k x) ↔
    (∀ x, k x ≤ n) ∧ UpperSemicontinuous k := by
  constructor
  · rintro ⟨D,hD,hk⟩
    constructor
    · intro x
      rw [← hk x]
      have := total (D x)
      omega
    · rw [← funext hk]
      exact upper hD.continuous
  · rintro ⟨hbound, husc⟩
    have hs (i : Fin n) : IsOpen {x | i.val < n - k x} := by
      convert upperSemicontinuous_iff_isOpen_preimage.mp husc (n - i.val) using 1
      ext x
      change i.val < n - k x ↔ k x < n - i.val
      omega
    choose f supp smooth _ using fun i =>
      (hs i).exists_contMDiff_support_eq (n := ⊤) I
    let v (x : M) (i : Fin n) := f i x
    have hv : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ v := contMDiff_pi_space.mpr smooth
    refine ⟨diag n ∘ v, (diag n).contDiff.comp_contMDiff hv, ?_⟩
    intro x
    have ht := total (diag n (v x))
    rw [diag_rank, Fintype.card_subtype] at ht
    have he : (Finset.univ.filter fun i : Fin n => v x i ≠ 0) =
        (Finset.univ.filter fun i : Fin n => i.val < n - k x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ Function.support (f i) ↔ _
      rw [supp i]
      rfl
    rw [he, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le _ _)] at ht
    change finrank ℝ (Hzero (diag n (v x))) = k x
    have := hbound x
    omega

end OMA.P_mo_512332

open OMA.P_mo_512332

theorem OMA.solution : type_of% @OMA.S_mo_512332.main := by
  classical
  intro E H M _ _ _ _ I _ _ _ _ _
  refine ⟨classify I, ?_⟩
  intro C hC hnot
  let k (x : M) : ℕ := if x ∈ C then 1 else 0
  have hk (x : M) : k x ≤ 1 := by unfold k; split <;> decide
  have hu : UpperSemicontinuous k := by
    apply upperSemicontinuous_iff_isOpen_preimage.mpr
    intro j
    match j with
    | 0 =>
      have he : k ⁻¹' Iio 0 = ∅ := by ext x; simp
      rw [he]
      exact isOpen_empty
    | 1 =>
      have he : k ⁻¹' Iio 1 = Cᶜ := by
        ext x
        by_cases hx : x ∈ C <;> simp [k, hx]
      rw [he]
      exact hC.isOpen_compl
    | j+2 =>
      have he : k ⁻¹' Iio (j+2) = univ := by
        apply Set.eq_univ_of_forall
        intro x
        change k x < j+2
        have := hk x
        omega
      rw [he]
      exact isOpen_univ
  obtain ⟨D, hD, hdim⟩ := (classify I 1 k).mpr ⟨hk, hu⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact fun x hx => (hdim x).trans (if_pos hx)
  · exact fun x hx => (hdim x).trans (if_neg hx)
  · intro hlocal
    apply hnot
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hlocal x] with y hy
    obtain ⟨e⟩ := hy
    have he := e.finrank_eq
    rw [hdim y, hdim x] at he
    by_contra hn
    simp [k, hx, hn] at he
