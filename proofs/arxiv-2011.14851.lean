import OMAStatements.S_arxiv_2011_14851
import Mathlib

open MeasureTheory OMA.S_arxiv_2011_14851

lemma oma2011_inj (n : ℕ) :
    ∀ᵐ t ∂(volume : Measure (Fin (n + 1) → ℝ)), Function.Injective t := by
  have hpair : ∀ i j : Fin (n + 1), ∀ᵐ t ∂(volume : Measure (Fin (n + 1) → ℝ)),
      i ≠ j → t i ≠ t j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun t h => absurd hij h
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
    have hker : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hm : (Pi.single i 1 : Fin (n + 1) → ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      simp [L, Pi.single_apply, Ne.symm hij] at hm
    have h0 := Measure.addHaar_submodule volume (LinearMap.ker L) hker
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro t ht
    push_neg at ht
    simp [L, ht.2]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hpair i j] with t ht
  intro a b hab
  by_contra hne
  exact ht a b hne hab

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  intro n a x₀ t
  filter_upwards [ae_restrict_of_ae (oma2011_inj n)] with times ht
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sq]
  refine Finset.sum_eq_single σ (fun τ _ hτ => ?_) (by simp)
  unfold orderedTerm
  split_ifs with h1 h2
  · exfalso
    apply hτ
    have := Tuple.unique_monotone h1.1 h2.1
    exact Equiv.ext fun k => ht (congrFun this.symm k)
  · simp
  · simp
  · simp
