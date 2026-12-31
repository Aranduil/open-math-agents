import OMAStatements.S_arxiv_2408_09910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hZ : DenseRange (fun n : ℤ => n • (a : AddCircle (2 * Real.pi))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  have hN : DenseRange (fun n : ℕ => n • (a : AddCircle (2 * Real.pi))) :=
    denseRange_zsmul_iff_nsmul.mp hZ
  have huc : UniformContinuous e :=
    CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.mp huc τ hτ
  have hcover : ∃ M : ℕ, ∀ y : AddCircle (2 * Real.pi),
      ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ dist (y + n • (a : AddCircle (2 * Real.pi))) 0 < δ := by
    let U : ℕ → Set (AddCircle (2 * Real.pi)) :=
      fun n => {y | dist (y + (n + 1) • (a : AddCircle (2 * Real.pi))) 0 < δ}
    have hUo : ∀ n, IsOpen (U n) := by
      intro n
      exact isOpen_lt ((continuous_id.add continuous_const).dist continuous_const)
        continuous_const
    have hUc : (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆ ⋃ n, U n := by
      intro y _
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hN (-y - (a : AddCircle (2 * Real.pi))) δ hδ
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      show dist (y + (n + 1) • (a : AddCircle (2 * Real.pi))) 0 < δ
      rw [dist_comm, dist_eq_norm] at hn
      rw [dist_eq_norm]
      have heq : y + (n + 1) • (a : AddCircle (2 * Real.pi)) - 0
          = n • (a : AddCircle (2 * Real.pi)) - (-y - (a : AddCircle (2 * Real.pi))) := by
        rw [succ_nsmul]
        abel
      rw [heq]
      exact hn
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
    refine ⟨F.sup id + 1, fun y => ?_⟩
    have hy := hF (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨n, hnF, hny⟩ := hy
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
    exact ⟨n + 1, Nat.succ_pos n, Nat.succ_le_succ hle, hny⟩
  obtain ⟨M, hM⟩ := hcover
  refine ⟨M + 1, fun r s => ?_⟩
  have step : ∀ x : AddCircle (2 * Real.pi),
      ∃ n : ℕ, 0 < n ∧ n ≤ M ∧
        dist (x + n • (a : AddCircle (2 * Real.pi))) (e.symm s) < δ := by
    intro x
    obtain ⟨n, h1, h2, h3⟩ := hM (x - e.symm s)
    refine ⟨n, h1, h2, ?_⟩
    rw [dist_eq_norm] at h3 ⊢
    have heq : x + n • (a : AddCircle (2 * Real.pi)) - e.symm s
        = x - e.symm s + n • (a : AddCircle (2 * Real.pi)) - 0 := by
      abel
    rw [heq]
    exact h3
  choose f hf1 hf2 hf3 using step
  let v : ℕ → ℕ := fun j =>
    Nat.rec (f r) (fun _ m => m + f (r + m • (a : AddCircle (2 * Real.pi)))) j
  have hv0 : v 0 = f r := rfl
  have hvs : ∀ j, v (j + 1) = v j + f (r + v j • (a : AddCircle (2 * Real.pi))) :=
    fun j => rfl
  have hvd : ∀ j, dist (r + v j • (a : AddCircle (2 * Real.pi))) (e.symm s) < δ := by
    intro j
    cases j with
    | zero => exact hf3 r
    | succ j =>
      rw [hvs, add_nsmul, ← add_assoc]
      exact hf3 _
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0]
    exact hf1 r
  · rw [hv0]
    exact Nat.lt_succ_of_le (hf2 r)
  · apply strictMono_nat_of_lt_succ
    intro j
    rw [hvs]
    exact Nat.lt_add_of_pos_right (hf1 _)
  · intro j
    rw [hvs, Nat.add_sub_cancel_left]
    exact Nat.lt_succ_of_le (hf2 _)
  · intro j
    have h := hδe (hvd j)
    rwa [e.apply_symm_apply] at h
