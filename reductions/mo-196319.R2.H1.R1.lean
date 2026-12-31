import OMAReductions.R_mo_196319_R2

-- Credit: @qixingyiguan
namespace OMA.R_mo_196319_R2_H1_R1

open OMA.S_mo_196319

/-- Finite certificates: low rank, bounded squared lengths, and a vanishing
edge-subset sum. The quotient identifies endpoints of all selected edges. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : Finset (Fin (n+1) × Fin (n+1)))
      (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
    M.PosSemidef ∧ M.rank ≤ 9 ∧ (∀ i, M i i ≤ 4) ∧
    (∀ i j, M i i - 2 * M i j + M j j ≤ 1) ∧
    (∀ e ∈ E, (max 0 (1-ε))^2 ≤ M e.1 e.1 - 2 * M e.1 e.2 + M e.2 e.2) ∧
    (∑ S ∈ E.powerset, (-1 : ℤ)^S.card *
      10 ^ Nat.card (Quot (fun i j => (i,j) ∈ S))) = 0

/-- Realization of a positive semidefinite matrix in the prescribed dimension. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ), M.PosSemidef → M.rank ≤ 9 →
    ∃ v : Fin m → Space 9, ∀ i j, inner ℝ (v i) (v j) = M i j

/-- Edge inclusion-exclusion, including isolated vertices. -/
def H3 : Prop :=
  ∀ (m : ℕ) (E : Finset (Fin m × Fin m)),
    (Nat.card {c : Fin m → Fin 10 // ∀ e ∈ E, c e.1 ≠ c e.2} : ℤ) =
      ∑ S ∈ E.powerset, (-1 : ℤ)^S.card *
        10 ^ Nat.card (Quot (fun i j => (i,j) ∈ S))

theorem main : H1 → H2 → H3 → OMA.R_mo_196319_R2.H1 := by
  intro cert realize count
  apply OMA.R_mo_196319_R2.all_sets_iff.mpr
  suffices step : ∀ ε : ℝ, 0 < ε →
      ∃ T : Set (Space 9), T.Finite ∧ T.Nonempty ∧ T.encard ≤ ⊤ ∧
        T ⊆ Metric.closedBall 0 2 ∧
        (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
        (∀ c : Space 9 → Fin 10, ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y) by
    obtain ⟨K, _, _, hd, hb⟩ := OMA.R_mo_196319_R2.compact_obstruction step
    exact ⟨K, by rw [hd]; exact zero_lt_one, by rw [hd]; exact ENNReal.one_lt_top, hb⟩
  intro ε he
  obtain ⟨n, E, M, hp, hr, hb, hu, hl, hz⟩ := cert ε he
  obtain ⟨v, hv⟩ := realize _ M hp hr
  have normEq (i) : ‖v i‖^2 = M i i := (real_inner_self_eq_norm_sq _).symm.trans (hv i i)
  have distEq (i j) : dist (v i) (v j) ^ 2 = M i i - 2 * M i j + M j j := by
    rw [dist_eq_norm, norm_sub_sq_real, normEq, normEq, hv]
  refine ⟨Set.range v, Set.finite_range v, ⟨v 0, 0, rfl⟩, le_top, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [normEq]
    norm_num
    exact hb i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have h : dist (v i) (v j) ≤ 1 :=
      le_of_sq_le_sq (by rw [distEq, one_pow]; exact hu i j) zero_le_one
    exact h.trans (le_add_of_nonneg_right he.le)
  · intro c
    have hit : ∃ e ∈ E, c (v e.1) = c (v e.2) := by
      by_contra! h
      have pos : 0 < Nat.card {a : Fin (n+1) → Fin 10 // ∀ e ∈ E, a e.1 ≠ a e.2} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨c ∘ v, h⟩⟩, inferInstance⟩
      have hzero := (count _ E).trans hz
      exact pos.ne' (by exact_mod_cast hzero)
    obtain ⟨e, hed, hc⟩ := hit
    refine ⟨v e.1, ⟨_, rfl⟩, v e.2, ⟨_, rfl⟩, hc, ?_⟩
    apply (le_max_right (0 : ℝ) (1-ε)).trans
    apply le_of_sq_le_sq _ dist_nonneg
    rw [distEq]
    exact hl e hed

end OMA.R_mo_196319_R2_H1_R1
