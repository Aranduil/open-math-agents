import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Fill the quota first with rows strictly below the cutoff, then with ties. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A C r T
  dsimp only
  intro hTF hr hC budget
  let w (x : V) := (A.filter (G.Adj x)).card
  let rows (s : ℕ) := C.filter (fun x => w x ≤ s)
  have hw (x : V) : w x ≤ A.card := Finset.card_filter_le _ _
  have hExists : ∃ s, r ≤ (rows s).card := by
    refine ⟨A.card, ?_⟩
    simpa [rows, hw] using hC
  let s := Nat.find hExists
  have hs : r ≤ (rows s).card := Nat.find_spec hExists
  have hsa : s ≤ A.card := Nat.find_min' hExists (by simpa [rows, hw] using hC)
  let small := C.filter (fun x => w x < s)
  have hsmall : small ⊆ rows s := by
    intro x hx
    obtain ⟨hxC, hxw⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxC, hxw.le⟩
  have hsmallCard : small.card ≤ r := by
    by_cases hz : s = 0
    · simp [small, hz]
    have hEq : small = rows (s - 1) := by
      apply Finset.ext
      intro x
      simp only [small, rows, Finset.mem_filter, Nat.lt_iff_le_pred (Nat.pos_of_ne_zero hz)]
    rw [hEq]
    exact (Nat.lt_of_not_ge (Nat.find_min hExists (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.zero_lt_one))).le
  obtain ⟨U, hsmallU, hUrows, hUr⟩ :=
    Finset.exists_subsuperset_card_eq hsmall hsmallCard hs
  have hUC : U ⊆ C := hUrows.trans (Finset.filter_subset _ _)
  let b (x : V) := (A.filter fun y => ¬ G.Adj x y).card
  have hComplement (x : V) : w x + b x = A.card :=
    Finset.card_filter_add_card_filter_not ..
  have hTotal : (∑ x ∈ U, w x) + ∑ x ∈ U, b x = A.card*r := by
    rw [← Finset.sum_add_distrib]
    simp [hComplement, hUr, Nat.mul_comm]
  have hBudget : T + (∑ x ∈ U, b x) ≤ A.card*r := by
    have h := budget U hUC hUr
    change T*r + r*(∑ x ∈ U, b x) ≤ A.card*r*r at h
    apply Nat.le_of_mul_le_mul_right _ hr
    simpa only [Nat.add_mul, Nat.mul_comm (∑ x ∈ U, b x) r] using h
  have hDeficit : (∑ x ∈ C, (s - w x)) = ∑ x ∈ U, (s - w x) := by
    symm
    apply Finset.sum_subset hUC
    intro x hxC hxU
    exact Nat.sub_eq_zero_of_le <| Nat.le_of_not_gt fun hxw =>
      hxU (hsmallU (Finset.mem_filter.mpr ⟨hxC, hxw⟩))
  have hAtCutoff : (∑ x ∈ U, (s - w x)) + ∑ x ∈ U, w x = r*s := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun x hx =>
      Nat.sub_add_cancel (Finset.mem_filter.mp (hUrows hx)).2).trans
      (by simp [hUr])
  have hBound : T + (∑ x ∈ C, (s - w x)) ≤ r*s := by
    rw [hDeficit]
    omega
  refine ⟨s, hsa, hBound, ?_⟩
  intro y
  change T + (s + w y - A.card)*(C.filter (G.Adj y)).card ≤ r*s
  have hLocal (x : V) (hxy : G.Adj y x) : w x + w y ≤ A.card := by
    have hDisj : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
      apply Finset.disjoint_left.mpr
      intro a hxa hya
      have hxa' := (Finset.mem_filter.mp hxa).2
      exact G.isIndepSet_neighborSet_of_triangleFree hTF y
        hxy (Finset.mem_filter.mp hya).2 hxa'.ne hxa'
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hSum : (s + w y - A.card)*(C.filter (G.Adj y)).card ≤ ∑ x ∈ C, (s - w x) := by
    calc
      _ = ∑ x ∈ C.filter (G.Adj y), (s + w y - A.card) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ C.filter (G.Adj y), (s - w x) := by
        apply Finset.sum_le_sum
        intro x hx
        have := hLocal x (Finset.mem_filter.mp hx).2
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact (Nat.add_le_add_left hSum T).trans hBound
