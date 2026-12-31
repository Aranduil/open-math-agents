import OMAReductions.R_oeis_a340224_R1

-- Credit: @para1lel


namespace TriDepth

open OMA.S_oeis_a340224 (a extend table)

def depth (i : ℕ) : ℕ := a (i + 1)

def tri (h : ℕ) : ℕ := h * (h - 1) / 2

def parent (i : ℕ) : ℕ := i - tri (depth i)

private theorem table_length (i : ℕ) : (table i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [table, extend, ih]

private theorem table_succ (i : ℕ) :
    table (i + 1) = table i ++
      [(table i).getD (i - tri ((table i).getLastD 0)) 0 + 1] := by
  change extend (table i) = _
  unfold extend
  rw [table_length]
  change table i ++ [(table i).getD (i + 1 - tri ((table i).getLastD 0) - 1) 0 + 1] = _
  rw [show i + 1 - tri ((table i).getLastD 0) - 1 = i - tri ((table i).getLastD 0) by omega]

private theorem table_getD_succ {j i : ℕ} (h : j ≤ i) :
    (table (i + 1)).getD j 0 = (table i).getD j 0 := by
  rw [table_succ, List.getD_append]
  rw [table_length]
  omega

private theorem depth_eq_getD (i : ℕ) : depth i = (table i).getD i 0 := by
  simpa [depth, a] using (table_getD_succ (Nat.le_refl i))

private theorem table_getD_depth {j i : ℕ} (h : j ≤ i) :
    (table i).getD j 0 = depth j := by
  induction i with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact (depth_eq_getD 0).symm
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst j
      exact (depth_eq_getD (i + 1)).symm
    · rw [table_getD_succ (by omega : j ≤ i)]
      exact ih (by omega)

private theorem table_getLastD_depth (i : ℕ) : (table i).getLastD 0 = depth i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [depth_eq_getD, table_succ, List.getLastD_concat, List.getD_append_right]
    · simp [table_length]
    · simp [table_length]

@[simp] theorem depth_zero : depth 0 = 0 := rfl

theorem parent_le (i : ℕ) : parent i ≤ i := Nat.sub_le _ _

theorem depth_succ (i : ℕ) : depth (i + 1) = depth (parent i) + 1 := by
  rw [← table_getLastD_depth (i + 1), table_succ, List.getLastD_concat,
    table_getLastD_depth]
  change (table i).getD (parent i) 0 + 1 = _
  rw [table_getD_depth (parent_le i)]

end TriDepth


namespace TriDepth

theorem tri_monotone : Monotone tri := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

/-- Every block of `(M + 1) * (tri M + 1) + 1` terms contains a depth greater than `M`. -/
theorem depth_gt_in_block (M s : ℕ) :
    ∃ i, s ≤ i ∧ i ≤ s + (M + 1) * (tri M + 1) ∧ M < depth i := by
  by_contra! h
  let B := tri M + 1
  let t := s + (M + 1) * B
  change ∀ i, s ≤ i → i ≤ t → depth i ≤ M at h
  -- Each parent step loses at most `B` indices while both terms are in the block.
  have lower (k : ℕ) : ∀ j, s + k * B ≤ j → j ≤ t → k ≤ depth j := by
    induction k with
    | zero =>
      intro j _ _
      exact Nat.zero_le _
    | succ k ih =>
      intro j hj ht
      have hB : 0 < B := Nat.succ_pos _
      rw [Nat.succ_mul] at hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have htri : tri (depth i) ≤ tri M := tri_monotone (h i (by omega) (by omega))
      have hp : s + k * B ≤ parent i := by
        dsimp [parent]
        have hBtri : tri M + 1 = B := rfl
        omega
      rw [depth_succ]
      exact Nat.succ_le_succ (ih _ hp (le_trans (parent_le i) (by omega)))
  have ht : M + 1 ≤ depth t := lower (M + 1) t le_rfl le_rfl
  have hs : s ≤ t := Nat.le_add_right _ _
  exact (Nat.not_succ_le_self M) (ht.trans (h t hs le_rfl))

/-- A consecutive stretch of terms of depth at most `M` has at most this many terms. -/
theorem block_length_le (M s L : ℕ)
    (h : ∀ i, s ≤ i → i < s + L → depth i ≤ M) :
    L ≤ (M + 1) * (tri M + 1) := by
  obtain ⟨i, hsi, hi, hd⟩ := depth_gt_in_block M s
  by_contra! hL
  exact (not_lt_of_ge (h i hsi (by omega))) hd

theorem exists_depth_gt (M s : ℕ) : ∃ i, s ≤ i ∧ M < depth i := by
  obtain ⟨i, hsi, _, hd⟩ := depth_gt_in_block M s
  exact ⟨i, hsi, hd⟩

theorem depth_frequently_gt (M : ℕ) : ∃ᶠ i in Filter.atTop, M < depth i :=
  Filter.frequently_atTop.2 (exists_depth_gt M)

end TriDepth

theorem OMA.solution : OMA.R_oeis_a340224_R1.H1 := by
  exact ⟨TriDepth.depth_zero,TriDepth.depth_succ,TriDepth.depth_gt_in_block⟩
