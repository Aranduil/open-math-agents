import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1

/-!
Simultaneous approximation of all entries of a nonnegative matrix.

Partition each fractional coordinate into L half-open intervals. Among
the multiples indexed by 0 through L^(n²), two occupy the same box.
Subtracting the integer parts in increasing
order of the multipliers gives nonnegative numerators.
-/

private noncomputable def cell {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) : Fin L :=
  ⟨⌊(x - ⌊x⌋₊) * (L : ℝ)⌋₊, by
    have h : 0 < (L : ℝ) := by exact_mod_cast hL
    apply (Nat.floor_lt (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) h.le)).mpr
    exact mul_lt_of_lt_one_left h (by linarith only [Nat.lt_floor_add_one x])⟩

private lemma same_cell {L : ℕ} {hL : 0 < L} {x y : ℝ} {hx : 0 ≤ x} {hy : 0 ≤ y}
    (he : cell hL hx = cell hL hy) :
    |(x - ⌊x⌋₊) - (y - ⌊y⌋₊)| < 1 / (L : ℝ) := by
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  let u := (x - ⌊x⌋₊) * (L : ℝ)
  let v := (y - ⌊y⌋₊) * (L : ℝ)
  have heq : ⌊u⌋₊ = ⌊v⌋₊ := congrArg Fin.val he
  have hu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) h.le)
  have hv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hy)) h.le)
  have hu' := Nat.lt_floor_add_one u
  have hv' := Nat.lt_floor_add_one v
  rw [heq] at hu hu'
  rw [lt_div_iff₀ h, ← abs_of_pos h, ← abs_mul, sub_mul]
  change |u - v| < 1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem OMA.solution : OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1.H1 := by
  intro n L hL x hx
  let N := L ^ (n * n)
  let box : Fin (N + 1) → Fin n × Fin n → Fin L :=
    fun k ij => cell hL (mul_nonneg (Nat.cast_nonneg k.val) (hx ij.1 ij.2))
  obtain ⟨a, b, hab, he⟩ : ∃ a b : Fin (N + 1), a < b ∧ box a = box b := by
    obtain ⟨u, v, hne, huv⟩ := Fintype.exists_ne_map_eq_of_card_lt box
      (by simp [N, Fintype.card_prod])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, huv⟩
    · exact ⟨v, u, h, huv.symm⟩
  have hab' : a.val < b.val := hab
  refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab',
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.isLt),
    fun i j => ⌊(b.val : ℝ) * x i j⌋₊ - ⌊(a.val : ℝ) * x i j⌋₊, ?_⟩
  intro i j
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab'.le) (hx i j)
  rw [Nat.cast_sub (Nat.floor_mono hle), Nat.cast_sub hab'.le]
  have h := same_cell (congrFun he (i, j))
  convert h using 2
  ring
