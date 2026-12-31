import OMAStatements.S_oeis_a290191_c2

open OMA.S_oeis_a290191_c2

namespace OMA

private abbrev cross (x y : ℤ) : Prop := (x = 0 ∧ (y = -1 ∨ y = 1)) ∨
  (y = 0 ∧ (x = -1 ∨ x = 1))

private def outer (x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0) ∧ ¬ cross x y

private def pattern (p : Bool) (x y : ℤ) : Bool :=
  if x = 0 ∧ y = 0 then p else if cross x y then false else true

private theorem off (p : Bool) (x y : ℤ) (h : outer x y) :
    pattern p x y = true := by
  classical
  exact if_neg h.1 |>.trans (if_neg h.2)

private theorem neighbors (p : Bool) (x y : ℤ) (h : outer x y) :
    2 ≤ (pattern p (x - 1) y).toNat + (pattern p (x + 1) y).toNat +
      (pattern p x (y - 1)).toNat + (pattern p x (y + 1)).toNat := by
  by_cases hx : x = 0
  · subst x
    have hl : outer (-1) y := by simp [outer, cross] at h ⊢; tauto
    have hr : outer 1 y := by simp [outer, cross] at h ⊢; tauto
    simp only [zero_sub, zero_add, off p _ _ hl, off p _ _ hr, Bool.toNat_true]
    omega
  by_cases hy : y = 0
  · subst y
    have hd : outer x (-1) := by simp [outer, cross, hx]
    have hu : outer x 1 := by simp [outer, cross, hx]
    simp only [zero_sub, zero_add, off p _ _ hd, off p _ _ hu, Bool.toNat_true]
    omega
  have helper (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) : outer u v := by
    simp [outer, cross, hu, hv]
  by_cases hx' : x < 0 <;> by_cases hy' : y < 0
  · rw [off p _ _ (helper (x - 1) y (by omega) hy),
        off p _ _ (helper x (y - 1) hx (by omega))]
    simp only [Bool.toNat_true]; omega
  · rw [off p _ _ (helper (x - 1) y (by omega) hy),
        off p _ _ (helper x (y + 1) hx (by omega))]
    simp only [Bool.toNat_true]; omega
  · rw [off p _ _ (helper (x + 1) y (by omega) hy),
        off p _ _ (helper x (y - 1) hx (by omega))]
    simp only [Bool.toNat_true]; omega
  · rw [off p _ _ (helper (x + 1) y (by omega) hy),
        off p _ _ (helper x (y + 1) hx (by omega))]
    simp only [Bool.toNat_true]; omega

private theorem step_pattern (p : Bool) (x y : ℤ) :
    step (pattern p) x y = pattern (!p) x y := by
  classical
  by_cases hc : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hc
    cases p <;> decide
  by_cases ha : cross x y
  · rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> cases p <;> decide
  have hs := neighbors p x y ⟨hc, ha⟩
  unfold step
  rw [off p x y ⟨hc, ha⟩, off (!p) x y ⟨hc, ha⟩]
  generalize pattern p (x - 1) y = l at *
  generalize pattern p (x + 1) y = r at *
  generalize pattern p x (y - 1) = d at *
  generalize pattern p x (y + 1) = u at *
  cases l <;> cases r <;> cases d <;> cases u <;> first | decide | contradiction

private theorem first_stage (x y : ℤ) : state 1 x y = pattern false x y := by
  classical
  by_cases hc : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hc
    decide
  by_cases ha : cross x y
  · rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hl : ¬ (x - 1 = 0 ∧ y = 0) := by
    intro ⟨h, hy⟩
    exact ha (Or.inr ⟨hy, Or.inr (by omega)⟩)
  have hr : ¬ (x + 1 = 0 ∧ y = 0) := by
    intro ⟨h, hy⟩
    exact ha (Or.inr ⟨hy, Or.inl (by omega)⟩)
  have hd : ¬ (x = 0 ∧ y - 1 = 0) := by
    intro ⟨hx, h⟩
    exact ha (Or.inl ⟨hx, Or.inr (by omega)⟩)
  have hu : ¬ (x = 0 ∧ y + 1 = 0) := by
    intro ⟨hx, h⟩
    exact ha (Or.inl ⟨hx, Or.inl (by omega)⟩)
  rw [off false x y ⟨hc, ha⟩]
  simp [state, step, hc, hl, hr, hd, hu]

private theorem stages (n : ℕ) (hn : n ≠ 0) :
    state n = pattern (decide (n % 2 = 0)) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => funext x y; exact first_stage x y
    | succ n =>
      funext x y
      rw [state, ih (Nat.succ_ne_zero _), step_pattern]
      congr 1
      by_cases h : (n + 1) % 2 = 0
      · have h' : (n + 1 + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (n + 1 + 1) % 2 = 0 := by omega
        simp [h, h']

private def word (n : ℕ) : List ℕ := (1 - n % 2) :: List.replicate n 1

private theorem rep_sum (b n : ℕ) :
    b * Nat.ofDigits b (List.replicate n 1) = ∑ j ∈ Finset.range n, b ^ (j + 1) := by
  induction n with
  | zero => simp [Nat.ofDigits]
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Finset.sum_range_succ',
      Nat.mul_add, Nat.mul_one, ih, Finset.mul_sum]
    simp only [zero_add, pow_one]
    rw [Nat.add_comm b]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (pow_succ' b (j + 1)).symm

private theorem rep_two (n : ℕ) :
    Nat.ofDigits 2 (List.replicate n 1) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits, pow_succ, ← ih]
    omega

theorem solution_helper (n : ℕ) :
    ∃ m : ℕ, (m : ℚ) = (2 : ℚ) ^ ((n : ℤ) + 1) - 1 - ((n % 2 : ℕ) : ℚ) ∧
      a n = toBinaryDecimal m := by
  cases n with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ n =>
    let k := n + 1
    let m := Nat.ofDigits 2 (word k)
    refine ⟨m, ?_, ?_⟩
    · have h : m + 1 + k % 2 = 2 ^ (k + 1) := by
        have hr := rep_two k
        change Nat.ofDigits 2 (word k) + 1 + k % 2 = _
        rw [word, Nat.ofDigits_cons, pow_succ, ← hr]
        have := Nat.mod_lt k (by decide : 0 < 2)
        omega
      have hq := congrArg (fun x : ℕ => (x : ℚ)) h
      push_cast at hq
      rw [← Int.natCast_succ, zpow_natCast]
      exact eq_sub_of_add_eq (by linarith : (m : ℚ) + ↑(k % 2) = 2 ^ (k + 1) - 1)
    · have hd : Nat.digits 2 m = word k := by
        apply Nat.digits_ofDigits 2 (by decide)
        · intro d h
          simp [word] at h
          rcases h with rfl | rfl <;> omega
        · intro h
          change ((1 - k % 2) :: List.replicate (n + 1) 1).getLast h ≠ 0
          rw [List.getLast_cons (by simp), List.getLast_replicate_succ]
          decide
      rw [toBinaryDecimal, hd, word, Nat.ofDigits_cons, rep_sum]
      unfold a
      rw [Finset.sum_range_succ]
      have hs (i : ℕ) (hi : i ∈ Finset.range k) :
          (state k ((i : ℤ) - k) ((i : ℤ) - k)).toNat * 10 ^ (k - i) =
            10 ^ (k - i) := by
        have hne : (i : ℤ) - k ≠ 0 := by
          have := Finset.mem_range.mp hi
          omega
        rw [stages k (by omega), off _ _ _ (by simp [outer, cross, hne])]
        simp
      rw [Finset.sum_congr rfl hs, stages k (by omega)]
      simp only [Int.sub_self, Nat.sub_self, pow_zero, mul_one]
      have hc : (pattern (decide (k % 2 = 0)) 0 0).toNat = 1 - k % 2 := by
        classical
        by_cases h : k % 2 = 0
        · simp [pattern, h]
        · have h' : k % 2 = 1 := by omega
          simp [pattern, h']
      rw [hc, Nat.add_comm]
      congr 1
      rw [← Finset.sum_range_reflect (fun i : ℕ => 10 ^ (k - i)) k]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have := Finset.mem_range.mp hi
      omega

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a290191_c2.main :=
  OMA.solution_helper
