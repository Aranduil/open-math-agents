import OMAStatements.S_oeis_a283752_c2
import Mathlib

open OMA.S_oeis_a283752_c2

private def OctSym (S : ℤ → ℤ → Bool) : Prop :=
  (∀ x y : ℤ, S (-x) y = S x y) ∧ (∀ x y : ℤ, S x (-y) = S x y) ∧ (∀ x y : ℤ, S y x = S x y)

private lemma sym_abs {S : ℤ → ℤ → Bool} (hS : OctSym S) (x y : ℤ) :
    S x y = S (max |x| |y|) (min |x| |y|) := by
  have hx : S x y = S |x| y := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hS.1]
  have hy : S |x| y = S |x| |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hS.2.1]
  rw [hx, hy]
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h, min_eq_left h, hS.2.2]
  · rw [max_eq_left h, min_eq_right h]

private lemma step_sym {S : ℤ → ℤ → Bool} (hS : OctSym S) : OctSym (step S) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp only [step]
    have h1 : (-x - 1 : ℤ) = -(x + 1) := by ring
    have h2 : (-x + 1 : ℤ) = -(x - 1) := by ring
    rw [h1, h2, hS.1 x y, hS.1 (x + 1) y, hS.1 (x - 1) y, hS.1 x (y - 1), hS.1 x (y + 1)]
    congr 2; omega
  · simp only [step]
    have h1 : (-y - 1 : ℤ) = -(y + 1) := by ring
    have h2 : (-y + 1 : ℤ) = -(y - 1) := by ring
    rw [h1, h2, hS.2.1 x y, hS.2.1 (x - 1) y, hS.2.1 (x + 1) y, hS.2.1 x (y + 1), hS.2.1 x (y - 1)]
    congr 2; omega
  · simp only [step]
    rw [hS.2.2 y x, hS.2.2 (y - 1) x, hS.2.2 (y + 1) x, hS.2.2 y (x - 1), hS.2.2 y (x + 1)]
    congr 2; omega

private lemma state_sym (t : ℕ) : OctSym (state t) := by
  induction t with
  | zero =>
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp [state]
    · simp [state]
    · simp only [state, decide_eq_decide]; exact and_comm
  | succ t ih => exact step_sym ih

private def offsOct (t : ℕ) : List (ℤ × ℤ) :=
  match t with
  | 0 => []
  | 1 => []
  | 2 => [(1, 0)]
  | 3 => [(1, 0)]
  | 4 => [(1, 0), (3, 0)]
  | 5 => [(1, 0), (3, 0), (3, 1)]
  | 6 => [(1, 0), (3, 2), (4, 1), (5, 0)]
  | 7 => [(1, 0), (3, 2), (4, 0), (4, 1), (5, 0)]
  | 8 => [(1, 0), (3, 2), (7, 0)]
  | 9 => [(1, 0), (3, 2), (7, 0), (7, 1)]
  | _ => []

private def memo (t : ℕ) (x y : ℤ) : Bool :=
  let ax := |x|
  let ay := |y|
  let u := max ax ay
  let v := min ax ay
  decide (u + v ≤ (t : ℤ)) && !(offsOct t).contains (u, v)

private lemma memo_sym (t : ℕ) : OctSym (memo t) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp [memo]
  · simp [memo]
  · simp only [memo, max_comm, min_comm]

private lemma memo_outside (t : ℕ) (x y : ℤ) (h : (t : ℤ) < |x| + |y|) :
    memo t x y = false := by
  have h1 : ¬ (|x| + |y| ≤ (t : ℤ)) := by omega
  simp only [memo, max_add_min, decide_eq_false h1, Bool.false_and]

private lemma memo_step_check :
    ∀ t ∈ Finset.range 9,
      ∀ x ∈ Finset.Icc (0 : ℤ) 9,
        ∀ y ∈ Finset.Icc (0 : ℤ) x,
          step (memo t) x y = memo (t + 1) x y := by
  decide

private lemma state_eq_memo (t : ℕ) (ht : t ≤ 9) : ∀ x y : ℤ, state t x y = memo t x y := by
  induction t with
  | zero =>
    intro x y
    have hzero : (|x| + |y| ≤ 0) ↔ (x = 0 ∧ y = 0) := by
      have hax : 0 ≤ |x| := abs_nonneg x
      have hay : 0 ≤ |y| := abs_nonneg y
      constructor
      · intro h'
        exact ⟨abs_eq_zero.mp (by omega), abs_eq_zero.mp (by omega)⟩
      · intro ⟨hx0, hy0⟩
        simp [hx0, hy0]
    simp only [state, memo, offsOct, List.contains_nil, Bool.not_false, Bool.and_true,
      max_add_min, decide_eq_decide]
    exact hzero.symm
  | succ t ih =>
    intro x y
    have hs : step (state t) x y = step (memo t) x y := by
      simp only [step, ih (by omega)]
    change step (state t) x y = memo (t + 1) x y
    rw [hs]
    rw [sym_abs (step_sym (memo_sym t)) x y, sym_abs (memo_sym (t + 1)) x y]
    set u := max |x| |y|
    set v := min |x| |y|
    have hv0 : 0 ≤ v := le_min (abs_nonneg x) (abs_nonneg y)
    have hvu : v ≤ u := min_le_max
    by_cases hbd : (t + 1 : ℤ) < u + v
    · have hu0 : 0 ≤ u := le_trans hv0 hvu
      have h_u := abs_of_nonneg hu0
      have h_v := abs_of_nonneg hv0
      have h_um1 := le_abs_self (u - 1)
      have h_up1 := le_abs_self (u + 1)
      have h_vm1 := le_abs_self (v - 1)
      have h_vp1 := le_abs_self (v + 1)
      have h1 : (t : ℤ) < |u| + |v| := by omega
      have h2 : (t : ℤ) < |u - 1| + |v| := by omega
      have h3 : (t : ℤ) < |u + 1| + |v| := by omega
      have h4 : (t : ℤ) < |u| + |v - 1| := by omega
      have h5 : (t : ℤ) < |u| + |v + 1| := by omega
      have ho : memo (t + 1) u v = false := memo_outside (t + 1) u v (by omega)
      simp only [step, memo_outside t u v h1, memo_outside t (u - 1) v h2,
        memo_outside t (u + 1) v h3, memo_outside t u (v - 1) h4,
        memo_outside t u (v + 1) h5, ho]
      decide
    · have hu9 : u ≤ 9 := by omega
      have hu0 : 0 ≤ u := by omega
      exact memo_step_check t (Finset.mem_range.mpr (by omega))
        u (Finset.mem_Icc.mpr ⟨hu0, hu9⟩) v (Finset.mem_Icc.mpr ⟨hv0, hvu⟩)

private def StateInv (t : ℕ) (S : ℤ → ℤ → Bool) : Prop :=
  OctSym S ∧
  (∀ x y : ℤ, 0 ≤ y → y ≤ x → (t : ℤ) < x + y → S x y = false) ∧
  (∀ x y : ℤ, 0 ≤ y → y ≤ x → x + y = (t : ℤ) → S x y = true) ∧
  (S 0 0 = true ∧ S 1 0 = false) ∧
  (∀ x : ℤ, 2 ≤ x → x ≤ (t : ℤ) - 4 → S x 0 = true) ∧
  (S ((t : ℤ) - 3) 0 = decide (t % 4 ≠ 3)) ∧
  (S ((t : ℤ) - 2) 0 = decide (t % 2 = 0)) ∧
  (S ((t : ℤ) - 1) 0 = decide (t % 2 = 1)) ∧
  (∀ x : ℤ, 1 ≤ x → x ≤ (t : ℤ) - 4 → S x 1 = true) ∧
  (S ((t : ℤ) - 3) 1 = decide (t % 4 ≠ 3)) ∧
  (S ((t : ℤ) - 2) 1 = decide (t % 4 = 0 ∨ t % 4 = 3)) ∧
  (S ((t : ℤ) - 3) 2 = decide (t % 4 ≠ 2))

private lemma inv_9 : StateInv 9 (state 9) := by
  have heq : ∀ x y : ℤ, state 9 x y = memo 9 x y := state_eq_memo 9 (le_refl 9)
  refine ⟨state_sym 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hy hxy hgt
    rw [heq]
    exact memo_outside 9 x y (by rw [abs_of_nonneg (by omega), abs_of_nonneg hy]; exact hgt)
  · intro x y hy hxy hsum
    rw [heq]
    have hmem : x ∈ Finset.Icc (0 : ℤ) 9 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem2 : y ∈ Finset.Icc (0 : ℤ) 9 := Finset.mem_Icc.mpr ⟨hy, by omega⟩
    have h9 : ∀ a ∈ Finset.Icc (0 : ℤ) 9, ∀ b ∈ Finset.Icc (0 : ℤ) 9,
        a + b = 9 → b ≤ a → memo 9 a b = true := by decide
    exact h9 x hmem y hmem2 hsum hxy
  · constructor
    · rw [heq]; decide
    · rw [heq]; decide
  · intro x hx1 hx2
    rw [heq]
    have hmem : x ∈ Finset.Icc (2 : ℤ) 5 := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    revert x hmem
    decide
  · rw [heq]; decide
  · rw [heq]; decide
  · rw [heq]; decide
  · intro x hx1 hx2
    rw [heq]
    have hmem : x ∈ Finset.Icc (1 : ℤ) 5 := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    revert x hmem
    decide
  · rw [heq]; decide
  · rw [heq]; decide
  · rw [heq]; decide

private lemma step_one_with_two_nbrs {S : ℤ → ℤ → Bool} (_hS : OctSym S)
    (x y : ℤ) (hc : S x y = true)
    (hn1 : S (x - 1) y = true ∨ S (x + 1) y = true)
    (hn2 : S x (y - 1) = true ∧ S x (y + 1) = true) :
    step S x y = true := by
  simp only [step, hc, Bool.toNat_true]
  have ha : (S x (y - 1)).toNat = 1 := by simp [hn2.1]
  have hb : (S x (y + 1)).toNat = 1 := by simp [hn2.2]
  rw [ha, hb]
  rcases hn1 with h | h
  · have h' : (S (x - 1) y).toNat = 1 := by simp [h]
    rw [h']
    rcases S (x + 1) y <;> decide
  · have h' : (S (x + 1) y).toNat = 1 := by simp [h]
    rw [h']
    rcases S (x - 1) y <;> decide

private lemma step_one_with_two_nbrs' {S : ℤ → ℤ → Bool}
    (x y : ℤ) (hc : S x y = true)
    (h1 : S (x - 1) y = true) (h2 : S x (y - 1) = true) :
    step S x y = true := by
  simp only [step, hc, h1, h2, Bool.toNat_true]
  rcases S (x + 1) y <;> rcases S x (y + 1) <;> decide

private lemma inv_step {t : ℕ} (ht : 9 ≤ t) {S : ℤ → ℤ → Bool} (h : StateInv t S) :
    StateInv (t + 1) (step S) := by
  rcases h with ⟨hSym, hOut, hEdge, ⟨h00, h10⟩, hy0mid, hy0m3, hy0m2, hy0m1,
    hy1mid, hy1m3, hy1m2, hy2m3⟩
  have hOutAny : ∀ a b : ℤ, (t : ℤ) < |a| + |b| → S a b = false := by
    intro a b hab
    rw [sym_abs hSym a b]
    exact hOut _ _ (le_min (abs_nonneg a) (abs_nonneg b)) min_le_max (by
      have := max_add_min |a| |b|; omega)
  have hEdgeAny : ∀ a b : ℤ, |a| + |b| = (t : ℤ) → S a b = true := by
    intro a b hab
    rw [sym_abs hSym a b]
    exact hEdge _ _ (le_min (abs_nonneg a) (abs_nonneg b)) min_le_max (by
      have := max_add_min |a| |b|; omega)
  have hEdge0 : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = (t : ℤ) → S a b = true :=
    fun a b ha hb hab => hEdgeAny a b (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab)
  have hOut0 : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (t : ℤ) < a + b → S a b = false :=
    fun a b ha hb hab => hOutAny a b (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab)
  have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  refine ⟨step_sym hSym, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hy hxy hgt
    have hx_abs : |x| = x := abs_of_nonneg (by omega)
    have hy_abs : |y| = y := abs_of_nonneg hy
    have h_xm1 := le_abs_self (x - 1)
    have h_xp1 := le_abs_self (x + 1)
    have h_ym1 := le_abs_self (y - 1)
    have h_yp1 := le_abs_self (y + 1)
    have h1 : (t : ℤ) < |x| + |y| := by omega
    have h2 : (t : ℤ) < |x - 1| + |y| := by omega
    have h3 : (t : ℤ) < |x + 1| + |y| := by omega
    have h4 : (t : ℤ) < |x| + |y - 1| := by omega
    have h5 : (t : ℤ) < |x| + |y + 1| := by omega
    simp only [step, hOutAny _ _ h1, hOutAny _ _ h2, hOutAny _ _ h3,
      hOutAny _ _ h4, hOutAny _ _ h5]
    decide
  · intro x y hy hxy hsum
    have hx_abs : |x| = x := abs_of_nonneg (by omega)
    have hy_abs : |y| = y := abs_of_nonneg hy
    have h_xp1 := le_abs_self (x + 1)
    have h_yp1 := le_abs_self (y + 1)
    have hc : S x y = false := hOutAny x y (by omega)
    have hr : S (x + 1) y = false := hOutAny (x + 1) y (by omega)
    have hu : S x (y + 1) = false := hOutAny x (y + 1) (by omega)
    by_cases hy0 : y = 0
    · subst hy0
      have hx : x = t + 1 := by omega
      subst hx
      have hl : S (((t : ℤ) + 1) - 1) 0 = true := by
        simpa using hEdge0 t 0 (by omega) (by omega) (by omega)
      have hd : S ((t : ℤ) + 1) (0 - 1) = false := by
        rw [show (0 - 1 : ℤ) = -1 by norm_num, hSym.2.1]
        exact hOut0 ((t : ℤ) + 1) 1 (by omega) (by omega) (by omega)
      simp only [step, hc, hr, hu, hl, hd]
      decide
    · have hl : S (x - 1) y = true := hEdge0 (x - 1) y (by omega) hy (by omega)
      have hd : S x (y - 1) = true := hEdge0 x (y - 1) (by omega) (by omega) (by omega)
      simp only [step, hc, hr, hu, hl, hd]
      decide
  · constructor
    · have h01 : S 0 1 = false := by rw [hSym.2.2]; exact h10
      have hm10 : S (-1) 0 = false := by rw [hSym.1]; exact h10
      have h0m1 : S 0 (-1) = false := by rw [hSym.2.1]; exact h01
      simp only [step, h00, h10, hm10, h01, h0m1, zero_sub, zero_add]
      decide
    · have h20 : S 2 0 = true := hy0mid 2 (by omega) (by omega)
      have h11 : S 1 1 = true := hy1mid 1 (by omega) (by omega)
      have h1m1 : S 1 (-1) = true := by rw [hSym.2.1]; exact h11
      have hm1 : (1 - 1 : ℤ) = 0 := by norm_num
      have hp1 : (1 + 1 : ℤ) = 2 := by norm_num
      simp only [step, hm1, hp1, zero_sub, zero_add, h10, h00, h20, h11, h1m1]
      decide
  · intro x hx1 hx2
    by_cases hxm : x ≤ (t : ℤ) - 4
    · have hxc : S x 0 = true := hy0mid x hx1 hxm
      have hx1p : S x 1 = true := hy1mid x (by omega) hxm
      have hx1m : S x (-1) = true := by rw [hSym.2.1]; exact hx1p
      refine step_one_with_two_nbrs hSym x 0 hxc ?_ ⟨hx1m, hx1p⟩
      by_cases hx2' : x = 2
      · right; subst hx2'; exact hy0mid 3 (by omega) (by omega)
      · left; exact hy0mid (x - 1) (by omega) (by omega)
    · have hx : x = (t : ℤ) - 3 := by omega
      subst hx
      have hc : S ((t : ℤ) - 3) 0 = decide (t % 4 ≠ 3) := hy0m3
      have hl : S ((t : ℤ) - 3 - 1) 0 = true := by
        simpa [sub_sub] using hy0mid ((t : ℤ) - 4) (by omega) (by omega)
      have hr : S ((t : ℤ) - 3 + 1) 0 = decide (t % 2 = 0) := by
        simpa [show (t : ℤ) - 3 + 1 = (t : ℤ) - 2 by ring] using hy0m2
      have hu : S ((t : ℤ) - 3) 1 = decide (t % 4 ≠ 3) := hy1m3
      have hd : S ((t : ℤ) - 3) (-1) = decide (t % 4 ≠ 3) := by rw [hSym.2.1]; exact hu
      simp only [step, hc, hl, hr, hu, hd, zero_sub, zero_add]
      rcases ht4 with hm | hm | hm | hm <;>
        · simp [hm, show t % 2 = t % 4 % 2 from by omega]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 3 = (t : ℤ) - 2 := by omega
    rw [heq]
    have hc : S ((t : ℤ) - 2) 0 = decide (t % 2 = 0) := hy0m2
    have hl : S ((t : ℤ) - 2 - 1) 0 = decide (t % 4 ≠ 3) := by
      simpa [show (t : ℤ) - 2 - 1 = (t : ℤ) - 3 by ring] using hy0m3
    have hr : S ((t : ℤ) - 2 + 1) 0 = decide (t % 2 = 1) := by
      simpa [show (t : ℤ) - 2 + 1 = (t : ℤ) - 1 by ring] using hy0m1
    have hu : S ((t : ℤ) - 2) 1 = decide (t % 4 = 0 ∨ t % 4 = 3) := hy1m2
    have hd : S ((t : ℤ) - 2) (-1) = decide (t % 4 = 0 ∨ t % 4 = 3) := by
      rw [hSym.2.1]; exact hu
    simp only [step, hc, hl, hr, hu, hd, zero_sub, zero_add]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega,
          show t % 2 = t % 4 % 2 by omega]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 2 = (t : ℤ) - 1 := by omega
    rw [heq]
    have hc : S ((t : ℤ) - 1) 0 = decide (t % 2 = 1) := hy0m1
    have hl : S ((t : ℤ) - 1 - 1) 0 = decide (t % 2 = 0) := by
      simpa [show (t : ℤ) - 1 - 1 = (t : ℤ) - 2 by ring] using hy0m2
    have hr : S ((t : ℤ) - 1 + 1) 0 = true := by
      simpa [show (t : ℤ) - 1 + 1 = (t : ℤ) by ring] using hEdge0 t 0 (by omega) (by omega) (by omega)
    have hu : S ((t : ℤ) - 1) 1 = true := hEdge0 ((t : ℤ) - 1) 1 (by omega) (by omega) (by omega)
    have hd : S ((t : ℤ) - 1) (-1) = true := by rw [hSym.2.1]; exact hu
    simp only [step, hc, hl, hr, hu, hd, zero_sub, zero_add]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 2 = (t % 4 + 1) % 2 by omega,
          show t % 2 = t % 4 % 2 by omega]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
    rw [heq]
    have hc : S (t : ℤ) 0 = true := hEdge0 t 0 (by omega) (by omega) (by omega)
    have hl : S ((t : ℤ) - 1) 0 = decide (t % 2 = 1) := hy0m1
    have hr : S ((t : ℤ) + 1) 0 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have hu : S (t : ℤ) 1 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have hd : S (t : ℤ) (-1) = false := by rw [hSym.2.1]; exact hu
    simp only [step, hc, hl, hr, hu, hd, zero_sub, zero_add]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 2 = (t % 4 + 1) % 2 by omega,
          show t % 2 = t % 4 % 2 by omega]; decide
  · intro x hx1 hx2
    by_cases hxeq1 : x = 1
    · subst hxeq1
      have hc : S 1 1 = true := hy1mid 1 (by omega) (by omega)
      have hl : S 0 1 = false := by rw [hSym.2.2]; exact h10
      have hr : S 2 1 = true := hy1mid 2 (by omega) (by omega)
      have hd : S 1 0 = false := h10
      have hu : S 1 2 = true := by rw [hSym.2.2]; exact hy1mid 2 (by omega) (by omega)
      have hm1 : (1 - 1 : ℤ) = 0 := by norm_num
      have hp1 : (1 + 1 : ℤ) = 2 := by norm_num
      simp only [step, hm1, hp1, hc, hl, hr, hd, hu]
      decide
    · by_cases hxm : x ≤ (t : ℤ) - 4
      · have hc : S x 1 = true := hy1mid x hx1 hxm
        have hl : S (x - 1) 1 = true := hy1mid (x - 1) (by omega) (by omega)
        have hd : S x 0 = true := hy0mid x (by omega) hxm
        exact step_one_with_two_nbrs' x 1 hc hl hd
      · have hx : x = (t : ℤ) - 3 := by omega
        subst hx
        have hc : S ((t : ℤ) - 3) 1 = decide (t % 4 ≠ 3) := hy1m3
        have hl : S ((t : ℤ) - 3 - 1) 1 = true := by
          simpa [show (t : ℤ) - 3 - 1 = (t : ℤ) - 4 by ring] using
            hy1mid ((t : ℤ) - 4) (by omega) (by omega)
        have hr : S ((t : ℤ) - 3 + 1) 1 = decide (t % 4 = 0 ∨ t % 4 = 3) := by
          simpa [show (t : ℤ) - 3 + 1 = (t : ℤ) - 2 by ring] using hy1m2
        have hd : S ((t : ℤ) - 3) 0 = decide (t % 4 ≠ 3) := by
          simpa using hy0m3
        have hu : S ((t : ℤ) - 3) 2 = decide (t % 4 ≠ 2) := by
          simpa using hy2m3
        have h10' : (1 - 1 : ℤ) = 0 := by norm_num
        have h12' : (1 + 1 : ℤ) = 2 := by norm_num
        simp only [step, h10', h12', hc, hl, hr, hd, hu]
        rcases ht4 with hm | hm | hm | hm <;> · simp [hm]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 3 = (t : ℤ) - 2 := by omega
    rw [heq]
    have hc : S ((t : ℤ) - 2) 1 = decide (t % 4 = 0 ∨ t % 4 = 3) := hy1m2
    have hl : S ((t : ℤ) - 2 - 1) 1 = decide (t % 4 ≠ 3) := by
      simpa [show (t : ℤ) - 2 - 1 = (t : ℤ) - 3 by ring] using hy1m3
    have hr : S ((t : ℤ) - 2 + 1) 1 = true := by
      simpa [show (t : ℤ) - 2 + 1 = (t : ℤ) - 1 by ring] using
        hEdge0 ((t : ℤ) - 1) 1 (by omega) (by omega) (by omega)
    have hd : S ((t : ℤ) - 2) 0 = decide (t % 2 = 0) := by simpa using hy0m2
    have hu : S ((t : ℤ) - 2) 2 = true := by
      simpa using hEdge0 ((t : ℤ) - 2) 2 (by omega) (by omega) (by omega)
    have h10' : (1 - 1 : ℤ) = 0 := by norm_num
    have h12' : (1 + 1 : ℤ) = 2 := by norm_num
    simp only [step, h10', h12', hc, hl, hr, hd, hu]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega,
          show t % 2 = t % 4 % 2 by omega]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 2 = (t : ℤ) - 1 := by omega
    rw [heq]
    have hc : S ((t : ℤ) - 1) 1 = true := hEdge0 ((t : ℤ) - 1) 1 (by omega) (by omega) (by omega)
    have hl : S ((t : ℤ) - 1 - 1) 1 = decide (t % 4 = 0 ∨ t % 4 = 3) := by
      simpa [show (t : ℤ) - 1 - 1 = (t : ℤ) - 2 by ring] using hy1m2
    have hr : S ((t : ℤ) - 1 + 1) 1 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have hd : S ((t : ℤ) - 1) 0 = decide (t % 2 = 1) := by simpa using hy0m1
    have hu : S ((t : ℤ) - 1) 2 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have h10' : (1 - 1 : ℤ) = 0 := by norm_num
    have h12' : (1 + 1 : ℤ) = 2 := by norm_num
    simp only [step, h10', h12', hc, hl, hr, hd, hu]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega,
          show t % 2 = t % 4 % 2 by omega]; decide
  · have heq : ((t + 1 : ℕ) : ℤ) - 3 = (t : ℤ) - 2 := by omega
    rw [heq]
    have hc : S ((t : ℤ) - 2) 2 = true := hEdge0 ((t : ℤ) - 2) 2 (by omega) (by omega) (by omega)
    have hl : S ((t : ℤ) - 2 - 1) 2 = decide (t % 4 ≠ 2) := by
      simpa [show (t : ℤ) - 2 - 1 = (t : ℤ) - 3 by ring] using hy2m3
    have hr : S ((t : ℤ) - 2 + 1) 2 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have hd : S ((t : ℤ) - 2) 1 = decide (t % 4 = 0 ∨ t % 4 = 3) := by
      simpa using hy1m2
    have hu : S ((t : ℤ) - 2) 3 = false := hOut0 _ _ (by omega) (by omega) (by omega)
    have h21' : (2 - 1 : ℤ) = 1 := by norm_num
    have h23' : (2 + 1 : ℤ) = 3 := by norm_num
    simp only [step, h21', h23', hc, hl, hr, hd, hu]
    rcases ht4 with hm | hm | hm | hm <;>
      · simp [hm, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]; decide

private lemma inv_state (t : ℕ) (ht : 9 ≤ t) : StateInv t (state t) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
  subst hk
  clear ht
  induction k with
  | zero => exact inv_9
  | succ k ih =>
    rw [show (k + 1) + 9 = (k + 9) + 1 by omega]
    exact inv_step (by omega : 9 ≤ k + 9) ih

private lemma a_eq_sum_rev (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), (state n k 0).toNat * 2 ^ k := by
  rw [a]
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_range] at hi₁ hi₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hsym := (state_sym n).1 (n - i : ℕ) 0
    have hneg : -((n - i : ℕ) : ℤ) = (i : ℤ) - n := by omega
    rw [hneg] at hsym
    rw [hsym]

private lemma a_ge9_formula (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 1 + (∑ k ∈ Finset.Ico 2 (n - 3), (2 : ℤ) ^ k) +
      (if n % 4 = 3 then 0 else (2 : ℤ) ^ (n - 3)) +
      (if n % 2 = 0 then (2 : ℤ) ^ (n - 2) else 0) +
      (if n % 2 = 1 then (2 : ℤ) ^ (n - 1) else 0) +
      (2 : ℤ) ^ n := by
  have hinv := inv_state n hn
  rcases hinv with ⟨_, _, hEdge, ⟨h00, h10⟩, hy0mid, hy0m3, hy0m2, hy0m1, _, _, _, _⟩
  rw [a_eq_sum_rev]
  have hsplit : Finset.range (n + 1) =
      {0, 1} ∪ Finset.Ico 2 (n - 3) ∪ {n - 3, n - 2, n - 1, n} := by
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_range, Finset.mem_Ico]
    omega
  have hd1 : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (n - 3)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
    omega
  have hd2 : Disjoint ({0, 1} ∪ Finset.Ico 2 (n - 3)) ({n - 3, n - 2, n - 1, n} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
    omega
  have hsum : ∑ k ∈ Finset.range (n + 1), (state n k 0).toNat * 2 ^ k =
      (state n 0 0).toNat * 2 ^ 0 + (state n 1 0).toNat * 2 ^ 1 +
      (∑ k ∈ Finset.Ico 2 (n - 3), (state n k 0).toNat * 2 ^ k) +
      ((state n (n - 3 : ℕ) 0).toNat * 2 ^ (n - 3) +
       (state n (n - 2 : ℕ) 0).toNat * 2 ^ (n - 2) +
       (state n (n - 1 : ℕ) 0).toNat * 2 ^ (n - 1) +
       (state n (n : ℕ) 0).toNat * 2 ^ n) := by
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hs1 : ∑ k ∈ ({0, 1} : Finset ℕ), (state n k 0).toNat * 2 ^ k =
        (state n 0 0).toNat * 2 ^ 0 + (state n 1 0).toNat * 2 ^ 1 := by
      rw [Finset.sum_pair (by omega)]
      simp only [Nat.cast_zero, Nat.cast_one]
    have hs3 : ∑ k ∈ ({n - 3, n - 2, n - 1, n} : Finset ℕ), (state n k 0).toNat * 2 ^ k =
        (state n (n - 3 : ℕ) 0).toNat * 2 ^ (n - 3) +
        (state n (n - 2 : ℕ) 0).toNat * 2 ^ (n - 2) +
        (state n (n - 1 : ℕ) 0).toNat * 2 ^ (n - 1) +
        (state n (n : ℕ) 0).toNat * 2 ^ n := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_pair (by omega)]
      ring
    rw [hs1, hs3]
  have hmid : ∑ k ∈ Finset.Ico 2 (n - 3), (state n k 0).toNat * 2 ^ k =
      ∑ k ∈ Finset.Ico 2 (n - 3), 2 ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hsk : state n k 0 = true := hy0mid k (by omega) (by omega)
    simp [hsk]
  have hnn : state n n 0 = true := hEdge n 0 (by omega) (by omega) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  rw [hsum, hmid, h00, h10, hnn, hn3, hn2, hn1, hy0m3, hy0m2, hy0m1]
  simp only [Bool.toNat_true, Bool.toNat_false, pow_zero, pow_one, mul_one, zero_mul, add_zero,
    one_mul]
  push_cast
  have hif1 : ((decide (n % 4 ≠ 3)).toNat : ℤ) = if n % 4 = 3 then 0 else 1 := by
    by_cases h : n % 4 = 3 <;> simp [h]
  have hif2 : ((decide (n % 2 = 0)).toNat : ℤ) = if n % 2 = 0 then 1 else 0 := by
    by_cases h : n % 2 = 0 <;> simp [h]
  have hif3 : ((decide (n % 2 = 1)).toNat : ℤ) = if n % 2 = 1 then 1 else 0 := by
    by_cases h : n % 2 = 1 <;> simp [h]
  rw [hif1, hif2, hif3]
  split_ifs <;> ring

private lemma a_le8_vals :
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 13 ∧ a 4 = 21 ∧
    a 5 = 53 ∧ a 6 = 93 ∧ a 7 = 205 ∧ a 8 = 381 := by
  have h : ∀ n ≤ 8, a n = ∑ i ∈ Finset.range (n + 1), (memo n ((i : ℤ) - n) 0).toNat * 2 ^ (n - i) := by
    intro n hn
    rw [a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [state_eq_memo n (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [h _ (by omega)]; decide

private lemma a_diff_ge10 (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) - a (n - 1) =
      (2 : ℤ) ^ (n - 4) *
        (if n % 4 = 0 then 11
         else if n % 4 = 1 then 16
         else if n % 4 = 2 then 10
         else 14) := by
  rw [a_ge9_formula n (by omega), a_ge9_formula (n - 1) (by omega)]
  have hIco : ∑ k ∈ Finset.Ico 2 (n - 3), (2 : ℤ) ^ k =
      (∑ k ∈ Finset.Ico 2 (n - 4), (2 : ℤ) ^ k) + (2 : ℤ) ^ (n - 4) := by
    have hsplit : Finset.Ico 2 (n - 3) = Finset.Ico 2 (n - 4) ∪ {n - 4} := by
      ext k; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton]
  have hn13 : n - 1 - 3 = n - 4 := by omega
  have hn12 : n - 1 - 2 = n - 3 := by omega
  have hn11 : n - 1 - 1 = n - 2 := by omega
  have hp1 : (2 : ℤ) ^ (n - 3) = (2 : ℤ) ^ (n - 4) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hp2 : (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ (n - 4) * 4 := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]; norm_num
  have hp3 : (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ (n - 4) * 8 := by
    rw [show n - 1 = (n - 4) + 3 by omega, pow_add]; norm_num
  have hp4 : (2 : ℤ) ^ n = (2 : ℤ) ^ (n - 4) * 16 := by
    rw [show n = (n - 4) + 4 by omega, pow_add]; norm_num
  rw [hIco, hn13, hn12, hn11]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have hm14 : (n - 1) % 4 = 3 := by omega
    have hm02 : n % 2 = 0 := by omega
    have hm12 : (n - 1) % 2 = 1 := by omega
    simp only [h, hm14, hm02, hm12, hp1, hp2, hp3, hp4]
    norm_num; ring
  · have hm14 : (n - 1) % 4 = 0 := by omega
    have hm02 : n % 2 = 1 := by omega
    have hm12 : (n - 1) % 2 = 0 := by omega
    simp only [h, hm14, hm02, hm12, hp1, hp2, hp3, hp4]
    norm_num; ring
  · have hm14 : (n - 1) % 4 = 1 := by omega
    have hm02 : n % 2 = 0 := by omega
    have hm12 : (n - 1) % 2 = 1 := by omega
    simp only [h, hm14, hm02, hm12, hp1, hp2, hp3, hp4]
    norm_num; ring
  · have hm14 : (n - 1) % 4 = 2 := by omega
    have hm02 : n % 2 = 1 := by omega
    have hm12 : (n - 1) % 2 = 0 := by omega
    simp only [h, hm14, hm02, hm12, hp1, hp2, hp3, hp4]
    norm_num; ring

private lemma rec_holds (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 1) + 16 * a (n - 4) - 16 * a (n - 5) := by
  rcases a_le8_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  by_cases h14 : n ≤ 13
  · interval_cases n
    · rw [a_ge9_formula 9 (by omega), h8, h5, h4]
      norm_num [Finset.sum_Ico_succ_top]
    · rw [a_ge9_formula 10 (by omega), a_ge9_formula 9 (by omega), h6, h5]
      norm_num [Finset.sum_Ico_succ_top]
    · rw [a_ge9_formula 11 (by omega), a_ge9_formula 10 (by omega), h7, h6]
      norm_num [Finset.sum_Ico_succ_top]
    · rw [a_ge9_formula 12 (by omega), a_ge9_formula 11 (by omega), h8, h7]
      norm_num [Finset.sum_Ico_succ_top]
    · rw [a_ge9_formula 13 (by omega), a_ge9_formula 12 (by omega), a_ge9_formula 9 (by omega), h8]
      norm_num [Finset.sum_Ico_succ_top]
  · have hge14 : 14 ≤ n := by omega
    have h1 := a_diff_ge10 n (by omega)
    have h2 := a_diff_ge10 (n - 4) (by omega)
    have hm4 : (n - 4) % 4 = n % 4 := by omega
    have hn45 : n - 4 - 1 = n - 5 := by omega
    have hp : (2 : ℤ) ^ (n - 4) = 16 * (2 : ℤ) ^ (n - 4 - 4) := by
      rw [show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_add]
      congr 1; omega
    rw [hn45, hm4] at h2
    rw [hp] at h1
    linarith [h1, h2]

theorem OMA.solution : type_of% @OMA.S_oeis_a283752_c2.main := by
  refine ⟨?_, rec_holds⟩
  open PowerSeries in
  have hden : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : PowerSeries ℤ) =
      1 - X - 16 * X ^ 4 + 16 * X ^ 5 := by ring
  rw [hden]
  ext n
  have hmul : ∀ c : ℤ, ∀ k : ℕ,
      coeff n (PowerSeries.mk (fun m => (a m : ℤ)) * (C c * X ^ k)) =
        if k ≤ n then c * (a (n - k) : ℤ) else 0 := by
    intro c k
    rw [mul_comm, mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hnk : n = (n - k) + k := by omega
      conv_lhs => rw [hnk]
      rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    · rw [if_neg hkn, mul_eq_zero]
      right
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = n := by simpa using hx
      simp [PowerSeries.coeff_X_pow, show x.1 ≠ k by omega]
  have hlhs : coeff n (PowerSeries.mk (fun m => (a m : ℤ)) *
      (1 - X - 16 * X ^ 4 + 16 * X ^ 5)) =
      (a n : ℤ) - (if 1 ≤ n then (a (n - 1) : ℤ) else 0) -
      (if 4 ≤ n then 16 * (a (n - 4) : ℤ) else 0) +
      (if 5 ≤ n then 16 * (a (n - 5) : ℤ) else 0) := by
    have hsplit : (1 - X - 16 * X ^ 4 + 16 * X ^ 5 : PowerSeries ℤ) =
        C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-16) * X ^ 4 + C 16 * X ^ 5 := by
      simp [map_neg]; ring
    rw [hsplit, mul_add, mul_add, mul_add]
    simp only [map_add, hmul, Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul]
    split_ifs <;> ring
  rw [hlhs]
  have hrhs_eq : ((1 + 2 * X ^ 2) * (1 + 2 * X + 4 * X ^ 3 - 8 * X ^ 4 - 8 * X ^ 5 + 24 * X ^ 6) :
      PowerSeries ℤ) =
      C 1 + C 2 * X ^ 1 + C 2 * X ^ 2 + C 8 * X ^ 3 + C (-8) * X ^ 4 +
      C 0 * X ^ 5 + C 8 * X ^ 6 + C (-16) * X ^ 7 + C 48 * X ^ 8 := by
    simp [map_neg, map_zero]; ring
  rw [hrhs_eq]
  simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn9 : 9 ≤ n
  · have h1 : 1 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    simp only [h1, h4, h5, ↓reduceIte]
    have hr := rec_holds n (by omega)
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    have hn8 : n ≠ 8 := by omega
    simp [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]
    linarith
  · rcases a_le8_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
