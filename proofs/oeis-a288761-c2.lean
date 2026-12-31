import OMAStatements.S_oeis_a288761_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_oeis_a288761_c2
open PowerSeries

namespace OMA.P_oeis_a288761_c2

private def IsSymm (f : ℤ → ℤ → Bool) : Prop :=
  (∀ x y, f (-x) y = f x y) ∧ (∀ x y, f x (-y) = f x y) ∧ (∀ x y, f y x = f x y)

private lemma eq_of_symm {f g : ℤ → ℤ → Bool} (hf : IsSymm f) (hg : IsSymm g)
    (h : ∀ x y : ℤ, 0 ≤ y → y ≤ x → f x y = g x y) : ∀ x y : ℤ, f x y = g x y := by
  have hnn : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → f x y = g x y := by
    intro x y hx hy
    rcases le_total y x with hle | hle
    · exact h x y hy hle
    · rw [← hf.2.2 x y, ← hg.2.2 x y]
      exact h y x hx hle
  intro x y
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact hnn x y hx hy
  · rw [← hf.2.1 x y, ← hg.2.1 x y]
    exact hnn x (-y) hx (by omega)
  · rw [← hf.1 x y, ← hg.1 x y]
    exact hnn (-x) y (by omega) hy
  · rw [← hf.1 x y, ← hg.1 x y, ← hf.2.1 (-x) y, ← hg.2.1 (-x) y]
    exact hnn (-x) (-y) (by omega) (by omega)

private lemma step_symm {f : ℤ → ℤ → Bool} (hf : IsSymm f) : IsSymm (step f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold step
    have h1 : f (-x) y = f x y := hf.1 x y
    have h2 : f (-x - 1) y = f (x + 1) y := by
      have : -x - 1 = -(x + 1) := by ring
      rw [this, hf.1]
    have h3 : f (-x + 1) y = f (x - 1) y := by
      have : -x + 1 = -(x - 1) := by ring
      rw [this, hf.1]
    have h4 : f (-x) (y - 1) = f x (y - 1) := hf.1 x (y - 1)
    have h5 : f (-x) (y + 1) = f x (y + 1) := hf.1 x (y + 1)
    rw [h1, h2, h3, h4, h5]
    congr 2
    omega
  · intro x y
    unfold step
    have h1 : f x (-y) = f x y := hf.2.1 x y
    have h2 : f (x - 1) (-y) = f (x - 1) y := hf.2.1 (x - 1) y
    have h3 : f (x + 1) (-y) = f (x + 1) y := hf.2.1 (x + 1) y
    have h4 : f x (-y - 1) = f x (y + 1) := by
      have : -y - 1 = -(y + 1) := by ring
      rw [this, hf.2.1]
    have h5 : f x (-y + 1) = f x (y - 1) := by
      have : -y + 1 = -(y - 1) := by ring
      rw [this, hf.2.1]
    rw [h1, h2, h3, h4, h5]
    congr 2
    omega
  · intro x y
    unfold step
    rw [hf.2.2 x y, hf.2.2 x (y - 1), hf.2.2 x (y + 1), hf.2.2 (x - 1) y, hf.2.2 (x + 1) y]
    congr 2
    omega

private lemma step_eq (s : ℤ → ℤ → Bool) (x y : ℤ) :
    step s x y =
      if s x y = false then true
      else
        let nb := (s (x - 1) y).toNat + (s (x + 1) y).toNat +
                  (s x (y - 1)).toNat + (s x (y + 1)).toNat
        decide (nb = 2 ∨ nb = 3) := by
  unfold step
  cases s x y <;> cases s (x - 1) y <;> cases s (x + 1) y <;>
    cases s x (y - 1) <;> cases s x (y + 1) <;> rfl

private def fEven (k : ℕ) (x y : ℤ) : Bool :=
  decide ((x.natAbs = 0 ∧ y.natAbs ≤ k) ∨ (y.natAbs = 0 ∧ x.natAbs ≤ k) ∨
    (x.natAbs = 1 ∧ y.natAbs + 1 ≤ k) ∨ (y.natAbs = 1 ∧ x.natAbs + 1 ≤ k))

private def fOdd (k : ℕ) (x y : ℤ) : Bool :=
  decide (¬ ((x.natAbs = 0 ∧ y.natAbs ≤ k) ∨ (y.natAbs = 0 ∧ x.natAbs ≤ k) ∨
    (x.natAbs ≤ 1 ∧ y.natAbs ≤ 1)))

private def f1 (x y : ℤ) : Bool :=
  decide (¬ (x.natAbs = 0 ∧ y.natAbs = 0))

private def f3 (x y : ℤ) : Bool :=
  decide (¬ (x.natAbs + y.natAbs ≤ 1))

private def f5 (x y : ℤ) : Bool :=
  decide (¬ ((x.natAbs = 0 ∧ y.natAbs ≤ 2) ∨ (y.natAbs = 0 ∧ x.natAbs ≤ 2)))

private lemma fEven_symm (k : ℕ) : IsSymm (fEven k) := by
  refine ⟨fun x y => by simp only [fEven, Int.natAbs_neg],
    fun x y => by simp only [fEven, Int.natAbs_neg],
    fun x y => by simp only [fEven, decide_eq_decide]; tauto⟩

private lemma fOdd_symm (k : ℕ) : IsSymm (fOdd k) := by
  refine ⟨fun x y => by simp only [fOdd, Int.natAbs_neg],
    fun x y => by simp only [fOdd, Int.natAbs_neg],
    fun x y => by simp only [fOdd, decide_eq_decide]; tauto⟩

private lemma f1_symm : IsSymm f1 := by
  refine ⟨fun x y => by simp only [f1, Int.natAbs_neg],
    fun x y => by simp only [f1, Int.natAbs_neg],
    fun x y => by simp only [f1, decide_eq_decide]; tauto⟩

private lemma f3_symm : IsSymm f3 := by
  refine ⟨fun x y => by simp only [f3, Int.natAbs_neg],
    fun x y => by simp only [f3, Int.natAbs_neg],
    fun x y => by simp only [f3, decide_eq_decide]; omega⟩

private lemma f5_symm : IsSymm f5 := by
  refine ⟨fun x y => by simp only [f5, Int.natAbs_neg],
    fun x y => by simp only [f5, Int.natAbs_neg],
    fun x y => by simp only [f5, decide_eq_decide]; tauto⟩

private lemma state_0 : state 0 = fEven 0 := by
  funext x y
  simp [state, fEven]
  omega

private lemma step_fEven_0 : step (fEven 0) = f1 := by
  funext x y
  refine eq_of_symm (step_symm (fEven_symm 0)) f1_symm (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩
    decide
  · have hc : fEven 0 x y = false := by simp [fEven]; omega
    have hr : f1 x y = true := by simp [f1]; omega
    simp [hc, hr]

private lemma step_f1 : step f1 = fEven 1 := by
  funext x y
  refine eq_of_symm (step_symm f1_symm) (fEven_symm 1) (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hx : x ≤ 2
  · have hx0 : 0 ≤ x := by omega
    interval_cases x <;> interval_cases y <;> decide
  · have hc : f1 x y = true := by simp [f1]; omega
    have h1 : f1 (x - 1) y = true := by simp [f1]; omega
    have h2 : f1 (x + 1) y = true := by simp [f1]; omega
    have h3 : f1 x (y - 1) = true := by simp [f1]; omega
    have h4 : f1 x (y + 1) = true := by simp [f1]; omega
    have hr : fEven 1 x y = false := by simp [fEven]; omega
    simp [hc, h1, h2, h3, h4, hr]

private lemma step_fEven_1 : step (fEven 1) = f3 := by
  funext x y
  refine eq_of_symm (step_symm (fEven_symm 1)) f3_symm (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hx : x ≤ 2
  · have hx0 : 0 ≤ x := by omega
    interval_cases x <;> interval_cases y <;> decide
  · have hc : fEven 1 x y = false := by simp [fEven]; omega
    have hr : f3 x y = true := by simp [f3]; omega
    simp [hc, hr]

private lemma step_f3 : step f3 = fEven 2 := by
  funext x y
  refine eq_of_symm (step_symm f3_symm) (fEven_symm 2) (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hx : x ≤ 3
  · have hx0 : 0 ≤ x := by omega
    interval_cases x <;> interval_cases y <;> decide
  · have hc : f3 x y = true := by simp [f3]; omega
    have h1 : f3 (x - 1) y = true := by simp [f3]; omega
    have h2 : f3 (x + 1) y = true := by simp [f3]; omega
    have h3 : f3 x (y - 1) = true := by simp [f3]; omega
    have h4 : f3 x (y + 1) = true := by simp [f3]; omega
    have hr : fEven 2 x y = false := by simp [fEven]; omega
    simp [hc, h1, h2, h3, h4, hr]

private lemma step_fEven_2 : step (fEven 2) = f5 := by
  funext x y
  refine eq_of_symm (step_symm (fEven_symm 2)) f5_symm (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hx : x ≤ 3
  · have hx0 : 0 ≤ x := by omega
    interval_cases x <;> interval_cases y <;> decide
  · have hc : fEven 2 x y = false := by simp [fEven]; omega
    have hr : f5 x y = true := by simp [f5]; omega
    simp [hc, hr]

private lemma step_f5 : step f5 = fEven 3 := by
  funext x y
  refine eq_of_symm (step_symm f5_symm) (fEven_symm 3) (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hx : x ≤ 4
  · have hx0 : 0 ≤ x := by omega
    interval_cases x <;> interval_cases y <;> decide
  · have hc : f5 x y = true := by simp [f5]; omega
    have h1 : f5 (x - 1) y = true := by simp [f5]; omega
    have h2 : f5 (x + 1) y = true := by simp [f5]; omega
    have h3 : f5 x (y - 1) = true := by simp [f5]; omega
    have h4 : f5 x (y + 1) = true := by simp [f5]; omega
    have hr : fEven 3 x y = false := by simp [fEven]; omega
    simp [hc, h1, h2, h3, h4, hr]

private lemma step_fEven {k : ℕ} (hk : 3 ≤ k) : step (fEven k) = fOdd k := by
  funext x y
  refine eq_of_symm (step_symm (fEven_symm k)) (fOdd_symm k) (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hx0 : x = 0
    · subst hx0
      have hc : fEven k 0 0 = true := by simp [fEven]
      have h1 : fEven k (-1) 0 = true := by simp [fEven]; omega
      have h2 : fEven k 1 0 = true := by simp [fEven]; omega
      have h3 : fEven k 0 (-1) = true := by simp [fEven]; omega
      have h4 : fEven k 0 1 = true := by simp [fEven]; omega
      have hr : fOdd k 0 0 = false := by simp [fOdd]
      simp [hc, h1, h2, h3, h4, hr]
    · by_cases hxk1 : x + 1 ≤ k
      · have hc : fEven k x 0 = true := by simp [fEven]; omega
        have h1 : fEven k (x - 1) 0 = true := by simp [fEven]; omega
        have h2 : fEven k (x + 1) 0 = true := by simp [fEven]; omega
        have h3 : fEven k x (-1) = true := by simp [fEven]; omega
        have h4 : fEven k x 1 = true := by simp [fEven]; omega
        have hr : fOdd k x 0 = false := by simp [fOdd]; omega
        simp [hc, h1, h2, h3, h4, hr]
      · by_cases hxk : x = k
        · subst hxk
          have hc : fEven k k 0 = true := by simp [fEven]
          have h1 : fEven k ((k : ℤ) - 1) 0 = true := by simp [fEven]; omega
          have h2 : fEven k ((k : ℤ) + 1) 0 = false := by simp [fEven]; omega
          have h3 : fEven k k (-1) = false := by simp [fEven]; omega
          have h4 : fEven k k 1 = false := by simp [fEven]; omega
          have hr : fOdd k k 0 = false := by simp [fOdd]
          simp [hc, h1, h2, h3, h4, hr]
        · have hc : fEven k x 0 = false := by simp [fEven]; omega
          have hr : fOdd k x 0 = true := by simp [fOdd]; omega
          simp [hc, hr]
  · by_cases hy1 : y = 1
    · subst hy1
      by_cases hx1 : x = 1
      · subst hx1
        have hc : fEven k 1 1 = true := by simp [fEven]; omega
        have h1 : fEven k 0 1 = true := by simp [fEven]; omega
        have h2 : fEven k 2 1 = true := by simp [fEven]; omega
        have h3 : fEven k 1 0 = true := by simp [fEven]; omega
        have h4 : fEven k 1 2 = true := by simp [fEven]; omega
        have hr : fOdd k 1 1 = false := by simp [fOdd]
        simp [hc, h1, h2, h3, h4, hr]
      · by_cases hxk2 : x + 2 ≤ k
        · have hc : fEven k x 1 = true := by simp [fEven]; omega
          have h1 : fEven k (x - 1) 1 = true := by simp [fEven]; omega
          have h2 : fEven k (x + 1) 1 = true := by simp [fEven]; omega
          have h3 : fEven k x 0 = true := by simp [fEven]; omega
          have h4 : fEven k x 2 = false := by simp [fEven]; omega
          have hr : fOdd k x 1 = true := by simp [fOdd]; omega
          simp [hc, h1, h2, h3, h4, hr]
        · by_cases hxk1 : x + 1 = k
          · have hc : fEven k x 1 = true := by simp [fEven]; omega
            have h1 : fEven k (x - 1) 1 = true := by simp [fEven]; omega
            have h2 : fEven k (x + 1) 1 = false := by simp [fEven]; omega
            have h3 : fEven k x 0 = true := by simp [fEven]; omega
            have h4 : fEven k x 2 = false := by simp [fEven]; omega
            have hr : fOdd k x 1 = true := by simp [fOdd]; omega
            simp [hc, h1, h2, h3, h4, hr]
          · have hc : fEven k x 1 = false := by simp [fEven]; omega
            have hr : fOdd k x 1 = true := by simp [fOdd]; omega
            simp [hc, hr]
    · have hc : fEven k x y = false := by simp [fEven]; omega
      have hr : fOdd k x y = true := by simp [fOdd]; omega
      simp [hc, hr]

private lemma step_fOdd {k : ℕ} (hk : 3 ≤ k) : step (fOdd k) = fEven (k + 1) := by
  funext x y
  refine eq_of_symm (step_symm (fOdd_symm k)) (fEven_symm (k + 1)) (fun x y hy hle => ?_) x y
  rw [step_eq]
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hxk : x ≤ k
    · have hc : fOdd k x 0 = false := by simp [fOdd]; omega
      have hr : fEven (k + 1) x 0 = true := by simp [fEven]; omega
      simp [hc, hr]
    · by_cases hxk1 : x = (k : ℤ) + 1
      · subst hxk1
        have hc : fOdd k ((k : ℤ) + 1) 0 = true := by simp [fOdd]; omega
        have h1 : fOdd k k 0 = false := by simp [fOdd]
        have h3 : fOdd k ((k : ℤ) + 1) (-1) = true := by simp [fOdd]; omega
        have h4 : fOdd k ((k : ℤ) + 1) 1 = true := by simp [fOdd]; omega
        have hr : fEven (k + 1) ((k : ℤ) + 1) 0 = true := by simp [fEven]; omega
        simp [hc, h1, h3, h4, hr]
      · have hc : fOdd k x 0 = true := by simp [fOdd]; omega
        have h1 : fOdd k (x - 1) 0 = true := by simp [fOdd]; omega
        have h2 : fOdd k (x + 1) 0 = true := by simp [fOdd]; omega
        have h3 : fOdd k x (-1) = true := by simp [fOdd]; omega
        have h4 : fOdd k x 1 = true := by simp [fOdd]; omega
        have hr : fEven (k + 1) x 0 = false := by simp [fEven]; omega
        simp [hc, h1, h2, h3, h4, hr]
  · by_cases hy1 : y = 1
    · subst hy1
      by_cases hx1 : x = 1
      · subst hx1
        have hc : fOdd k 1 1 = false := by simp [fOdd]
        have hr : fEven (k + 1) 1 1 = true := by simp [fEven]; omega
        simp [hc, hr]
      · by_cases hx2 : x = 2
        · subst hx2
          have hc : fOdd k 2 1 = true := by simp [fOdd]
          have h1 : fOdd k 1 1 = false := by simp [fOdd]
          have h2 : fOdd k 3 1 = true := by simp [fOdd]
          have h3 : fOdd k 2 0 = false := by simp [fOdd]; omega
          have h4 : fOdd k 2 2 = true := by simp [fOdd]
          have hr : fEven (k + 1) 2 1 = true := by simp [fEven]; omega
          simp [hc, h1, h2, h3, h4, hr]
        · by_cases hxk : x ≤ k
          · have hc : fOdd k x 1 = true := by simp [fOdd]; omega
            have h1 : fOdd k (x - 1) 1 = true := by simp [fOdd]; omega
            have h2 : fOdd k (x + 1) 1 = true := by simp [fOdd]; omega
            have h3 : fOdd k x 0 = false := by simp [fOdd]; omega
            have h4 : fOdd k x 2 = true := by simp [fOdd]; omega
            have hr : fEven (k + 1) x 1 = true := by simp [fEven]; omega
            simp [hc, h1, h2, h3, h4, hr]
          · have hc : fOdd k x 1 = true := by simp [fOdd]; omega
            have h1 : fOdd k (x - 1) 1 = true := by simp [fOdd]; omega
            have h2 : fOdd k (x + 1) 1 = true := by simp [fOdd]; omega
            have h3 : fOdd k x 0 = true := by simp [fOdd]; omega
            have h4 : fOdd k x 2 = true := by simp [fOdd]; omega
            have hr : fEven (k + 1) x 1 = false := by simp [fEven]; omega
            simp [hc, h1, h2, h3, h4, hr]
    · have hc : fOdd k x y = true := by simp [fOdd]; omega
      have h1 : fOdd k (x - 1) y = true := by simp [fOdd]; omega
      have h2 : fOdd k (x + 1) y = true := by simp [fOdd]; omega
      have h3 : fOdd k x (y - 1) = true := by simp [fOdd]; omega
      have h4 : fOdd k x (y + 1) = true := by simp [fOdd]; omega
      have hr : fEven (k + 1) x y = false := by simp [fEven]; omega
      simp [hc, h1, h2, h3, h4, hr]

private lemma state_1 : state 1 = f1 := by
  rw [state, state_0, step_fEven_0]

private lemma state_2 : state 2 = fEven 1 := by
  rw [state, state_1, step_f1]

private lemma state_3 : state 3 = f3 := by
  rw [state, state_2, step_fEven_1]

private lemma state_4 : state 4 = fEven 2 := by
  rw [state, state_3, step_f3]

private lemma state_5 : state 5 = f5 := by
  rw [state, state_4, step_fEven_2]

private lemma state_6 : state 6 = fEven 3 := by
  rw [state, state_5, step_f5]

private lemma state_even_odd (k : ℕ) (hk : 3 ≤ k) :
    state (2 * k) = fEven k ∧ state (2 * k + 1) = fOdd k := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨state_6, ?_⟩
    rw [show 2 * 3 + 1 = 6 + 1 from rfl, state, state_6, step_fEven (by omega)]
  | succ m hm ih =>
    have he : state (2 * (m + 1)) = fEven (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 from by omega, state, ih.2, step_fOdd hm]
    refine ⟨he, ?_⟩
    rw [state, he, step_fEven (by omega)]

private lemma a_even_formula {n : ℕ} (hn : 5 < n) (he : n % 2 = 0) :
    a n = 11 * 10 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have hk : 3 ≤ k := by omega
  have hst : state (2 * k) = fEven k := (state_even_odd k hk).1
  unfold a
  rw [hst]
  have hdiag : ∀ i : ℕ, (fEven k (i : ℤ) (i : ℤ)).toNat = if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i
    split_ifs with h <;> (simp [fEven]; omega)
  simp_rw [hdiag]
  have hsplit : 2 * k + 1 = (2 * k - 1) + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∑ x ∈ Finset.range (2 * k - 1),
      (if x + 1 + 1 = 0 ∨ x + 1 + 1 = 1 then 1 else 0) * 10 ^ (2 * k - (x + 1 + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp
  rw [hzero]
  have hpow : 10 ^ (2 * k) = 10 * 10 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 from by omega, pow_succ']
  simp [hpow]
  ring

private lemma geom_sum_ten (m : ℕ) :
    9 * (∑ j ∈ Finset.range m, 10 ^ (m - 1 - j)) + 1 = 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsub : m + 1 - 1 - m = 0 := by omega
    rw [hsub, pow_zero]
    have hshift : ∑ j ∈ Finset.range m, 10 ^ (m + 1 - 1 - j) =
        10 * ∑ j ∈ Finset.range m, 10 ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m + 1 - 1 - j = (m - 1 - j) + 1 from by omega, pow_succ']
    rw [hshift, pow_succ']
    omega

private lemma a_odd_mul_90 {n : ℕ} (hn : 5 < n) (ho : n % 2 = 1) :
    90 * (a n : ℤ) = (10 : ℤ) ^ n - 10 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hk : 3 ≤ k := by omega
  have hst : state (2 * k + 1) = fOdd k := (state_even_odd k hk).2
  unfold a
  rw [hst]
  have hdiag : ∀ i : ℕ, (fOdd k (i : ℤ) (i : ℤ)).toNat = if 2 ≤ i then 1 else 0 := by
    intro i
    split_ifs with h <;> (simp [fOdd]; omega)
  simp_rw [hdiag]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ¬ (2 ≤ 1) by omega, show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
  have hsimp : ∑ j ∈ Finset.range (2 * k),
      (if 2 ≤ j + 1 + 1 then 1 else 0) * 10 ^ (2 * k + 1 - (j + 1 + 1)) =
      ∑ j ∈ Finset.range (2 * k), 10 ^ (2 * k - 1 - j) := by
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 2 ≤ j + 1 + 1 := by omega
    have h2 : 2 * k + 1 - (j + 1 + 1) = 2 * k - 1 - j := by omega
    simp [h1, h2]
  rw [hsimp]
  have hnat := geom_sum_ten (2 * k)
  have hz : 9 * (∑ j ∈ Finset.range (2 * k), 10 ^ (2 * k - 1 - j) : ℤ) + 1 = (10 : ℤ) ^ (2 * k) := by
    exact_mod_cast hnat
  push_cast at hz ⊢
  rw [pow_succ']
  linarith

private lemma a_odd_formula {n : ℕ} (hn : 5 < n) (ho : n % 2 = 1) :
    (a n : ℤ) = ((10 : ℤ) ^ n - 10) / 90 := by
  rw [← a_odd_mul_90 hn ho, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma a_rec {n : ℕ} (hn : 9 < n) :
    (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : a (2 * m) = 11 * 10 ^ (2 * m - 1) := a_even_formula (by omega) (by omega)
    have h2 : a (2 * m - 2) = 11 * 10 ^ (2 * m - 3) := a_even_formula (by omega) (by omega)
    have h3 : a (2 * m - 4) = 11 * 10 ^ (2 * m - 5) := a_even_formula (by omega) (by omega)
    rw [h1, h2, h3]
    push_cast
    have hp1 : (10 : ℤ) ^ (2 * m - 1) = 10000 * (10 : ℤ) ^ (2 * m - 5) := by
      rw [show 2 * m - 1 = (2 * m - 5) + 4 from by omega, pow_add]; ring
    have hp2 : (10 : ℤ) ^ (2 * m - 3) = 100 * (10 : ℤ) ^ (2 * m - 5) := by
      rw [show 2 * m - 3 = (2 * m - 5) + 2 from by omega, pow_add]; ring
    rw [hp1, hp2]
    ring
  · have h1 : 90 * (a (2 * m + 1) : ℤ) = (10 : ℤ) ^ (2 * m + 1) - 10 :=
      a_odd_mul_90 (by omega) (by omega)
    have h2 : 90 * (a (2 * m + 1 - 2) : ℤ) = (10 : ℤ) ^ (2 * m + 1 - 2) - 10 :=
      a_odd_mul_90 (by omega) (by omega)
    have h3 : 90 * (a (2 * m + 1 - 4) : ℤ) = (10 : ℤ) ^ (2 * m + 1 - 4) - 10 :=
      a_odd_mul_90 (by omega) (by omega)
    have hp1 : (10 : ℤ) ^ (2 * m + 1) = 10000 * (10 : ℤ) ^ (2 * m + 1 - 4) := by
      conv_lhs => rw [show 2 * m + 1 = (2 * m + 1 - 4) + 4 from by omega, pow_add]
      ring
    have hp2 : (10 : ℤ) ^ (2 * m + 1 - 2) = 100 * (10 : ℤ) ^ (2 * m + 1 - 4) := by
      conv_lhs => rw [show 2 * m + 1 - 2 = (2 * m + 1 - 4) + 2 from by omega, pow_add]
      ring
    linarith

private lemma a_0 : a 0 = 1 := by
  simp [a, state_0, fEven]

private lemma a_1 : a 1 = 1 := by
  simp [a, state_1, f1, Finset.sum_range_succ]

private lemma a_2 : a 2 = 100 := by
  simp [a, state_2, fEven, Finset.sum_range_succ]

private lemma a_3 : a 3 = 111 := by
  simp [a, state_3, f3, Finset.sum_range_succ]

private lemma a_4 : a 4 = 11000 := by
  simp [a, state_4, fEven, Finset.sum_range_succ]

private lemma a_5 : a 5 = 11111 := by
  simp [a, state_5, f5, Finset.sum_range_succ]

private lemma a_6 : a 6 = 1100000 := by
  rw [a_even_formula (by omega) (by omega)]
  norm_num

private lemma a_7 : a 7 = 111111 := by
  have h := a_odd_mul_90 (n := 7) (by omega) (by omega)
  omega

private lemma a_8 : a 8 = 110000000 := by
  rw [a_even_formula (by omega) (by omega)]
  norm_num

private lemma a_9 : a 9 = 11111111 := by
  have h := a_odd_mul_90 (n := 9) (by omega) (by omega)
  omega

private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 + 10 * X ^ 3 + 1000 * X ^ 4 - 1000 * X ^ 6 - 1000000 * X ^ 7 +
      1000000 * X ^ 9 := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))
  have hfac : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      A - C 101 * (A * X ^ 2) + C 100 * (A * X ^ 4) := by
    have h101 : (C (101 : ℤ) : ℤ⟦X⟧) = 101 := map_ofNat C 101
    have h100 : (C (100 : ℤ) : ℤ⟦X⟧) = 100 := map_ofNat C 100
    rw [h101, h100]
    ring
  rw [hfac]
  have hrhs : (1 + X - X ^ 2 + 10 * X ^ 3 + 1000 * X ^ 4 - 1000 * X ^ 6 - 1000000 * X ^ 7 +
      1000000 * X ^ 9 : ℤ⟦X⟧) =
      1 + X - X ^ 2 + C 10 * X ^ 3 + C 1000 * X ^ 4 - C 1000 * X ^ 6 - C 1000000 * X ^ 7 +
      C 1000000 * X ^ 9 := by
    simp only [map_ofNat]
  rw [hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow, A, coeff_mk]
  by_cases hn : n ≤ 9
  · interval_cases n <;> simp [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9]
  · have hgt : 9 < n := by omega
    have hrec := a_rec hgt
    have h2 : 2 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    simp only [h2, h4, ↓reduceIte,
      show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 6 by omega,
      show n ≠ 7 by omega, show n ≠ 9 by omega]
    linarith

end OMA.P_oeis_a288761_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a288761_c2.main :=
  ⟨OMA.P_oeis_a288761_c2.gf_eq,
   fun _ hn he => OMA.P_oeis_a288761_c2.a_even_formula hn he,
   fun _ hn ho => OMA.P_oeis_a288761_c2.a_odd_formula hn ho,
   fun _ hn => OMA.P_oeis_a288761_c2.a_rec hn⟩
