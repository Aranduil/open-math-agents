import OMAStatements.S_oeis_a283905_c2
import Mathlib

-- Problem: A283905 (corrected edition): x-axis of Rule 758 from the origin to the right edge
-- Upstream: open-math-agents statements/oeis-a283905-c2.lean (declaration OMA.S_oeis_a283905_c2.main)
-- Credit: @raghad-dev1 (shorter proof; the first proof on main keeps its credit)

/-!
For `n ≥ 7` the region `n ≤ x - |y| + 5` contains its own past, so one finite comparison of stages
7 and 11 shows that the front moves 4 cells every 4 stages. Behind it the axis is frozen: an ON
cell with two ON neighbours stays ON. Hence `a (n + 4) = a n + 22 * 2 ^ n + 2 ^ (n - 1)`.
-/

namespace OMA.A283905
open OMA.S_oeis_a283905_c2 PowerSeries

def L : List ℕ := [1, 8195, 67125253, 549957189645, 4504699608875029, 36907001146331283509, 302305264403999126569053, 2476786994350458448821207245, 20287363479982538236891219607933, 166214356609980369212771765947712381, 1361461876121992153444318729106245010941, 11154456984832795647026905479557924064840957]

def b (n : ℕ) (x y : ℤ) : Bool := (L.getD n 0).testBit (x.natAbs + 13 * y.natAbs)

theorem cone (n : ℕ) : ∀ x y : ℤ, (n : ℤ) < |x| + |y| → state n x y = false := by
  induction n with
  | zero => intro x y h; simp only [state, decide_eq_false_iff_not]; rintro ⟨rfl, rfl⟩; simp at h
  | succ n ih =>
    intro x y h
    simp only [state, step]
    rw [ih, ih, ih, ih, ih] <;> first | rfl | (push_cast at h; grind)

theorem chk : ∀ n < 11, ∀ x ∈ Finset.Icc (-12 : ℤ) 12, ∀ y ∈ Finset.Icc (-12 : ℤ) 12,
    b (n + 1) x y = if |x| < 12 ∧ |y| < 12 then step (b n) x y else false := by
  decide +kernel

theorem tab (n : ℕ) (hn : n ≤ 11) : ∀ x y : ℤ, |x| ≤ 12 → |y| ≤ 12 → state n x y = b n x y := by
  induction n with
  | zero =>
    have : ∀ x ∈ Finset.Icc (-12 : ℤ) 12, ∀ y ∈ Finset.Icc (-12 : ℤ) 12,
      state 0 x y = b 0 x y := by decide +kernel
    intro x y hx hy
    exact this x (Finset.mem_Icc.2 (abs_le.1 hx)) y (Finset.mem_Icc.2 (abs_le.1 hy))
  | succ n ih =>
    intro x y hx hy
    rw [chk n (by omega) x (Finset.mem_Icc.2 (abs_le.1 hx)) y (Finset.mem_Icc.2 (abs_le.1 hy))]
    split_ifs with h
    · have ih := ih (by omega)
      simp only [state, step]
      rw [ih, ih, ih, ih, ih] <;> grind
    · exact cone _ _ _ (by push_cast; grind)

/-- The front moves right by 4 cells in 4 stages. -/
theorem front (n : ℕ) (hn : 7 ≤ n) : ∀ x y : ℤ, (n : ℤ) ≤ x - |y| + 5 →
    state (n + 4) (x + 4) y = state n x y := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∀ x ∈ Finset.Icc (2 : ℤ) 7, ∀ y ∈ Finset.Icc (-5 : ℤ) 5, (7 : ℤ) ≤ x - |y| + 5 →
      b 11 (x + 4) y = b 7 x y := by decide +kernel
    intro x y h
    by_cases hx : x ≤ 7
    · rw [tab 11 le_rfl _ _ (by grind) (by grind), tab 7 (by simp) _ _ (by grind) (by grind)]
      exact this x (by grind) y (by grind) h
    · rw [cone, cone] <;> grind
  | succ n _ ih =>
    intro x y h
    push_cast at h
    show step (state (n + 4)) _ _ = step (state n) _ _
    simp only [step]
    rw [show x + 4 - 1 = x - 1 + 4 by ring, show x + 4 + 1 = x + 1 + 4 by ring,
      ih, ih, ih, ih, ih] <;> grind

/-- The cells next to the origin are frozen. -/
theorem core (n : ℕ) (hn : 7 ≤ n) : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
    |x| + |y| ≤ 3 → state n x y = !decide (|x| + |y| = 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
      |x| + |y| ≤ 3 → b 7 x y = !decide (|x| + |y| = 1) := by decide +kernel
    intro x hx y hy h
    rw [tab 7 (by simp) _ _ (by grind) (by grind)]
    exact this x hx y hy h
  | succ n _ ih =>
    have key : ∀ s : ℤ → ℤ → Bool, (∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
        |x| + |y| ≤ 3 → s x y = !decide (|x| + |y| = 1)) → ∀ x ∈ Finset.Icc (-2 : ℤ) 2,
        ∀ y ∈ Finset.Icc (-2 : ℤ) 2, |x| + |y| ≤ 3 → step s x y = !decide (|x| + |y| = 1) := by
      intro s h x hx y hy hxy
      have on : ∀ c l r d u : Bool, c = true → 2 ≤ l.toNat + r.toNat + d.toNat + u.toNat →
          Nat.testBit 758 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) = true := by
        decide
      rw [Finset.mem_Icc] at hx hy
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      interval_cases x <;> interval_cases y <;> first
        | (exfalso; revert hxy; decide)
        | (simp only [step]
           repeat rw [h _ (by decide) _ (by decide) (by decide)]
           decide)
        | (refine (on _ _ _ _ _ (by rw [h _ (by decide) _ (by decide) (by decide)]; decide)
             ?_).trans (by decide)
           simp [h] <;> omega)
    exact key _ ih

theorem inner (n : ℕ) (hn : 7 ≤ n) : ∀ i : ℤ, 2 ≤ i → i + 4 ≤ n → state n i 0 = true := by
  have edge : ∀ n : ℕ, 7 ≤ n → state n (n - 4) 0 = true ∧ state n (n - 5) 0 = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h : n ≤ 10
      · rw [tab n (by omega) _ _ (by grind) (by simp), tab n (by omega) _ _ (by grind) (by simp)]
        interval_cases n <;> decide +kernel
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have := ih m (by omega) (by omega)
        rw [← front m (by omega) _ _ (by rw [abs_zero]; omega),
          ← front m (by omega) _ _ (by rw [abs_zero]; omega)] at this
        push_cast
        convert this using 3 <;> ring_nf
  induction n, hn using Nat.le_induction with
  | base =>
    intro i h1 h2
    rw [tab 7 (by simp) _ _ (by grind) (by simp)]
    obtain rfl | rfl : i = 2 ∨ i = 3 := by push_cast at h2; omega
    all_goals decide +kernel
  | succ n hn ih =>
    intro i h1 h2
    push_cast at h2
    by_cases h3 : i = 2
    · subst h3; exact core _ (by omega) _ (by simp) _ (by simp) (by simp)
    by_cases h4 : i + 5 ≤ n
    · simp only [state, step]
      rw [ih i h1 (by omega), ih (i - 1) (by omega) (by omega), ih (i + 1) (by omega) (by omega)]
      generalize state n i (0 - 1) = p
      generalize state n i (0 + 1) = q
      revert p q; decide
    · have := edge (n + 1) (by omega)
      push_cast at this
      obtain rfl | rfl : i = n + 1 - 4 ∨ i = n + 1 - 5 := by omega
      exacts [this.1, this.2]

theorem rec4 (n : ℕ) (hn : 7 ≤ n) : a (n + 4) = a n + 22 * 2 ^ n + 2 ^ (n - 1) := by
  have h : ∀ i ∈ Finset.range (n + 1), (state (n + 4) ((i + 4 : ℕ) : ℤ) 0).toNat * 2 ^ (n + 4 - (i + 4))
      = (state n i 0).toNat * 2 ^ (n - i) + if i = 1 then 2 ^ (n - 1) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.add_sub_add_right]
    by_cases h1 : n ≤ i + 5
    · push_cast
      rw [front n hn _ _ (by simp; omega), if_neg (by omega), add_zero]
    · rw [inner (n + 4) (by omega) _ (by push_cast; omega) (by push_cast; omega)]
      obtain rfl | rfl | h2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
      · have := core n hn 0 (by simp) 0 (by simp) (by simp)
        simp_all
      · have := core n hn 1 (by simp) 0 (by simp) (by simp)
        simp_all
      · rw [inner n hn _ (by omega) (by omega), if_neg (by omega), add_zero]
  have c : ∀ i ∈ Finset.Icc (0 : ℤ) 2, state (n + 4) i 0 = !decide (|i| = 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have := core (n + 4) (by omega) i (Finset.mem_Icc.2 ⟨by omega, hi.2⟩) 0 (by simp)
      (by rw [abs_zero, abs_of_nonneg hi.1]; omega)
    rwa [abs_zero, add_zero] at this
  have c0 := c 0 (by simp)
  have c1 := c 1 (by simp)
  have c2 := c 2 (by simp)
  have c3 := inner (n + 4) (by omega) 3 (by simp) (by push_cast; omega)
  unfold a
  rw [show n + 4 + 1 = n + 1 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl h, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (n + 1)), if_pos (by simp; omega)]
  simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, zero_add, c0, c1, c2, c3]
  rw [show n + 4 - 3 = n + 1 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 0 = n + 4 by omega]
  simp [pow_succ]
  ring

theorem vals (n : ℕ) (hn : n ≤ 11) :
    a n = [1, 3, 5, 11, 21, 43, 93, 179, 381, 763, 1533, 3059].getD n 0 := by
  have : a n = ∑ i ∈ Finset.range (n + 1), (b n i 0).toNat * 2 ^ (n - i) :=
    Finset.sum_congr rfl fun i hi => by
      rw [tab n hn _ _ (by grind) (by simp)]
  rw [this]
  interval_cases n <;> decide +kernel

theorem rec5 (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 2 * a (n - 1) + a (n - 4) - 2 * a (n - 5) := by
  by_cases h : n ≤ 11
  · interval_cases n <;> simp [vals]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 5 := ⟨n - 6, by omega⟩
    have h1 := rec4 (m + 1) (by omega)
    have h2 := rec4 (m + 1 + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [show m + 1 + 5 - 1 = m + 1 + 4 by omega, show m + 1 + 5 - 4 = m + 1 + 1 by omega,
      show m + 1 + 5 - 5 = m + 1 by omega, show m + 1 + 5 = m + 1 + 1 + 4 by omega, h1, h2]
    push_cast
    ring

end OMA.A283905

theorem OMA.solution : type_of% @OMA.S_oeis_a283905_c2.main := by
  refine ⟨?_, OMA.A283905.rec5⟩
  open PowerSeries OMA.S_oeis_a283905_c2 in
  rw [show ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2) : ℤ⟦X⟧) =
      1 - C 2 * X ^ 1 - X ^ 4 + C 2 * X ^ 5 by simp only [map_ofNat]; ring,
    show (1 + X - X ^ 2 + X ^ 3 - 2 * X ^ 4 + 8 * X ^ 6 - 8 * X ^ 7 + 24 * X ^ 8 : ℤ⟦X⟧) =
      1 + X ^ 1 - X ^ 2 + X ^ 3 - X ^ 4 * C 2 + X ^ 6 * C 8 - X ^ 7 * C 8 + X ^ 8 * C 24 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (PowerSeries.C _), map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : 8 < n
  · have := OMA.A283905.rec5 n h
    simp only [show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, if_true, this]
    repeat rw [if_neg (by omega)]
    ring
  · interval_cases n <;> simp [OMA.A283905.vals]
