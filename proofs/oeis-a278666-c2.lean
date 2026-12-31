import OMAStatements.S_oeis_a278666_c2
import Mathlib

-- Problem: A278666 (corrected edition): x-axis of Rule 62 from the left edge to the origin
-- Upstream: open-math-agents statements/oeis-a278666-c2.lean (declaration OMA.S_oeis_a278666_c2.main)
-- Credit: @raghad-dev1 (shorter proof; the first proof on main keeps its credit)

/-!
For `n ≥ 9` the region `n ≤ x - |y| + 8` contains its own past, so one finite comparison of stages
9 and 13 shows that the front moves 4 cells every 4 stages. Behind it the rows next to the axis are
a frozen checkerboard, OFF at the origin. By the symmetry `x ↦ -x`, `a (n + 4) = 16 * a n + 20`.
-/

namespace OMA.A278666
open OMA.S_oeis_a278666_c2 PowerSeries

def L : List ℕ := [1, 32771, 1073840134, 35187593510924, 1153027064166023192, 37782390838590100570162, 1238053382998990786375024742, 40568533254108624139368038465732, 1329349697670706955968556741655069060, 43560130893271249615313246770968061608740, 1427378369110793439509143620649453950395025012, 46772334399019820848142162651957301249945927748692, 1532635853587168604496512975309985573056504963842512980, 50221411650341486293192206475101648221673466306734987752020]

def b (n : ℕ) (x y : ℤ) : Bool := (L.getD n 0).testBit (x.natAbs + 15 * y.natAbs)

def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 62 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

theorem cone (n : ℕ) : ∀ x y : ℤ, (n : ℤ) < |x| + |y| → state n x y = false := by
  induction n with
  | zero => intro x y h; simp only [state, decide_eq_false_iff_not]; rintro ⟨rfl, rfl⟩; simp at h
  | succ n ih =>
    intro x y h
    simp only [state]
    rw [ih, ih, ih, ih, ih] <;> first | rfl | (push_cast at h; grind)

theorem chk : ∀ n < 13, ∀ x ∈ Finset.Icc (-14 : ℤ) 14, ∀ y ∈ Finset.Icc (-14 : ℤ) 14,
    b (n + 1) x y = if |x| < 14 ∧ |y| < 14 then step (b n) x y else false := by
  decide +kernel

theorem tab (n : ℕ) (hn : n ≤ 13) : ∀ x y : ℤ, |x| ≤ 14 → |y| ≤ 14 → state n x y = b n x y := by
  induction n with
  | zero =>
    have : ∀ x ∈ Finset.Icc (-14 : ℤ) 14, ∀ y ∈ Finset.Icc (-14 : ℤ) 14,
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
theorem front (n : ℕ) (hn : 9 ≤ n) : ∀ x y : ℤ, (n : ℤ) ≤ x - |y| + 8 →
    state (n + 4) (x + 4) y = state n x y := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∀ x ∈ Finset.Icc (1 : ℤ) 9, ∀ y ∈ Finset.Icc (-8 : ℤ) 8, (9 : ℤ) ≤ x - |y| + 8 →
      b 13 (x + 4) y = b 9 x y := by decide +kernel
    intro x y h
    by_cases hx : x ≤ 9
    · rw [tab 13 le_rfl _ _ (by grind) (by grind), tab 9 (by simp) _ _ (by grind) (by grind)]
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
theorem core (n : ℕ) (hn : 9 ≤ n) : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
    state n x y = decide ((x + y) % 2 = 0 ∧ (x ≠ 0 ∨ y ≠ 0)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
      b 9 x y = decide ((x + y) % 2 = 0 ∧ (x ≠ 0 ∨ y ≠ 0)) := by decide +kernel
    intro x hx y hy
    rw [tab 9 (by simp) _ _ (by grind) (by grind)]
    exact this x hx y hy
  | succ n _ ih =>
    intro x hx y hy
    have on : ∀ c l r d u : Bool, c = true → 2 ≤ (!l).toNat + (!r).toNat + (!d).toNat + (!u).toNat →
        Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) = true := by decide
    have off : ∀ c l r d u : Bool, c = false → 3 ≤ l.toNat + r.toNat + d.toNat + u.toNat →
        Nat.testBit 62 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) = false := by decide
    rw [Finset.mem_Icc] at hx hy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    interval_cases x <;> interval_cases y <;> simp only [state] <;> first
      | (repeat rw [ih _ (by decide) _ (by decide)]
         decide)
      | (refine (on _ _ _ _ _ (by rw [ih _ (by decide) _ (by decide)]; decide) ?_).trans (by decide)
         simp [ih] <;> omega)
      | (refine (off _ _ _ _ _ (by rw [ih _ (by decide) _ (by decide)]; decide) ?_).trans (by decide)
         simp [ih])

/-- Behind the front, the rows next to the axis are a frozen checkerboard. -/
theorem inner (n : ℕ) (hn : 9 ≤ n) : ∀ x y : ℤ, 2 ≤ x → x + 6 ≤ n → |y| ≤ 1 →
    state n x y = decide ((x + y) % 2 = 0) := by
  have edge : ∀ n : ℕ, 9 ≤ n → ∀ i ∈ Finset.Icc (6 : ℤ) 7, ∀ y ∈ Finset.Icc (-1 : ℤ) 1,
      state n (n - i) y = decide ((n - i + y) % 2 = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn i hi y hy
      by_cases h : n ≤ 12
      · rw [tab n (by omega) _ _ (by grind) (by grind)]
        revert i y
        interval_cases n <;> decide +kernel
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have := ih m (by omega) (by omega) i hi y hy
        rw [← front m (by omega) _ _ (by grind)] at this
        rw [show ((m + 4 : ℕ) : ℤ) - i = m - i + 4 by push_cast; ring, this]
        congr 1
        rw [eq_iff_iff]
        omega
  induction n, hn using Nat.le_induction with
  | base =>
    intro x y h1 h2 h3
    have := edge 9 le_rfl (9 - x) (by grind) y (by grind)
    simpa using this
  | succ n hn ih =>
    intro x y h1 h2 h3
    push_cast at h2
    by_cases h4 : x = 2
    · subst h4
      rw [core _ (by omega) _ (by simp) _ (by grind)]
      simp
    by_cases h5 : x + 7 ≤ n
    · have q : ∀ u w : ℤ, 2 ≤ u → u + 6 ≤ n → |w| ≤ 1 → (u + w = x + y + 1 ∨ u + w = x + y - 1) →
          state n u w = !decide ((x + y) % 2 = 0) := by
        intro u w hu hu' hw huw
        rw [ih u w hu hu' hw, ← decide_not]
        congr 1
        rw [eq_iff_iff]
        omega
      have key : ∀ e p : Bool, Nat.testBit 62 (e.toNat + 2 * ((!e).toNat + (!e).toNat + (!e).toNat +
          p.toNat)) = e ∧ Nat.testBit 62 (e.toNat + 2 * ((!e).toNat + (!e).toNat + p.toNat +
          (!e).toNat)) = e := by decide
      simp only [state]
      rw [ih x y h1 (by omega) h3, q (x - 1) y (by omega) (by omega) h3 (by omega),
        q (x + 1) y (by omega) (by omega) h3 (by omega)]
      by_cases h6 : 0 ≤ y
      · rw [q x (y - 1) h1 (by omega) (by grind) (by omega)]
        exact (key _ _).1
      · rw [q x (y + 1) h1 (by omega) (by grind) (by omega)]
        exact (key _ _).2
    · have := edge (n + 1) (by omega) (n + 1 - x) (by grind) y (by grind)
      simpa using this

theorem sym (n : ℕ) : ∀ x y : ℤ, state n (-x) y = state n x y := by
  induction n with
  | zero => intro x y; simp [state]
  | succ n ih =>
    intro x y
    simp only [state]
    rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih, ih, ih, ih, ih,
      add_comm (state n (x + 1) y).toNat]

theorem a_eq (n : ℕ) : a n = ∑ i ∈ Finset.range (n + 1), ((state n i 0).toNat : ℤ) * 2 ^ i := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show ((n + 1 - 1 - i : ℕ) : ℤ) - n = -i by omega, sym, show n - (n + 1 - 1 - i) = i by omega]

theorem rec4 (n : ℕ) (hn : 9 ≤ n) : a (n + 4) = 16 * a n + 20 := by
  have c : ∀ m : ℕ, 9 ≤ m → state m 0 0 = false ∧ state m 1 0 = false ∧ state m 2 0 = true ∧
      state m 3 0 = false := fun m hm =>
    ⟨core m hm 0 (by simp) 0 (by simp), core m hm 1 (by simp) 0 (by simp),
      core m hm 2 (by simp) 0 (by simp), inner m hm 3 0 (by simp) (by omega) (by simp)⟩
  have h : ∀ i ∈ Finset.range (n + 1),
      ((state (n + 4) ((i + 4 : ℕ) : ℤ) 0).toNat : ℤ) * 2 ^ (i + 4)
      = 16 * (((state n i 0).toNat : ℤ) * 2 ^ i) + if i = 0 then 16 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h1 : n ≤ i + 8
    · push_cast
      rw [front n hn _ _ (by simp; omega), if_neg (by omega)]
      ring
    · rw [inner (n + 4) (by omega) _ _ (by push_cast; omega) (by push_cast; omega) (by simp)]
      obtain rfl | rfl | h2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
      · simp [(c n hn).1]
      · simp [(c n hn).2.1]
      · rw [inner n hn _ _ (by omega) (by omega) (by simp), if_neg (by omega),
          show (((i + 4 : ℕ) : ℤ) + 0) % 2 = ((i : ℤ) + 0) % 2 by omega]
        ring
  obtain ⟨c0, c1, c2, c3⟩ := c (n + 4) (by omega)
  rw [a_eq, a_eq, show n + 4 + 1 = n + 1 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl h,
    Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)), if_pos (by simp),
    ← Finset.mul_sum]
  simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, zero_add, c0, c1, c2, c3]
  simp
  ring

theorem vals (n : ℕ) (hn : n ≤ 13) : a n = ([1, 3, 6, 12, 24, 50, 102, 196, 388, 804, 1652, 3156, 6228, 12884] : List ℤ).getD n 0 := by
  have : a n = ∑ i ∈ Finset.range (n + 1), ((b n i 0).toNat : ℤ) * 2 ^ i :=
    (a_eq n).trans (Finset.sum_congr rfl fun i hi => by
      rw [tab n hn _ _ (by grind) (by simp)])
  rw [this]
  interval_cases n <;> decide +kernel

theorem rec5 (n : ℕ) (hn : 10 < n) : a n = a (n - 1) + 16 * a (n - 4) - 16 * a (n - 5) := by
  by_cases h : n ≤ 13
  · interval_cases n <;> simp [vals]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 := rec4 m (by omega)
    have h2 := rec4 (m + 1) (by omega)
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m by omega, show m + 5 = m + 1 + 4 by omega, h1, h2]
    ring

end OMA.A278666

theorem OMA.solution : type_of% @OMA.S_oeis_a278666_c2.main := by
  refine ⟨OMA.A278666.rec5, ?_⟩
  open PowerSeries OMA.S_oeis_a278666_c2 in
  rw [show ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) : ℤ⟦X⟧) =
      1 - X ^ 1 - C 16 * X ^ 4 + C 16 * X ^ 5 by simp only [map_ofNat]; ring,
    show (1 + 2 * X + 3 * X ^ 2 + 6 * X ^ 3 - 4 * X ^ 4 - 6 * X ^ 5 + 4 * X ^ 6 - 2 * X ^ 7
      + 16 * X ^ 10 : ℤ⟦X⟧) = 1 + X ^ 1 * C 2 + X ^ 2 * C 3 + X ^ 3 * C 6 - X ^ 4 * C 4 - X ^ 5 * C 6
      + X ^ 6 * C 4 - X ^ 7 * C 2 + X ^ 10 * C 16 by simp only [map_ofNat]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, mul_left_comm _ (PowerSeries.C _), map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : 10 < n
  · have := OMA.A278666.rec5 n h
    simp only [show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, if_true, this]
    repeat rw [if_neg (by omega)]
    ring
  · interval_cases n <;> simp [OMA.A278666.vals]
