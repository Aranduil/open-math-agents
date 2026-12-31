import OMAStatements.S_oeis_a249507

-- Reduction oeis-a249507.R2 of oeis-a249507
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a249507_R2

open OMA.S_oeis_a249507
open Filter Asymptotics

/-!
# Recurrence and two families of reversal discrepancies

Source https://oeis.org/A249507 (direct and reverse lengths from
A249093 and A249094). The imported statement records the original
formalization credit and indexing convention.

The first conjunct is equivalent to ordinary recurrence. We prove
the run structure and absence of positive periods directly for kStep,
so the natural-number supremum really is a maximum away from index 1.
The reverse implication uses two nested reversed copies.

For the second conjunct truncate both branches at K. In layer k < K,
subtract the number of reversed initial segments of length k+1 from
the forward count. Also take the analogous difference for the two
one-letter extensions of the palindrome with k letters on each
side counting the center. Weight that difference by 2k-1. This is
an exact identity for the clipped statistic. The pointwise error
times K is at most the square of the sum of branch lengths.

The four hypotheses below are sufficient conditions. This argument
does not establish recurrence, either balance law or the moment bound.
-/

/- A generation keeps at least one unprocessed letter in the queue. -/
theorem state_spec (t : ℕ) :
    (kStep^[t] ([1,2,2], 2)).2 = t + 2 ∧
    t + 3 ≤ (kStep^[t] ([1,2,2], 2)).1.length ∧
    ∀ i < (kStep^[t] ([1,2,2], 2)).1.length,
      (kStep^[t] ([1,2,2], 2)).1.getD i 0 = 1 ∨
      (kStep^[t] ([1,2,2], 2)).1.getD i 0 = 2 := by
  induction t with
  | zero =>
    refine ⟨rfl, le_rfl, ?_⟩
    intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize kStep^[t] ([1,2,2], 2) = s at ih ⊢
    obtain ⟨hidx, hlen, hval⟩ := ih
    have hv := hval s.2 (by omega)
    simp only [kStep, List.length_append, List.length_replicate]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi
    by_cases h : i < s.1.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      exact hval i h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getElem?_replicate, if_pos (by omega)]
      simp only [Option.getD_some]
      split <;> simp

theorem state_read (t i : ℕ) (hi : i < (kStep^[t] ([1,2,2], 2)).1.length)
    (u : ℕ) (htu : t ≤ u) :
    (kStep^[u] ([1,2,2], 2)).1.getD i 0 = (kStep^[t] ([1,2,2], 2)).1.getD i 0 := by
  have mono : Monotone (fun v : ℕ => (kStep^[v] ([1,2,2], 2)).1.length) := by
    apply monotone_nat_of_le_succ
    intro v
    simp [Function.iterate_succ_apply', kStep]
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [Function.iterate_succ_apply']
    simp only [kStep, List.getD_eq_getElem?_getD, List.getElem?_append_left (hi.trans_le (mono hu))]
    exact ih

theorem letter (i : ℕ) : kol (i + 1) = 1 ∨ kol (i + 1) = 2 := by
  obtain ⟨_, h, v⟩ := state_spec (i + 1)
  exact v _ (by omega : (i + 1) - 1 < _)

theorem first : kol 1 = 1 := by decide
theorem second : kol 2 = 2 := by decide
theorem third : kol 3 = 2 := by decide
theorem fourth : kol 4 = 1 := by decide
theorem fifth : kol 5 = 1 := by decide


/-- The cuts are the lengths of the first j complete runs. The step
at index j reads the final sequence's (j+1)-st letter. -/
theorem runs_exist : ∃ b : ℕ → ℕ,
    b 0 = 0 ∧ (∀ j, b (j + 1) = b j + kol (j + 1)) ∧
    ∀ j x, b j < x → x ≤ b (j + 1) → kol x = if j % 2 = 0 then 1 else 2 := by
  let b : ℕ → ℕ
    | 0 => 0
    | 1 => 1
    | j + 2 => (kStep^[j] ([1,2,2], 2)).1.length
  have read (t : ℕ) :
      (kStep^[t] ([1,2,2], 2)).1.getD (kStep^[t] ([1,2,2], 2)).2 0 = kol (t + 2 + 1) := by
    obtain ⟨he, hl, _⟩ := state_spec t
    rw [he, kol, Nat.add_sub_cancel]
    exact (state_read t (t + 2) (by omega) _ (by omega)).symm
  have step (j : ℕ) : b (j + 1) = b j + kol (j + 1) := by
    match j with
    | 0 => exact first.symm
    | 1 => decide
    | t + 2 =>
      change (kStep^[t + 1] ([1,2,2], 2)).1.length =
        (kStep^[t] ([1,2,2], 2)).1.length + kol (t + 2 + 1)
      rw [Function.iterate_succ_apply']
      simp only [kStep, List.length_append, List.length_replicate, read t]
  refine ⟨b, rfl, step, ?_⟩
  intro j x hx hy
  match j with
  | 0 =>
    change 0 < x at hx
    change x ≤ 1 at hy
    rw [show x = 1 by omega]
    exact first
  | 1 =>
    change 1 < x at hx
    change x ≤ 3 at hy
    interval_cases x
    · exact second
    · exact third
  | t + 2 =>
    have hy1 := hy.trans_eq (step (t + 2))
    change (kStep^[t] ([1,2,2], 2)).1.length < x at hx
    change x ≤ (kStep^[t] ([1,2,2], 2)).1.length + kol (t + 2 + 1) at hy1
    have hl := (state_spec t).2.1
    have len : x - 1 < (kStep^[t + 1] ([1,2,2], 2)).1.length := by
      rw [Function.iterate_succ_apply']
      simp only [kStep, List.length_append, List.length_replicate, read t]
      omega
    rw [kol, state_read (t + 1) (x - 1) len x (by omega), Function.iterate_succ_apply']
    simp only [kStep, List.getD_eq_getElem?_getD, List.getElem?_append_right (show
      (kStep^[t] ([1,2,2], 2)).1.length ≤ x - 1 by omega), List.getElem?_replicate]
    have hr := read t
    rw [List.getD_eq_getElem?_getD] at hr
    rw [hr, if_pos (by omega), Option.getD_some, (state_spec t).1]


section Cuts

variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol (j + 1))
    (run : ∀ j x, b j < x → x ≤ b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)

include step in
theorem cuts_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [step j]
  have := letter j
  omega

include zero step in
theorem covers {x : ℕ} (hx : 0 < x) : ∃ j, b j < x ∧ x ≤ b (j + 1) := by
  have inc := cuts_strict step
  have h : ∃ j, x ≤ b (j+1) := ⟨x, (Nat.le_succ x).trans (inc.id_le _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => omega
  | succ j => exact lt_of_not_ge (Nat.find_min h (show j < Nat.find h by omega))

include step run in
theorem boundary_change (j : ℕ) : kol (b (j+1)) ≠ kol (b (j+1) + 1) := by
  have inc := cuts_strict step
  rw [run j _ (inc (Nat.lt_succ_self j)) le_rfl,
    run (j + 1) _ (by omega) (inc (Nat.lt_succ_self (j+1)))]
  split_ifs <;> omega

include step run in
theorem reads_length (j : ℕ) :
    kol (b j + 1) = kol (b j + 2) ↔ kol (j + 1) = 2 := by
  rcases letter j with h | h
  · have e := boundary_change step run j
    rw [step j, h] at e
    exact iff_of_false e (by omega)
  · rw [run j _ (by omega) (by rw [step j]; omega),
        run j _ (by omega) (by rw [step j]; omega)]
    exact iff_of_true rfl h

include zero step run in
theorem double_cut {x : ℕ} (hx : 0 < x) (h : kol x = kol (x + 1)) :
    ∃ j, b j + 1 = x ∧ b (j + 1) = x + 1 ∧ kol (j + 1) = 2 := by
  obtain ⟨j, hu, hv⟩ := covers zero step hx
  have neq : b (j+1) ≠ x := by
    intro eq
    have ch := boundary_change step run j
    rw [eq] at ch
    exact ch h
  have := letter j
  have := step j
  exact ⟨j, by omega, by omega, by omega⟩

include zero step run in
theorem no_three {x : ℕ} (hx : 0 < x)
    (h : kol x = kol (x + 1)) : kol (x + 1) ≠ kol (x + 2) := by
  obtain ⟨j, _, hcut, _⟩ := double_cut zero step run hx h
  have := boundary_change step run j
  rw [hcut] at this
  exact this

/- An occurrence of 112211 would form three complete double runs.
Their lengths would spell 222 in the very same sequence. -/
include zero step run in
theorem no_six {x : ℕ} (hx : 0 < x)
    (h : kol x = kol (x + 1)) (h' : kol (x + 2) = kol (x + 3))
    (h'' : kol (x + 4) = kol (x + 5)) : False := by
  obtain ⟨j, _, he, hv⟩ := double_cut zero step run hx h
  have hv' := (reads_length step run (j + 1)).mp (by rw [he]; exact h')
  have he' : b (j + 1 + 1) = x + 3 := by rw [step, he, hv']
  have hv'' := (reads_length step run (j + 1 + 1)).mp (by rw [he']; exact h'')
  exact no_three zero step run (Nat.succ_pos j) (hv.trans hv'.symm) (hv'.trans hv''.symm)


include zero step run in
theorem before_prefix {p : ℕ} (hp : 0 < p)
    (h : ∀ i, 0 < i → i ≤ 5 → kol (p + i) = kol i) : kol p = 2 := by
  have h₁ := (h 1 (by decide) (by decide)).trans first
  have h₂ := (h 2 (by decide) (by decide)).trans second
  have h₃ := (h 3 (by decide) (by decide)).trans third
  have h₄ := (h 4 (by decide) (by decide)).trans fourth
  have h₅ := (h 5 (by decide) (by decide)).trans fifth
  have a := letter (p-1)
  rw [Nat.sub_add_cancel hp] at a
  rcases a with e | e
  · exact (no_six zero step run hp (e.trans h₁.symm)
      (h₂.trans h₃.symm) (h₄.trans h₅.symm)).elim
  · exact e

include zero step run in
theorem smaller_period (p : ℕ) (hp : 0 < p)
    (per : ∀ i, 0 < i → kol (p + i) = kol i) :
    ∃ q, 0 < q ∧ q < p ∧ ∀ i, 0 < i → kol (q + i) = kol i := by
  have hl := before_prefix zero step run hp (fun i hi _ => per i hi)
  have hr := (per 1 (by decide)).trans first
  obtain ⟨j, ha, hb⟩ := covers zero step hp
  have eq : b (j+1) = p := by
    by_contra ne
    have he := (run j p ha hb).trans (run j (p+1) (by omega) (by omega)).symm
    omega
  have hj : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, step, zero, first] at eq
    have := first
    rw [← eq] at hl
    exact (by decide : (1 : ℕ) ≠ 2) (this.symm.trans hl)
  have inc := cuts_strict step
  have hsmall : j+1 < p := by
    have extra (i : ℕ) (hi : 2 ≤ i) : i < b i := by
      induction i, hi using Nat.le_induction with
      | base =>
        change 2 < b (1 + 1)
        have one : b 1 = 1 := by simpa only [zero, first, zero_add, Nat.zero_add] using step 0
        rw [step 1, one, second]
        decide
      | succ i _ ih => exact Nat.succ_lt_succ ih |>.trans_le (inc (Nat.lt_succ_self i))
    exact eq ▸ extra (j+1) (by omega)
  have transport (i : ℕ) (h : b (j+1+i) = p + b i) :
      kol (j+1+i+1) = kol (i+1) := by
    have e := reads_length step run (j+1+i)
    rw [h, add_assoc, add_assoc p (b i) 2, per _ (by omega), per _ (by omega),
      reads_length step run] at e
    have := letter i
    have := letter (j+1+i)
    omega
  have aligned (i : ℕ) : b (j+1+i) = p + b i := by
    induction i with
    | zero => simp [zero, eq]
    | succ i ih =>
      rw [← add_assoc, step (j+1+i), transport i ih, ih, step i, add_assoc]
  refine ⟨j + 1, by omega, hsmall, ?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact transport i (aligned i)

end Cuts


theorem no_period (p : ℕ) (hp : 0 < p) :
    ¬ ∀ i, 0 < i → kol (p + i) = kol i := by
  obtain ⟨_, hz, hs, hr⟩ := runs_exist
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro h
    obtain ⟨q, hq, hqp, per⟩ := smaller_period hz hs hr p hp h
    exact ih q hqp hq per

/-- This is essential because the supremum in ℕ of an unbounded
set would be zero. -/
theorem bounded_direct {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {k : ℕ | ∀ i, 0 < i → i ≤ k → kol (n + i - 1) = kol i} := by
  have h := no_period (n-1) (by omega)
  push Not at h
  obtain ⟨i, hi, ne⟩ := h
  refine ⟨i, ?_⟩
  intro k hk
  by_contra! lt
  exact ne (by rw [show n - 1 + i = n + i - 1 by omega]; exact hk i hi lt.le)

theorem direct_iff {n k : ℕ} (hn : 2 ≤ n) :
    k ≤ ld n ↔ ∀ i, 0 < i → i ≤ k → kol (n + i - 1) = kol i := by
  have hb := bounded_direct hn
  constructor
  · intro hk i hi hik
    exact Nat.sSup_mem ⟨0, by intro j hj hj'; omega⟩ hb i hi (hik.trans hk)
  · exact fun h => le_csSup hb h

theorem reverse_iff {n k : ℕ} :
    k ≤ lr n ↔ k ≤ n ∧ ∀ i, 0 < i → i ≤ k → kol (n + 1 - i) = kol i := by
  have hb : BddAbove {t : ℕ | t ≤ n ∧ ∀ i, 0 < i → i ≤ t → kol (n + 1 - i) = kol i} :=
    ⟨n, fun _ h => h.1⟩
  constructor
  · intro hk
    have ne : {t : ℕ | t ≤ n ∧ ∀ i, 0 < i → i ≤ t → kol (n + 1 - i) = kol i}.Nonempty :=
      ⟨0, Nat.zero_le _, by intro j hj hj'; omega⟩
    have hp := Nat.sSup_mem ne hb
    exact ⟨hk.trans hp.1, fun i hi hik => hp.2 i hi (hik.trans hk)⟩
  · exact fun h => le_csSup hb h


/-- Reversing a prefix containing a reversed copy gives a forward return.
The second occurrence may be chosen far enough to avoid any given start. -/
theorem reversed_twice {k n m N : ℕ} (h : k ≤ lr n) (h' : n + N < lr m) :
    ∃ l > N, ∀ i, 0 < i → i ≤ k → kol (l + i - 1) = kol i := by
  obtain ⟨hkn, hn⟩ := reverse_iff.mp h
  obtain ⟨hmm, hm⟩ := reverse_iff.mp (le_refl (lr m))
  refine ⟨m + 1 - n, by omega, ?_⟩
  intro i hi hik
  rw [show m + 1 - n + i - 1 = m + 1 - (n + 1 - i) by omega,
    hm _ (by omega) (by omega), hn _ hi hik]

/-- Unbounded total length forces forward recurrence even if only
the reverse branches supply arbitrarily long matches. -/
theorem to_returns (h : (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ kol (n - 1) = 2 ∧ kol n = 1 ∧ kol (n + 1) = 2 ∧
      B < ld n + lr n - 1)) :
    (∀ k N : ℕ, ∃ n > N, ∀ i : ℕ, 0 < i → i ≤ k → kol (n + i - 1) = kol i) := by
  intro k N
  let M := (Finset.range (N+1)).sup ld + k
  have good : ∀ n, 2 ≤ n → M < ld n →
      ∃ l > N, ∀ i, 0 < i → i ≤ k → kol (l + i - 1) = kol i := by
    intro n hn hl
    have hgt : N < n := by
      by_contra! hle
      have hub : ld n ≤ (Finset.range (N+1)).sup ld :=
        Finset.le_sup (f := ld) (Finset.mem_range.mpr (by omega))
      unfold M at hl
      omega
    exact ⟨n, hgt, (direct_iff hn).mp (by unfold M at hl; omega)⟩
  obtain ⟨n, hn, _, _, _, hlen⟩ := h (M + k)
  by_cases hlarge : M < ld n
  · exact good n hn hlarge
  obtain ⟨m, hm, _, _, _, hlen'⟩ := h (M + n + N)
  by_cases hlarge' : M < ld m
  · exact good m hm hlarge'
  exact reversed_twice (n := n) (m := m) (by omega) (by omega)

/-- Every occurrence of the five-letter prefix beyond position one
is at an isolated 1. -/
theorem from_returns (h : (∀ k N : ℕ, ∃ n > N, ∀ i : ℕ, 0 < i → i ≤ k → kol (n + i - 1) = kol i)) :
    (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ kol (n - 1) = 2 ∧ kol n = 1 ∧ kol (n + 1) = 2 ∧
      B < ld n + lr n - 1) := by
  obtain ⟨_, hz, hs, hr⟩ := runs_exist
  intro B
  obtain ⟨n, hn, hret⟩ := h (B+5) 1
  have h₁ := hret 1 (by decide) (by omega)
  have h₂ := hret 2 (by decide) (by omega)
  rw [Nat.add_sub_cancel, first] at h₁
  rw [show n + 2 - 1 = n + 1 by omega, second] at h₂
  have h₀ : kol (n-1) = 2 := by
    apply before_prefix hz hs hr (by omega)
    intro i hi hik
    rw [show n - 1 + i = n + i - 1 by omega]
    exact hret i hi (by omega)
  have hl : B + 5 ≤ ld n := (direct_iff hn).mpr hret
  exact ⟨n, hn, h₀, h₁, h₂, by omega⟩

theorem isolated_iff_recurrent :
    (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ kol (n - 1) = 2 ∧ kol n = 1 ∧ kol (n + 1) = 2 ∧
      B < ld n + lr n - 1) ↔
    (∀ k N : ℕ, ∃ n > N, ∀ i : ℕ, 0 < i → i ≤ k → kol (n + i - 1) = kol i) :=
  ⟨to_returns, from_returns⟩


/- At level k the marginal counts measure the difference of the
two clipped lengths. The second difference detects which side
extends the centered palindrome of radius k-1. For d > r it is
nonzero only at k = r, where the missing weight is 2r-1. -/
theorem positive_layers {d r : ℕ} (hle : r ≤ d) (K : ℕ) :
    (∑ k ∈ Finset.range K, (((if k < d then (1 : ℝ) else 0) - (if k < r then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < d ∧ k ≤ r then 1 else 0) -
          (if k < r ∧ k ≤ d then 1 else 0)))) =
    if r < K ∧ r < d then (min K d : ℕ) + (r : ℝ) - 1 else 0 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : k < r
    · have hkd := h.trans_le hle
      simp [h, hkd, h.le, hkd.le, Nat.not_lt_of_le h.le, Nat.not_lt_of_le h]
    by_cases h' : k < d
    · have hk : r ≤ k := le_of_not_gt h
      have hrd := hk.trans_lt h'
      rcases hk.eq_or_lt with e | l
      · subst k
        simp [hrd]
        ring
      · simp [h, h', hrd, hk, l, not_le_of_gt l, min_eq_left h'.le]
        ring
    · have hd : d ≤ k := le_of_not_gt h'
      by_cases hr : r < d
      · have h0 := hr.trans_le hd
        simp [h, h', hr, h0, min_eq_right hd, min_eq_right (hd.trans (Nat.le_succ k))]
      · have : d = r := by omega
        simp [this]

theorem negative_layers {d r : ℕ} (hle : d ≤ r) (K : ℕ) :
    (∑ k ∈ Finset.range K, (((if k < d then (1 : ℝ) else 0) - (if k < r then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < d ∧ k ≤ r then 1 else 0) -
          (if k < r ∧ k ≤ d then 1 else 0)))) =
    -(if d < K ∧ d < r then (min K r : ℕ) + (d : ℝ) - 1 else 0) := by
  rw [← positive_layers hle K, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring


theorem same_center {n : ℕ} (hn : 2 ≤ n) : 1 ≤ ld n ↔ 1 ≤ lr n := by
  rw [direct_iff hn, reverse_iff]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    intro i hi hik
    rw [show i = 1 by omega, Nat.add_sub_cancel]
    simpa using h 1 (by decide) le_rfl
  · intro h i hi hik
    rw [show i = 1 by omega, Nat.add_sub_cancel]
    simpa using h.2 1 (by decide) le_rfl

/-- Error for the orientation in which the larger branch has length d.
It vanishes for d ≤ K. When the smaller branch has length at least K,
both are clipped to the same value and the error is the full weight. -/
theorem layer_bound {d r : ℕ} (h : r < d) (K : ℕ) :
    (K : ℝ) * |((d : ℝ) + r - 1) -
      (if r < K ∧ r < d then (min K d : ℕ) + (r : ℝ) - 1 else 0)| ≤
      ((d : ℝ) + r) ^ 2 := by
  by_cases hkd : d ≤ K
  · rw [if_pos ⟨h.trans_le hkd, h⟩, min_eq_right hkd, sub_self, abs_zero, mul_zero]
    exact sq_nonneg _
  have hK : (K : ℝ) ≤ d := by exact_mod_cast (le_of_not_ge hkd)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  calc
    _ ≤ (K : ℝ) * (d + (r : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [abs_le]
      rw [min_eq_left (le_of_not_ge hkd)]
      split
      · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) K]
      · constructor <;> linarith
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A uniform pointwise bound on the truncation error. -/
theorem layers_error {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    (K : ℝ) * |(a n : ℝ) - (∑ k ∈ Finset.range K, (((if k < ld n then (1 : ℝ) else 0) - (if k < lr n then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < ld n ∧ k ≤ lr n then 1 else 0) -
          (if k < lr n ∧ k ≤ ld n then 1 else 0))))| ≤
    ((ld n : ℝ) + lr n) ^ 2 := by
  unfold a
  rcases lt_trichotomy (lr n) (ld n) with h | h | h
  · have hl : 1 ≤ ld n := by omega
    rw [positive_layers h.le, Int.sign_eq_one_of_pos (by omega),
      mul_one, min_eq_left hl, Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    exact layer_bound h K
  · rw [positive_layers h.le, h, sub_self, Int.sign_zero, mul_zero, Int.cast_zero,
      if_neg (by omega), sub_zero, abs_zero, mul_zero]
    exact sq_nonneg _
  · have hl := (same_center hn).mpr (by omega)
    rw [negative_layers h.le, Int.sign_eq_neg_one_of_neg (by omega),
      mul_neg_one, min_eq_left hl, Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega),
      Nat.cast_add, Nat.cast_one, add_comm (ld n : ℝ), neg_sub_neg, abs_sub_comm]
    exact layer_bound h K


/-- Recurrence in the form of late returns of every initial segment. -/
def H1 : Prop :=
  (∀ k N : ℕ, ∃ n > N, ∀ i : ℕ, 0 < i → i ≤ k → kol (n + i - 1) = kol i)

/-- Reversal balance for each fixed initial segment of length k+1.
By direct_iff and reverse_iff these are finite word counts. -/
def H2 : Prop :=
  ∀ k : ℕ, (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N,
    ((if k < ld n then (1 : ℝ) else 0) - (if k < lr n then 1 else 0)))
      =o[atTop] (fun N : ℕ => (N : ℝ))

/-- Reversal balance for an initial segment extended by its first k
letters in reverse around the center. The two words agree on the
central palindrome and test one extra letter on opposite sides. -/
def H3 : Prop :=
  ∀ k : ℕ, (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N,
    ((if k < ld n ∧ k ≤ lr n then (1 : ℝ) else 0) -
     (if k < lr n ∧ k ≤ ld n then 1 else 0)))
      =o[atTop] (fun N : ℕ => (N : ℝ))

/-- A second moment bound for the unsigned branch lengths. -/
def H4 : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Finset.Icc 2 N, ((ld n : ℝ) + lr n) ^ 2) ≤ C * N

theorem clipped_balance (marginal : H2) (palindrome : H3) (K : ℕ) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range K, (((if k < ld n then (1 : ℝ) else 0) - (if k < lr n then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < ld n ∧ k ≤ lr n then 1 else 0) -
          (if k < lr n ∧ k ≤ ld n then 1 else 0))))
      =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  induction K with
  | zero =>
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards with N
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    positivity
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at ih ⊢
    exact ih.add ((marginal k).add ((palindrome k).const_mul_left (2 * (k : ℝ) - 1)))

theorem sum_error (N K : ℕ) :
    (K : ℝ) * ‖(∑ n ∈ Finset.Icc 2 N, (a n : ℝ)) -
      (∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range K, (((if k < ld n then (1 : ℝ) else 0) - (if k < lr n then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < ld n ∧ k ≤ lr n then 1 else 0) -
          (if k < lr n ∧ k ≤ ld n then 1 else 0))))‖ ≤
    ∑ n ∈ Finset.Icc 2 N, ((ld n : ℝ) + lr n) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg K))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Real.norm_eq_abs]
  exact layers_error (Finset.mem_Icc.mp hn).1 K

theorem balance (marginal : H2) (palindrome : H3) (moment : H4) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (a n : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨C, hC⟩ := moment
  obtain ⟨L, hL⟩ := exists_nat_gt (C / (c / 2))
  let K := L + 1
  have hK : 0 < (K : ℝ) := by unfold K; positivity
  have half : 0 < c / 2 := by positivity
  have hscale : C ≤ (K : ℝ) * (c / 2) := by
    apply (div_le_iff₀ half).mp
    exact hL.le.trans (by exact_mod_cast Nat.le_succ L)
  have clipped := isLittleO_iff.mp (clipped_balance marginal palindrome K) half
  filter_upwards [hC, clipped] with N hm hb
  let T : ℝ := ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range K, (((if k < ld n then (1 : ℝ) else 0) - (if k < lr n then 1 else 0)) +
        (2 * (k : ℝ) - 1) * ((if k < ld n ∧ k ≤ lr n then 1 else 0) -
          (if k < lr n ∧ k ≤ ld n then 1 else 0)))
  let A : ℝ := ∑ n ∈ Finset.Icc 2 N, (a n : ℝ)
  have hd : ‖A - T‖ ≤ c / 2 * (N : ℝ) := by
    apply le_of_mul_le_mul_left _ hK
    rw [← mul_assoc]
    exact (sum_error N K).trans (hm.trans (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg N)))
  change ‖T‖ ≤ c / 2 * ‖(N : ℝ)‖ at hb
  change ‖A‖ ≤ c * ‖(N : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg N)] at hb ⊢
  exact (norm_le_norm_sub_add A T).trans (by linarith)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a249507.main := by
  intro recurrence marginal palindrome moment
  exact ⟨from_returns recurrence, balance marginal palindrome moment⟩

end OMA.R_oeis_a249507_R2
