import OMAStatements.S_bb6_two_start_map
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction bb6-two-start-map.R1 of the six-state machine 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB: does it ever halt?
-- Credit: @Pampasgras; the tapes 0 0 1^a (10)^b 1111 are from @SirMacke, the two regular rules from @survexman, and the
-- halting criterion and the two lethal sequences from @perturbedmuffin.
-- Each H becomes its own step once this file is accepted. Proving all three closes the problem.
-- `main` replaces the machine by a map on pairs of numbers, with no case left out. The pair (x, b) stands for the tape
-- `1 A> 0 0 1^(2x) (10)^b 1111` (state A on the first 0). The blank run reaches (1, 2) after 49 steps, and from (x, b) it
-- reaches, without halting,
--   (0, x + 4)               if b = 0,
--   (2x + 4, b - x - 3)      if b >= x + 3,
--   ((x + b) mod 2, 4b)      if 2 <= b <= x + 2 and 3b >= x + 6,
--   (x + 6 - 3b, 4b)         if 2 <= b and 3b < x + 6.
-- For b = 1 the machine halts (checked by program for x <= 40; not needed here). So the question is whether the orbit of
-- (1, 2) ever meets b = 1. The hypotheses split this by the first entry x: x + 4 is a power of 2 (as after doublings that
-- start at x = 0), 5 times a power of 2 (as after doublings that start at x = 1), or anything else.
-- Tests (computed, not proved): the map agrees with the raw machine for all x, b <= 40 and on the first 38 pairs of the
-- blank run. The orbit has no b = 1 in its first 4.3 * 10^7 pairs, where the numbers have more than 2100 digits. From
-- random pairs all three cases do occur, so none of them follows from the rules alone, but less and less often as the
-- numbers grow (6 in 100 for 6-bit numbers, 3 in 40000 for 18-bit numbers). No even modulus up to 96 excludes a case.

namespace OMA.R_bb6_two_start_map_R1
open OMA.S_bb6_two_start_map
open State

/-- The orbit of (1, 2) never meets a pair (x, 1) with x + 4 a power of 2. -/
def H1 : Prop := ∀ n m : ℕ,
  (fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2) ≠
  (2 ^ m - 4, 1)

/-- The orbit of (1, 2) never meets a pair (x, 1) with x + 4 equal to 5 times a power of 2. -/
def H2 : Prop := ∀ n m : ℕ,
  (fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2) ≠
  (5 * 2 ^ m - 4, 1)

/-- The orbit of (1, 2) never meets a pair (x, 1) for any other x. -/
def H3 : Prop := ∀ n x : ℕ, (∀ m, x + 4 ≠ 2 ^ m) → (∀ m, x + 4 ≠ 5 * 2 ^ m) →
  (fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2) ≠
  (x, 1)

theorem blank_head {l : List Bool} (h : ∀ y ∈ l, y = false) : l.headD false = false := by
  cases l with
  | nil => rfl
  | cons a t => exact h a (by simp)

theorem blank_tail {l : List Bool} (h : ∀ y ∈ l, y = false) : ∀ y ∈ l.tail, y = false :=
  fun y hy => h y (List.mem_of_mem_tail hy)

/-- One more 1 can be moved through a block of 1s. -/
theorem ones_comm (m : ℕ) (Y : List Bool) :
    true :: (fun l => true :: true :: l)^[m] Y = (fun l => true :: true :: l)^[m] (true :: Y) := by
  induction m generalizing Y with
  | zero => rfl
  | succ m ih => exact ih (true :: true :: Y)

/-- The word 1 (01)^m, read from the other side. -/
theorem left_comm (m : ℕ) (Y : List Bool) :
    true :: (fun l => false :: true :: l)^[m] Y = (fun l => true :: false :: l)^[m] (true :: Y) := by
  induction m generalizing Y with
  | zero => rfl
  | succ m ih => exact ih (false :: true :: Y)

section rules
variable {P : Cfg → Prop} (hP : ∀ c d, P c → step c = some d → P d)
include hP

/-- State C runs right over a block of 1s and writes 1 0 1 0 .. -/
theorem sweep (j : ℕ) : ∀ L W, P ⟨C, L, ((fun l => true :: true :: l)^[j] W).headD false,
      ((fun l => true :: true :: l)^[j] W).tail⟩ →
    P ⟨C, (fun l => false :: true :: l)^[j] L, W.headD false, W.tail⟩ := by
  induction j with
  | zero => intro L W h; exact h
  | succ j ih =>
    intro L W h
    rw [Function.iterate_succ_apply'] at h
    exact ih _ _ (hP _ _ (hP _ _ h rfl) rfl)

/-- State E runs back over 1 0 1 0 .. and writes 1s. -/
theorem back (j : ℕ) : ∀ L R, P ⟨E, ((fun l => false :: true :: l)^[j] L).tail,
      ((fun l => false :: true :: l)^[j] L).headD false, R⟩ →
    P ⟨E, L.tail, L.headD false, (fun l => true :: true :: l)^[j] R⟩ := by
  induction j with
  | zero => intro L R h; exact h
  | succ j ih =>
    intro L R h
    rw [Function.iterate_succ_apply'] at h
    exact ih _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl) rfl)

/-- State F runs left over 1 0 1 0 .. and shifts it. -/
theorem fpass (j : ℕ) : ∀ L Y, P ⟨F, ((fun l => false :: true :: l)^[j] L).tail,
      ((fun l => false :: true :: l)^[j] L).headD false, false :: Y⟩ →
    P ⟨F, L.tail, L.headD false, false :: (fun l => true :: false :: l)^[j] Y⟩ := by
  induction j with
  | zero => intro L R h; exact h
  | succ j ih =>
    intro L R h
    rw [Function.iterate_succ_apply'] at h
    exact ih _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl) rfl)

/-- State F runs left over 0 1 0 1 .. and writes 1s. -/
theorem fback (j : ℕ) : ∀ L Y, P ⟨F, ((fun l => true :: false :: l)^[j] L).tail,
      ((fun l => true :: false :: l)^[j] L).headD false, false :: Y⟩ →
    P ⟨F, L.tail, L.headD false, false :: (fun l => true :: true :: l)^[j] Y⟩ := by
  induction j with
  | zero => intro L R h; exact h
  | succ j ih =>
    intro L R h
    rw [Function.iterate_succ_apply'] at h
    exact ih _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl) rfl)

/-- A sweep over an even block of 1s that is followed by 0. -/
theorem turn (m : ℕ) (L Z : List Bool) (hZ : Z.headD false = false)
    (h : P ⟨B, true :: L, false, (fun l => true :: true :: l)^[m] Z⟩) :
    P ⟨E, L.tail, L.headD false, (fun l => true :: true :: l)^[m + 1] (true :: Z.tail)⟩ := by
  have h1 := sweep hP m _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl)
  rw [hZ] at h1
  exact back hP (m + 1) L _ (hP _ _ h1 rfl)

theorem e_blank {l R : List Bool} (hl : ∀ y ∈ l, y = false) (h : P ⟨E, l.tail, l.headD false, R⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, true :: l', false, false :: R⟩ := by
  rw [blank_head hl] at h
  have h1 := hP _ _ h rfl
  rw [blank_head (blank_tail hl)] at h1
  have h2 := hP _ _ h1 rfl
  rw [blank_head (blank_tail (blank_tail hl))] at h2
  exact ⟨_, blank_tail (blank_tail (blank_tail hl)), hP _ _ h2 rfl⟩

theorem e_one {l R : List Bool} (hl : ∀ y ∈ l, y = false) (h : P ⟨E, l, true, R⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, l', false, false :: R⟩ := by
  have h1 := hP _ _ h rfl
  rw [blank_head hl] at h1
  exact ⟨_, blank_tail hl, h1⟩

theorem e_two {l R : List Bool} (hl : ∀ y ∈ l, y = false) (h : P ⟨E, true :: l, true, R⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, true :: l', false, false :: true :: R⟩ := by
  have h1 : P ⟨E, l, false, true :: R⟩ := hP _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl) rfl) rfl
  have h2 : P ⟨F, l.tail, l.headD false, false :: true :: R⟩ := hP _ _ h1 rfl
  rw [blank_head hl] at h2
  have h3 : P ⟨D, l.tail.tail, l.tail.headD false, false :: false :: true :: R⟩ := hP _ _ h2 rfl
  rw [blank_head (blank_tail hl)] at h3
  exact ⟨_, blank_tail (blank_tail hl), hP _ _ h3 rfl⟩

/-- `1^(2m+1) (10)^(b+1)`: the head bounces, four 1s more and one block 10 less. -/
theorem bounce (m b : ℕ) (L X : List Bool)
    (h : P ⟨A, L, false, false :: true :: (fun l => true :: true :: l)^[m] ((fun l => true :: false :: l)^[b + 1] X)⟩) :
    P ⟨E, L.tail, L.headD false,
      true :: (fun l => true :: true :: l)^[m + 2] ((fun l => true :: false :: l)^[b] X)⟩ := by
  rw [Function.iterate_succ_apply', ones_comm] at h
  rw [ones_comm]
  exact turn hP (m + 1) L (false :: (fun l => true :: false :: l)^[b] X) rfl (hP _ _ h rfl)

theorem bounces (d : ℕ) : ∀ (m b : ℕ) (U X : List Bool),
    P ⟨A, (fun l => true :: false :: l)^[d] U, false, false :: true :: (fun l => true :: true :: l)^[m]
      ((fun l => true :: false :: l)^[b + d] X)⟩ →
    P ⟨A, U, false, false :: true :: (fun l => true :: true :: l)^[m + 2 * d]
      ((fun l => true :: false :: l)^[b] X)⟩ := by
  induction d with
  | zero => intro m b U X h; exact h
  | succ d ih =>
    intro m b U X h
    have h1 := bounce hP m (b + d) _ X h
    rw [Function.iterate_succ_apply'] at h1
    have h2 := ih (m + 2) b U X (hP _ _ h1 rfl)
    rwa [show m + 2 + 2 * d = m + 2 * (d + 1) by ring] at h2

/-- `1^(2x) (10)^(b+2)`: the sweep ends in the second block 10. -/
theorem even_rule (x b : ℕ) (L X : List Bool)
    (h : P ⟨B, true :: L, false, (fun l => true :: true :: l)^[x] ((fun l => true :: false :: l)^[b + 2] X)⟩) :
    P ⟨A, (fun l => true :: false :: l)^[x] (true :: L), false,
      false :: true :: (fun l => true :: true :: l)^[1] ((fun l => true :: false :: l)^[b] X)⟩ := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
  have h1 : P ⟨C, (fun l => false :: true :: l)^[x + 1] L, true,
      false :: true :: false :: (fun l => true :: false :: l)^[b] X⟩ :=
    sweep hP x _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl)
  have h2 : ∀ l Z, P ⟨C, l, true, false :: true :: false :: Z⟩ →
      P ⟨A, l.tail, l.headD false, false :: true :: true :: true :: Z⟩ := by
    intro l Z h1
    have h2 : P ⟨F, true :: true :: true :: l, false, Z⟩ := hP _ _ (hP _ _ (hP _ _ h1 rfl) rfl) rfl
    have h3 : P ⟨E, true :: true :: l, false, true :: Z⟩ := hP _ _ (hP _ _ (hP _ _ h2 rfl) rfl) rfl
    have h4 : P ⟨C, true :: l, false, true :: true :: Z⟩ := hP _ _ (hP _ _ (hP _ _ h3 rfl) rfl) rfl
    exact hP _ _ (hP _ _ h4 rfl) rfl
  have h3 := h2 _ _ h1
  rw [Function.iterate_succ_apply'] at h3
  rw [← left_comm]
  exact h3

/-- `1^(2m+1)` and no block 10: the sweep reaches the right end and the tape is rebuilt. -/
theorem rebuild (m : ℕ) (L r : List Bool) (hr : ∀ y ∈ r, y = false)
    (h : P ⟨A, L, false, false :: true :: (fun l => true :: true :: l)^[m] (true :: true :: true :: true :: r)⟩) :
    ∃ r', (∀ y ∈ r', y = false) ∧ P ⟨F, L.tail, L.headD false,
      false :: (fun l => true :: false :: l)^[m + 3] (true :: true :: true :: true :: r')⟩ := by
  rw [ones_comm] at h
  have h1 : P ⟨C, (fun l => false :: true :: l)^[m + 3] L, true, r⟩ :=
    sweep hP (m + 2) _ (true :: r) (hP _ _ (hP _ _ (hP _ _ (hP _ _ h rfl) rfl) rfl) rfl)
  have h7 : ∀ l, P ⟨C, l, true, r⟩ → P ⟨F, l.tail, l.headD false,
      false :: true :: true :: true :: true :: r.tail.tail.tail.tail⟩ := by
    intro l h1
    have h2 : P ⟨D, true :: l, r.headD false, r.tail⟩ := hP _ _ h1 rfl
    rw [blank_head hr] at h2
    have h3 : P ⟨A, true :: true :: l, r.tail.headD false, r.tail.tail⟩ := hP _ _ h2 rfl
    rw [blank_head (blank_tail hr)] at h3
    have h4 : P ⟨B, true :: true :: true :: l, r.tail.tail.headD false, r.tail.tail.tail⟩ := hP _ _ h3 rfl
    rw [blank_head (blank_tail (blank_tail hr))] at h4
    have h5 : P ⟨C, false :: true :: true :: true :: l, r.tail.tail.tail.headD false, r.tail.tail.tail.tail⟩ :=
      hP _ _ (hP _ _ (hP _ _ h4 rfl) rfl) rfl
    rw [blank_head (blank_tail (blank_tail (blank_tail hr)))] at h5
    have h6 : P ⟨A, l, true, false :: true :: true :: true :: r.tail.tail.tail.tail⟩ :=
      hP _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h5 rfl) rfl) rfl) rfl) rfl) rfl
    exact hP _ _ (hP _ _ (hP _ _ (hP _ _ (hP _ _ h6 rfl) rfl) rfl) rfl) rfl
  exact ⟨_, blank_tail (blank_tail (blank_tail (blank_tail hr))), fpass hP (m + 3) L _ (h7 _ h1)⟩

/-- After `rebuild` on a blank left side. -/
theorem f_blank {l Y : List Bool} (hl : ∀ y ∈ l, y = false) (h : P ⟨F, l.tail, l.headD false, false :: Y⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, true :: l', false, false :: Y⟩ := by
  rw [blank_head hl] at h
  have h1 : P ⟨D, l.tail.tail, l.tail.headD false, false :: false :: Y⟩ := hP _ _ h rfl
  rw [blank_head (blank_tail hl)] at h1
  exact ⟨_, blank_tail (blank_tail hl), hP _ _ h1 rfl⟩

/-- After `rebuild` with `0 1 0 1 ..` behind a single 1 on the left. -/
theorem f_one (i : ℕ) {l Y : List Bool} (hl : ∀ y ∈ l, y = false)
    (h : P ⟨F, ((fun l => true :: false :: l)^[i] (true :: l)).tail,
      ((fun l => true :: false :: l)^[i] (true :: l)).headD false, false :: Y⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, true :: l', false, false :: (fun l => true :: true :: l)^[i + 1] Y⟩ := by
  have h1 := fback hP i _ _ h
  rw [Function.iterate_succ_apply']
  exact e_blank hP hl (hP _ _ (hP _ _ (hP _ _ h1 rfl) rfl) rfl)

/-- After `rebuild` with `0 1 0 1 ..` behind two 1s on the left. -/
theorem f_two (i : ℕ) {l Y : List Bool} (hl : ∀ y ∈ l, y = false)
    (h : P ⟨F, ((fun l => true :: false :: l)^[i] (true :: true :: l)).tail,
      ((fun l => true :: false :: l)^[i] (true :: true :: l)).headD false, false :: Y⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, l', false, false :: (fun l => true :: true :: l)^[i + 1] Y⟩ := by
  have h1 := fback hP i _ _ h
  rw [Function.iterate_succ_apply']
  exact e_one hP hl (hP _ _ (hP _ _ (hP _ _ h1 rfl) rfl) rfl)

/-- The bounces between a blank left side and a single 1, until no block 10 is left. -/
theorem toggles (r : ℕ) : ∀ (m : ℕ) (l X : List Bool), (∀ y ∈ l, y = false) →
    (P ⟨A, true :: l, false, false :: true :: (fun l => true :: true :: l)^[m] ((fun l => true :: false :: l)^[r] X)⟩ →
      ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, if r % 2 = 0 then true :: l' else l', false,
        false :: true :: (fun l => true :: true :: l)^[m + 2 * r] X⟩) ∧
    (P ⟨A, l, false, false :: true :: (fun l => true :: true :: l)^[m] ((fun l => true :: false :: l)^[r] X)⟩ →
      ∃ l', (∀ y ∈ l', y = false) ∧ P ⟨A, if r % 2 = 0 then l' else true :: l', false,
        false :: true :: (fun l => true :: true :: l)^[m + 2 * r] X⟩) := by
  induction r with
  | zero => intro m l X hl; exact ⟨fun h => ⟨l, hl, h⟩, fun h => ⟨l, hl, h⟩⟩
  | succ r ih =>
    intro m l X hl
    have e : m + 2 * (r + 1) = m + 2 + 2 * r := by ring
    constructor
    · intro h
      obtain ⟨l1, hl1, h1⟩ := e_one hP hl (bounce hP m r _ X h)
      obtain ⟨l2, hl2, h2⟩ := (ih (m + 2) l1 X hl1).2 h1
      refine ⟨l2, hl2, ?_⟩
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
      · rw [if_neg (by omega)]; rwa [if_pos h0] at h2
      · rw [if_pos (by omega)]; rwa [if_neg (by omega)] at h2
    · intro h
      obtain ⟨l1, hl1, h1⟩ := e_blank hP hl (bounce hP m r _ X h)
      obtain ⟨l2, hl2, h2⟩ := (ih (m + 2) l1 X hl1).1 h1
      refine ⟨l2, hl2, ?_⟩
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
      · rw [if_neg (by omega)]; rwa [if_pos h0] at h2
      · rw [if_pos (by omega)]; rwa [if_neg (by omega)] at h2

/-- Rule for `b = 0`. -/
theorem rule_zero (x : ℕ) {l r : List Bool} (hl : ∀ y ∈ l, y = false) (hr : ∀ y ∈ r, y = false)
    (h : P ⟨B, true :: true :: l, false, (fun l => true :: true :: l)^[x] (true :: true :: true :: true :: r)⟩) :
    ∃ l' r', (∀ y ∈ l', y = false) ∧ (∀ y ∈ r', y = false) ∧
      P ⟨A, true :: l', false, false :: (fun l => true :: false :: l)^[x + 4] (true :: true :: true :: true :: r')⟩ := by
  have h1 := turn hP (x + 2) (true :: l) r (blank_head hr) h
  rw [← ones_comm] at h1
  obtain ⟨l1, hl1, h2⟩ := e_one hP hl h1
  obtain ⟨r1, hr1, h3⟩ := rebuild hP (x + 1) l1 r.tail (blank_tail hr) h2
  obtain ⟨l2, hl2, h4⟩ := f_blank hP hl1 h3
  exact ⟨l2, r1, hl2, hr1, h4⟩

/-- Rule for `x + 3 ≤ b`. -/
theorem rule_double (x r : ℕ) {l X : List Bool} (hl : ∀ y ∈ l, y = false)
    (h : P ⟨B, true :: true :: l, false, (fun l => true :: true :: l)^[x] ((fun l => true :: false :: l)^[r + 1 + x + 2] X)⟩) :
    ∃ l', (∀ y ∈ l', y = false) ∧
      P ⟨A, true :: l', false, false :: (fun l => true :: true :: l)^[2 * x + 4] ((fun l => true :: false :: l)^[r] X)⟩ := by
  have h1 := bounces hP x 1 (r + 1) _ X (even_rule hP x (r + 1 + x) (true :: l) X h)
  obtain ⟨l1, hl1, h2⟩ := e_two hP hl (bounce hP (1 + 2 * x) r _ X h1)
  refine ⟨l1, hl1, ?_⟩
  rw [show 2 * x + 4 = 1 + 2 * x + 2 + 1 by ring, Function.iterate_succ_apply']
  exact h2

/-- First half of the rules for `2 ≤ b ≤ x + 2`: the left end becomes blank. -/
theorem rule_short (c i : ℕ) {l r : List Bool} (hl : ∀ y ∈ l, y = false) (hr : ∀ y ∈ r, y = false)
    (h : P ⟨B, true :: true :: l, false, (fun l => true :: true :: l)^[i + c]
      ((fun l => true :: false :: l)^[c + 2] (true :: true :: true :: true :: r))⟩) :
    ∃ l' r', (∀ y ∈ l', y = false) ∧ (∀ y ∈ r', y = false) ∧
      P ⟨A, l', false, false :: (fun l => true :: true :: l)^[i + 1]
        ((fun l => true :: false :: l)^[2 * c + 4] (true :: true :: true :: true :: r'))⟩ := by
  have h1 := even_rule hP (i + c) c (true :: l) _ h
  rw [Nat.add_comm i c, Function.iterate_add_apply] at h1
  have h2 := bounces hP c 1 0 _ _ (by rw [Nat.zero_add]; exact h1)
  obtain ⟨r1, hr1, h3⟩ := rebuild hP (1 + 2 * c) _ r hr h2
  obtain ⟨l1, hl1, h4⟩ := f_two hP i hl h3
  exact ⟨l1, r1, hl1, hr1, by rwa [show 1 + 2 * c + 3 = 2 * c + 4 by ring] at h4⟩

/-- Second half, blank left end, `c + 2 ≤ y + 2`. -/
theorem rule_short_blank (c i : ℕ) {l r : List Bool} (hl : ∀ y ∈ l, y = false) (hr : ∀ y ∈ r, y = false)
    (h : P ⟨B, true :: l, false, (fun l => true :: true :: l)^[i + c]
      ((fun l => true :: false :: l)^[c + 2] (true :: true :: true :: true :: r))⟩) :
    ∃ l' r', (∀ y ∈ l', y = false) ∧ (∀ y ∈ r', y = false) ∧
      P ⟨A, true :: l', false, false :: (fun l => true :: true :: l)^[i + 1]
        ((fun l => true :: false :: l)^[2 * c + 4] (true :: true :: true :: true :: r'))⟩ := by
  have h1 := even_rule hP (i + c) c l _ h
  rw [Nat.add_comm i c, Function.iterate_add_apply] at h1
  have h2 := bounces hP c 1 0 _ _ (by rw [Nat.zero_add]; exact h1)
  obtain ⟨r1, hr1, h3⟩ := rebuild hP (1 + 2 * c) _ r hr h2
  obtain ⟨l1, hl1, h4⟩ := f_one hP i hl h3
  exact ⟨l1, r1, hl1, hr1, by rwa [show 1 + 2 * c + 3 = 2 * c + 4 by ring] at h4⟩

/-- Second half, blank left end, more blocks 10 than bounces: the next even block is `1^0` or `1^2`. -/
theorem rule_long_blank (y r : ℕ) {l z : List Bool} (hl : ∀ y ∈ l, y = false) (hz : ∀ y ∈ z, y = false)
    (h : P ⟨B, true :: l, false, (fun l => true :: true :: l)^[y]
      ((fun l => true :: false :: l)^[r + 1 + y + 2] (true :: true :: true :: true :: z))⟩) :
    ∃ l' z', (∀ y ∈ l', y = false) ∧ (∀ y ∈ z', y = false) ∧
      P ⟨A, true :: l', false, false :: (fun l => true :: true :: l)^[r % 2]
        ((fun l => true :: false :: l)^[2 * (r + 1 + y + 2)] (true :: true :: true :: true :: z'))⟩ := by
  have h1 := bounces hP y 1 (r + 1) _ _ (even_rule hP y (r + 1 + y) l _ h)
  obtain ⟨l1, hl1, h2⟩ := (toggles hP (r + 1) (1 + 2 * y) l _ hl).1 h1
  have e : 1 + 2 * y + 2 * (r + 1) + 3 = 2 * (r + 1 + y + 2) := by ring
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
  · rw [if_neg (by omega)] at h2
    obtain ⟨z1, hz1, h3⟩ := rebuild hP _ _ z hz h2
    obtain ⟨l2, hl2, h4⟩ := f_blank hP hl1 h3
    refine ⟨l2, z1, hl2, hz1, ?_⟩
    rw [h0, ← e]
    exact h4
  · rw [if_pos (by omega)] at h2
    obtain ⟨z1, hz1, h3⟩ := rebuild hP _ _ z hz h2
    obtain ⟨l2, hl2, h4⟩ := f_one hP 0 hl1 h3
    refine ⟨l2, z1, hl2, hz1, ?_⟩
    rw [h0, ← e]
    exact h4

/-- One round: from the tape `1 A> 0 0 1^(2x) (10)^b 1111` with `b ≠ 1` to the same kind of tape for the next pair. -/
theorem round (x b : ℕ) (hb : b ≠ 1) {l r : List Bool} (hl : ∀ y ∈ l, y = false) (hr : ∀ y ∈ r, y = false)
    (h : P ⟨B, true :: true :: l, false, (fun l => true :: true :: l)^[x]
      ((fun l => true :: false :: l)^[b] (true :: true :: true :: true :: r))⟩) :
    ∃ l' r', (∀ y ∈ l', y = false) ∧ (∀ y ∈ r', y = false) ∧
      P ⟨A, true :: l', false, false :: (fun l => true :: true :: l)^[((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2)) (x, b)).1]
        ((fun l => true :: false :: l)^[((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2)) (x, b)).2] (true :: true :: true :: true :: r'))⟩ := by
  dsimp only
  by_cases h0 : b = 0
  · subst h0
    rw [if_pos rfl]
    exact rule_zero hP x hl hr h
  rw [if_neg h0]
  by_cases h1 : x + 3 ≤ b
  · rw [if_pos h1]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [show x + 3 + d = d + 1 + x + 2 by ring] at h
    obtain ⟨l1, hl1, h2⟩ := rule_double hP x d hl h
    refine ⟨l1, r, hl1, hr, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact h2
  rw [if_neg h1]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, x = i + c := ⟨x - c, by omega⟩
  obtain ⟨l1, r1, hl1, hr1, h2⟩ := rule_short hP c i hl hr h
  have h3 := hP _ _ h2 rfl
  by_cases h4 : i + c + 6 ≤ 3 * (c + 2)
  · rw [if_pos h4]
    obtain ⟨d, hd⟩ : ∃ d, 2 * c + 4 = d + 1 + (i + 1) + 2 := ⟨2 * c - i, by omega⟩
    rw [hd] at h3
    obtain ⟨l2, r2, hl2, hr2, h5⟩ := rule_long_blank hP (i + 1) d hl1 hr1 h3
    refine ⟨l2, r2, hl2, hr2, ?_⟩
    rw [← hd, show d % 2 = (i + c + (c + 2)) % 2 by omega, show 2 * (2 * c + 4) = 4 * (c + 2) by ring] at h5
    exact h5
  · rw [if_neg h4]
    obtain ⟨j, hj⟩ : ∃ j, i + 1 = j + (2 * c + 2) := ⟨i + 1 - (2 * c + 2), by omega⟩
    rw [hj, show 2 * c + 4 = 2 * c + 2 + 2 by ring] at h3
    obtain ⟨l2, r2, hl2, hr2, h5⟩ := rule_short_blank hP (2 * c + 2) j hl1 hr1 h3
    refine ⟨l2, r2, hl2, hr2, ?_⟩
    rw [show j + 1 = i + c + 6 - 3 * (c + 2) by omega, show 2 * (2 * c + 2) + 4 = 4 * (c + 2) by ring] at h5
    exact h5

end rules

/-- The three hypotheses together: the orbit of the map never has second entry 1. -/
theorem not_one (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) :
    ((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2)).2 ≠ 1 := by
  intro e
  have e1 : (fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2) =
      (((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2)).1, 1) := Prod.ext rfl e
  by_cases c1 : ∃ m, ((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2)).1 + 4 = 2 ^ m
  · obtain ⟨m, hm⟩ := c1
    exact h1 n m (by rw [← hm, Nat.add_sub_cancel]; exact e1)
  by_cases c2 : ∃ m, ((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[n] (1, 2)).1 + 4 = 5 * 2 ^ m
  · obtain ⟨m, hm⟩ := c2
    exact h2 n m (by rw [← hm, Nat.add_sub_cancel]; exact e1)
  exact h3 n _ (fun m hm => c1 ⟨m, hm⟩) (fun m hm => c2 ⟨m, hm⟩) e1

/-- The run visits the tape of every pair of the orbit, the k-th one after at least k steps. -/
theorem visits (h1 : H1) (h2 : H2) (h3 : H3) (k : ℕ) :
    ∃ l r, (∀ y ∈ l, y = false) ∧ (∀ y ∈ r, y = false) ∧ ∃ m, k ≤ m ∧
      run m = some ⟨A, true :: l, false, false :: (fun l => true :: true :: l)^[((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[k] (1, 2)).1]
        ((fun l => true :: false :: l)^[((fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[k] (1, 2)).2] (true :: true :: true :: true :: r))⟩ := by
  induction k with
  | zero => exact ⟨[], [], by simp, by simp, 49, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨l, r, hl, hr, m, hm, e⟩ := ih
    have hb := not_one h1 h2 h3 k
    rw [Function.iterate_succ_apply']
    generalize (fun s : ℕ × ℕ => if s.2 = 0 then (0, s.1 + 4) else if s.1 + 3 ≤ s.2 then (2 * s.1 + 4, s.2 - (s.1 + 3))
    else if s.1 + 6 ≤ 3 * s.2 then ((s.1 + s.2) % 2, 4 * s.2) else (s.1 + 6 - 3 * s.2, 4 * s.2))^[k] (1, 2) = s at hb e ⊢
    refine round (P := fun c => ∃ m, k + 1 ≤ m ∧ run m = some c) ?_ s.1 s.2 hb hl hr ⟨m + 1, by omega, ?_⟩
    · rintro c d ⟨m, hm, e⟩ hs
      exact ⟨m + 1, by omega, by change (run m).bind step = some d; rw [e]; exact hs⟩
    · change (run m).bind step = _
      rw [e]
      rfl

/-- The machine never halts if the orbit never meets `b = 1`. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_bb6_two_start_map.main := by
  intro h1 h2 h3 n hn
  obtain ⟨l, r, _, _, m, hm, e⟩ := visits h1 h2 h3 n
  have h : ∀ d, run (n + d) = none := by
    intro d
    induction d with
    | zero => exact hn
    | succ d ih => change (run (n + d)).bind step = none; rw [ih]; rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [h d] at e
  exact absurd e (by simp)

end OMA.R_bb6_two_start_map_R1
