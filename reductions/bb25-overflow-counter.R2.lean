import OMAStatements.S_bb25_overflow_counter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Choose

-- Second reduction of bb25-overflow-counter, the two-state five-symbol machine 1RB---0RB0LA2RA_2LB2LA3RA4LB0LB.
-- Credit: @Pampasgras. The reading of the halt (A runs left over 3s onto a 1) and the shape 1 w (0 3)^m with w a binary
-- counter (3 = one, 2 = zero) are from @SirMacke's notes of 24 Dec 2026.
-- Each H becomes its own step once this file is accepted. Proving both closes the problem, which stays open here.
-- `main` proves that the machine does not halt in its first 10^100 steps, and that a later halt needs one of two events:
-- B reads a 2 with only 0s and 3s between the head and the nearest 1 on its left, at the right end of the tape (H1) or in
-- front of a written 0 (H2). These are the events of reduction R1, but only after step 10^100, so H1 and H2 ask less than
-- the hypotheses of R1 and follow from them.
-- Proof of `main`: (1) `rules`: the tape is a counter on the left and cells 0, 2, 4 on the right, and each cell passes on a
-- fixed share of the visits it gets: A on 2 sends B on, A on 4 sends A on twice, B sends A on at every third visit. So any
-- number of rounds in which A meets no 0 is one step with big numbers. (2) `first_range`: 63 such blocks of rounds, with
-- ordinary steps between them, computed by the kernel. The sum of the counts is a lower bound for the number of steps.
-- (3) From there on the invariant of R1.
-- Tests (computed, not proved): the same rules, followed further by program, show no halt in the first 10^690 steps.
-- They agree with the raw machine on its first 1.3 * 10^10 steps. From other starting tapes 1 w | 2 .. 2 the two events do
-- occur (in 862 of 3951 random tapes, each time followed by a halt), so neither can be excluded by the shape of the tape.

namespace OMA.R_bb25_overflow_counter_R2
open OMA.S_bb25_overflow_counter
open State Symbol

/-- Overflow at the right end, after step 10^100: when B reads a 2 in the last written cell, the cells between the head
and the nearest 1 on its left are not all 0 or 3. -/
def H1 : Prop := ∀ (n : ℕ) (u l : List Symbol), 10 ^ 100 < n → (∀ x ∈ u, x = s0 ∨ x = s3) →
  run n ≠ some ⟨B, u ++ s1 :: l, s2, []⟩

/-- Overflow at an inner cell, after step 10^100: when B reads a 2 with a written 0 on its right, the cells between the
head and the nearest 1 on its left are not all 0 or 3. -/
def H2 : Prop := ∀ (n : ℕ) (u l r : List Symbol), 10 ^ 100 < n → (∀ x ∈ u, x = s0 ∨ x = s3) →
  run n ≠ some ⟨B, u ++ s1 :: l, s2, s0 :: r⟩

/-- One ordinary step of the run. -/
theorem run_step {m : ℕ} {c d : Cfg} (h : run m = some c) (e : step c = some d) : run (m + 1) = some d := by
  rw [run, h]
  exact e

/-- `c` repetitions of a relation, as a relation of the count and the two ends. -/
theorem iterate_exists (α : Type) (r : α → α → Prop) : ∃ I : ℕ → α → α → Prop,
    (∀ a b, I 0 a b ↔ a = b) ∧ (∀ c a b, I (c + 1) a b ↔ ∃ x, r a x ∧ I c x b) :=
  ⟨fun c => Nat.rec (fun a b => a = b) (fun _ ih a b => ∃ x, r a x ∧ ih x b) c, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- Many passes at once. `Pass t c R R'`: `c` times in a row the head enters the right side in state `t` and comes back
in state B, and this takes the right side from `R` to `R'`. `Add N l l'`: `N` increments take the counter on the left
from `l` to `l'` (nearest cell first, 3 = one, 2 = zero, then the 1). -/
theorem rules : ∃ (Pass : State → ℕ → List Symbol → List Symbol → Prop) (Add : ℕ → List Symbol → List Symbol → Prop),
    (∀ t R, Pass t 0 R R) ∧
    (∀ t c R, 0 < c → Pass t c [s0] R → Pass t c [] R) ∧
    (∀ c r r', Pass B c r r' → Pass A c (s2 :: r) (s2 :: r')) ∧
    (∀ c r r', Pass A (2 * c) r r' → Pass A c (s4 :: r) (s4 :: r')) ∧
    (∀ c r r', Pass A ((c + 2) / 3) r r' →
      Pass B c (s2 :: r) ((if c % 3 = 0 then s2 else if c % 3 = 1 then s4 else s0) :: r')) ∧
    (∀ c r r', Pass A (c / 3) r r' →
      Pass B c (s4 :: r) ((if c % 3 = 0 then s4 else if c % 3 = 1 then s0 else s2) :: r')) ∧
    (∀ c r r', Pass A ((c + 1) / 3) r r' →
      Pass B c (s0 :: r) ((if c % 3 = 0 then s0 else if c % 3 = 1 then s2 else s4) :: r')) ∧
    (∀ l, Add 0 l l) ∧
    (∀ N l l', Add (N / 2) l l' → Add N (s2 :: l) ((if N % 2 = 0 then s2 else s3) :: l')) ∧
    (∀ N l l', Add ((N + 1) / 2) l l' → Add N (s3 :: l) ((if N % 2 = 0 then s3 else s2) :: l')) ∧
    (∀ N l, 0 < N → Add N [s2, s1] l → Add N [s1] l) ∧
    (∀ t m l h r R, Pass t 1 (h :: r) R → run m = some ⟨t, l, h, r⟩ →
      ∃ m' > m, run m' = some ⟨B, l.tail, l.headD s0, R⟩) ∧
    (∀ N m l l' h r R, Add N (h :: l) l' → Pass A N r R → run m = some ⟨B, l, h, r⟩ →
      ∃ m' ≥ m + N, run m' = some ⟨B, l'.tail, l'.headD s0, R⟩) := by
  obtain ⟨One, hOne⟩ : ∃ One : State → List Symbol → List Symbol → Prop, ∀ t R R', One t R R' ↔
      ∀ l m, run m = some ⟨t, l, R.headD s0, R.tail⟩ → ∃ m' > m, run m' = some ⟨B, l.tail, l.headD s0, R'⟩ :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨Inc, hInc⟩ : ∃ Inc : List Symbol → List Symbol → Prop, ∀ l l', Inc l l' ↔
      ∀ R m, run m = some ⟨B, l.tail, l.headD s0, R⟩ → ∃ m' > m, run m' = some ⟨A, l', R.headD s0, R.tail⟩ :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hP : ∀ t, ∃ I : ℕ → List Symbol → List Symbol → Prop, (∀ a b, I 0 a b ↔ a = b) ∧
      (∀ c a b, I (c + 1) a b ↔ ∃ x, One t a x ∧ I c x b) := fun t => iterate_exists _ (One t)
  choose Pass P0 PS using hP
  obtain ⟨Add, A0, AS⟩ := iterate_exists _ Inc
  -- single passes
  have a2 {r r' : List Symbol} (h : One B r r') : One A (s2 :: r) (s2 :: r') := by
    rw [hOne] at h ⊢
    intro l m e
    obtain ⟨m', hm, e'⟩ := h _ _ (run_step e rfl)
    exact ⟨m' + 1, by omega, run_step e' rfl⟩
  have a4 {r r1 r' : List Symbol} (h : One A r r1) (h' : One A r1 r') : One A (s4 :: r) (s4 :: r') := by
    rw [hOne] at h h' ⊢
    intro l m e
    obtain ⟨m1, hm, e1⟩ := h _ _ (run_step e rfl)
    obtain ⟨m2, hm2, e2⟩ := h' _ _ (run_step e1 rfl)
    exact ⟨m2 + 1, by omega, run_step e2 rfl⟩
  have b2 {r r' : List Symbol} (h : One A r r') : One B (s2 :: r) (s4 :: r') := by
    rw [hOne] at h ⊢
    intro l m e
    obtain ⟨m', hm, e'⟩ := h _ _ (run_step e rfl)
    exact ⟨m' + 1, by omega, run_step e' rfl⟩
  have b4 (r : List Symbol) : One B (s4 :: r) (s0 :: r) :=
    (hOne _ _ _).2 fun l m e => ⟨m + 1, by omega, run_step e rfl⟩
  have b0 (r : List Symbol) : One B (s0 :: r) (s2 :: r) :=
    (hOne _ _ _).2 fun l m e => ⟨m + 1, by omega, run_step e rfl⟩
  -- single increments
  have i2 (l : List Symbol) : Inc (s2 :: l) (s3 :: l) :=
    (hInc _ _).2 fun R m e => ⟨m + 1, by omega, run_step e rfl⟩
  have i3 {l l' : List Symbol} (h : Inc l l') : Inc (s3 :: l) (s2 :: l') := by
    rw [hInc] at h ⊢
    intro R m e
    obtain ⟨m', hm, e'⟩ := h (s4 :: R) _ (run_step e rfl)
    exact ⟨m' + 1, by omega, run_step e' rfl⟩
  have i1 {l : List Symbol} (h : Inc [s2, s1] l) : Inc [s1] l := by
    rw [hInc] at h ⊢
    intro R m e
    obtain ⟨m', hm, e'⟩ := h R _ (run_step (run_step e rfl) rfl)
    exact ⟨m', by omega, e'⟩
  have bb (c : ℕ) : ∀ r r', (Pass A ((c + 2) / 3) r r' →
      Pass B c (s2 :: r) ((if c % 3 = 0 then s2 else if c % 3 = 1 then s4 else s0) :: r')) ∧
    (Pass A (c / 3) r r' →
      Pass B c (s4 :: r) ((if c % 3 = 0 then s4 else if c % 3 = 1 then s0 else s2) :: r')) ∧
    (Pass A ((c + 1) / 3) r r' →
      Pass B c (s0 :: r) ((if c % 3 = 0 then s0 else if c % 3 = 1 then s2 else s4) :: r')) := by
    induction c with
    | zero => intro r r'; simp [P0]
    | succ c ih =>
      intro r r'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [show (c + 1 + 2) / 3 = c / 3 + 1 by omega, PS] at h
        obtain ⟨x, hx, h⟩ := h
        rw [PS]
        refine ⟨_, b2 hx, ?_⟩
        convert (ih x r').2.1 h using 2
        split_ifs <;> first | rfl | omega
      · rw [PS]
        refine ⟨_, b4 r, ?_⟩
        convert (ih r r').2.2 h using 2
        split_ifs <;> first | rfl | omega
      · rw [PS]
        refine ⟨_, b0 r, ?_⟩
        convert (ih r r').1 h using 2
        split_ifs <;> first | rfl | omega
  have dd (N : ℕ) : ∀ l l', (Add (N / 2) l l' → Add N (s2 :: l) ((if N % 2 = 0 then s2 else s3) :: l')) ∧
    (Add ((N + 1) / 2) l l' → Add N (s3 :: l) ((if N % 2 = 0 then s3 else s2) :: l')) := by
    induction N with
    | zero => intro l l'; simp [A0]
    | succ N ih =>
      intro l l'
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [AS]
        refine ⟨_, i2 l, ?_⟩
        convert (ih l l').2 h using 2
        split_ifs <;> first | rfl | omega
      · rw [show (N + 1 + 1) / 2 = N / 2 + 1 by omega, AS] at h
        obtain ⟨x, hx, h⟩ := h
        rw [AS]
        refine ⟨_, i3 hx, ?_⟩
        convert (ih x l').1 h using 2
        split_ifs <;> first | rfl | omega
  refine ⟨Pass, Add, fun t R => (P0 t R R).2 rfl, ?_, ?_, ?_, fun c r r' => (bb c r r').1,
    fun c r r' => (bb c r r').2.1, fun c r r' => (bb c r r').2.2, fun l => (A0 l l).2 rfl, fun N l l' => (dd N l l').1,
    fun N l l' => (dd N l l').2, ?_, ?_, ?_⟩
  · intro t c R hc h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
    rw [Nat.zero_add, PS] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, (hOne _ _ _).2 ((hOne t [s0] x).1 hx), h⟩
  · intro c
    induction c with
    | zero => intro r r' h; rw [P0] at h ⊢; rw [h]
    | succ c ih =>
      intro r r' h
      rw [PS] at h ⊢
      obtain ⟨x, hx, h⟩ := h
      exact ⟨_, a2 hx, ih _ _ h⟩
  · intro c
    induction c with
    | zero => intro r r' h; rw [Nat.mul_zero, P0] at h; rw [P0, h]
    | succ c ih =>
      intro r r' h
      rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, PS] at h
      obtain ⟨x, hx, h⟩ := h
      rw [PS] at h
      obtain ⟨y, hy, h⟩ := h
      rw [PS]
      exact ⟨_, a4 hx hy, ih _ _ h⟩
  · intro N l hN h
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
    rw [Nat.zero_add, AS] at h ⊢
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, i1 hx, h⟩
  · intro t m l h r R hR e
    rw [show (1 : ℕ) = 0 + 1 from rfl, PS] at hR
    obtain ⟨x, hx, h0⟩ := hR
    rw [P0] at h0
    subst h0
    exact (hOne _ _ _).1 hx l m e
  · intro N m l l' h r R hA hR e
    have key (N : ℕ) : ∀ m l l' r R, Add N l l' → Pass A N r R → run m = some ⟨B, l.tail, l.headD s0, r⟩ →
        ∃ m' ≥ m + N, run m' = some ⟨B, l'.tail, l'.headD s0, R⟩ := by
      induction N with
      | zero =>
        intro m l l' r R hA hR e
        rw [A0] at hA
        rw [P0] at hR
        subst hA hR
        exact ⟨m, le_refl _, e⟩
      | succ N ih =>
        intro m l l' r R hA hR e
        rw [AS] at hA
        rw [PS] at hR
        obtain ⟨x, hx, hA⟩ := hA
        obtain ⟨y, hy, hR⟩ := hR
        obtain ⟨m1, h1, e1⟩ := (hInc _ _).1 hx _ _ e
        obtain ⟨m2, h2, e2⟩ := (hOne _ _ _).1 hy _ _ e1
        obtain ⟨m3, h3, e3⟩ := ih _ _ _ _ _ hA hR e2
        exact ⟨m3, by omega, e3⟩
    exact key N m (h :: l) l' r R hA hR e

set_option maxRecDepth 1000000 in
/-- The first range, by one computation in the kernel. An item (c, k, e) of the list stands for: `c` rounds at the
counter, then `k` ordinary steps, then (if e) one more pass. The number of steps is at least the sum of the counts. -/
theorem first_range : ∃ (N : ℕ) (u : List Symbol) (h : Symbol) (r : List Symbol), 10 ^ 100 < N ∧
    run N = some ⟨B, u ++ [s1], h, r⟩ ∧ s1 ∉ u ∧ h ≠ s1 ∧ s1 ∉ r ∧ s3 ∉ r := by
  obtain ⟨Pass, Add, P0, Pn, Pa2, Pa4, Pb2, Pb4, Pb0, A0, A2, A3, A1, use1, useN⟩ := rules
  -- `bulk r q c k`: the right side after `c` passes in state `q`, handed to `k`
  obtain ⟨bulk, hb⟩ : ∃ f : List Symbol → State → ℕ → (List Symbol → Bool) → Bool, f = fun r =>
    List.rec (motive := fun _ => State → ℕ → (List Symbol → Bool) → Bool)
      (fun q c k => Nat.rec (motive := fun _ => Bool) (k [])
        (fun d _ => State.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => Bool) (k [s2]) (fun _ _ => false) d) q) c)
      (fun x r ih q c k => Nat.rec (motive := fun _ => Bool) (k (x :: r))
        (fun d _ => State.rec (motive := fun _ => Bool)
          (Symbol.rec (motive := fun _ => Bool) false false
            (ih B (Nat.succ d) fun t => k (s2 :: t)) false
            (ih A (Nat.mul 2 (Nat.succ d)) fun t => k (s4 :: t)) x)
          (Symbol.rec (motive := fun _ => Bool)
            (ih A (Nat.div (Nat.add d 2) 3) fun t => k (Nat.rec (motive := fun _ => Symbol) s0
              (fun m _ => Nat.rec (motive := fun _ => Symbol) s2 (fun _ _ => s4) m) (Nat.mod (Nat.succ d) 3) :: t)) false
            (ih A (Nat.div (Nat.add d 3) 3) fun t => k (Nat.rec (motive := fun _ => Symbol) s2
              (fun m _ => Nat.rec (motive := fun _ => Symbol) s4 (fun _ _ => s0) m) (Nat.mod (Nat.succ d) 3) :: t)) false
            (ih A (Nat.div (Nat.succ d) 3) fun t => k (Nat.rec (motive := fun _ => Symbol) s4
              (fun m _ => Nat.rec (motive := fun _ => Symbol) s0 (fun _ _ => s2) m) (Nat.mod (Nat.succ d) 3) :: t)) x) q) c) r :=
    ⟨_, rfl⟩
  -- `raw m q l h r k`: `m` ordinary steps
  obtain ⟨raw, hr⟩ : ∃ f : ℕ → State → List Symbol → Symbol → List Symbol →
      (State → List Symbol → Symbol → List Symbol → Bool) → Bool, f = fun m =>
    Nat.rec (motive := fun _ => State → List Symbol → Symbol → List Symbol →
        (State → List Symbol → Symbol → List Symbol → Bool) → Bool)
      (fun q l h r k => k q l h r)
      (fun _ ih q l h r k =>
        State.rec (motive := fun _ => Bool)
          (Symbol.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (ih B (s1 :: l) s0 [] k) (fun x t _ => ih B (s1 :: l) x t k) r)
            false
            (List.rec (motive := fun _ => Bool) (ih B (s0 :: l) s0 [] k) (fun x t _ => ih B (s0 :: l) x t k) r)
            (List.rec (motive := fun _ => Bool) (ih A [] s0 (s0 :: r) k) (fun x t _ => ih A t x (s0 :: r) k) l)
            (List.rec (motive := fun _ => Bool) (ih A (s2 :: l) s0 [] k) (fun x t _ => ih A (s2 :: l) x t k) r) h)
          (Symbol.rec (motive := fun _ => Bool)
            (List.rec (motive := fun _ => Bool) (ih B [] s0 (s2 :: r) k) (fun x t _ => ih B t x (s2 :: r) k) l)
            (List.rec (motive := fun _ => Bool) (ih A [] s0 (s2 :: r) k) (fun x t _ => ih A t x (s2 :: r) k) l)
            (List.rec (motive := fun _ => Bool) (ih A (s3 :: l) s0 [] k) (fun x t _ => ih A (s3 :: l) x t k) r)
            (List.rec (motive := fun _ => Bool) (ih B [] s0 (s4 :: r) k) (fun x t _ => ih B t x (s4 :: r) k) l)
            (List.rec (motive := fun _ => Bool) (ih B [] s0 (s0 :: r) k) (fun x t _ => ih B t x (s0 :: r) k) l) h) q) m :=
    ⟨_, rfl⟩
  -- `add fuel D N k`: the counter `D` plus `N`
  obtain ⟨add, ha⟩ : ∃ f : ℕ → List Symbol → ℕ → (List Symbol → Bool) → Bool, f = fun fuel =>
    Nat.rec (motive := fun _ => List Symbol → ℕ → (List Symbol → Bool) → Bool)
      (fun _ _ _ => false)
      (fun _ ih D N k => Nat.rec (motive := fun _ => Bool) (k D)
        (fun d _ => List.rec (motive := fun _ => Bool) false
          (fun x E _ => Symbol.rec (motive := fun _ => Bool) false
            (List.rec (motive := fun _ => Bool)
              (ih (s1 :: E) (Nat.div (Nat.succ d) 2) fun t => k (Nat.rec (motive := fun _ => Symbol) s2 (fun _ _ => s3)
                (Nat.mod (Nat.succ d) 2) :: t))
              (fun _ _ _ => false) E)
            (ih E (Nat.div (Nat.succ d) 2) fun t => k (Nat.rec (motive := fun _ => Symbol) s2 (fun _ _ => s3)
                (Nat.mod (Nat.succ d) 2) :: t))
            (ih E (Nat.div (Nat.add d 2) 2) fun t => k (Nat.rec (motive := fun _ => Symbol) s3 (fun _ _ => s2)
                (Nat.mod (Nat.succ d) 2) :: t))
            false x) D) N) fuel :=
    ⟨_, rfl⟩
  obtain ⟨ev, he⟩ : ∃ f : List (ℕ × ℕ × Bool) → List Symbol → Symbol → List Symbol →
      (State → List Symbol → Symbol → List Symbol → Bool) → Bool, f = fun s =>
    List.rec (motive := fun _ => List Symbol → Symbol → List Symbol →
        (State → List Symbol → Symbol → List Symbol → Bool) → Bool)
      (fun l h r k => k B l h r)
      (fun x _ ih l h r k =>
        bulk r A x.1 fun r => add 1000000 (h :: l) x.1 fun D =>
          List.rec (motive := fun _ => Bool) false (fun h l _ =>
            raw x.2.1 B l h r fun q l h r =>
              Bool.rec (motive := fun _ => Bool)
                (State.rec (motive := fun _ => Bool) false (ih l h r k) q)
                (List.rec (motive := fun _ => Bool) false (fun g l _ => bulk (h :: r) q 1 fun r => ih l g r k) l) x.2.2) D) s :=
    ⟨_, rfl⟩
  -- the last tape: 3s and 2s up to the 1 on the left, 0, 2 and 4 on the right
  obtain ⟨digits, hd⟩ : ∃ f : List Symbol → Bool, f = fun l =>
    List.rec (motive := fun _ => Bool) false (fun x t ih => Symbol.rec (motive := fun _ => Bool) false
      (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t) ih ih false x) l := ⟨_, rfl⟩
  obtain ⟨cells, hc⟩ : ∃ f : List Symbol → Bool, f = fun l =>
    List.rec (motive := fun _ => Bool) true (fun x _ ih => Symbol.rec (motive := fun _ => Bool) ih false ih false ih x) l :=
    ⟨_, rfl⟩
  obtain ⟨fin, hf⟩ : ∃ f : State → List Symbol → Symbol → List Symbol → Bool, f = fun q l h r =>
    State.rec (motive := fun _ => Bool) false
      (Symbol.rec (motive := fun _ => Bool) false false (digits l && cells r) (digits l && cells r) false h) q := ⟨_, rfl⟩
  have computed : ev [
      (4, 25, true), (0, 1, false), (80, 37, true), (0, 1, false), (728, 51, true), (0, 1, false), (6560, 67, true),
      (0, 9, false), (531432, 85, true), (0, 1, false), (4782968, 97, true), (0, 1, false), (43046720, 109, true),
      (0, 1, false), (387420488, 129, true), (0, 1, false), (3486784400, 607, true), (0, 1, false),
      (22876792454960, 185, true), (0, 1, false), (205891132094648, 401, true), (0, 1, false),
      (16677181699666568, 225, true), (0, 6, true), (0, 1, false), (225141952945498676, 228, true), (0, 5, false),
      (4052555153018976266, 507, true), (0, 1, false), (328256967394537077626, 271, true), (0, 1, false),
      (2954312706550833698642, 291, true), (0, 1, false), (26588814358957503287786, 307, true), (0, 6, true),
      (0, 1, false), (358948993845926294385119, 308, true), (0, 5, false), (6461081889226673298932240, 669, true),
      (0, 1, false), (523347633027360537213511520, 1511, true), (0, 1, false),
      (30903154382632612361920641803528, 413, true), (0, 1, false), (278128389443693511257285776231760, 857, true),
      (0, 1, false), (22528399544939174411840147874772640, 463, true), (0, 1, false), (8, 16, true), (0, 14, true),
      (0, 1, false), (2737200544710109691038577966784875840, 458, true), (0, 9, false),
      (49269609804781974438694403402127765866, 489, true), (0, 1, false),
      (443426488243037769948249630619149892802, 1011, true), (0, 1, false),
      (35917545547686059365808220080151141317042, 523, true), (0, 1, false),
      (323257909929174534292273980721360271853386, 535, true), (0, 1, false),
      (2909321189362570808630465826492242446680482, 547, true), (0, 1, false),
      (26183890704263137277674192438430182020124346, 567, true), (0, 1, false),
      (235655016338368235499067731945871638181119122, 577, true), (0, 9, false),
      (19088056323407827075424486287615602692670648954, 1205, true), (0, 1, false),
      (1546132562196033993109383389296863818106322566002, 1259, true), (0, 1, false),
      (125236737537878753441860054533045969266612127846242, 649, true), (0, 52, true), (0, 6, true), (0, 1, false),
      (8, 24, true), (0, 5, false), (22185312344622607535965183080365494317672538611578391224, 748, true),
      (0, 22, true), (0, 6, true), (0, 1, false), (8, 745, true), (0, 4, true), (0, 5, false),
      (655010254318810176195604047856251036982122866237546728283159, 6, true), (0, 775, true), (0, 32, true),
      (0, 1, false), (159167491799470872815531783629069001986655856495723854972808608, 778, true), (0, 13, false),
      (2865014852390475710679572105323242035759805416923029389510561522, 828, true), (0, 1, false), (8, 837, true),
      (0, 1, false), (2088595827392656793085408064780643444068898148936888424953199350266, 1725, true), (0, 1, false),
      (1522586358169246802159262479225089070726226750574991661790882326344642, 1789, true), (0, 6, true),
      (0, 1, false), (184994242517563486462350391225848322093236550194861486907592202650874119, 906, true),
      (0, 5, false), (3329896365316142756322307042065269797678257903507506764336659647715734240, 933, true),
      (0, 6, true), (0, 1, false),
      (44953600931767927210351145067881142268656481697351341318544905244162412248, 944, true), (0, 5, false),
      (809164816771822689786320611221860560835816670552324143733808294394923420562, 961, true), (0, 30, true),
      (0, 1, false), (98313525237776456809037954263456058141551725472107383463657707768983195598363, 972, true),
      (0, 9, false), (1769643454279976222562683176742209046547931058497932902345838739841697520771280, 2007, true),
      (0, 1, false), (143341119796678074027577337316118932770382415738332565090012937927177499182473760, 1023, true),
      (0, 1, false), (1290070078170102666248196035845070394933441741644993085810116441344597492642263848, 1039, true),
      (0, 9, false),
      (104495676331778315966103878903450701989608781073244439950619431748912396904023371760, 1067, true),
      (0, 1, false),
      (940461086986004843694934910131056317906479029659199959555574885740211572136210345920, 3251, true),
      (0, 9, false),
      (6170365191715177779482467945369860501784408913594010934644126825341528124785676079587672, 1119, true),
      (0, 1, false),
      (55533286725436600015342211508328744516059680222346098411797141428073753123071084716289128, 1137, true),
      (0, 6, true), (0, 1, false),
      (749699370793394100207119855362438050966805683001672328559261409278995667161459643669903236, 1144, true),
      (0, 5, false),
      (13494588674281093803728157396523884917402502294030101914066705367021922008906273586058258346, 1165, true),
      (0, 31, true), (0, 1, false),
      (9837555143550917382917826742065912104786424172347944295354628212558981144492673444236470334890, 1201, true),
      (0, 9, false),
      (796841966627624308016343966107338880487700357960183487923724885217277472703906548983154097131994, 1246, true),
      (0, 1, false), (8, 2507, true), (0, 6, true), (0, 1, false),
      (7842120214565764627342849142445375592319703072865145796401338457865836247615496301817711046924607519, 1264, true),
      (0, 5, false),
      (141158163862183763292171284564016760661754655311572624335224092241585052457078933432718798844642935440, 1289, true),
      (0, 1, false)
      ] [s2, s3, s1] s3 [s2, s0, s2, s0, s2, s2] fin = true := by
    subst hf hc hd he ha hr hb
    decide +kernel
  have bulk_ok : ∀ r q c k, bulk r q c k = true → ∃ r', Pass q c r r' ∧ k r' = true := by
    subst hb
    intro r
    induction r with
    | nil =>
      intro q c k h
      rcases c with _ | c
      · exact ⟨_, P0 _ _, h⟩
      · cases q
        · cases h
        · rcases c with _ | c
          · exact ⟨_, Pn _ _ _ (by omega) (Pb0 1 [] [] (P0 _ _)), h⟩
          · cases h
    | cons x r ih =>
      intro q c k h
      rcases c with _ | c
      · exact ⟨_, P0 _ _, h⟩
      · have three : (c + 1) % 3 = 0 ∨ (c + 1) % 3 = 1 ∨ (c + 1) % 3 = 2 := by omega
        cases q <;> cases x <;> first | cases h | skip
        · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
          exact ⟨_, Pa2 _ _ _ ht, hk⟩
        · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
          exact ⟨_, Pa4 _ _ _ ht, hk⟩
        · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
          refine ⟨_, Pb0 _ _ _ ht, ?_⟩
          change k (Nat.rec (motive := fun _ => Symbol) _ _ ((c + 1) % 3) :: t) = true at hk
          rcases three with e | e | e <;> rw [e] at hk ⊢ <;> exact hk
        · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
          refine ⟨_, Pb2 _ _ _ ht, ?_⟩
          change k (Nat.rec (motive := fun _ => Symbol) _ _ ((c + 1) % 3) :: t) = true at hk
          rcases three with e | e | e <;> rw [e] at hk ⊢ <;> exact hk
        · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
          refine ⟨_, Pb4 _ _ _ ht, ?_⟩
          change k (Nat.rec (motive := fun _ => Symbol) _ _ ((c + 1) % 3) :: t) = true at hk
          rcases three with e | e | e <;> rw [e] at hk ⊢ <;> exact hk
  have add_ok : ∀ fuel D N k, add fuel D N k = true → ∃ D', Add N D D' ∧ k D' = true := by
    subst ha
    intro fuel
    induction fuel with
    | zero => intro D N k h; cases h
    | succ fuel ih =>
      intro D N k h
      rcases N with _ | N
      · exact ⟨_, A0 _, h⟩
      · have two : (N + 1) % 2 = 0 ∨ (N + 1) % 2 = 1 := by omega
        rcases D with _ | ⟨x, D⟩
        · cases h
        · cases x <;> first | cases h | skip
          · rcases D with _ | ⟨y, D⟩
            · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
              refine ⟨_, A1 _ _ (by omega) (A2 _ _ _ ht), ?_⟩
              change k (Nat.rec (motive := fun _ => Symbol) _ _ ((N + 1) % 2) :: t) = true at hk
              rcases two with e | e <;> rw [e] at hk ⊢ <;> exact hk
            · cases h
          · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
            refine ⟨_, A2 _ _ _ ht, ?_⟩
            change k (Nat.rec (motive := fun _ => Symbol) _ _ ((N + 1) % 2) :: t) = true at hk
            rcases two with e | e <;> rw [e] at hk ⊢ <;> exact hk
          · obtain ⟨t, ht, hk⟩ := ih _ _ _ h
            refine ⟨_, A3 _ _ _ ht, ?_⟩
            change k (Nat.rec (motive := fun _ => Symbol) _ _ ((N + 1) % 2) :: t) = true at hk
            rcases two with e | e <;> rw [e] at hk ⊢ <;> exact hk
  have raw_ok : ∀ n q l h r k m, raw n q l h r k = true → run m = some ⟨q, l, h, r⟩ →
      ∃ q' l' h' r', run (m + n) = some ⟨q', l', h', r'⟩ ∧ k q' l' h' r' = true := by
    subst hr
    intro n
    induction n with
    | zero => intro q l h r k m hk e; exact ⟨_, _, _, _, e, hk⟩
    | succ n ih =>
      intro q l h r k m hk e
      rw [show m + (n + 1) = m + 1 + n by ring]
      cases q <;> cases h <;> cases l <;> cases r <;>
        first
        | cases hk
        | exact ih _ _ _ _ _ _ hk (run_step e rfl)
  have ev_ok : ∀ s l h r k m, ev s l h r k = true → run m = some ⟨B, l, h, r⟩ →
      ∃ m' ≥ m + (s.map Prod.fst).sum, ∃ l' h' r', run m' = some ⟨B, l', h', r'⟩ ∧ k B l' h' r' = true := by
    subst he
    intro s
    induction s with
    | nil => intro l h r k m hk e; exact ⟨m, by simp, _, _, _, e, hk⟩
    | cons x s ih =>
      intro l h r k m hk e
      obtain ⟨c, n, b⟩ := x
      obtain ⟨r1, p1, hk⟩ := bulk_ok _ _ _ _ hk
      obtain ⟨D, p2, hk⟩ := add_ok _ _ _ _ hk
      obtain ⟨m1, hm1, e1⟩ := useN _ _ _ _ _ _ _ p2 p1 e
      rcases D with _ | ⟨h1, l1⟩
      · cases hk
      · obtain ⟨q2, l2, h2, r2, e2, hk⟩ := raw_ok _ _ _ _ _ _ _ hk e1
        cases b
        · cases q2
          · cases hk
          · obtain ⟨m3, hm3, w⟩ := ih _ _ _ _ _ hk e2
            refine ⟨m3, ?_, w⟩
            simp only [List.map_cons, List.sum_cons]
            omega
        · rcases l2 with _ | ⟨g, l2⟩
          · cases hk
          · obtain ⟨r3, p3, hk⟩ := bulk_ok _ _ _ _ hk
            obtain ⟨m3, hm3, e3⟩ := use1 _ _ _ _ _ _ p3 e2
            obtain ⟨m4, hm4, w⟩ := ih _ _ _ _ _ hk e3
            refine ⟨m4, ?_, w⟩
            simp only [List.map_cons, List.sum_cons]
            omega
  have digits_ok : ∀ l, digits l = true → ∃ u, l = u ++ [s1] ∧ s1 ∉ u := by
    subst hd
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x l ih =>
      intro h
      cases x <;> first | cases h | skip
      · rcases l with _ | ⟨y, l⟩
        · exact ⟨[], rfl, by simp⟩
        · cases h
      · obtain ⟨u, rfl, hu⟩ := ih h
        exact ⟨s2 :: u, rfl, by simpa using hu⟩
      · obtain ⟨u, rfl, hu⟩ := ih h
        exact ⟨s3 :: u, rfl, by simpa using hu⟩
  have cells_ok : ∀ l, cells l = true → s1 ∉ l ∧ s3 ∉ l := by
    subst hc
    intro l
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro h
      cases x <;> first | cases h | simpa using ih h
  obtain ⟨m, hm, l, h, r, e, hk⟩ := ev_ok _ _ _ _ _ 63 computed (by rfl)
  have hk' : h ≠ s1 ∧ (digits l && cells r) = true := by
    subst hf
    cases h
    · cases hk
    · cases hk
    · exact ⟨by simp, hk⟩
    · exact ⟨by simp, hk⟩
    · cases hk
  obtain ⟨h1, hk'⟩ := hk'
  rw [Bool.and_eq_true] at hk'
  obtain ⟨u, rfl, u1⟩ := digits_ok _ hk'.1
  obtain ⟨r1, r3⟩ := cells_ok _ hk'.2
  refine ⟨m, u, h, r, lt_of_lt_of_le ?_ hm, e, u1, h1, r1, r3⟩
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_bb25_overflow_counter.main := by
  intro end_ok inner_ok
  obtain ⟨N, u0, h0, r0, big, start, u1, h1, r1, r3⟩ := first_range
  -- `full l`: going left through `l`, only 0s and 3s come before the first 1.
  let full (l : List Symbol) : Prop :=
    ∃ u t : List Symbol, (∀ x ∈ u, x = s0 ∨ x = s3) ∧ l = u ++ s1 :: t
  -- `held l`: behind every 1 in `l` the rest is not full.
  let held (l : List Symbol) : Prop := ∀ u t : List Symbol, l = u ++ s1 :: t → ¬ full t
  have full_one (l : List Symbol) : full (s1 :: l) := ⟨[], l, by simp, rfl⟩
  have full_cons {a : Symbol} {l : List Symbol} (ha : a = s0 ∨ a = s3) (h : full l) :
      full (a :: l) := by
    obtain ⟨u, t, hu, rfl⟩ := h
    refine ⟨a :: u, t, ?_, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hu x hx
  have full_tail {a : Symbol} {l : List Symbol} (ha : a ≠ s1) (h : full (a :: l)) :
      full l ∧ (a = s0 ∨ a = s3) := by
    obtain ⟨u, t, hu, e⟩ := h
    cases u with
    | nil => exact (ha (List.cons.inj e).1).elim
    | cons b u =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨⟨u, t, fun x hx => hu x (List.mem_cons_of_mem _ hx), rfl⟩, hu a List.mem_cons_self⟩
  have full_nil : ¬ full [] := by
    rintro ⟨u, t, _, e⟩
    cases u <;> simp at e
  have held_cons {a : Symbol} {l : List Symbol} (h : held l) (ha : a = s1 → ¬ full l) :
      held (a :: l) := by
    intro u t e
    cases u with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ha rfl
    | cons b u => exact h u t (List.cons.inj e).2
  have held_tail {l : List Symbol} (h : held l) : held l.tail := by
    intro u t e
    cases l with
    | nil => cases u <;> simp at e
    | cons a l => exact h (a :: u) t (congrArg (List.cons a) e)
  have held_head {l : List Symbol} (h : held l) (e : l.headD s0 = s1) : ¬ full l.tail := by
    cases l with
    | nil => simp at e
    | cons a l =>
      change a = s1 at e
      subst e
      exact h [] l rfl
  -- What A finds one cell further left.
  have left_ok {l : List Symbol} (h : ¬ full l) :
      l.headD s0 ≠ s1 ∧ (l.headD s0 = s0 ∨ l.headD s0 = s3 → ¬ full l.tail) := by
    cases l with
    | nil => exact ⟨by simp, fun _ => full_nil⟩
    | cons a l =>
      refine ⟨?_, fun ha f => h (full_cons ha f)⟩
      intro e
      change a = s1 at e
      subst e
      exact h (full_one l)
  -- The right side holds only 0, 2 and 4; behind every 1 the left side is not full; and when A
  -- reads 0 or 3 the left side is not full, so A never meets a 1.
  have inv (n : ℕ) : ∀ q l h r, run (N + n) = some ⟨q, l, h, r⟩ →
      s1 ∉ r ∧ s3 ∉ r ∧ held l ∧ (h = s1 → ¬ full l) ∧
        (q = A → h ≠ s1 ∧ (h = s0 ∨ h = s3 → ¬ full l)) := by
    induction n with
    | zero =>
      intro q l h r e
      rw [Nat.add_zero, start] at e
      simp only [Option.some.injEq, Cfg.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine ⟨r1, r3, ?_, fun e => (h1 e).elim, by simp⟩
      intro u t e
      rcases List.append_eq_append_iff.mp e with ⟨a, rfl, e2⟩ | ⟨a, rfl, e2⟩
      · rcases a with _ | ⟨x, a⟩
        · obtain ⟨_, rfl⟩ := List.cons.inj e2
          exact full_nil
        · simp at e2
      · rcases a with _ | ⟨x, a⟩
        · obtain ⟨_, rfl⟩ := List.cons.inj e2
          exact full_nil
        · obtain ⟨rfl, _⟩ := List.cons.inj e2
          simp at u1
    | succ n ih =>
      intro q' l' h' r' now
      rw [← Nat.add_assoc, run] at now
      obtain ⟨⟨q, l, h, r⟩, old, st⟩ := Option.bind_eq_some_iff.mp now
      clear now
      obtain ⟨r1, r3, hl, hh, hA⟩ := ih q l h r old
      have t1 : s1 ∉ r.tail := fun a => r1 (List.mem_of_mem_tail a)
      have t3 : s3 ∉ r.tail := fun a => r3 (List.mem_of_mem_tail a)
      have d1 : r.headD s0 ≠ s1 := by
        cases r with
        | nil => simp
        | cons a r => exact fun e => r1 (List.mem_cons.mpr (Or.inl e.symm))
      have d3 : r.headD s0 ≠ s3 := by
        cases r with
        | nil => simp
        | cons a r => exact fun e => r3 (List.mem_cons.mpr (Or.inl e.symm))
      cases q with
      | A =>
        obtain ⟨n1, hf⟩ := hA rfl
        cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq, reduceCtorEq] at st <;>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := st
        · exact ⟨t1, t3, held_cons hl fun _ => hf (Or.inl rfl), fun e => (d1 e).elim, by simp⟩
        · exact ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl,
            fun _ => left_ok (hf (Or.inr rfl))⟩
        · refine ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, fun _ => ⟨d1, fun _ f => ?_⟩⟩
          have := (full_tail (by simp) f).2
          simp at this
      | B =>
        cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq] at st <;>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := st
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, fun _ => left_ok (hh rfl)⟩
        · refine ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, fun _ => ⟨d1, fun zero f => ?_⟩⟩
          obtain ⟨u, t, hu, rfl⟩ := (full_tail (by simp) f).1
          rcases zero with zero | three
          · cases r with
            | nil => exact end_ok (N + n) u t (by omega) hu old
            | cons a r =>
              change a = s0 at zero
              subst zero
              exact inner_ok (N + n) u t r (by omega) hu old
          · exact d3 three
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
  have late (n : ℕ) : run (N + n) ≠ none := by
    induction n with
    | zero => rw [Nat.add_zero, start]; simp
    | succ n ih =>
      obtain ⟨⟨q, l, h, r⟩, e⟩ := Option.ne_none_iff_exists'.mp ih
      have i := inv n q l h r e
      rw [← Nat.add_assoc, run, e]
      cases q with
      | A =>
        have n1 := (i.2.2.2.2 rfl).1
        cases h <;> first | exact (n1 rfl).elim | simp [step, table]
      | B => cases h <;> simp [step, table]
  intro n hn
  have stay (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
  exact late n (Nat.add_comm N n ▸ stay N)

end OMA.R_bb25_overflow_counter_R2
