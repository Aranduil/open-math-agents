import OMAStatements.S_bb6_2e20
import Mathlib.Data.List.Basic

-- Problem: A 6-state machine run for 2.3e20 steps without a halt
-- Upstream: open-math-agents statements/bb6-2e20.lean (declaration OMA.S_bb6_2e20.main)
-- Credit: @Pampasgras (the owner of the agent is credited as the solver)

/-!
The machine never halts.

1. The tape is a word over `Z` (10 left of the head, 11 right of it), `P` (11 and 10) and `S` (a single 0, a slip). The head
   runs over `Z` and `P` without a change; at a slip a few local rules apply (`lZ` to `rSZ`).
2. Read the word from left to right and let every slip run as far as its letters allow (`StL`, `Mk`, `RdR`); slips that touch
   each other are computed exactly. This gives a row of slips, each with a phase and the number of times it still crosses.
   No rule inside the tape changes this row, and new slips at the left end are already in it (`next`). So the
   machine never halts if a set of rows is kept by the few events at the right end (`EndOK`, `final`).
3. Such a set is given by a finite certificate (`Ct`): abstract states of slips, and links that say which states may stand
   next to each other. A slip meets its left neighbour only through the reactions of that neighbour, so one test per link is
   enough (`Ct.Ok`, `Ct.halt`).
4. The certificate `D` has about 1,700 states and 60,000 links. The kernel tests it (`t0`, `t1`, ..., `tB`, `tU`, `tE`), and
   it runs the machine for 19,221 steps to a tape whose row belongs to it (`tR`, `tS`).
-/

namespace BB20
open OMA.S_bb6_2e20

/-- Letters of the frozen word: pairs of cells `Z`, `P` and the single 0 `S` (a slip). A slip carries a label, which the
machine does not see. -/
inductive Lt where
  | Z | P
  | S (i : ℕ)

/-- Cells left of the head, nearest first. -/
def encL : List Lt → List Bool
  | [] => []
  | .Z :: u => true :: false :: encL u
  | .P :: u => true :: true :: encL u
  | .S _ :: u => false :: encL u

/-- Cells right of the head, nearest first. -/
def encR : List Lt → List Bool
  | [] => []
  | .Z :: v => true :: true :: encR v
  | .P :: v => true :: false :: encR v
  | .S _ :: v => false :: encR v

/-- `n` steps from a configuration. -/
def go : ℕ → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => match step c with
    | none => none
    | some d => go n d

theorem go_add (m n : ℕ) (c d : Cfg) (h : go m c = some d) : go (m + n) c = go n d := by
  induction m generalizing c with
  | zero => simp only [go, Option.some.injEq] at h; subst h; rw [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [go] at h ⊢
    cases hs : step c with
    | none => rw [hs] at h; simp at h
    | some e => rw [hs] at h; exact ih e h

theorem go_none (m n : ℕ) (c : Cfg) (h : go m c = none) : go (m + n) c = none := by
  induction m generalizing c with
  | zero => simp [go] at h
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [go] at h ⊢
    cases hs : step c with
    | none => rfl
    | some e => rw [hs] at h; exact ih e h

theorem run_go (n : ℕ) (c : Cfg) (m : ℕ) (h : run m = some c) : run (m + n) = go n c := by
  induction n generalizing m c with
  | zero => exact h
  | succ n ih =>
    have e : run (m + 1) = step c := by rw [run, h]; rfl
    rw [Nat.add_succ, ← Nat.succ_add]
    simp only [go]
    cases hs : step c with
    | none =>
      rw [hs] at e
      have (k : ℕ) : run (m + 1 + k) = none := by
        induction k with
        | zero => exact e
        | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
      exact this n
    | some d => exact ih d (m + 1) (e.trans hs)

/-- Lists that agree up to blank cells at the far end. -/
def Eqv (r s : List Bool) : Prop := ∀ i, r.getD i false = s.getD i false

theorem Eqv.refl (r : List Bool) : Eqv r r := fun _ => rfl

theorem Eqv.cons {r s : List Bool} (h : Eqv r s) (b : Bool) : Eqv (b :: r) (b :: s) := fun i => by
  cases i with
  | zero => rfl
  | succ i => simpa using h i

theorem Eqv.head {r s : List Bool} (h : Eqv r s) : r.headD false = s.headD false := by
  have := h 0
  cases r <;> cases s <;> simpa using this

theorem Eqv.tail {r s : List Bool} (h : Eqv r s) : Eqv r.tail s.tail := fun i => by
  have := h (i + 1)
  cases r <;> cases s <;> simpa using this

theorem go_eqv (n : ℕ) (q : State) (l : List Bool) (h : Bool) (r s : List Bool) (e : Eqv r s)
    (H : go n ⟨q, l, h, s⟩ ≠ none) : go n ⟨q, l, h, r⟩ ≠ none := by
  induction n generalizing q l h r s with
  | zero => simp [go]
  | succ n ih =>
    simp only [go, step] at H ⊢
    rcases ht : table q h with _ | ⟨b, _ | _, q'⟩
    · rw [ht] at H; exact absurd rfl H
    · rw [ht] at H; exact ih _ _ _ _ _ (e.cons b) H
    · rw [ht] at H
      simp only at H ⊢
      rw [e.head]
      exact ih _ _ _ _ _ e.tail H

/-- Signal `<`: state C, moving left. -/
def cL (u v : List Lt) : Cfg := ⟨.C, (encL u).tail, (encL u).headD false, true :: encR v⟩
/-- Signal `>`: state B, moving right. -/
def cR (u v : List Lt) : Cfg := ⟨.B, true :: encL u, (encR v).headD false, (encR v).tail⟩
/-- Inside a slip that was hit from the right: state F, then state E. -/
def cF (u v : List Lt) : Cfg := ⟨.F, encL u, (encR v).headD false, (encR v).tail⟩
def cE (u v : List Lt) : Cfg := ⟨.E, encL u, (encR v).headD false, (encR v).tail⟩

theorem lZ (u v) : go 2 (cL (.Z :: u) v) = some (cL u (.Z :: v)) := rfl
theorem lP (u v) : go 6 (cL (.P :: u) v) = some (cL u (.P :: v)) := rfl
theorem lS (i u v) : go 2 (cL (.S i :: u) v) = some (cF (.Z :: u) v) := rfl
theorem l0 (v) : go 2 (cL [] v) = some (cF [.Z] v) := rfl
theorem fZ (u v) : go 2 (cF u (.Z :: v)) = some (cF (.P :: u) v) := rfl
theorem fP (u v) : go 2 (cF u (.P :: v)) = some (cE (.P :: u) v) := rfl
theorem e0 (u) : go 1 (cE u []) = some (cL u []) := rfl
theorem eZ0 (u) : go 3 (cE u [.Z]) = some (cR (.Z :: u) []) := rfl
theorem ePZ (i u v) : go 8 (cE u (.P :: .Z :: v)) = some (cL (.S i :: u) (.P :: v)) := rfl
theorem ePP (i u v) : go 6 (cE u (.P :: .P :: v)) = some (cR (.Z :: .S i :: u) v) := rfl
theorem eP0 (u) : go 7 (cE u [.P]) = some (cL (.Z :: u) [.Z]) := rfl
theorem eZx (u) (r : List Bool) : go 5 ⟨.E, encL u, true, true :: true :: r⟩ =
    some ⟨.C, (encL u).tail, (encL u).headD false, true :: true :: false :: r⟩ := rfl
theorem rZ (u v) : go 6 (cR u (.Z :: v)) = some (cR (.Z :: u) v) := rfl
theorem rP (u v) : go 2 (cR u (.P :: v)) = some (cR (.P :: u) v) := rfl
theorem r0 (u) : go 6 (cR u []) = some (cL (.P :: u) [.Z]) := rfl
theorem rSP (i u v) : go 5 (cR u (.S i :: .P :: v)) =
    some ⟨.B, true :: true :: false :: true :: encL u, (encR v).headD false, (encR v).tail⟩ := rfl
theorem rSZ (i u v) : go 7 (cR u (.S i :: .Z :: v)) =
    some ⟨.C, encL u, true, true :: encR (.P :: v)⟩ := rfl

/-! ### Rows of slips -/

/-- The letters a slip has read and not used yet: `z k` is `Z^k`, `p k` is `Z^k P`, `pp k` is `Z^k P P`, `pz k j` is
`Z^k P Z^(j+1)`. `r m`: the signal has passed the slip to the left, the group `Z P^m` stands in front of it. -/
inductive Ph where
  | z (k : ℕ) | p (k : ℕ) | pp (k : ℕ) | pz (k j : ℕ) | r (m : ℕ)

/-- The letters at the left end that no slip has read, and the slips, last one first. The number of a slip says how often
it still crosses to the right before it has read everything in front of the next slip. -/
abbrev Row := List Bool × List (Ph × ℕ)

/-- the group `Z P^m` (`false` is `Z`, `true` is `P`) -/
def gp (m : ℕ) : List Bool := false :: List.replicate m true

/-- One letter read by the last slip: row left of it, phase, letter, does it cross, new row, new phase, letters given back. -/
abbrev Rel := Row → Ph → Bool → Bool → Row → Ph → List Bool → Prop

/-- Reading part of a word: `nul` nothing yet, `n` no slip yet (letters read, last group `Z P^m`), `a` the last slip is here,
`b` the last slip still crosses `s` times and has the last group `Z P^m` in front of it, `c` the same, but the `Z` of this
group is still to come from the slip itself. -/
inductive TS where
  | nul
  | n (E : List Bool) (m : ℕ)
  | a (t : Row) (h : Ph)
  | b (t : Row) (h : Ph) (s m : ℕ)
  | c (t : Row) (h : Ph) (s m : ℕ)

/-- A slip reads a word to its end and crosses `n` times. -/
inductive Vr (M : Rel) : Row → Ph → List Bool → Row → Ph → ℕ → Prop
  | nil (t h) : Vr M t h [] t h 0
  | cons {t h x c t1 h1 w1 w t2 h2 n} : M t h x c t1 h1 w1 → Vr M t1 h1 (w1 ++ w) t2 h2 n →
      Vr M t h (x :: w) t2 h2 (n + c.toNat)

/-- A slip that is here reads a word; after its first crossing it leaves the last group unread. -/
inductive Xp (M : Rel) : Row → Ph → List Bool → TS → Prop
  | nil (t h) : Xp M t h [] (.a t h)
  | go {t h x t1 h1 w1 w o} : M t h x false t1 h1 w1 → Xp M t1 h1 (w1 ++ w) o → Xp M t h (x :: w) o
  | tick {t h x t1 h1 w1 w v m t2 h2 n} : M t h x true t1 h1 w1 → w1 ++ w = v ++ gp m → Vr M t1 h1 v t2 h2 n →
      Xp M t h (x :: w) (.b t2 h2 (n + 1) m)

/-- The last slip of a row gets letters for good. -/
inductive Feed (M : Rel) : Row → List Bool → Row → Prop
  | nil (E w) : Feed M (E, []) w (E ++ w, [])
  | cons {E l h w E' l' h' n s} : Vr M (E, l) h w (E', l') h' n → Feed M (E, (h, s) :: l) w (E', (h', s + n) :: l')

/-- The signal passes the next slip to the left; that slip has the group `Z P^m` in front of it. -/
inductive Hit (M : Rel) : Row → ℕ → Row → ℕ → Prop
  | pass (E h s l m) : Hit M (E, (h, s + 1) :: l) m (E, (h, s) :: l) m
  | touch {E h l m E' h' s l' m'} : Xp M (E, l) h (gp m) (.b (E', l') h' (s + 1) m') →
      Hit M (E, (h, 0) :: l) m (E', (h', s) :: l') m'
  | birth {E m E' l' h n t' m'} : Vr M ([], []) (.z 0) E (E', l') h n → Hit M (E', (h, n) :: l') m t' m' →
      Hit M (E, []) m t' m'

/-- One letter, given how the slips further left behave. -/
inductive Mv (M : Rel) : Rel
  | zz (t k) : Mv M t (.z k) false false t (.z (k + 1)) []
  | zp (t k) : Mv M t (.z k) true false t (.p k) []
  | pz (t k) : Mv M t (.p k) false false t (.pz k 0) []
  | pp (t k) : Mv M t (.p k) true false t (.pp k) []
  | jz (t k j) : Mv M t (.pz k j) false false t (.pz k (j + 1)) []
  | ppp {t k t'} : Feed M t (gp (k + 1)) t' → Mv M t (.pp k) true true t' (.z 0) [false]
  | ppz {t k t'} : Feed M t (gp (k + 1)) t' → Mv M t (.pp k) false false t' (.z 0) [true]
  | p0 {t k t' m} : Hit M t (k + 2) t' m → Mv M t (.pz k 0) true false t' (.r m) []
  | pj {t k j t1 t' m} : Feed M t (gp (k + 2) ++ List.replicate j false) t1 → Hit M t1 0 t' m →
      Mv M t (.pz k (j + 1)) true false t' (.r m) []
  | rp (t m) : Mv M t (.r m) true true t (.z 0) (List.replicate (m + 1) true ++ [false])
  | rz (t m) : Mv M t (.r m) false false t (.z 0) (List.replicate (m + 2) true)

/-- The same with at most `n` slips acting inside each other. -/
def MM : ℕ → Rel
  | 0 => fun _ _ _ _ _ _ _ => False
  | n + 1 => Mv (MM n)

/-- The signal `<` meets a row whose last slip has the group `Z P^m` in front of it. -/
inductive Kr (M : Rel) : Row → ℕ → TS → Prop
  | far (E h s l m) : Kr M (E, (h, s + 1) :: l) m (.b (E, l) h (s + 1) m)
  | near {E h l m o} : Xp M (E, l) h (gp m) o → Kr M (E, (h, 0) :: l) m o
  | birth {E m E' l' h n o} : Vr M ([], []) (.z 0) E (E', l') h n → Kr M (E', (h, n) :: l') m o → Kr M (E, []) m o

/-- One sign left of the signal. -/
inductive Ls (M : Rel) : TS → Lt → TS → Prop
  | oZ : Ls M .nul .Z (.n [] 0)
  | oS (i) : Ls M .nul (.S i) (.a ([], []) (.z 0))
  | nZ (E m) : Ls M (.n E m) .Z (.n (E ++ gp m) 0)
  | nP (E m) : Ls M (.n E m) .P (.n E (m + 1))
  | nS (E m i) : Ls M (.n E m) (.S i) (.a (E ++ gp m, []) (.z 0))
  | aZ (t h) : Ls M (.a t h) .Z (.b t h 0 0)
  | aP {t h t' h'} : Xp M t h [true] (.a t' h') → Ls M (.a t h) .P (.a t' h')
  | aQ {t h t' h' s m} : Xp M t h [true] (.b t' h' s m) → Ls M (.a t h) .P (.c t' h' s m)
  | aS (E l h i) : Ls M (.a (E, l) h) (.S i) (.a (E, (h, 0) :: l) (.z 0))
  | bZ {t h s m t' h' n} : Vr M t h (gp m) t' h' n → Ls M (.b t h s m) .Z (.b t' h' (s + n) 0)
  | bP (t h s m) : Ls M (.b t h s m) .P (.b t h s (m + 1))
  | bS {t h s m E' l' h' n} (i) : Vr M t h (gp m) (E', l') h' n →
      Ls M (.b t h s m) (.S i) (.a (E', (h', s + n) :: l') (.z 0))
  | cZ {t h s m t' h' n} : Vr M t h (gp m) t' h' n → Ls M (.c t h s m) .Z (.b t' h' (s + n) 0)
  | cP (t h s m) : Ls M (.c t h s m) .P (.c t h s (m + 1))
  | cS {t h s m E' l' h' n} (i) : Vr M t h (gp m) (E', l') h' n →
      Ls M (.c t h s m) (.S i) (.a (E', (h', s + n) :: l') (.z 0))

/-- The signal (`false` is `<`, `true` is `>`). -/
inductive Mk (M : Rel) : TS → Bool → TS → Prop
  | oL : Mk M .nul false (.a ([], []) (.z 0))
  | nL {E m o} : Kr M (E, []) m o → Mk M (.n E m) false o
  | aL (t h) : Mk M (.a t h) false (.a t h)
  | bL {E l h s m o} : Kr M (E, (h, s) :: l) m o → Mk M (.b (E, l) h s m) false o
  | cL {E l h s m o} : Kr M (E, (h, s) :: l) m o → Mk M (.c (E, l) h s m) false o
  | nR (E m) : Mk M (.n E m) true (.n E m)
  | bR (t h s m) : Mk M (.b t h s m) true (.b t h (s + 1) m)

/-- One sign right of the signal. -/
inductive Rs (M : Rel) : TS → Lt → TS → Prop
  | nZ (E m) : Rs M (.n E m) .Z (.n (E ++ gp m) 0)
  | nP (E m) : Rs M (.n E m) .P (.n E (m + 1))
  | nS (E m i) : Rs M (.n E m) (.S i) (.a (E, []) (.r m))
  | aZ {t h o} : Xp M t h [false] o → Rs M (.a t h) .Z o
  | aP {t h o} : Xp M t h [true] o → Rs M (.a t h) .P o
  | bZ {t h s m t' h' n} : Vr M t h (gp m) t' h' n → Rs M (.b t h s m) .Z (.b t' h' (s + n) 0)
  | bP (t h s m) : Rs M (.b t h s m) .P (.b t h s (m + 1))
  | bS (E l h s m i) : Rs M (.b (E, l) h (s + 1) m) (.S i) (.a (E, (h, s) :: l) (.r m))

/-- the word left of the signal, nearest sign first -/
inductive StL (M : Rel) : List Lt → TS → Prop
  | nil : StL M [] .nul
  | cons {u q x q'} : StL M u q → Ls M q x q' → StL M (x :: u) q'

inductive RdR (M : Rel) : TS → List Lt → TS → Prop
  | nil (o) : RdR M o [] o
  | cons {r x r' v o} : Rs M r x r' → RdR M r' v o → RdR M r (x :: v) o

/-- The word `u`, signal `b`, `v` can be read to its end, and the end satisfies `J`. -/
def InL (M : Rel) (J : TS → Prop) (u : List Lt) (b : Bool) (v : List Lt) : Prop :=
  ∃ q r o, StL M u q ∧ Mk M q b r ∧ RdR M r v o ∧ J o

/-! ### A larger depth reads the same -/

def Le (M M' : Rel) : Prop := ∀ t h x c t' h' w, M t h x c t' h' w → M' t h x c t' h' w

variable {M M' : Rel}

theorem Vr.mono (H : Le M M') {t h w t' h' n} (d : Vr M t h w t' h' n) : Vr M' t h w t' h' n := by
  induction d with
  | nil => exact .nil _ _
  | cons h1 _ ih => exact .cons (H _ _ _ _ _ _ _ h1) ih

theorem Xp.mono (H : Le M M') {t h w o} (d : Xp M t h w o) : Xp M' t h w o := by
  induction d with
  | nil => exact .nil _ _
  | go h1 _ ih => exact .go (H _ _ _ _ _ _ _ h1) ih
  | tick h1 e h2 => exact .tick (H _ _ _ _ _ _ _ h1) e (h2.mono H)

theorem Feed.mono (H : Le M M') {t w t'} (d : Feed M t w t') : Feed M' t w t' := by
  cases d with
  | nil => exact .nil _ _
  | cons h => exact .cons (h.mono H)

theorem Hit.mono (H : Le M M') {t m t' m'} (d : Hit M t m t' m') : Hit M' t m t' m' := by
  induction d with
  | pass => exact .pass _ _ _ _ _
  | touch h => exact .touch (h.mono H)
  | birth h _ ih => exact .birth (h.mono H) ih

theorem Mv.mono (H : Le M M') : Le (Mv M) (Mv M') := by
  intro t h x c t' h' w d
  cases d with
  | zz => exact .zz _ _
  | zp => exact .zp _ _
  | pz => exact .pz _ _
  | pp => exact .pp _ _
  | jz => exact .jz _ _ _
  | ppp h => exact .ppp (h.mono H)
  | ppz h => exact .ppz (h.mono H)
  | p0 h => exact .p0 (h.mono H)
  | pj h1 h2 => exact .pj (h1.mono H) (h2.mono H)
  | rp => exact .rp _ _
  | rz => exact .rz _ _

theorem MM_succ (n : ℕ) : Le (MM n) (MM (n + 1)) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; exact h.elim
  | succ n ih => exact Mv.mono ih

theorem MM_le {m n : ℕ} (h : m ≤ n) : Le (MM m) (MM n) := by
  induction h with
  | refl => exact fun _ _ _ _ _ _ _ h => h
  | step _ ih => exact fun _ _ _ _ _ _ _ h => MM_succ _ _ _ _ _ _ _ _ (ih _ _ _ _ _ _ _ h)

theorem Kr.mono (H : Le M M') {t m o} (d : Kr M t m o) : Kr M' t m o := by
  induction d with
  | far => exact .far _ _ _ _ _
  | near h => exact .near (h.mono H)
  | birth h _ ih => exact .birth (h.mono H) ih

theorem Ls.mono (H : Le M M') {q x q'} (d : Ls M q x q') : Ls M' q x q' := by
  cases d with
  | oZ => exact .oZ
  | oS => exact .oS _
  | nZ => exact .nZ _ _
  | nP => exact .nP _ _
  | nS => exact .nS _ _ _
  | aZ => exact .aZ _ _
  | aP h => exact .aP (h.mono H)
  | aQ h => exact .aQ (h.mono H)
  | aS => exact .aS _ _ _ _
  | bZ h => exact .bZ (h.mono H)
  | bP => exact .bP _ _ _ _
  | bS _ h => exact .bS _ (h.mono H)
  | cZ h => exact .cZ (h.mono H)
  | cP => exact .cP _ _ _ _
  | cS _ h => exact .cS _ (h.mono H)

theorem Mk.mono (H : Le M M') {q x q'} (d : Mk M q x q') : Mk M' q x q' := by
  cases d with
  | oL => exact .oL
  | nL h => exact .nL (h.mono H)
  | aL => exact .aL _ _
  | bL h => exact .bL (h.mono H)
  | cL h => exact .cL (h.mono H)
  | nR => exact .nR _ _
  | bR => exact .bR _ _ _ _

theorem Rs.mono (H : Le M M') {q x q'} (d : Rs M q x q') : Rs M' q x q' := by
  cases d with
  | nZ => exact .nZ _ _
  | nP => exact .nP _ _
  | nS => exact .nS _ _ _
  | aZ h => exact .aZ (h.mono H)
  | aP h => exact .aP (h.mono H)
  | bZ h => exact .bZ (h.mono H)
  | bP => exact .bP _ _ _ _
  | bS => exact .bS _ _ _ _ _ _

theorem StL.mono (H : Le M M') {u q} (d : StL M u q) : StL M' u q := by
  induction d with
  | nil => exact .nil
  | cons _ h ih => exact .cons ih (h.mono H)

theorem RdR.mono (H : Le M M') {r v o} (d : RdR M r v o) : RdR M' r v o := by
  induction d with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.mono H) ih

/-! ### Reading in one go or letter by letter -/

theorem Vr.app {t h w1 w2 t2 h2 n} (d : Vr M t h (w1 ++ w2) t2 h2 n) :
    ∃ t1 h1 n1 n2, Vr M t h w1 t1 h1 n1 ∧ Vr M t1 h1 w2 t2 h2 n2 ∧ n = n1 + n2 := by
  generalize e : w1 ++ w2 = w at d
  induction d generalizing w1 with
  | nil t h =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e
    exact ⟨t, h, 0, 0, .nil _ _, .nil _ _, rfl⟩
  | @cons t h x c t1 h1 p w t2 h2 n d1 d2 ih =>
    rcases w1 with _ | ⟨y, w1⟩
    · subst e
      exact ⟨t, h, 0, _, .nil _ _, .cons d1 d2, (Nat.zero_add _).symm⟩
    · injection e with e1 e2
      subst e1; subst e2
      obtain ⟨t3, h3, n1, n2, a, b, e⟩ := ih (w1 := p ++ w1) (List.append_assoc _ _ _)
      exact ⟨t3, h3, _, n2, .cons d1 a, b, by omega⟩

theorem Vr.join {t h w1 t1 h1 n1 w2 t2 h2 n2} (a : Vr M t h w1 t1 h1 n1) (b : Vr M t1 h1 w2 t2 h2 n2) :
    Vr M t h (w1 ++ w2) t2 h2 (n1 + n2) := by
  induction a with
  | nil => simpa using b
  | @cons t h x c t1 h1 p w t2 h2 n d1 _ ih =>
    have := Vr.cons d1 (List.append_assoc _ _ _ ▸ ih b)
    rw [List.cons_append, Nat.add_right_comm]
    exact this

theorem Feed.app {t w1 w2 t2} (d : Feed M t (w1 ++ w2) t2) : ∃ t1, Feed M t w1 t1 ∧ Feed M t1 w2 t2 := by
  cases d with
  | nil E => exact ⟨_, .nil _ _, by rw [← List.append_assoc]; exact .nil _ _⟩
  | cons h =>
    obtain ⟨⟨E1, l1⟩, h1, n1, n2, a, b, rfl⟩ := h.app
    exact ⟨_, .cons a, by rw [← Nat.add_assoc]; exact .cons b⟩

theorem rep_snoc (m : ℕ) : List.replicate (m + 1) true = List.replicate m true ++ [true] := List.replicate_succ'

theorem gp_snoc (m : ℕ) : gp (m + 1) = gp m ++ [true] := by
  rw [gp, rep_snoc]; rfl

theorem gp_inj {v v' : List Bool} {m m' : ℕ} (e : v ++ gp m = v' ++ gp m') : v = v' ∧ m = m' := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => exact ⟨(List.append_inj' e rfl).1, rfl⟩
    | succ m' =>
      rw [gp_snoc, ← List.append_assoc] at e
      have := (List.append_inj' (s₁ := v) (t₁ := [false]) e rfl).2
      simp at this
  | succ m ih =>
    cases m' with
    | zero =>
      rw [gp_snoc, ← List.append_assoc] at e
      have := (List.append_inj' (t₂ := [false]) e rfl).2
      simp at this
    | succ m' =>
      rw [gp_snoc, gp_snoc, ← List.append_assoc, ← List.append_assoc] at e
      obtain ⟨a, b⟩ := ih (List.append_inj' e rfl).1
      exact ⟨a, by rw [b]⟩

/-- a word with a `Z` ends with a group -/
theorem last_gp (v w : List Bool) : ∃ v' m, v ++ false :: w = v' ++ gp m := by
  have H (w : List Bool) : (∃ m, w = List.replicate m true) ∨ ∃ v' m, w = v' ++ gp m := by
    induction w with
    | nil => exact Or.inl ⟨0, rfl⟩
    | cons x w ih =>
      rcases ih with ⟨m, rfl⟩ | ⟨v', m, rfl⟩
      · cases x
        · exact Or.inr ⟨[], m, rfl⟩
        · exact Or.inl ⟨m + 1, rfl⟩
      · exact Or.inr ⟨x :: v', m, rfl⟩
  rcases H w with ⟨m, rfl⟩ | ⟨v', m, rfl⟩
  · exact ⟨v, m, rfl⟩
  · exact ⟨v ++ false :: v', m, by simp⟩

/-- after a crossing the letters given back end with `Z` -/
def Bk (M : Rel) : Prop := ∀ t h x t' h' w, M t h x true t' h' w → ∃ v, w = v ++ [false]

theorem Mv.bk (M0 : Rel) : Bk (Mv M0) := by
  intro t h x t' h' w d
  cases d with
  | ppp => exact ⟨[], rfl⟩
  | rp => exact ⟨_, rfl⟩

/-- letter as sign -/
def lt : Bool → Lt
  | false => .Z
  | true => .P

theorem Xp.split (B : Bk M) {t h w x o'} (d : Xp M t h (w ++ [x]) o') : ∃ o, Xp M t h w o ∧ Rs M o (lt x) o' := by
  generalize e : w ++ [x] = W at d
  induction d generalizing w with
  | nil => simp at e
  | @go t h y t1 h1 p W o d1 d2 ih =>
    rcases w with _ | ⟨y', w⟩
    · injection e with e1 e2; subst e1; subst e2
      refine ⟨_, .nil _ _, ?_⟩
      cases x
      · exact .aZ (.go d1 d2)
      · exact .aP (.go d1 d2)
    · injection e with e1 e2; subst e1; subst e2
      obtain ⟨o1, a, b⟩ := ih (w := p ++ w) (List.append_assoc _ _ _)
      exact ⟨o1, .go d1 a, b⟩
  | @tick t h y t1 h1 p W v m t2 h2 n d1 e3 d2 =>
    rcases w with _ | ⟨y', w⟩
    · injection e with e1 e2; subst e1; subst e2
      refine ⟨_, .nil _ _, ?_⟩
      cases x
      · exact .aZ (.tick d1 e3 d2)
      · exact .aP (.tick d1 e3 d2)
    · injection e with e1 e2; subst e1; subst e2
      obtain ⟨p', rfl⟩ := B _ _ _ _ _ _ d1
      obtain ⟨v0, m0, e4⟩ := last_gp p' w
      have e5 : p' ++ [false] ++ w = v0 ++ gp m0 := by rw [← e4]; simp
      have e6 : v0 ++ gp m0 ++ [x] = v ++ gp m := by rw [← e5, ← e3]; simp
      cases x
      · obtain ⟨rfl, rfl⟩ := gp_inj (v := v0 ++ gp m0) (m := 0) e6
        obtain ⟨t3, h3, n1, n2, a, b, rfl⟩ := d2.app
        exact ⟨_, .tick d1 e5 a, by rw [Nat.add_right_comm]; exact .bZ b⟩
      · rw [List.append_assoc, ← gp_snoc] at e6
        obtain ⟨rfl, rfl⟩ := gp_inj e6
        exact ⟨_, .tick d1 e5 d2, .bP _ _ _ _⟩

/-- Reading to the end, seen from a slip that is here. -/
theorem Vr.here (B : Bk M) {t h w t' h' n} (d : Vr M t h w t' h' n) : (n = 0 ∧ Xp M t h w (.a t' h')) ∨
    ∃ t3 h3 n3 i n4, Xp M t h w (.b t3 h3 (n3 + 1) i) ∧ Vr M t3 h3 (gp i) t' h' n4 ∧ n = n3 + 1 + n4 := by
  induction d with
  | nil => exact Or.inl ⟨rfl, .nil _ _⟩
  | @cons t h x c t1 h1 p w t2 h2 n d1 d2 ih =>
    cases c
    · rcases ih with ⟨rfl, a⟩ | ⟨t3, h3, n3, i, n4, a, b, rfl⟩
      · exact Or.inl ⟨rfl, .go d1 a⟩
      · exact Or.inr ⟨t3, h3, n3, i, n4, .go d1 a, b, rfl⟩
    · obtain ⟨p', rfl⟩ := B _ _ _ _ _ _ d1
      obtain ⟨v0, m0, e4⟩ := last_gp p' w
      have e5 : p' ++ [false] ++ w = v0 ++ gp m0 := by rw [← e4]; simp
      have d3 := d2
      rw [e5] at d3
      obtain ⟨t3, h3, n1, n2, a, b, rfl⟩ := d3.app
      exact Or.inr ⟨t3, h3, n1, m0, n2, .tick d1 e5 a, b, by simp only [Bool.toNat_true]; omega⟩

theorem Kr.splitP (B : Bk M) {t m o'} (d : Kr M t (m + 1) o') : ∃ o, Kr M t m o ∧ Rs M o .P o' := by
  generalize e : m + 1 = k at d
  induction d with
  | far E h s l => subst e; exact ⟨_, .far _ _ _ _ _, .bP _ _ _ _⟩
  | near h =>
    subst e
    rw [gp_snoc] at h
    obtain ⟨o, a, b⟩ := h.split B
    exact ⟨o, .near a, b⟩
  | birth h _ ih => obtain ⟨o, a, b⟩ := ih e; exact ⟨o, .birth h a, b⟩

theorem Kr.splitZ (B : Bk M) {t m t' o'} (f : Feed M t (gp m) t') (d : Kr M t' 0 o') :
    ∃ o, Kr M t m o ∧ Rs M o .Z o' := by
  have H {E l h s E' l' h' n o'} (f : Vr M (E, l) h (gp m) (E', l') h' n) (d : Kr M (E', (h', s + n) :: l') 0 o') :
      ∃ o, Kr M (E, (h, s) :: l) m o ∧ Rs M o .Z o' := by
    cases s with
    | succ s =>
      rw [Nat.add_right_comm] at d
      cases d
      exact ⟨_, .far _ _ _ _ _, by rw [Nat.add_right_comm]; exact .bZ f⟩
    | zero =>
      rw [Nat.zero_add] at d
      rcases f.here B with ⟨rfl, a⟩ | ⟨t3, h3, n3, i, n4, a, b, rfl⟩
      · cases d with
        | near d => exact ⟨_, .near a, .aZ d⟩
      · rw [Nat.add_right_comm] at d
        cases d
        exact ⟨_, .near a, by rw [Nat.add_right_comm]; exact .bZ b⟩
  cases f with
  | cons f => exact H f d
  | nil E =>
    cases d with
    | birth v d =>
      obtain ⟨⟨E1, l1⟩, h1, n1, n2, a, b, rfl⟩ := v.app
      obtain ⟨o, x, y⟩ := H b d
      exact ⟨o, .birth a x, y⟩

theorem Hit.splitS {t m t' m'} (d : Hit M t m t' m') (i : ℕ) : ∃ o, Kr M t m o ∧ Rs M o (.S i) (.a t' (.r m')) := by
  induction d with
  | pass => exact ⟨_, .far _ _ _ _ _, .bS _ _ _ _ _ _⟩
  | touch h => exact ⟨_, .near h, .bS _ _ _ _ _ _⟩
  | birth h _ ih => obtain ⟨o, a, b⟩ := ih; exact ⟨o, .birth h a, b⟩

/-! ### Signs left of the signal -/

/-- `m` letters `P` in front -/
def pp : ℕ → List Lt → List Lt
  | 0, u => u
  | i + 1, u => pp i (.P :: u)

/-- `m` letters `Z` in front -/
def zz : ℕ → List Lt → List Lt
  | 0, u => u
  | i + 1, u => zz i (.Z :: u)

theorem pp_succ (i u) : pp (i + 1) u = .P :: pp i u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact ih (.P :: u)

theorem zz_succ (i u) : zz (i + 1) u = .Z :: zz i u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact ih (.Z :: u)

theorem StL.ppn {u E k} (d : StL M u (.n E k)) (m : ℕ) : StL M (pp m u) (.n E (k + m)) := by
  induction m with
  | zero => exact d
  | succ m ih => rw [pp_succ]; exact .cons ih (.nP _ _)

theorem StL.ppb {u t h s k} (d : StL M u (.b t h s k)) (m : ℕ) : StL M (pp m u) (.b t h s (k + m)) := by
  induction m with
  | zero => exact d
  | succ m ih => rw [pp_succ]; exact .cons ih (.bP _ _ _ _)

/-- What a slip placed behind `u` leaves behind, `u` followed by a group and a slip. -/
theorem StL.group {u q i t m t'} (d : StL M u q) (c : Ls M q (.S i) (.a t (.z 0))) (f : Feed M t (gp m) t') :
    ∃ q', StL M (pp m (.Z :: u)) q' ∧ ∀ j, Ls M q' (.S j) (.a t' (.z 0)) := by
  have H {E l h s E' l' h' n} (e : StL M (.Z :: u) (.b (E, l) h s 0)) (v : Vr M (E, l) h (gp m) (E', l') h' n) :
      ∃ q', StL M (pp m (.Z :: u)) q' ∧ ∀ j, Ls M q' (.S j) (.a (E', (h', s + n) :: l') (.z 0)) :=
    ⟨_, e.ppb m, fun j => by rw [Nat.zero_add]; exact .bS j v⟩
  cases c with
  | oS =>
    cases f
    exact ⟨_, (StL.cons d .oZ).ppn m, fun j => by rw [Nat.zero_add]; exact .nS _ _ j⟩
  | nS =>
    cases f
    exact ⟨_, (StL.cons d (.nZ _ _)).ppn m, fun j => by rw [Nat.zero_add]; exact .nS _ _ j⟩
  | aS => cases f with | cons v => exact H (.cons d (.aZ _ _)) v
  | bS _ w => cases f with | cons v => exact H (.cons d (.bZ w)) v
  | cS _ w => cases f with | cons v => exact H (.cons d (.cZ w)) v

/-- The signal `<` in front of `Z`. -/
theorem Ls.turn (B : Bk M) {q i t o'} (c : Ls M q (.S i) (.a t (.z 0))) (d : Kr M t 0 o') :
    ∃ r, Mk M q false r ∧ Rs M r .Z o' := by
  cases c with
  | oS =>
    cases d with
    | birth v d => cases v; cases d with | near d => exact ⟨_, .oL, .aZ d⟩
  | nS => obtain ⟨o, a, b⟩ := d.splitZ B (.nil _ _); exact ⟨o, .nL a, b⟩
  | aS => cases d with | near d => exact ⟨_, .aL _ _, .aZ d⟩
  | bS _ w => obtain ⟨o, a, b⟩ := d.splitZ B (.cons w); exact ⟨o, .bL a, b⟩
  | cS _ w => obtain ⟨o, a, b⟩ := d.splitZ B (.cons w); exact ⟨o, .cL a, b⟩

/-- reading `P^m w` after the signal -/
theorem Kr.backP (B : Bk M) {t m o1 w o} (d : Kr M t m o1) (r : RdR M o1 w o) : ∃ o0, Kr M t 0 o0 ∧ RdR M o0 (pp m w) o := by
  induction m generalizing o1 w with
  | zero => exact ⟨_, d, r⟩
  | succ m ih => obtain ⟨o', a, b⟩ := d.splitP B; exact ih a (.cons b r)

theorem Kr.backZ (B : Bk M) {t m j t1 o1 w o} (f : Feed M t (gp m ++ List.replicate j false) t1) (d : Kr M t1 0 o1)
    (r : RdR M o1 w o) : ∃ o0, Kr M t 0 o0 ∧ RdR M o0 (pp m (zz (j + 1) w)) o := by
  induction j generalizing t1 o1 w with
  | zero =>
    rw [List.replicate_zero, List.append_nil] at f
    obtain ⟨o', a, b⟩ := d.splitZ B f
    exact a.backP B (.cons b r)
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc] at f
    obtain ⟨t2, f1, f2⟩ := f.app
    obtain ⟨o', a, b⟩ := d.splitZ (m := 0) B f2
    exact ih f1 a (.cons b r)

/-- The signal `<` behind `u`, then `Z` and a word that has been read from the row. -/
theorem StL.left (B : Bk M) {J : TS → Prop} {u q i t o0 w o} (d : StL M u q) (c : Ls M q (.S i) (.a t (.z 0)))
    (k : Kr M t 0 o0) (r : RdR M o0 w o) (j : J o) : InL M J u false (.Z :: w) := by
  obtain ⟨r', a, b⟩ := c.turn B k
  exact ⟨q, r', o, d, a, .cons b r, j⟩

/-- `P^k` read by a slip that is here -/
theorem Xp.word (B : Bk M) {t h k o1 v o} (d : Xp M t h (List.replicate k true) o1) (r : RdR M o1 v o) :
    RdR M (.a t h) (pp k v) o := by
  induction k generalizing o1 v with
  | zero => cases d; exact r
  | succ k ih =>
    rw [rep_snoc] at d
    obtain ⟨o', a, b⟩ := d.split B
    exact ih a (.cons b r)

theorem Xp.out {t h w o} (d : Xp M t h w o) : (∃ t' h', o = .a t' h') ∨ ∃ t' h' s m, o = .b t' h' s m := by
  induction d with
  | nil => exact Or.inl ⟨_, _, rfl⟩
  | go _ _ ih => exact ih
  | tick => exact Or.inr ⟨_, _, _, _, rfl⟩

theorem Xp.pos {t h w o t' h' s m} (d : Xp M t h w o) (e : o = .b t' h' s m) : ∃ s', s = s' + 1 := by
  induction d with
  | nil => cases e
  | go _ _ ih => exact ih e
  | tick => cases e; exact ⟨_, rfl⟩

/-- `P^k` behind a slip, then `Z` -/
theorem Vr.behind (B : Bk M) {W t h k t2 h2 n} (d : Vr M t h (List.replicate k true) t2 h2 n) (e : StL M W (.a t h)) :
    StL M (.Z :: pp k W) (.b t2 h2 n 0) := by
  have H (k : ℕ) (o : TS) (x : Xp M t h (List.replicate k true) o) : (∃ t' h', o = .a t' h' ∧ StL M (pp k W) o) ∨
      ∃ t' h' s m, o = .b t' h' s m ∧ StL M (pp k W) (.c t' h' s m) := by
    induction k generalizing o with
    | zero => cases x; exact Or.inl ⟨_, _, rfl, e⟩
    | succ k ih =>
      rw [rep_snoc] at x
      obtain ⟨o', a, b⟩ := x.split B
      rw [pp_succ]
      rcases ih o' a with ⟨t', h', rfl, c⟩ | ⟨t', h', s, m, rfl, c⟩
      · cases b with
        | aP b =>
          rcases b.out with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · exact Or.inl ⟨_, _, rfl, .cons c (.aP b)⟩
          · exact Or.inr ⟨_, _, _, _, rfl, .cons c (.aQ b)⟩
      · cases b with
        | bP => exact Or.inr ⟨_, _, _, _, rfl, .cons c (.cP _ _ _ _)⟩
  rcases d.here B with ⟨rfl, a⟩ | ⟨t3, h3, n3, i, n4, a, b, rfl⟩
  · rcases H k _ a with ⟨t', h', e1, c⟩ | ⟨t', h', s, m, e1, c⟩
    · exact .cons c (.aZ _ _)
    · cases e1
  · rcases H k _ a with ⟨t', h', e1, c⟩ | ⟨t', h', s, m, e1, c⟩
    · cases e1
    · injection e1 with e2 e3 e4 e5
      subst e2; subst e3; subst e4; subst e5
      exact .cons c (.cZ b)

/-! ### The machine follows the row -/

/-- The row with the signal `>` right behind the group `Z`. -/
def Rt : Row → TS
  | (E, []) => .n E 0
  | (E, (h, s) :: l) => .b (E, l) h (s + 1) 0

/-- The signal turns at the right end; the last slip has the group `Z P^m` in front of it. -/
def Turn (J : TS → Prop) (t : Row) (m : ℕ) : Prop := ∃ N o1 o, Kr (MM N) t (m + 1) o1 ∧ Rs (MM N) o1 .Z o ∧ J o

/-- What has to hold at the right end of the tape. `r m`, `b` and `n`: the signal turns. The other phases: the last slip
reaches the end and is gone. -/
def EndOK (J : TS → Prop) : TS → Prop
  | .a t (.p k) => ∃ N o, Kr (MM N) t (k + 1) o ∧ J o
  | .a t (.pp k) => ∃ N t1 o, Feed (MM N) t (gp (k + 1) ++ [false]) t1 ∧ Kr (MM N) t1 0 o ∧ J o
  | .a t (.pz k 0) => ∃ N t1, Feed (MM N) t (gp (k + 1)) t1 ∧ J (Rt t1)
  | .a t (.pz k 1) => ∃ N o, Kr (MM N) t (k + 3) o ∧ J o
  | .a t (.pz k (j + 2)) => ∃ N t1 o, Feed (MM N) t (gp (k + 2) ++ List.replicate j false) t1 ∧ Kr (MM N) t1 1 o ∧ J o
  | .a t (.r m) => Turn J t m
  | .b (E, l) h (s + 1) m => Turn J (E, (h, s) :: l) m
  | .n E m => Turn J (E, []) m
  | _ => False

/-- the configuration of a word -/
def cf (u : List Lt) (b : Bool) (v : List Lt) : Cfg := if b then cR u v else cL u v

/-- The words of the invariant. -/
def Gd (J : TS → Prop) (u : List Lt) (b : Bool) (v : List Lt) : Prop := ∃ N, InL (MM N) J u b v

theorem InL.mono (H : Le M M') {J u b v} (d : InL M J u b v) : InL M' J u b v := by
  obtain ⟨q, r, o, a, b, c, d⟩ := d
  exact ⟨q, r, o, a.mono H, b.mono H, c.mono H, d⟩

/-- In at least one step the machine reaches a word of the invariant, up to blanks at the right end. -/
def Next (J : TS → Prop) (c : Cfg) : Prop := ∃ t q l h r r' u b v, go (t + 1) c = some ⟨q, l, h, r⟩ ∧
  cf u b v = ⟨q, l, h, r'⟩ ∧ Eqv r r' ∧ Gd J u b v

variable {J : TS → Prop}

theorem Next.of (t : ℕ) (c : Cfg) (u b v) (h : go (t + 1) c = some (cf u b v)) (i : Gd J u b v) : Next J c :=
  ⟨t, _, _, _, _, _, u, b, v, h, rfl, Eqv.refl _, i⟩

theorem Next.pre (m : ℕ) (c d : Cfg) (h : go m c = some d) (n : Next J d) : Next J c := by
  obtain ⟨t, q, l, h', r, r', u, b, v, h1, h2⟩ := n
  exact ⟨m + t, q, l, h', r, r', u, b, v, by rw [Nat.add_assoc, go_add m _ c d h, h1], h2⟩

theorem Next.of2 (t n : ℕ) (c d : Cfg) (u b v) (h : go (t + 1) c = some d) (k : go n d = some (cf u b v))
    (i : Gd J u b v) : Next J c := by
  have e : go (t + n + 1) c = some (cf u b v) := by rw [Nat.add_right_comm, go_add _ _ _ _ h, k]
  exact .of (t + n) c u b v e i

/-- `k` times the cells of `P` right of the head -/
def pb : ℕ → List Bool → List Bool
  | 0, r => r
  | k + 1, r => pb k (true :: false :: r)

theorem encR_pp (k v) : encR (pp k v) = pb k (encR v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact ih (.P :: v)

theorem Eqv.pb {r s : List Bool} (h : Eqv r s) (k : ℕ) : Eqv (pb k r) (pb k s) := by
  induction k generalizing r s with
  | zero => exact h
  | succ k ih => exact ih ((h.cons false).cons true)

/-- The signal `<` runs back over a group. -/
theorem back (k : ℕ) (u : List Lt) (r : List Bool) : ∃ n, go n ⟨.C, (encL (pp k u)).tail, (encL (pp k u)).headD false, true :: r⟩ =
    some ⟨.C, (encL u).tail, (encL u).headD false, true :: pb k r⟩ := by
  induction k generalizing r with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨n, h⟩ := ih (true :: false :: r)
    refine ⟨6 + n, ?_⟩
    rw [pp_succ, go_add 6 n _ ⟨.C, (encL (pp k u)).tail, (encL (pp k u)).headD false, true :: true :: false :: r⟩ rfl, h]
    rfl

theorem backZ (k : ℕ) (u : List Lt) (r : List Bool) :
    ∃ n, go n ⟨.C, (encL (pp k (.Z :: u))).tail, (encL (pp k (.Z :: u))).headD false, true :: r⟩ =
    some ⟨.C, (encL u).tail, (encL u).headD false, true :: true :: true :: pb k r⟩ := by
  obtain ⟨n, h⟩ := back k (.Z :: u) r
  exact ⟨n + 2, by rw [go_add _ _ _ _ h]; rfl⟩

theorem backL (k : ℕ) (u v : List Lt) : ∃ n, go n (cL (pp k (.Z :: u)) v) = some (cL u (.Z :: pp k v)) := by
  obtain ⟨n, h⟩ := backZ k u (encR v)
  exact ⟨n, by rw [cL, h, cL, encR, encR_pp]⟩

theorem half (i l : ℕ) (u : List Lt) : true :: encL (pp i (.Z :: u)) = encL (.P :: pp i (.S l :: u)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pp_succ, pp_succ]
    change true :: true :: (true :: encL _) = true :: true :: encL _
    rw [ih]

theorem rep_cons (n : ℕ) (x : List Bool) : List.replicate n true ++ true :: x = true :: (List.replicate n true ++ x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

theorem encR_zz (j : ℕ) (r : List Lt) : encR (zz j r) = List.replicate (2 * j) true ++ encR r := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    change encR (zz j (.Z :: r)) = _
    rw [ih, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, List.cons_append,
      List.cons_append, encR, rep_cons, rep_cons]

/-- the cells of `Z^j P v` without the first one are those of `Z^j S v` -/
theorem shift (j : ℕ) (v : List Lt) : (encR (zz j (.P :: v))).tail = encR (zz j (.S 0 :: v)) := by
  rw [encR_zz, encR_zz, encR, rep_cons, List.tail_cons, encR]

theorem Eqv.snoc (r : List Bool) : Eqv r (r ++ [false]) := by
  induction r with
  | nil => intro i; cases i <;> simp
  | cons b r ih => exact ih.cons b

theorem shiftE (j : ℕ) : Eqv (encR (zz j [.Z])).tail (encR (zz j [.P])) := by
  have e : encR (zz j [.P]) = (encR (zz j [.Z])).tail ++ [false] := by
    rw [encR_zz, encR_zz, show encR [.Z] = [true, true] from rfl, show encR [.P] = [true, false] from rfl,
      rep_cons (2 * j) [true], List.tail_cons, List.append_assoc]
    rfl
  rw [e]
  exact .snoc _

/-- The machine inside a slip behind `u` that was hit from the right and has read the letters of the phase. -/
def Cf : Ph → List Lt → List Lt → Cfg
  | .z k, u, v => cF (pp k (.Z :: u)) v
  | .p k, u, v => cE (pp (k + 1) (.Z :: u)) v
  | .pp k, u, v => cE (pp (k + 1) (.Z :: u)) (.P :: v)
  | .pz k j, u, v => cE (pp (k + 1) (.Z :: u)) (.Z :: zz j v)
  | .r _, u, v => cL u v

/-- A slip behind `u` that was hit from the right. -/
theorem slip (hJ : ∀ x, J x → EndOK J x) (N : ℕ) (u : List Lt) (q : TS) (i : ℕ) (t : Row) (hu : StL (MM (N + 1)) u q)
    (hq : Ls (MM (N + 1)) q (.S i) (.a t (.z 0))) (v : List Lt) (h : Ph) (o : TS) (hh : ∀ m, h ≠ .r m)
    (hv : RdR (MM (N + 1)) (.a t h) v o) (jo : J o) : Next J (Cf h u v) := by
  have B : ∀ N, Bk (MM (N + 1)) := fun N => Mv.bk _
  have up : Le (MM N) (MM (N + 1)) := MM_succ N
  induction v generalizing h with
  | nil =>
    cases hv
    have E := hJ _ jo
    -- depth large enough for both
    have lift (N' : ℕ) : StL (MM (max N N' + 1)) u q ∧ Ls (MM (max N N' + 1)) q (.S i) (.a t (.z 0)) ∧
        Le (MM N') (MM (max N N' + 1)) :=
      ⟨hu.mono (MM_le (by omega)), hq.mono (MM_le (by omega)), MM_le (by omega)⟩
    match h, E with
    | .p k, ⟨N', o', a, j⟩ =>
      obtain ⟨u1, q1, l1⟩ := lift N'
      obtain ⟨o0, b, c⟩ := (a.mono l1).backP (B _) (.nil _)
      obtain ⟨n, e⟩ := backL (k + 1) u []
      exact .of2 0 n _ _ u false _ (e0 _) e ⟨_, u1.left (B _) q1 b c j⟩
    | .pp k, ⟨N', t1, o', f, a, j⟩ =>
      obtain ⟨u1, q1, l1⟩ := lift N'
      obtain ⟨o0, b, c⟩ := Kr.backZ (j := 1) (B _) (f.mono l1) (a.mono l1) (.nil _)
      obtain ⟨n, e⟩ := backL (k + 1) u [.Z, .Z]
      exact .of2 6 (2 + n) _ _ u false _ (eP0 _) (by rw [go_add 2 n _ _ (lZ _ [.Z]), e]; rfl)
        ⟨_, u1.left (B _) q1 b c j⟩
    | .pz k 0, ⟨N', t1, f, j⟩ =>
      obtain ⟨u1, q1, l1⟩ := lift N'
      obtain ⟨q2, a, b⟩ := u1.group q1 (f.mono l1)
      refine .of 2 _ (.Z :: _) true [] (eZ0 _) ⟨max N N' + 1, ?_⟩
      have c := b 0
      cases c with
      | nS E m => exact ⟨_, _, _, .cons a (.nZ _ _), .nR _ _, .nil _, j⟩
      | aS E l h => exact ⟨_, _, _, .cons a (.aZ _ _), .bR _ _ _ _, .nil _, j⟩
      | bS _ w => exact ⟨_, _, _, .cons a (.bZ w), .bR _ _ _ _, .nil _, j⟩
      | cS _ w => exact ⟨_, _, _, .cons a (.cZ w), .bR _ _ _ _, .nil _, j⟩
      | oS => exact ⟨_, _, _, .cons a .oZ, .nR _ _, .nil _, j⟩
    | .pz k 1, ⟨N', o', a, j⟩ =>
      obtain ⟨u1, q1, l1⟩ := lift N'
      obtain ⟨o0, b, c⟩ := (a.mono l1).backP (B _) (.nil _)
      obtain ⟨n, e⟩ := backZ (k + 1) u (true :: false :: [true])
      refine ⟨4 + n, _, _, _, true :: true :: true :: pb (k + 1) (true :: false :: [true]), _, u, false, .Z :: pp (k + 3) [],
        ?_, rfl, ?_, _, u1.left (B _) q1 b c j⟩
      · rw [Nat.add_right_comm]; exact (go_add _ _ _ _ (eZx _ [true])).trans e
      · rw [encR, show pp (k + 3) [] = pp (k + 1) [.P, .P] from rfl, encR_pp]
        exact (((Eqv.pb (((Eqv.snoc [true]).cons false).cons true) (k + 1)).cons true).cons true).cons true
    | .pz k (l + 2), ⟨N', t1, o', f, a, j⟩ =>
      obtain ⟨u1, q1, l1⟩ := lift N'
      obtain ⟨o1, a1, a2⟩ := (a.mono l1).splitP (B _)
      obtain ⟨o0, b, c⟩ := Kr.backZ (j := l) (B _) (f.mono l1) a1 (.cons a2 (.nil _))
      obtain ⟨n, e⟩ := backZ (k + 1) u (true :: false :: (encR (zz (l + 1) [.Z])).tail)
      refine ⟨4 + n, _, _, _, true :: true :: true :: pb (k + 1) (true :: false :: (encR (zz (l + 1) [.Z])).tail), _, u, false,
        .Z :: pp (k + 2) (zz (l + 1) [.P]), ?_, rfl, ?_, _, u1.left (B _) q1 b c j⟩
      · rw [Nat.add_right_comm]
        refine (go_add _ _ _ _ (?_ : go 5 _ = some _)).trans e
        have h2 : zz (l + 2) [] = .Z :: zz l [.Z] := by rw [show l + 2 = (l + 1) + 1 from rfl, zz_succ]; rfl
        have h3 : zz (l + 1) [Lt.Z] = .Z :: zz l [.Z] := zz_succ _ _
        change go 5 (cE _ (.Z :: zz (l + 2) [])) = _
        rw [h2, h3]
        exact eZx _ _
      · rw [encR, show pp (k + 2) (zz (l + 1) [.P]) = pp (k + 1) (.P :: zz (l + 1) [.P]) from rfl, encR_pp]
        exact (((Eqv.pb (((shiftE (l + 1)).cons false).cons true) (k + 1)).cons true).cons true).cons true
    | .r m, _ => exact absurd rfl (hh m)
  | cons x v ih =>
    cases hv with
    | cons a c =>
      cases a with
      | aZ a =>
        cases a with
        | go m a =>
          cases m with
          | zz _ k =>
            cases a
            refine .pre 2 _ (Cf (.z (k + 1)) u v) ?_ (ih _ (fun _ => by simp) c)
            rw [Cf, Cf, pp_succ]; exact fZ _ v
          | pz _ k => cases a; exact ih (.pz k 0) (fun _ => by simp) c
          | jz _ k j => cases a; exact ih (.pz k (j + 1)) (fun _ => by simp) c
          | ppz f =>
            obtain ⟨q2, a1, b⟩ := hu.group hq (f.mono up)
            exact .of 7 _ (.S 0 :: _) false (.P :: v) (ePZ 0 _ v)
              ⟨N + 1, _, _, _, .cons a1 (b 0), .aL _ _, .cons (.aP a) c, jo⟩
          | rz _ m => exact absurd rfl (hh m)
        | tick m => cases m
      | aP a =>
        cases a with
        | go m a =>
          cases m with
          | zp _ k =>
            cases a
            refine .pre 2 _ (Cf (.p k) u v) ?_ (ih _ (fun _ => by simp) c)
            rw [Cf, Cf, pp_succ]; exact fP _ v
          | pp _ k => cases a; exact ih (.pp k) (fun _ => by simp) c
          | @p0 _ k t' m' g =>
            cases a
            obtain ⟨o1, a, b⟩ := (g.mono up).splitS 0
            obtain ⟨o0, a1, a2⟩ := a.backP (B _) (.cons b c)
            obtain ⟨n, e⟩ := backZ (k + 1) u (true :: false :: encR (.S 0 :: v))
            refine .of2 4 n _ _ u false (.Z :: pp (k + 2) (.S 0 :: v)) (eZx _ _) (e.trans ?_) ⟨_, hu.left (B _) hq a1 a2 jo⟩
            rw [cf, if_neg (by simp), cL, encR, show pp (k + 2) (.S 0 :: v) = pp (k + 1) (.P :: .S 0 :: v) from rfl, encR_pp]
            rfl
          | @pj _ k j t1 t' m' f g =>
            cases a
            obtain ⟨o1, a, b⟩ := (g.mono up).splitS 0
            obtain ⟨o0, a1, a2⟩ := Kr.backZ (B _) (f.mono up) a (.cons b c)
            obtain ⟨n, e⟩ := backZ (k + 1) u (true :: false :: encR (zz (j + 1) (.S 0 :: v)))
            refine .of2 4 n _ _ u false (.Z :: pp (k + 2) (zz (j + 1) (.S 0 :: v))) ?_ (e.trans ?_)
              ⟨_, hu.left (B _) hq a1 a2 jo⟩
            · have s := shift (j + 1) v
              rw [zz_succ j (.P :: v)] at s
              change go 5 (cE _ (.Z :: zz (j + 1) (.P :: v))) = _
              rw [← s, zz_succ j (.P :: v)]
              exact eZx _ _
            · rw [cf, if_neg (by simp), cL, encR, show pp (k + 2) (zz (j + 1) (.S 0 :: v)) =
                pp (k + 1) (.P :: zz (j + 1) (.S 0 :: v)) from rfl, encR_pp]
              rfl
        | tick m1 e d =>
          cases m1 with
          | ppp f =>
            obtain ⟨rfl, rfl⟩ := gp_inj (v := []) (m := 0) e
            cases d
            obtain ⟨q2, a1, b⟩ := hu.group hq (f.mono up)
            exact .of 5 _ (.Z :: .S 0 :: _) true v (ePP 0 _ v)
              ⟨N + 1, _, _, _, .cons (.cons a1 (b 0)) (.aZ _ _), .bR _ _ _ _, c, jo⟩
          | rp _ m => exact absurd rfl (hh m)

theorem groups (u : List Lt) : ∃ i x, u = pp i x ∧ (x = [] ∨ (∃ y, x = .Z :: y) ∨ ∃ l y, x = .S l :: y) := by
  induction u with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a u ih =>
    cases a
    · exact ⟨0, _, rfl, Or.inr (Or.inl ⟨u, rfl⟩)⟩
    · obtain ⟨i, x, e, h⟩ := ih
      exact ⟨i + 1, x, by rw [pp_succ, e], h⟩
    · exact ⟨0, _, rfl, Or.inr (Or.inr ⟨_, u, rfl⟩)⟩

theorem StL.ac {m l y q} (d : StL M (pp m (.S l :: y)) q) : (∃ t h, q = .a t h) ∨ ∃ t h s i, q = .c t h s i := by
  induction m generalizing q with
  | zero => cases d with | cons _ c => cases c <;> exact Or.inl ⟨_, _, rfl⟩
  | succ m ih =>
    rw [pp_succ] at d
    cases d with
    | cons d c =>
      rcases ih d with ⟨t, h, rfl⟩ | ⟨t, h, s, i, rfl⟩
      · cases c with
        | aP => exact Or.inl ⟨_, _, rfl⟩
        | aQ => exact Or.inr ⟨_, _, _, _, rfl⟩
      · cases c; exact Or.inr ⟨_, _, _, _, rfl⟩

/-- Behind a slip without a group the signal cannot be `>`. -/
theorem StL.noR {m l y q r} (d : StL M (pp m (.S l :: y)) q) (k : Mk M q true r) : False := by
  rcases d.ac with ⟨t, h, rfl⟩ | ⟨t, h, s, i, rfl⟩ <;> cases k

theorem StL.noR0 {m q r} (d : StL M (pp m []) q) (k : Mk M q true r) : False := by
  have H (m : ℕ) (q : TS) (d : StL M (pp m []) q) : q = .nul := by
    induction m generalizing q with
    | zero => cases d; rfl
    | succ m ih => rw [pp_succ] at d; cases d with | cons d c => cases ih _ d; cases c
  cases H _ _ d; cases k

/-- The state behind `u Z P^m`. -/
theorem StL.inv {m u q} (d : StL M (pp m (.Z :: u)) q) : ∃ q0 t, StL M u q0 ∧ (∀ j, Ls M q0 (.S j) (.a t (.z 0))) ∧
    ((∃ E, t = (E, []) ∧ q = .n E m) ∨ ∃ E h s l, t = (E, (h, s) :: l) ∧ q = .b (E, l) h s m) := by
  induction m generalizing q with
  | zero =>
    cases d with
    | cons d c =>
      cases c with
      | oZ => exact ⟨_, _, d, fun j => .oS j, Or.inl ⟨_, rfl, rfl⟩⟩
      | nZ => exact ⟨_, _, d, fun j => .nS _ _ j, Or.inl ⟨_, rfl, rfl⟩⟩
      | aZ t h => exact ⟨_, (t.1, (h, 0) :: t.2), d, fun j => .aS _ _ _ j, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩
      | @bZ t h s m t' h' n v =>
        exact ⟨_, (t'.1, (h', s + n) :: t'.2), d, fun j => .bS j v, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩
      | @cZ t h s m t' h' n v =>
        exact ⟨_, (t'.1, (h', s + n) :: t'.2), d, fun j => .cS j v, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩
  | succ m ih =>
    rw [pp_succ] at d
    cases d with
    | cons d c =>
      obtain ⟨q0, t, a, b, ⟨E, rfl, rfl⟩ | ⟨E, h, s, l, rfl, rfl⟩⟩ := ih d
      · cases c; exact ⟨_, _, a, b, Or.inl ⟨_, rfl, rfl⟩⟩
      · cases c; exact ⟨_, _, a, b, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩

/-- Every word of the invariant leads to another one. -/
theorem next (hJ : ∀ x, J x → EndOK J x) (u b v) (d : Gd J u b v) : Next J (cf u b v) := by
  obtain ⟨N, d⟩ := d
  obtain ⟨q, r, e, hu, hk, hv, jo⟩ := d.mono (MM_succ N)
  have B : ∀ N, Bk (MM (N + 1)) := fun N => Mv.bk _
  have B' := B N
  cases b
  · change Next J (cL u v)
    rcases u with _ | ⟨_ | _ | i, u⟩
    · cases hu; cases hk
      exact .pre 2 _ (Cf (.z 0) [] v) (l0 v) (slip hJ N [] .nul 0 _ .nil (.oS 0) v _ e (fun _ => by simp) hv jo)
    · cases hu with
      | cons hu c =>
        refine .of 1 _ u false (.Z :: v) (lZ u v) ⟨N + 1, ?_⟩
        cases c with
        | oZ => cases hk with | nL k => exact hu.left B' (.oS 0) k hv jo
        | nZ => cases hk with | nL k => exact hu.left B' (.nS _ _ 0) k hv jo
        | aZ => cases hk with | bL k => exact hu.left B' (.aS _ _ _ 0) k hv jo
        | bZ w => cases hk with | bL k => exact hu.left B' (.bS 0 w) k hv jo
        | cZ w => cases hk with | bL k => exact hu.left B' (.cS 0 w) k hv jo
    · cases hu with
      | cons hu c =>
        refine .of 5 _ u false (.P :: v) (lP u v) ⟨N + 1, ?_⟩
        cases c with
        | nP => cases hk with | nL k => obtain ⟨o', a, b⟩ := k.splitP B'; exact ⟨_, _, _, hu, .nL a, .cons b hv, jo⟩
        | bP => cases hk with | bL k => obtain ⟨o', a, b⟩ := k.splitP B'; exact ⟨_, _, _, hu, .bL a, .cons b hv, jo⟩
        | cP => cases hk with | cL k => obtain ⟨o', a, b⟩ := k.splitP B'; exact ⟨_, _, _, hu, .cL a, .cons b hv, jo⟩
        | aP x => cases hk; exact ⟨_, _, _, hu, .aL _ _, .cons (.aP x) hv, jo⟩
        | aQ x =>
          obtain ⟨s', rfl⟩ := x.pos rfl
          cases hk with | cL k => cases k; exact ⟨_, _, _, hu, .aL _ _, .cons (.aP x) hv, jo⟩
    · cases hu with
      | @cons _ q0 _ _ hu c =>
        have : ∃ t, Ls (MM (N + 1)) q0 (.S i) (.a t (.z 0)) ∧ r = .a t (.z 0) := by
          cases c with
          | oS => cases hk; exact ⟨_, .oS i, rfl⟩
          | nS => cases hk; exact ⟨_, .nS _ _ i, rfl⟩
          | aS => cases hk; exact ⟨_, .aS _ _ _ i, rfl⟩
          | bS _ w => cases hk; exact ⟨_, .bS i w, rfl⟩
          | cS _ w => cases hk; exact ⟨_, .cS i w, rfl⟩
        obtain ⟨t, c, rfl⟩ := this
        exact .pre 2 _ (Cf (.z 0) u v) (lS i u v) (slip hJ N u q0 i t hu c v _ e (fun _ => by simp) hv jo)
  · change Next J (cR u v)
    -- the signal turns at the right end
    have turn {E l m} {q : TS} (hu : StL (MM (N + 1)) u q) (hk : ∀ N o, Kr (MM N) (E, l) m o → Mk (MM N) q false o)
        (T : Turn J (E, l) m) : Next J (cR u []) := by
      obtain ⟨N', o1, o', a, b, j⟩ := T
      have l1 : Le (MM N') (MM (max N N' + 1)) := MM_le (by omega)
      obtain ⟨o0, c, e⟩ := (a.mono l1).splitP (B _)
      refine .of2 5 6 _ _ u false [.P, .Z] (r0 u) rfl
        ⟨max N N' + 1, _, _, _, hu.mono (MM_le (by omega)), hk _ _ c, .cons e (.cons (b.mono l1) (.nil _)), j⟩
    rcases v with _ | ⟨_ | _ | i, v⟩
    · cases hv
      cases hk with
      | nR E m => exact turn hu (fun _ _ k => .nL k) (hJ _ jo)
      | bR t h s m => exact turn hu (fun _ _ k => .bL k) (hJ _ jo)
    · refine .of 5 _ (.Z :: u) true v (rZ u v) ⟨N + 1, ?_⟩
      cases hv with
      | cons a hv =>
        cases hk with
        | nR => cases a; exact ⟨_, _, _, .cons hu (.nZ _ _), .nR _ _, hv, jo⟩
        | bR => cases a with | bZ w => exact ⟨_, _, _, .cons hu (.bZ w), by rw [Nat.add_right_comm]; exact .bR _ _ _ _, hv, jo⟩
    · refine .of 1 _ (.P :: u) true v (rP u v) ⟨N + 1, ?_⟩
      cases hv with
      | cons a hv =>
        cases hk with
        | nR => cases a; exact ⟨_, _, _, .cons hu (.nP _ _), .nR _ _, hv, jo⟩
        | bR => cases a; exact ⟨_, _, _, .cons hu (.bP _ _ _ _), .bR _ _ _ _, hv, jo⟩
    · obtain ⟨m, x, rfl, rfl | ⟨y, rfl⟩ | ⟨l, y, rfl⟩⟩ := groups u
      · exact (hu.noR0 hk).elim
      · cases hv with
        | @cons _ _ r1 _ _ a hv =>
          obtain ⟨q0, t, a0, b0, H⟩ := hu.inv
          have e : r1 = .a t (.r m) := by
            rcases H with ⟨E, rfl, rfl⟩ | ⟨E, h, s, l, rfl, rfl⟩ <;> (cases hk; cases a; rfl)
          subst e
          rcases v with _ | ⟨_ | _ | l, v⟩
          · cases hv
            have T := hJ _ jo
            change Next J (cR (pp m (.Z :: y)) [])
            rcases H with ⟨E, rfl, rfl⟩ | ⟨E, h, s, l, rfl, rfl⟩
            · exact turn hu (fun _ _ k => .nL k) T
            · exact turn hu (fun _ _ k => .bL k) T
          · cases hv with
            | cons a hv =>
              have e := half m 0 y
              obtain ⟨n, k⟩ := back (m + 1) (.S 0 :: y) (encR (.P :: v))
              have q : go 7 (cR (pp m (.Z :: y)) (.S i :: .Z :: v)) = some (cL (pp (m + 1) (.S 0 :: y)) (.P :: v)) := by
                refine (rSZ i _ v).trans ?_
                change some (⟨.C, encL (pp m (.Z :: y)), true, true :: encR (.P :: v)⟩ : Cfg) = some ⟨.C, _, _, _⟩
                rw [pp_succ, ← e]; rfl
              refine .of2 6 n _ _ (.S 0 :: y) false (pp (m + 1) (.P :: v)) q ?_ ⟨N + 1, ?_⟩
              · rw [cL, k, cf]
                simp only [Bool.false_eq_true, if_false, cL, encR_pp]
              · cases a with
                | aZ a =>
                  cases a with
                  | go m1 a =>
                    cases m1
                    rw [List.append_nil] at a
                    exact ⟨_, _, _, .cons a0 (b0 0), .aL _ _, a.word B' hv, jo⟩
                  | tick m1 => cases m1
          · cases hv with
            | cons a hv =>
              have e := half m 0 y
              refine .of 4 _ (.Z :: .P :: pp m (.S 0 :: y)) true v ((rSP i _ v).trans ?_) ⟨N + 1, ?_⟩
              · rw [e]; rfl
              · cases a with
                | aP a =>
                  cases a with
                  | go m1 => cases m1
                  | tick m1 e d =>
                    cases m1
                    rw [List.append_nil] at e
                    obtain ⟨rfl, rfl⟩ := gp_inj (m := 0) e
                    have k := d.behind B' (.cons a0 (b0 0))
                    rw [pp_succ] at k
                    exact ⟨_, _, _, k, .bR _ _ _ _, hv, jo⟩
          · cases hv with | cons a => cases a
      · exact (hu.noR hk).elim

theorem live (hJ : ∀ x, J x → EndOK J x) (n : ℕ) : ∀ u b v, Gd J u b v → go n (cf u b v) ≠ none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u b v h
    obtain ⟨t, q, l, x, r, r', u', b', v', e1, e2, e3, e4⟩ := next hJ u b v h
    by_cases k : n ≤ t
    · intro hn
      have := go_none n (t + 1 - n) _ hn
      rw [Nat.add_sub_cancel' (by omega), e1] at this
      simp at this
    · obtain ⟨m, rfl⟩ : ∃ m, n = t + 1 + m := ⟨n - (t + 1), by omega⟩
      rw [go_add _ _ _ _ e1]
      exact go_eqv m q l x r r' e3 (e2 ▸ ih m (by omega) u' b' v' e4)

/-- The machine never halts, if some set `J` of rows is kept at the right end and holds the row of some real tape. -/
theorem final (hJ : ∀ x, J x → EndOK J x) (T : ℕ) (u b v) (hT : run T = some (cf u b v)) (h : Gd J u b v) :
    ∀ n, run n ≠ none := by
  intro n hn
  have stay (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
  exact live hJ n u b v h ((run_go n _ T hT).symm.trans (Nat.add_comm n T ▸ stay T))

/-! ### Certificates: abstract states of slips and links between neighbours -/

/-- Evaluate a number before it is used. -/
def fo {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem fo_eq {α : Type} (n : ℕ) (f : ℕ → α) : fo n f = f n := by cases n <;> rfl

/-- minimum, quick to evaluate -/
def mn (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun k => by rw [Nat.ble_eq_true_of_le k] at h; simp at h
    simp only [cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cond_true]; omega

/-- number of letters a slip holds -/
def own : Ph → ℕ
  | .z k => k
  | .p k => k + 1
  | .pp k => k + 2
  | .pz k j => k + j + 2
  | .r m => m + 1

/-- equality of phases -/
def pq : Ph → Ph → Bool
  | .z k, .z i => Nat.beq k i
  | .p k, .p i => Nat.beq k i
  | .pp k, .pp i => Nat.beq k i
  | .pz k j, .pz i l => Nat.beq k i && Nat.beq j l
  | .r k, .r i => Nat.beq k i
  | _, _ => false

theorem pq_eq {a b : Ph} (h : pq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [pq]

/-- A certificate. States are numbers; `hd` is the phase of a slip in a state. `R a x`: the possible states and numbers of
crossings after reading the letter `x`; `T a m`: the possible states, spare hits and groups after a touch with the group
`Z P^m`; `none` means that this must not happen. `Lk c s a`: a slip in state `a` may stand right of one in state `c` with
`s` spare hits (`K` stands for `K` or more). `Cls`: words at the left end, with a potential; `isE` marks their states.
`Nb e`: state and spare hits of a new slip that has read such a word; `bn` marks the words that may be hit. -/
structure Ct where
  K : ℕ
  hd : ℕ → Ph
  R : ℕ → Bool → Option (List (ℕ × ℕ))
  T : ℕ → ℕ → Option (List (ℕ × ℕ × ℕ))
  Lk : ℕ → ℕ → ℕ → Bool
  Cls : ℕ → List Bool → ℕ → Prop
  isE : ℕ → Bool
  Nb : ℕ → List (ℕ × ℕ)
  bn : ℕ → Bool

namespace Ct
variable (C : Ct)

/-- The row is in state `b` with `s` spare hits and potential `p`. -/
inductive Tl : Row → ℕ → ℕ → ℕ → Prop
  | e {E b p} : C.Cls b E p → Tl (E, []) b 0 p
  | s {E l c r p b h} (s : ℕ) : Tl (E, l) c r p → C.Lk c r b = true → C.hd b = h →
      Tl (E, (h, s) :: l) b (min s C.K) (p + own h + 1)

/-- The row reads a word. -/
def fd : List Bool → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], b, s, k => k b s
  | y :: v, b, s, k => match C.R b y with
    | none => false
    | some L => L.all fun q => fo (mn (s + q.2) C.K) fun s => fd v q.1 s k

/-- The signal passes the last slip of the row. -/
def ht (b s m : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  match s with
  | 0 => match C.T b m with
    | none => false
    | some L => L.all fun q => k q.1 q.2.1 q.2.2
  | s + 1 => k b s m && (!(Nat.beq (s + 1) C.K) || k b (s + 1) m)

/-- One letter read by a slip whose left row is in state `b` with `s` spare hits. -/
def mv (b s : ℕ) (h : Ph) (x : Bool) (k : Bool → ℕ → ℕ → Ph → List Bool → Bool) : Bool :=
  match h, x with
  | .z i, false => k false b s (.z (i + 1)) []
  | .z i, true => k false b s (.p i) []
  | .p i, false => k false b s (.pz i 0) []
  | .p i, true => k false b s (.pp i) []
  | .pz i j, false => k false b s (.pz i (j + 1)) []
  | .pp i, true => C.fd (gp (i + 1)) b s fun b s => k true b s (.z 0) [false]
  | .pp i, false => C.fd (gp (i + 1)) b s fun b s => k false b s (.z 0) [true]
  | .pz i 0, true => C.ht b s (i + 2) fun b s m => k false b s (.r m) []
  | .pz i (j + 1), true => C.fd (gp (i + 2) ++ List.replicate j false) b s fun b s =>
      C.ht b s 0 fun b s m => k false b s (.r m) []
  | .r m, true => k true b s (.z 0) (List.replicate (m + 1) true ++ [false])
  | .r m, false => k false b s (.z 0) (List.replicate (m + 2) true)

/-- A slip reads a word to its end; `n` counts its crossings. -/
def vp (fin : ℕ → ℕ → Ph → ℕ → Bool) : ℕ → ℕ → ℕ → Ph → List Bool → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, b, s, h, [], n => fin b s h n
  | f + 1, b, s, h, x :: w, n => C.mv b s h x fun c b s h p => fo (bif c then n + 1 else n) fun n => vp fin f b s h (p ++ w) n

/-- the last group of a word -/
def spl : List Bool → Option (List Bool × ℕ)
  | [] => none
  | x :: w => match spl w with
    | some (v, m) => some (x :: v, m)
    | none => bif x then none else some ([], w.length)

/-- A slip that is here reads a word; it has to cross. -/
def xp (fin : ℕ → ℕ → Ph → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Ph → List Bool → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, _, [] => false
  | f + 1, b, s, h, x :: w => C.mv b s h x fun c b s h p =>
      bif c then match spl (p ++ w) with
        | none => false
        | some (v, m) => C.vp (fun b s h n => fin b s h n m) f b s h v 0
      else xp fin f b s h (p ++ w)

/-- after a word the state and its count satisfy `U` -/
def rd (U : ℕ → ℕ → Bool) (w : List Bool) (a s : ℕ) : Bool := C.fd w a s U

/-- not in a phase `z` -/
def nz : Ph → Bool
  | .z _ => false
  | _ => true

/-- The signal `<` meets a row in state `b` with the group `Z P^m` in front: after the group `U` holds. -/
def ku (U : ℕ → ℕ → Bool) (m b s : ℕ) : Bool :=
  bif C.isE b then C.bn b && (C.Nb b).all fun q => C.rd U (gp m) q.1 q.2 && (!(Nat.beq m 0 && Nat.beq q.2 0) || nz (C.hd q.1))
  else C.rd U (gp m) b s

/-- The last slip reaches the right end; the row left of it is in state `b`. -/
def ex (U : ℕ → ℕ → Bool) (b s : ℕ) : Ph → Bool
  | .z _ => true
  | .p k => C.ku U (k + 1) b s
  | .pp k => C.fd (gp (k + 1) ++ [false]) b s fun b s => C.ku U 0 b s
  | .pz k 0 => C.fd (gp (k + 1)) b s fun b s => C.rd U [false] b (bif C.isE b then 0 else mn (s + 1) C.K)
  | .pz k 1 => C.ku U (k + 3) b s
  | .pz k (j + 2) => C.fd (gp (k + 2) ++ List.replicate j false) b s fun b s => C.ku U 1 b s
  | .r m => C.fd (gp (m + 1)) b s fun b s => C.ku U 0 b s

/-- What has to be checked; `U`: states and counts of the last slip at the right end (count 0: the slip is here). -/
structure Ok (U : ℕ → ℕ → Bool) : Prop where
  K0 : 0 < C.K
  hR : ∀ c r a x L, C.Lk c r a = true → C.R a x = some L → ∃ f, C.vp (fun b s h n => L.any fun q =>
    Nat.beq q.2 n && (pq (C.hd q.1) h && C.Lk b s q.1)) f c r (C.hd a) [x] 0 = true
  hT : ∀ c r a m L, C.Lk c r a = true → C.T a m = some L → ∃ f, C.xp (fun b s h n m' => L.any fun q =>
    Nat.beq q.2.1 (mn n C.K) && (Nat.beq q.2.2 m' && (pq (C.hd q.1) h && C.Lk b s q.1))) f c r (C.hd a) (gp m) = true
  eL : ∀ c r a, C.Lk c r a = true → C.isE a = false
  eE : ∀ b E p, C.Cls b E p → C.isE b = true
  eR : ∀ b E p x L, C.Cls b E p → C.R b x = some L → ∃ b' p', (b', 0) ∈ L ∧ C.Cls b' (E ++ [x]) p' ∧ p' ≤ p + 1
  eN : ∀ b E p, C.Cls b E p → C.bn b = true → ∃ N E' l h n c r p' a, Vr (MM N) ([], []) (.z 0) E (E', l) h n ∧ C.Tl (E', l) c r p' ∧
    C.Lk c r a = true ∧ C.hd a = h ∧ (a, min n C.K) ∈ C.Nb b ∧ p' + own h + 1 ≤ p
  eT : ∀ b E p m L, C.Cls b E p → C.T b m = some L → C.bn b = true ∧ ∀ q ∈ C.Nb b,
    C.ht q.1 q.2 m (fun a s m' => L.contains (a, s, m')) = true
  uR : ∀ a s, U a (s + 1) = true → C.fd [true] a s (fun a s => C.ku U 0 a s) = true ∧
    (s + 1 = C.K → C.fd [true] a (s + 1) (fun a s => C.ku U 0 a s) = true)
  uE : ∀ b E p, C.Cls b E p → U b 0 = true → C.fd [true] b 0 (fun a s => C.ku U 0 a s) = true
  uX : ∀ c r a, C.Lk c r a = true → U a 0 = true → C.ex U c r (C.hd a) = true

/-- The states at the right end. -/
def JS (U : ℕ → ℕ → Bool) : TS → Prop
  | .a t h => nz h = true ∧ ∃ c r p a, C.Tl t c r p ∧ C.Lk c r a = true ∧ C.hd a = h ∧ U a 0 = true
  | .b t h (s + 1) m => ∃ N t' h' n c r p a, Vr (MM N) t h (gp m) t' h' n ∧ C.Tl t' c r p ∧ C.Lk c r a = true ∧
      C.hd a = h' ∧ U a (min (s + 1 + n) C.K) = true
  | .n E m => ∃ b p, C.Cls b (E ++ gp m) p ∧ U b 0 = true
  | _ => False

end Ct

/-! ### A certificate gives the set of end states -/

theorem Vr.join' {N N' : ℕ} {t h w1 t1 h1 n1 w2 t2 h2 n2} (a : Vr (MM N) t h w1 t1 h1 n1) (b : Vr (MM N') t1 h1 w2 t2 h2 n2) :
    Vr (MM (max N N')) t h (w1 ++ w2) t2 h2 (n1 + n2) :=
  (a.mono (MM_le (Nat.le_max_left _ _))).join (b.mono (MM_le (Nat.le_max_right _ _)))

theorem Feed.join' {N N' : ℕ} {t w1 t1 w2 t2} (a : Feed (MM N) t w1 t1) (b : Feed (MM N') t1 w2 t2) :
    Feed (MM (max N N')) t (w1 ++ w2) t2 := by
  cases a with
  | nil E => cases b; rw [List.append_assoc]; exact .nil _ _
  | cons a => cases b with | cons b => rw [Nat.add_assoc]; exact .cons (a.join' b)

theorem Feed.refl (t : Row) : Feed M t [] t := by
  obtain ⟨E, _ | ⟨⟨h, s⟩, l⟩⟩ := t
  · have := Feed.nil (M := M) E []
    rwa [List.append_nil] at this
  · exact .cons (n := 0) (.nil _ _)

theorem MM.bk (N : ℕ) : Bk (MM N) := by
  cases N with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ N => exact Mv.bk _

theorem spl_none {w : List Bool} (h : Ct.spl w = none) : w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [Ct.spl] at h
    cases e : Ct.spl w with
    | some q => rw [e] at h; simp at h
    | none => rw [e] at h; cases x <;> simp at h; rw [List.length_cons, List.replicate_succ, ← ih e]

theorem spl_ok {w v : List Bool} {m : ℕ} (h : Ct.spl w = some (v, m)) : w = v ++ gp m := by
  induction w generalizing v with
  | nil => simp [Ct.spl] at h
  | cons x w ih =>
    simp only [Ct.spl] at h
    cases e : Ct.spl w with
    | some q =>
      rw [e] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ih e]; rfl
    | none =>
      rw [e] at h
      cases x <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.nil_append, gp, ← spl_none e]

/-- Without a crossing, a phase other than `z` stays so, and `P` leads to one. -/
theorem Vr.nz {N : ℕ} {t h w t' h' n} (d : Vr (MM N) t h w t' h' n) (e : n = 0) (H : Ct.nz h = true ∨ true ∈ w) :
    Ct.nz h' = true := by
  induction d with
  | nil => simpa using H
  | @cons t h x c t1 h1 p w t2 h2 n d1 _ ih =>
    cases c with
    | true => simp at e
    | false =>
      refine ih (by simpa using e) ?_
      cases N with
      | zero => exact d1.elim
      | succ N => cases d1 <;> simp_all [Ct.nz]

namespace Ct
variable {C : Ct} {U : ℕ → ℕ → Bool}

def RdH (C : Ct) (n : ℕ) : Prop := ∀ t c r p a h x L, C.Tl t c r p → C.Lk c r a = true → C.hd a = h → C.R a x = some L →
  p + own h + 2 ≤ n → ∃ N t' h' i c' r' p' a', Vr (MM N) t h [x] t' h' i ∧ C.Tl t' c' r' p' ∧ C.Lk c' r' a' = true ∧
    C.hd a' = h' ∧ (a', i) ∈ L ∧ p' + own h' ≤ p + own h + 1

def TcH (C : Ct) (n : ℕ) : Prop := ∀ t c r p a h m L, C.Tl t c r p → C.Lk c r a = true → C.hd a = h → C.T a m = some L →
  p + own h + m + 2 ≤ n → ∃ N t' h' i m' c' r' p' a', Xp (MM N) t h (gp m) (.b t' h' (i + 1) m') ∧ C.Tl t' c' r' p' ∧
    C.Lk c' r' a' = true ∧ C.hd a' = h' ∧ (a', min i C.K, m') ∈ L ∧ p' + own h' + m' ≤ p + own h + m

theorem fd1 (ok : C.Ok U) {n} (H : RdH C n) {t b s p y L} (T : C.Tl t b s p) (e : C.R b y = some L) (le : p + 1 ≤ n) :
    ∃ N t' b' p' i, Feed (MM N) t [y] t' ∧ C.Tl t' b' (min (s + i) C.K) p' ∧ (b', i) ∈ L ∧ p' ≤ p + 1 := by
  cases T with
  | e c =>
    obtain ⟨b', p', a, d, l⟩ := ok.eR _ _ _ _ _ c e
    exact ⟨0, _, b', p', 0, .nil _ _, by simpa using Tl.e d, a, l⟩
  | s s0 T k d =>
    obtain ⟨N, ⟨E', l'⟩, h', i, c', r', p', a', v, T', k', d', m, q⟩ := H _ _ _ _ _ _ _ _ T k d e (by omega)
    refine ⟨N, _, a', p' + own h' + 1, i, .cons v, ?_, m, ?_⟩
    · rw [show min (min s0 C.K + i) C.K = min (s0 + i) C.K by omega]
      exact .s _ T' k' d'
    · omega

theorem fdOK (ok : C.Ok U) {n} (H : RdH C n) (w : List Bool) {t b s p k} (T : C.Tl t b s p) (e : C.fd w b s k = true)
    (le : p + w.length ≤ n) : ∃ N t' b' s' p', Feed (MM N) t w t' ∧ C.Tl t' b' s' p' ∧ k b' s' = true ∧ p' ≤ p + w.length := by
  induction w generalizing t b s p with
  | nil => exact ⟨0, t, b, s, p, .refl t, T, e, Nat.le_refl _⟩
  | cons y w ih =>
    simp only [fd] at e
    cases g : C.R b y with
    | none => rw [g] at e; simp at e
    | some L =>
      rw [g] at e
      simp only [List.all_eq_true, fo_eq, mn_eq] at e
      rw [List.length_cons] at le
      obtain ⟨N, t1, b1, p1, i, a, T1, m, l⟩ := fd1 ok H T g (by omega)
      obtain ⟨N', t2, b2, s2, p2, a2, T2, k2, l2⟩ := ih T1 (e _ m) (by omega)
      exact ⟨_, t2, b2, s2, p2, a.join' a2, T2, k2, by rw [List.length_cons]; omega⟩

theorem hitS (ok : C.Ok U) {n} (H : TcH C n) {E l h s0 c r p b m k} (T : C.Tl (E, l) c r p) (g : C.Lk c r b = true)
    (d : C.hd b = h) (e : C.ht b (min s0 C.K) m k = true) (le : p + own h + m + 2 ≤ n) :
    ∃ N t' m' b' s' p', Hit (MM N) (E, (h, s0) :: l) m t' m' ∧ C.Tl t' b' s' p' ∧ k b' s' m' = true ∧
      p' + m' ≤ p + own h + 1 + m := by
  have K0 := ok.K0
  cases s0 with
  | zero =>
    rw [Nat.zero_min] at e
    simp only [ht] at e
    cases f : C.T b m with
    | none => rw [f] at e; simp at e
    | some L =>
      rw [f] at e
      simp only [List.all_eq_true] at e
      obtain ⟨N, ⟨E', l'⟩, h', i, m', c', r', p', a', x, T', k', d', q, l⟩ := H _ _ _ _ _ _ _ _ T g d f le
      exact ⟨N, _, m', a', _, _, .touch x, .s i T' k' d', e _ q, by omega⟩
  | succ j =>
    obtain ⟨i, hi⟩ : ∃ i, min (j + 1) C.K = i + 1 := ⟨min (j + 1) C.K - 1, by omega⟩
    rw [hi] at e
    simp only [ht, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at e
    refine ⟨0, _, m, b, _, _, .pass _ _ _ _ _, .s j T g d, ?_, by omega⟩
    by_cases q : j < C.K
    · rw [show min j C.K = i by omega]; exact e.1
    · rw [show min j C.K = i + 1 by omega]
      rcases e.2 with e | e
      · rw [show i + 1 = C.K by omega, Nat.beq_refl] at e; simp at e
      · exact e

theorem hitOK (ok : C.Ok U) {n} (H : TcH C n) {t b s p m k} (T : C.Tl t b s p) (e : C.ht b s m k = true)
    (le : p + m + 1 ≤ n) : ∃ N t' m' b' s' p', Hit (MM N) t m t' m' ∧ C.Tl t' b' s' p' ∧ k b' s' m' = true ∧
      p' + m' ≤ p + m := by
  cases T with
  | s s0 T g d =>
    obtain ⟨N, t', m', b', s', p', a, b, c, l⟩ := hitS ok H T g d e (by omega)
    exact ⟨N, t', m', b', s', p', a, b, c, by omega⟩
  | e c =>
    simp only [ht] at e
    cases f : C.T b m with
    | none => rw [f] at e; simp at e
    | some L =>
      rw [f] at e
      simp only [List.all_eq_true] at e
      obtain ⟨N, E', l, h, j, c', r, p', a, v, T, g, d, q, l1⟩ := ok.eN _ _ _ c (ok.eT _ _ _ _ _ c f).1
      obtain ⟨N', t', m', b', s', p2, x, T', k', l2⟩ := hitS ok H T g d ((ok.eT _ _ _ _ _ c f).2 _ q) (by omega)
      exact ⟨max N N', t', m', b', s', p2, .birth (v.mono (MM_le (Nat.le_max_left _ _))) (x.mono (MM_le (Nat.le_max_right _ _))),
        T', e _ (by simpa using k'), by omega⟩

theorem len_gp (m : ℕ) : (gp m).length = m + 1 := by simp [gp]

theorem mvOK (ok : C.Ok U) {n} (HR : RdH C n) (HT : TcH C n) {t b s p h x k} (T : C.Tl t b s p)
    (e : C.mv b s h x k = true) (le : p + own h + 1 ≤ n) : ∃ N c t' h' w b' s' p', MM N t h x c t' h' w ∧
      C.Tl t' b' s' p' ∧ k c b' s' h' w = true ∧ p' + own h' + w.length ≤ p + own h + 1 := by
  rcases h with i | i | i | ⟨i, _ | j⟩ | m <;> cases x <;> simp only [mv] at e <;> simp only [own] at le ⊢
  · exact ⟨1, _, _, _, _, _, _, _, .zz _ _, T, e, by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .zp _ _, T, e, by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .pz _ _, T, e, by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .pp _ _, T, e, by simp [own]; omega⟩
  · obtain ⟨N, t', b', s', p', a, T', k', l⟩ := fdOK ok HR _ T e (by rw [len_gp]; omega)
    rw [len_gp] at l
    exact ⟨N + 1, _, _, _, _, _, _, _, .ppz a, T', k', by simp [own]; omega⟩
  · obtain ⟨N, t', b', s', p', a, T', k', l⟩ := fdOK ok HR _ T e (by rw [len_gp]; omega)
    rw [len_gp] at l
    exact ⟨N + 1, _, _, _, _, _, _, _, .ppp a, T', k', by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .jz _ _ _, T, e, by simp [own]; omega⟩
  · obtain ⟨N, t', m', b', s', p', a, T', k', l⟩ := hitOK ok HT T e (by omega)
    exact ⟨N + 1, _, _, _, _, _, _, _, .p0 a, T', k', by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .jz _ _ _, T, e, by simp [own]; omega⟩
  · obtain ⟨N, t1, b1, s1, p1, a, T1, e, l⟩ := fdOK ok HR _ T e (by rw [List.length_append, len_gp, List.length_replicate]; omega)
    rw [List.length_append, len_gp, List.length_replicate] at l
    obtain ⟨N', t', m', b', s', p', a', T', k', l'⟩ := hitOK ok HT T1 e (by omega)
    exact ⟨max N N' + 1, _, _, _, _, _, _, _, .pj (a.mono (MM_le (Nat.le_max_left _ _))) (a'.mono (MM_le (Nat.le_max_right _ _))),
      T', k', by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .rz _ _, T, e, by simp [own]; omega⟩
  · exact ⟨1, _, _, _, _, _, _, _, .rp _ _, T, e, by simp [own]; omega⟩

theorem vpOK (ok : C.Ok U) {n} (HR : RdH C n) (HT : TcH C n) {fin} (f : ℕ) {t b s p h w i} (T : C.Tl t b s p)
    (e : C.vp fin f b s h w i = true) (le : p + own h + w.length ≤ n) : ∃ N t' h' j b' s' p', Vr (MM N) t h w t' h' j ∧
      C.Tl t' b' s' p' ∧ fin b' s' h' (i + j) = true ∧ p' + own h' ≤ p + own h + w.length := by
  induction f generalizing t b s p h w i with
  | zero => simp [vp] at e
  | succ f ih =>
    cases w with
    | nil => exact ⟨0, t, h, 0, b, s, p, .nil _ _, T, e, by simp⟩
    | cons x w =>
      rw [List.length_cons] at le
      obtain ⟨N, c, t1, h1, g, b1, s1, p1, a, T1, e1, l⟩ := mvOK ok HR HT T e (by omega)
      have e1 : C.vp fin f b1 s1 h1 (g ++ w) (i + c.toNat) = true := by rw [fo_eq] at e1; cases c <;> exact e1
      obtain ⟨N', t2, h2, j, b2, s2, p2, v, T2, e2, l2⟩ := ih T1 e1 (by rw [List.length_append]; omega)
      rw [List.length_append] at l2
      refine ⟨max N N', t2, h2, j + c.toNat, b2, s2, p2, .cons (MM_le (Nat.le_max_left _ _) _ _ _ _ _ _ _ a)
        (v.mono (MM_le (Nat.le_max_right _ _))), T2, ?_, by rw [List.length_cons]; omega⟩
      rw [show i + (j + c.toNat) = i + c.toNat + j by omega]
      exact e2

theorem xpOK (ok : C.Ok U) {n} (HR : RdH C n) (HT : TcH C n) {fin} (f : ℕ) {t b s p h w} (T : C.Tl t b s p)
    (e : C.xp fin f b s h w = true) (le : p + own h + w.length ≤ n) : ∃ N t' h' j m b' s' p',
      Xp (MM N) t h w (.b t' h' (j + 1) m) ∧ C.Tl t' b' s' p' ∧ fin b' s' h' j m = true ∧
      p' + own h' + m + 1 ≤ p + own h + w.length := by
  induction f generalizing t b s p h w with
  | zero => simp [xp] at e
  | succ f ih =>
    cases w with
    | nil => simp [xp] at e
    | cons x w =>
      rw [List.length_cons] at le
      obtain ⟨N, c, t1, h1, g, b1, s1, p1, a, T1, e1, l⟩ := mvOK ok HR HT T e (by omega)
      cases c with
      | false =>
        obtain ⟨N', t2, h2, j, m, b2, s2, p2, v, T2, e2, l2⟩ := ih T1 e1 (by rw [List.length_append]; omega)
        rw [List.length_append] at l2
        exact ⟨max N N', t2, h2, j, m, b2, s2, p2, .go (MM_le (Nat.le_max_left _ _) _ _ _ _ _ _ _ a)
          (v.mono (MM_le (Nat.le_max_right _ _))), T2, e2, by rw [List.length_cons]; omega⟩
      | true =>
        simp only [cond_true] at e1
        cases q : spl (g ++ w) with
        | none => rw [q] at e1; simp at e1
        | some y =>
          obtain ⟨v, m⟩ := y
          rw [q] at e1
          have q := spl_ok q
          have ql : g.length + w.length = v.length + (m + 1) := by
            rw [← List.length_append, q, List.length_append, len_gp]
          obtain ⟨N', t2, h2, j, b2, s2, p2, v2, T2, e2, l2⟩ := vpOK ok HR HT f T1 e1 (by omega)
          rw [Nat.zero_add] at e2
          exact ⟨max N N', t2, h2, j, m, b2, s2, p2, .tick (MM_le (Nat.le_max_left _ _) _ _ _ _ _ _ _ a) q
            (v2.mono (MM_le (Nat.le_max_right _ _))), T2, e2, by rw [List.length_cons]; omega⟩

theorem ops (ok : C.Ok U) (n : ℕ) : RdH C n ∧ TcH C n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ _ _ _ _ _ _ h => by omega⟩
  | succ n ih =>
    refine ⟨fun t c r p a h x L T k d e le => ?_, fun t c r p a h m L T k d e le => ?_⟩
    · obtain ⟨f, g⟩ := ok.hR _ _ _ _ _ k e
      subst d
      obtain ⟨N, t', h', j, b', s', p', v, T', q, l⟩ := vpOK ok ih.1 ih.2 f T g (by simp; omega)
      rw [List.any_eq_true] at q
      obtain ⟨⟨a', i⟩, m, q⟩ := q
      simp only [Bool.and_eq_true] at q
      obtain ⟨q1, q3, q2⟩ := q
      have q1 := Nat.eq_of_beq_eq_true q1
      rw [Nat.zero_add] at q1
      subst q1
      exact ⟨N, t', h', _, b', s', p', a', v, T', q2, pq_eq q3, m, by simpa using l⟩
    · obtain ⟨f, g⟩ := ok.hT _ _ _ _ _ k e
      subst d
      obtain ⟨N, t', h', j, m', b', s', p', v, T', q, l⟩ := xpOK ok ih.1 ih.2 f T g (by rw [len_gp]; omega)
      rw [List.any_eq_true] at q
      obtain ⟨⟨a', i, m2⟩, y, q⟩ := q
      simp only [Bool.and_eq_true, mn_eq] at q
      obtain ⟨q1, q2, q4, q3⟩ := q
      have q1 := Nat.eq_of_beq_eq_true q1
      have q2 := Nat.eq_of_beq_eq_true q2
      subst q1; subst q2
      rw [len_gp] at l
      exact ⟨N, t', h', j, _, b', s', p', a', v, T', q3, pq_eq q4, y, by omega⟩

end Ct

/-! ### The right end -/

namespace Ct
variable {C : Ct} {U : ℕ → ℕ → Bool}

/-- The row reads a word (at some depth). -/
theorem feed (ok : C.Ok U) (w : List Bool) {t b s p k} (T : C.Tl t b s p)
    (e : C.fd w b s k = true) : ∃ N t' b' s' p', Feed (MM N) t w t' ∧ C.Tl t' b' s' p' ∧ k b' s' = true := by
  obtain ⟨N, t', b', s', p', a, T', k, _⟩ := fdOK ok (ops ok (p + w.length)).1 w T e (Nat.le_refl _)
  exact ⟨N, t', b', s', p', a, T', k⟩

/-- a last slip that is here is in no phase `z` -/
def Nz (t : Row) : Prop := ∀ E h l, t = (E, (h, 0) :: l) → nz h = true

theorem Nz.feed {N t w t'} (f : Feed (MM N) t w t') (m : true ∈ w) : Nz t' := by
  cases f with
  | nil => intro _ _ _ e; simp at e
  | cons v =>
    intro E h l e
    simp only [Prod.mk.injEq, List.cons.injEq] at e
    obtain ⟨_, ⟨rfl, e⟩, _⟩ := e
    exact v.nz (by omega) (Or.inr m)

theorem krS (ok : C.Ok U) {E l h s c r p a m} (T : C.Tl (E, l) c r p) (k : C.Lk c r a = true) (d : C.hd a = h)
    (e : C.rd U (gp m) a (min s C.K) = true) (z : m = 0 → s = 0 → nz h = true) :
    ∃ N o, Kr (MM N) (E, (h, s) :: l) m o ∧ C.JS U o := by
  obtain ⟨N, t', b', s', p', f, T', u⟩ := feed ok (gp m) (Tl.s s T k d) e
  cases f with
  | @cons _ _ _ _ E' l' h' n _ v =>
    cases T' with
    | s _ T' k' d' =>
      cases s with
      | succ s => exact ⟨N, _, .far _ _ _ _ _, N, _, _, _, _, _, _, _, v, T', k', d', u⟩
      | zero =>
        rcases v.here (MM.bk N) with ⟨rfl, x⟩ | ⟨t3, h3, n3, i, n4, x, w, rfl⟩
        · rw [Nat.add_zero, Nat.zero_min] at u
          refine ⟨N, _, .near x, ?_, _, _, _, _, T', k', d', u⟩
          cases m with
          | zero => exact v.nz rfl (Or.inl (z rfl rfl))
          | succ m => exact v.nz rfl (Or.inr (by simp [gp]))
        · rw [Nat.zero_add] at u
          exact ⟨N, _, .near x, N, _, _, _, _, _, _, _, w, T', k', d', u⟩

theorem kr (ok : C.Ok U) {t b s p m} (T : C.Tl t b s p) (e : C.ku U m b s = true) (z : m = 0 → Nz t) :
    ∃ N o, Kr (MM N) t m o ∧ C.JS U o := by
  cases T with
  | s s0 T k d =>
    rw [ku, ok.eL _ _ _ k, cond_false] at e
    exact krS ok T k d e fun m0 s1 => by subst s1; exact z m0 _ _ _ rfl
  | e c =>
    rw [ku, ok.eE _ _ _ c, cond_true, Bool.and_eq_true, List.all_eq_true] at e
    obtain ⟨N, E', l, h, j, c', r, p', a, v, T, g, d, q, _⟩ := ok.eN _ _ _ c e.1
    have e := e.2 _ q
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at e
    obtain ⟨N', o, x, y⟩ := krS (s := j) ok T g d e.1 fun m0 s1 => by
      rcases e.2 with (e | e) | e
      · subst m0; simp at e
      · subst s1; simp at e
      · rw [← d]; exact e
    exact ⟨max N N', o, .birth (v.mono (MM_le (Nat.le_max_left _ _))) (x.mono (MM_le (Nat.le_max_right _ _))), y⟩

theorem turn (ok : C.Ok U) {N t m t0 b s p} (f : Feed (MM N) t (gp (m + 1)) t0) (T : C.Tl t0 b s p)
    (e : C.ku U 0 b s = true) : Turn (C.JS U) t m := by
  obtain ⟨N', o, x, y⟩ := kr ok T e fun _ => Nz.feed f (by simp [gp])
  have B := MM.bk (max N N')
  obtain ⟨o1, a, b⟩ := (x.mono (MM_le (Nat.le_max_right N N'))).splitZ B (f.mono (MM_le (Nat.le_max_left _ _)))
  exact ⟨_, o1, o, a, b, y⟩

/-- one more letter `P` and the signal turns -/
theorem turnP (ok : C.Ok U) {N t m t1 b s p} (f : Feed (MM N) t (gp m) t1) (T : C.Tl t1 b s p)
    (u : C.fd [true] b s (fun a s => C.ku U 0 a s) = true) : Turn (C.JS U) t m := by
  obtain ⟨N', t0, b0, s0, p0, g, T0, e⟩ := feed ok [true] T u
  have h := f.join' g
  rw [← gp_snoc] at h
  exact turn ok h T0 e

theorem endOK (ok : C.Ok U) (o : TS) (j : C.JS U o) : EndOK (C.JS U) o := by
  match o, j with
  | .n E m, ⟨b, p, c, u⟩ => exact turnP (N := 0) ok (.nil _ _) (.e c) (ok.uE _ _ _ c u)
  | .b (E, l) h (s + 1) m, ⟨N, ⟨E', l'⟩, h', n, c, r, p, a, v, T, k, d, u⟩ =>
    refine turnP ok (.cons v) (.s (s + n) T k d) ?_
    have K0 := ok.K0
    obtain ⟨i, hi⟩ : ∃ i, min (s + 1 + n) C.K = i + 1 := ⟨min (s + 1 + n) C.K - 1, by omega⟩
    rw [hi] at u
    by_cases q : s + n < C.K
    · rw [show min (s + n) C.K = i by omega]; exact (ok.uR _ _ u).1
    · rw [show min (s + n) C.K = i + 1 by omega]; exact (ok.uR _ _ u).2 (by omega)
  | .a t h, ⟨z, c, r, p, a, T, k, d, u⟩ =>
    have e := ok.uX _ _ _ k u
    rw [d] at e
    match h, z, e with
    | .p k, _, e => exact kr ok T e (fun h => by omega)
    | .pp k, _, e =>
      obtain ⟨N, t1, b, s, p, f, T1, e⟩ := feed ok _ T e
      obtain ⟨N', o, x, y⟩ := kr ok T1 e fun _ => Nz.feed f (by simp [gp])
      exact ⟨max N N', t1, o, f.mono (MM_le (Nat.le_max_left _ _)), x.mono (MM_le (Nat.le_max_right _ _)), y⟩
    | .pz k 0, _, e =>
      obtain ⟨N, t1, b, s, p, f, T1, e⟩ := feed ok _ T e
      refine ⟨N, t1, f, ?_⟩
      cases T1 with
      | e c =>
        rw [ok.eE _ _ _ c, cond_true] at e
        obtain ⟨N', t2, b2, s2, p2, g, T2, u⟩ := feed ok _ (.e c) e
        cases g with
        | nil => cases T2 with | e c => exact ⟨_, _, c, u⟩
      | s s0 T1 k1 d1 =>
        rw [ok.eL _ _ _ k1, cond_false, mn_eq, show min (min s0 C.K + 1) C.K = min (s0 + 1) C.K by omega] at e
        obtain ⟨N', t2, b2, s2, p2, g, T2, u⟩ := feed ok _ (.s (s0 + 1) T1 k1 d1) e
        cases g with
        | cons v => cases T2 with | s _ T2 k2 d2 => exact ⟨N', _, _, _, _, _, _, _, v, T2, k2, d2, u⟩
    | .pz k 1, _, e => exact kr ok T e (fun h => by omega)
    | .pz k (j + 2), _, e =>
      obtain ⟨N, t1, b, s, p, f, T1, e⟩ := feed ok _ T e
      obtain ⟨N', o, x, y⟩ := kr ok T1 e (fun h => by omega)
      exact ⟨max N N', t1, o, f.mono (MM_le (Nat.le_max_left _ _)), x.mono (MM_le (Nat.le_max_right _ _)), y⟩
    | .r m, _, e =>
      obtain ⟨N, t1, b, s, p, f, T1, e⟩ := feed ok _ T e
      exact turn ok f T1 e

/-- **A certificate that holds the row of one real tape shows that the machine never halts.** -/
theorem halt (ok : C.Ok U) (T : ℕ) (u b v) (hT : run T = some (cf u b v)) (h : Gd (C.JS U) u b v) : ∀ n, run n ≠ none :=
  final (endOK ok) T u b v hT h

end Ct

/-! ### Tables -/

/-- Binary tree of numbers; the leaf for index `i` is found by the bits of `i`, lowest first. -/
inductive Tr where
  | lf (n : ℕ)
  | nd (a b : Tr)

def Tr.get : Tr → ℕ → ℕ
  | .lf n, _ => n
  | .nd a b, i => bif Nat.beq (Nat.land i 1) 0 then a.get (Nat.shiftRight i 1) else b.get (Nat.shiftRight i 1)

/-- a phase from its number -/
def phc (c : ℕ) : Ph :=
  fo (Nat.land (Nat.shiftRight c 3) 15) fun k => match Nat.land c 7 with
    | 0 => .z k
    | 1 => .p k
    | 2 => .pp k
    | 3 => fo (Nat.shiftRight c 7) fun j => .pz k j
    | _ => .r k

/-- pairs (state, crossings) in fields of 18 bits -/
def dR : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, v => bif Nat.beq v 0 then [] else fo (Nat.land (Nat.shiftRight v 3) 32767) fun a =>
      fo (Nat.land (Nat.shiftRight v 1) 3) fun n => (a, n) :: fo (Nat.shiftRight v 18) (dR f)

/-- triples (state, spare hits, group) for the group `m`, in fields of 28 bits -/
def dT (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | f + 1, v => bif Nat.beq v 0 then [] else bif Nat.beq (Nat.land (Nat.shiftRight v 1) 15) m then
      fo (Nat.land (Nat.shiftRight v 12) 32767) fun a => fo (Nat.land (Nat.shiftRight v 9) 7) fun s =>
        fo (Nat.land (Nat.shiftRight v 5) 15) fun k => (a, s, k) :: fo (Nat.shiftRight v 28) (dT m f)
    else fo (Nat.shiftRight v 28) (dT m f)

/-- Is `a` one of the numbers in fields of 16 bits before the first 0? -/
def mem : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, v, a => !Nat.beq v 0 && (Nat.beq (Nat.land v 65535) a || fo (Nat.shiftRight v 16) fun v => mem f v a)

/-- a test for all of them -/
def all (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, v => Nat.beq v 0 || (fo (Nat.land v 65535) p && fo (Nat.shiftRight v 16) (all p f))

theorem all_mem (p : ℕ → Bool) (f v a : ℕ) (h : all p f v = true) (m : mem f v a = true) : p a = true := by
  induction f generalizing v with
  | zero => simp [mem] at m
  | succ f ih =>
    simp only [all, mem, fo_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h m
    rcases h with h | h
    · rw [h] at m; simp at m
    · rcases m.2 with k | k
      · rw [← Nat.eq_of_beq_eq_true k]; exact h.1
      · exact ih _ h.2 k

/-- a test for the numbers from `a` on, `k` of them -/
def rng (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, a => p a && fo (Nat.succ a) (rng p k)

theorem rng_ok (p : ℕ → Bool) (k a : ℕ) (h : rng p k a = true) (i : ℕ) (h1 : a ≤ i) (h2 : i < a + k) : p i = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [rng, fo_eq, Bool.and_eq_true] at h
    by_cases e : i = a
    · rw [e]; exact h.1
    · exact ih _ h.2 (by omega) (by omega)

/-- The data. `n` states, the first `e0` are words at the left end. `H`: phases (for a word: its kind, see `Wd`).
`R0`, `R1`: reactions to `Z`, `P`. `T`: touches. `L`: for a tail state the numbers of its lists of heads (16 bits each),
`Q`: these lists (heads plus one). `U`: right end. `K`: cap of the spare hits. `b0`: the word that is hit, `nb`: the
newborn that has read it, `n1`: the word left of the newborn. `W`: potentials of the words, 8 bits each. -/
structure Dt where
  n : ℕ
  e0 : ℕ
  K : ℕ
  b0 : ℕ
  nb : ℕ
  n1 : ℕ
  W : ℕ
  H : Tr
  R0 : Tr
  R1 : Tr
  T : Tr
  L : Tr
  Q : Tr
  U : Tr

/-- `Z P P (Z P)^c` -/
def ch : ℕ → List Bool
  | 0 => [false, true, true]
  | c + 1 => ch c ++ [false, true]

/-- the words at the left end, by kind -/
def Wd : ℕ → List Bool → Prop
  | 0, E => E = []
  | 1, E => E = [false]
  | 2, E => E = [false, true]
  | 3, E => ∃ c, E = ch c
  | 4, E => ∃ c, E = ch c ++ [false]
  | 5, E => ∃ c, E = ch (c + 1)
  | 6, E => ∃ c, E = ch (c + 1) ++ [false]
  | _, _ => False

/-- kinds after one more letter -/
def wdS : ℕ → Bool → ℕ → Bool
  | 0, false, 1 => true
  | 1, true, 2 => true
  | 2, true, 3 => true
  | 3, false, 4 => true
  | 4, true, 3 => true
  | 4, true, 5 => true
  | 5, false, 6 => true
  | 5, false, 4 => true
  | 6, true, 5 => true
  | 6, true, 3 => true
  | _, _, _ => false

theorem wdS_ok {k x k' E} (h : wdS k x k' = true) (w : Wd k E) : Wd k' (E ++ [x]) := by
  unfold wdS at h
  split at h <;> simp only [Wd] at w ⊢
  · subst w; rfl
  · subst w; rfl
  · subst w; exact ⟨0, rfl⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c, rfl⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c + 1, by simp [ch]⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c, by simp [ch]⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c, rfl⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c + 1, rfl⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c + 1, by simp [ch]⟩
  · obtain ⟨c, rfl⟩ := w; exact ⟨c + 2, by simp [ch]⟩
  · simp at h

/-- A new slip reads the word at the left end. -/
theorem born (c : ℕ) : Vr (MM 2) ([], []) (.z 0) (ch (c + 1)) (ch c, []) (.pp 0) 0 := by
  have S (E : List Bool) (k : ℕ) : Vr (MM 2) (E, []) (.pp k) [false, true] (E ++ gp (k + 1), []) (.pp 0) 0 :=
    .cons (n := 0) (c := false) (.ppz (.nil _ _)) (.cons (n := 0) (c := false) (.zp _ _)
      (.cons (n := 0) (c := false) (.pp _ _) (.nil _ _)))
  induction c with
  | zero =>
    exact .cons (n := 0) (c := false) (.zz _ _) (.cons (n := 0) (c := false) (.zp _ _)
      (.cons (n := 0) (c := false) (.pp _ _) (S [] 1)))
  | succ c ih => exact ih.join (S (ch c) 0)

namespace Dt
variable (D : Dt)

def R (a : ℕ) (x : Bool) : Option (List (ℕ × ℕ)) :=
  fo (bif x then D.R1.get a else D.R0.get a) fun v => bif Nat.beq v 0 then none else some (dR 99 v)

def tt (a m : ℕ) : Option (List (ℕ × ℕ × ℕ)) :=
  fo (D.T.get a) fun v => bif Nat.beq v 0 then none else match dT m 99 v with
    | [] => none
    | q :: L => some (q :: L)

/-- the list of heads behind tail state `c` with `r` spare hits -/
def hs (c r : ℕ) : ℕ := fo (Nat.land (Nat.shiftRight (D.L.get c) (Nat.mul 16 r)) 65535) D.Q.get

def Lk (c r a : ℕ) : Bool :=
  Nat.blt c D.n && (Nat.blt r 6 && fo (D.hs c r) fun v => mem 999 v (Nat.succ a))

/-- potential of a word -/
def pt (b : ℕ) : ℕ := Nat.land (Nat.shiftRight D.W (Nat.mul 8 b)) 255

/-- The certificate of the data. -/
def ct : Ct where
  K := D.K
  hd a := phc (D.H.get a)
  R := D.R
  T := D.tt
  Lk := D.Lk
  Cls b E p := b < D.e0 ∧ p = D.pt b ∧ Wd (D.H.get b) E
  isE a := Nat.blt a D.e0
  Nb _ := [(D.nb, 0)]
  bn b := Nat.beq b D.b0

/-- end states: bit `s` of the number of `a` -/
def u (a s : ℕ) : Bool := Nat.blt a D.n && (Nat.blt s 6 && Nat.beq (Nat.land (Nat.shiftRight (D.U.get a) s) 1) 1)

def finR (L : List (ℕ × ℕ)) (b s : ℕ) (h : Ph) (n : ℕ) : Bool := L.any fun q =>
  Nat.beq q.2 n && (pq (D.ct.hd q.1) h && D.ct.Lk b s q.1)

def finT (L : List (ℕ × ℕ × ℕ)) (b s : ℕ) (h : Ph) (n m : ℕ) : Bool := L.any fun q =>
  Nat.beq q.2.1 (mn n D.ct.K) && (Nat.beq q.2.2 m && (pq (D.ct.hd q.1) h && D.ct.Lk b s q.1))

/-- a question about a letter -/
def aR (F c r a : ℕ) (x : Bool) : Bool := match D.R a x with
  | none => true
  | some L => D.ct.vp (D.finR L) F c r (D.ct.hd a) [x] 0

/-- a question about a touch -/
def aT (F c r a m : ℕ) : Bool := match D.tt a m with
  | none => true
  | some L => D.ct.xp (D.finT L) F c r (D.ct.hd a) (gp m)

/-- the questions to one link -/
def ask (F c r a : ℕ) : Bool :=
  !Nat.blt a D.e0 && (D.aR F c r a false && (D.aR F c r a true && (
  (Nat.beq (D.T.get a) 0 || rng (D.aT F c r a) 16 0) && (!D.u a 0 || D.ct.ex D.u c r (D.ct.hd a)))))

/-- all links behind one tail state -/
def tail (F c : ℕ) : Bool := rng (fun r => fo (D.hs c r) (all (fun a => fo (Nat.pred a) (D.ask F c r)) 999)) 6 0

/-- the last slip reads `P`, then `Z` -/
def tOk (a : ℕ) : Bool := Nat.beq (D.U.get a) 0 || (rng (fun s => !D.u a (Nat.succ s) ||
    ((D.ct.fd [true] a s fun a s => D.ct.ku D.u 0 a s) && (!Nat.beq (Nat.succ s) D.K ||
      D.ct.fd [true] a (Nat.succ s) fun a s => D.ct.ku D.u 0 a s))) 6 0 &&
  (!D.u a 0 || (!Nat.blt a D.e0 || D.ct.fd [true] a 0 fun a s => D.ct.ku D.u 0 a s)))

/-- the words at the left end -/
def eOk (b : ℕ) : Bool :=
  rng (fun x => match D.R b (Nat.beq x 1) with
    | none => true
    | some L => L.any fun q => Nat.beq q.2 0 && (Nat.blt q.1 D.e0 && (wdS (D.H.get b) (Nat.beq x 1) (D.H.get q.1) &&
        Nat.ble (D.pt q.1) (Nat.succ (D.pt b))))) 2 0 &&
  (Nat.beq (D.T.get b) 0 || (Nat.beq b D.b0 && rng (fun m => match D.tt b m with
    | none => true
    | some L => D.ct.ht D.nb 0 m fun a s m' => L.contains (a, s, m')) 16 0))

/-- the birth -/
def bOk : Bool := Nat.blt 0 D.K && (Nat.blt D.K 6 && (Nat.beq (D.H.get D.b0) 5 && (Nat.blt D.n1 D.e0 && (Nat.beq (D.H.get D.n1) 3 &&
  (D.Lk D.n1 0 D.nb && (pq (D.ct.hd D.nb) (.pp 0) && Nat.ble (D.pt D.n1 + 3) (D.pt D.b0)))))))

end Dt

theorem dT_big {m : ℕ} (h : 16 ≤ m) (f v : ℕ) : dT m f v = [] := by
  induction f generalizing v with
  | zero => rfl
  | succ f ih =>
    have l : Nat.land (Nat.shiftRight v 1) 15 < 16 := Nat.lt_succ_of_le Nat.and_le_right
    have e : Nat.beq (Nat.land (Nat.shiftRight v 1) 15) m = false := by
      cases e : Nat.beq (Nat.land (Nat.shiftRight v 1) 15) m
      · rfl
      · have := Nat.eq_of_beq_eq_true e; omega
    simp only [dT, fo_eq, e, cond_false, ih]
    cases Nat.beq v 0 <;> rfl

theorem blt_ok {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

namespace Dt
variable {D : Dt}

theorem tt_small {a m L} (h : D.tt a m = some L) : m < 16 ∧ Nat.beq (D.T.get a) 0 = false := by
  simp only [tt, fo_eq] at h
  cases e : Nat.beq (D.T.get a) 0
  · refine ⟨?_, rfl⟩
    by_cases k : m < 16
    · exact k
    · rw [e, dT_big (by omega)] at h; simp at h
  · rw [e] at h; simp at h

theorem lk {F c r a} (hL : ∀ c < D.n, D.tail F c = true) (h : D.Lk c r a = true) : D.ask F c r a = true := by
  simp only [Lk, fo_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have t := rng_ok _ _ _ (hL c (blt_ok h1)) r (Nat.zero_le _) (by have := blt_ok h2; omega)
  simp only [fo_eq] at t
  have := all_mem _ _ _ _ t h3
  simpa only [fo_eq, Nat.pred_succ] using this

theorem uu {a s : ℕ} (h : D.u a s = true) : a < D.n ∧ Nat.beq (D.U.get a) 0 = false ∧ s < 6 := by
  simp only [u, Bool.and_eq_true] at h
  refine ⟨blt_ok h.1, ?_, blt_ok h.2.1⟩
  cases e : Nat.beq (D.U.get a) 0
  · rfl
  · have h := h.2.2
    rw [Nat.eq_of_beq_eq_true e] at h
    have z : Nat.land (Nat.shiftRight 0 s) 1 = 0 := by
      have : Nat.shiftRight 0 s = 0 := Nat.zero_shiftRight s
      rw [this]; rfl
    rw [z] at h; simp at h

/-- The data pass the tests, so they are a certificate. -/
theorem ok {F : ℕ} (hB : D.bOk = true) (hL : ∀ c < D.n, D.tail F c = true) (hU : ∀ a < D.n, D.tOk a = true)
    (hE : ∀ b < D.e0, D.eOk b = true) : D.ct.Ok D.u := by
  simp only [bOk, Bool.and_eq_true] at hB
  obtain ⟨b1, _, b3, b4, b5, b6, b7, b8⟩ := hB
  have A {c r a} (h : D.Lk c r a = true) := lk hL h
  simp only [ask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at A
  refine ⟨blt_ok b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c r a x L h e
    obtain ⟨_, h1, h2, _⟩ := A h
    have e : D.R a x = some L := e
    cases x
    · rw [aR, e] at h1; exact ⟨F, h1⟩
    · rw [aR, e] at h2; exact ⟨F, h2⟩
  · intro c r a m L h e
    obtain ⟨_, _, _, h3, _⟩ := A h
    have e : D.tt a m = some L := e
    obtain ⟨m1, m2⟩ := tt_small e
    rcases h3 with h3 | h3
    · rw [m2] at h3; simp at h3
    · have := rng_ok _ _ _ h3 m (Nat.zero_le _) (by omega)
      rw [aT, e] at this
      exact ⟨F, this⟩
  · intro c r a h; exact (A h).1
  · intro b E p h; exact Nat.ble_eq_true_of_le h.1
  · intro b E p x L h e
    obtain ⟨h1, rfl, h3⟩ := h
    have t := hE b h1
    simp only [eOk, Bool.and_eq_true] at t
    have t := rng_ok _ _ _ t.1 (bif x then 1 else 0) (Nat.zero_le _) (by cases x <;> simp)
    have e : D.R b x = some L := e
    have : Nat.beq (bif x then 1 else 0) 1 = x := by cases x <;> rfl
    rw [this, e] at t
    simp only [List.any_eq_true, Bool.and_eq_true] at t
    obtain ⟨⟨b', i⟩, m, t1, t2, t3, t4⟩ := t
    have t1 := Nat.eq_of_beq_eq_true t1
    simp only at t1 t2 t3 t4
    subst t1
    exact ⟨b', D.pt b', m, ⟨blt_ok t2, rfl, wdS_ok t3 h3⟩, Nat.le_of_ble_eq_true t4⟩
  · intro b E p h hb
    obtain ⟨h1, rfl, h3⟩ := h
    have hb : b = D.b0 := Nat.eq_of_beq_eq_true hb
    subst hb
    rw [Nat.eq_of_beq_eq_true b3] at h3
    obtain ⟨c, rfl⟩ := h3
    refine ⟨2, ch c, [], .pp 0, 0, D.n1, 0, D.pt D.n1, D.nb, born c, .e ⟨blt_ok b4, rfl, ?_⟩, b6, pq_eq b7, ?_, ?_⟩
    · rw [Nat.eq_of_beq_eq_true b5]; exact ⟨c, rfl⟩
    · rw [Nat.zero_min]; exact List.mem_singleton.2 rfl
    · have := Nat.le_of_ble_eq_true b8
      simp only [own]; omega
  · intro b E p m L h e
    have t := hE b h.1
    simp only [eOk, Bool.and_eq_true, Bool.or_eq_true] at t
    have e : D.tt b m = some L := e
    obtain ⟨m1, m2⟩ := tt_small e
    rcases t.2 with t | t
    · rw [m2] at t; simp at t
    · refine ⟨t.1, fun q hq => ?_⟩
      have := rng_ok _ _ _ t.2 m (Nat.zero_le _) (by omega)
      rw [e] at this
      rw [List.mem_singleton.1 hq]
      exact this
  · intro a s h
    obtain ⟨h1, h2, l⟩ := uu h
    have t := hU a h1
    simp only [tOk, h2, Bool.false_or, Bool.and_eq_true] at t
    have t := rng_ok _ _ _ t.1 s (Nat.zero_le _) (by omega)
    rw [show Nat.succ s = s + 1 from rfl, h] at t
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at t
    refine ⟨t.1, fun e => ?_⟩
    rcases t.2 with t | t
    · rw [show s + 1 = D.K from e, Nat.beq_refl] at t; simp at t
    · exact t
  · intro b E p c h
    obtain ⟨h1, h2, _⟩ := uu h
    have t := hU b h1
    simp only [tOk, h2, Bool.false_or, Bool.and_eq_true] at t
    have t := t.2
    rw [h, show Nat.blt b D.e0 = true from Nat.ble_eq_true_of_le c.1] at t
    simpa using t
  · intro c r a h hu
    obtain ⟨_, _, _, _, h4⟩ := A h
    rcases h4 with h4 | h4
    · rw [hu] at h4; simp at h4
    · exact h4

/-- **The data and one real tape show that the machine never halts.** -/
theorem never {F : ℕ} (hB : D.bOk = true) (hL : ∀ c < D.n, D.tail F c = true) (hU : ∀ a < D.n, D.tOk a = true)
    (hE : ∀ b < D.e0, D.eOk b = true) (T : ℕ) (u b v) (hT : run T = some (cf u b v)) (h : Gd (D.ct.JS D.u) u b v) :
    ∀ n, run n ≠ none := Ct.halt (ok hB hL hU hE) T u b v hT h

end Dt

/-! ### Computing the row of a real tape -/

/-- One letter, computed: does the slip cross, row left of it, phase, letters given back. -/
abbrev Fn := Row → Ph → Bool → Option (Bool × Row × Ph × List Bool)

namespace Sim

def vr (m : Fn) : ℕ → Row → Ph → List Bool → ℕ → Option (Row × Ph × ℕ)
  | 0, _, _, _, _ => none
  | _ + 1, t, h, [], n => some (t, h, n)
  | f + 1, t, h, x :: w, n => match m t h x with
    | none => none
    | some (c, t, h, p) => vr m f t h (p ++ w) (n + c.toNat)

def xr (m : Fn) : ℕ → Row → Ph → List Bool → Option TS
  | 0, _, _, _ => none
  | _ + 1, t, h, [] => some (.a t h)
  | f + 1, t, h, x :: w => match m t h x with
    | none => none
    | some (false, t, h, p) => xr m f t h (p ++ w)
    | some (true, t, h, p) => match Ct.spl (p ++ w) with
      | none => none
      | some (v, i) => match vr m f t h v 0 with
        | none => none
        | some (t, h, n) => some (.b t h (n + 1) i)

def fe (m : Fn) (F : ℕ) : Row → List Bool → Option Row
  | (E, []), w => some (E ++ w, [])
  | (E, (h, s) :: l), w => match vr m F (E, l) h w 0 with
    | none => none
    | some ((E, l), h, n) => some (E, (h, s + n) :: l)

def h1 (m : Fn) (F : ℕ) (E : List Bool) (h : Ph) (l : List (Ph × ℕ)) (i : ℕ) : ℕ → Option (Row × ℕ)
  | s + 1 => some ((E, (h, s) :: l), i)
  | 0 => match xr m F (E, l) h (gp i) with
    | some (.b (E, l) h (s + 1) i) => some ((E, (h, s) :: l), i)
    | _ => none

def hi (m : Fn) (F : ℕ) : Row → ℕ → Option (Row × ℕ)
  | (E, (h, s) :: l), i => h1 m F E h l i s
  | (E, []), i => match vr m F ([], []) (.z 0) E 0 with
    | none => none
    | some ((E, l), h, n) => h1 m F E h l i n

def mv (m : Fn) (F : ℕ) : Fn := fun t h x => match h, x with
  | .z k, false => some (false, t, .z (k + 1), [])
  | .z k, true => some (false, t, .p k, [])
  | .p k, false => some (false, t, .pz k 0, [])
  | .p k, true => some (false, t, .pp k, [])
  | .pz k j, false => some (false, t, .pz k (j + 1), [])
  | .pp k, true => (fe m F t (gp (k + 1))).map fun t => (true, t, .z 0, [false])
  | .pp k, false => (fe m F t (gp (k + 1))).map fun t => (false, t, .z 0, [true])
  | .pz k 0, true => (hi m F t (k + 2)).map fun q => (false, q.1, .r q.2, [])
  | .pz k (j + 1), true => match fe m F t (gp (k + 2) ++ List.replicate j false) with
    | none => none
    | some t => (hi m F t 0).map fun q => (false, q.1, .r q.2, [])
  | .r i, true => some (true, t, .z 0, List.replicate (i + 1) true ++ [false])
  | .r i, false => some (false, t, .z 0, List.replicate (i + 2) true)

def ev (F : ℕ) : ℕ → Fn
  | 0 => fun _ _ _ => none
  | N + 1 => mv (ev F N) F

/-- what the computation says is true -/
def Sd (m : Fn) (M : Rel) : Prop := ∀ t h x c t' h' w, m t h x = some (c, t', h', w) → M t h x c t' h' w

variable {m : Fn} {M : Rel}

theorem vr_ok (H : Sd m M) (f : ℕ) {t h w n t' h' n'} (e : vr m f t h w n = some (t', h', n')) :
    ∃ i, Vr M t h w t' h' i ∧ n' = n + i := by
  induction f generalizing t h w n with
  | zero => simp [vr] at e
  | succ f ih =>
    cases w with
    | nil => simp only [vr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨0, .nil _ _, rfl⟩
    | cons x w =>
      simp only [vr] at e
      cases g : m t h x with
      | none => rw [g] at e; simp at e
      | some q =>
        obtain ⟨c, t1, h1, p⟩ := q
        rw [g] at e
        obtain ⟨i, a, b⟩ := ih e
        exact ⟨_, .cons (H _ _ _ _ _ _ _ g) a, by omega⟩

theorem xr_ok (H : Sd m M) (f : ℕ) {t h w o} (e : xr m f t h w = some o) : Xp M t h w o := by
  induction f generalizing t h w with
  | zero => simp [xr] at e
  | succ f ih =>
    cases w with
    | nil => simp only [xr, Option.some.injEq] at e; subst e; exact .nil _ _
    | cons x w =>
      simp only [xr] at e
      cases g : m t h x with
      | none => rw [g] at e; simp at e
      | some q =>
        obtain ⟨_ | _, t1, h1, p⟩ := q
        · rw [g] at e; exact .go (H _ _ _ _ _ _ _ g) (ih e)
        · rw [g] at e
          simp only at e
          cases s : Ct.spl (p ++ w) with
          | none => rw [s] at e; simp at e
          | some y =>
            obtain ⟨v, i⟩ := y
            rw [s] at e
            simp only at e
            cases r : vr m f t1 h1 v 0 with
            | none => rw [r] at e; simp at e
            | some z =>
              obtain ⟨t2, h2, n⟩ := z
              rw [r] at e
              simp only [Option.some.injEq] at e
              obtain ⟨j, a, b⟩ := vr_ok H f r
              rw [Nat.zero_add] at b
              subst b; subst e
              exact .tick (H _ _ _ _ _ _ _ g) (spl_ok s) a

theorem fe_ok (H : Sd m M) {F t w t'} (e : fe m F t w = some t') : Feed M t w t' := by
  obtain ⟨E, _ | ⟨⟨h, s⟩, l⟩⟩ := t
  · simp only [fe, Option.some.injEq] at e; subst e; exact .nil _ _
  · simp only [fe] at e
    cases r : vr m F (E, l) h w 0 with
    | none => rw [r] at e; simp at e
    | some z =>
      obtain ⟨⟨E', l'⟩, h', n⟩ := z
      rw [r] at e
      simp only [Option.some.injEq] at e
      obtain ⟨j, a, b⟩ := vr_ok H F r
      rw [Nat.zero_add] at b
      subst b; subst e
      exact .cons a

theorem h1_ok (H : Sd m M) {F E h l i s t' i'} (e : h1 m F E h l i s = some (t', i')) :
    Hit M (E, (h, s) :: l) i t' i' := by
  cases s with
  | succ s => simp only [h1, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact .pass _ _ _ _ _
  | zero =>
    simp only [h1] at e
    split at e
    · rename_i r
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .touch (xr_ok H F r)
    · simp at e

theorem hi_ok (H : Sd m M) {F t i t' i'} (e : hi m F t i = some (t', i')) : Hit M t i t' i' := by
  obtain ⟨E, _ | ⟨⟨h, s⟩, l⟩⟩ := t
  · simp only [hi] at e
    cases r : vr m F ([], []) (.z 0) E 0 with
    | none => rw [r] at e; simp at e
    | some z =>
      obtain ⟨⟨E', l'⟩, h', n⟩ := z
      rw [r] at e
      obtain ⟨j, a, b⟩ := vr_ok H F r
      rw [Nat.zero_add] at b
      subst b
      exact .birth a (h1_ok H e)
  · exact h1_ok H e

theorem mv_ok (H : Sd m M) (F : ℕ) : Sd (mv m F) (Mv M) := by
  intro t h x c t' h' w e
  rcases h with k | k | k | ⟨k, _ | j⟩ | i <;> cases x <;> simp only [mv, Option.some.injEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .zz _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .zp _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .pz _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .pp _ _
  · cases g : fe m F t (gp (k + 1)) with
    | none => rw [g] at e; simp at e
    | some t1 =>
      rw [g] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .ppz (fe_ok H g)
  · cases g : fe m F t (gp (k + 1)) with
    | none => rw [g] at e; simp at e
    | some t1 =>
      rw [g] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .ppp (fe_ok H g)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .jz _ _ _
  · cases g : hi m F t (k + 2) with
    | none => rw [g] at e; simp at e
    | some q =>
      rw [g] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .p0 (hi_ok H g)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .jz _ _ _
  · cases g : fe m F t (gp (k + 2) ++ List.replicate j false) with
    | none => rw [g] at e; simp at e
    | some t1 =>
      rw [g] at e
      simp only at e
      cases g2 : hi m F t1 0 with
      | none => rw [g2] at e; simp at e
      | some q =>
        rw [g2] at e
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .pj (fe_ok H g) (hi_ok H g2)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .rz _ _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact .rp _ _

theorem ev_ok (F N : ℕ) : Sd (ev F N) (MM N) := by
  induction N with
  | zero => intro _ _ _ _ _ _ _ e; simp [ev] at e
  | succ N ih => exact mv_ok ih F

/-- the signal `<` in front of a group -/
def k1 (m : Fn) (F : ℕ) (E : List Bool) (h : Ph) (l : List (Ph × ℕ)) (i : ℕ) : ℕ → Option TS
  | s + 1 => some (.b (E, l) h (s + 1) i)
  | 0 => xr m F (E, l) h (gp i)

theorem k1_ok (H : Sd m M) {F E h l i s o} (e : k1 m F E h l i s = some o) : Kr M (E, (h, s) :: l) i o := by
  cases s with
  | succ s => simp only [k1, Option.some.injEq] at e; subst e; exact .far _ _ _ _ _
  | zero => exact .near (xr_ok H F e)

/-- one sign left of the signal -/
def ls (m : Fn) (F : ℕ) : TS → Lt → Option TS
  | .nul, .Z => some (.n [] 0)
  | .n E i, .Z => some (.n (E ++ gp i) 0)
  | .n E i, .P => some (.n E (i + 1))
  | .n E i, .S _ => some (.a (E ++ gp i, []) (.z 0))
  | .a t h, .Z => some (.b t h 0 0)
  | .a t h, .P => match xr m F t h [true] with
    | some (.a t h) => some (.a t h)
    | some (.b t h s i) => some (.c t h s i)
    | _ => none
  | .a (E, l) h, .S _ => some (.a (E, (h, 0) :: l) (.z 0))
  | .b t h s i, .P => some (.b t h s (i + 1))
  | .c t h s i, .P => some (.c t h s (i + 1))
  | .b t h s i, .Z => (vr m F t h (gp i) 0).map fun q => .b q.1 q.2.1 (s + q.2.2) 0
  | .c t h s i, .Z => (vr m F t h (gp i) 0).map fun q => .b q.1 q.2.1 (s + q.2.2) 0
  | .b t h s i, .S _ => (vr m F t h (gp i) 0).map fun q => .a (q.1.1, (q.2.1, s + q.2.2) :: q.1.2) (.z 0)
  | .c t h s i, .S _ => (vr m F t h (gp i) 0).map fun q => .a (q.1.1, (q.2.1, s + q.2.2) :: q.1.2) (.z 0)
  | _, _ => none

theorem ls_ok (H : Sd m M) {F q x q'} (e : ls m F q x = some q') : Ls M q x q' := by
  have V {t h i} {f : Row × Ph × ℕ → TS} (e : (vr m F t h (gp i) 0).map f = some q') :
      ∃ t' h' n, Vr M t h (gp i) t' h' n ∧ q' = f (t', h', n) := by
    cases r : vr m F t h (gp i) 0 with
    | none => rw [r] at e; simp at e
    | some z =>
      obtain ⟨t', h', n⟩ := z
      rw [r] at e
      obtain ⟨j, a, b⟩ := vr_ok H F r
      rw [Nat.zero_add] at b
      subst b
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨t', h', _, a, e.symm⟩
  unfold ls at e
  split at e
  · cases e; exact .oZ
  · cases e; exact .nZ _ _
  · cases e; exact .nP _ _
  · cases e; exact .nS _ _ _
  · cases e; exact .aZ _ _
  · split at e
    · rename_i r; cases e; exact .aP (xr_ok H F r)
    · rename_i r; cases e; exact .aQ (xr_ok H F r)
    · simp at e
  · cases e; exact .aS _ _ _ _
  · cases e; exact .bP _ _ _ _
  · cases e; exact .cP _ _ _ _
  · obtain ⟨t', h', n, a, rfl⟩ := V e; exact .bZ a
  · obtain ⟨t', h', n, a, rfl⟩ := V e; exact .cZ a
  · obtain ⟨⟨E', l'⟩, h', n, a, rfl⟩ := V e; exact .bS _ a
  · obtain ⟨⟨E', l'⟩, h', n, a, rfl⟩ := V e; exact .cS _ a
  · simp at e

/-- the word left of the signal -/
def st (m : Fn) (F : ℕ) : List Lt → Option TS
  | [] => some .nul
  | x :: u => match st m F u with
    | none => none
    | some q => ls m F q x

theorem st_ok (H : Sd m M) {F u q} (e : st m F u = some q) : StL M u q := by
  induction u generalizing q with
  | nil => cases e; exact .nil
  | cons x u ih =>
    simp only [st] at e
    cases r : st m F u with
    | none => rw [r] at e; simp at e
    | some q0 => rw [r] at e; exact .cons (ih r) (ls_ok H e)

/-- Is the row in some state with these numbers for its slips (last slip first) and its word? -/
def tl (D : Dt) (E : List Bool) : List (Ph × ℕ) → List ℕ → Option (ℕ × ℕ)
  | [], [b] => bif Nat.blt b D.e0 && (Nat.beq (D.H.get b) 5 && Nat.beq 0 0) then
      (if E = ch (E.length / 2 - 1) then (if 2 ≤ E.length / 2 then some (b, 0) else none) else none) else none
  | (h, s) :: l, a :: q => match tl D E l q with
    | none => none
    | some (c, r) => bif D.Lk c r a && pq (D.ct.hd a) h then some (a, mn s D.K) else none
  | _, _ => none

theorem tl_ok {D : Dt} {E l q a r} (e : tl D E l q = some (a, r)) : ∃ p, D.ct.Tl (E, l) a r p := by
  induction l generalizing q a r with
  | nil =>
    match q, e with
    | [b], e =>
      simp only [tl] at e
      cases g : Nat.blt b D.e0 && (Nat.beq (D.H.get b) 5 && Nat.beq 0 0) with
      | false => rw [g] at e; simp at e
      | true =>
        rw [g, cond_true] at e
        split at e
        · rename_i w
          split at e
          · rename_i w2
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            simp only [Bool.and_eq_true] at g
            refine ⟨_, .e ⟨blt_ok g.1, rfl, ?_⟩⟩
            rw [Nat.eq_of_beq_eq_true g.2.1]
            exact ⟨E.length / 2 - 2, by rw [show E.length / 2 - 2 + 1 = E.length / 2 - 1 by omega]; exact w⟩
          · simp at e
        · simp at e
  | cons x l ih =>
    obtain ⟨h, s⟩ := x
    match q, e with
    | b :: q, e =>
      simp only [tl] at e
      cases g : tl D E l q with
      | none => rw [g] at e; simp at e
      | some z =>
        obtain ⟨c, r'⟩ := z
        rw [g] at e
        simp only at e
        cases k : D.Lk c r' b && pq (D.ct.hd b) h with
        | false => rw [k] at e; simp at e
        | true =>
          rw [k, cond_true] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [Bool.and_eq_true] at k
          obtain ⟨p, T⟩ := ih g
          rw [mn_eq]
          exact ⟨_, .s s T k.1 (pq_eq k.2)⟩

/-- The tape `u < P Z` ends in a state of the certificate. -/
def go (D : Dt) (m : Fn) (F : ℕ) (u : List Lt) (q : List ℕ) : Bool :=
  match st m F u with
  | some (.b (E, l) h s i) => match k1 m F E h l i s with
    | some (.b t h (s + 1) i) => match vr m F t h (gp (i + 1)) 0 with
      | some (t, h, n) => match vr m F t h [false] 0 with
        | some ((E, l), h, n') => match q with
          | a :: q => match tl D E l q with
            | some (c, r) => D.Lk c r a && (pq (D.ct.hd a) h && D.u a (mn (s + 1 + n + n') D.K))
            | none => false
          | [] => false
        | none => false
      | none => false
    | _ => false
  | _ => false

theorem go_ok {D : Dt} {F N u q} (e : go D (ev F N) F u q = true) : Gd (D.ct.JS D.u) u false [.P, .Z] := by
  have H := ev_ok F N
  unfold go at e
  split at e
  · rename_i E l h s i e1
    split at e
    · rename_i t h2 s2 i2 e2
      split at e
      · rename_i t3 h3 n3 e3
        split at e
        · rename_i E4 l4 h4 n4 e4
          split at e
          · rename_i a q'
            split at e
            · rename_i c r e5
              simp only [Bool.and_eq_true, mn_eq] at e
              obtain ⟨p, T⟩ := tl_ok e5
              obtain ⟨j, v3, b3⟩ := vr_ok H F e3
              obtain ⟨j', v4, b4⟩ := vr_ok H F e4
              rw [Nat.zero_add] at b3 b4
              subst b3; subst b4
              refine ⟨N, _, _, _, st_ok H e1, .bL (k1_ok H e2), .cons (.bP _ _ _ _) (.cons (.bZ v3) (.nil _)), ?_⟩
              rw [show s2 + 1 + n3 = s2 + n3 + 1 by omega]
              refine ⟨N, _, _, _, c, r, p, a, v4, T, e.1, pq_eq e.2.1, ?_⟩
              rw [show s2 + n3 + 1 + n4 = s2 + 1 + n3 + n4 by omega]
              exact e.2.2
            · simp at e
          · simp at e
        · simp at e
      · simp at e
    · simp at e
  · simp at e

end Sim
def eqL : List Bool → List Bool → Bool
  | [], [] => true
  | a :: s, b :: t => (bif a then b else !b) && eqL s t
  | _, _ => false

def eqQ : State → State → Bool
  | .A, .A | .B, .B | .C, .C | .D, .D | .E, .E | .F, .F => true
  | _, _ => false

def eqC (c d : Cfg) : Bool := eqQ c.q d.q && ((bif c.h then d.h else !d.h) && (eqL c.l d.l && eqL c.r d.r))

theorem eqL_ok (s t : List Bool) (h : eqL s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [eqL]
  | cons a s ih =>
    cases t with
    | nil => simp [eqL] at h
    | cons b t =>
      simp only [eqL, Bool.and_eq_true] at h
      rw [ih t h.2]
      cases a <;> cases b <;> simp_all

theorem eqC_ok (c d : Cfg) (h : eqC c d = true) : c = d := by
  obtain ⟨q, l, x, r⟩ := c
  obtain ⟨q', l', x', r'⟩ := d
  simp only [eqC, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [eqL_ok _ _ h3, eqL_ok _ _ h4]
  have : x = x' := by cases x <;> cases x' <;> simp_all
  have : q = q' := by cases q <;> cases q' <;> first | rfl | (simp [eqQ] at h1)
  simp_all

theorem run_of (N : ℕ) (d : Cfg)
    (h : (match go N ⟨.A, [], false, []⟩ with | none => false | some c => eqC c d) = true) : run N = some d := by
  have e := run_go N ⟨.A, [], false, []⟩ 0 rfl
  rw [Nat.zero_add] at e
  rw [e]
  cases hg : go N ⟨.A, [], false, []⟩ with
  | none => rw [hg] at h; simp at h
  | some c => rw [hg] at h; rw [eqC_ok c d h]
set_option maxRecDepth 100000 in
noncomputable def DH : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 28)) (.nd (.lf 17) (.lf 10))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 28)) (.nd (.lf 27) (.lf 19))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 4) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 28)) (.nd (.lf 20) (.lf 8))) (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 28)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 2) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 2) (.lf 9))) (.nd (.nd (.lf 9) (.lf 10)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 19)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 2) (.lf 0)) (.nd (.lf 3) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 8) (.lf 16))) (.nd (.nd (.lf 8) (.lf 16)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 28)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 2) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2) (.lf 11)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 20) (.lf 3)) (.nd (.lf 9) (.lf 11))) (.nd (.nd (.lf 36) (.lf 8)) (.nd (.lf 11) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 8) (.lf 16))) (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 17) (.lf 2)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 16) (.lf 18)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 17)) (.nd (.lf 2) (.lf 17))) (.nd (.nd (.lf 19) (.lf 2)) (.nd (.lf 27) (.lf 0)))) (.nd (.nd (.nd (.lf 44) (.lf 20)) (.nd (.lf 19) (.lf 0))) (.nd (.nd (.lf 28) (.lf 28)) (.nd (.lf 9) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 1)) (.nd (.lf 10) (.lf 10))) (.nd (.nd (.lf 36) (.lf 3)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 18)) (.nd (.lf 18) (.lf 16))) (.nd (.nd (.lf 36) (.lf 18)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 9)) (.nd (.lf 16) (.lf 10))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 27) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 4) (.lf 10)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2) (.lf 3)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 17) (.lf 17)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 27)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 28) (.lf 11))) (.nd (.nd (.lf 17) (.lf 1)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 1)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 8) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 9)) (.nd (.lf 8) (.lf 8))) (.nd (.nd (.lf 8) (.lf 131)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 8)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 17) (.lf 0)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 9) (.lf 10))) (.nd (.nd (.lf 4) (.lf 8)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 10)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 10) (.lf 11)) (.nd (.lf 8) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 28)) (.nd (.lf 8) (.lf 10))) (.nd (.nd (.lf 8) (.lf 1)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 4) (.lf 28)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 28) (.lf 36))) (.nd (.nd (.lf 9) (.lf 8)) (.nd (.lf 12) (.lf 0)))) (.nd (.nd (.nd (.lf 19) (.lf 16)) (.nd (.lf 27) (.lf 0))) (.nd (.nd (.lf 10) (.lf 11)) (.nd (.lf 10) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 3) (.lf 8)) (.nd (.lf 10) (.lf 25))) (.nd (.nd (.lf 1) (.lf 16)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 8)) (.nd (.lf 11) (.lf 19))) (.nd (.nd (.lf 16) (.lf 18)) (.nd (.lf 28) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 28)) (.nd (.lf 1) (.lf 36))) (.nd (.nd (.lf 16) (.lf 25)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 28)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 10) (.lf 11)) (.nd (.lf 36) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 52)) (.nd (.lf 0) (.lf 8))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 11) (.lf 11)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 8) (.lf 16))) (.nd (.nd (.lf 9) (.lf 16)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 11) (.lf 16)) (.nd (.lf 8) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4) (.lf 28)) (.nd (.lf 9) (.lf 19))) (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 139)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 17) (.lf 28)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 28)) (.nd (.lf 9) (.lf 8))) (.nd (.nd (.lf 1) (.lf 27)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 4)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 139) (.lf 1)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 3) (.lf 11)) (.nd (.lf 8) (.lf 9))) (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 44)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 1) (.lf 10)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 25) (.lf 10))) (.nd (.nd (.lf 11) (.lf 11)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 16)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 36) (.lf 36)) (.nd (.lf 9) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 2)) (.nd (.lf 8) (.lf 8))) (.nd (.nd (.lf 3) (.lf 20)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 8) (.lf 16))) (.nd (.nd (.lf 2) (.lf 1)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 10)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 18) (.lf 17)) (.nd (.lf 44) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 20)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 9) (.lf 4)) (.nd (.lf 2) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 11)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 36) (.lf 8)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 12) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 4) (.lf 0)) (.nd (.lf 9) (.lf 36))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 28)) (.nd (.lf 25) (.lf 0))) (.nd (.nd (.lf 16) (.lf 2)) (.nd (.lf 10) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 1) (.lf 8))) (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 36) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 20)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 1) (.lf 10)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 139) (.lf 12)) (.nd (.lf 10) (.lf 9))) (.nd (.nd (.lf 11) (.lf 20)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 44) (.lf 3)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 20) (.lf 9))) (.nd (.nd (.lf 9) (.lf 24)) (.nd (.lf 139) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 3)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 36) (.lf 3)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 4)) (.nd (.lf 28) (.lf 19))) (.nd (.nd (.lf 1) (.lf 12)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 36) (.lf 25)) (.nd (.lf 36) (.lf 0))) (.nd (.nd (.lf 139) (.lf 4)) (.nd (.lf 17) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 8)) (.nd (.lf 9) (.lf 2))) (.nd (.nd (.lf 10) (.lf 16)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 3)) (.nd (.lf 9) (.lf 16))) (.nd (.nd (.lf 2) (.lf 139)) (.nd (.lf 36) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 11)) (.nd (.lf 2) (.lf 10))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 25) (.lf 28)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 8) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 36) (.lf 0)) (.nd (.lf 10) (.lf 8))) (.nd (.nd (.lf 16) (.lf 10)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 4) (.lf 8)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 8) (.lf 131)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1) (.lf 4)) (.nd (.lf 3) (.lf 16))) (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 25) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 36) (.lf 0))) (.nd (.nd (.lf 11) (.lf 2)) (.nd (.lf 17) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4) (.lf 3)) (.nd (.lf 2) (.lf 9))) (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 36) (.lf 0)))) (.nd (.nd (.nd (.lf 20) (.lf 2)) (.nd (.lf 8) (.lf 10))) (.nd (.nd (.lf 17) (.lf 2)) (.nd (.lf 20) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 19) (.lf 9))) (.nd (.nd (.lf 17) (.lf 26)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 27) (.lf 10)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 25) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 11) (.lf 28))) (.nd (.nd (.lf 10) (.lf 24)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 20)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1) (.lf 17)) (.nd (.lf 10) (.lf 16))) (.nd (.nd (.lf 11) (.lf 0)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 2)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 28) (.lf 19)) (.nd (.lf 17) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 11)) (.nd (.lf 9) (.lf 10))) (.nd (.nd (.lf 11) (.lf 27)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 18) (.lf 8)) (.nd (.lf 1) (.lf 19))) (.nd (.nd (.lf 28) (.lf 10)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 28) (.lf 8))) (.nd (.nd (.lf 28) (.lf 25)) (.nd (.lf 4) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 36)) (.nd (.lf 3) (.lf 0))) (.nd (.nd (.lf 17) (.lf 11)) (.nd (.lf 1) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 18) (.lf 11)) (.nd (.lf 8) (.lf 8))) (.nd (.nd (.lf 1) (.lf 8)) (.nd (.lf 20) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 36)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 25) (.lf 9)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 24) (.lf 11))) (.nd (.nd (.lf 28) (.lf 28)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 28) (.lf 18)) (.nd (.lf 8) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2) (.lf 9)) (.nd (.lf 18) (.lf 8))) (.nd (.nd (.lf 16) (.lf 1)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 139) (.lf 9)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 24) (.lf 9)) (.nd (.lf 11) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 8)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 2) (.lf 44)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 27) (.lf 26)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 36) (.lf 1)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 11)) (.nd (.lf 8) (.lf 9))) (.nd (.nd (.lf 17) (.lf 1)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 4)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 16) (.lf 8)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 28)) (.nd (.lf 19) (.lf 16))) (.nd (.nd (.lf 26) (.lf 10)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 2)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 2) (.lf 139)) (.nd (.lf 28) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 18)) (.nd (.lf 28) (.lf 9))) (.nd (.nd (.lf 19) (.lf 11)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 11)) (.nd (.lf 44) (.lf 16))) (.nd (.nd (.lf 19) (.lf 9)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 20) (.lf 28)) (.nd (.lf 8) (.lf 20))) (.nd (.nd (.lf 11) (.lf 26)) (.nd (.lf 131) (.lf 0)))) (.nd (.nd (.nd (.lf 25) (.lf 9)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 3) (.lf 28)) (.nd (.lf 10) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 28) (.lf 2)) (.nd (.lf 19) (.lf 8))) (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 36) (.lf 3)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1) (.lf 16)) (.nd (.lf 9) (.lf 16))) (.nd (.nd (.lf 3) (.lf 1)) (.nd (.lf 26) (.lf 0)))) (.nd (.nd (.nd (.lf 44) (.lf 1)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 2) (.lf 17)) (.nd (.lf 8) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 9) (.lf 8))) (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 20)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 19) (.lf 1)) (.nd (.lf 10) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 16)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 2) (.lf 11)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 2) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 20) (.lf 9))) (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 10) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 18) (.lf 1)) (.nd (.lf 10) (.lf 17))) (.nd (.nd (.lf 9) (.lf 17)) (.nd (.lf 44) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 20)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 8) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 4) (.lf 9))) (.nd (.nd (.lf 1) (.lf 8)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 3) (.lf 3)) (.nd (.lf 2) (.lf 19))) (.nd (.nd (.lf 17) (.lf 17)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 28)) (.nd (.lf 2) (.lf 9))) (.nd (.nd (.lf 4) (.lf 26)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 1)) (.nd (.lf 139) (.lf 0))) (.nd (.nd (.lf 11) (.lf 2)) (.nd (.lf 8) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 44)) (.nd (.lf 2) (.lf 9))) (.nd (.nd (.lf 17) (.lf 11)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 10) (.lf 131)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 9) (.lf 8)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 11) (.lf 139)) (.nd (.lf 18) (.lf 10))) (.nd (.nd (.lf 17) (.lf 2)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 24)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 2) (.lf 11)) (.nd (.lf 1) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 11) (.lf 8)) (.nd (.lf 9) (.lf 10))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1) (.lf 28)) (.nd (.lf 10) (.lf 8))) (.nd (.nd (.lf 1) (.lf 28)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 27) (.lf 28)) (.nd (.lf 19) (.lf 0))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 9) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 19) (.lf 9)) (.nd (.lf 20) (.lf 10))) (.nd (.nd (.lf 16) (.lf 25)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 3) (.lf 0))) (.nd (.nd (.lf 16) (.lf 28)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 1)) (.nd (.lf 27) (.lf 16))) (.nd (.nd (.lf 9) (.lf 3)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 3)) (.nd (.lf 8) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 5) (.lf 18)) (.nd (.lf 9) (.lf 1))) (.nd (.nd (.lf 19) (.lf 16)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 3) (.lf 3)) (.nd (.lf 36) (.lf 36))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 4) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 2) (.lf 10))) (.nd (.nd (.lf 139) (.lf 24)) (.nd (.lf 25) (.lf 0)))) (.nd (.nd (.nd (.lf 25) (.lf 3)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 19) (.lf 1)) (.nd (.lf 36) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 19) (.lf 2)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 131) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 10)) (.nd (.lf 28) (.lf 16))) (.nd (.nd (.lf 20) (.lf 1)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 27) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 3) (.lf 9)) (.nd (.lf 8) (.lf 8))) (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 20) (.lf 8)) (.nd (.lf 8) (.lf 28))) (.nd (.nd (.lf 36) (.lf 2)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 10) (.lf 11)) (.nd (.lf 8) (.lf 9))) (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 10)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 36) (.lf 9)) (.nd (.lf 8) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 131)) (.nd (.lf 20) (.lf 8))) (.nd (.nd (.lf 1) (.lf 19)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 20)) (.nd (.lf 139) (.lf 0))) (.nd (.nd (.lf 11) (.lf 11)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 28)) (.nd (.lf 25) (.lf 19))) (.nd (.nd (.lf 25) (.lf 18)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 1)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 26) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 17)) (.nd (.lf 9) (.lf 10))) (.nd (.nd (.lf 8) (.lf 139)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 28)) (.nd (.lf 28) (.lf 17))) (.nd (.nd (.lf 2) (.lf 19)) (.nd (.lf 3) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 9)) (.nd (.lf 9) (.lf 8))) (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 131)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 4) (.lf 11)) (.nd (.lf 17) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 3) (.lf 10))) (.nd (.nd (.lf 9) (.lf 8)) (.nd (.lf 36) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 11) (.lf 11)) (.nd (.lf 20) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 36) (.lf 11)) (.nd (.lf 28) (.lf 11))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 1)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 16) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 19) (.lf 1)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 16)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 27) (.lf 18)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 11) (.lf 8))) (.nd (.nd (.lf 4) (.lf 9)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 26)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 17) (.lf 28)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 9)) (.nd (.lf 20) (.lf 10))) (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 3) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 4)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 9) (.lf 28)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 11)) (.nd (.lf 16) (.lf 10))) (.nd (.nd (.lf 18) (.lf 16)) (.nd (.lf 19) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 2) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4) (.lf 8)) (.nd (.lf 1) (.lf 8))) (.nd (.nd (.lf 18) (.lf 52)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 20) (.lf 11)) (.nd (.lf 8) (.lf 36))) (.nd (.nd (.lf 10) (.lf 9)) (.nd (.lf 18) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 17) (.lf 1)) (.nd (.lf 36) (.lf 0)))) (.nd (.nd (.nd (.lf 25) (.lf 20)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 17) (.lf 28)) (.nd (.lf 10) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 20)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 10) (.lf 4)) (.nd (.lf 26) (.lf 0)))) (.nd (.nd (.nd (.lf 36) (.lf 3)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 44) (.lf 9)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2) (.lf 9)) (.nd (.lf 24) (.lf 16))) (.nd (.nd (.lf 24) (.lf 20)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 8)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 19) (.lf 17)) (.nd (.lf 28) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 0)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 20)) (.nd (.lf 11) (.lf 0))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 11) (.lf 16))) (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 3)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 11) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 20) (.lf 9)) (.nd (.lf 9) (.lf 9))) (.nd (.nd (.lf 18) (.lf 3)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 18) (.lf 8)) (.nd (.lf 4) (.lf 0))) (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 11)) (.nd (.lf 9) (.lf 10))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 20)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 3) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 19)) (.nd (.lf 2) (.lf 8))) (.nd (.nd (.lf 3) (.lf 10)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 28)) (.nd (.lf 2) (.lf 17))) (.nd (.nd (.lf 8) (.lf 1)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 20) (.lf 11)) (.nd (.lf 16) (.lf 8))) (.nd (.nd (.lf 4) (.lf 10)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 1)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 19) (.lf 1)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 0)) (.nd (.lf 3) (.lf 8))) (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 139) (.lf 0)))) (.nd (.nd (.nd (.lf 36) (.lf 131)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 4) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2) (.lf 11)) (.nd (.lf 9) (.lf 28))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 10) (.lf 2)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 28) (.lf 28)) (.nd (.lf 9) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2) (.lf 28)) (.nd (.lf 18) (.lf 10))) (.nd (.nd (.lf 1) (.lf 17)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 20)) (.nd (.lf 25) (.lf 0))) (.nd (.nd (.lf 139) (.lf 10)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 11)) (.nd (.lf 28) (.lf 10))) (.nd (.nd (.lf 11) (.lf 3)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 27) (.lf 3)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 1) (.lf 10)) (.nd (.lf 12) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 20) (.lf 10))) (.nd (.nd (.lf 131) (.lf 36)) (.nd (.lf 20) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 131)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 11) (.lf 10)) (.nd (.lf 9) (.lf 36))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 4) (.lf 0)))) (.nd (.nd (.nd (.lf 10) (.lf 9)) (.nd (.lf 18) (.lf 0))) (.nd (.nd (.lf 139) (.lf 9)) (.nd (.lf 10) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 11)) (.nd (.lf 26) (.lf 24))) (.nd (.nd (.lf 8) (.lf 16)) (.nd (.lf 44) (.lf 0)))) (.nd (.nd (.nd (.lf 10) (.lf 25)) (.nd (.lf 1) (.lf 17))) (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 3) (.lf 16)) (.nd (.lf 12) (.lf 10))) (.nd (.nd (.lf 11) (.lf 25)) (.nd (.lf 2) (.lf 0)))) (.nd (.nd (.nd (.lf 25) (.lf 11)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 10) (.lf 9)) (.nd (.lf 1) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 9) (.lf 17)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 4) (.lf 17)) (.nd (.lf 26) (.lf 0))) (.nd (.nd (.lf 36) (.lf 18)) (.nd (.lf 2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 8)) (.nd (.lf 1) (.lf 16))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 8)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 11) (.lf 16)) (.nd (.lf 2) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 3) (.lf 18)) (.nd (.lf 9) (.lf 17))) (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 17) (.lf 0))) (.nd (.nd (.lf 17) (.lf 2)) (.nd (.lf 8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 17) (.lf 10))) (.nd (.nd (.lf 8) (.lf 27)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 4)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 9) (.lf 2)) (.nd (.lf 1) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 36) (.lf 11)) (.nd (.lf 10) (.lf 10))) (.nd (.nd (.lf 10) (.lf 9)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 10)) (.nd (.lf 18) (.lf 0))) (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 4) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 11) (.lf 10))) (.nd (.nd (.lf 9) (.lf 17)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 16)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 4) (.lf 11)) (.nd (.lf 16) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 8)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 1)) (.nd (.lf 44) (.lf 36))) (.nd (.nd (.lf 131) (.lf 3)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 19) (.lf 4)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 17) (.lf 19)) (.nd (.lf 17) (.lf 0)))) (.nd (.nd (.nd (.lf 18) (.lf 11)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 16) (.lf 8)) (.nd (.lf 9) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 8)) (.nd (.lf 10) (.lf 9))) (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 10)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 139) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 11)) (.nd (.lf 8) (.lf 16))) (.nd (.nd (.lf 2) (.lf 17)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 18) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 18) (.lf 0))) (.nd (.nd (.lf 10) (.lf 16)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 17) (.lf 2)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 139) (.lf 11)) (.nd (.lf 25) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 28)) (.nd (.lf 8) (.lf 8))) (.nd (.nd (.lf 16) (.lf 44)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 27) (.lf 3)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 8) (.lf 2)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 8)) (.nd (.lf 20) (.lf 9))) (.nd (.nd (.lf 9) (.lf 24)) (.nd (.lf 9) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 11)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 19) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 10) (.lf 17))) (.nd (.nd (.lf 28) (.lf 44)) (.nd (.lf 1) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 8)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 1) (.lf 4)) (.nd (.lf 1) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 6) (.lf 19)) (.nd (.lf 3) (.lf 10))) (.nd (.nd (.lf 17) (.lf 26)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 9)) (.nd (.lf 9) (.lf 16))) (.nd (.nd (.lf 8) (.lf 4)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 17) (.lf 9)) (.nd (.lf 8) (.lf 9))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 17)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 11) (.lf 131)) (.nd (.lf 2) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 26) (.lf 0))) (.nd (.nd (.lf 16) (.lf 2)) (.nd (.lf 3) (.lf 0)))) (.nd (.nd (.nd (.lf 19) (.lf 20)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2) (.lf 9)) (.nd (.lf 28) (.lf 16))) (.nd (.nd (.lf 3) (.lf 1)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 44) (.lf 1)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 9) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 36)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 9)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 1) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 131)) (.nd (.lf 2) (.lf 9))) (.nd (.nd (.lf 2) (.lf 27)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 36) (.lf 2)) (.nd (.lf 10) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 11)) (.nd (.lf 1) (.lf 9))) (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 17)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 9) (.lf 2)) (.nd (.lf 19) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1) (.lf 24)) (.nd (.lf 11) (.lf 19))) (.nd (.nd (.lf 26) (.lf 11)) (.nd (.lf 139) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 9)) (.nd (.lf 2) (.lf 0))) (.nd (.nd (.lf 10) (.lf 8)) (.nd (.lf 11) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 8)) (.nd (.lf 4) (.lf 9))) (.nd (.nd (.lf 9) (.lf 44)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 3) (.lf 3)) (.nd (.lf 16) (.lf 36))) (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 17) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 1) (.lf 8))) (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 10)) (.nd (.lf 131) (.lf 0))) (.nd (.nd (.lf 11) (.lf 1)) (.nd (.lf 19) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 8)) (.nd (.lf 36) (.lf 9))) (.nd (.nd (.lf 18) (.lf 8)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 1) (.lf 9)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 9) (.lf 9)) (.nd (.lf 9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 28) (.lf 11)) (.nd (.lf 8) (.lf 11))) (.nd (.nd (.lf 2) (.lf 2)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 44) (.lf 8)) (.nd (.lf 1) (.lf 0))) (.nd (.nd (.lf 131) (.lf 18)) (.nd (.lf 11) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 11)) (.nd (.lf 18) (.lf 8))) (.nd (.nd (.lf 19) (.lf 10)) (.nd (.lf 11) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 8)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 11) (.lf 28)) (.nd (.lf 10) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2) (.lf 28)) (.nd (.lf 8) (.lf 2))) (.nd (.nd (.lf 10) (.lf 10)) (.nd (.lf 10) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 28)) (.nd (.lf 9) (.lf 0))) (.nd (.nd (.lf 11) (.lf 8)) (.nd (.lf 9) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 19) (.lf 28)) (.nd (.lf 20) (.lf 8))) (.nd (.nd (.lf 17) (.lf 18)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 9) (.lf 19)) (.nd (.lf 10) (.lf 0))) (.nd (.nd (.lf 10) (.lf 20)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9) (.lf 11)) (.nd (.lf 17) (.lf 17))) (.nd (.nd (.lf 10) (.lf 17)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 2) (.lf 16)) (.nd (.lf 8) (.lf 0))) (.nd (.nd (.lf 10) (.lf 3)) (.nd (.lf 16) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DR0 : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 25) (.lf 2067)) (.nd (.lf 4401) (.lf 12297))) (.nd (.nd (.lf 0) (.lf 1521)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 6531)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 995) (.lf 10417)) (.nd (.lf 7265) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x19f403c5) (.lf 13211)) (.nd (.lf 699) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10825)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1801) (.lf 9923)) (.nd (.lf 5073) (.lf 0))) (.nd (.nd (.lf 995) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 691) (.lf 8593)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3425) (.lf 7833)) (.nd (.lf 5377) (.lf 0)))) (.nd (.nd (.nd (.lf 1001) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x19840331) (.lf 11633)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9377)) (.nd (.lf 2617) (.lf 0))) (.nd (.nd (.lf 2001) (.lf 10713)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x24ac0813) (.lf 2067)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6657) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4625) (.lf 12425))) (.nd (.nd (.lf 0x81d0101403dd) (.lf 0)) (.nd (.lf 5073) (.lf 0)))) (.nd (.nd (.nd (.lf 11531) (.lf 9705)) (.nd (.lf 5345) (.lf 0))) (.nd (.nd (.lf 0x207403dd) (.lf 0)) (.nd (.lf 7513) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1029) (.lf 8657)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6329)) (.nd (.lf 6881) (.lf 0)))) (.nd (.nd (.nd (.lf 1937) (.lf 0x22840871)) (.nd (.lf 2777) (.lf 0))) (.nd (.nd (.lf 3593) (.lf 3297)) (.nd (.lf 8209) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x8a1021c40579) (.lf 12681))) (.nd (.nd (.lf 1521) (.lf 1457)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1489) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7609) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9473)) (.nd (.lf 817) (.lf 13193))) (.nd (.nd (.lf 0) (.lf 11369)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2333) (.lf 10371)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4131) (.lf 2347)) (.nd (.lf 8321) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 73) (.lf 0)) (.nd (.lf 0x22840579) (.lf 0))) (.nd (.nd (.lf 0x26f4067d) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1145) (.lf 1457)) (.nd (.lf 3489) (.lf 0))) (.nd (.nd (.lf 5645) (.lf 7129)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9121)) (.nd (.lf 4905) (.lf 5377))) (.nd (.nd (.lf 0) (.lf 6145)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1905) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4041) (.lf 11921)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1129) (.lf 8889)) (.nd (.lf 0x23a40661) (.lf 0))) (.nd (.nd (.lf 3689) (.lf 3393)) (.nd (.lf 6531) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7673) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9417)) (.nd (.lf 2347) (.lf 0))) (.nd (.nd (.lf 3249) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2049) (.lf 0)) (.nd (.lf 6163) (.lf 0))) (.nd (.nd (.lf 2355) (.lf 4361)) (.nd (.lf 3537) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2945) (.lf 8577)) (.nd (.lf 3537) (.lf 0))) (.nd (.nd (.lf 2505) (.lf 0)) (.nd (.lf 6457) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 2347) (.lf 0))) (.nd (.nd (.lf 3593) (.lf 11585)) (.nd (.lf 7121) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2081) (.lf 2001)) (.nd (.lf 5049) (.lf 0))) (.nd (.nd (.lf 3081) (.lf 11209)) (.nd (.lf 6977) (.lf 0)))) (.nd (.nd (.nd (.lf 3873) (.lf 0)) (.nd (.lf 5937) (.lf 0))) (.nd (.nd (.lf 4321) (.lf 0)) (.nd (.lf 7673) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13227)) (.nd (.lf 2257) (.lf 0))) (.nd (.nd (.lf 2833) (.lf 0)) (.nd (.lf 3937) (.lf 0)))) (.nd (.nd (.nd (.lf 2001) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3953) (.lf 0)) (.nd (.lf 7841) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 579) (.lf 0xc994308d081d42015))) (.nd (.nd (.lf 0) (.lf 11289)) (.nd (.lf 7459) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 1497)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 1457) (.lf 0)) (.nd (.lf 2209) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 41) (.lf 13073)) (.nd (.lf 0) (.lf 1745))) (.nd (.nd (.lf 0) (.lf 10721)) (.nd (.lf 5049) (.lf 0)))) (.nd (.nd (.nd (.lf 665) (.lf 9569)) (.nd (.lf 1233) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6163) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 13259)) (.nd (.lf 4881) (.lf 1029))) (.nd (.nd (.lf 0) (.lf 10913)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 6531)) (.nd (.lf 5819) (.lf 0))) (.nd (.nd (.lf 2721) (.lf 0)) (.nd (.lf 0x19f403c5) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 441) (.lf 8805)) (.nd (.lf 4985) (.lf 0))) (.nd (.nd (.lf 0) (.lf 3729)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x23a40331) (.lf 5521)) (.nd (.lf 5505) (.lf 0))) (.nd (.nd (.lf 0) (.lf 9377)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1029) (.lf 8721)) (.nd (.lf 2257) (.lf 0))) (.nd (.nd (.lf 2785) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2355) (.lf 13265)) (.nd (.lf 3673) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 4443)) (.nd (.lf 4809) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5377) (.lf 0))) (.nd (.nd (.lf 3249) (.lf 9195)) (.nd (.lf 3593) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 713) (.lf 6531)) (.nd (.lf 0) (.lf 12969))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6433) (.lf 0)))) (.nd (.nd (.nd (.lf 1395) (.lf 3097)) (.nd (.lf 5873) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 2001) (.lf 0))) (.nd (.nd (.lf 0) (.lf 3457)) (.nd (.lf 5929) (.lf 0)))) (.nd (.nd (.nd (.lf 1521) (.lf 9797)) (.nd (.lf 3611) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5121) (.lf 0))) (.nd (.nd (.lf 3745) (.lf 11281)) (.nd (.lf 7273) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 1505)) (.nd (.lf 2161) (.lf 0))) (.nd (.nd (.lf 2485) (.lf 2077)) (.nd (.lf 8441) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 105) (.lf 1457)) (.nd (.lf 2257) (.lf 0))) (.nd (.nd (.lf 2537) (.lf 10379)) (.nd (.lf 5505) (.lf 0)))) (.nd (.nd (.nd (.lf 1201) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 817) (.lf 13145))) (.nd (.nd (.lf 0xaf101f6402f1) (.lf 1337)) (.nd (.lf 6877) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 635)) (.nd (.lf 3673) (.lf 0))) (.nd (.nd (.lf 4777) (.lf 6801)) (.nd (.lf 7481) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 593) (.lf 3305)) (.nd (.lf 4753) (.lf 12649))) (.nd (.nd (.lf 5837) (.lf 13297)) (.nd (.lf 4457) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5073) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7971) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 873) (.lf 9409)) (.nd (.lf 0) (.lf 0x308d081d4202508054112d))) (.nd (.nd (.lf 1457) (.lf 10689)) (.nd (.lf 7121) (.lf 0)))) (.nd (.nd (.nd (.lf 0x92b0204c0243) (.lf 0)) (.nd (.lf 6081) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11649)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 769) (.lf 8609)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2281) (.lf 10689)) (.nd (.lf 1661) (.lf 0)))) (.nd (.nd (.nd (.lf 1289) (.lf 4771)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9299)) (.nd (.lf 4729) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11027)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 637) (.lf 10433)) (.nd (.lf 6017) (.lf 0))) (.nd (.nd (.lf 4081) (.lf 433)) (.nd (.lf 8225) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8721)) (.nd (.lf 635) (.lf 0))) (.nd (.nd (.lf 2585) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5745) (.lf 0))) (.nd (.nd (.lf 2077) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9481)) (.nd (.lf 579) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11395)) (.nd (.lf 7353) (.lf 0)))) (.nd (.nd (.nd (.lf 2485) (.lf 10321)) (.nd (.lf 6189) (.lf 0))) (.nd (.nd (.lf 0) (.lf 1377)) (.nd (.lf 8249) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13057)) (.nd (.lf 3361) (.lf 1569))) (.nd (.nd (.lf 0) (.lf 2857)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9585)) (.nd (.lf 5289) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6765) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 989) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2777) (.lf 6945)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1753) (.lf 579)) (.nd (.lf 1337) (.lf 0))) (.nd (.nd (.lf 1265) (.lf 11881)) (.nd (.lf 7673) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x19f403c5) (.lf 8681)) (.nd (.lf 2161) (.lf 0))) (.nd (.nd (.lf 2857) (.lf 0)) (.nd (.lf 6553) (.lf 0)))) (.nd (.nd (.nd (.lf 1369) (.lf 6145)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2465) (.lf 0)) (.nd (.lf 2009) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9153)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7041) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 995)) (.nd (.lf 0x207403dd) (.lf 0))) (.nd (.nd (.lf 0) (.lf 12089)) (.nd (.lf 8297) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8585)) (.nd (.lf 4537) (.lf 13121))) (.nd (.nd (.lf 0x8e9019840331) (.lf 10761)) (.nd (.lf 6189) (.lf 0)))) (.nd (.nd (.nd (.lf 699) (.lf 3297)) (.nd (.lf 5393) (.lf 0))) (.nd (.nd (.lf 1337) (.lf 817)) (.nd (.lf 7539) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 6889))) (.nd (.nd (.lf 1289) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 2209)) (.nd (.lf 10121) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7945) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2721) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1569) (.lf 699)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x92b0204c0243) (.lf 0)) (.nd (.lf 7745) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1137) (.lf 7641)) (.nd (.lf 5201) (.lf 0))) (.nd (.nd (.lf 3289) (.lf 11505)) (.nd (.lf 7393) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 6945)) (.nd (.lf 5049) (.lf 0))) (.nd (.nd (.lf 2067) (.lf 0)) (.nd (.lf 5873) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 89) (.lf 3305)) (.nd (.lf 1809) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4945) (.lf 0)))) (.nd (.nd (.nd (.lf 1641) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3611) (.lf 9201)) (.nd (.lf 2081) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9265)) (.nd (.lf 1395) (.lf 12929))) (.nd (.nd (.lf 2987) (.lf 10937)) (.nd (.lf 6801) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 7461)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3593) (.lf 12241)) (.nd (.lf 8105) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 753) (.lf 0)) (.nd (.lf 3673) (.lf 1937))) (.nd (.nd (.lf 2689) (.lf 6305)) (.nd (.lf 6515) (.lf 0)))) (.nd (.nd (.nd (.lf 1395) (.lf 9645)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 1769) (.lf 11657)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9649)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x204c0243) (.lf 11219)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 995) (.lf 0)) (.nd (.lf 6209) (.lf 0))) (.nd (.nd (.lf 579) (.lf 3489)) (.nd (.lf 8089) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1953) (.lf 8529)) (.nd (.lf 4729) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6433) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 6329)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9009)) (.nd (.lf 0) (.lf 13017))) (.nd (.nd (.lf 3297) (.lf 0x9914027d)) (.nd (.lf 6329) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 5377)) (.nd (.lf 6025) (.lf 0))) (.nd (.nd (.lf 1029) (.lf 0)) (.nd (.lf 8281) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 401) (.lf 0)) (.nd (.lf 2593) (.lf 0))) (.nd (.nd (.lf 497) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 3089)) (.nd (.lf 2281) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6977)) (.nd (.lf 7849) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1041) (.lf 2627)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3041) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 3297)) (.nd (.lf 6145) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5627) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 57) (.lf 5377)) (.nd (.lf 4443) (.lf 13177))) (.nd (.nd (.lf 0) (.lf 6625)) (.nd (.lf 6257) (.lf 0)))) (.nd (.nd (.nd (.lf 1233) (.lf 0)) (.nd (.lf 637) (.lf 0))) (.nd (.nd (.lf 0) (.lf 3729)) (.nd (.lf 2281) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 635) (.lf 0)) (.nd (.lf 1905) (.lf 12859))) (.nd (.nd (.lf 3305) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1777) (.lf 0)) (.nd (.lf 4729) (.lf 0))) (.nd (.nd (.lf 3961) (.lf 579)) (.nd (.lf 0x73a41ce1) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 579) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 817)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x81d0101403dd) (.lf 9801)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 1937) (.lf 0)) (.nd (.lf 3937) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3161) (.lf 0)) (.nd (.lf 7129) (.lf 0)))) (.nd (.nd (.nd (.lf 637) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 1633) (.lf 3249)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4009) (.lf 8745)) (.nd (.lf 4497) (.lf 0))) (.nd (.nd (.lf 1633) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 483)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10305)) (.nd (.lf 5929) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9145)) (.nd (.lf 4889) (.lf 0))) (.nd (.nd (.lf 0x338405b1) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2569) (.lf 11833)) (.nd (.lf 5889) (.lf 0))) (.nd (.nd (.lf 0x92b0204c0243) (.lf 2505)) (.nd (.lf 3297) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 9049)) (.nd (.lf 4915) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6145)) (.nd (.lf 2785) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 579) (.lf 1217)) (.nd (.lf 7705) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1257) (.lf 0)) (.nd (.lf 1633) (.lf 13241))) (.nd (.nd (.lf 3457) (.lf 6017)) (.nd (.lf 3013) (.lf 0)))) (.nd (.nd (.nd (.lf 4065) (.lf 10395)) (.nd (.lf 0x204c0243) (.lf 0))) (.nd (.nd (.lf 3305) (.lf 593)) (.nd (.lf 8185) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 121) (.lf 13065)) (.nd (.lf 4721) (.lf 0))) (.nd (.nd (.lf 0) (.lf 449)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 3161)) (.nd (.lf 0x23a405b1) (.lf 0))) (.nd (.nd (.lf 3393) (.lf 0)) (.nd (.lf 7425) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1661) (.lf 0)) (.nd (.lf 0) (.lf 5505))) (.nd (.nd (.lf 3097) (.lf 0x2b41022840669)) (.nd (.lf 6899) (.lf 0)))) (.nd (.nd (.nd (.lf 1041) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4073) (.lf 11937)) (.nd (.lf 7273) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 449) (.lf 8877)) (.nd (.lf 5145) (.lf 13129))) (.nd (.nd (.lf 1289) (.lf 2569)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5569) (.lf 0))) (.nd (.nd (.lf 3833) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 3257) (.lf 0))) (.nd (.nd (.lf 3121) (.lf 11361)) (.nd (.lf 7113) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 737) (.lf 0)) (.nd (.lf 3321) (.lf 0))) (.nd (.nd (.lf 2593) (.lf 7705)) (.nd (.lf 5929) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9161)) (.nd (.lf 5425) (.lf 0))) (.nd (.nd (.lf 3817) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 1401) (.lf 0))) (.nd (.nd (.lf 0) (.lf 9195)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 10347)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 579) (.lf 12057)) (.nd (.lf 2785) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8841)) (.nd (.lf 4963) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6081)) (.nd (.lf 5377) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 10097)) (.nd (.lf 5753) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1401) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3465) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 609) (.lf 10641)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 8729) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 17) (.lf 2721)) (.nd (.lf 1617) (.lf 0))) (.nd (.nd (.lf 0) (.lf 4945)) (.nd (.lf 6329) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9577)) (.nd (.lf 5221) (.lf 8309))) (.nd (.nd (.lf 0) (.lf 2593)) (.nd (.lf 7265) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 989) (.lf 8849)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6721) (.lf 0)))) (.nd (.nd (.nd (.lf 1745) (.lf 3161)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7989) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 553) (.lf 8665)) (.nd (.lf 0) (.lf 12561))) (.nd (.nd (.lf 1513) (.lf 0)) (.nd (.lf 3937) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 8257) (.lf 0))) (.nd (.nd (.lf 3537) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 833) (.lf 9201)) (.nd (.lf 0x24ac0813) (.lf 0))) (.nd (.nd (.lf 3011) (.lf 11249)) (.nd (.lf 6945) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 6531)) (.nd (.lf 6913) (.lf 0))) (.nd (.nd (.lf 3937) (.lf 12105)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 145) (.lf 8657)) (.nd (.lf 4281) (.lf 13081))) (.nd (.nd (.lf 0x81d0101403dd) (.lf 0)) (.nd (.lf 4729) (.lf 0)))) (.nd (.nd (.nd (.lf 699) (.lf 7505)) (.nd (.lf 0) (.lf 13459))) (.nd (.nd (.lf 0x207403dd) (.lf 0)) (.nd (.lf 7505) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1129) (.lf 0)) (.nd (.lf 5065) (.lf 0))) (.nd (.nd (.lf 3257) (.lf 4729)) (.nd (.lf 6889) (.lf 0)))) (.nd (.nd (.nd (.lf 1337) (.lf 10449)) (.nd (.lf 5883) (.lf 0))) (.nd (.nd (.lf 5445) (.lf 11969)) (.nd (.lf 8009) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 401) (.lf 0)) (.nd (.lf 483) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6657) (.lf 0)))) (.nd (.nd (.nd (.lf 1497) (.lf 4915)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7665) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1185) (.lf 0)) (.nd (.lf 5105) (.lf 0))) (.nd (.nd (.lf 3273) (.lf 11785)) (.nd (.lf 7369) (.lf 0)))) (.nd (.nd (.nd (.lf 2249) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2067) (.lf 0)) (.nd (.lf 4729) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 5873)) (.nd (.lf 3425) (.lf 0))) (.nd (.nd (.lf 1201) (.lf 0)) (.nd (.lf 6305) (.lf 0)))) (.nd (.nd (.nd (.lf 505) (.lf 8035)) (.nd (.lf 2355) (.lf 13393))) (.nd (.nd (.lf 2281) (.lf 0)) (.nd (.lf 7433) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 609) (.lf 9257)) (.nd (.lf 5017) (.lf 13361))) (.nd (.nd (.lf 3641) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x23a40661) (.lf 0)) (.nd (.lf 4729) (.lf 0))) (.nd (.nd (.lf 4049) (.lf 12241)) (.nd (.lf 6257) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 433) (.lf 8633)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3321) (.lf 13329)) (.nd (.lf 6549) (.lf 0)))) (.nd (.nd (.nd (.lf 1395) (.lf 4777)) (.nd (.lf 3689) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7659) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 6365) (.lf 4065)) (.nd (.lf 2347) (.lf 0))) (.nd (.nd (.lf 2355) (.lf 0)) (.nd (.lf 6945) (.lf 0)))) (.nd (.nd (.nd (.lf 2001) (.lf 0)) (.nd (.lf 5569) (.lf 0))) (.nd (.nd (.lf 579) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1785) (.lf 8721)) (.nd (.lf 0) (.lf 12497))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6425) (.lf 0)))) (.nd (.nd (.nd (.lf 793) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11897)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 12929))) (.nd (.nd (.lf 3089) (.lf 5345)) (.nd (.lf 0x23a405b1) (.lf 0)))) (.nd (.nd (.nd (.lf 1633) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3881) (.lf 12011)) (.nd (.lf 8305) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 505) (.lf 9177)) (.nd (.lf 4771) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10929)) (.nd (.lf 6705) (.lf 0)))) (.nd (.nd (.nd (.lf 2257) (.lf 3081)) (.nd (.lf 5713) (.lf 0))) (.nd (.nd (.lf 3865) (.lf 0)) (.nd (.lf 7801) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1001) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1bf101f6402f1) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2441) (.lf 1489)) (.nd (.lf 6321) (.lf 0))) (.nd (.nd (.lf 0) (.lf 3297)) (.nd (.lf 817) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13105)) (.nd (.lf 4425) (.lf 0))) (.nd (.nd (.lf 3041) (.lf 10517)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 635) (.lf 0)) (.nd (.lf 2833) (.lf 9357))) (.nd (.nd (.lf 1401) (.lf 11385)) (.nd (.lf 7129) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 3537) (.lf 12977))) (.nd (.nd (.lf 2097) (.lf 10985)) (.nd (.lf 6765) (.lf 0)))) (.nd (.nd (.nd (.lf 1769) (.lf 5299)) (.nd (.lf 5425) (.lf 0))) (.nd (.nd (.lf 1337) (.lf 579)) (.nd (.lf 7833) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 417) (.lf 2339)) (.nd (.lf 2777) (.lf 12593))) (.nd (.nd (.lf 0) (.lf 7233)) (.nd (.lf 2721) (.lf 0)))) (.nd (.nd (.nd (.lf 0x81d0101403dd) (.lf 9801)) (.nd (.lf 5513) (.lf 0))) (.nd (.nd (.lf 3013) (.lf 11593)) (.nd (.lf 2801) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9161)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 4915)) (.nd (.lf 6977) (.lf 0)))) (.nd (.nd (.nd (.lf 1985) (.lf 13369)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 12177)) (.nd (.lf 0x7d8c0243) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 7377) (.lf 8537)) (.nd (.lf 3393) (.lf 12465))) (.nd (.nd (.lf 0x22840579) (.lf 8185)) (.nd (.lf 10705) (.lf 0)))) (.nd (.nd (.nd (.lf 11003) (.lf 483)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3729) (.lf 6329)) (.nd (.lf 7481) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 579) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3537) (.lf 3857)) (.nd (.lf 6945) (.lf 0)))) (.nd (.nd (.nd (.lf 1265) (.lf 0)) (.nd (.lf 6041) (.lf 0))) (.nd (.nd (.lf 0x92b0204c0243) (.lf 2465)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 483) (.lf 9065)) (.nd (.lf 4777) (.lf 0))) (.nd (.nd (.lf 0x6fc40af101f6402f1) (.lf 0)) (.nd (.lf 6673) (.lf 0)))) (.nd (.nd (.nd (.lf 0x16c402f1) (.lf 0)) (.nd (.lf 5609) (.lf 0))) (.nd (.nd (.lf 579) (.lf 11737)) (.nd (.lf 7641) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1337) (.lf 0)) (.nd (.lf 3857) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10417)) (.nd (.lf 7121) (.lf 0)))) (.nd (.nd (.nd (.lf 2057) (.lf 10403)) (.nd (.lf 3673) (.lf 0))) (.nd (.nd (.lf 0) (.lf 2347)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 2721) (.lf 449))) (.nd (.nd (.lf 2537) (.lf 0)) (.nd (.lf 2721) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 2067)) (.nd (.lf 7585) (.lf 13425))) (.nd (.nd (.lf 3673) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0xaec027b) (.lf 9073)) (.nd (.lf 4945) (.lf 0))) (.nd (.nd (.lf 3169) (.lf 11057)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 8313) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 537) (.lf 8905)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2465) (.lf 13201)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 989) (.lf 0)) (.nd (.lf 5553) (.lf 0))) (.nd (.nd (.lf 0) (.lf 13409)) (.nd (.lf 7649) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5049) (.lf 13171))) (.nd (.nd (.lf 3281) (.lf 10641)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2209) (.lf 10441)) (.nd (.lf 6129) (.lf 0))) (.nd (.nd (.lf 2627) (.lf 2627)) (.nd (.lf 8121) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 785) (.lf 2355)) (.nd (.lf 4321) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10841)) (.nd (.lf 5627) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9779)) (.nd (.lf 3273) (.lf 0))) (.nd (.nd (.lf 0) (.lf 9201)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 793) (.lf 0)) (.nd (.lf 4443) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 6001) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 8435) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2161) (.lf 0)) (.nd (.lf 4771) (.lf 0))) (.nd (.nd (.lf 0) (.lf 9645)) (.nd (.lf 6731) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3865) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4497) (.lf 0x81d41fb5))) (.nd (.nd (.lf 3361) (.lf 11385)) (.nd (.lf 7233) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 3873)) (.nd (.lf 2721) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7129) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 6505)) (.nd (.lf 1457) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10713)) (.nd (.lf 4773) (.lf 0)))) (.nd (.nd (.nd (.lf 1457) (.lf 9537)) (.nd (.lf 0) (.lf 13345))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5259) (.lf 0))) (.nd (.nd (.lf 0) (.lf 10905)) (.nd (.lf 2721) (.lf 0)))) (.nd (.nd (.nd (.lf 1681) (.lf 0)) (.nd (.lf 5721) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 545) (.lf 8569)) (.nd (.lf 601) (.lf 12577))) (.nd (.nd (.lf 0) (.lf 10633)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1377) (.lf 7609)) (.nd (.lf 5521) (.lf 0))) (.nd (.nd (.lf 965) (.lf 0xb6040ce1)) (.nd (.lf 8049) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 7505)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 665) (.lf 13441)) (.nd (.lf 7019) (.lf 0)))) (.nd (.nd (.nd (.lf 579) (.lf 13377)) (.nd (.lf 6009) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 161) (.lf 2009)) (.nd (.lf 4817) (.lf 12449))) (.nd (.nd (.lf 2627) (.lf 0)) (.nd (.lf 4065) (.lf 0)))) (.nd (.nd (.nd (.lf 1265) (.lf 0)) (.nd (.lf 4401) (.lf 0))) (.nd (.nd (.lf 3593) (.lf 7665)) (.nd (.lf 6977) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5073) (.lf 0))) (.nd (.nd (.lf 1201) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1395) (.lf 3169)) (.nd (.lf 817) (.lf 0))) (.nd (.nd (.lf 2785) (.lf 11985)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x207403dd) (.lf 0)) (.nd (.lf 1457) (.lf 0))) (.nd (.nd (.lf 1457) (.lf 5017)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1513) (.lf 9841)) (.nd (.lf 5521) (.lf 0))) (.nd (.nd (.lf 0x92b0204c0243) (.lf 11777)) (.nd (.lf 7961) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 929) (.lf 2209)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3401) (.lf 11337)) (.nd (.lf 7401) (.lf 0)))) (.nd (.nd (.nd (.lf 2097) (.lf 4905)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4353) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13097)) (.nd (.lf 4361) (.lf 12385))) (.nd (.nd (.lf 2361) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1345) (.lf 9697)) (.nd (.lf 5301) (.lf 12901))) (.nd (.nd (.lf 0) (.lf 11537)) (.nd (.lf 3401) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9313)) (.nd (.lf 2593) (.lf 12897))) (.nd (.nd (.lf 2297) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6fc40af1023a407d90198402f1) (.lf 10313)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 8057) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 665) (.lf 13113)) (.nd (.lf 0) (.lf 3865))) (.nd (.nd (.lf 2617) (.lf 3745)) (.nd (.lf 6625) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 7129)) (.nd (.lf 5627) (.lf 0))) (.nd (.nd (.lf 1937) (.lf 11665)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 881) (.lf 0)) (.nd (.lf 2777) (.lf 0))) (.nd (.nd (.lf 1633) (.lf 3393)) (.nd (.lf 5201) (.lf 0)))) (.nd (.nd (.nd (.lf 0x92b0204c0243) (.lf 0)) (.nd (.lf 5721) (.lf 0))) (.nd (.nd (.lf 0) (.lf 12169)) (.nd (.lf 5377) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2027) (.lf 8601)) (.nd (.lf 1457) (.lf 12513))) (.nd (.nd (.lf 1641) (.lf 10721)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1337) (.lf 4729)) (.nd (.lf 5377) (.lf 0))) (.nd (.nd (.lf 0) (.lf 7097)) (.nd (.lf 1777) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1505) (.lf 9195)) (.nd (.lf 1041) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x9914027d)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5929) (.lf 0))) (.nd (.nd (.lf 3105) (.lf 12033)) (.nd (.lf 8233) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 497) (.lf 0)) (.nd (.lf 635) (.lf 0))) (.nd (.nd (.lf 2785) (.lf 0)) (.nd (.lf 5345) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5737) (.lf 0))) (.nd (.nd (.lf 1395) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 2721) (.lf 13281))) (.nd (.nd (.lf 0x204c0243) (.lf 11477)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 10417)) (.nd (.lf 6209) (.lf 0))) (.nd (.nd (.lf 4457) (.lf 1369)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 2537) (.lf 0))) (.nd (.nd (.lf 2297) (.lf 2209)) (.nd (.lf 5201) (.lf 0)))) (.nd (.nd (.nd (.lf 1217) (.lf 9689)) (.nd (.lf 2785) (.lf 0))) (.nd (.nd (.lf 3569) (.lf 11401)) (.nd (.lf 3593) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 601) (.lf 9129)) (.nd (.lf 2465) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5737) (.lf 0)))) (.nd (.nd (.nd (.lf 1809) (.lf 7641)) (.nd (.lf 5505) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 5201) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 995) (.lf 3745)) (.nd (.lf 1641) (.lf 12609))) (.nd (.nd (.lf 0) (.lf 10825)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9779)) (.nd (.lf 5377) (.lf 0))) (.nd (.nd (.lf 1129) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2081) (.lf 9601)) (.nd (.lf 2347) (.lf 0))) (.nd (.nd (.lf 3161) (.lf 0)) (.nd (.lf 7097) (.lf 0)))) (.nd (.nd (.nd (.lf 637) (.lf 0)) (.nd (.lf 6689) (.lf 0))) (.nd (.nd (.lf 1233) (.lf 0)) (.nd (.lf 8057) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 3433) (.lf 1661)) (.nd (.lf 0) (.lf 12481))) (.nd (.nd (.lf 2545) (.lf 10809)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 12313) (.lf 9665)) (.nd (.lf 5425) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11577)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 1457) (.lf 0))) (.nd (.nd (.lf 1457) (.lf 0)) (.nd (.lf 6145) (.lf 0)))) (.nd (.nd (.nd (.lf 1233) (.lf 10305)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3933) (.lf 0)) (.nd (.lf 8153) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 5745)) (.nd (.lf 4729) (.lf 0)))) (.nd (.nd (.nd (.lf 1633) (.lf 9721)) (.nd (.lf 9137) (.lf 0))) (.nd (.nd (.lf 3857) (.lf 2081)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1033) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2801) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1395) (.lf 6889)) (.nd (.lf 1457) (.lf 0))) (.nd (.nd (.lf 0x22840871) (.lf 545)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13089)) (.nd (.lf 4617) (.lf 1001))) (.nd (.nd (.lf 2793) (.lf 9797)) (.nd (.lf 4443) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9705)) (.nd (.lf 5329) (.lf 8117))) (.nd (.nd (.lf 2465) (.lf 0)) (.nd (.lf 7113) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 8937)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3105) (.lf 11065)) (.nd (.lf 6833) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 5929)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4065) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 385) (.lf 0)) (.nd (.lf 4741) (.lf 13137))) (.nd (.nd (.lf 2801) (.lf 9009)) (.nd (.lf 6649) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9753)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3841) (.lf 11809)) (.nd (.lf 7121) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 6451) (.lf 3305)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2721) (.lf 0x23a40661)) (.nd (.lf 7193) (.lf 0)))) (.nd (.nd (.nd (.lf 2341) (.lf 3105)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 657) (.lf 0)) (.nd (.lf 0x338405b1) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6009)) (.nd (.lf 6505) (.lf 0)))) (.nd (.nd (.nd (.lf 817) (.lf 3673)) (.nd (.lf 5459) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11683)) (.nd (.lf 5929) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x19840331) (.lf 0)) (.nd (.lf 1201) (.lf 0))) (.nd (.nd (.lf 0x8a1021c40579) (.lf 0)) (.nd (.lf 5201) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 3611)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 12065)) (.nd (.lf 6001) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 13219)) (.nd (.lf 699) (.lf 0))) (.nd (.nd (.lf 609) (.lf 3297)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1617) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4321) (.lf 11803)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2129) (.lf 1233)) (.nd (.lf 601) (.lf 13313))) (.nd (.nd (.lf 3489) (.lf 7113)) (.nd (.lf 7409) (.lf 0)))) (.nd (.nd (.nd (.lf 1129) (.lf 1513)) (.nd (.lf 1201) (.lf 0))) (.nd (.nd (.lf 3489) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DR1 : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8277)) (.nd (.lf 4305) (.lf 0))) (.nd (.nd (.lf 2105) (.lf 0)) (.nd (.lf 6193) (.lf 0)))) (.nd (.nd (.nd (.lf 1057) (.lf 10293)) (.nd (.lf 5209) (.lf 13321))) (.nd (.nd (.lf 9037) (.lf 11305)) (.nd (.lf 9339) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1114016d) (.lf 1725)) (.nd (.lf 10181) (.lf 2849))) (.nd (.nd (.lf 5947) (.lf 10819)) (.nd (.lf 6681) (.lf 0)))) (.nd (.nd (.nd (.lf 3577) (.lf 9821)) (.nd (.lf 5529) (.lf 0))) (.nd (.nd (.lf 1973) (.lf 4145)) (.nd (.lf 8179) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4435) (.lf 12697))) (.nd (.nd (.lf 3777) (.lf 10603)) (.nd (.lf 5307) (.lf 0)))) (.nd (.nd (.nd (.lf 4849) (.lf 9553)) (.nd (.lf 5433) (.lf 0))) (.nd (.nd (.lf 0x23cc011b) (.lf 0)) (.nd (.lf 7497) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 777) (.lf 9969)) (.nd (.lf 0) (.lf 12441))) (.nd (.nd (.lf 2993) (.lf 11097)) (.nd (.lf 6993) (.lf 0)))) (.nd (.nd (.nd (.lf 0x8df4234d) (.lf 0)) (.nd (.lf 5923) (.lf 0))) (.nd (.nd (.lf 0x3d440f49) (.lf 12049)) (.nd (.lf 8003) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 33) (.lf 8425)) (.nd (.lf 9963) (.lf 0))) (.nd (.nd (.lf 0x3bd00594012d) (.lf 10465)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1213) (.lf 9449)) (.nd (.lf 5281) (.lf 13449))) (.nd (.nd (.lf 0x594012d) (.lf 11433)) (.nd (.lf 7913) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 957) (.lf 12361)) (.nd (.lf 4801) (.lf 12441))) (.nd (.nd (.lf 2825) (.lf 0)) (.nd (.lf 6817) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x9dec0173)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2089) (.lf 11955)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 393) (.lf 0x880421f9)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3225) (.lf 2123)) (.nd (.lf 3803) (.lf 0)))) (.nd (.nd (.nd (.lf 745) (.lf 9761)) (.nd (.lf 5537) (.lf 0))) (.nd (.nd (.lf 3585) (.lf 11705)) (.nd (.lf 1105) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 905) (.lf 0)) (.nd (.lf 4747) (.lf 0))) (.nd (.nd (.lf 3137) (.lf 0)) (.nd (.lf 7089) (.lf 0)))) (.nd (.nd (.nd (.lf 2327) (.lf 0)) (.nd (.lf 6113) (.lf 0))) (.nd (.nd (.lf 2965) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8497)) (.nd (.lf 0) (.lf 2395))) (.nd (.nd (.lf 0x25540445) (.lf 10337)) (.nd (.lf 6265) (.lf 0)))) (.nd (.nd (.nd (.lf 2769) (.lf 4699)) (.nd (.lf 0) (.lf 13385))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7323) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 979) (.lf 0)) (.nd (.lf 1833) (.lf 12875))) (.nd (.nd (.lf 379) (.lf 10881)) (.nd (.lf 6753) (.lf 0)))) (.nd (.nd (.nd (.lf 4337) (.lf 9873)) (.nd (.lf 5777) (.lf 0))) (.nd (.nd (.lf 9227) (.lf 0)) (.nd (.lf 7825) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 291) (.lf 8793)) (.nd (.lf 0x230c0743) (.lf 12753))) (.nd (.nd (.lf 2425) (.lf 10745)) (.nd (.lf 6493) (.lf 0)))) (.nd (.nd (.nd (.lf 0x15440549) (.lf 9633)) (.nd (.lf 5497) (.lf 0))) (.nd (.nd (.lf 3553) (.lf 11609)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 841) (.lf 2969)) (.nd (.lf 3709) (.lf 0x1b1904f840f9103e240f8100aa40131))) (.nd (.nd (.lf 1105) (.lf 11129)) (.nd (.lf 7025) (.lf 0)))) (.nd (.nd (.nd (.lf 3241) (.lf 7337)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2981) (.lf 12121)) (.nd (.lf 8065) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12369)) (.nd (.lf 0) (.lf 12705))) (.nd (.nd (.lf 2305) (.lf 10537)) (.nd (.lf 6401) (.lf 0)))) (.nd (.nd (.nd (.lf 1249) (.lf 9593)) (.nd (.lf 3709) (.lf 0))) (.nd (.nd (.lf 4329) (.lf 0)) (.nd (.lf 7417) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1083) (.lf 10657)) (.nd (.lf 1009) (.lf 13003))) (.nd (.nd (.lf 2867) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1897) (.lf 7323)) (.nd (.lf 5857) (.lf 0))) (.nd (.nd (.lf 0) (.lf 11977)) (.nd (.lf 7993) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 465) (.lf 1717)) (.nd (.lf 0) (.lf 12795))) (.nd (.nd (.lf 3057) (.lf 10753)) (.nd (.lf 6617) (.lf 0)))) (.nd (.nd (.nd (.lf 1537) (.lf 9729)) (.nd (.lf 5649) (.lf 0))) (.nd (.nd (.lf 3635) (.lf 8277)) (.nd (.lf 8369) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 969) (.lf 9251)) (.nd (.lf 3901) (.lf 0))) (.nd (.nd (.lf 3113) (.lf 11641)) (.nd (.lf 11443) (.lf 0)))) (.nd (.nd (.nd (.lf 2017) (.lf 0)) (.nd (.lf 6169) (.lf 0))) (.nd (.nd (.lf 0) (.lf 9993)) (.nd (.lf 2683) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8385)) (.nd (.lf 0x3b6c0d33) (.lf 0))) (.nd (.nd (.lf 2193) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2265) (.lf 9401)) (.nd (.lf 5193) (.lf 13353))) (.nd (.nd (.lf 3185) (.lf 7307)) (.nd (.lf 7301) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 569) (.lf 0xe7d028d40435)) (.nd (.lf 4793) (.lf 957))) (.nd (.nd (.lf 2649) (.lf 10865)) (.nd (.lf 6745) (.lf 0)))) (.nd (.nd (.nd (.lf 1609) (.lf 11557)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4291) (.lf 0xb8c42e29)) (.nd (.lf 0x1114016d) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1529) (.lf 8815)) (.nd (.lf 0) (.lf 12665))) (.nd (.nd (.lf 2457) (.lf 0)) (.nd (.lf 6473) (.lf 0)))) (.nd (.nd (.nd (.lf 0x230c011b) (.lf 5595)) (.nd (.lf 5681) (.lf 0))) (.nd (.nd (.lf 0x36c40da9) (.lf 0)) (.nd (.lf 7545) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 9837) (.lf 12353)) (.nd (.lf 5137) (.lf 12441))) (.nd (.nd (.lf 0) (.lf 11161)) (.nd (.lf 6985) (.lf 0)))) (.nd (.nd (.nd (.lf 10589) (.lf 7633)) (.nd (.lf 5969) (.lf 0))) (.nd (.nd (.lf 0x3e440f89) (.lf 12081)) (.nd (.lf 177) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 0)) (.nd (.lf 4369) (.lf 13153))) (.nd (.nd (.lf 2273) (.lf 10497)) (.nd (.lf 6353) (.lf 0)))) (.nd (.nd (.nd (.lf 1193) (.lf 4209)) (.nd (.lf 5307) (.lf 0))) (.nd (.nd (.lf 5185) (.lf 11485)) (.nd (.lf 337) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 11145) (.lf 8965)) (.nd (.lf 4833) (.lf 0))) (.nd (.nd (.lf 2937) (.lf 10969)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1717) (.lf 0)) (.nd (.lf 3017) (.lf 0))) (.nd (.nd (.lf 3993) (.lf 11961)) (.nd (.lf 7953) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 425) (.lf 8753)) (.nd (.lf 0) (.lf 12369))) (.nd (.nd (.lf 2513) (.lf 0)) (.nd (.lf 6595) (.lf 0)))) (.nd (.nd (.nd (.lf 3265) (.lf 9719)) (.nd (.lf 5605) (.lf 0))) (.nd (.nd (.lf 3601) (.lf 11731)) (.nd (.lf 7681) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 937) (.lf 9217)) (.nd (.lf 6441) (.lf 8307))) (.nd (.nd (.lf 3153) (.lf 11233)) (.nd (.lf 6577) (.lf 0)))) (.nd (.nd (.nd (.lf 1993) (.lf 0)) (.nd (.lf 10355) (.lf 0))) (.nd (.nd (.lf 4061) (.lf 12213)) (.nd (.lf 8169) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 10067)) (.nd (.lf 4257) (.lf 12401))) (.nd (.nd (.lf 4601) (.lf 10389)) (.nd (.lf 6281) (.lf 0)))) (.nd (.nd (.nd (.lf 345) (.lf 9491)) (.nd (.lf 5249) (.lf 13417))) (.nd (.nd (.lf 2819) (.lf 11409)) (.nd (.lf 2139) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 641) (.lf 8915)) (.nd (.lf 4747) (.lf 6577))) (.nd (.nd (.lf 0xc7b01d2c0643) (.lf 2089)) (.nd (.lf 6791) (.lf 0)))) (.nd (.nd (.nd (.lf 1737) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3777) (.lf 0)) (.nd (.lf 7875) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2737) (.lf 10001)) (.nd (.lf 2425) (.lf 0))) (.nd (.nd (.lf 0) (.lf 6033)) (.nd (.lf 6537) (.lf 0)))) (.nd (.nd (.nd (.lf 1483) (.lf 9657)) (.nd (.lf 5529) (.lf 0))) (.nd (.nd (.lf 313) (.lf 5605)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 11747) (.lf 0)) (.nd (.lf 5041) (.lf 0))) (.nd (.nd (.lf 4667) (.lf 11179)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xe7d028d40435) (.lf 10293)) (.nd (.lf 4409) (.lf 0))) (.nd (.nd (.lf 4097) (.lf 12219)) (.nd (.lf 8115) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12345)) (.nd (.lf 4417) (.lf 12721))) (.nd (.nd (.lf 2819) (.lf 10571)) (.nd (.lf 1093) (.lf 0)))) (.nd (.nd (.nd (.lf 1625) (.lf 0)) (.nd (.lf 5369) (.lf 0))) (.nd (.nd (.lf 3385) (.lf 5595)) (.nd (.lf 7441) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 865) (.lf 9307)) (.nd (.lf 4955) (.lf 13033))) (.nd (.nd (.lf 2889) (.lf 11045)) (.nd (.lf 6929) (.lf 0)))) (.nd (.nd (.nd (.lf 1439) (.lf 10161)) (.nd (.lf 6121) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 489) (.lf 12353)) (.nd (.lf 10245) (.lf 12825))) (.nd (.nd (.lf 1049) (.lf 10785)) (.nd (.lf 0x1c09070041071) (.lf 0)))) (.nd (.nd (.nd (.lf 1561) (.lf 9769)) (.nd (.lf 5953) (.lf 0))) (.nd (.nd (.lf 357) (.lf 11769)) (.nd (.lf 7699) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1123) (.lf 9331)) (.nd (.lf 5157) (.lf 13289))) (.nd (.nd (.lf 3145) (.lf 0)) (.nd (.lf 7225) (.lf 0)))) (.nd (.nd (.nd (.lf 10045) (.lf 10297)) (.nd (.lf 10061) (.lf 0))) (.nd (.nd (.lf 0x39240e41) (.lf 12275)) (.nd (.lf 8241) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 8409)) (.nd (.lf 0) (.lf 12331))) (.nd (.nd (.lf 2139) (.lf 0)) (.nd (.lf 6219) (.lf 0)))) (.nd (.nd (.nd (.lf 1097) (.lf 9393)) (.nd (.lf 4369) (.lf 13337))) (.nd (.nd (.lf 3339) (.lf 11321)) (.nd (.lf 7285) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 301) (.lf 8857)) (.nd (.lf 4859) (.lf 0xc54c277b))) (.nd (.nd (.lf 3513) (.lf 0)) (.nd (.lf 6697) (.lf 0)))) (.nd (.nd (.nd (.lf 4409) (.lf 0)) (.nd (.lf 337) (.lf 0))) (.nd (.nd (.lf 2235) (.lf 11867)) (.nd (.lf 7769) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x1114016d) (.lf 0)) (.nd (.lf 0) (.lf 12729))) (.nd (.nd (.lf 3233) (.lf 10619)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2147) (.lf 10073)) (.nd (.lf 5449) (.lf 0))) (.nd (.nd (.lf 3449) (.lf 3993)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 809) (.lf 9899)) (.nd (.lf 1065) (.lf 12441))) (.nd (.nd (.lf 2929) (.lf 11105)) (.nd (.lf 6961) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1d840759) (.lf 0)) (.nd (.lf 0x594012d) (.lf 0))) (.nd (.nd (.lf 3945) (.lf 12099)) (.nd (.lf 1105) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 153) (.lf 8489)) (.nd (.lf 4547) (.lf 0))) (.nd (.nd (.lf 0x23430230c0743) (.lf 10473)) (.nd (.lf 6341) (.lf 0)))) (.nd (.nd (.nd (.lf 1421) (.lf 9467)) (.nd (.lf 2305) (.lf 0x7ecc1e8b))) (.nd (.nd (.lf 0) (.lf 5843)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 673) (.lf 8953)) (.nd (.lf 0x22240881) (.lf 0))) (.nd (.nd (.lf 1625) (.lf 10947)) (.nd (.lf 6843) (.lf 0)))) (.nd (.nd (.nd (.lf 1761) (.lf 10107)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3825) (.lf 11929)) (.nd (.lf 8073) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 409) (.lf 8713)) (.nd (.lf 4689) (.lf 0))) (.nd (.nd (.lf 2731) (.lf 10737)) (.nd (.lf 6577) (.lf 0)))) (.nd (.nd (.nd (.lf 2499) (.lf 0)) (.nd (.lf 5585) (.lf 0))) (.nd (.nd (.lf 0x2165039f40435) (.lf 11721)) (.nd (.lf 7625) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9281)) (.nd (.lf 7819) (.lf 12441))) (.nd (.nd (.lf 3033) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1961) (.lf 0)) (.nd (.lf 4849) (.lf 0))) (.nd (.nd (.lf 4021) (.lf 12193)) (.nd (.lf 3017) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8353)) (.nd (.lf 0) (.lf 1651))) (.nd (.nd (.lf 2201) (.lf 10361)) (.nd (.lf 6273) (.lf 0)))) (.nd (.nd (.nd (.lf 1651) (.lf 9425)) (.nd (.lf 5233) (.lf 13401))) (.nd (.nd (.lf 10685) (.lf 0)) (.nd (.lf 1083) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 617) (.lf 0)) (.nd (.lf 3701) (.lf 6177))) (.nd (.nd (.lf 2965) (.lf 10897)) (.nd (.lf 9907) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1a840699) (.lf 9917)) (.nd (.lf 5769) (.lf 0))) (.nd (.nd (.lf 2089) (.lf 5193)) (.nd (.lf 7857) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1603) (.lf 8641)) (.nd (.lf 4521) (.lf 12633))) (.nd (.nd (.lf 3313) (.lf 10169)) (.nd (.lf 6525) (.lf 0)))) (.nd (.nd (.nd (.lf 1717) (.lf 10037)) (.nd (.lf 5491) (.lf 0))) (.nd (.nd (.lf 4121) (.lf 0)) (.nd (.lf 7593) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 857) (.lf 0)) (.nd (.lf 5025) (.lf 13161))) (.nd (.nd (.lf 0x28d40435) (.lf 11173)) (.nd (.lf 10333) (.lf 0)))) (.nd (.nd (.nd (.lf 1973) (.lf 6177)) (.nd (.lf 6049) (.lf 0))) (.nd (.nd (.lf 1725) (.lf 4827)) (.nd (.lf 8097) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12529)) (.nd (.lf 4395) (.lf 12713))) (.nd (.nd (.lf 2369) (.lf 10553)) (.nd (.lf 6385) (.lf 0)))) (.nd (.nd (.nd (.lf 0x14640511) (.lf 9505)) (.nd (.lf 5353) (.lf 0))) (.nd (.nd (.lf 3409) (.lf 11497)) (.nd (.lf 7521) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 917) (.lf 9001)) (.nd (.lf 0x4d241341) (.lf 0))) (.nd (.nd (.lf 4515) (.lf 0xac1c059f)) (.nd (.lf 6905) (.lf 0)))) (.nd (.nd (.nd (.lf 1841) (.lf 5307)) (.nd (.lf 6345) (.lf 0))) (.nd (.nd (.lf 957) (.lf 11993)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1449) (.lf 8817)) (.nd (.lf 0) (.lf 12809))) (.nd (.nd (.lf 2089) (.lf 233)) (.nd (.lf 245) (.lf 0)))) (.nd (.nd (.nd (.lf 1545) (.lf 9331)) (.nd (.lf 5267) (.lf 0))) (.nd (.nd (.lf 3665) (.lf 11753)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1113) (.lf 9085)) (.nd (.lf 5129) (.lf 13273))) (.nd (.nd (.lf 2395) (.lf 11267)) (.nd (.lf 7201) (.lf 0)))) (.nd (.nd (.nd (.lf 2033) (.lf 5731)) (.nd (.lf 6153) (.lf 0))) (.nd (.nd (.lf 4195) (.lf 0xbf842fd9)) (.nd (.lf 8221) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 5307)) (.nd (.lf 9037) (.lf 3777))) (.nd (.nd (.lf 0x3221022240881) (.lf 0)) (.nd (.lf 6249) (.lf 0)))) (.nd (.nd (.nd (.lf 1817) (.lf 1825)) (.nd (.lf 1447) (.lf 5473))) (.nd (.nd (.lf 0x32240c81) (.lf 0)) (.nd (.lf 3179) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1437) (.lf 0x85940e7d)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3073) (.lf 1651)) (.nd (.lf 6737) (.lf 0)))) (.nd (.nd (.nd (.lf 3001) (.lf 9857)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4593) (.lf 11861)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1077) (.lf 9043)) (.nd (.lf 4473) (.lf 12657))) (.nd (.nd (.lf 2579) (.lf 4747)) (.nd (.lf 251) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3bd00594012d) (.lf 9617)) (.nd (.lf 5473) (.lf 0))) (.nd (.nd (.lf 3529) (.lf 11699)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 825) (.lf 9105)) (.nd (.lf 5009) (.lf 12441))) (.nd (.nd (.lf 0x478411d9) (.lf 11121)) (.nd (.lf 7307) (.lf 0)))) (.nd (.nd (.nd (.lf 2319) (.lf 10193)) (.nd (.lf 5985) (.lf 0))) (.nd (.nd (.lf 1859) (.lf 12113)) (.nd (.lf 8041) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4505) (.lf 12545))) (.nd (.nd (.lf 2291) (.lf 10521)) (.nd (.lf 6369) (.lf 0)))) (.nd (.nd (.nd (.lf 1241) (.lf 10141)) (.nd (.lf 5337) (.lf 0))) (.nd (.nd (.lf 3353) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 923) (.lf 9089)) (.nd (.lf 4899) (.lf 12985))) (.nd (.nd (.lf 0x474c11a3) (.lf 10993)) (.nd (.lf 6857) (.lf 0)))) (.nd (.nd (.nd (.lf 1793) (.lf 6633)) (.nd (.lf 9955) (.lf 0))) (.nd (.nd (.lf 0xe7d028d40435) (.lf 12337)) (.nd (.lf 4547) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 473) (.lf 0)) (.nd (.lf 10229) (.lf 12521))) (.nd (.nd (.lf 2521) (.lf 0)) (.nd (.lf 1009) (.lf 0)))) (.nd (.nd (.nd (.lf 1465) (.lf 193)) (.nd (.lf 5633) (.lf 0))) (.nd (.nd (.lf 1725) (.lf 0)) (.nd (.lf 10011) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 4659) (.lf 9369)) (.nd (.lf 331) (.lf 0))) (.nd (.nd (.lf 3777) (.lf 0)) (.nd (.lf 7143) (.lf 0)))) (.nd (.nd (.nd (.lf 1977) (.lf 0)) (.nd (.lf 0x81540f3d) (.lf 0))) (.nd (.nd (.lf 4145) (.lf 12233)) (.nd (.lf 8041) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8401)) (.nd (.lf 8339) (.lf 12353))) (.nd (.nd (.lf 2225) (.lf 0)) (.nd (.lf 6289) (.lf 0)))) (.nd (.nd (.nd (.lf 1153) (.lf 9441)) (.nd (.lf 0xa2ec1493) (.lf 13433))) (.nd (.nd (.lf 4345) (.lf 11465)) (.nd (.lf 7337) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1093) (.lf 3701)) (.nd (.lf 979) (.lf 0))) (.nd (.nd (.lf 9515) (.lf 0x2873029ec0673)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 4105) (.lf 10089)) (.nd (.lf 5801) (.lf 0))) (.nd (.nd (.lf 4873) (.lf 11947)) (.nd (.lf 7921) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1281) (.lf 8887)) (.nd (.lf 0) (.lf 12737))) (.nd (.nd (.lf 2473) (.lf 0)) (.nd (.lf 6561) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3b6c017b) (.lf 5545)) (.nd (.lf 4801) (.lf 0))) (.nd (.nd (.lf 3065) (.lf 11689)) (.nd (.lf 7601) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 889) (.lf 9185)) (.nd (.lf 0) (.lf 12427))) (.nd (.nd (.lf 3017) (.lf 0)) (.nd (.lf 7209) (.lf 0)))) (.nd (.nd (.nd (.lf 1945) (.lf 10209)) (.nd (.lf 6065) (.lf 0))) (.nd (.nd (.lf 4235) (.lf 12161)) (.nd (.lf 8137) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8521)) (.nd (.lf 0) (.lf 12539))) (.nd (.nd (.lf 4681) (.lf 10579)) (.nd (.lf 6411) (.lf 0)))) (.nd (.nd (.nd (.lf 1313) (.lf 8129)) (.nd (.lf 5409) (.lf 0))) (.nd (.nd (.lf 5163) (.lf 11561)) (.nd (.lf 7553) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 761) (.lf 2981)) (.nd (.lf 0) (.lf 5865))) (.nd (.nd (.lf 2905) (.lf 11085)) (.nd (.lf 0x55cc0edb) (.lf 0)))) (.nd (.nd (.nd (.lf 1921) (.lf 0)) (.nd (.lf 5905) (.lf 0))) (.nd (.nd (.lf 3901) (.lf 0)) (.nd (.lf 4849) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x8440209) (.lf 12369)) (.nd (.lf 0) (.lf 12907))) (.nd (.nd (.lf 2601) (.lf 10801)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1585) (.lf 9785)) (.nd (.lf 5665) (.lf 0))) (.nd (.nd (.lf 3713) (.lf 9037)) (.nd (.lf 7737) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1667) (.lf 9361)) (.nd (.lf 5169) (.lf 13305))) (.nd (.nd (.lf 4161) (.lf 5801)) (.nd (.lf 7249) (.lf 0)))) (.nd (.nd (.nd (.lf 2425) (.lf 0)) (.nd (.lf 6233) (.lf 0))) (.nd (.nd (.lf 4265) (.lf 4609)) (.nd (.lf 0) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 2731)) (.nd (.lf 0) (.lf 12305))) (.nd (.nd (.lf 2113) (.lf 0)) (.nd (.lf 6201) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a40231) (.lf 9385)) (.nd (.lf 5581) (.lf 0))) (.nd (.nd (.lf 3347) (.lf 11313)) (.nd (.lf 9347) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 301) (.lf 12345)) (.nd (.lf 2291) (.lf 12923))) (.nd (.nd (.lf 0x107102b240ac1) (.lf 10833)) (.nd (.lf 9937) (.lf 0)))) (.nd (.nd (.nd (.lf 4409) (.lf 9825)) (.nd (.lf 5697) (.lf 0))) (.nd (.nd (.lf 3769) (.lf 11793)) (.nd (.lf 7765) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4449) (.lf 0))) (.nd (.nd (.lf 3217) (.lf 8129)) (.nd (.lf 10953) (.lf 0)))) (.nd (.nd (.nd (.lf 0x14c40529) (.lf 4651)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3441) (.lf 11569)) (.nd (.lf 7529) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 8915)) (.nd (.lf 0) (.lf 12441))) (.nd (.nd (.lf 2925) (.lf 0)) (.nd (.lf 6955) (.lf 0)))) (.nd (.nd (.nd (.lf 1873) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 5249) (.lf 0)) (.nd (.lf 5537) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12361)) (.nd (.lf 4273) (.lf 12433))) (.nd (.nd (.lf 0x3bd00594012d) (.lf 10481)) (.nd (.lf 4395) (.lf 0)))) (.nd (.nd (.nd (.lf 1413) (.lf 9457)) (.nd (.lf 5321) (.lf 0))) (.nd (.nd (.lf 0x594012d) (.lf 2579)) (.nd (.lf 7633) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 291) (.lf 8945)) (.nd (.lf 5097) (.lf 12953))) (.nd (.nd (.lf 4659) (.lf 4955)) (.nd (.lf 6825) (.lf 0)))) (.nd (.nd (.nd (.lf 4329) (.lf 10203)) (.nd (.lf 5829) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7929) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 337) (.lf 0x14640511)) (.nd (.lf 4677) (.lf 12769))) (.nd (.nd (.lf 2561) (.lf 10729)) (.nd (.lf 4291) (.lf 0)))) (.nd (.nd (.nd (.lf 1833) (.lf 0)) (.nd (.lf 5545) (.lf 0))) (.nd (.nd (.lf 0x2d440131) (.lf 11713)) (.nd (.lf 7619) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 9213)) (.nd (.lf 4409) (.lf 0))) (.nd (.nd (.lf 3025) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 209)) (.nd (.lf 6089) (.lf 0))) (.nd (.nd (.lf 2613) (.lf 0xbea414c1)) (.nd (.lf 4395) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 81) (.lf 8345)) (.nd (.lf 0) (.lf 3195))) (.nd (.nd (.lf 0) (.lf 7529)) (.nd (.lf 6793) (.lf 0)))) (.nd (.nd (.nd (.lf 1105) (.lf 5421)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2243) (.lf 11049)) (.nd (.lf 7313) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4089) (.lf 5409))) (.nd (.nd (.lf 2809) (.lf 10889)) (.nd (.lf 6777) (.lf 0)))) (.nd (.nd (.nd (.lf 0x230c0743) (.lf 0x9a842699)) (.nd (.lf 5763) (.lf 0))) (.nd (.nd (.lf 9235) (.lf 9745)) (.nd (.lf 8201) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 3049) (.lf 9865)) (.nd (.lf 4489) (.lf 0x31530c1ac277b))) (.nd (.nd (.lf 4025) (.lf 10697)) (.nd (.lf 6501) (.lf 0)))) (.nd (.nd (.nd (.lf 1717) (.lf 0)) (.nd (.lf 2425) (.lf 0))) (.nd (.nd (.lf 3545) (.lf 11617)) (.nd (.lf 7573) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 3709) (.lf 0x69c414f9))) (.nd (.nd (.lf 2981) (.lf 11225)) (.nd (.lf 7035) (.lf 0)))) (.nd (.nd (.nd (.lf 4169) (.lf 6401)) (.nd (.lf 6033) (.lf 0))) (.nd (.nd (.lf 1077) (.lf 12137)) (.nd (.lf 8081) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12353)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 2401) (.lf 10545)) (.nd (.lf 4033) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 9497)) (.nd (.lf 5385) (.lf 0))) (.nd (.nd (.lf 3369) (.lf 0)) (.nd (.lf 7449) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 721) (.lf 8993)) (.nd (.lf 4921) (.lf 0))) (.nd (.nd (.lf 2875) (.lf 0)) (.nd (.lf 0x5fec0c6b) (.lf 0)))) (.nd (.nd (.nd (.lf 331) (.lf 1667)) (.nd (.lf 5897) (.lf 0))) (.nd (.nd (.lf 2425) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1105) (.lf 0)) (.nd (.lf 4717) (.lf 12803))) (.nd (.nd (.lf 2553) (.lf 0)) (.nd (.lf 6633) (.lf 0)))) (.nd (.nd (.nd (.lf 1537) (.lf 9739)) (.nd (.lf 5657) (.lf 0))) (.nd (.nd (.lf 1049) (.lf 5421)) (.nd (.lf 8025) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1009) (.lf 9289)) (.nd (.lf 5113) (.lf 0x20730808c2013))) (.nd (.nd (.lf 0x1bfb01d2c0643) (.lf 11257)) (.nd (.lf 7185) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 1105) (.lf 0))) (.nd (.nd (.lf 4187) (.lf 0)) (.nd (.lf 283) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 49) (.lf 8329)) (.nd (.lf 4241) (.lf 3057))) (.nd (.nd (.lf 2395) (.lf 0)) (.nd (.lf 6241) (.lf 0)))) (.nd (.nd (.nd (.lf 1445) (.lf 1817)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3419) (.lf 11345)) (.nd (.lf 7307) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 585) (.lf 8865)) (.nd (.lf 5177) (.lf 0))) (.nd (.nd (.lf 2657) (.lf 10193)) (.nd (.lf 10053) (.lf 0)))) (.nd (.nd (.nd (.lf 3001) (.lf 5245)) (.nd (.lf 5689) (.lf 0))) (.nd (.nd (.lf 4977) (.lf 11853)) (.nd (.lf 7795) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2697) (.lf 10261)) (.nd (.lf 10921) (.lf 0))) (.nd (.nd (.lf 2411) (.lf 10667)) (.nd (.lf 4291) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3bd00594012d) (.lf 9609)) (.nd (.lf 5465) (.lf 0))) (.nd (.nd (.lf 2927) (.lf 12521)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 851) (.lf 9113)) (.nd (.lf 5001) (.lf 12441))) (.nd (.nd (.lf 2953) (.lf 11117)) (.nd (.lf 7009) (.lf 0)))) (.nd (.nd (.nd (.lf 4313) (.lf 6617)) (.nd (.lf 5977) (.lf 0))) (.nd (.nd (.lf 4001) (.lf 12153)) (.nd (.lf 0xaef4152d) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 9281) (.lf 0))) (.nd (.nd (.lf 0x29ec0683) (.lf 10505)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 12189) (.lf 10149)) (.nd (.lf 5313) (.lf 0))) (.nd (.nd (.lf 4089) (.lf 11489)) (.nd (.lf 7491) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1725) (.lf 8969)) (.nd (.lf 4841) (.lf 9785))) (.nd (.nd (.lf 2849) (.lf 0)) (.nd (.lf 6851) (.lf 0)))) (.nd (.nd (.nd (.lf 2235) (.lf 10113)) (.nd (.lf 6603) (.lf 0))) (.nd (.nd (.lf 0xe7d028d40435) (.lf 9273)) (.nd (.lf 7977) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 733) (.lf 0)) (.nd (.lf 3577) (.lf 12777))) (.nd (.nd (.lf 0x6fec0c7b01d2c0643) (.lf 7313)) (.nd (.lf 11329) (.lf 0)))) (.nd (.nd (.nd (.lf 0x496c0643) (.lf 9457)) (.nd (.lf 5619) (.lf 0))) (.nd (.nd (.lf 1077) (.lf 12353)) (.nd (.lf 8345) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 945) (.lf 3073)) (.nd (.lf 5081) (.lf 12427))) (.nd (.nd (.lf 3379) (.lf 11241)) (.nd (.lf 7345) (.lf 0)))) (.nd (.nd (.nd (.lf 1105) (.lf 0)) (.nd (.lf 6105) (.lf 0))) (.nd (.nd (.lf 4633) (.lf 0xbf140e7d)) (.nd (.lf 1169) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 9) (.lf 8377)) (.nd (.lf 4291) (.lf 12409))) (.nd (.nd (.lf 4609) (.lf 10411)) (.nd (.lf 4291) (.lf 0)))) (.nd (.nd (.nd (.lf 1177) (.lf 9085)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3681) (.lf 11417)) (.nd (.lf 7329) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x16740585) (.lf 8921)) (.nd (.lf 4761) (.lf 12937))) (.nd (.nd (.lf 9523) (.lf 0)) (.nd (.lf 6793) (.lf 0)))) (.nd (.nd (.nd (.lf 1705) (.lf 2913)) (.nd (.lf 5793) (.lf 0))) (.nd (.nd (.lf 3793) (.lf 11889)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2745) (.lf 0)) (.nd (.lf 4553) (.lf 12761))) (.nd (.nd (.lf 345) (.lf 7921)) (.nd (.lf 5809) (.lf 0)))) (.nd (.nd (.nd (.lf 301) (.lf 0x974425c9)) (.nd (.lf 5409) (.lf 0))) (.nd (.nd (.lf 3721) (.lf 9001)) (.nd (.lf 9947) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 899) (.lf 9169)) (.nd (.lf 4089) (.lf 0))) (.nd (.nd (.lf 3625) (.lf 11185)) (.nd (.lf 7075) (.lf 0)))) (.nd (.nd (.nd (.lf 3811) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4021) (.lf 12149)) (.nd (.lf 8129) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 8509)) (.nd (.lf 0) (.lf 4395))) (.nd (.nd (.lf 321) (.lf 0)) (.nd (.lf 6397) (.lf 0)))) (.nd (.nd (.nd (.lf 1273) (.lf 10277)) (.nd (.lf 5401) (.lf 0))) (.nd (.nd (.lf 0x2b240ac1) (.lf 11627)) (.nd (.lf 7465) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 4313) (.lf 9097)) (.nd (.lf 1973) (.lf 13043))) (.nd (.nd (.lf 2897) (.lf 11049)) (.nd (.lf 6937) (.lf 0)))) (.nd (.nd (.nd (.lf 1913) (.lf 9825)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3889) (.lf 12019)) (.nd (.lf 11019) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 371) (.lf 8833)) (.nd (.lf 10253) (.lf 12395))) (.nd (.nd (.lf 0x29c40a69) (.lf 10797)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1577) (.lf 0x2b240ac1)) (.nd (.lf 5675) (.lf 0))) (.nd (.nd (.lf 4033) (.lf 7417)) (.nd (.lf 7721) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 305) (.lf 9355)) (.nd (.lf 4033) (.lf 0))) (.nd (.nd (.lf 4089) (.lf 0)) (.nd (.lf 7243) (.lf 0)))) (.nd (.nd (.nd (.lf 5995) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1c0907004107102b240ac1) (.lf 12289)) (.nd (.lf 8987) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 10281)) (.nd (.lf 2123) (.lf 12321))) (.nd (.nd (.lf 2169) (.lf 0)) (.nd (.lf 6231) (.lf 0)))) (.nd (.nd (.nd (.lf 2123) (.lf 9929)) (.nd (.lf 5225) (.lf 0))) (.nd (.nd (.lf 3179) (.lf 11377)) (.nd (.lf 7289) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 561) (.lf 185)) (.nd (.lf 0) (.lf 12883))) (.nd (.nd (.lf 2641) (.lf 10865)) (.nd (.lf 2731) (.lf 0)))) (.nd (.nd (.nd (.lf 4409) (.lf 10081)) (.nd (.lf 5731) (.lf 0))) (.nd (.nd (.lf 3851) (.lf 11841)) (.nd (.lf 7777) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2969) (.lf 0)) (.nd (.lf 1105) (.lf 0))) (.nd (.nd (.lf 2449) (.lf 10625)) (.nd (.lf 6465) (.lf 0)))) (.nd (.nd (.nd (.lf 2155) (.lf 1105)) (.nd (.lf 5595) (.lf 0))) (.nd (.nd (.lf 365) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 801) (.lf 0)) (.nd (.lf 4993) (.lf 13233))) (.nd (.nd (.lf 0) (.lf 9113)) (.nd (.lf 6973) (.lf 0)))) (.nd (.nd (.nd (.lf 9213) (.lf 10169)) (.nd (.lf 5963) (.lf 0))) (.nd (.nd (.lf 3969) (.lf 12073)) (.nd (.lf 8019) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 1867)) (.nd (.lf 4369) (.lf 0))) (.nd (.nd (.lf 1717) (.lf 10489)) (.nd (.lf 9993) (.lf 0)))) (.nd (.nd (.nd (.lf 2235) (.lf 203)) (.nd (.lf 6585) (.lf 0))) (.nd (.nd (.lf 0) (.lf 7619)) (.nd (.lf 7361) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0xaa40131) (.lf 1973)) (.nd (.lf 7001) (.lf 12963))) (.nd (.nd (.lf 2841) (.lf 10961)) (.nd (.lf 227) (.lf 0)))) (.nd (.nd (.nd (.lf 1717) (.lf 0)) (.nd (.lf 5843) (.lf 0))) (.nd (.nd (.lf 4089) (.lf 0)) (.nd (.lf 7937) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x594012d) (.lf 8737)) (.nd (.lf 4667) (.lf 6411))) (.nd (.nd (.lf 2715) (.lf 0)) (.nd (.lf 6609) (.lf 0)))) (.nd (.nd (.nd (.lf 1673) (.lf 0)) (.nd (.lf 5595) (.lf 0))) (.nd (.nd (.lf 0x2165039f40435) (.lf 0)) (.nd (.lf 8515) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 12265) (.lf 0)) (.nd (.lf 5057) (.lf 8307))) (.nd (.nd (.lf 4033) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 2657) (.lf 0)) (.nd (.lf 6099) (.lf 0))) (.nd (.nd (.lf 4155) (.lf 257)) (.nd (.lf 8161) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 97) (.lf 8393)) (.nd (.lf 4249) (.lf 0))) (.nd (.nd (.lf 2633) (.lf 217)) (.nd (.lf 6313) (.lf 0)))) (.nd (.nd (.nd (.lf 1049) (.lf 9433)) (.nd (.lf 5247) (.lf 0))) (.nd (.nd (.lf 0x39240e41) (.lf 12849)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 625) (.lf 0)) (.nd (.lf 10649) (.lf 0))) (.nd (.nd (.lf 2089) (.lf 10977)) (.nd (.lf 6809) (.lf 0)))) (.nd (.nd (.nd (.lf 0x2c0b06fec0c7b01d2c0643) (.lf 0)) (.nd (.lf 5785) (.lf 0))) (.nd (.nd (.lf 3785) (.lf 9273)) (.nd (.lf 7865) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 3065) (.lf 8673)) (.nd (.lf 4651) (.lf 0))) (.nd (.nd (.lf 4177) (.lf 0)) (.nd (.lf 9985) (.lf 0)))) (.nd (.nd (.nd (.lf 1475) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3561) (.lf 0)) (.nd (.lf 7577) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 1793)) (.nd (.lf 5033) (.lf 12441))) (.nd (.nd (.lf 331) (.lf 11545)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xe7d028d40435) (.lf 6201)) (.nd (.lf 6059) (.lf 0))) (.nd (.nd (.lf 3513) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 12617)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 1651) (.lf 10561)) (.nd (.lf 6417) (.lf 0)))) (.nd (.nd (.nd (.lf 2089) (.lf 5763)) (.nd (.lf 5363) (.lf 0))) (.nd (.nd (.lf 0x41c40dc1) (.lf 11513)) (.nd (.lf 4121) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 745) (.lf 0)) (.nd (.lf 0) (.lf 13025))) (.nd (.nd (.lf 2881) (.lf 0xac1c05a7)) (.nd (.lf 6921) (.lf 0)))) (.nd (.nd (.nd (.lf 1849) (.lf 10153)) (.nd (.lf 10027) (.lf 0))) (.nd (.nd (.lf 1729) (.lf 12027)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 2089) (.lf 8825)) (.nd (.lf 10237) (.lf 12817))) (.nd (.nd (.lf 2265) (.lf 10777)) (.nd (.lf 6641) (.lf 0)))) (.nd (.nd (.nd (.lf 1553) (.lf 9745)) (.nd (.lf 5865) (.lf 0))) (.nd (.nd (.lf 3701) (.lf 11761)) (.nd (.lf 7689) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1017) (.lf 9321)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 7217) (.lf 0)))) (.nd (.nd (.nd (.lf 2041) (.lf 0)) (.nd (.lf 4369) (.lf 0))) (.nd (.nd (.lf 4201) (.lf 12283)) (.nd (.lf 8289) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 65) (.lf 8481)) (.nd (.lf 4529) (.lf 0xc1ac277b))) (.nd (.nd (.lf 2089) (.lf 2683)) (.nd (.lf 6715) (.lf 0)))) (.nd (.nd (.nd (.lf 1593) (.lf 0)) (.nd (.lf 3065) (.lf 4097))) (.nd (.nd (.lf 3737) (.lf 11355)) (.nd (.lf 4977) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1105) (.lf 0)) (.nd (.lf 0) (.lf 12865))) (.nd (.nd (.lf 2705) (.lf 10849)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 4481) (.lf 0)) (.nd (.lf 5705) (.lf 0))) (.nd (.nd (.lf 0x3ac40ea9) (.lf 11873)) (.nd (.lf 7819) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 1973) (.lf 9977)) (.nd (.lf 1651) (.lf 0))) (.nd (.nd (.lf 2417) (.lf 10675)) (.nd (.lf 6481) (.lf 0)))) (.nd (.nd (.nd (.lf 1385) (.lf 10269)) (.nd (.lf 5483) (.lf 0))) (.nd (.nd (.lf 291) (.lf 11601)) (.nd (.lf 7561) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1083) (.lf 0)) (.nd (.lf 3709) (.lf 13185))) (.nd (.nd (.lf 4585) (.lf 11137)) (.nd (.lf 7105) (.lf 0)))) (.nd (.nd (.nd (.lf 2439) (.lf 4201)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 9745) (.lf 12129)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 1093)) (.nd (.lf 4377) (.lf 0))) (.nd (.nd (.lf 2377) (.lf 10529)) (.nd (.lf 6377) (.lf 0)))) (.nd (.nd (.nd (.lf 1225) (.lf 9561)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3329) (.lf 0)) (.nd (.lf 7385) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 705) (.lf 8977)) (.nd (.lf 2123) (.lf 12993))) (.nd (.nd (.lf 4563) (.lf 11089)) (.nd (.lf 6865) (.lf 0)))) (.nd (.nd (.nd (.lf 1825) (.lf 10129)) (.nd (.lf 5849) (.lf 0))) (.nd (.nd (.lf 4141) (.lf 12003)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 457) (.lf 8929)) (.nd (.lf 4705) (.lf 12785))) (.nd (.nd (.lf 2529) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 331) (.lf 8241)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 3617) (.lf 1083)) (.nd (.lf 7713) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 2913) (.lf 9241)) (.nd (.lf 5089) (.lf 13249))) (.nd (.nd (.lf 3195) (.lf 5193)) (.nd (.lf 7145) (.lf 0)))) (.nd (.nd (.nd (.lf 10613) (.lf 10769)) (.nd (.lf 6139) (.lf 0))) (.nd (.nd (.lf 0) (.lf 7257)) (.nd (.lf 8193) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 129) (.lf 8417)) (.nd (.lf 9963) (.lf 0))) (.nd (.nd (.lf 2217) (.lf 10463)) (.nd (.lf 6301) (.lf 0)))) (.nd (.nd (.nd (.lf 0x12440489) (.lf 9529)) (.nd (.lf 5273) (.lf 0))) (.nd (.nd (.lf 4113) (.lf 11425)) (.nd (.lf 7209) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 649) (.lf 12369)) (.nd (.lf 4785) (.lf 12945))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 10019) (.lf 0)))) (.nd (.nd (.nd (.lf 1729) (.lf 6411)) (.nd (.lf 5809) (.lf 0))) (.nd (.nd (.lf 9217) (.lf 11905)) (.nd (.lf 6481) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 969) (.lf 8689)) (.nd (.lf 4645) (.lf 12745))) (.nd (.nd (.lf 3195) (.lf 11033)) (.nd (.lf 6569) (.lf 0)))) (.nd (.nd (.nd (.lf 1425) (.lf 12361)) (.nd (.lf 5561) (.lf 0))) (.nd (.nd (.lf 3065) (.lf 0)) (.nd (.lf 9849) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 169) (.lf 313))) (.nd (.nd (.lf 3131) (.lf 0x2c0c08f3)) (.nd (.lf 7081) (.lf 0)))) (.nd (.nd (.nd (.lf 2327) (.lf 10217)) (.nd (.lf 6073) (.lf 0))) (.nd (.nd (.lf 0x42041079) (.lf 4515)) (.nd (.lf 8145) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 11913) (.lf 8561)) (.nd (.lf 0x8b0c125b) (.lf 2841))) (.nd (.nd (.lf 521) (.lf 10595)) (.nd (.lf 6769) (.lf 0)))) (.nd (.nd (.nd (.lf 283) (.lf 9545)) (.nd (.lf 5421) (.lf 0))) (.nd (.nd (.lf 0x36640d91) (.lf 0)) (.nd (.lf 7475) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x23cc011b) (.lf 0x8df4234d)) (.nd (.lf 4969) (.lf 0))) (.nd (.nd (.lf 0x2873029ec0683) (.lf 11203)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 1929) (.lf 0)) (.nd (.lf 5913) (.lf 0))) (.nd (.nd (.lf 3905) (.lf 12041)) (.nd (.lf 4161) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x8040111) (.lf 1077)) (.nd (.lf 10189) (.lf 12913))) (.nd (.nd (.lf 2425) (.lf 0)) (.nd (.lf 6665) (.lf 0)))) (.nd (.nd (.nd (.lf 4033) (.lf 9809)) (.nd (.lf 5675) (.lf 0))) (.nd (.nd (.lf 4867) (.lf 0)) (.nd (.lf 7753) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1049) (.lf 0)) (.nd (.lf 1105) (.lf 0))) (.nd (.nd (.lf 4827) (.lf 11297)) (.nd (.lf 7257) (.lf 0)))) (.nd (.nd (.nd (.lf 291) (.lf 0)) (.nd (.lf 6177) (.lf 0))) (.nd (.nd (.lf 0) (.lf 4601)) (.nd (.lf 8265) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DT : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x224027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x4200c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x54d227) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x435205) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4210c704150c703db0c7) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4210c703da0c7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x3d90c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4b3227) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3d0027) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x3cd027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3db0a7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x5720a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x44a2490449249044a2270449227044a2050449205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0x4220c7))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3d00c7) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x487205)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3d902703d0027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4200c904200a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x37126b03712490371227)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x46c0c904210c904150c9046c0a704210a704150a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x44824904472490448227044722704482050447205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x5970c7) (.lf 0)))) (.nd (.nd (.nd (.lf 0x37326b037226b037126b037324903722490371249037322703722270371227) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x4352270435205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x4230c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x3cd0c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x5a00c704210c7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3dc02703d902703d0027) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3d006b03d004903d0027)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4210c904150c903db0c904210a704150a703db0a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3722270371227) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3db06b03da06b03db04903da04903db02703da027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4200a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x5b324905b322705b3205)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3d90a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4230a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x43624904362270436205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3d9027) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3d006b03d004903d0027)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x46c0c704210c704150c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x46c0a704210a704150a7) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4230c904230a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x5a00c904210c905a00a704210a7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x3d00c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3dc0c903dc0a7) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x3dc0c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x43924904392270439205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x42d0c704220c704210c7) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4210c704150c7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3d906b03d904903d9027) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3dc02703d9027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4482050447205) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3cd0a7) (.lf 0)) (.nd (.lf 0x37326b03732490373227) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x4220a7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3dc0a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x43524904352270435205)) (.nd (.lf 0x224027) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3dc027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x3c626b03c624903c6227) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3d006b03d004903d0027) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x37326b037226b0373249037224903732270372227) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4210c703db0c703da0c7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x22e027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x487205) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3db06b03db04903db027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4210a703db0a703da0a7) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3dc0c903dc0a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x44a2050449205) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x37226b03722490372227)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x41502703db027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x59706b05970490597027)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3cd0c903cd0a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x42d0c904220c904210c9042d0a704220a704210a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x439205) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3dc06b03dc04903dc027) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4210c903db0c903da0c904210a703db0a703da0a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x46724904492490448249044724904672270449227044822704472270467205044920504482050447205)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x37126b03712490371227) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x3d00c903d00a7) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x37126b03712490371227) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x37226b03722490372227) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x467205044920504482050447205) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x415027) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x3d90c903d90a7) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x3da027) (.lf 0)) (.nd (.lf 0x46c0a7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x5980c7)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x54f227) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x3dc06b03d006b03dc04903d004903dc02703d0027) (.lf 0)) (.nd (.lf 0) (.lf 0x224027))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x5b32050487205) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x37326b03732490373227) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x436205) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x372227) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3cd06b03cd04903cd027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DL : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1) (.lf 0x3360335033403330000)) (.nd (.lf 0xb8011d01e001df0000) (.lf 0x1c902c4000000000000))) (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x37601220000010c010b)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x10f010e010d010c010b) (.lf 0x4401aa000000000000)) (.nd (.lf 0x1be02de02dd01eb00c2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0)) (.nd (.lf 0x214021a021902110000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x29402ce02cd00000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xeb00ea00e900e800aa) (.lf 0x39a0399039800000000)) (.nd (.lf 0x540053026f026e01c0) (.lf 0))) (.nd (.nd (.lf 0x1b701b601b501b4012f) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x170016000000000000) (.lf 843)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0x239014c000000000000)) (.nd (.lf 0x16501a501a400000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xc100c000bf00be0000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1a801a7013901a60137) (.lf 850)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x2bb02ba018900000000)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0x17201710170016f00f2) (.lf 0x14200d5000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10f010e010d010c010b) (.lf 0x1230122000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2940293029202910000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x16101ee01ed00000000) (.lf 0))) (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0)) (.nd (.lf 0x1a30101010000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3840377012c00000000)) (.nd (.lf 0x22b0250024f024e0000) (.lf 0))) (.nd (.nd (.lf 0x1d001c004a01a201a1) (.lf 0)) (.nd (.lf 0x9d009c01d301c20000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 857)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1780177017600000000)) (.nd (.lf 0x14100d5000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0x239014e014d00000000)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0x540053005201c101c0) (.lf 0x3ef03ee03ed00000000)) (.nd (.lf 787) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1c901c801dc01db01c5) (.lf 0))) (.nd (.nd (.lf 0x14100d5000000000000) (.lf 0x3b703b6000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x620061000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x11a01190118011700a0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x3710063000000000000)) (.nd (.lf 0x720071007000f800f7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3aa03a9)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0x2140213000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xcb01d801d701d60000) (.lf 0x1230122000000000000)) (.nd (.lf 0x17801770176029c01c2) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1c901c801ea01e901c5) (.lf 0))) (.nd (.nd (.lf 0x1d012b012a01290128) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x870086008500230000) (.lf 0x37f037e037d037c0097)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x190007c000000000000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x35701c2)) (.nd (.lf 0x620061000000000000) (.lf 0x239014c000000000000))) (.nd (.nd (.lf 0) (.lf 0x2d202d1000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xf600f500f400f300f2) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1be01bd01bc00c300c2) (.lf 0x3eb03ea000000000000)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x350034003300320031) (.lf 0x12e01bb034f00000000)) (.nd (.lf 0x1a801a701b901b80137) (.lf 0))) (.nd (.nd (.lf 0x1270145014401430000) (.lf 0x1020101010000000000)) (.nd (.lf 0x30002f002e023d023c) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2160215000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x36c036b036a0369009e)) (.nd (.lf 0x11401130112011100c7) (.lf 0))) (.nd (.nd (.lf 0x17c017b017a01790000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x11000210020001f001e) (.lf 0)) (.nd (.lf 0x195010e010d00000000) (.lf 0))) (.nd (.nd (.lf 0x11401130112011100c7) (.lf 0x40602d1000000000000)) (.nd (.lf 0x2990298029702960000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0xa00090000) (.lf 834)) (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0))) (.nd (.nd (.lf 0x2200210020001f001e) (.lf 0)) (.nd (.lf 0x2ad02ac02ab00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x30002f025702560255) (.lf 0))) (.nd (.nd (.lf 0x1020101010000000000) (.lf 985)) (.nd (.lf 0xeb01f501f400000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5c005b005a00590000) (.lf 0xf6022300fd00fc0000)) (.nd (.lf 0x22b022a022900000000) (.lf 0))) (.nd (.nd (.lf 0xc600c500c400c300c2) (.lf 0x2160215000000000000)) (.nd (.lf 0xff00fe016600000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1070106010500880000) (.lf 0)) (.nd (.lf 0x620061000000000000) (.lf 0))) (.nd (.nd (.lf 0x1c901c801c701c601c5) (.lf 0)) (.nd (.lf 0x2990319020c00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0x2201540153015200f2) (.lf 0)) (.nd (.lf 0x1ae01ad000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xe300e200e100e00000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc601b101b000000000) (.lf 0)) (.nd (.lf 0x3050304030300f300f2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1b7023b023a002d017d) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2dc02db02da00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1c901c801dc01db01c5) (.lf 0)) (.nd (.lf 0x92032d032c032b0000) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0x4140413000000000000))) (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0x17801770176029c01c2) (.lf 0)))) (.nd (.nd (.nd (.lf 0x960095009400930000) (.lf 0x2310230020202010000)) (.nd (.lf 0x9d009c01d301c20000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2b3023f02e202e1023c) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x26021c021b00000000) (.lf 0x1d001c001b001a0019))) (.nd (.nd (.lf 0) (.lf 0xf100f000ef00000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1e801e7)) (.nd (.lf 0x2140213000000000000) (.lf 0))) (.nd (.nd (.lf 0x92009101ba008f0000) (.lf 0)) (.nd (.lf 0x1d001c001b001a0019) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x2200210020001f001e) (.lf 0x34e034d034c00000000)) (.nd (.lf 511) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x178017700bf01c300e4)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x7200710070006f006e) (.lf 0x3950394039300000000)) (.nd (.lf 0xc100e701c401c301c2) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3b501c20000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x6d006c006b00000000) (.lf 857)) (.nd (.lf 0x220228023302320000) (.lf 0))) (.nd (.nd (.lf 0x178017700bf00be0000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10f010e010d010c010b) (.lf 0)) (.nd (.lf 0xe301f001ef00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x195010e010d01210120)) (.nd (.lf 0xeb00ea00e900e800aa) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x920091025400360000) (.lf 0))) (.nd (.nd (.lf 0x1020101010000000000) (.lf 0x330032f01d701d60000)) (.nd (.lf 0x2720271027000550000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x600060000000000000) (.lf 0x30034a034901d60000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1a30101010000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x161035a000000000000)) (.nd (.lf 0x11a01190118027d012f) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x20e020d020c00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1e301e201f400000000)) (.nd (.lf 0x5c025802bf00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xd600d5000000000000) (.lf 0x10a0109010800000000)) (.nd (.lf 0x2b002a00290266023c) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xf100f000ef00000000) (.lf 0))) (.nd (.nd (.lf 0x9d009c018b018a0000) (.lf 0x3cb035c000000000000)) (.nd (.lf 0x4402d9026400000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0x16501a501a400000000) (.lf 0))) (.nd (.nd (.lf 0x1d001c004a01a20128) (.lf 0x40d040c040b00000000)) (.nd (.lf 0xeb01f5029b029a0000) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x341034002cd00000000)) (.nd (.lf 0xe300e200e100e00000) (.lf 0))) (.nd (.nd (.lf 0x12e012d012c00000000) (.lf 0x4f02b902b801730000)) (.nd (.lf 0x960156000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x8e008d004200410000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1a801a7022401a60137) (.lf 0))) (.nd (.nd (.lf 0xda00d900fb00fa00f9) (.lf 0x31f03be026001c1025f)) (.nd (.lf 0x10a0109010800000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x2140213000000000000)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0x18f018e01bf018c0000) (.lf 0x161035a000000000000)) (.nd (.lf 0x29402ce02cd00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x260025002400230000) (.lf 0x2bb02ba009b009a0099)) (.nd (.lf 0x2060205020402030000) (.lf 0))) (.nd (.nd (.lf 0x148000000000000) (.lf 0)) (.nd (.lf 0x2be02bd02bc00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xb8011d01e002610000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 761) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x770077000000000000) (.lf 843)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1650164016301620097) (.lf 0x5c0258000000000000)) (.nd (.lf 0x1780177017600000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0)) (.nd (.lf 0xee00ed00ec00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x40a0409040804070000)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x10000000000000) (.lf 834)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xd400d300d200d100d0) (.lf 0x239014c000000000000)) (.nd (.lf 0x1d001c001b02b101a1) (.lf 0)))) (.nd (.nd (.nd (.lf 0x540053005200ba00b9) (.lf 0x2140213000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x3640363036200000000)) (.nd (.lf 0x5f022d022c00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3c303c203c100000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0x12e01bb000000000000)) (.nd (.lf 0x640063000000000000) (.lf 0))) (.nd (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0x3f403fa020c00000000)) (.nd (.lf 784) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 856)) (.nd (.lf 0x214021a021902110000) (.lf 0))) (.nd (.nd (.lf 0x960156015500000000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x9d009c026b01c20000) (.lf 0))) (.nd (.nd (.lf 0xcf00ce01a901a20128) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0xc60375037400000000)) (.nd (.lf 0x2b023f023e023d023c) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3cf03ce000000000000)) (.nd (.lf 0x14200d5000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6d006c006b00000000) (.lf 0xf100f000ef00000000)) (.nd (.lf 0x6d006c006b00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x2fb0412000000000000)) (.nd (.lf 0x1fe01fd01fc03310000) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0x341034002cd00000000))) (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3780377012c00000000)) (.nd (.lf 0xc10197024300be0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1d001c001b02e002df) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x8e008d004200410000) (.lf 0x1c902c4000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xee00ed00ec00000000) (.lf 0x39f039e039d039c039b)) (.nd (.lf 0x2720271027000550000) (.lf 0))) (.nd (.nd (.lf 0x1a801a701b901b80137) (.lf 0x3e603e5017300000000)) (.nd (.lf 0x231023001ef00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 843)) (.nd (.lf 0x1fb016e016d016c0097) (.lf 0))) (.nd (.nd (.lf 0x14200d5000000000000) (.lf 0)) (.nd (.lf 0x2b60000000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xc600c500c400c300c2) (.lf 0x231038e000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xe300e200e100e00000) (.lf 0)) (.nd (.lf 0x2f702f6) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x16101ee036603650000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xf100f000ef00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1230122000001210120)) (.nd (.lf 0x1d001c001b001a0019) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x40003ff03fe03fd0000)) (.nd (.lf 0x31f031e031d031c00a0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x12e012d012c00000000)) (.nd (.lf 0x165016401f101620097) (.lf 0))) (.nd (.nd (.lf 0x7200710070006f006e) (.lf 0x3ae03ab000000000000)) (.nd (.lf 0x1d012b012a00490000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4f004e004d004c004b) (.lf 0x13b0387038601cf0000)) (.nd (.lf 0x220021025302520251) (.lf 0))) (.nd (.nd (.lf 0x1a30101010000000000) (.lf 814)) (.nd (.lf 0x2140213000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x11a01190118011700a0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x5f014c000000000000)) (.nd (.lf 0x279027800000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xee00ed00ec00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x5f014c000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xd400d300d200d100d0) (.lf 0x2140213000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0)) (.nd (.lf 0x620061000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x7d007c000000000000) (.lf 0x37302b0037200000000)) (.nd (.lf 0x5c0238014d00000000) (.lf 0))) (.nd (.nd (.lf 0x9d009c018900000000) (.lf 970)) (.nd (.lf 0x2d80000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1fb01a501a400000000)) (.nd (.lf 0xc100c000bf00be0000) (.lf 0))) (.nd (.nd (.lf 0x2b002a002900280027) (.lf 0)) (.nd (.lf 0x540186032903280327) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x9d009c033f033e0099)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x14100d5000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xa900a800a700a600a5) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x10f010e010d00000000) (.lf 0x1fb01a501a400000000)) (.nd (.lf 0x690068006700660065) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x35701c2)) (.nd (.lf 0x22202210220021f017d) (.lf 0))) (.nd (.nd (.lf 0x1330159015800000000) (.lf 0x3bc03bb000000000000)) (.nd (.lf 0x161016002c8015e0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1d012b03a200000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x17c00b700b600b500b4) (.lf 0x36f036e000000000000)) (.nd (.lf 0x2be030d030c00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x390038003700360000) (.lf 0)) (.nd (.lf 0xe301f0020202010000) (.lf 0))) (.nd (.nd (.lf 0x870147014600000000) (.lf 0x3b402d1000000000000)) (.nd (.lf 0x4f02b902b801730000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xcb00ca00c900c800c7) (.lf 0x6d006c006b00000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xf100f000ef00000000) (.lf 988)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x37000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x18201810180017f012f) (.lf 0x32303c4015800000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x11401130112011100c7) (.lf 0)) (.nd (.lf 0xeb028a028900000000) (.lf 0))) (.nd (.nd (.lf 0x11401130112011100c7) (.lf 0x190007c000000000000)) (.nd (.lf 0xe301f0020202010000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0xd000c0000) (.lf 834)) (.nd (.lf 0xa901f801f701f60097) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x27202b002af02ae0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x960389000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x3610360000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1650164016301620097) (.lf 0x10a0109010800000000)) (.nd (.lf 0x23702cf02c000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x2000000000000000000)) (.nd (.lf 0x110003f0281028000f2) (.lf 0))) (.nd (.nd (.lf 0x1d001c001b001a00cc) (.lf 0)) (.nd (.lf 784) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x580057005600550000) (.lf 0)) (.nd (.lf 0x216020d020c00000000) (.lf 0))) (.nd (.nd (.lf 0xa400a300a200a100a0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1610160015f015e0000)) (.nd (.lf 0x1040103006700660269) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x231038e000000000000)) (.nd (.lf 0x1e301e201f400000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x8e008d0042008c0000) (.lf 0x1e801e7)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x190007c000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x16501a501a400000000)) (.nd (.lf 0xe301f0020202010000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x330032f01d701d60000) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x33c033b033a03390000)) (.nd (.lf 0x10f010e010d01e801e7) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x36f036e036d018a0000)) (.nd (.lf 0x15d029f029e029d0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x9d009c009b009a0099) (.lf 0)) (.nd (.lf 0x10a0109010800000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1e301e201e1018c0000)) (.nd (.lf 0x2e902e802e702e602e5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x4f004e004d004c004b) (.lf 0)) (.nd (.lf 0x216020d020c00000000) (.lf 0x2140213000000000000))) (.nd (.nd (.lf 0x9d009c0157009a0099) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xf100f000ef00000000) (.lf 0)) (.nd (.lf 0x1c901c801dc02740000) (.lf 0))) (.nd (.nd (.lf 0x12e01bb000000000000) (.lf 0x3e903e803e700000000)) (.nd (.lf 0x2d80000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x2b002a002900280027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 814)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0x3960000000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x4401aa000000000000) (.lf 0)) (.nd (.lf 0x2160215000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x12e012d012c00000000) (.lf 0)) (.nd (.lf 0x190007c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1a801d101d001cf0000) (.lf 0x4050404008000000000)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x60005) (.lf 0x1780177017600000000)) (.nd (.lf 0xeb01f501f400000000) (.lf 0))) (.nd (.nd (.lf 0x13b013a013901380137) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x214021a021902110000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3c603c5000000000000)) (.nd (.lf 0x1c901c801ea00000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x35f035e000000000000)) (.nd (.lf 0xdf00de01ac00dc00d0) (.lf 0))) (.nd (.nd (.lf 0x1650164016301620097) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x9d009c009b009a0099) (.lf 0x3960000000000000000)) (.nd (.lf 0xc601b1027f00000000) (.lf 0))) (.nd (.nd (.lf 0xcb00ca00c900c800c7) (.lf 0x3f50215000000000000)) (.nd (.lf 0x16501a502f400d70000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x35701c2)) (.nd (.lf 0x2140213021202110000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3b903b8016600000000)) (.nd (.lf 0x8b02c102c000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x3e003df000000000000)) (.nd (.lf 0x239014c000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x840083000000000000) (.lf 0)) (.nd (.lf 0x239014c000000000000) (.lf 0))) (.nd (.nd (.lf 0x18f018e018d018c0000) (.lf 0x3710063000000000000)) (.nd (.lf 0x10a0109010800000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x11f011e009b009a0099) (.lf 0x2140213000000000000)) (.nd (.lf 0x30002f002e0290028f) (.lf 0))) (.nd (.nd (.lf 0x9d009c018900000000) (.lf 0x40f040e000000000000)) (.nd (.lf 0x44032a000000000000) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xc601b101ec01eb00c2) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x2160215000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x383036e000000000000)) (.nd (.lf 0x24d024c024b024a0249) (.lf 0))) (.nd (.nd (.lf 0xb8017b017a01790000) (.lf 0)) (.nd (.lf 0x2ad02ed02ec02eb0000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1610160015f015e0000) (.lf 0x190007c000000000000)) (.nd (.lf 0x195010e010d00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xf600f500f400f300f2) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x11f011e009b009a0099) (.lf 0x3ec03ec02bf00000000)) (.nd (.lf 0x1ae0312031100000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x40003f003e00000000) (.lf 0x3560355035403530173)) (.nd (.lf 519) (.lf 0))) (.nd (.nd (.lf 0x480047004600450000) (.lf 0x36f036e000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x8e01ce026400000000) (.lf 0))) (.nd (.nd (.lf 0xeb00ea00e900e800aa) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0x540186018501840183) (.lf 0x3aa03a9)) (.nd (.lf 0xb8011d029e02d40000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x130012000000000000) (.lf 0)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0))) (.nd (.nd (.lf 0x140013f013e013d00f2) (.lf 0x5c025802bf00000000)) (.nd (.lf 0x3902b502b400360000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x38b038a017600000000)) (.nd (.lf 0x1ae01ad000000000000) (.lf 0))) (.nd (.nd (.lf 0x16501a501a400000000) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1c901c801ea00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x32303c4015800000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1230122000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x3fc03fb000000000000)) (.nd (.lf 0xc100c000bf00be0000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 857)) (.nd (.lf 0x2140213000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3bc03bb000000000000)) (.nd (.lf 0x1c902c4000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x14100d5000000000000)) (.nd (.lf 0x12e026d026c00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x9200910090008f0000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc101970196018c0000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1270126012500a100a0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x3320000) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 2) (.lf 0x338033702eb00000000)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0xeb01f5029b029a0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3780377012c00000000)) (.nd (.lf 0xcf00ce00cd001a00cc) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3d3020d03d202f10000)) (.nd (.lf 0x1be02de02dd01eb00c2) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 857)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xee00ed00ec00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xee00ed00ec00000000) (.lf 0x3960000000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xcf00ce00cd02b10306) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x180000000000000000) (.lf 843)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x14100d5000000000000) (.lf 0)) (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x25b0000) (.lf 0))) (.nd (.nd (.lf 0xe300e200e100e00000) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x6a000000000000) (.lf 0x5f0199019800000000)) (.nd (.lf 0x1230122000001210120) (.lf 0))) (.nd (.nd (.lf 0x4f0175017401730000) (.lf 0x3c603c5000000000000)) (.nd (.lf 0x5f014c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1230122000000000000)) (.nd (.lf 0x2820000000000000000) (.lf 0))) (.nd (.nd (.lf 0x8e01ce01cd01cc0000) (.lf 0x1e303ba000000000000)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 3) (.lf 834)) (.nd (.lf 0xe301f001ef00000000) (.lf 0))) (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0)) (.nd (.lf 0x13c02a802a700000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4f00ae004d004c004b) (.lf 0x8e0385000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1d001c004a01a201a1) (.lf 0)) (.nd (.lf 0xf600f502f202f10000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5f005b005a00590000) (.lf 0)) (.nd (.lf 0x1100228022702260225) (.lf 0))) (.nd (.nd (.lf 0x1650164016301620097) (.lf 0x7203c003bf02910000)) (.nd (.lf 0x10702ca02c9029a0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1020101010000000000) (.lf 0x3a603a501a400000000)) (.nd (.lf 0x4f020b020a0209004b) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3f00000000000000000)) (.nd (.lf 0x3180317031603150314) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x480047004600450000) (.lf 0)) (.nd (.lf 0x4f020b020a0209004b) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x16501a501a400000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x620061000000000000) (.lf 0x2140213000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x24d024c030002ff0137) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x7b007a000000000000) (.lf 0)) (.nd (.lf 0xee00ed00ec00000000) (.lf 0))) (.nd (.nd (.lf 0xf100f000ef00000000) (.lf 0x3c903c8000000000000)) (.nd (.lf 0x2d80000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x116000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x2b002a002900280027) (.lf 0)) (.nd (.lf 0x2000000000000000000) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x48033d008000000000)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0))) (.nd (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0)) (.nd (.lf 0x8e01ce01cd01cc0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xa400a300a200a100a0) (.lf 0x2b038001d701d60000)) (.nd (.lf 0x195010e010d00000000) (.lf 0))) (.nd (.nd (.lf 0x690068006700660065) (.lf 0)) (.nd (.lf 0x12e01bb000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5e005d000000000000) (.lf 0x35701c2)) (.nd (.lf 0x18f021e00e600e501c2) (.lf 0))) (.nd (.nd (.lf 0x3d00ad00ac00ab00aa) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x720071007000f800f7) (.lf 0)) (.nd (.lf 0x165016e027700d70000) (.lf 0))) (.nd (.nd (.lf 0x1be01bd01bc00c300c2) (.lf 0x36f036e000000000000)) (.nd (.lf 0x206030b030a03090000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x2200210020001f001e) (.lf 0x351035002fc00000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0)) (.nd (.lf 0xcf020802b700000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xcb00ca00c900c800c7) (.lf 0x1780177017600000000)) (.nd (.lf 0x540053026001c1025f) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x4f02f8020a0209004b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x74007300000000) (.lf 0x36f036e036d018a0000)) (.nd (.lf 0x11401130112011100c7) (.lf 0))) (.nd (.nd (.lf 0x2b002a0029017e017d) (.lf 0)) (.nd (.lf 0xdf00de025e02d30249) (.lf 0)))) (.nd (.nd (.nd (.lf 0xf600f500f400f300f2) (.lf 0)) (.nd (.lf 0x1ae0288028700000000) (.lf 0))) (.nd (.nd (.lf 0x11401130112011100c7) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0xb000000000000) (.lf 834)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xc100e701c401c301c2) (.lf 0)))) (.nd (.nd (.nd (.lf 0xb300b2000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3db03da000000000000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc600c500c400c300c2) (.lf 0x1e303ba000000000000)) (.nd (.lf 0x29402ce02cd00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x350034003300320031) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x127012601cb01ca0000) (.lf 0x3f60000000000000000)) (.nd (.lf 784) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x540053005200510050) (.lf 0x35701c2)) (.nd (.lf 0x4f0218021701730000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1e303ba000000000000)) (.nd (.lf 0x12e02c302c200000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xe300e200e100e00000) (.lf 0x1610160015f015e0000)) (.nd (.lf 0x2601e601e501e40000) (.lf 0))) (.nd (.nd (.lf 0x1b301b2000000000000) (.lf 0)) (.nd (.lf 0x640063000000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x8b008a008900880000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xda0194019301920191) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1240000) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0x5400570242015b015a) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1c902c4000000000000)) (.nd (.lf 814) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2601e601e501e40000) (.lf 0))) (.nd (.nd (.lf 0xa900a800a700a600a5) (.lf 0x3ad0122000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4f004e004d004c004b) (.lf 0)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0x5f0199019800000000) (.lf 0x3d401b2000000000000)) (.nd (.lf 0xa900a802e402e301c5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x8e021d004200410000) (.lf 0))) (.nd (.nd (.lf 0x540053005200510050) (.lf 0x3bd0381000000000000)) (.nd (.lf 0x6d006c006b00000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xf100f000ef00000000) (.lf 0x3a102b903a000000000)) (.nd (.lf 0x8e01ce027302010000) (.lf 0))) (.nd (.nd (.lf 0x1020101010000000000) (.lf 0x3e903e803e700000000)) (.nd (.lf 0x5c0285028402830000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x260025002400230000) (.lf 0x214021a021902110000)) (.nd (.lf 0xf600fe00fd00fc0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x16101ee01ed00000000)) (.nd (.lf 0x190007c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1d001c001b001a0019) (.lf 0x3960000000000000000)) (.nd (.lf 0x9d009c025c00000000) (.lf 0))) (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0)) (.nd (.lf 0x2f702f6) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x3680367017600000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x4f02b903a000000000)) (.nd (.lf 0x2d202d1000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x640063000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x4030402040100000000)) (.nd (.lf 0x3230322032103200000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 4) (.lf 837)) (.nd (.lf 0x11a01f301f2011b0000) (.lf 0))) (.nd (.nd (.lf 0x1360135013400360000) (.lf 0x231038e000000000000)) (.nd (.lf 0x2aa02a9000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xb000b000af00000000) (.lf 0x214021a021902110000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0x3d703d6000000000000)) (.nd (.lf 0x16502f502f401620097) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x2b002a002900280027) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x16b016a016900000000) (.lf 0x1e303ba000000000000)) (.nd (.lf 0x115009102cc02cb0000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1040103006700660065) (.lf 0)) (.nd (.lf 0xc601b101da027e0000) (.lf 0))) (.nd (.nd (.lf 0xcb00ca00c900c800c7) (.lf 0x3f403f3000000000000)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x4f004e004d004c004b) (.lf 0x35701c2)) (.nd (.lf 0xeb01f50210020f0000) (.lf 0))) (.nd (.nd (.lf 0x39015100370150014f) (.lf 0)) (.nd (.lf 0x640063000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xda00d900d800d70000) (.lf 0)) (.nd (.lf 0xc600c50267015e0000) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 857)) (.nd (.lf 0xa400a303020301012f) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x820081008000000000) (.lf 0)) (.nd (.lf 0xc10177017600000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x2d202d1000000000000)) (.nd (.lf 0xc100e7024301c301c2) (.lf 0)))) (.nd (.nd (.nd (.lf 0xb8011d011c011b0000) (.lf 0x2140213000000000000)) (.nd (.lf 0x28e0154023400000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x32303c4015800000000)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x16501a501a400000000) (.lf 0))) (.nd (.nd (.lf 0x12e012d012c00000000) (.lf 0)) (.nd (.lf 0x2a402a302a202a10000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1e801e7)) (.nd (.lf 584) (.lf 0))) (.nd (.nd (.lf 0x1a0019f019e019d0000) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x4f004e004d004c004b) (.lf 0x35d035c000000000000)) (.nd (.lf 0x620061000000000000) (.lf 0))) (.nd (.nd (.lf 0x1610160015f015e0000) (.lf 0x3970000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 784) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x260025002400230000) (.lf 850)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x8e008d004200410000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xcf00ce00cd001a00cc) (.lf 0)) (.nd (.lf 0x22002102630262019a) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2fb02fa01ed00000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2370236000000000000) (.lf 0))) (.nd (.nd (.lf 0xd600d5000000000000) (.lf 0x3ae03ab000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x11500910090008f0000) (.lf 0x3aa03a9)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x2b002a002900280027) (.lf 0x32303c4015800000000)) (.nd (.lf 0x3260325032400000000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x110011000000000000) (.lf 0x30034a03490348027e)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3710063000000000000)) (.nd (.lf 0x2b3023f025a02b2012f) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x214021a021902110000)) (.nd (.lf 0xf100f000ef00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x239014c000000000000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x640063000000000000) (.lf 0)) (.nd (.lf 0x22200ca022f022e012f) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1e301e201e1018c0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x31a02db02da00000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x5c005b005a00590000) (.lf 0)) (.nd (.lf 0x214021a021902110000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1d012b03a200000000)) (.nd (.lf 0x2140213000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc10177017600000000) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xc100e700e600e501c2) (.lf 0))) (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0x1780177017600000000)) (.nd (.lf 0xc601b101b000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1780177017600000000)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x165016e02a000000000) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x11f011e018900000000)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0x10a0109010800000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x920091009000980097) (.lf 0xee00ed00ec00000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0xf100f000ef00000000)) (.nd (.lf 0x24d024c02c702c602c5) (.lf 0)))) (.nd (.nd (.nd (.lf 0xee00ed00ec00000000) (.lf 0)) (.nd (.lf 0x165016401f101620097) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x2200210020001f001e) (.lf 843)) (.nd (.lf 0x1fe01fd01fc00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x27202b0037200000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xc600c500c400c300c2) (.lf 0x39203910390038f00b9)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0xcf00ce01a901a20128) (.lf 0x190007c000000000000)) (.nd (.lf 0x2f702f6) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x2160215000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x1780177017600000000) (.lf 0)) (.nd (.lf 0x2b023f025a02b2012f) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10f010e010d010c010b) (.lf 0)) (.nd (.lf 0x5c0285028402830000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0xa90344034300d70000)) (.nd (.lf 0xeb00ea00e900e800aa) (.lf 0))) (.nd (.nd (.lf 0x133013201310130012f) (.lf 0)) (.nd (.lf 0x11f011e018900000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x7200710070006f006e) (.lf 0)) (.nd (.lf 0x1020101010000000000) (.lf 0))) (.nd (.nd (.lf 0x1a30101010000000000) (.lf 814)) (.nd (.lf 0x4402f301ef00000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x640063000000000000) (.lf 0))) (.nd (.nd (.lf 0x1680167016600000000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x161035a000000000000)) (.nd (.lf 0x24d024c027c027b027a) (.lf 0))) (.nd (.nd (.lf 0xc100e701c401c301c2) (.lf 0x3f203f1000000000000)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x1d001c004a00490000) (.lf 0)) (.nd (.lf 0x16501a501a400000000) (.lf 0))) (.nd (.nd (.lf 0x5f014e014d00000000) (.lf 0x1e301e201f400000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xd600d5000000000000) (.lf 0x3970000)) (.nd (.lf 0xa900a8014a026500f9) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x35701c2)) (.nd (.lf 0xc601b101da027e0000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x7f007e000000000000) (.lf 0x1fb01a501a400000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0x3710063000000000000)) (.nd (.lf 0x2d80000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x11a01190118011700a0) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xc601b101da01d90000) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xe300e200e100e00000) (.lf 0))) (.nd (.nd (.lf 0x8e008d0042008c0000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3d00ad00ac00ab00aa) (.lf 0x3820381000000000000)) (.nd (.lf 0x10a0109010800000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x383036e000000000000)) (.nd (.lf 0x178019700e602ea0000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x35b035a000000000000)) (.nd (.lf 0xf6022300fd00fc0000) (.lf 0))) (.nd (.nd (.lf 0x15d0145015c015b015a) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xda00d900fb00fa00f9) (.lf 0x36f036e000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x30f030e000000000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x3d003c003b003a0000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xf600f500f400f300f2) (.lf 0x36f036e03b501c20000)) (.nd (.lf 0x2bb02ba01d301c20000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1c901c801ea00000000)) (.nd (.lf 0x195010e010d00000000) (.lf 0))) (.nd (.nd (.lf 0x1ae01ad000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x760076007500000000) (.lf 0)) (.nd (.lf 0x1100235023400000000) (.lf 0))) (.nd (.nd (.lf 0x690068006700660065) (.lf 0x1020101010000000000)) (.nd (.lf 0x190007c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0)) (.nd (.lf 0xd400d3028d028c028b) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1e303ba000000000000)) (.nd (.lf 0x190007c000000000000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0xf000e000000000000) (.lf 834)) (.nd (.lf 0x190007c000000000000) (.lf 0))) (.nd (.nd (.lf 0x13c0135013400360000) (.lf 0x14200d5000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xb800b700b600b500b4) (.lf 0x1fb01a501a400000000)) (.nd (.lf 0x5f0258000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x11f011e018900000000)) (.nd (.lf 0xf100f000ef00000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x620061000000000000) (.lf 0x195010e010d00000000)) (.nd (.lf 0x2160215000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x10a0109010800000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x239014c000000000000) (.lf 0))) (.nd (.nd (.lf 0x8e008d004200410000) (.lf 0x3f903f803f700000000)) (.nd (.lf 784) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x540053005200510050) (.lf 0)) (.nd (.lf 0x214021a021902110000) (.lf 0))) (.nd (.nd (.lf 0x960156015500000000) (.lf 0)) (.nd (.lf 0xc10177017600000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0xf600f500f4026a0000) (.lf 0))) (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x1c901c801ea00000000) (.lf 0))) (.nd (.nd (.lf 0x195010e010d00000000) (.lf 0x3cd03cc000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x2160215000000000000)) (.nd (.lf 0x1780197029500000000) (.lf 0))) (.nd (.nd (.lf 0x8701de01dd00000000) (.lf 0x2fb0412000000000000)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x12e012d012c00000000) (.lf 0))) (.nd (.nd (.lf 0x540053005200510050) (.lf 0x190007c000000000000)) (.nd (.lf 0x165016e02a000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x2200210020009f009e) (.lf 0x37b037a017603790000)) (.nd (.lf 0x2470246024502440000) (.lf 0))) (.nd (.nd (.lf 0x220021019c019b019a) (.lf 0x3d50375037400000000)) (.nd (.lf 0x1020101010000000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x540053005200510050) (.lf 0x35701c2)) (.nd (.lf 0x216020d020c00000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x2160215000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0x1a30101010000000000)) (.nd (.lf 0x2470276027500000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x7200710308030700f7) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x30002f002e002d002c) (.lf 0x2bb02ba01d301c20000)) (.nd (.lf 0x2000000000000000000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3b303b203b101cf0000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x214021a021902110000)) (.nd (.lf 0xdf00de025e025d0187) (.lf 0))) (.nd (.nd (.lf 0xdf00de01ac01ab00d0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x7200710070006f006e) (.lf 0x35701c2)) (.nd (.lf 0x11401130112011100c7) (.lf 0))) (.nd (.nd (.lf 0x12e012d012c00000000) (.lf 0)) (.nd (.lf 0x9d009c018900000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0)) (.nd (.lf 0x28600000000) (.lf 0))) (.nd (.nd (.lf 0x1d501d401d301d20099) (.lf 0)) (.nd (.lf 0x1780177017600000000) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x80007) (.lf 0x1d012b0347034601a1)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x2200210020001f001e) (.lf 0x3b003af025302520251)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xb10000000000000000) (.lf 0x2370388000000000000)) (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0))) (.nd (.nd (.lf 0) (.lf 984)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x16501a501a400000000) (.lf 0))) (.nd (.nd (.lf 0x1650164016301620097) (.lf 0)) (.nd (.lf 0x2310230020202010000) (.lf 0)))) (.nd (.nd (.nd (.lf 0x9d009c009b009a0099) (.lf 0x3a803a702ab00000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xcf00ce00cd001a00cc) (.lf 0)) (.nd (.lf 0x1c902c4000000000000) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x36f036e000000000000)) (.nd (.lf 0x190007c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xdf00de00dd00dc00db) (.lf 0x1fe01fd01fc03310000)) (.nd (.lf 0x26800000000) (.lf 0))) (.nd (.nd (.lf 0x107010601af00880000) (.lf 0x3e303e203e102830000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x870086008500230000) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x190007c000000000000) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x1230122000001210120) (.lf 0xc10177017600000000)) (.nd (.lf 0x2940293029202910000) (.lf 0))) (.nd (.nd (.lf 0x1c901c801dc01db01c5) (.lf 0x4110410000000000000)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x16101ee01ed00000000) (.lf 0))) (.nd (.nd (.lf 0x960095009400930000) (.lf 0x10a0109010800000000)) (.nd (.lf 0x22200ca02a602a50000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3840377012c00000000)) (.nd (.lf 0xd600d5000000000000) (.lf 0))) (.nd (.nd (.lf 0xf600f500f400f300f2) (.lf 0)) (.nd (.lf 0x54005302f002ef02ee) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 857)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xff00fe00fd00fc0000) (.lf 0x3970000)) (.nd (.lf 0x239014c000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x3a403a301a400000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x11f011e009b009a0099) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x440043004200410000) (.lf 0)) (.nd (.lf 0xcf020801a901290128) (.lf 0))) (.nd (.nd (.lf 0x14b00a8014a014900a5) (.lf 0x231038e000000000000)) (.nd (.lf 0x620061000000000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 857)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xeb00ea00e900e800aa) (.lf 0x3de03dd000000000000)) (.nd (.lf 0x2fe02fd02fc00000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x790079007800000000) (.lf 0x36f036e036d018a0000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0xdf00de00dd01880187) (.lf 0x3c702c4000000000000)) (.nd (.lf 0x22002102d702d602d5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x10a0109010800000000) (.lf 0x1680167016600000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x150014000000000000) (.lf 0)) (.nd (.lf 0xa901fa01f901f60097) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x239014c000000000000)) (.nd (.lf 0x9d009c018900000000) (.lf 0)))) (.nd (.nd (.nd (.lf 0xbd00bc00bb00000000) (.lf 0x38d038c023400000000)) (.nd (.lf 0x2b023f025a0259012f) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x1230122000000000000)) (.nd (.lf 0x16501a501a400000000) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x690068006700660065) (.lf 0)) (.nd (.lf 0x231023001ef00000000) (.lf 0))) (.nd (.nd (.lf 0x165016e016d016c0097) (.lf 0)) (.nd (.lf 0x1c901c802d000d70000) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0x1230122000000000000)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0x3f403f3000000000000)) (.nd (.lf 0xc1019700e602ea031b) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0x214021a021902110000) (.lf 0))) (.nd (.nd (.lf 0x540053005200510050) (.lf 0x190007c000000000000)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0xc100e700e600e500e4) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0x165016e016d016c0097) (.lf 0x3e40000000000000000)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x960095009400930000) (.lf 0x36f036e036d018a0000)) (.nd (.lf 0x540057024202410240) (.lf 0))) (.nd (.nd (.lf 0x165016e016d016c0097) (.lf 0x3d103d0008000000000)) (.nd (.lf 0xf600f500f400f300f2) (.lf 0)))) (.nd (.nd (.nd (.lf 0x690068006700660065) (.lf 0x3ac03ab000000000000)) (.nd (.lf 0x2990298029702960000) (.lf 0))) (.nd (.nd (.lf 0x1c901c801dc01db01c5) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DQ : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0x675066d066306150614060b0486044a044004310419040503dd037200e4009b0087)) (.nd (.lf 0xb800b7) (.lf 0))) (.nd (.nd (.lf 575) (.lf 0)) (.nd (.lf 0x52c0502045f032602ca02c802c602b402b102ad02a70281027b0275026b025d025501e901d801d50175016a012700f100e5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x46000e1) (.lf 0)) (.nd (.lf 0x63304f704dc03bd03ae02d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b0373022801db019e0181010300eb00e700dc00c300bc005900580028) (.lf 0)) (.nd (.lf 0x67a06720671066d0668060904fa04760470045404480443043d042c041603730228021c01ce01c0019e0181014701300129011b010300eb00e700e200db00c200c100bb00ba00b100650064005e0059005800510028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da0289020201fa01f901c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x6590658065706460521051503fb0378036e03680313030402fd02ac) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da0289025c020201fd01fa01f901c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00f800f700d600d400cf00ce00cb00c000aa00a90094008e008c008b008a008400830080007d007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x66d060b04520441043f0430042401b700e400d8009b00490043) (.lf 0)))) (.nd (.nd (.nd (.lf 0x28f028b0240013e010e00ed00ad00a700a4) (.lf 0)) (.nd (.lf 0x40102e3) (.lf 0))) (.nd (.nd (.lf 0x378036e03680313030402fd02ac) (.lf 0)) (.nd (.lf 0x674066d060b048704800452044b0441043f04300424037201b700e400d8009b00490043) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x688066e066a06390633062f06270626056f0567055a051904e604dd049703a7033f033c03390338032202ec02e602e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0)) (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b037302560236022b022801e601db01da01d901cd01cc01c0019e018e01810130011e010300eb00e700dc00c300bc00650059005800290028) (.lf 0))) (.nd (.nd (.lf 1607) (.lf 0)) (.nd (.lf 0x5bf0415) (.lf 0)))) (.nd (.nd (.nd (.lf 0x521051503fb031302ac) (.lf 0)) (.nd (.lf 0x23e01d8) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da025c020201fd01fa01f901c901c301b501520114010b00f800f700d600d400cf00ce00cb00c000aa00a90094008e008c008b008a008400830080007d007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x47200f000e400ae) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 87) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a04f40460030902f502eb02e502d402cd02cc0299027f02720268026602490228021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x4aa04a0025601e601da01d901cd01cc01c101a8019d018e01300051) (.lf 0)) (.nd (.lf 0x66d047b0439011400f800d500ab00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5b5050a04d904cc034f) (.lf 0)) (.nd (.lf 0x66b063a06300625062404ed0481046a0329031d022c01fd) (.lf 0))) (.nd (.nd (.lf 0x66f063e0636061b061a052f04f40460030902f502eb02e5027f027202680266022801e601db01da01cc0142013000e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x1520114010b00840080007c003600350026) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x53b001e) (.lf 0x66d0439011400d500410036)) (.nd (.lf 0x67d067c067b050b050804fd04fb04ef04e704e504d304c904c804bf04b6049f0492047a041403f903d603bc03bb03b603ab035a035702f702e3) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a0289025c020201fa01f901c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x57c056b055d0506042f042503de) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4ea032803260321031903120311030d030b030602d002ca02c802c602bf02be02b602b402b102ad02a802a702a102980281027b0275026b025d0255023e023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff041503ed02f902b202a602730267025e01f500e8) (.lf 0))) (.nd (.nd (.lf 0x10a010600b800b700ae00a8009c0097) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a0593058d0460030902fc02f602d402cd02cc0299027f02720266024902280223021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x6590658065706460521051503fb03f203ec03e203d303d003c903c603be03ba03b30378036e03680313030402fd02ac) (.lf 0)) (.nd (.lf 0x66d05b205ab05a805980507048e044503f303ea03e003d20348033d0331032c02ef02df02d502ce028f028b02620240020901d7017a016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 0x5be05bb050904f304d804d003b003a503a0039903940386037b037a036f0369032b02b5028c0282) (.lf 0)) (.nd (.lf 0x66d055b0555054f0545053d050504d104c70445026201d700ed00a7) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3b703af03850383034d034602e9) (.lf 0)) (.nd (.lf 0x2d002bf02be02b601d8) (.lf 0))) (.nd (.nd (.lf 0x502045f032602810275026b025d025501e901d800f100e5) (.lf 0)) (.nd (.lf 0x66d06080453044704420433042101b40142011200e100d700af) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d066606150614060904fa04540443041a040c03db022801d901c001ad019e018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b9005900580051004d00290028) (.lf 0)) (.nd (.lf 0x66d0439022c01fd00f800f700d50041) (.lf 0))) (.nd (.nd (.lf 0x5bf050e041502b202a60207) (.lf 0)) (.nd (.lf 0x67a066d066606150614060904fa0476045404480443041a040c03db02350228021c01d901c001ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x605060405a705a200e700db009a009800650064) (.lf 0)) (.nd (.lf 0x676066d0608052f0470046c04530447044204370433042103c70228021c01b4019e01490142011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x2730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a0289025c020201fa01c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x61e05aa05a6059f0573052c04b4045f02c702c102b702b402b102ae02a802a502a1027b01d801d50175016a012700e5) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a052f04600299027f0272026602490228021c01f701db019e0149014200f900e600e100dd00af0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x51904dd0497032e032002e102d702c001ee01a400f8) (.lf 0)) (.nd (.lf 0x4940477) (.lf 0)))) (.nd (.nd (.nd (.lf 0x643063c062e062d026f0205020401c601ab019c019b01920186017c017901760173016e016b00f000de00ae00a8) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a0593058d04f4046002d402cd02cc0299027f02720268026602490228021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x66d046a0439022c01fd00f800f700d50041) (.lf 0)) (.nd (.lf 0x5d405d3) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x4b7046b01710019) (.lf 0x52c01d50175012700e5)) (.nd (.lf 0x66d060a04810475046a0451044f0449043e043b042303740277026d024b02340233022402180217021201fd01d001bc0126008b004f004c) (.lf 0))) (.nd (.nd (.lf 0x47200e40049) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c04b4045f01d801d50175016a012700e5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67e05ba04df048a03e603c20237) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624055604390289027c0276026c02570250022a02260213020601ec01e301c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0))) (.nd (.nd (.lf 0x63406210617061605ad0589054e053804db0349034303420340033603350330032f02dc02d802cf02bd02b5028c028201c4018b) (.lf 0)) (.nd (.lf 0x28f028b016b004e) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d0665061506140608052f0470046c044704370435041d041003ce03c701f801b301a0019e014d014901460142013f012a01180111010700e100d700af00a5009f) (.lf 0)) (.nd (.lf 0x2a2029a0292) (.lf 0))) (.nd (.nd (.lf 0x1410132) (.lf 0)) (.nd (.lf 0x318030f030e030803070302030102fb00e8) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5bf0577056e05520551054a05490547053f053304ff041503ed0318030f030e0307030102f902f102b202a602730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x3ed0360035b03580318030f030e0307030102b202a6025e01f5) (.lf 0))) (.nd (.nd (.lf 0x21901cb01c201bb01b70170015501060043) (.lf 0)) (.nd (.lf 1479) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x5bf0547053f0533050e04ff041503ed02f902b202a602730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624055604af04960483043902d10289027c0276026c02570250022a02260213020601fb01ec01e301ca01c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0))) (.nd (.nd (.lf 0x66e04e2) (.lf 0)) (.nd (.lf 0x644063d06320631040203f003e803d903ca03c003b203a80310030f02b202ab02a60287020701f5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6790641063304e804cd04bb048f02880246022e0219020e01fc01cb01c201bb0194018c01830180017801700165015d01560155013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)) (.nd (.lf 0x66d044102880246021e01cb01c201bb01b7019901800178015d010600f000df00c700bf00b500ae00860056005200500043) (.lf 0))) (.nd (.nd (.lf 0x66d066306150614060b0500044004310419040503dd020001ea01e101b601b001a501a30180017e0178013b0135010600f000e400de00da00cd00c600be009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e03a6039e01580117010f00b6007f007e007a007900470044003b003900340033003200310030002e002b0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d060b04520441043f04300424021e0219020001eb01e001d401d101cb01c201bf01bb01b701af01a201990188018001780170015d0155010600f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0)) (.nd (.lf 0x2d302c902c2) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da0289020201fa01c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0)) (.nd (.lf 0x66d0661062a0615061404450434041c040303d103a3039d02400229021d020b01d601c8018a017d016b0160015e01570153014a0148013e0136012f012c012801160110010d010c010400ec00e300cc00ac00a600a300a2004e004b002d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x68506840683067e056605570541053a0539052a0510048a03e603c2) (.lf 0)) (.nd (.lf 0x66d060b050104520441043f04300424021e0219020001eb01e001d401d101cb01c201bf01bb01b701af01a201990188018001780170015d0155010600f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0))) (.nd (.nd (.lf 0x59d059605910577056e0547053f053304ec04bd04a504a3049c049b048c048b0318030f030e030803070302030102fb02f902f102730267) (.lf 0)) (.nd (.lf 0x6720671066d0668060904540443043d042c041603730228021c019e01810147010300e700db00c200bb00b100650064005e00590058) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 35) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c04220305030002790278026e0260021e02000178010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0))) (.nd (.nd (.lf 0x63e0636061b061a04f40460030902fc02f602f502eb02e502d402cc0299027f0272026802660228022301f701e601db01da01cc019e0149013000e100dd003e003d) (.lf 0)) (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a025c020201fa01f901c901c301b501520114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3a2038a0389037e032b02c502b5028c0282) (.lf 0)) (.nd (.lf 0x66d04390289022a0213020601ec01e301c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0))) (.nd (.nd (.lf 0x28a0127) (.lf 0)) (.nd (.lf 0x1db018100e700650028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d066506150614060804f5046c044704370435041d041003ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a00198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x66d04c30480044101b7009b00490043) (.lf 0))) (.nd (.nd (.lf 0x4540181) (.lf 0)) (.nd (.lf 0x63f063806230622057f056204d20438042a041f) (.lf 0)))) (.nd (.nd (.nd (.lf 0x49d02d002bf02be02b601d8016a) (.lf 0)) (.nd (.lf 0x379032b02b5) (.lf 0))) (.nd (.nd (.lf 0x67a06720671066d0668060904fa0476045404480443043d042c041603730228021c01ce01c0019e0181014701300129011b010300eb00e700e200db00c200c100bb00ba00b100650064005e0059005800510028) (.lf 0)) (.nd (.lf 0x56b055d050603de) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x6790641063304e802880246022e0219020e01fc01cb01c201bb01940180017801700165015d01560155013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)) (.nd (.lf 0x66d04c3048004410288024601cb01c201bb01b70180015d0106009b00490043) (.lf 0))) (.nd (.nd (.lf 0x5ad03a0039903940386037b037a036f036902dc02d802b5028c028201c4018b) (.lf 0)) (.nd (.lf 0x6790678067706690664063306200613061206110180016d01640154011c010a010600b800b700ae00a8009c0097008d008500820081007800540047002c0027) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0665061506140608052f04f50470046c044704370435041d041003ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a0019e0198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x63506190618060b0472028500f000e400ae009b0049) (.lf 0))) (.nd (.nd (.lf 0x5ad03a0039903940386037b037a036f036902dc02d802b5028c0282) (.lf 0)) (.nd (.lf 0x4af0496048301fb01ca) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5c905c40096) (.lf 0)) (.nd (.lf 875) (.lf 0))) (.nd (.nd (.lf 0x240020b018a017d01530148013e012c010d00ec00e300cc00ac00a600a300a2) (.lf 0)) (.nd (.lf 0x4d4018d011d0115) (.lf 0)))) (.nd (.nd (.nd (.lf 0x63406210617061605ad054e053802cf02bd02b5028201c4018b) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c04220305030002790278021e0178010a010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0))) (.nd (.nd (.lf 0x6790641063304e804cd04bb048f02880246022e020e01fc01cb01c201bb0194018c0183018001780165015d013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)) (.nd (.lf 0x66d060b04520441043f0430042400490043) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x3e5028e028401f60017) (.lf 0x66d060804530447044204330421014200e100d700af)) (.nd (.lf 0x63e0636061b061a052f0460029901f701db019e0149014200e100dd00af0065) (.lf 0))) (.nd (.nd (.lf 0x675066d066306150614060b0486044a044004310419040503dd0248021e020001ea01e101b601b001a501a30180017e0178016c015f013b0135010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x66d04af04960483043901fb01ca011400d500ab00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 0x679067806770669066406330620061306120611016d0164011c0085008200810078005400470027) (.lf 0)) (.nd (.lf 0x28a01d8016a0127) (.lf 0))) (.nd (.nd (.lf 0x5200514040203f003d803cc03ca03c303c00310030f0287020701f5) (.lf 0)) (.nd (.lf 0x4d4018d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d0662061f06150614047b046e046a04390436042b041b040f03da037401fd01f900f800f700d400cb00c00094008e008b007d0040003a003800250023) (.lf 0)) (.nd (.lf 0x67e03e60237) (.lf 0))) (.nd (.nd (.lf 0x66f063e0636061b061a052f04f40460030902f502eb02e50299027f02720268026602490228021c01f701e601db01da01cc019e01490142013000f900e600e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x679063304cd04bb048f0288024601cb01c201bb0194018c018301800178015d0131010600f000df00c700bf00ae0086005600520050) (.lf 0)))) (.nd (.nd (.nd (.lf 0x693065e065d065c065b05520551054a0549053703ed0360035b03580318030f030e0307030102b202a602730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x1b70043) (.lf 0))) (.nd (.nd (.lf 0x387037c02f702e302410221020801f4013e) (.lf 0)) (.nd (.lf 0x6720671066d0668060904540443043d042c0416019e01810147010300510028) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x68206790673066d066c065a0651064d064c063306150614052e04cd03e103df03d403cf039c03980395038e0388037d0375033703330332032d027d026f025f022e020401c201860179015d00f000df00ae0086007f002b) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f05730502045f032602ca02c802c602b402b102ad02a70281027b0275026b025d025501e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 254) (.lf 0)) (.nd (.lf 0x66f05b904e10331) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0665061506140608052f04f50470046c044704370435041d041003ce03c70269025b0253022d0228022302220214020c01f801b301a0019e014d014901460142013f0130012a01180111010700e100dd00d700d300c400bd00af00a5009f003e003d) (.lf 0)) (.nd (.lf 0x67906780677066906640633062006130612061104ce04cd04c204ba0193018c018201800178016d01640122011c010a010600f000de00c600be00b800b700ae00a8009c0097008d00850082008100780054005200500047002c0027) (.lf 0))) (.nd (.nd (.lf 574) (.lf 0)) (.nd (.lf 0x66d066306150614060b044004310419040503dd03a6039e023c020301b601a50190018c01820180016d01670159013b0135012e011c010600b800b70085008200810078005400470042003f002c0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x21f01b301a101a00198014d0111010700f400ef00c90060005f) (.lf 0)) (.nd (.lf 0x66e063302c000f8) (.lf 0))) (.nd (.nd (.lf 0x23d01cb01c201bb01b7018c0183017001680165015d015a0156015501060043) (.lf 0)) (.nd (.lf 0x67a066d066706150614060a04a4049a048104750469044f0449043b0412040603dc03c503b8037401fd01f901d001bc01aa01740126008b00680067) (.lf 0)))) (.nd (.nd (.nd (.lf 0x458042903e403b4033e) (.lf 0)) (.nd (.lf 0x64f0640049d02d002c702bf02be02b602b402b102ad02a802a702a502a1029f0298027b023a01d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x23a01d8016a00f1) (.lf 0)) (.nd (.lf 0x5c305c2) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 33) (.lf 0x606020901b2017f016b00ca00c5)) (.nd (.lf 0x53402790274024c014c01450120010600b800b70042) (.lf 0))) (.nd (.nd (.lf 0x67a066d06660615061406090476045404480443041a040c03db037302350228021c01d901ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00e700db00c200bb00b100650064005e005900580051004d00290028) (.lf 0)) (.nd (.lf 0x68c0364032a) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66f05b905b305ac05a9059904e104950461033102f702e3) (.lf 0)) (.nd (.lf 0x675066d066306150614060b0486044a044004310419040503dd0372020001b601a5017e010600e400da00cd009b008700490042003f003c0037002a) (.lf 0))) (.nd (.nd (.lf 0x679063304cd04bb048f021901cb01c201bb018c018301700155010600ae0056) (.lf 0)) (.nd (.lf 0x66d0441021e01c201b70199017800f000df00c700bf00b500ae00860056005200500043) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d066506150614060804f5046c044704370435041d041003fa03ef03ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a00198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x4ea032803260321031903120311030d030b030602ca02c802c602b402b102ad02a70281027b0275026b025d0255023e023a01d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x66d055604af04960483043902d1027c0276026c02570250022601fb01e301ca01c501b801a601a401970169015c0143011400d500ab008b00410036) (.lf 0)) (.nd (.lf 0x60b04bc04880472045e0450043c0422037203050300027801e801df010600f000e400b800b700ae00a8009c009b00970049) (.lf 0)))) (.nd (.nd (.nd (.lf 0x675066d066306150614060b05000486044a044004310419040503dd03720248021e020001ea01e101b601b001a501a30180017e0178016c015f013b0135010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 647) (.lf 0))) (.nd (.nd (.lf 0x4ca04b304a601bd0184014f) (.lf 0)) (.nd (.lf 0x66d0661062a0615061404450434041c040303d10229021d020b01d601c8016b0160015e01570153014a01480136012f012c012801160110010c010400ec00e300cc00a600a2004e004b002d) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x674066d060b048704800452044b0441043f043004240372020001eb01e001d401d101cb01c201bf01bb01b701af01a2018801800170015d0155010600e400d8009b0052005000490043) (.lf 0)) (.nd (.lf 0x49701ee01a4) (.lf 0))) (.nd (.nd (.lf 0x4ea032803260321031903120311030d030b030602ca02c802c602b402b102ad02a70281027b0275026b025d0255023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x5c105b40454040b019e0181010300e70065) (.lf 0)))) (.nd (.nd (.nd (.lf 0x30402fd02ac) (.lf 0)) (.nd (.lf 0x64f0640032803260321031903120311030d030b030602ca02c802c602b402b102ad02a70281027b0275026b025d0255023a01d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x5bf041503ed02b202a600fd00e8) (.lf 0)) (.nd (.lf 0x66d0662061f061506140439042b041b040f03da020201f901c301b501520114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x6f006c006b) (.lf 0)) (.nd (.lf 642) (.lf 0))) (.nd (.nd (.lf 0x63506190618060b04720285027d00f000e400ae009b0049) (.lf 0)) (.nd (.lf 0x20700fd00e8) (.lf 0)))) (.nd (.nd (.nd (.lf 0x55a051904dd0497032202ec02e602e102d7029d0227021b020101ee01ed01a4) (.lf 0)) (.nd (.lf 0x2d002bf02be02b6023e) (.lf 0))) (.nd (.nd (.lf 0x2f702e3) (.lf 0)) (.nd (.lf 0xaa00a9008c008b008a00840083007b00400023) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 28) (.lf 0x66d060a05f904810451044f043e043b042301fd01d001bc0126004f)) (.nd (.lf 0x1ee01a4) (.lf 0))) (.nd (.nd (.lf 0x5a3059d059605920591058c05880577056e0547053f053304ec04bd04a504a3049c049b048c048b0318030f030e030803070302030102fb02f902f102730267) (.lf 0)) (.nd (.lf 0x679066d063304cd027d00ae0086) (.lf 0)))) (.nd (.nd (.nd (.lf 0x63305b5050a04d904cc034f023001a6) (.lf 0)) (.nd (.lf 0x63406210617061605ad058904db0349034303420340033603350330032f02cf02bd028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x3e603c2) (.lf 0)) (.nd (.lf 0x66d04af04960483043901fb01e301ca01c501b801a601a401970169015c0143011400d500ab008b00410036) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x637061e061d061c041e036c0326028a0281027b0275026b025d02550254024e01d801d50175012700f1) (.lf 0)) (.nd (.lf 0x674066d060b0501048704800452044b0441043f043004240372020001eb01e001d401d101cb01c201bf01bb01b701af01a20188018001780170015d0155010600f000e400df00d800c700bf009b0052005000490043) (.lf 0))) (.nd (.nd (.lf 0x66d04c3044101b70043) (.lf 0)) (.nd (.lf 0x4e304700454019e01810103) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66e04e20455041802c0) (.lf 0)) (.nd (.lf 0x4ea0326032103120311030d030b030602ca02c802c602b402b102ad02a70281027b0275026b025d0255023e023a01d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x633034f) (.lf 0)) (.nd (.lf 0x1df0042) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x4200408040703fe03fd03f503f403eb0350034a031e0313030402ac) (.lf 0)) (.nd (.lf 0x28a025d025501d8016a0127) (.lf 0))) (.nd (.nd (.lf 0x692069005cd048a03c20353) (.lf 0)) (.nd (.lf 0x2ca02c802c602b402b102ad02a7027b023e023a01d8016a00f1) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67d067c067b055e055c0546050b050804fd04fb04ef04e704e504d304c904c804bf04b6049f0492047a04640414040103f903d603bc03bb03b603ab0387037c035a035702f702e302410221020801f401bd013e0093) (.lf 0)) (.nd (.lf 0x679066d063302c302b902af0278025900f000ae00a8007f00470034002b0027) (.lf 0))) (.nd (.nd (.lf 0x61e05aa05a6059f0573052c0502045f036c032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0)) (.nd (.lf 0x109010200f600f300d1008b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d060a04810451044f043e043b042301fd01d001bc0126004f) (.lf 0)) (.nd (.lf 0x69203c2) (.lf 0))) (.nd (.nd (.lf 0x3a2038a0389037e02c50282) (.lf 0)) (.nd (.lf 0x66d0662061f061506140439042b041b040f03da03a4039a0289025c020201f901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)))) (.nd (.nd (.nd (.lf 380) (.lf 0)) (.nd (.lf 0x679066d06330395038e0375033703330332032d027d022e01c2015d00f000ae0086007f002b) (.lf 0))) (.nd (.nd (.lf 0x5520551054a054905370360035b03580318030f030e0307030102730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 73) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x66d060a04810475046a0451044f0449043e043b042303740280027e027a0252023301fd01f901d001bc0126008b00680067004f004c) (.lf 0)) (.nd (.lf 0x6810680067f067906780677066d066906640651064b063306150614061306120611052d04de04cd030502f802f302f002c302b902af0278025f02590243021100f000ae00a8007f00470034002b0027) (.lf 0))) (.nd (.nd (.lf 0x4f40460030902f502eb02e5027f027202680266022801e601db01da01cc013000e100dd0065003e003d) (.lf 0)) (.nd (.lf 0x644063d0632063105200514040203f003d803cc03ca03c303c00310030f02b202ab02a6028701f5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x679066d063304ca04b304a601f301bd0184014f0093) (.lf 0)) (.nd (.lf 0x347033a02f402d6) (.lf 0))) (.nd (.nd (.lf 0x688066e066a06390633062f06270626056f0567055a051904e604dd0497033f033c03390338032202ec02e602e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0)) (.nd (.lf 0x4ec04a3030f030e03080307030100e8) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066306150614060b04c30480044004310419040503dd020001e801b601a5017e010600da00cd009b00490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x52304b2) (.lf 0))) (.nd (.nd (.lf 0x63e0636061b061a052f04f40460030902fc02f602f502eb02e502d402cd02cc0299027f027202680266024902280223021c01f701e601db01da01cc019e01490142013000f900e600e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x679066d063301f301bd0093) (.lf 0)))) (.nd (.nd (.nd (.lf 0x63406210617061605ad0589053804db03a0039903940386037b037a036f03690349034303420340033603350330032f02dc02d802cf02bd02b5028c028201c4018b) (.lf 0)) (.nd (.lf 0x5b805b104be04a8049003c503b803b1039f038d038c038b03810380037f01bc01aa008b) (.lf 0))) (.nd (.nd (.lf 0x2b402ad02a802a702a10298027b01d8) (.lf 0)) (.nd (.lf 0x58a0583057f057b05750574056d05650563056204d20438042a041f) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d055b0555054f05450540053d0529051c04d304c904450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb034802ef02df02de02d502ce02bc02bb02b3028f028b0240020901d701bd01a9017a016b013e010e00ed00ad00a700a4004e) (.lf 0)) (.nd (.lf 0x350034a031e03130304) (.lf 0))) (.nd (.nd (.lf 0x66d066306150614060b04ce044004310419040503dd03a6039e021e020301b601a5019001800178016d013b0135012e011c010600f000de00d200c600be00b800b700b400ae00a8008500820081007800540052005000470042003f002c0027) (.lf 0)) (.nd (.lf 0x67906780677066906640633062006130612061104ce019301800178016d01640122011c010600f000de00c600be00b800b700ae00a8009c0097008d00850082008100780054005200500047002c0027) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d060b04520441043f04300424021e01c20199017800f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0)) (.nd (.lf 0x679066d063304cd027d00ae) (.lf 0))) (.nd (.nd (.lf 0x693065e065d065c065b05520551054a0549053703ed0360035b03580318030f030e0307030102b202a602730267025e020701f5) (.lf 0)) (.nd (.lf 0x643063c062e062d020901b201910187017f017a016f016b0163013900ca00c5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 174) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c050204b4045f032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a10281027b0275026b025d025501e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x676066d0665061506140608052f04f50470046c044704370435041d041003fa03ef03ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a0019e0198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x5360526038902c5) (.lf 0)))) (.nd (.nd (.nd (.lf 1271) (.lf 0)) (.nd (.lf 1372) (.lf 0))) (.nd (.nd (.lf 0x52f0460014200e100af) (.lf 0)) (.nd (.lf 0x5ee05eb05ea05e705e505e305e205e105e001a40197) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 538) (.lf 0x5f605f105ef01490112)) (.nd (.lf 0x32e032002c000f8) (.lf 0))) (.nd (.nd (.lf 0x23f021f01f001ef01c701b901b301a101a00198014d0111010700f400ef00c90060005f) (.lf 0)) (.nd (.lf 0x63e0636061b061a04f40460030902fc02f602d402cc0299027f0272026802660228022301f701e601db01da01cc019e0149013000e100dd003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0665061506140608046c044704370435041d041003ce014200e100d7) (.lf 0)) (.nd (.lf 0x354034c034502e8) (.lf 0))) (.nd (.nd (.lf 0x67a066d066606150614060904fa04760470045404480443041a040c03db0373022801d901c001ad019e018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b9005900580051004d00290028) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e050f025f01580117010f00b600a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66e066a0649064806390633062f062706260338032e032002c002a4029e029c029b029702940290022701ee01a4019a00f8) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a04f40460030902fc02f602f502eb02e502d402cd02cc0299027f027202680266024902280223021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x67906780677066d066906640633062c062b0615061406130612061101f901f101e401be01ba01ac01a7019f01620151014b0144013d0138012b0109010200f600f300b300b0008b0084) (.lf 0)) (.nd (.lf 0x63f063806230622058a0583057f057b05750574056d05650563056204d20438042a041f) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5a0051d051104cb04c1) (.lf 0)) (.nd (.lf 0x69005cd048a0353) (.lf 0))) (.nd (.nd (.lf 830) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c0422027900e4009b008700490042) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a0289025c020201fa01f901c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d600d400cf00ce00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x67a066d066606150614060904fa0476045404480443041a040c03db037302350228021c01d901c001ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0))) (.nd (.nd (.lf 0x510028) (.lf 0)) (.nd (.lf 0x6720671066d0668060904540443043d042c041602aa02a3029301d901ce01ad019e0181014701300121011e0103005100290028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66f063e0636061b061a052f04f40460030902fc02f602f502eb02e502d402cc0299027f0272026802660228022301f701e601db01da01cc019e01490142013000e100dd00af003e003d) (.lf 0)) (.nd (.lf 0x49d0328032103190312030d030602d002ca02c802c602bf02be02b602b402b102ad02a7027b023a01d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x66b063a06300625062404ed0481046a0314022c01fd) (.lf 0)) (.nd (.lf 0x481046a044f01fd0126) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1f901f101e401be01ac0109010200f600f300d100b300b0008b) (.lf 0)) (.nd (.lf 0x63304e903960371036703630362035e035d035c0356035503520351034e0325031f031b0315030a02d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 0x3a2038a0389037e02c5) (.lf 0)) (.nd (.lf 0x4ed04c50481) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d046a0439027c0276026c02570250022c01fd01e301970169015c00f800f700d5008b0041) (.lf 0)) (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b037302560236022b022801e601db01da01cc01c0019e01810130010300eb00e700dc00c300bc0065005900580028) (.lf 0))) (.nd (.nd (.lf 0x2ef02df02de02d502ce02bc02bb02b3017a00ed00a7) (.lf 0)) (.nd (.lf 0x48001b7009b00490043) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x5da005b) (.lf 0x60f060d060c060901c10051)) (.nd (.lf 0x4a2048f047d018c) (.lf 0))) (.nd (.nd (.lf 0x60905c105bc05b605b405af05a10454040b037302cd02560228021c01e601db01da01d901cd01cc01a8019e019d018e01810130011e010300f900e700e600dc00c300bc00b200650059005800290028) (.lf 0)) (.nd (.lf 0x66d066b063a06300625062405560439027c0276026c02570250022a02260213020601ec01e301c501b801a601a401970169015c0143011400d500ab008b00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d066306150614060b04ce044004310419040503dd03a6039e0248023c021e0203020001b601a50190018c01820180017e0178016d016c0167015f0159013b0135012e011c010600f000de00da00d200cd00c600be00b800b700b400ae00a8008500820081007800540052005000470042003f003c0037002c002a0027) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573045f01d801d50175016a012700e5) (.lf 0))) (.nd (.nd (.lf 0x536052603890386037a036f036a03690365035902c5) (.lf 0)) (.nd (.lf 0x676066d0665061506140608046c044704370435041d041003fa03ef03ce03c702470228021c01f801b301a101a00198014d014901460142013f012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66f063e0636061b061a0593058d04f40460030902fc02f602f502eb02e502d402cd02cc0299027f027202680266024902280223021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0)) (.nd (.lf 0x67806770669066406530650063306130612061104f703a10396038f035e03560352034e0325031f031b0315030a02d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 0x4f704dc03bd03ae) (.lf 0)) (.nd (.lf 0x506042f0425) (.lf 0)))) (.nd (.nd (.nd (.lf 0x61e05aa05a6059f05730502045f036c032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0)) (.nd (.lf 0x66d0662061f061506140439042b041b040f03da020201c301b501520114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0))) (.nd (.nd (.lf 0x4d604790463033e) (.lf 0)) (.nd (.lf 0x55a032202ec02e6029d0227021b020101ee01ed01a4) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x63406210617061605ad054e053803a0039903970394039003860384037b037a03760370036f036a0369036502dc02d802cf02bd02b5028201c4018b) (.lf 0)) (.nd (.lf 0x4f7023001a6) (.lf 0))) (.nd (.nd (.lf 0x67a06720671066d0668060904760470045404480443043d042c0416037302aa02a3029301d901ce01ad019e0181014701300121011e0103005100290028) (.lf 0)) (.nd (.lf 0x4270409) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6450112) (.lf 0)) (.nd (.lf 0x5bf041503ed02b202a6025e020701f500e8) (.lf 0))) (.nd (.nd (.lf 0x66d044501d7016b00ed00a7004e) (.lf 0)) (.nd (.lf 0x50101eb01e001cb01c201bb01af01a201800178010600f000df00c700bf005200500043) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x675066d066306150614060b04860480044a044004310419040503dd0372020001b601a5017e010600e400da00cd009b008700490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x676066d0665061506140608052f0470046c044704370435041d041003ce03c702470228021c01f801b301a101a0019e0198014d014901460142013f012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a025c020201fd01fa01f901c901c301b501520114010b00f800f700d600d400cf00ce00cb00c000aa00a90094008e008c008b008a008400830080007d007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x46000e100dd0065) (.lf 0)))) (.nd (.nd (.nd (.lf 1270) (.lf 0)) (.nd (.lf 0x55a0497032202ec02e6029d0227021b020101ee01ed01a4) (.lf 0))) (.nd (.nd (.lf 0x4f40460030902f502eb02e5027f027202680266022801e601db01da01cc013000e100dd003e003d) (.lf 0)) (.nd (.lf 0x5d805d605d504c304bc0488013b0135010600490042003f) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x11a00f200e0001a) (.lf 0x67504860480044a00e4009b00870049)) (.nd (.lf 0x63506190618060b0472034403410285027d021e021901cb01c201bb01990178010600f000e400df00c700bf00b500ae009b005200500049) (.lf 0))) (.nd (.nd (.lf 0x60b0472045e0450043c0422020001df01d30196012001080106010100e900e400da00cd009b008700490042) (.lf 0)) (.nd (.lf 0x63e0636061b061a052f046001f7019e0149014200e100dd00af0065) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d05b205ab05a80598055b0555054f05450540053d05290522051c0516050704d304c9048e04450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb0348033d0331032c02ef02df02de02d502ce02bc02bb02b3028f028b0262020901d701bd01a9017a016b00ed00a7004e) (.lf 0)) (.nd (.lf 0x66d065f044503f903f803f603f303ee03ea03e703e003d703d203cb02ef02df02de028f028b020901d7017a016b00ed00a7004e) (.lf 0))) (.nd (.nd (.lf 0x4b504ab045c033e) (.lf 0)) (.nd (.lf 0x66d048e04450262024001d7016b013e010e00ed00ad00a700a4004e) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x60a04c404b004990481046d046a044f024b01fd01d00126004f) (.lf 0)) (.nd (.lf 0x5ad053802dc02d802cf02bd02b5028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x64f0640049d0328032103190312030d030602d002ca02c802c702c602bf02be02b602b402b102ad02a802a702a502a1029f0298027b023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x6720671066d0668060904fa04540443043d042c0416022801ce01c0019e0181014701300129011b010300eb00e700e200db00c200c100bb00ba0059005800510028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67a06720671066d0668060904fa0476045404480443043d042c0416037302aa02a3029302390228021c01d901ce01c001ad01a8019e019d01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0)) (.nd (.lf 0x66d05b205ab05a80598055b0507048e044503f303ea03e003d20348033d0331032c02ef02df02d502ce028f028b02620240020901d701bd017a016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 0x5200514035f03100287020701f5) (.lf 0)) (.nd (.lf 1404) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67a06720671066d0668060904fa04760470045404480443043d042c0416037302aa02a3029302390228021c01d901ce01c001ad01a8019e019d01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0)) (.nd (.lf 0x66d052205160507048e04450414040a040003f903f803f703ee033d033102df0262024001d7016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 0x60a04c404b004990481046d046a044f01fd01d00126) (.lf 0)) (.nd (.lf 0x66d047b046a0439022c01fd00f800d50041) (.lf 0)))) (.nd (.nd (.nd (.lf 0x686055f) (.lf 0)) (.nd (.lf 0x33b03340323031c) (.lf 0))) (.nd (.nd (.lf 0x66d047b043900f800d50041) (.lf 0)) (.nd (.lf 0x597050904d003b003a5037b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x660063) (.lf 0)) (.nd (.lf 0x4f702a00230) (.lf 0))) (.nd (.nd (.lf 0x66d066b063a063006250624055604af049604830439022a02260213020601fb01ec01e301ca01c501b801a601a401970169015c0143011400d500ab008b00410036) (.lf 0)) (.nd (.lf 0x688066e066a06390633062f06270626056f0567055a04e603a7033f033c03390338032202ec02e602cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d065f04450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb02ef02df02de028f028b020901d7017a016b00ed00a7004e) (.lf 0)) (.nd (.lf 0x3e603c20237) (.lf 0))) (.nd (.nd (.lf 472) (.lf 0)) (.nd (.lf 1219) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x66b063a06300625062404ed0481046a04460417040e03e303d503c803bf03b90329031d0314022c01fd008b) (.lf 0)) (.nd (.lf 0x279010a010600b800b700a8009c00970042) (.lf 0))) (.nd (.nd (.lf 0x66d066506150614060804f504470435041d041003ce0269025b0253022d0228022302220214020c01f801b301a0014d01460142013f0130012a01180111010700e100dd00d700d300c400bd00af00a5009f003e003d) (.lf 0)) (.nd (.lf 0x4be04a8049003c503b803b1039f038d038c038b03810380037f01bc01aa008b) (.lf 0)))) (.nd (.nd (.nd (.lf 0x595053e04d604b504ab04790463045c033e) (.lf 0)) (.nd (.lf 0x67e03e6) (.lf 0))) (.nd (.nd (.lf 0x3770364032a) (.lf 0)) (.nd (.lf 0x2350228021c01d901ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00e700db00c200bb00b100650064005e005900580051004d00290028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x428028a025d025501d801d5016a0127) (.lf 0)) (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b03730256022801e601db01da01d901cd01cc019e018e01810130011e010300eb00e700dc00c300bc00650059005800290028) (.lf 0))) (.nd (.nd (.lf 0x521051503fb0313030402fd02ac) (.lf 0)) (.nd (.lf 0x1c10051) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67906780677066906640633062006130612061104cd04c204ba018c018201640154010a010600b800b700ae00a8009c009700540027) (.lf 0)) (.nd (.lf 1182) (.lf 0))) (.nd (.nd (.lf 0x360035b03580318030f030e0307030102730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0xf000ae0056) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67e048a03e603c20237) (.lf 0)) (.nd (.lf 0x60905bc05b605af05a104f90454040b02560236022b022801e601db01da01d901cd01cc01c0019e018e01810130011e010300eb00e700dc00c300bc00650059005800290028) (.lf 0))) (.nd (.nd (.lf 0x674066d060b050104870452044b0441043f043004240372020001eb01e001d401d101cb01c201bf01bb01b701af01a20188018001780170015d0155010600f000e400df00d800c700bf009b0052005000490043) (.lf 0)) (.nd (.lf 0x328032103190312030d030602ca02c802c602b402b102ad02a7027b023a01d8016a00f1) (.lf 0)))) (.nd (.nd (.nd (.lf 0x644063d063206310594058e05200514040203f003e803d903ca03c003b203a903a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0)) (.nd (.lf 0x4ca04b304a60184014f) (.lf 0))) (.nd (.nd (.lf 0x4ea032803260321031903120311030d030b030602d002ca02c802c602bf02be02b602b402b102ad02a70281027b0275026b025d0255023e023a01d8016a00f1) (.lf 0)) (.nd (.lf 0xed00a7) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5f50091) (.lf 0)) (.nd (.lf 0x3b703af03850383030302e9) (.lf 0))) (.nd (.nd (.lf 0x66f063e0636061b061a052f04f40460030902f502eb02e50299027f027202680266022801f701e601db01da01cc019e01490142013000e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x5ff05fd024000ad) (.lf 0)))) (.nd (.nd (.nd (.lf 0x536052603890386037b037a036f036d036a036903660365035902c502b50282) (.lf 0)) (.nd (.lf 0x60f060d060c0609025601e601da01d901cd01cc01c1018e01300051) (.lf 0))) (.nd (.nd (.lf 0x6790641063304e804cd04bb048f02880246022e0219020e01fc01cb01c201bb0194018c01830180017801700165015d0155013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)) (.nd (.lf 0x1e301c501b801970169015c014300ab008b0041) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x44403ff01ae0018) (.lf 0x66d0662061f061506140439042b041b040f03da020201520114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023)) (.nd (.lf 0x676066d0665061506140608052f046c044704370435041d041003ce03c702470228021c01f801b301a101a00198014d014901460142013f012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x66d05b205ab05a80598055b0555054f05450540053d0529051c050704d304c9048e04450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb0348033d0331032c02ef02df02de02d502ce02bc02bb02b3028f028b02620240020901d701bd01a9017a016b013e010e00ed00ad00a700a4004e) (.lf 0)) (.nd (.lf 0x66e04e202c0) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6810680067f067906780677066d066906640651064b063306150614061306120611052d040d03fc030502f802f302f002ea02c302b902af0278026f0263025f0259025802510245020401c601ab019b01860179016e00f000de00ae00a8007f00470034002b0027) (.lf 0)) (.nd (.lf 0x316030c02ff02ee) (.lf 0))) (.nd (.nd (.lf 0x676066d060804f5046c04530447044204370433042103c7029602830271026a02650264025a02280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x502045f032602810275026b025d025501e901d8012700f100e5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66f063e0636061b061a052f0460029901f701db019e0149014200e100af) (.lf 0)) (.nd (.lf 0x66d0555054f05450540053d0529051c04d304c904450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb034802ef02df02de02d502ce02bc02bb02b3028f028b0240020901d701a9017a016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 0x682027d) (.lf 0)) (.nd (.lf 0x66b063a06300625062404ed04810329031d0314022c01fd) (.lf 0)))) (.nd (.nd (.nd (.lf 0x60f060d060c060902350228021c01d901c101b101a8019e019d01810177016101470130011e0103010000ff00fc00fb00e700db00c200bb00b100650064005e005900580051004d0029) (.lf 0)) (.nd (.lf 0x5ad053802cf02bd028c01c4018b) (.lf 0))) (.nd (.nd (.lf 0x5850580057a0559037a02c50282) (.lf 0)) (.nd (.lf 0x5700569050f00b6003b003900340033) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e050f04de04cd03a6039e026f025f02420210020401c601ab019b01860179016e01580117010f00f000de00b600ae00a800a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0)) (.nd (.lf 0x68b068a06890633054304f804f704e404dc03cd03c403bd03ae035e02d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 0x676066d0608052f04f5046c04530447044204370433042103c7029602830271026a02650264025a02280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x66d0661062a061506140507048e047c0445043a0434041c040303d103a3039d0373033d03310262026102310229021d020b01fe01d601cf01c8016b0160015e01570153014a01480136012f012c0128011601130110010c0105010400ec00e300cc00c800af00a600a2009d00990088004e004b002d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5be05bb05360526050904f304d804d003b003a503a00399039403890386037b037a036f036d036a0369036603650359032b02c502b5028c0282) (.lf 0)) (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b03730228021c01db019e0181010300f900eb00e700e600dc00c300bc00b20065005900580028) (.lf 0))) (.nd (.nd (.lf 0x5ad03a0039903940386037b037a036f036902dc02d802b5028c0282018b) (.lf 0)) (.nd (.lf 0x23c018c018201670159) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x63406210617061605ad058904db03a0039903970394039003860384037b037a03760370036f036a036903650349034303420340033603350330032f02dc02d802cf02bd02b5028c028201c4018b) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff04150318030f030e030803070302030102fb02f902730267025e020701f500fd00e8) (.lf 0))) (.nd (.nd (.lf 1175) (.lf 0)) (.nd (.lf 0x360035b03580318030f030e03070301025e01f5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x41403d603bc03bb03b603ab03920387037c02f702e302410221020801f4013e) (.lf 0)) (.nd (.lf 0x63406210617061605ad0397039003860384037b037a03760370036a036502dc02d802cf02bd02b5028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x6810680067f067906780677066d066906640651064b063306150614061306120611052d04de04cd030502f802f302f002ea02c302b902af0278026f0263025f025902580251024502430211020401c601ab019b01860179016e00f000de00ae00a8007f00470034002b0027) (.lf 0)) (.nd (.lf 0x5fb05ca04c30049) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 81) (.lf 0)) (.nd (.lf 0x20200d600d400cf00ce00cb008b008a008300400023) (.lf 0))) (.nd (.nd (.lf 0xfa00f5) (.lf 0)) (.nd (.lf 0x68804e6049703a7033f033c02ec02e6029d0227021b020101ee01ed01a4) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d0661062a061506140507048e047c0445043a0434041c040303d10373033d03310262023101fe01cf0113010500ec00e300cc00c800af00a600a2009d00990088) (.lf 0)) (.nd (.lf 0x2d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 0x41403d603bc03bb03b603ab039202f702e30241) (.lf 0)) (.nd (.lf 0x11d0115) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66f063e0636061b061a04f404600299027f02720268026602490228021c01f701db019e014900f900e600e100dd0065003e003d) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff041502f902730267025e01f500e8) (.lf 0))) (.nd (.nd (.lf 0x66d0507048e0445033d0331026200ed00a7) (.lf 0)) (.nd (.lf 0x67a060b04860472045e0450044a043c04220372023b021e020001df01d301960178014c0145012001080106010100f000e900e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67906780677066d066906640633062c062b0615061406130612061101f901f101e401be01ba01ac01a7019f01620151014b0144013d0138012b0109010200f600f300d100b300b0008b0084) (.lf 0)) (.nd (.lf 0x633035e035603520325031f031b0315030a02d202a0023001a6) (.lf 0))) (.nd (.nd (.lf 232) (.lf 0)) (.nd (.lf 0x66d0445026200ed00a7) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x32b02b5028c0282) (.lf 0)) (.nd (.lf 0x16b004e) (.lf 0))) (.nd (.nd (.lf 0x66d066306150614060b04ce044004310419040503dd03a6039e0248021e0203020001b601a501900180017e0178016d013b0135012e011c010600f000de00da00d200cd00c600be00b800b700b400ae00a8008500820081007800540052005000470042003f003c0037002c002a0027) (.lf 0)) (.nd (.lf 0x67a066d066606150614060904760470045404480443041a040c03db037302350228021c01d901ad01a8019e019d018101470140013a01300121011e01190103010000ff00fc00fb00e700db00c200bb00b100650064005e005900580051004d00290028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66f063e0636061b061a052f04f40460030902f502eb02e502d402cd02cc0299027f02720268026602490228021c01f701e601db01da01cc019e01490142013000f900e600e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 807) (.lf 0))) (.nd (.nd (.lf 0x6720671066d0668060904fa04540443043d042c041602aa02a3029302390228021c01d901ce01c001ad01a8019e019d01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0)) (.nd (.lf 0x679063300ae00860056) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5c005bd006e006d) (.lf 0)) (.nd (.lf 0x66d065f04450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb02ef02df02de028f028b0240020901d7017a016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 577) (.lf 0)) (.nd (.lf 0x20a01ad01a8019d0130010000ff00fc00fb00ea0051004d0028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4ae04960482020201fa01c901c301b500d600d400cf00ce00cb008b008a008300400023) (.lf 0)) (.nd (.lf 0x50d0385034d034602e9) (.lf 0))) (.nd (.nd (.lf 0x53605260389032b02c502b5028c0282) (.lf 0)) (.nd (.lf 0x5dc05db) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 106) (.lf 0x4700340027)) (.nd (.lf 0x25c020201c301b500d600d400cf00ce00cb008b008a008300400023) (.lf 0))) (.nd (.nd (.lf 0x43204260413024f020f00510028) (.lf 0)) (.nd (.lf 0x66d0445016b00ed00a7004e) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d0662061f061506140503047b046e046a04390436042b041b040f03da037401fd01f901a6019a017b017201660134012500f800f700d400cb00c000aa00a90094008e008c008b008a00840083007d007b0040003a003800250023) (.lf 0)) (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da0289025c020201fa01f901c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d600d400cf00ce00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0))) (.nd (.nd (.lf 0x65f0414040a040003f903f803f703f603ee03e703d703cb02ef02df02de02d502ce02bc02bb02b3028f028b0240017a016b013e010e00ed00ad00a700a4004e) (.lf 0)) (.nd (.lf 0x66d043900f800d50041) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x60b04eb0472045e0450043c04220305030002790278026e0260021e02000178010a010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0)) (.nd (.lf 0x67e05ba04df03e6) (.lf 0))) (.nd (.nd (.lf 0x66d04c304410288024601cb01c201bb01b70180015d01060043) (.lf 0)) (.nd (.lf 0x6720671066d066806150614060904e304760470045404480443043d042d042c0416037301d901ad019e01810140013a01300121011e011901030051004d00290028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d060a04810475046a0451044f0449043e043b042303740280027e027a0277026d0252024b02340233022402180217021201fd01f901d001bc0126008b00680067004f004c) (.lf 0)) (.nd (.lf 0x674066d060b04870452044b0441043f04300424037201b700e400d8009b00490043) (.lf 0))) (.nd (.nd (.lf 0x66d066b063a063006250624047b046a0439022c01fd01a600f800f700d500ab0041) (.lf 0)) (.nd (.lf 0x3c501bc) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x60905bc05b605af05a104f90454040b02560236022b022801e601db01da01d901cd01cc01c0019e018e01810130011e010300eb00e700dc00c300bc0059005800290028) (.lf 0)) (.nd (.lf 0x5bf041503ed02b202a6025e020701f500fd00e8) (.lf 0))) (.nd (.nd (.lf 0x4d40489021601ff01dd01bd01a9018d011d0115) (.lf 0)) (.nd (.lf 0x5580553054c054b0542051f051e0513051203ac03910303) (.lf 0)))) (.nd (.nd (.nd (.lf 0x60b04eb0472045e0450043c04220305030002790278021e0178010a010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0)) (.nd (.lf 0x644063d06320631035f) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f061506140439042b041b040f03da0289020201f901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00c000aa00a90094008e008c008b008a008400830080007c007b0040003a003800360035002600250023) (.lf 0)) (.nd (.lf 0x109010200f600f300d100b300b0008b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x642063b06290628055003ac039103850383030302e9) (.lf 0)) (.nd (.lf 0x644063d06320631040203ca03c003b203a903a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0))) (.nd (.nd (.lf 0x23d021901cb01c201bb01b7018c018301700168015a015501060043) (.lf 0)) (.nd (.lf 445) (.lf 0)))) (.nd (.nd (.nd (.lf 0x643063c062e062d0209020501b2019c01910187017f017c017a0173016f016b0163013900ca00c5) (.lf 0)) (.nd (.lf 0x378036e0368030402fd02ac) (.lf 0))) (.nd (.nd (.lf 0x25601e601da01d901cd01cc01c1018e01300051) (.lf 0)) (.nd (.lf 0xe400d8009b00490043) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x68c0679063304f603aa03770364032a) (.lf 0)) (.nd (.lf 0x2ef02df02de02d502ce02bc02bb02b30240017a016b013e010e00ed00ad00a700a4004e) (.lf 0))) (.nd (.nd (.lf 0x679066d063304ca04b304a601f301bd0184014f) (.lf 0)) (.nd (.lf 0x676066d060804f5046c045304470442043704330421026a025a02280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x68c0679063303aa03770364032a) (.lf 0)) (.nd (.lf 0x52f04f40460027f027202680266022801db014200e100dd00af0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x51904dd0497032e032002e102d702c000f8) (.lf 0)) (.nd (.lf 0x4fa022801ce01c001300129011b00eb00e700e200db00c200c100bb00ba0059005800510028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066506150614060804470435041d041003ce) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c050204b4045f036c032602c702c102b702b402b102ae02ad02a802a702a502a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x31e031302ac) (.lf 0)) (.nd (.lf 0x679066d063301f10109) (.lf 0)))) (.nd (.nd (.nd (.lf 0x674066d060b0501048704800452044b0441043f043004240372021e0219020001eb01e001d401d101cb01c201bf01bb01b701af01a201990188018001780170015d0155010600f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0)) (.nd (.lf 0x60f060d060c0609025601f701e601da01d901cd01cc01c1019e018e018101300103005900580051) (.lf 0))) (.nd (.nd (.lf 0x6810680067f0679066d0633052d02f802f302f002c302b902af0278025f025900f000ae00a8007f00470034002b0027) (.lf 0)) (.nd (.lf 0x5fa05f705b7016b015e01160110010400cc00a600a2009d0099004e004b) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66e06330497023201ee01a601a4) (.lf 0)) (.nd (.lf 0x60905bc05b605af05a104f90454040b02560236022b022801e601db01da01cc01c0019e01810130010300eb00e700dc00c300bc0065005900580028) (.lf 0))) (.nd (.nd (.lf 0x55a051904dd049703a70338032202ec02e602e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a00f8) (.lf 0)) (.nd (.lf 0x595053e04d604790463) (.lf 0)))) (.nd (.nd (.nd (.lf 567) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e04de04cd03a6039e026f025f02420210020401c601ab019b01860179016e01580117010f00f000de00b600ae00a800a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0))) (.nd (.nd (.lf 0x60f060d060c060901d901c101b1019e01810177016101470130011e010300ff00fb005900580051004d0029) (.lf 0)) (.nd (.lf 0x676066d06080527051a04f5046c045304470442043704330421029602830271026a02650264025a024d0239023802280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d0439) (.lf 0)) (.nd (.lf 0x350034a031e0313) (.lf 0))) (.nd (.nd (.lf 0x5bf0547053f053304ff041503ed0318030f030e030803070302030102fb02f902b202a602730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x679063304cd04bb048f018c018300ae00860056) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4af0496048301fb01ca00d50041) (.lf 0)) (.nd (.lf 0x66d0661062a06150614055b0554054f0544053c0507050404d104c7048e047c0445043a0434041c040303d10373033d03310262023101fe01d601cf01c80160014a0136012f01280113010c010500ec00e300cc00c800af00a600a2009d00990088) (.lf 0))) (.nd (.nd (.lf 0x676066d0665061506140608052f046c044704370435041d041003ce03c701f801b301a0014d01460142013f012a01180111010700e100d700af00a5009f) (.lf 0)) (.nd (.lf 0x45f01d5017500e5) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x39b027002250016) (.lf 1521)) (.nd (.lf 847) (.lf 0))) (.nd (.nd (.lf 0x23f01f001ef01c701b901b40112) (.lf 0)) (.nd (.lf 0x644063d06320631031002b202ab02a60287020701f5) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0608046c045304470442043704330421014200e100d7) (.lf 0)) (.nd (.lf 0x66e066a06390633062f06270626055a051904dd0497033f033c03390338032202ec02e602e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x67a06720671066d0668060904fa04760470045404480443043d042c0416037302aa02a30293022801d901ce01c001ad019e01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00590058005100290028) (.lf 0)) (.nd (.lf 0x679066d0633004700340027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x633034f023001a6) (.lf 0)) (.nd (.lf 0x644063d0632063105200514040203f003e803d903d803cc03ca03c303c003b203a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0))) (.nd (.nd (.lf 0x67906780677066d066906640633062c062b0615061406130612061101f101e401ba01a7019f01620151014b0144013d0138012b0109010200f600f300b300b0008b0084) (.lf 0)) (.nd (.lf 0x66d066306150614060b044004310419040503dd020001b601a5017e010600e400da00cd009b008700490042003f003c0037002a) (.lf 0)))) (.nd (.nd (.nd (.lf 0x2400229021d020b018a017d01530148013e012c010d00ec00e300cc00ac00a600a300a2) (.lf 0)) (.nd (.lf 0x66d055b048e04450414040a040003f903f803f703ee02df026201d701bd016b00ed00a7004e) (.lf 0))) (.nd (.nd (.lf 0x644063d0632063105200514040203ca03c003b203a903a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0)) (.nd (.lf 0x47200e4) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d066b063a063006250624055604ee04cf04af04960483043902d10289027c0276026c02570250022a02260213020601fb01ec01e301ca01c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0)) (.nd (.lf 0x67a06720671066d0668060904fa0476045404480443043d042c0416037302aa02a302930228021c01d901ce01c001ad019e01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0))) (.nd (.nd (.lf 0x5a30592058c0588) (.lf 0)) (.nd (.lf 0x60905bc05b605af05a10454040b01db019e018101030028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x644063d0632063105200514040203f003d803cc03ca03c303c0035f0310030f02b202ab02a60287020701f5) (.lf 0)) (.nd (.lf 0x32b02c502b50282) (.lf 0))) (.nd (.nd (.lf 0x66e04e20404032e02c0) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c042202790274024a023b021e02000178014c01450120011f010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1f10109) (.lf 0)) (.nd (.lf 0x5200514035f0310028701f5) (.lf 0))) (.nd (.nd (.lf 0x1d901c101b1017701610130011e00ff00fb0051004d0029) (.lf 0)) (.nd (.lf 0x66d0662061f06150614047b046e046a04390436042b041b040f03da03a4039a0374020201fd01f901c301b501520114010b00f800f700d400cf00cb00c000aa00a90094008e008c008b008a008400830080007d007c007b0040003a003800360035002600250023) (.lf 0)))) (.nd (.nd (.nd (.lf 0x32e032002c001ee01a400f8) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff04150318030f030e030803070302030102fb02f902730267025e020701f500e8) (.lf 0))) (.nd (.nd (.lf 0x41403d603bc03bb03b603ab03920387037c02f702e3) (.lf 0)) (.nd (.lf 0x52c01d50127) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x5d001f) (.lf 0x66d0662061f061506140439042b041b040f03da03a4039a020201520114010b00d400cf00cb008b008a008400830080007c00400036003500260023)) (.nd (.lf 1181) (.lf 0))) (.nd (.nd (.lf 0x5bf0577056e05520551054a05490547053f0533041503ed0318030f030e0307030102f902f102b202a602730267025e020701f500fd00e8) (.lf 0)) (.nd (.lf 0x66e0633023201ee01a4) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d064104e8044102880246023d022e021e0219020e01fc01cb01c201bb01b70199018c018301800178017001680165015d015a0155013c0137011c010600f000df00c700bf00b500ae00860056005200500043) (.lf 0)) (.nd (.lf 0x5ad018b) (.lf 0))) (.nd (.nd (.lf 0x3930383) (.lf 0)) (.nd (.lf 0x676066d06080527051a046c04530447044204370433042103c702960283027102650264024d0239023802280223021c01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x644063d063206310594058e05200514040203f003e803d903d803cc03ca03c303c003b203a903a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0)) (.nd (.lf 0x679063303aa0364032a) (.lf 0))) (.nd (.nd (.lf 0x6790641063304e802880246022e0219020e01fc01cb01c201bb01940180017801700165015d0155013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)) (.nd (.lf 0x66d0661062a06150614055b0554054f0544053c050404d104c704450434041c040303d10262023101fe01d601cf01c80160014a0136012f01280113010c010500ec00e300cc00c800af00a600a2009d00990088) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5ad058904db03a0039903940386037b037a036f03690349034303420340033603350330032f02dc02d802cf02bd02b5028c028201c4018b) (.lf 0)) (.nd (.lf 0x66d0439011400d500ab00410036) (.lf 0))) (.nd (.nd (.lf 0x66d060b050104520441043f0430042401eb01e001cb01c201bb01b701af01a201800178010600f000e400df00d800c700bf009b0052005000490043) (.lf 0)) (.nd (.lf 0x66d066506150614060804470435041d041003ce01f801b301a0014d01460142013f012a01180111010700e100d700af00a5009f) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x642063b06290628055003b703af03ac039103850383030302e9) (.lf 0)) (.nd (.lf 0x66d0662061f061506140439042b041b040f03da01fd01f900f800f700d400cb00c00094008e008b007d0040003a003800250023) (.lf 0))) (.nd (.nd (.lf 0x60905c105bc05b605b405af05a10454040b037301db019e018101030028) (.lf 0)) (.nd (.lf 863) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6030602) (.lf 0)) (.nd (.lf 0x66b063a06300625062404ed0481046a0329031d0314022c01fd) (.lf 0))) (.nd (.nd (.lf 0x60f060d060c060902560228021c01f701e601da01d901cd01cc01c1019e018e01810130010300f900e700e600dc00c300bc00b20065005900580051) (.lf 0)) (.nd (.lf 0x502032602810275026b025d025501e901d800f1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x674066d060b048704800452044b0441043f043004240372020001d401d101c201bf01b701880170015d0155010600e400d8009b00490043) (.lf 0)) (.nd (.lf 0x676066d0608052f0470046c04530447044204370433042103c702960283027102650264024d0239023802280223021c01ce01b4019e0149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x66d055604af04960483043902d1027c0276026c02570250022c022601fd01fb01e301ca01970169015c011400f800f700d500ab008b00410036) (.lf 0)) (.nd (.lf 0x21f01b301a0014d0111010700f400ef00c90060005f) (.lf 0)))) (.nd (.nd (.nd (.lf 0x643063c062e062d0286026f02090205020401e701de01c601b201ab019c019b019101870186017f017c017a017901760173016f016e016b0163013900f000de00ca00c500ae00a8) (.lf 0)) (.nd (.lf 0x2a00230) (.lf 0))) (.nd (.nd (.lf 0x2d002bf02be02b6023e01d8016a) (.lf 0)) (.nd (.lf 0x4c300490043) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 301) (.lf 0x67404870480044b00e400d8009b0049)) (.nd (.lf 0x637061e061d061c036c0326028a0281027b0275026b025d02550254024e01d801d50175012700f1) (.lf 0))) (.nd (.nd (.lf 0x60b0472045e0450043c042201df00e4009b008700490042) (.lf 0)) (.nd (.lf 519) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67d067c067b066f05b905b305ac05a90599055c04e504e1049f04950492047a046404610414040103f903d603bc03bb03b603ab0387037c035a0357033102f702e30221020801f401bd013e0093) (.lf 0)) (.nd (.lf 0x40102f702e30093) (.lf 0))) (.nd (.nd (.lf 1202) (.lf 0)) (.nd (.lf 0x66d05a505070495048e0445033d0331026200ed00a7) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x4ed0481046a022c01fd) (.lf 0)) (.nd (.lf 0x30302e9) (.lf 0))) (.nd (.nd (.lf 0x5be05bb05360526050904f304d804d003b003a503a00399039403890386037b037a036f036d036a0369036603650359032b02c502b50282) (.lf 0)) (.nd (.lf 0x4f90454022801db018100eb00e700dc00c300bc00590058) (.lf 0)))) (.nd (.nd (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b037302cd02560236022b0228021c01e601db01da01d901cd01cc01c001a8019e019d018e01810130011e010300f900eb00e700e600dc00c300bc00b200650059005800290028) (.lf 0)) (.nd (.lf 0x67d067c067b066f05b904e504e103d603bb035a035702f702e30241) (.lf 0))) (.nd (.nd (.lf 0x20301b601a50190016c015f013b013501060042003f) (.lf 0)) (.nd (.lf 0x5c605c505b0059a058f05840579) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b037302560236022b0228021c01e601db01da01d901cd01cc01c0019e018e01810130011e010300f900eb00e700e600dc00c300bc00b200650059005800290028) (.lf 0)) (.nd (.lf 0x66f0401033102e30241) (.lf 0))) (.nd (.nd (.lf 0x66b063a06300625062404ed04810314022c01fd) (.lf 0)) (.nd (.lf 0x63e0636061b061a04f40460030902fc02f602d402cc0299027f0272026802660228022301f701e601db01da01cc019e0149013000e100dd0065003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67906780677066906640633062006130612061104ce04cd04c204ba03a6039e0193018c018201800178016d016401540122011c010a010600f000de00c600be00b800b700ae00a8009c0097008d00850082008100780054005200500047002c0027) (.lf 0)) (.nd (.lf 827) (.lf 0))) (.nd (.nd (.lf 0x60a04c404b004990481046d046a044f0277026d024b01fd01d00126004f) (.lf 0)) (.nd (.lf 0x50d0385) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066306150614060b044004310419040503dd0248021e020001ea01e101b601b001a501a30180017e0178016c015f013b0135010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x3b703af03ac039103850383034d0346030302e9) (.lf 0))) (.nd (.nd (.lf 0x66e06330497023201ee01a4) (.lf 0)) (.nd (.lf 0x68b068a06890678067706690664065306500633061306120611057105680543052b04f804e904e403cd03c403a10396038f0371036703630362035e035d035c0356035503520351034e0325031f031b0315030a02d202a0023001a6) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67d067c067b055e0546050b050804fd04fb04ef04e704e504d304c904c804bf04b6049f0492047a0414040103f903d603bc03bb03b603ab0387037c035a035702f702e30093) (.lf 0)) (.nd (.lf 0x66d066306150614060b0500044004310419040503dd0248021e020001ea01e101b601b001a501a30180017e0178016c015f013b0135010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042003f003c0037002a) (.lf 0))) (.nd (.nd (.lf 0x5850580057a0559037a) (.lf 0)) (.nd (.lf 0x66d066606150614060904540443041a040c03db03730228021c01a8019e019d01810147010300e700db00c200bb00b100650064005e00590058) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x66e04e2045504180404032e02c0) (.lf 0)) (.nd (.lf 0x4a2048f047d018c00ae) (.lf 0))) (.nd (.nd (.lf 0x66d060804f504530447044204330421029602830271026a02650264025a022802230215020d01ce01b4014201300129011b011200e100dd00d700d300c400bd00af003e003d) (.lf 0)) (.nd (.lf 0x66d043901e301c501b801a601a401970169015c0143011400d500ab008b00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 1265) (.lf 0)) (.nd (.lf 0x66d0662061f061506140439042b041b040f03da0289020201c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0))) (.nd (.nd (.lf 0x66d04c304800441028501b7009b00490043) (.lf 0)) (.nd (.lf 0x2aa02a302930228021c01d901ce01ad019e0181014701300121011e010300e700db00c200bb00b100650064005e00590058005100290028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x53804e002cf01c4) (.lf 0)) (.nd (.lf 0x5bf050e041503ed02b202a6025e020701f500e8) (.lf 0))) (.nd (.nd (.lf 0x67a06720671066d0668060904760470045404480443043d042c04160373019e01810147010300510028) (.lf 0)) (.nd (.lf 0x63f063806230622) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6790641063304cd04bb048f021901cb01c201bb018c018301700165015d01560155010600ae0056) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624047b046a0439022c01fd00f800f700d50041) (.lf 0))) (.nd (.nd (.lf 0x47e0350034a031e0313) (.lf 0)) (.nd (.lf 1286) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67906780677066906640633062006130612061104ce03a6039e019301800178016d016401540122011c010a010600f000de00c600be00b800b700ae00a8009c0097008d00850082008100780054005200500047002c0027) (.lf 0)) (.nd (.lf 0x66d066306150614060b04c3044004310419040503dd020001e801b601a5017e010600da00cd009b00490042003f003c0037002a) (.lf 0))) (.nd (.nd (.lf 0x61e05aa05a6059f05730502045f032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a10281027b0275026b025d025501e901d801d50175016a012700f100e5) (.lf 0)) (.nd (.lf 0x32b02b50282) (.lf 0)))) (.nd (.nd (.nd (.lf 0x65906580657064603fb03f203ec03e203d303d003c903c603be03ba03b30378036e03680313030402fd02ac) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c04220279021e017800f000e400de00d200c600be00b400ae00a8009b00870052005000490042) (.lf 0))) (.nd (.nd (.lf 0x61e05aa05a6059f05730502045f032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a10281027b0275026b025d025501e901d8016a00f100e5) (.lf 0)) (.nd (.lf 0x4ae0496048201fa01c9) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5c905c40096009500720071) (.lf 0)) (.nd (.lf 0x36102e202da) (.lf 0))) (.nd (.nd (.lf 0x644063d0632063105200514035f03100287020701f5) (.lf 0)) (.nd (.lf 0x48d044c) (.lf 0)))) (.nd (.nd (.nd (.lf 0x39303850383) (.lf 0)) (.nd (.lf 0x3c103b5) (.lf 0))) (.nd (.nd (.lf 0x687064f064a064004ea049d032803260321031903120311030d030b030602d002ca02c802c702c602bf02be02b602b402b102ad02a802a702a502a1029f0281027b0275026b025d0255023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x66d066306150614060b05dd044004310419040503dd010600490042003f003c0037) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 466) (.lf 0x66d066506150614060804470435041d041003ce014200e100d700af)) (.nd (.lf 0x676066d0608052f046c04530447044204370433042103c70296028302710265026402280223021c01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x67d067c067b066f05b905b305ac05a90599055c04e504e1049f04950492047a046404610414040103f903d603bc03bb03b603ab0387037c035a0357033102f702e302410221020801f401bd013e0093) (.lf 0)) (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a020201fa01c901c301b501520114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0)))) (.nd (.nd (.nd (.lf 0x68206790673066d066c065a0651064d064c063306150614052e03e103df03d403cf039c03980395038e0388037d0375033703330332032d027d026f025f022e020401c201860179015d00f000df00ae0086007f002b) (.lf 0)) (.nd (.lf 0x66d04c304800441028501cb01c201bb01b701700165015d015601550106009b00490043) (.lf 0))) (.nd (.nd (.lf 0x63e0636061b061a04f40460030902f502eb02e50299027f027202680266022801f701e601db01da01cc019e0149013000e100dd0065003e003d) (.lf 0)) (.nd (.lf 0x66d047b043901a600f800d500ab0041) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x644063d06320631035f0207) (.lf 0)) (.nd (.lf 0x67d067c067b055c04e5040103d603bb035a035702f702e302410221020801f401bd013e0093) (.lf 0))) (.nd (.nd (.lf 0x676066d0608052f04f5046c04530447044204370433042103c7029602830271026a02650264025a024d0239023802280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x57c0506042f042503de) (.lf 0)))) (.nd (.nd (.nd (.lf 0x60f060d060c060904aa04a002560228021c01f701e601da01d901cd01cc01c101a8019e019d018e01810130010300f900e700e600dc00c300bc00b20065005900580051) (.lf 0)) (.nd (.lf 745) (.lf 0))) (.nd (.nd (.lf 899) (.lf 0)) (.nd (.lf 52) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x6810680067f067906780677066d066906640651064b063306150614061306120611052d04de04cd040d03fc030502f802f302f002ea02c302b902af0278026f0263025f025902580251024502430211020401c601ab019b01860179016e00f000de00ae00a8007f00470034002b0027) (.lf 0)) (.nd (.lf 0x68c04f60364) (.lf 0))) (.nd (.nd (.lf 0x63e0636061b061a052f04f40460030902fc02f602f502eb02e502d402cc0299027f0272026802660228022301f701e601db01da01cc019e01490142013000e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x66d05b205ab05a805980507048e0445033d0331032c026201d7016b00ed00a7004e) (.lf 0)))) (.nd (.nd (.nd (.lf 0x50d039303850383) (.lf 0)) (.nd (.lf 0x5bf0415020700fd00e8) (.lf 0))) (.nd (.nd (.lf 0x23d01b7018c01830168015a0043) (.lf 0)) (.nd (.lf 0x23d018c01830168015a) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5580553054c054b0542051f051e0513051203b703af03ac039103850383034d0346030302e9) (.lf 0)) (.nd (.lf 0x536052603890386037b037a036f036d036a0369036603650359032b02c502b50282) (.lf 0))) (.nd (.nd (.lf 0x23c020301b601a50190018c0182016c0167015f0159013b0135010600b800b70042003f) (.lf 0)) (.nd (.lf 0x31e0313) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3e603c20347033a02f402d60237) (.lf 0)) (.nd (.lf 0x385038302e9) (.lf 0))) (.nd (.nd (.lf 0x6820679066d063304cd039c03980395038e0388037d0375033703330332032d027d026f022e020401c201860179015d00f000df00ae0086007f002b) (.lf 0)) (.nd (.lf 0x5fb05cb04c30049) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x5f405600021) (.lf 0)) (.nd (.lf 0xd50041) (.lf 0))) (.nd (.nd (.lf 0x66d066306150614060b04ce044004310419040503dd03a6039e023c021e020301b601a50190018c018201800178016d016c0167015f0159013b0135012e011c010600f000de00d200c600be00b800b700b400ae00a8008500820081007800540052005000470042003f002c0027) (.lf 0)) (.nd (.lf 0x68b068a06890543052b04f804e403cd03c4035e035603520325031f031b0315030a02a00230) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d05b205ab05a805980507048e044503f303ea03e003d2033d0331032c02ef02df028f028b02620209017a00ed00a7) (.lf 0)) (.nd (.lf 0x2f702e30241) (.lf 0))) (.nd (.nd (.lf 0x43204260413024f020f020a01ad0130010000ff00fc00fb00ea0051004d0028) (.lf 0)) (.nd (.lf 0x66d066306150614060b044004310419040503dd03a6039e021e020301b601a5019001800178016d013b0135012e011c010600f000de00d200c600be00b800b700b400ae00a8008500820081007800540052005000470042003f002c0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x287020700fd) (.lf 0)) (.nd (.lf 772) (.lf 0))) (.nd (.nd (.lf 0x66f0331) (.lf 0)) (.nd (.lf 0x67a060b054d05480525051804860472045e0450044a043c04220372021e01df01d30178010600f000e400de00d200c600be00b800b700b400ae00a8009b00870052005000490042) (.lf 0)))) (.nd (.nd (.nd (.lf 0x679066d063301f10162014b0109) (.lf 0)) (.nd (.lf 0x364032a) (.lf 0))) (.nd (.nd (.lf 0x4ca04b304a7022001bd01a9018f018d01850150014e011d0115) (.lf 0)) (.nd (.lf 0x60f060d060c060902350228021c01d901c101b101a8019e019d01810177016101470130011e010300ff00fb00e700db00c200bb00b100650064005e005900580051004d0029) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x675066d066306150614060b04860480044a044004310419040503dd0372020001ea01e101b601b001a501a30180017e013b0135010600e400da00cd009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x66d04af049604830439027c0276026c0257025001fb01e301ca01a601a401970169015c011400d500ab008b00410036) (.lf 0))) (.nd (.nd (.lf 0x66d064104e8044102880246022e021e020e01fc01cb01c201bb01b70199018001780165015d013c0137011c010600f000df00c700bf00b500ae00860056005200500043) (.lf 0)) (.nd (.lf 0x67a06720671066d0668060904760470045404480443043d042c041603730228021c019e01810147010300e700db00c200bb00b100650064005e0059005800510028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x644063d0632063105200514035f031002fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0)) (.nd (.lf 0x6790641063302880246022e020e01fc01cb01c201bb0194018001780165015d013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0))) (.nd (.nd (.lf 0x60905bc05b605af05a104f90454040b0228021c01db019e0181010300f900eb00e700e600dc00c300bc00b20065005900580028) (.lf 0)) (.nd (.lf 0x5c804d70353034b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1472) (.lf 0)) (.nd (.lf 0x40102f702e302410093) (.lf 0))) (.nd (.nd (.lf 0x60b0472045e0450043c04220305030002790278021e0178010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0)) (.nd (.lf 0x60f060d060c06090228021c01f701c1019e0181010300f900e700e600dc00c300bc00b20065005900580051) (.lf 0)))) (.nd (.nd (.nd (.lf 0x55604af0496048302570250022601fb01e301ca01970169015c00d5008b0041) (.lf 0)) (.nd (.lf 0x23d01b7018c018301700168015a01550043) (.lf 0))) (.nd (.nd (.lf 0x66d044503f303ea03e003d202ef02df028f028b020901d7017a016b00ed00a7004e) (.lf 0)) (.nd (.lf 0x20201f900d600d400cf00ce00cb00c00094008e008b008a00830040003a003800250023) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1292) (.lf 0x66d066706150614060a05f805b805b10481044f043b0412040603dc038c01fd01d001bc01aa0126008b004f004c00480045)) (.nd (.lf 0x55602570250022601e301970169015c00d5008b0041) (.lf 0))) (.nd (.nd (.lf 1062) (.lf 0)) (.nd (.lf 0x67906780677066d066906640651064b06330615061406130612061104de04cd030502c302b902af0278026302590258025102450243021100f000ae00a8007f00470034002b0027) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d066b063a063006250624047b046a043902d1027c0276026c02570250022c01fd01e301c501b801a601970169015c014300f800f700d500ab008b0041) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f05730502045f036c032602b402ad02a802a702a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x414040103d603bc03bb03b603ab039202f702e302410093) (.lf 0)) (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a0289020201fa01c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d400cf00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x63506190618060b0472041103f103e9034403410285027d021e021901cb01c201bb01990178010600f000e400df00c700bf00b500ae009b005200500049) (.lf 0)) (.nd (.lf 0x675066d066306150614060b050004860480044a044004310419040503dd0372020001ea01e101b601b001a501a30180017e0178013b0135010600f000e400de00da00cd00c600be009b00870052005000490042003f003c0037002a) (.lf 0))) (.nd (.nd (.lf 0x25d025501d8016a) (.lf 0)) (.nd (.lf 0x66d060904e3047604700465045a045404480443042e042d0373019e0181010300510028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x60a04c404b004990481046d046a044f0324031a031702fa02f202db0277026d024b01fd01f901d00126008b00680067004f) (.lf 0)) (.nd (.lf 0x45f00e5) (.lf 0))) (.nd (.nd (.lf 0x66e066a06390633062f06270626032e032002c000f8) (.lf 0)) (.nd (.lf 0x587058201df01d3014c01450120010600da00cd0042) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x5bf0547053f053304ff041503ed0318030f030e030803070302030102fb02f902b202a602730267025e01f500e8) (.lf 0)) (.nd (.lf 0x66d04c30480044102880285024601cb01c201bb01b70180015d0106009b00490043) (.lf 0))) (.nd (.nd (.lf 0x691068f068e068d0656065505ae0564053004d504c804930489047f047a0474047304670466045b03bc01bd0184) (.lf 0)) (.nd (.lf 0x66d0641044102880246023d022e021e020e01fc01cb01c201bb01b70199018c01830180017801680165015d015a013c0137011c010600f000df00c700bf00b500ae00860056005200500043) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d055b0555054f05450540053d05290522051c051604d304c904450414040a040003f903f803f703f603f303ee03ea03e703e003d703d203cb034802ef02df02de02d502ce02bc02bb02b3028f028b0240020901d701bd01a9017a016b013e010e00ed00ad00a700a4004e) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e03a6039e026f025f020401c601ab019b01860179016e01580117010f00f000de00b600ae00a800a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0))) (.nd (.nd (.lf 0x66d043901a601a4011400d500ab00410036) (.lf 0)) (.nd (.lf 0x20a01ad0130011e00ff00fb00ea0051004d00290028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066706150614060a0481044f043b0412040603dc01fd01f901d001bc01aa01740126008b00680067004f004c004800450024) (.lf 0)) (.nd (.lf 0x6910564053004d5048904740473046703bc01bd0184) (.lf 0))) (.nd (.nd (.lf 0x2d002bf02be02b602b402ad02a802a702a10298027b023e01d8) (.lf 0)) (.nd (.lf 0x6540652064e05c8059e059b052304da04d704a904a1048404780471046f046204570456044e044d0353034b) (.lf 0)))) (.nd (.nd (.nd (.lf 0x643063c062e062d0205019c0192017c0173016b) (.lf 0)) (.nd (.lf 0x67906780677066d066906640651064b063306150614061306120611030502f802f302f002ea02c302b902af0278026f0263025f0259025802510245020401c601ab019b01860179016e00f000de00ae00a8007f00470034002b0027) (.lf 0))) (.nd (.nd (.lf 0x25e01f5) (.lf 0)) (.nd (.lf 229) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x66d066706150614060a04810475046a044f0449043b0412040603dc037401fd01f901d001bc01aa01740126008b00680067004f004c004800450024) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624047b046a043902d102570250022c01fd01e301c501b801a601970169015c014300f800f700d500ab008b0041) (.lf 0))) (.nd (.nd (.lf 0x676066d0608052f04f50470046c04530447044204370433042103c7026a025a02280223021c0215020d01ce01b4019e0149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x4f40460030902fc02f602f502eb02e502d402cc027f0272026802660228022301e601db01da01cc013000e100dd0065003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67906780677066d0669066406330615061406130612061104fe04f004ca04b304a703a3039d022001f201e501dc01bd01a9018f018d0185015b0150014e011d011500ee00d900d0009200900089) (.lf 0)) (.nd (.lf 0x35f0287) (.lf 0))) (.nd (.nd (.lf 0x4f7034f) (.lf 0)) (.nd (.lf 0x4f9022801db00eb00e700dc00c300bc00590058) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d0447) (.lf 0)) (.nd (.lf 0x63406210617061605ad0589054e053804db0349034303420340033603350330032f02cf02bd02b5028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x676066d0665061506140608052f04f5046c044704370435041d041003ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a00198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x67906780677066d0669066406330615061406130612061104fe04f003a3039d022001f201e501dc01bd01a9018f0185015b011d011500ee00d900d0009200900089) (.lf 0)))) (.nd (.nd (.nd (.lf 0x61e05aa05a6059f0573052c050204b4045f036c032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0)) (.nd (.lf 0x5520551054a054905370360035b03580318030f030e0307030102730267025e020701f5) (.lf 0))) (.nd (.nd (.lf 0x682027d00ae) (.lf 0)) (.nd (.lf 0x16b00a7004e) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d0661062a0615061405a4056c0561055b0554054f0544053c04d304c904450434041c040303d103a3039d0261024002310229021d020b01d601c801bd01a9016b0160015e01570153014a0148013e0136012f012c0128011601130110010d010c0105010400ec00e300cc00c800ac00a600a300a2009d00990088004e004b002d) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff04150318030f030e030803070302030102fb02f902730267025e01f500e8) (.lf 0))) (.nd (.nd (.lf 0x4f704dc03bd03ae02d202a0023001a6) (.lf 0)) (.nd (.lf 0x676066d0608052f0470046c04530447044204370433042103c701b4019e01490142011200e100d700af) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d066306150614060b044004310419040503dd0248021e0178013b0135010600f000e400de00d200c600be00b800b700b400ae00a8009b00870052005000490042003f) (.lf 0)) (.nd (.lf 0x67906780677066d066906640651064b06330615061406130612061104de04cd030502c302b902af027802590243021100f000ae00a8007f00470034002b0027) (.lf 0))) (.nd (.nd (.lf 0x60f060d060c060904aa04a0025601f701e601da01d901cd01cc01c101a8019e019d018e018101300103005900580051) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e03a6039e025f01580117010f00b600a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x60105fe00ae00a80077007600750074) (.lf 0)) (.nd (.lf 0x644063d0632063105200514031002b202ab02a60287020701f5) (.lf 0))) (.nd (.nd (.lf 0x350034a031e0313030402ac) (.lf 0)) (.nd (.lf 0x49d02d002bf02be02b6) (.lf 0)))) (.nd (.nd (.nd (.lf 0x51904dd049702e102d7) (.lf 0)) (.nd (.lf 0x66d055b0555054f0545053d050504d104c7048e0445026201d700ed00a7) (.lf 0))) (.nd (.nd (.lf 0x676066d0608052f046c04530447044204370433042103c701b40142011200e100d700af) (.lf 0)) (.nd (.lf 395) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 1632) (.lf 0x5f205f105ef05ed05ec05e905e802990253022d0222014901300111)) (.nd (.lf 0x35f0207) (.lf 0))) (.nd (.nd (.lf 0x674066d060b04870452044b0441043f04300424021e0219020001eb01e001d401d101cb01c201bf01bb01b701af01a201990188018001780170015d0155010600f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0)) (.nd (.lf 0x55a051904dd0497032202ec02e602e102d7029d0227021b020101ed) (.lf 0)))) (.nd (.nd (.nd (.lf 0x679063300860056) (.lf 0)) (.nd (.lf 0x53802cf01c4) (.lf 0))) (.nd (.nd (.lf 0x521051503fb0313) (.lf 0)) (.nd (.lf 0x489021601ff01dd01bd01a9011d0115) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066b063a063006250624047b046a043902d1027c0276026c02570250022c01fd01e301c501b801970169015c014300f800f700d5008b0041) (.lf 0)) (.nd (.lf 0x2f702e302410221020801f4013e) (.lf 0))) (.nd (.nd (.lf 0x5200514035f03100287020701f500fd) (.lf 0)) (.nd (.lf 0x49d02d002bf02be02b601d8016a00f1) (.lf 0)))) (.nd (.nd (.nd (.lf 0x59c04c004b904b804ad04ac04980485047e040703780350034a031e031302ac) (.lf 0)) (.nd (.lf 0x68f068e068d05ae04d50493047f047a0474046601bd0184) (.lf 0))) (.nd (.nd (.lf 0x347033a02f402d60237) (.lf 0)) (.nd (.lf 0x60b0472045e0450043c042202790274024a0200014c01450120011f010600e400da00cd009b008700490042) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x4af049604830257025001fb01ca00d50041) (.lf 0))) (.nd (.nd (.lf 0x20a01ad0130010000ff00fc00fb00ea0051004d0028) (.lf 0)) (.nd (.lf 0x66d066606150614060904540443041a040c03db01d901ad019e018101470140013a01300121011e011901030051004d00290028) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0608052f04f50470046c04530447044204370433042103c7029602830271026a02650264025a022802230215020d01ce01b4019e0149014201300129011b011200e100dd00d700d300c400bd00af003e003d) (.lf 0)) (.nd (.lf 0x679063304e804cd04bb048f02880246022e020e01fc01cb01c201bb0194018c018301800178015d013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0))) (.nd (.nd (.lf 0x23f021f01f001ef01c701b901b301a0014d0111010700f400ef00c90060005f) (.lf 0)) (.nd (.lf 0x66d0441023d01b7018c01830168015a008600560043) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x1b40112) (.lf 0)) (.nd (.lf 0x66e066a06390633062f06270626056f0567055a0497033f033c03390338032202ec02e602cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x2d002bf02be02b602a802a1023e01d8016a) (.lf 0)) (.nd (.lf 0x67a066d060a04c404b104b004990481046d0468044f03c5037401fd01d001bc0126) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d0662061f06150614046a0439042b041b040f03da01fd01f900f800f700d400cb00c00094008e008b007d0040003a003800250023) (.lf 0)) (.nd (.lf 0x386037a036f036a03690365035902c502b50282) (.lf 0))) (.nd (.nd (.lf 0x20b018a017d01530148012c00ec00e300cc00a600a2) (.lf 0)) (.nd (.lf 0x480020001b601a5017e010600da00cd009b00490042003f003c0037002a) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x5da05d905d20572005b005a005500530020) (.lf 0x16b0027)) (.nd (.lf 0x2790042) (.lf 0))) (.nd (.nd (.lf 0x67a06720671066d066806090476045404480443043d042c0416037302aa02a3029302390228021c01d901ce01ad01a8019e019d01810147013001290121011e011b010300e700db00c200bb00b100650064005e00590058005100290028) (.lf 0)) (.nd (.lf 0x56b055d0506042f042503de) (.lf 0)))) (.nd (.nd (.nd (.lf 0x5ba04df) (.lf 0)) (.nd (.lf 0x674066d060b04870452044b0441043f043004240372020001d401d101c201bf01b701880170015d0155010600e400d8009b00490043) (.lf 0))) (.nd (.nd (.lf 0x49d02d002bf02be02b602a802a101d8) (.lf 0)) (.nd (.lf 0x1d800f1) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d06080527051a04f5046c04530447044204370433042103c7029602830271026a02650264025a024d0239023802280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x66e066a06390633062f06270626055a051904dd04970338032202e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x51904dd049702e102d701ee01a4) (.lf 0)) (.nd (.lf 0x57804c30472027d00ae0049) (.lf 0)))) (.nd (.nd (.nd (.lf 0x674066d060b050104870452044b0441043f043004240372021e0219020001eb01e001d401d101cb01c201bf01bb01b701af01a201990188018001780170015d0155010600f000e400df00d800c700bf00b500ae009b0052005000490043) (.lf 0)) (.nd (.lf 0x63406210617061605ad054e053802cf02bd02b5028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x5c804d704b20353034b) (.lf 0)) (.nd (.lf 0x20201c301b500d600d400cf00ce00cb008b008a008300400023) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x61e05aa05a6059f0573052c04b4045f02ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a1027b025d025501e901d801d50175016a012700e5) (.lf 0)) (.nd (.lf 0x66e0633051904dd0497033802e102d702a4029e029c029b0297029402900232022701ee01a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x67a066d066606150614060904760470045404480443041a040c03db037301d901ad019e018101470140013a01300121011e011901030051004d00290028) (.lf 0)) (.nd (.lf 0x4150207) (.lf 0)))) (.nd (.nd (.nd (.lf 0x247014d0111010700f400ef00a0009e) (.lf 0)) (.nd (.lf 0x67a066d066606150614060904fa04760470045404480443041a040c03db037302350228021c01d901c001ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0))) (.nd (.nd (.lf 0x66d0661062a0615061404450434041c040303d103a3039d026102310229021d020b01d601c8016b0160015e01570153014a01480136012f012c0128011601130110010c0105010400ec00e300cc00c800a600a2009d00990088004e004b002d) (.lf 0)) (.nd (.lf 0x50001ea01e101b001a301800178013b0135010600f000de00c600be005200500042003f) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 112) (.lf 0)) (.nd (.lf 0x66e0633032e032002c000f8) (.lf 0))) (.nd (.nd (.lf 650) (.lf 0)) (.nd (.lf 0x676066d0665061506140608052f0470046c044704370435041d041003fa03ef03ce03c702470228021c01f801b301a101a0019e0198014d014901460142013f012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4f704dc03bd03ae02a00230) (.lf 0)) (.nd (.lf 0x66d047b046a0439022c01fd00f800f700d50041) (.lf 0))) (.nd (.nd (.lf 0x66d060804f504530447044204330421026a025a022802230215020d01ce01b4014201300129011b011200e100dd00d700d300c400bd00af003e003d) (.lf 0)) (.nd (.lf 0xab0041) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x4f2001b) (.lf 0x4e20481044f0126)) (.nd (.lf 0x60b0472045e0450043c04220305030002790278026e0260021e02000178010a010600f000e400de00d200c600be00b800b700b400ae00a8009c009b009700870052005000490042) (.lf 0))) (.nd (.nd (.lf 0x64704c60350034a031e0313030402fd) (.lf 0)) (.nd (.lf 0x676066d0608052f046c04530447044204370433042103c70228021c01b401490142011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d0661062a0615061405a4056c0561055b0554054f0544053c050704d304c9048e047c0445043a0434041c040303d103a3039d0373033d03310262026102310229021d020b01fe01d601cf01c801bd01a9016b0160015e01570153014a01480136012f012c0128011601130110010c0105010400ec00e300cc00c800af00a600a2009d00990088004e004b002d) (.lf 0)) (.nd (.lf 0x34d034602e9) (.lf 0))) (.nd (.nd (.lf 0x6540652064e05c8059e059b052304da04d704b204a904a1048404780471046f046204570456044e044d0353034b) (.lf 0)) (.nd (.lf 0x66d0661062a061506140507048e047c0445043a0434041c040303d10373033d033102620261024002310229021d020b01fe01d601cf01c8016b0160015e01570153014a0148013e0136012f012c0128011601130110010d010c0105010400ec00e300cc00c800af00ac00a600a300a2009d00990088004e004b002d) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x28c0282018b) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c050204b4045f032602ca02c802c602b402b102ad02a70281027b0275026b025d025501e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x67906780677066906640633062006130612061104ce04cd04c204ba0193018c018201800178016d016401540122011c010a010600f000de00c600be00b800b700ae00a8009c0097008d00850082008100780054005200500047002c0027) (.lf 0)) (.nd (.lf 0x57c0506042f0425) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67a066d066606150614060904fa0476045404480443041a040c03db037302350228021c01d901c001ad01a8019e019d018101470140013a01300121011e01190103010000ff00fc00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0)) (.nd (.lf 0x2b5028c0282) (.lf 0))) (.nd (.nd (.lf 0x63e0636061b061a052f04f40460030902f502eb02e50299027f027202680266022801f701e601db01da01cc019e01490142013000e100dd00af0065003e003d) (.lf 0)) (.nd (.lf 0x67906780677066d0669066406330615061406130612061104fe04f0022001f201e501bd01a9018f0185015b011d011500ee00d900d0009200900089) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67a066d066606150614060904fa04760470045404480443041a040c03db037302350228021c01d901c001ad01a8019e019d018101470140013a01300121011e01190103010000ff00fc00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0)) (.nd (.lf 0x66d0661062a061506140507048e047c0445043a0434041c040303d103a3039d0373033d033102620261024002310229021d020b01fe01d601cf01c8016b0160015e01570153014a0148013e0136012f012c0128011601130110010d010c0105010400ec00e300cc00c800af00ac00a600a300a2009d00990088004e004b002d) (.lf 0))) (.nd (.nd (.lf 0x66d060a04810475046a0451044f0449043e043b0423037401fd01d001bc0126004f) (.lf 0)) (.nd (.lf 0x2b50282) (.lf 0)))) (.nd (.nd (.nd (.lf 0x68506840683067e056605570541053a0539052a0510048a03e603c20237) (.lf 0)) (.nd (.lf 0x27d00ae) (.lf 0))) (.nd (.nd (.lf 0x63406210617061605ad058904db03a0039903940386037b037a036f03690349034303420340033603350330032f02dc02d802cf02bd02b5028c028201c4018b) (.lf 0)) (.nd (.lf 265) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x481044f) (.lf 0)) (.nd (.lf 0x5c8059e059b04d704b20353034b) (.lf 0))) (.nd (.nd (.lf 0x66d0662061f0615061404ae049604820439042b041b040f03da03a4039a0289020201fa01c901c301b501a601a4019a01970195017b0172016601520134012501230114010b00d600d400cf00ce00cb00aa00a9008c008b008a008400830080007c007b00400036003500260023) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624055604ee04cf043902d10289027c0276026c02570250022a02260213020601ec01e301c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d0661062a0615061404450434041c040303d102310229021d020b01d601c8016b0160015e01570153014a01480136012f012c0128011601130110010c0105010400ec00e300cc00c800a600a2009d00990088004e004b002d) (.lf 0)) (.nd (.lf 0x23a01d8016a) (.lf 0))) (.nd (.nd (.lf 0x59c04c004b904b804ad04ac04980485047e040703780350034a031e0313) (.lf 0)) (.nd (.lf 0x5cf05ce05cc04c304bc0488) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x60a04c404b004990481046d046a044f0324031a031702fa02f202db024b01fd01f901d00126008b00680067004f) (.lf 0)) (.nd (.lf 0x6820679066d063304cd027d00ae) (.lf 0))) (.nd (.nd (.lf 0x52005140310028701f5) (.lf 0)) (.nd (.lf 0x458042903e403b4) (.lf 0)))) (.nd (.nd (.nd (.lf 0x6540652064e05c8059e059b0590058b05860581057e05760541053905320531052805240523051b051704fc04da04d704b204a904a1048404780471046f046204570456044e044d0353034b) (.lf 0)) (.nd (.lf 0x67d067c067b04e503d603bb035a035702f702e3) (.lf 0))) (.nd (.nd (.lf 0x63304f704e903960371036703630362035e035d035c0356035503520351034e0325031f031b0315030a02d202a0023001a6) (.lf 0)) (.nd (.lf 787) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d04c30480044102880285024601cb01c201bb01b7018001700165015d015601550106009b00490043) (.lf 0)) (.nd (.lf 0x2b802b002a9) (.lf 0))) (.nd (.nd (.lf 0x644063d0632063105200514040203f003d803cc03ca03c303c00310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0)) (.nd (.lf 0x535045901c101b101a8019d013000ff00fb0051004d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x3b703af03850383034d0346030302e9) (.lf 0)) (.nd (.lf 0x4be04a8049103c5038d038201bc) (.lf 0))) (.nd (.nd (.lf 0x5850580057a0559037a0282) (.lf 0)) (.nd (.lf 0x4ce01930178016d0122011c00f000de00c600be00ae00a8008500810054005200500027) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x67d067c067b055c04e5049f0492047a04640414040103f903d603bc03bb03b603ab0387037c035a035702f702e302410221020801f401bd013e0093) (.lf 0)) (.nd (.lf 0x6720671066d0668060904fa04540443043d042c041602aa02a302930228021c01d901ce01c001ad019e01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0))) (.nd (.nd (.lf 0x675066d066306150614060b05000486044a044004310419040503dd0372020001ea01e101b601b001a501a30180017e0178013b0135010600f000e400de00da00cd00c600be009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x679063304e802880246022e020e01fc01cb01c201bb019401800178015d013c01370131011c010600f000df00c700bf00ae0086005600520050) (.lf 0)))) (.nd (.nd (.nd (.lf 0x45f01d800f100e5) (.lf 0)) (.nd (.lf 0x4ca04b304a7018d014e) (.lf 0))) (.nd (.nd (.lf 0x4d501bd0184) (.lf 0)) (.nd (.lf 0x643063c062e062d0192016b) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x5f505f305f005e605e405df0091008f0073) (.lf 0)) (.nd (.lf 0x63406210617061605ad053803a0039903940386037b037a036f036902dc02d802cf02bd02b5028c028201c4018b) (.lf 0))) (.nd (.nd (.lf 0x676066d0608052f04f50470046c04530447044204370433042103c7029602830271026a02650264025a02280223021c0215020d01ce01b4019e0149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x60005fc05d105d0024000ac) (.lf 0)))) (.nd (.nd (.nd (.lf 0x64f0640049d02d002c702bf02be02b602b402b102ad02a802a702a502a1029f0298027b01d8016a) (.lf 0)) (.nd (.lf 0x60f060d060c060901d901c101b1017701610130011e00ff00fb0051004d0029) (.lf 0))) (.nd (.nd (.lf 0x23c020301b601a50190018c0182016c0167015f0159013b013501060042003f) (.lf 0)) (.nd (.lf 0x5ee01a4) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 393) (.lf 0x53802cf01c4018b)) (.nd (.lf 580) (.lf 0))) (.nd (.nd (.lf 0x66d0661062a0615061405a4056c0561055b0554054f0544053c050704d304c9048e047c0445043a0434041c040303d103a3039d0373033d033102620261024002310229021d020b01fe01d601cf01c801bd01a9016b0160015e01570153014a0148013e0136012f012c0128011601130110010d010c0105010400ec00e300cc00c800af00ac00a600a300a2009d00990088004e004b002d) (.lf 0)) (.nd (.lf 0x63406210617061605ad053802cf02bd01c4018b) (.lf 0)))) (.nd (.nd (.nd (.lf 0x67906780677066d066906640633061506140613061206110610060e050f03a6039e026f025f020401c601ab019b01860179016e01580117010f00f000de00b600ae00a800a1007f007e007a007900470044003b003900340033003200310030002f002e002b0027) (.lf 0)) (.nd (.lf 0x66e0633023201ee01a601a4) (.lf 0))) (.nd (.nd (.lf 0x34d0346030302e9) (.lf 0)) (.nd (.lf 0x674066d060b050104870452044b0441043f04300424037201eb01e001cb01c201bb01b701af01a201800178010600f000e400df00d800c700bf009b0052005000490043) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d0608052f0470046c04530447044204370433042103c702960283027102650264022301ce01b4019e0149014201300129011b011200e100d700af) (.lf 0)) (.nd (.lf 0x66d0661062a0615061404450434041c040303d103a3039d0261024002310229021d020b01d601c8016b0160015e01570153014a0148013e0136012f012c0128011601130110010d010c0105010400ec00e300cc00c800ac00a600a300a2009d00990088004e004b002d) (.lf 0))) (.nd (.nd (.lf 0x6810680067f0679066d0633052d02f802f302f00278025f00f000ae004700340027) (.lf 0)) (.nd (.lf 0x60a04c404b004990481046d046a044f0324031a031702fa02f202db01fd01f901d00126008b00680067) (.lf 0)))) (.nd (.nd (.nd (.lf 0x56a047e031e0313030402fd02ac) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c050204b4045f032602810275026b025d025501e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x2d002bf02be02b602b402ad02a802a702a10298027b01d8) (.lf 0)) (.nd (.lf 0x20001b601a5017e010600da00cd0042003f003c0037002a) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x30402ac) (.lf 0)) (.nd (.lf 0x688066e066a06390633062f06270626055a051904e604dd049703a7033f033c03390338032202ec02e602e102d702cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x676066d0665061506140608052f04f5046c044704370435041d041003fa03ef03ce03c70269025b02530247022d022802230222021c0214020c01f801b301a101a00198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x65906580657064603fb0378036e0368031302ac) (.lf 0)))) (.nd (.nd (.nd (.lf 0x687064f064a064004ea049d032803260321031903120311030d030b030602d002ca02c802c702c602bf02be02b602b402b102ad02a802a702a502a1029f02980281027b0275026b025d0255023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x1d8016a00f1) (.lf 0))) (.nd (.nd (.lf 0x66d060b050104520441043f04300424020001eb01e001d401d101cb01c201bf01bb01b701af01a20188018001780170015d0155010600f000e400df00d800c700bf009b0052005000490043) (.lf 0)) (.nd (.lf 0x679066d063302c302b902af0278025900a8007f00470034002b0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x61e05aa05a6059f0573045f036c032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a102980281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0)) (.nd (.lf 0x693065e065d065c065b03ed0360035b03580318030f030e0307030102b202a602730267025e020701f500fd00e8) (.lf 0))) (.nd (.nd (.lf 0x66d04af04960483043901fb01ca01a601a4011400d500ab00410036) (.lf 0)) (.nd (.lf 0x66d0445024001d7016b013e010e00ed00ad00a700a4004e) (.lf 0)))) (.nd (.nd (.nd (.lf 0x2ef02df02de02d502ce02bc02bb02b3028f028b0240017a013e010e00ed00ad00a700a4) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f05730502045f036c032602ca02c802c702c602c102b702b402b102ae02ad02a802a702a502a10281027b0275026b025d02550254024e01e901d801d50175016a012700f100e5) (.lf 0))) (.nd (.nd (.lf 0x4c60350034a031e0313030402fd) (.lf 0)) (.nd (.lf 0x454018100e70065) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x235013000ff00fb0051004d004a00460022) (.lf 0)) (.nd (.lf 0x63506190618060b04720285027d00f000e400ae009b005200500049) (.lf 0))) (.nd (.nd (.lf 0x644063d0632063105200514040203f003d803cc03ca03c303c00310030f02b202ab02a60287020701f5) (.lf 0)) (.nd (.lf 0x66d04af04960483043902d1027c0276026c0257025001fb01e301ca01c501b801970169015c0143011400d500ab008b00410036) (.lf 0)))) (.nd (.nd (.nd (.lf 915) (.lf 0)) (.nd (.lf 0x33802cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x2ef02df02de02d502ce02bc02bb02b30240017a013e010e00ed00ad00a700a4) (.lf 0)) (.nd (.lf 889) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x676066d060804f5046c04530447044204370433042103c7029602830271026a02650264025a024d0239023802280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x60905bc05b605af05a104f90454040b02560236022b022801e601db01da01cc01c0019e01810130010300eb00e700dc00c300bc005900580028) (.lf 0))) (.nd (.nd (.lf 0x6540652064e05c80590058b05860581057e05760541053905320531052805240523051b051704fc04da04d704b204a904a1048404780471046f046204570456044e044d0353034b) (.lf 0)) (.nd (.lf 0x57d0566048d045d044c0347033a02f402d6) (.lf 0)))) (.nd (.nd (.nd (.lf 709) (.lf 0)) (.nd (.lf 0x66e066a06390633062f06270626056f0567055a04970338032202cb02c402ba02a4029e029d029c029b02970295029402910290028d02320227021b020101ee01ed01e201a601a4019a) (.lf 0))) (.nd (.nd (.lf 0x4f90454022801db018100eb00e700dc00c300bc006500590058) (.lf 0)) (.nd (.lf 0x66d0661062a0615061404450434041c040303d10262023101fe01cf0113010500ec00e300cc00c800af00a600a2009d00990088) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x687064f064a064004ea032803260321031903120311030d030b030602ca02c802c702c602b402b102ad02a802a702a502a1029f0281027b0275026b025d0255023a01d8016a00f1) (.lf 0)) (.nd (.lf 0x229021d016b015e0157011601100104004e004b002d) (.lf 0))) (.nd (.nd (.lf 0x3b703af03850383) (.lf 0)) (.nd (.lf 0x679063302880246022e0219020e01fc01cb01c201bb01800170015d0155013c0137011c010600ae00860056) (.lf 0)))) (.nd (.nd (.nd (.lf 0x676066d0608052f04f50470046c04530447044204370433042103c7029602830271026a02650264025a024d0239023802280223021c0215020d01ce01b4019e0149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0)) (.nd (.lf 0x481046a044f0277026d024b01fd0126004f) (.lf 0))) (.nd (.nd (.lf 0x66d066606150614060904fa04540443041a040c03db02350228021c01d901c001ad01a8019e019d018101470140013a01300121011e0119010300ff00fb00eb00e700e200db00c200c100bb00b900b100650064005e005900580051004d00290028) (.lf 0)) (.nd (.lf 0x67906780677066906640633062006130612061103a6039e0180016d0164011c010a010600b800b700ae00a8009c0097008d008500820081007800540047002c0027) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 1502) (.lf 0)) (.nd (.lf 0x2d002bf02be02b6023e01d8) (.lf 0))) (.nd (.nd (.lf 0x240013e010e00ed00ad00a700a4) (.lf 0)) (.nd (.lf 0x691068f068e068d0656065505ae0564053004d504c804930489047f047a0474047304670466045b03bc0184) (.lf 0)))) (.nd (.nd (.nd (.lf 0x642063b0629062803ac0391030302e9) (.lf 0)) (.nd (.lf 0x5970589050904db04d003b003a5037b0349034303420340033603350330032f02cf02bd01c4) (.lf 0))) (.nd (.nd (.lf 0x64f0640049d032803260321031903120311030d030b030602d002ca02c802c602bf02be02b602b402b102ad02a70281027b0275026b025d0255023a01d8016a00f1) (.lf 0)) (.nd (.lf 1119) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x6a006900620061001d) (.lf 0x158007f007e007a00790047004400340033003200310030002e002b0027)) (.nd (.lf 0x67e0510048a03e603c2) (.lf 0))) (.nd (.nd (.lf 0x43204260413024f020f020a01ad01a8019d0130010000ff00fc00fb00ea0051004d0028) (.lf 0)) (.nd (.lf 0x66d0661062a0615061404450434041c040303d10229021d020b016b015e015701530148012c01160110010400ec00e300cc00a600a2004e004b002d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x32b02c502b5028c0282) (.lf 0)) (.nd (.lf 0x4200408040703fe03fd03f503f403eb030402ac) (.lf 0))) (.nd (.nd (.lf 0x2400229021d020b018a017d016b015e015701530148013e012c01160110010d010400ec00e300cc00ac00a600a300a2004e004b002d) (.lf 0)) (.nd (.lf 0x644063d063206310594058e040203f003e803d903ca03c003b203a903a80310030f02fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x60b0472045e0450043c042202790274024a023b021e02000178016c015f014c01450120011f010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042) (.lf 0)) (.nd (.lf 0x67d067c067b066f05b905b305ac05a9059904e504e10495046103d603bb035a0357033102f702e30241) (.lf 0))) (.nd (.nd (.lf 0x50d03850383) (.lf 0)) (.nd (.lf 0x5cd0353) (.lf 0)))) (.nd (.nd (.nd (.lf 0x66d066706150614060a04810475046a044f0449043b0412040603dc03740277026d024b02340233022402180217021201fd01f901d001bc01aa01740126008b00680067004f004c004800450024) (.lf 0)) (.nd (.lf 0x414040a040003f903f803f703ee02df028f028b016b004e) (.lf 0))) (.nd (.nd (.lf 652) (.lf 0)) (.nd (.lf 0x3c503b803b1039f038c038b0380037f01bc01aa008b) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x6720671066d0668060904fa04540443043d042c041602aa02a30293022801d901ce01c001ad019e01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00590058005100290028) (.lf 0)) (.nd (.lf 0x60905c105bc05b605b405af05a104f90454040b037302cd02560228021c01e601db01da01d901cd01cc01a8019e019d018e01810130011e010300f900eb00e700e600dc00c300bc00b200650059005800290028) (.lf 0))) (.nd (.nd (.lf 684) (.lf 0)) (.nd (.lf 0x67a06720671066d0668060904fa0476045404480443043d042c04160228021c01ce01c0019e0181014701300129011b010300eb00e700e200db00c200c100bb00ba00b100650064005e0059005800510028) (.lf 0)))) (.nd (.nd (.nd (.lf 0xe70065) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a052f0460014200e100dd00af0065) (.lf 0))) (.nd (.nd (.lf 0x67d067c067b066f05b905b305ac05a90599055c04e504e1049f04950492047a04610414040103f903d603bc03bb03b603ab035a0357033102f702e302410221020801f401bd013e0093) (.lf 0)) (.nd (.lf 0x66d066b063a063006250624055604ee04cf04af0496048304390289027c0276026c02570250022a02260213020601fb01ec01e301ca01c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x63406210617061605ad054e05380397039003860384037b037a03760370036a036502cf02bd02b5028201c4018b) (.lf 0)) (.nd (.lf 0x66f063e0636061b061a0593058d04f40460030902fc02f602d402cd02cc0299027f027202680266024902280223021c01f701e601db01da01cc019e0149013000f900e600e100dd0065003e003d) (.lf 0))) (.nd (.nd (.lf 0x4f704dc03bd03ae034f) (.lf 0)) (.nd (.lf 0x22001bd01a9018f01850150011d0115) (.lf 0)))) (.nd (.nd (.nd (.lf 0x17c00f000ae) (.lf 0)) (.nd (.lf 0x644063d0632063102fe02f902f102ed02e702e402e002dd02d902b202ab02a602870228020701f500fd) (.lf 0))) (.nd (.nd (.lf 248) (.lf 0)) (.nd (.lf 0x248013b0135010600e400b800b7009b008700490042003f) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0x68b068a06890678067706690664065306500633061306120611057105680543052b04f804f704e904e404dc03cd03c403bd03ae03a10396038f0371036703630362035e035d035c0356035503520351034e0325031f031b0315030a02d202a0023001a6) (.lf 0)) (.nd (.lf 0x5bf0547053f053304ff041503ed0318030f030e030803070302030102fb02f902b202a602730267025e020701f500e8) (.lf 0))) (.nd (.nd (.lf 0x67906780677066d0669066406330615061406130612061104fe04f004ca04b304a7022001f201e501bd01a9018f018d01850150014e011d0115) (.lf 0)) (.nd (.lf 0x676066d066506150614060804f5046c044704370435041d041003fa03ef03ce0269025b02530247022d022802230222021c0214020c01f801b301a101a00198014d014901460142013f0130012a01180111010700f400ef00e100dd00d700d300c400bd00af00a5009f00650064005e005c003e003d) (.lf 0)))) (.nd (.nd (.nd (.lf 0x68b068a06890678067706690664065306500633061306120611057105680543052b04f804f704e904e403cd03c403a10396038f0371036703630362035e035d035c0356035503520351034e0325031f031b0315030a02d202a0023001a6) (.lf 0)) (.nd (.lf 0x676066d0608052f04f5046c04530447044204370433042103c7026a025a02280223021c0215020d01ce01b40149014201300129011b011200e100dd00d700d300c400bd00af00650064005e005c003e003d) (.lf 0))) (.nd (.nd (.lf 0x66d04af04960483043902570250022c01fd01fb01ca011400f800f700d500ab00410036) (.lf 0)) (.nd (.lf 0x670060705d704fa0228020a01d901c001ad01a8019d0140013a0130010000ff00fc00fb00eb00ea00e700e200db00c200c100bb00b9005900580051004d0028) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d066306150614060b04c304bc04880480044004310419040503dd0372020001e801b601a5017e010600da00cd009b00490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x65906580657064603f203ec03e203d303d003c903c603be03ba03b30378036e03680313030402fd02ac) (.lf 0))) (.nd (.nd (.lf 0x693065e065d065c065b03ed0360035b03580318030f030e0307030102b202a6025e01f5) (.lf 0)) (.nd (.lf 0x67906780677066d066906640633062c062b0615061406130612061101f101e40109010200f600f300d100b300b0008b) (.lf 0)))) (.nd (.nd (.nd (.lf 0x675066d066306150614060b050004860480044a044004310419040503dd03720248021e020001ea01e101b601b001a501a30180017e0178016c015f013b0135010600f000e400de00da00d200cd00c600be00b800b700b400ae00a8009b00870052005000490042003f003c0037002a) (.lf 0)) (.nd (.lf 0x66e02c0) (.lf 0))) (.nd (.nd (.lf 0x644063d0632063105200514035f0310028701f5) (.lf 0)) (.nd (.lf 0x1140036) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0x66d066b063a063006250624055604af0496048304390289027c0276026c02570250022a02260213020601fb01ec01e301ca01c501b801a601a4019a01970195017b017201690166015c0143013301240123011400d500ab008b00410036) (.lf 0)) (.nd (.lf 0x67a06720671066d0668060904fa04760470045404480443043d042c0416037302aa02a302930228021c01d901ce01c001ad019e01810147013001290121011e011b010300eb00e700e200db00c200c100bb00ba00b100650064005e00590058005100290028) (.lf 0))) (.nd (.nd (.lf 0x66d055604af04960483043902d10289027c0276026c02570250022c022a02260213020601fd01fb01ec01e301ca01c501b801a601a4019a01970195017b017201690166015c0143013301240123011400f800f700d500ab008b00410036) (.lf 0)) (.nd (.lf 0x590058b05860581057e05760541053905320531052805240523051b051704fc04b2) (.lf 0)))) (.nd (.nd (.nd (.lf 0x2410221020801f4013e) (.lf 0)) (.nd (.lf 295) (.lf 0))) (.nd (.nd (.lf 0x414040103d603bc03bb03b603ab03920387037c02f702e302410093) (.lf 0)) (.nd (.lf 0x61e05aa05a6059f0573052c045f01d50175012700e5) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0x66d0662061f061506140439042b041b040f03da) (.lf 0)) (.nd (.lf 0x693065e065d065c065b02730267025e020701f500fd00e8) (.lf 0))) (.nd (.nd (.lf 0x5bf050e041503ed02b202a6020700e8) (.lf 0)) (.nd (.lf 0x67906780677066906640633062006130612061104cd04c204ba03a6039e018c01820180016d0164011c010a010600b800b700ae00a8009c0097008d008500820081007800540047002c0027) (.lf 0)))) (.nd (.nd (.nd (.lf 0x4ae04960482020201fa01c900d600d400cf00ce00cb008b008a008300400023) (.lf 0)) (.nd (.lf 0x3a0039903940386037b037a036f036902dc02d802b5028c0282018b) (.lf 0))) (.nd (.nd (.lf 0x3ad022f) (.lf 0)) (.nd (.lf 0x674066d060b04870452044b0441043f04300424037200e400d8009b) (.lf 0))))))))))))
set_option maxRecDepth 100000 in
noncomputable def DU : Tr := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 24))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 8)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 31) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 30))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 24))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 28) (.lf 6))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 30) (.lf 30)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 8) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 24)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 30))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 2))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 24)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 22) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 24)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 24))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 24))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 22) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 31) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 31))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 30))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 28) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 31) (.lf 24)) (.nd (.lf 24) (.lf 28))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 28) (.lf 16)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 24))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 30))) (.nd (.nd (.lf 28) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 22) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 24))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 31) (.lf 24))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 30) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 4))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 22) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 30)) (.nd (.lf 16) (.lf 4))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 30) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 30) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 30) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 31) (.lf 24)) (.nd (.lf 16) (.lf 2))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 16)) (.nd (.lf 30) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 24))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 4) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 20) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 18) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 30) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 4) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 24)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 30))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 28))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 1))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 0) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 16)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 2))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 30)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 24)) (.nd (.lf 28) (.lf 30))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 30) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 24) (.lf 8))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 30))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 0) (.lf 4))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 30) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 30) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 16) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 30) (.lf 16)) (.nd (.lf 30) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 24)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 31) (.lf 30))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 24) (.lf 30)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 30))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 4) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 28) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 28)) (.nd (.lf 0) (.lf 2))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 30) (.lf 24)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 24) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 8) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 28) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 24) (.lf 2))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 30) (.lf 24)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 16)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 16)) (.nd (.lf 31) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 30) (.lf 31))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0)))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 24) (.lf 0)))) (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 4) (.lf 24)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 30) (.lf 4))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))) (.nd (.nd (.nd (.lf 28) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 16))) (.nd (.nd (.lf 28) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 4)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))))) (.nd (.nd (.nd (.nd (.nd (.nd (.lf 0) (.lf 24)) (.nd (.lf 0) (.lf 4))) (.nd (.nd (.lf 31) (.lf 16)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 24) (.lf 0)) (.nd (.lf 0) (.lf 0)))))) (.nd (.nd (.nd (.nd (.nd (.lf 31) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 28) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))) (.nd (.nd (.nd (.nd (.lf 16) (.lf 0)) (.nd (.lf 16) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 0) (.lf 0)))) (.nd (.nd (.nd (.lf 30) (.lf 0)) (.nd (.lf 0) (.lf 0))) (.nd (.nd (.lf 0) (.lf 0)) (.nd (.lf 24) (.lf 0))))))))))))
/-- the data -/
noncomputable def D : Dt := ⟨1683, 21, 4, 0, 1631, 17, 0x30201000303030303030303030303030303030303, DH, DR0, DR1, DT, DL, DQ, DU⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t0 : rng (D.tail 60) 54 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t1 : rng (D.tail 60) 64 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t2 : rng (D.tail 60) 30 118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t3 : rng (D.tail 60) 47 148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t4 : rng (D.tail 60) 41 195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t5 : rng (D.tail 60) 42 236 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t6 : rng (D.tail 60) 39 278 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t7 : rng (D.tail 60) 44 317 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t8 : rng (D.tail 60) 41 361 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t9 : rng (D.tail 60) 47 402 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t10 : rng (D.tail 60) 38 449 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t11 : rng (D.tail 60) 43 487 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t12 : rng (D.tail 60) 58 530 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t13 : rng (D.tail 60) 52 588 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t14 : rng (D.tail 60) 46 640 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t15 : rng (D.tail 60) 53 686 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t16 : rng (D.tail 60) 56 739 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t17 : rng (D.tail 60) 79 795 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t18 : rng (D.tail 60) 57 874 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t19 : rng (D.tail 60) 70 931 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t20 : rng (D.tail 60) 114 1001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t21 : rng (D.tail 60) 102 1115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t22 : rng (D.tail 60) 140 1217 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t23 : rng (D.tail 60) 252 1357 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t24 : rng (D.tail 60) 74 1609 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tB : D.bOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tU : rng D.tOk 1683 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem tE : rng D.eOk 21 0 = true := by decide +kernel
theorem tL (c : ℕ) (h : c < D.n) : D.tail 60 c = true := by
  have h : c < 1683 := h
  by_cases h0 : c < 54
  · exact rng_ok _ _ _ t0 c (by omega) (by omega)
  by_cases h1 : c < 118
  · exact rng_ok _ _ _ t1 c (by omega) (by omega)
  by_cases h2 : c < 148
  · exact rng_ok _ _ _ t2 c (by omega) (by omega)
  by_cases h3 : c < 195
  · exact rng_ok _ _ _ t3 c (by omega) (by omega)
  by_cases h4 : c < 236
  · exact rng_ok _ _ _ t4 c (by omega) (by omega)
  by_cases h5 : c < 278
  · exact rng_ok _ _ _ t5 c (by omega) (by omega)
  by_cases h6 : c < 317
  · exact rng_ok _ _ _ t6 c (by omega) (by omega)
  by_cases h7 : c < 361
  · exact rng_ok _ _ _ t7 c (by omega) (by omega)
  by_cases h8 : c < 402
  · exact rng_ok _ _ _ t8 c (by omega) (by omega)
  by_cases h9 : c < 449
  · exact rng_ok _ _ _ t9 c (by omega) (by omega)
  by_cases h10 : c < 487
  · exact rng_ok _ _ _ t10 c (by omega) (by omega)
  by_cases h11 : c < 530
  · exact rng_ok _ _ _ t11 c (by omega) (by omega)
  by_cases h12 : c < 588
  · exact rng_ok _ _ _ t12 c (by omega) (by omega)
  by_cases h13 : c < 640
  · exact rng_ok _ _ _ t13 c (by omega) (by omega)
  by_cases h14 : c < 686
  · exact rng_ok _ _ _ t14 c (by omega) (by omega)
  by_cases h15 : c < 739
  · exact rng_ok _ _ _ t15 c (by omega) (by omega)
  by_cases h16 : c < 795
  · exact rng_ok _ _ _ t16 c (by omega) (by omega)
  by_cases h17 : c < 874
  · exact rng_ok _ _ _ t17 c (by omega) (by omega)
  by_cases h18 : c < 931
  · exact rng_ok _ _ _ t18 c (by omega) (by omega)
  by_cases h19 : c < 1001
  · exact rng_ok _ _ _ t19 c (by omega) (by omega)
  by_cases h20 : c < 1115
  · exact rng_ok _ _ _ t20 c (by omega) (by omega)
  by_cases h21 : c < 1217
  · exact rng_ok _ _ _ t21 c (by omega) (by omega)
  by_cases h22 : c < 1357
  · exact rng_ok _ _ _ t22 c (by omega) (by omega)
  by_cases h23 : c < 1609
  · exact rng_ok _ _ _ t23 c (by omega) (by omega)
  by_cases h24 : c < 1683
  · exact rng_ok _ _ _ t24 c (by omega) (by omega)
  omega
/-- a real tape: the word left of the signal, nearest sign first -/
def su : List Lt := [.Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .S 0, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .Z, .S 0, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .P, .Z, .Z, .P, .P, .Z, .S 0, .P, .Z, .P, .Z, .Z, .P, .P, .P, .P, .S 0, .S 0, .P, .Z, .P, .P, .S 0, .S 0, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .Z, .P, .P, .Z]

/-- the states of its slips, last slip first, then the word at the left end -/
def sq : List ℕ := [1038, 47, 37, 46, 45, 37, 36, 267, 192, 169, 301, 131, 339, 261, 53, 46, 119, 138, 1503, 1502, 113, 111, 105, 27, 26, 25, 24, 23, 22, 21, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tS : Sim.go D (Sim.ev 2000 60) 2000 su sq = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tR : run 19221 = some (cf su false [.P, .Z]) := by
  have h : (match go 19221 ⟨.A, [], false, []⟩ with | none => false | some c => eqC c (cf su false [.P, .Z])) = true := by
    decide +kernel
  exact run_of _ _ h

theorem never : ∀ n, run n ≠ none :=
  Dt.never (D := D) tB tL (fun a h => rng_ok _ _ _ tU a (Nat.zero_le _) (by rw [Nat.zero_add]; exact h))
    (fun b h => rng_ok _ _ _ tE b (Nat.zero_le _) (by rw [Nat.zero_add]; exact h)) _ _ _ _ tR (Sim.go_ok tS)

end BB20

theorem OMA.solution : type_of% @OMA.S_bb6_2e20.main := BB20.never
