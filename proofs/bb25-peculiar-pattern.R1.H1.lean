import OMAReductions.R_bb25_peculiar_pattern_R1

-- Step bb25-peculiar-pattern.R1.H1: when A reads 0 with a 2 on its right, the run of 2s ends in a 1.
-- Credit: @Pampasgras
-- Idea: (1) a 0 inside the tape never has a 2 on its right, so only the blank left of the tape matters;
-- (2) the first nine cells of the tape, seen from the left end, take finitely many values from step 3354 on
-- (the head can come back into them in state B only right after it left them in state B).

namespace OMA.P_bb25_peculiar_pattern_R1_H1
open OMA.S_bb25_peculiar_pattern
open State Symbol

def eqS : Symbol → Symbol → Bool
  | s0, s0 => true
  | s1, s1 => true
  | s2, s2 => true
  | s3, s3 => true
  | s4, s4 => true
  | _, _ => false

def eqQ : State → State → Bool
  | A, A => true
  | B, B => true
  | _, _ => false

/-- The first list is a prefix of the second one. -/
def pre : List Symbol → List Symbol → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => eqS a b && pre l m

def eqL : List Symbol → List Symbol → Bool
  | [], [] => true
  | a :: l, b :: m => eqS a b && eqL l m
  | _, _ => false

theorem eqS_sound {a b : Symbol} (h : eqS a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [eqS] at h

theorem eqQ_sound {a b : State} (h : eqQ a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [eqQ] at h

theorem pre_sound : ∀ {l m : List Symbol}, pre l m = true → ∃ t, m = l ++ t
  | [], m, _ => ⟨m, rfl⟩
  | _ :: _, [], h => by simp [pre] at h
  | a :: l, b :: m, h => by
    simp only [pre, Bool.and_eq_true] at h
    obtain ⟨t, rfl⟩ := pre_sound h.2
    exact ⟨t, by rw [eqS_sound h.1]; rfl⟩

theorem eqL_sound : ∀ {l m : List Symbol}, eqL l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h
  | a :: l, b :: m, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [eqS_sound h.1, eqL_sound h.2]

/-- The first nine cells with the head on them (or on the blank left of them). The right side is only a prefix. -/
def tab : List Cfg :=
  [⟨A, [], s0, [s2, s2, s2, s2, s2, s1, s1, s1, s1]⟩,
   ⟨A, [], s1, [s2, s1, s1, s1, s1, s2, s2, s0]⟩,
   ⟨A, [], s1, [s2, s1, s1, s1, s1, s2, s2, s2]⟩,
   ⟨A, [], s3, [s2, s2, s2, s2, s1, s1, s1, s1]⟩,
   ⟨A, [s1], s3, [s1, s1, s1, s1, s2, s2, s0]⟩,
   ⟨A, [s1], s3, [s1, s1, s1, s1, s2, s2, s2]⟩,
   ⟨A, [s1], s4, [s2, s1, s1, s1, s2, s2, s0]⟩,
   ⟨A, [s1], s4, [s2, s1, s1, s1, s2, s2, s2]⟩,
   ⟨A, [s3], s3, [s2, s2, s2, s1, s1, s1, s1]⟩,
   ⟨A, [s3], s4, [s1, s2, s1, s2, s2, s1, s1]⟩,
   ⟨A, [s3, s1], s2, [s1, s1, s1, s2, s2, s0]⟩,
   ⟨A, [s3, s1], s2, [s1, s1, s1, s2, s2, s2]⟩,
   ⟨A, [s4, s1], s3, [s1, s1, s1, s2, s2, s0]⟩,
   ⟨A, [s4, s1], s3, [s1, s1, s1, s2, s2, s2]⟩,
   ⟨A, [s4, s1], s4, [s2, s1, s1, s2, s2, s0]⟩,
   ⟨A, [s4, s1], s4, [s2, s1, s1, s2, s2, s2]⟩,
   ⟨A, [s3, s3], s1, [s2, s1, s2, s2, s1, s1]⟩,
   ⟨A, [s3, s3], s3, [s2, s2, s1, s1, s1, s1]⟩,
   ⟨A, [s4, s3], s2, [s2, s1, s2, s2, s1, s1]⟩,
   ⟨A, [s3, s4, s1], s2, [s1, s1, s2, s2, s0]⟩,
   ⟨A, [s3, s4, s1], s2, [s1, s1, s2, s2, s2]⟩,
   ⟨A, [s4, s4, s1], s3, [s1, s1, s2, s2, s0]⟩,
   ⟨A, [s4, s4, s1], s3, [s1, s1, s2, s2, s2]⟩,
   ⟨A, [s4, s4, s1], s4, [s2, s1, s2, s2, s0]⟩,
   ⟨A, [s4, s4, s1], s4, [s2, s1, s2, s2, s2]⟩,
   ⟨A, [s3, s3, s3], s3, [s2, s1, s1, s1, s1]⟩,
   ⟨A, [s3, s3, s3], s4, [s1, s1, s2, s1, s1]⟩,
   ⟨A, [s2, s4, s3], s1, [s1, s1, s2, s2, s0]⟩,
   ⟨A, [s2, s4, s3], s1, [s1, s1, s2, s2, s2]⟩,
   ⟨A, [s2, s4, s3], s3, [s1, s2, s2, s1, s1]⟩,
   ⟨A, [s3, s4, s4, s1], s2, [s1, s2, s2, s0]⟩,
   ⟨A, [s3, s4, s4, s1], s2, [s1, s2, s2, s2]⟩,
   ⟨A, [s4, s4, s4, s1], s3, [s1, s2, s2, s0]⟩,
   ⟨A, [s4, s4, s4, s1], s3, [s1, s2, s2, s2]⟩,
   ⟨A, [s4, s4, s4, s1], s4, [s2, s2, s2, s0]⟩,
   ⟨A, [s4, s4, s4, s1], s4, [s2, s2, s2, s2]⟩,
   ⟨A, [s3, s3, s3, s3], s1, [s1, s2, s1, s1]⟩,
   ⟨A, [s3, s3, s3, s3], s3, [s1, s1, s1, s1]⟩,
   ⟨A, [s4, s3, s3, s3], s2, [s1, s2, s1, s1]⟩,
   ⟨A, [s3, s2, s4, s3], s2, [s2, s2, s1, s1]⟩,
   ⟨A, [s3, s4, s4, s4, s1], s2, [s2, s2, s0]⟩,
   ⟨A, [s3, s4, s4, s4, s1], s2, [s2, s2, s2]⟩,
   ⟨A, [s4, s4, s4, s4, s1], s3, [s2, s2, s0]⟩,
   ⟨A, [s4, s4, s4, s4, s1], s3, [s2, s2, s2]⟩,
   ⟨A, [s4, s4, s4, s4, s1], s4, [s1, s2, s1]⟩,
   ⟨A, [s3, s3, s3, s3, s3], s2, [s1, s1, s1]⟩,
   ⟨A, [s2, s4, s3, s3, s3], s2, [s2, s1, s1]⟩,
   ⟨A, [s2, s3, s2, s4, s3], s1, [s2, s2, s0]⟩,
   ⟨A, [s2, s3, s2, s4, s3], s1, [s2, s2, s2]⟩,
   ⟨A, [s2, s3, s2, s4, s3], s3, [s2, s1, s1]⟩,
   ⟨A, [s3, s4, s4, s4, s4, s1], s1, [s2, s1]⟩,
   ⟨A, [s3, s4, s4, s4, s4, s1], s3, [s2, s0]⟩,
   ⟨A, [s3, s4, s4, s4, s4, s1], s3, [s2, s2]⟩,
   ⟨A, [s4, s4, s4, s4, s4, s1], s2, [s2, s1]⟩,
   ⟨A, [s2, s3, s3, s3, s3, s3], s2, [s1, s1]⟩,
   ⟨A, [s3, s2, s3, s2, s4, s3], s3, [s1, s1]⟩,
   ⟨A, [s3, s2, s3, s2, s4, s3], s4, [s2, s1]⟩,
   ⟨A, [s3, s3, s4, s4, s4, s4, s1], s3, [s0]⟩,
   ⟨A, [s3, s3, s4, s4, s4, s4, s1], s3, [s2]⟩,
   ⟨A, [s3, s3, s4, s4, s4, s4, s1], s4, [s1]⟩,
   ⟨A, [s2, s4, s4, s4, s4, s4, s1], s1, [s1]⟩,
   ⟨A, [s2, s4, s4, s4, s4, s4, s1], s3, [s1]⟩,
   ⟨A, [s3, s3, s2, s3, s2, s4, s3], s2, [s1]⟩,
   ⟨A, [s4, s3, s2, s3, s2, s4, s3], s3, [s1]⟩,
   ⟨A, [s4, s3, s2, s3, s2, s4, s3], s4, [s2]⟩,
   ⟨A, [s3, s3, s3, s4, s4, s4, s4, s1], s1, []⟩,
   ⟨A, [s3, s3, s3, s4, s4, s4, s4, s1], s3, []⟩,
   ⟨A, [s4, s3, s3, s4, s4, s4, s4, s1], s2, []⟩,
   ⟨A, [s3, s2, s4, s4, s4, s4, s4, s1], s2, []⟩,
   ⟨A, [s3, s4, s3, s2, s3, s2, s4, s3], s2, []⟩,
   ⟨A, [s4, s4, s3, s2, s3, s2, s4, s3], s3, []⟩,
   ⟨A, [s4, s4, s3, s2, s3, s2, s4, s3], s4, []⟩,
   ⟨B, [s1], s2, [s2, s2, s2, s2, s1, s1, s1]⟩,
   ⟨B, [s3], s2, [s1, s1, s1, s1, s2, s2, s0]⟩,
   ⟨B, [s3], s2, [s1, s1, s1, s1, s2, s2, s2]⟩,
   ⟨B, [s4, s1], s2, [s2, s2, s2, s1, s1, s1]⟩,
   ⟨B, [s4, s3], s1, [s1, s1, s1, s2, s2, s0]⟩,
   ⟨B, [s4, s3], s1, [s1, s1, s1, s2, s2, s2]⟩,
   ⟨B, [s4, s4, s1], s2, [s2, s2, s1, s1, s1]⟩,
   ⟨B, [s3, s3, s3], s2, [s1, s2, s2, s1, s1]⟩,
   ⟨B, [s4, s4, s4, s1], s2, [s2, s1, s1, s1]⟩,
   ⟨B, [s4, s3, s3, s3], s1, [s2, s2, s1, s1]⟩,
   ⟨B, [s3, s2, s4, s3], s1, [s1, s2, s2, s0]⟩,
   ⟨B, [s3, s2, s4, s3], s1, [s1, s2, s2, s2]⟩,
   ⟨B, [s4, s4, s4, s4, s1], s2, [s1, s1, s1]⟩,
   ⟨B, [s3, s3, s3, s3, s3], s1, [s2, s1, s1]⟩,
   ⟨B, [s4, s4, s4, s4, s4, s1], s1, [s1, s1]⟩,
   ⟨B, [s3, s2, s3, s2, s4, s3], s2, [s2, s0]⟩,
   ⟨B, [s3, s2, s3, s2, s4, s3], s2, [s2, s2]⟩,
   ⟨B, [s3, s3, s4, s4, s4, s4, s1], s2, [s1]⟩,
   ⟨B, [s4, s3, s2, s3, s2, s4, s3], s2, [s0]⟩,
   ⟨B, [s4, s3, s2, s3, s2, s4, s3], s2, [s2]⟩,
   ⟨B, [s4, s3, s2, s3, s2, s4, s3], s4, [s1]⟩,
   ⟨B, [s3, s3, s3, s4, s4, s4, s4, s1], s3, []⟩,
   ⟨B, [s4, s3, s3, s4, s4, s4, s4, s1], s1, []⟩,
   ⟨B, [s3, s2, s4, s4, s4, s4, s4, s1], s1, []⟩,
   ⟨B, [s4, s4, s3, s2, s3, s2, s4, s3], s0, []⟩,
   ⟨B, [s4, s4, s3, s2, s3, s2, s4, s3], s2, []⟩,
   ⟨B, [s4, s4, s3, s2, s3, s2, s4, s3], s4, []⟩]

/-- The first nine cells, read from right to left, while the head is to the right of them. -/
def away : List (List Symbol) :=
  [[s3, s3, s3, s3, s4, s4, s4, s4, s1],
   [s2, s4, s3, s3, s4, s4, s4, s4, s1],
   [s2, s3, s2, s4, s4, s4, s4, s4, s1],
   [s3, s4, s4, s3, s2, s3, s2, s4, s3],
   [s4, s4, s4, s3, s2, s3, s2, s4, s3]]

/-- Those among them that the head has just left in state B. -/
def awayB : List (List Symbol) :=
  [[s3, s3, s3, s3, s4, s4, s4, s4, s1],
   [s4, s4, s4, s3, s2, s3, s2, s4, s3]]

def inTab (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) : Bool :=
  tab.any fun e => eqQ e.q q && (eqS e.h h && (eqL e.l l && pre e.r r))

def isB : State → Bool
  | A => false
  | B => true

def closed (e : Cfg) : Bool :=
  match table e.q e.h with
  | none => true
  | some (b, false, q) => inTab q e.l.tail (e.l.headD s0) (b :: e.r)
  | some (b, true, q) =>
    match e.r with
    | a :: r => inTab q (b :: e.l) a r
    | [] => away.any (eqL (b :: e.l)) && (!isB q || awayB.any (eqL (b :: e.l)))

/-- A block of 2s and then a 1. -/
def block : List Symbol → Bool
  | s2 :: r => block r
  | s1 :: _ => true
  | _ => false

def safe (q : State) (h : Symbol) (r : List Symbol) : Bool :=
  match q, h, r with
  | A, s0, s2 :: r => block r
  | _, _, _ => true

theorem block_sound : ∀ {r : List Symbol} (u : List Symbol), block r = true →
    ∃ k : ℕ, ∃ t : List Symbol, r ++ u = List.replicate k s2 ++ s1 :: t
  | [], _, h => by simp [block] at h
  | a :: r, u, h => by
    cases a <;> simp only [block, reduceCtorEq] at h
    · exact ⟨0, r ++ u, rfl⟩
    · obtain ⟨k, t, e⟩ := block_sound u h
      exact ⟨k + 1, t, by rw [List.replicate_succ, List.cons_append, List.cons_append, e]⟩

theorem tab_closed : tab.all closed = true := by decide +kernel

theorem tab_safe : tab.all (fun e => safe e.q e.h e.r && !(e.r.isEmpty && e.l.isEmpty)) = true := by
  decide +kernel

theorem away_back : away.all (fun w => !w.isEmpty && inTab A w.tail (w.headD s0) []) = true := by
  decide +kernel

theorem awayB_back : awayB.all (fun w => inTab B w.tail (w.headD s0) []) = true := by decide +kernel

/-- The first steps, run one by one: no violation, and the last tape is in the table. -/
def walk : ℕ → Cfg → Bool
  | 0, c => inTab c.q c.l c.h c.r
  | n + 1, c => safe c.q c.h c.r &&
    match step c with
    | none => false
    | some d => walk n d

/-- From this step on the head and the first nine cells are in the table. -/
abbrev T0 : ℕ := 3354

theorem walk_start : walk T0 ⟨A, [], s0, []⟩ = true := by decide +kernel

theorem pre_append : ∀ {l m : List Symbol} (t : List Symbol), pre l m = true → pre l (m ++ t) = true
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp [pre] at h
  | a :: l, b :: m, t, h => by
    simp only [pre, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, pre_append t h.2⟩

theorem inTab_append {q : State} {l r : List Symbol} {h : Symbol} (t : List Symbol)
    (H : inTab q l h r = true) : inTab q l h (r ++ t) = true := by
  simp only [inTab, List.any_eq_true, Bool.and_eq_true] at H ⊢
  obtain ⟨e, he, h1, h2, h3, h4⟩ := H
  exact ⟨e, he, h1, h2, h3, pre_append t h4⟩

theorem inTab_sound {q : State} {l r : List Symbol} {h : Symbol} (H : inTab q l h r = true) :
    ∃ r' t, r = r' ++ t ∧ (⟨q, l, h, r'⟩ : Cfg) ∈ tab := by
  simp only [inTab, List.any_eq_true, Bool.and_eq_true] at H
  obtain ⟨⟨q', l', h', r'⟩, he, h1, h2, h3, h4⟩ := H
  obtain ⟨t, rfl⟩ := pre_sound h4
  obtain rfl := eqQ_sound h1
  obtain rfl := eqS_sound h2
  obtain rfl := eqL_sound h3
  exact ⟨r', t, rfl, he⟩

theorem mem_of_any {w : List Symbol} {L : List (List Symbol)} (H : L.any (eqL w) = true) : w ∈ L := by
  rw [List.any_eq_true] at H
  obtain ⟨x, hx, e⟩ := H
  rw [eqL_sound e]
  exact hx

/-- No 0 in the list is followed by a 2. -/
def gapless : List Symbol → Prop
  | [] => True
  | a :: r => (a = s0 → r.headD s0 ≠ s2) ∧ gapless r

/-- What holds for the tape at every step. -/
def Tape (c : Cfg) : Prop :=
  s0 ∉ c.l ∧ s3 ∉ c.r ∧ gapless c.r ∧ (c.h = s0 → c.r.headD s0 = s2 → c.l = []) ∧
    (c.q = B → c.h = s3 → c.r.headD s0 = s1)

theorem tape_step {c d : Cfg} (hc : Tape c) (hs : step c = some d) : Tape d := by
  obtain ⟨q, l, h, r⟩ := c
  obtain ⟨hl, hr, hg, hh, hb⟩ := hc
  have tl : s0 ∉ l.tail := fun u => hl (List.mem_of_mem_tail u)
  have tr : s3 ∉ r.tail := fun u => hr (List.mem_of_mem_tail u)
  have tg : gapless r.tail := by
    cases r with
    | nil => trivial
    | cons a r => exact hg.2
  have h3 : r.headD s0 ≠ s3 := by
    cases r with
    | nil => simp
    | cons a r => exact fun e => hr (List.mem_cons.mpr (Or.inl e.symm))
  have h2 : r.headD s0 = s0 → r.tail.headD s0 ≠ s2 := by
    cases r with
    | nil => simp
    | cons a r => exact hg.1
  have l0 : l.headD s0 = s0 → l.tail = [] := by
    cases l with
    | nil => simp
    | cons a l => exact fun e => (hl (List.mem_cons.mpr (Or.inl e.symm))).elim
  cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
  · exact ⟨by simp [hl], tr, tg, fun a b => (h2 a b).elim, fun _ a => (h3 a).elim⟩
  · exact ⟨by simp [hl], tr, tg, fun a b => (h2 a b).elim, fun _ a => (h3 a).elim⟩
  · exact ⟨tl, by simp [hr], ⟨by simp, hg⟩, fun a _ => l0 a, by simp⟩
  · exact ⟨tl, by simp [hr], ⟨by simp, hg⟩, fun a _ => l0 a, by simp⟩
  · exact ⟨by simp [hl], tr, tg, fun a b => (h2 a b).elim, by simp⟩
  · exact ⟨tl, by simp [hr], ⟨by simp, hg⟩, fun a _ => l0 a, fun _ _ => rfl⟩
  · exact ⟨by simp [hl], tr, tg, fun a b => (h2 a b).elim, by simp⟩
  · exact ⟨by simp [hl], tr, tg, fun a b => (h2 a b).elim, fun _ a => (h3 a).elim⟩
  · have e : r.headD s0 = s1 := hb rfl rfl
    exact ⟨tl, by simp [hr], ⟨fun _ => by rw [e]; simp, hg⟩, fun a _ => l0 a, by simp⟩

/-- The head is in the first nine cells in a listed way, or to the right of nine listed cells. -/
def Near (c : Cfg) : Prop :=
  inTab c.q c.l c.h c.r = true ∨
    ∃ x w, c.l = x ++ w ∧ w ∈ away ∧ (x = [] → c.q = B → c.h = s0 → w ∈ awayB)

theorem near_step {c d : Cfg} (ht : Tape c) (hc : Near c) (hs : step c = some d) : Near d := by
  obtain ⟨q, l, h, r⟩ := c
  rcases hc with hc | ⟨x, w, hl, hw, hB⟩
  · obtain ⟨r', t, hr, he⟩ := inTab_sound hc
    change r = r' ++ t at hr
    subst hr
    have cl := List.all_eq_true.mp tab_closed _ he
    unfold closed at cl
    unfold step at hs
    dsimp only at cl hs
    rcases hT : table q h with _ | ⟨b, dir, q'⟩
    · simp [hT] at hs
    · rw [hT] at cl hs
      cases dir
      · simp only [Option.some.injEq] at hs
        subst hs
        exact Or.inl (inTab_append t cl)
      · simp only [Option.some.injEq] at hs
        subst hs
        cases r' with
        | cons a r' => exact Or.inl (inTab_append t cl)
        | nil =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at cl
          refine Or.inr ⟨[], b :: l, rfl, mem_of_any cl.1, fun _ hq _ => ?_⟩
          change q' = B at hq
          subst hq
          rcases cl.2 with f | f
          · simp [isB] at f
          · exact mem_of_any f
  · change l = x ++ w at hl
    subst hl
    have back := List.all_eq_true.mp away_back w hw
    simp only [Bool.and_eq_true] at back
    have right (q' : State) (b : Symbol) (h' : Symbol) (r' : List Symbol) :
        Near ⟨q', b :: (x ++ w), h', r'⟩ := Or.inr ⟨b :: x, w, rfl, hw, by simp⟩
    have left (q' : State) (b : Symbol) (hq : q' = A ∨ q = B ∧ h = s0) :
        Near ⟨q', (x ++ w).tail, (x ++ w).headD s0, b :: r⟩ := by
      cases x with
      | cons a x =>
        refine Or.inr ⟨x, w, rfl, hw, fun _ _ e => ?_⟩
        change a = s0 at e
        exact (ht.1 (List.mem_cons.mpr (Or.inl e.symm))).elim
      | nil =>
        rcases hq with rfl | ⟨h1, h2⟩
        · exact Or.inl (inTab_append (b :: r) back.2)
        · cases q'
          · exact Or.inl (inTab_append (b :: r) back.2)
          · exact Or.inl (inTab_append (b :: r) (List.all_eq_true.mp awayB_back w (hB rfl h1 h2)))
    cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
    · exact right _ _ _ _
    · exact right _ _ _ _
    · exact left _ _ (Or.inl rfl)
    · exact left _ _ (Or.inl rfl)
    · exact right _ _ _ _
    · exact left _ _ (Or.inr ⟨rfl, rfl⟩)
    · exact right _ _ _ _
    · exact right _ _ _ _
    · exact left _ _ (Or.inl rfl)

theorem run_succ {n : ℕ} {d : Cfg} (h : run (n + 1) = some d) : ∃ c, run n = some c ∧ step c = some d := by
  rw [run] at h
  exact Option.bind_eq_some_iff.mp h

theorem tape_run : ∀ (n : ℕ) (c : Cfg), run n = some c → Tape c
  | 0, c, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp, trivial, by simp, by simp⟩
  | n + 1, d, h => by
    obtain ⟨c, hc, hs⟩ := run_succ h
    exact tape_step (tape_run n c hc) hs

theorem walk_sound : ∀ (n m : ℕ) (c : Cfg), run m = some c → walk n c = true →
    (∀ k < n, ∀ d, run (m + k) = some d → safe d.q d.h d.r = true) ∧
      ∀ d, run (m + n) = some d → Near d
  | 0, m, c, hc, hw => by
    refine ⟨by simp, fun d hd => ?_⟩
    rw [Nat.add_zero, hc, Option.some.injEq] at hd
    subst hd
    exact Or.inl hw
  | n + 1, m, c, hc, hw => by
    simp only [walk, Bool.and_eq_true] at hw
    cases hs : step c with
    | none => simp [hs] at hw
    | some e =>
      rw [hs] at hw
      have he : run (m + 1) = some e := by rw [run, hc]; exact hs
      obtain ⟨a, b⟩ := walk_sound n (m + 1) e he hw.2
      refine ⟨fun k hk d hd => ?_, fun d hd => b d (by rw [← hd]; congr 1; omega)⟩
      cases k with
      | zero =>
        rw [Nat.add_zero, hc, Option.some.injEq] at hd
        subst hd
        exact hw.1
      | succ k => exact a k (by omega) d (by rw [← hd]; congr 1; omega)

theorem near_run (k : ℕ) : ∀ d, run (T0 + k) = some d → Near d := by
  induction k with
  | zero =>
    intro d hd
    exact (walk_sound T0 0 _ rfl walk_start).2 d (by rw [Nat.zero_add]; exact hd)
  | succ k ih =>
    intro d hd
    obtain ⟨c, hc, hs⟩ := run_succ hd
    exact near_step (tape_run _ c hc) (ih c hc) hs

end OMA.P_bb25_peculiar_pattern_R1_H1

open OMA.P_bb25_peculiar_pattern_R1_H1 OMA.S_bb25_peculiar_pattern State Symbol in
theorem OMA.solution : OMA.R_bb25_peculiar_pattern_R1.H1 := by
  intro n l r h
  rcases Nat.lt_or_ge n T0 with hn | hn
  · have s := (walk_sound T0 0 _ rfl walk_start).1 n hn _ (by rw [Nat.zero_add]; exact h)
    simpa using block_sound [] (show block r = true from s)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hl : l = [] := (tape_run _ _ h).2.2.2.1 rfl rfl
    subst hl
    rcases near_run k _ h with hc | ⟨x, w, hx, hw, _⟩
    · obtain ⟨r', t, hr, he⟩ := inTab_sound hc
      have s := List.all_eq_true.mp tab_safe _ he
      change s2 :: r = r' ++ t at hr
      cases r' with
      | nil => simp at s
      | cons a r' =>
        rw [List.cons_append, List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [Bool.and_eq_true] at s
        exact block_sound t (show block r' = true from s.1)
    · change ([] : List Symbol) = x ++ w at hx
      have hw0 : w = [] := (List.append_eq_nil_iff.mp hx.symm).2
      subst hw0
      have b := List.all_eq_true.mp away_back [] hw
      simp at b
