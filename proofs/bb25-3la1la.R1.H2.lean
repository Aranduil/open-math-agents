import OMAReductions.R_bb25_3la1la_R1

/-!
# No escape into the counter in the 3LA1LA sweep model
Credit: @mikkolaaks0
A local invariant tracks the *end* of an all-false word. In particular,
a left-moving B escaping from a B call would force a particular end bit
determined by the length. The previous AA sweep forbids exactly this.
For the opposite parity the same test applies to the tail.
No claim is made here about termination inside the word (H1).
The word model is the reduction's own: its private definitions are reached by unification.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/bb25-3la1la.R1.lean
-- Credit: @Pampasgras, following the sweep interpretation of @SirMacke and @survexman.

/-- All letters are false and the end bit is true exactly at even lengths. -/
def Z : List Bool → Bool → Prop
  | [], e => e = true
  | b :: w, e => b = false ∧ Z w (!e)

def M (w v : List Bool) : Prop :=
  min w.length 2 ≤ min v.length 2

theorem lft {a b : Bool} {w v : List Bool} (h : M w v) : M (a :: w) (b :: v) := by
  simp [M] at *
  omega

def Aok (w : List Bool) (e : Bool) : Option ((List Bool × Bool) ⊕ ℕ) → Prop
  | none => True
  | some (.inr _) => w.head? = some true ∧ Z w.tail e
  | some (.inl (v,d)) => M w v ∧ v ≠ [] ∧ (w ≠ [] → ¬Z v d) ∧ (v.head? = some true ∧ Z v.tail d → Z (false :: w) e)

def Bok (w : List Bool) (e : Bool) : Option ((List Bool × Bool) ⊕ ℕ) → Prop
  | none => True
  | some (.inr _) => Z w e
  | some (.inl (v,d)) => M w v ∧ ¬Z v (!d) ∧ (2 ≤ w.length → ¬Z v.tail d)

def good (k : ℕ) : List Bool × Bool → Prop
  | (w, e) => 2 ≤ w.length ∧ ¬Z (if k % 2 = 0 then w else w.tail) e

theorem OMA.solution : OMA.R_bb25_3la1la_R1.H2 := by
  intro k w e c hr
  show (?S : _ → _ → _ → _) k w e ≠ _
  have next : ∀ k w e, good k (w, e) → ∀ p, ?S k w e = some p → Sum.elim (good (k+1)) (fun _ => False) p := by
    intro k w e ⟨hl, hn⟩ p h
    change ite (k % 2 = 0) ((?P : _ → _ → _ → _ → _) (2 * w.length + 16) w e true) ?Q = _ at h
    have sound : ∀ f w e, Aok w e (?P f w e false) ∧ Bok w e (?P f w e true) := by
      intro f
      induction f with
      | zero => exact fun _ _ => ⟨trivial, trivial⟩
      | succ f ih =>
        intro w e
        refine ⟨?_, ?_⟩ <;> obtain _ | ⟨_ | _, u⟩ := w <;> (conv => rhs; whnf)
        · cases e <;> (conv => rhs; whnf) <;> simp [Aok, M, Z]
        · simp [Aok, M, Z]
        · have hb := (ih u e).2
          split <;> rename_i h <;> rw [h] at hb
          · exact ⟨lft hb.1, by simp, fun _ hz => hb.2.1 hz.2, by simp⟩
          · exact ⟨rfl, hb⟩
          · trivial
        · cases e <;> (conv => rhs; whnf) <;> simp [Bok, M, Z]
        · have ha := (ih u e).1
          split <;> try trivial
          rename_i v d h
          rw [h] at ha
          have ha' := (ih v d).1
          split <;> rename_i h' <;> rw [h'] at ha'
          · have hno := ha'.2.2.1 ha.2.1
            exact ⟨lft (Nat.le_trans ha.1 ha'.1), by simpa [Z] using hno, fun _ => hno⟩
          · exact ha.2.2.2 ha'
          · trivial
        · have ha := (ih u e).1
          split <;> rename_i h <;> rw [h] at ha
          · refine ⟨lft ha.1, by simp [Z], fun hl => ha.2.2.1 ?_⟩
            rintro rfl
            simp at hl
          · split
            · exact ⟨Nat.min_le_right _ _, fun h => (nomatch h.2.1), fun _ h => (nomatch h.1)⟩
            · trivial
          · trivial
    split at h
    · rw [if_pos ‹_›] at hn
      have hb := (sound (2 * w.length + 16) w e).2
      rw [h] at hb
      obtain ⟨v,d⟩ | c := p
      · exact ⟨by simp [Bok, M] at hb; omega, by rw [if_neg (by omega)]; exact hb.2.2 hl⟩
      · exact hn hb
    · rw [if_neg ‹_›] at hn
      have ha := (sound (2 * w.length + 16) w e).1
      split at h
      · rename_i v d h'
        rw [h'] at ha
        have ha' := (sound (2 * v.length + 16) v d).1
        rw [h] at ha'
        obtain ⟨t,b⟩ | c' := p
        · exact ⟨by simp [Aok, M] at ha ha'; omega, by rw [if_pos (by omega)]; exact ha'.2.2.1 ha.2.1⟩
        · apply hn
          obtain _ | ⟨q,u⟩ := w
          · simp at hl
          · have hz := ha.2.2.2 ha'
            simp [Z] at hz
            exact hz.2
      · rename_i hne
        rw [h] at ha
        obtain ⟨v,d⟩ | c := p
        · exact (hne _ _ h).elim
        · exact hn ha.2
  refine next k w e ?_ _
  induction k generalizing w e with
  | zero =>
    cases hr
    simp [good, Z]
  | succ k ih =>
    conv at hr => lhs; whnf
    split at hr <;> try cases hr
    rename_i u b h
    split at hr <;> cases hr
    rename_i hs
    exact next k u b (ih u b h) _ hs
