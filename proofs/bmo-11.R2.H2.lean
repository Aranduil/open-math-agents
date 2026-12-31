import OMAReductions.R_bmo_11_R2

/-!
An exact length simulation for Beaver Math Olympiad problem 11.

Each ordinary token rotates through three phases, passing one call to
the suffix per full turn. The fourth token doubles the call count.
We keep the intermediate state after the leading zero has changed to
one, so the argument works even for a nondeterministic relation.
-/

open OMA.S_bmo_11
open OMA.S_bmo_11.Symbol renaming s0 → O, s1 → I

namespace WordPaths

private abbrev Tape := List Symbol

private def block (r : Tape) : Tape := I :: O :: I :: O :: r
private def mark (r : Tape) : Tape := I :: O :: r

private def digit (t : ℕ) (r : Tape) : Tape :=
  if t = 0 then O :: I :: O :: r else if t = 1 then I :: I :: O :: r
  else if t = 2 then I :: O :: O :: r else block r

private def word (w : List ℕ) : Tape := w.foldr digit [I]

private def path (F : Tape → Tape → Prop) : ℕ → Tape → Tape → Prop
  | 0, r, s => r = s
  | n + 1, r, s => ∃ u, F r u ∧ path F n u s

private structure Rules (F : Tape → Tape → Prop) : Prop where
  start : F [I] [O,I,O,I]
  pair : F [I,I] [I]
  triple : F [I,O,I] (block [O,I,O,I])
  zero : ∀ r, F (O :: r) (I :: r)
  ones : ∀ r, F (I :: I :: r) (mark r)
  turn : ∀ r s, F r s → F (I :: O :: O :: r) (O :: I :: O :: s)
  twice : ∀ r s t, F r s → F s t → F (block r) (block t)
  jump : ∀ r, F (I :: O :: I :: I :: O :: r) (block (I :: r))

variable {F : Tape → Tape → Prop}

private theorem prepend {n m : ℕ} {r s u : Tape}
    (e : m = n + 1) (h : F r s) (p : path F n s u) : path F m r u := by
  subst m
  exact ⟨s, h, p⟩

private theorem doublePath (R : Rules F) (m : ℕ) {r s : Tape}
    (h : path F (2*m) r s) : path F m (block r) (block s) := by
  induction m generalizing r with
  | zero =>
    change r = s at h
    exact congrArg block h
  | succ m ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨a, ha, b, hb, p⟩ := h
    exact ⟨block b, R.twice r a b ha hb, ih p⟩

private theorem rotate (R : Rules F) (m t : ℕ) (ht : t < 3) {r s : Tape}
    (h : path F ((m+t)/3) r s) :
    path F m (digit t r) (digit ((m+t)%3) s) := by
  induction m generalizing t r with
  | zero =>
    rw [show (0+t)/3 = 0 by omega] at h
    rw [show (0+t)%3 = t by omega]
    exact congrArg (digit t) h
  | succ m ih =>
    rcases t with _ | _ | t
    · rw [show m.succ + 0 = m + 1 by omega] at h ⊢
      exact ⟨_, R.zero _, ih 1 (by decide) h⟩
    · rw [show m.succ + 1 = m + 2 by omega] at h ⊢
      exact ⟨_, R.ones _, ih 2 (by decide) h⟩
    · have et : t = 0 := by omega
      subst t
      rw [show (m.succ + 2)/3 = (m+0)/3 + 1 by omega] at h
      rw [show (m.succ + 2)%3 = (m+0)%3 by omega]
      obtain ⟨u, hu, p⟩ := h
      exact ⟨_, R.turn r u hu, ih 0 (by decide) p⟩

variable {d : ℕ → List ℕ}

private theorem seed (R : Rules F) (dz : d 0 = [])
    (ds : ∀ n, d (n+1) = n%3 :: d (n/3)) (n : ℕ) :
    path F n [I] (word (d n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [dz]; rfl
    | succ m =>
      rw [ds]
      exact ⟨_, R.start, rotate R m 0 (by decide) (ih (m/3) (by omega))⟩

private def budget (w : List ℕ) : ℕ × ℕ :=
  w.foldr (fun t (p : ℕ × ℕ) =>
    let (a,b) := p
    if t=0 then (3*a,1) else if t=1 then (b/2,2)
    else if t=2 then ((b-1)/2,3*b) else (a/2,3*a+3)) (0,2)

private def scan (d : ℕ → List ℕ) (w : List ℕ) : ℕ → ℕ → List ℕ :=
  w.foldr (fun t (f : ℕ → ℕ → List ℕ) c m =>
    let T := fun i n => n%3 :: f i (n/3)
    if c=2 then
      if t=0 then T 2 (m+2) else if t=1 then 3::f 1 (2*m-1)
      else if t=2 then 3::f 1 (2*m) else 3::f 2 (2*m)
    else if c=1 then
      if t<2 then 3::f 0 (2*(m-(t+1))) else if t=2 then T 1 m else T 2 m
    else if t<3 then T 0 (m+t) else 3::f 0 (2*m))
    (fun c m => if c=2 then 3::d (2*m-1) else if c=1 then d (m-2) else d m)

private structure Simulation (F : Tape → Tape → Prop) (d : ℕ → List ℕ)
    (w : List ℕ) : Prop where
  pos : 1 ≤ (budget w).2
  bare : ∀ m, path F m (word w) (word (scan d w 0 m))
  after : ∀ m, (budget w).2 ≤ m →
    path F (m-1) (I :: word w) (word (scan d w 1 m))
  marked : ∀ m, (budget w).1 < m →
    path F m (mark (word w)) (word (scan d w 2 m))

private theorem leadingZero (R : Rules F) {w : List ℕ} (ih : Simulation F d w)
    (m : ℕ) (hm : (budget w).2 ≤ m) :
    path F m (O :: word w) (word (scan d w 1 m)) := by
  have := ih.pos
  exact prepend (by omega) (R.zero _) (ih.after m hm)

private theorem emptySim (R : Rules F) (dz : d 0 = [])
    (ds : ∀ n, d (n+1) = n%3 :: d (n/3)) : Simulation F d [] := by
  constructor
  · exact Nat.le_succ 1
  · exact seed R dz ds
  · intro m hm
    change 2 ≤ m at hm
    exact prepend (by omega) R.pair (seed R dz ds (m-2))
  · intro m hm
    change 0 < m at hm
    have tail (n : ℕ) : path F n [O,I,O,I] (word (d (n+1))) := by
      rw [ds]
      exact rotate R n 0 (by decide) (seed R dz ds (n/3))
    change path F m [I,O,I] (block (word (d (2*m-1))))
    rw [show 2*m-1 = 2*(m-1)+1 by omega]
    exact prepend (by omega) R.triple (doublePath R (m-1) (tail _))

private theorem simulate (R : Rules F) (dz : d 0 = [])
    (ds : ∀ n, d (n+1) = n%3 :: d (n/3)) (w : List ℕ) :
    Simulation F d w := by
  induction w with
  | nil => exact emptySim R dz ds
  | cons t w ih =>
    have hp := ih.pos
    rcases t with _ | _ | _ | t
    · constructor
      · exact Nat.le_refl 1
      · intro m
        exact rotate R m 0 (by decide) (ih.bare _)
      · intro m _
        exact doublePath R (m-1) (ih.bare _)
      · intro m hm
        change 3 * (budget w).1 < m at hm
        exact rotate R m 2 (by decide) (ih.marked ((m+2)/3) (by omega))
    · constructor
      · exact Nat.le_succ 1
      · intro m
        exact rotate R m 1 (by decide) (ih.bare _)
      · intro m hm
        change 2 ≤ m at hm
        exact prepend (by omega) (R.ones _) (doublePath R (m-2) (ih.bare _))
      · intro m hm
        change (budget w).2 / 2 < m at hm
        have p := ih.after (2*m-1) (by omega)
        rw [show 2*m-1-1 = 2*(m-1) by omega] at p
        exact prepend (by omega) (R.jump _) (doublePath R (m-1) p)
    · constructor
      · change 1 ≤ 3 * (budget w).2
        omega
      · intro m
        exact rotate R m 2 (by decide) (ih.bare _)
      · intro m hm
        change 3 * (budget w).2 ≤ m at hm
        have p := rotate R (m-1) 1 (by decide)
          (leadingZero R ih ((m-1+1)/3) (by omega))
        rw [show m-1+1 = m by omega] at p
        exact p
      · intro m hm
        change ((budget w).2 - 1) / 2 < m at hm
        exact doublePath R m (leadingZero R ih (2*m) (by omega))
    · constructor
      · change 1 ≤ 3 * (budget w).1 + 3
        omega
      · intro m
        exact doublePath R m (ih.bare _)
      · intro m hm
        change 3 * (budget w).1 + 3 ≤ m at hm
        have p := rotate R (m-1) 1 (by decide)
          (ih.marked ((m-1+1)/3) (by omega))
        rw [show m-1+1 = m by omega] at p
        exact p
      · intro m hm
        change (budget w).1 / 2 < m at hm
        exact doublePath R m (ih.marked (2*m) (by omega))

end WordPaths

open WordPaths

theorem OMA.solution : OMA.R_bmo_11_R2.H2 := by
  intro d dz ds A S D E W F h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ w hw
  have R : Rules F := ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  obtain ⟨a, ha, b, hb, c, hc, e, he, g, hg, z, hz, last⟩ :=
    (simulate R dz ds w).marked 6 hw
  change z = word (scan d w 2 6) at last
  subst z
  exact ⟨a, b, c, e, g, ha, hb, hc, he, hg, hz⟩
