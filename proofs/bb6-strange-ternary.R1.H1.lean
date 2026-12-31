import OMAReductions.R_bb6_strange_ternary_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_bb6_strange_ternary_R1_H1

open OMA.S_bb6_strange_ternary

abbrev Str := Stream' Symbol
def blank : Str := .const .s0
def rblk (s : Str) : Str := [.s0,.s0,.s0,.s1] ++ₛ s
def lblk (s : Str) : Str := [.s0,.s1,.s1,.s1] ++ₛ s
abbrev Tape := State × Symbol × Str × Str
def mk (q : State) (l r : Str) : Tape := (q, r.head, l, r.tail)
def tstep (c : Tape) : Option Tape :=
  (table c.1 c.2.1).map fun (b, d, q) =>
    if d then mk q (.cons b c.2.2.1) c.2.2.2 else (q, c.2.2.1.head, c.2.2.1.tail, .cons b c.2.2.2)
def view (c : Cfg) : Tape := (c.q, c.h, c.l ++ₛ blank, c.r ++ₛ blank)

theorem get_eq (l : List Symbol) : (fun i => l[i]?.getD .s0 : Str) = l ++ₛ blank := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Stream'.cons_append_stream, ← ih]; ext i; cases i <;> rfl

theorem view_empty (b : List Symbol) : view ⟨.C, [], b.headD .s0, b.tail⟩ = mk .C blank (b ++ₛ blank) := by
  cases b <;> rfl

theorem semi : Function.Semiconj (Option.map view) (·.bind step) (·.bind tstep) := fun o => by
  rcases o with _ | ⟨q, l, h, r⟩
  · rfl
  cases q <;> cases h <;> cases l <;> cases r <;> rfl

def atom (x : ℕ) : List Symbol :=
  if x = 0 then [.s0] else if x = 1 then [.s1] else (List.replicate (x - 1) [.s0,.s0,.s0,.s1]).flatten

def stream (l : List ℕ) : Str := l.flatMap atom ++ₛ blank

theorem stream_cons (a : ℕ) (l : List ℕ) : stream (a :: l) = atom a ++ₛ stream l :=
  Stream'.append_append_stream _ _ _

theorem stream_run (n : ℕ) (l : List ℕ) : stream ((n+2) :: l) = rblk^[n+1] (stream l) := by
  rw [stream_cons]
  change (List.replicate (n+1) [Symbol.s0,.s0,.s0,.s1]).flatten ++ₛ stream l = _
  induction n+1 with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem stream_two (n : ℕ) (l : List ℕ) :
    stream ((n+2) :: l) = rblk (stream (if n+2 = 2 then l else (n+2-1) :: l)) := by
  cases n
  · exact stream_run _ _
  · exact (stream_run _ _).trans ((Function.iterate_succ_apply' _ _ _).trans (congrArg rblk (stream_run _ _).symm))

def lstack : List ℕ → Str
  | [] => [.s0,.s1,.s1] ++ₛ blank
  | (n+2) :: l => lblk^[n+1] (lstack l)
  | _ :: l => .cons .s1 (lstack l)

def Reach (a b : Tape) : Prop := ∃ k, (·.bind tstep)^[k+1] (some a) = some b

theorem Reach.pre {a b c : Tape} (h' : Reach b c) (h : Reach a b) : Reach a c := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  exact ⟨n+1+m, by rw [← h', ← h]; exact Function.iterate_add_apply _ (n+1) (m+1) _⟩

theorem d_run (n : ℕ) (l r : Str) : Reach (mk .D l (rblk^[n+1] r)) (mk .D (lblk^[n+1] l) r) := by
  induction n generalizing l with
  | zero => exact ⟨3, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply' rblk]
    exact .pre (ih (lblk l)) ⟨3, rfl⟩

def turn (c : Bool) (l r : Str) : Tape := mk .C (if c then .cons .s1 l else l) (.cons .s1 r)

theorem c_run (c : Bool) (n : ℕ) (l r : Str) : Reach (turn c (lblk^[n+1] l) r) (turn c l (rblk^[n+1] r)) := by
  have one (l r : Str) : Reach (turn c (lblk l) r) (turn c l (rblk r)) := by
    cases c
    exacts [⟨5, rfl⟩, ⟨7, rfl⟩]
  induction n generalizing r with
  | zero => exact one _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply' lblk]
    exact .pre (ih (rblk r)) (one _ _)

def fwd (m : ℕ) (l r : List ℕ) : Tape :=
  mk ([.D,.E,.A,.B].getD m .F) ([[],[.s1],[.s1,.s1],[.s1,.s1,.s1]].getD m [.s1,.s1] ++ₛ lstack l) (stream r)

end OMA.P_bb6_strange_ternary_R1_H1

open OMA.S_bb6_strange_ternary OMA.P_bb6_strange_ternary_R1_H1 in
theorem OMA.solution : OMA.R_bb6_strange_ternary_R1.H1 :=
by
  delta OMA.R_bb6_strange_ternary_R1.H1
  intro p u g f w s v e x y c hs hv
  have P (l) : stream l = .cons (if (p l).1 then .s1 else .s0) (stream (p l).2) := by
    rcases l with _ | ⟨(_ | _ | n), r⟩
    exacts [Stream'.const_eq _, rfl, rfl, stream_two n r]
  have U (m l) : stream (u m l) = rblk^[m+1] (stream l) := by
    rcases l with _ | ⟨(_ | _ | k), r⟩
    iterate 3 exact stream_run _ _
    change stream ((k+2+m+1) :: r) = rblk^[m+1] _
    rw [stream_run k, ← Function.iterate_add_apply, show k+2+m+1 = m+1+(k+1)+1 by omega]
    exact stream_run _ _
  have G (a l) : stream (g a l) = stream (a :: l) := by
    rcases a with _ | _ | n
    · simp [g]
      split_ifs with h h'
      · subst h; exact Stream'.const_eq _
      · rw [← List.take_append_drop 3 l, h']; exact U _ _
      · rfl
    · rfl
    · exact (U _ _).trans (stream_run _ _).symm
  have N (l) : stream (l.foldr g []) = stream l := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (G _ _).trans (by rw [stream_cons, ih, ← stream_cons])
  have Y (l : List ℕ) : ∀ c r, Reach (turn c (lstack l) (stream r))
      (mk .C blank (stream (let z := l.foldl w (c, r); if z.1 then 0::0::1::2::z.2 else 0::2::z.2))) := by
    induction l with
    | nil => intro c r; cases c; exacts [⟨5, rfl⟩, ⟨11, rfl⟩]
    | cons a l ih =>
      intro c r
      rcases a with _ | _ | n
      iterate 2
        cases c
        exact ih true r
        exact .pre (ih false (0::0::r)) ⟨1, rfl⟩
      exact .pre (ih c ((n+2)::r)) (by rw [stream_run]; exact c_run c n (lstack l) (stream r))
  have Q (xs : List ℕ) : ∃ K, xs.foldr f ([], fun q => some (q.2, if q.1 = 4 then [1] else [0,1])) = (xs, K) ∧
      ∀ m ≤ 4, ∀ l lt rt, K (m, l) = some (lt, rt) → Reach (fwd m l xs) (turn true (lstack lt) (stream rt)) := by
    induction xs with
    | nil =>
      refine ⟨_, rfl, fun m hm l lt rt h => ?_⟩
      cases Option.some.inj h
      interval_cases m
      exacts [⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    | cons a rest ih =>
      obtain ⟨K, hK, ih⟩ := ih
      refine ⟨_, congrArg (f a) hK, fun m hm l lt rt h => ?_⟩
      rcases a with _ | _ | n
      iterate 2
        interval_cases m <;> first
          | exact .pre (ih _ (by omega) _ _ _ h) ⟨0, rfl⟩
          | (cases Option.some.inj h; first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)
          | cases h
      · interval_cases m
        · exact .pre (ih 0 (by omega) ((n+2)::l) _ _ h) (by unfold fwd; rw [stream_run]; exact d_run _ _ _)
        all_goals
          cases Option.some.inj h
          unfold fwd
          rw [stream_two]
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  obtain ⟨k, hk⟩ : Reach (mk .C blank (stream x)) (mk .C blank (stream y)) := by
    rw [P x, P (p x).2, P (p (p x).2).2]
    simp only [s] at hs
    split_ifs at hs with a b
    all_goals
      simp at a b
      rw [a.1, a.2, b]
    · cases hs
      rw [N]
      exact ⟨7, rfl⟩
    · obtain ⟨⟨lt, rt⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨K, hK, ih⟩ := Q (p (p (p x).2).2).2
      rw [hK] at hf
      rw [N]
      exact .pre (.pre (Y _ _ _) (ih 0 (by omega) [] _ _ hf)) ⟨2, rfl⟩
  have V : v = view := by
    funext c
    simp only [view, ← get_eq]
    rfl
  have E (x) : e x = mk .C blank (stream x) := (congrFun V _).trans (view_empty (x.flatMap atom))
  rw [← E x, ← hv, V] at hk
  obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 ((semi.iterate_right (k+1) (some c)).trans hk)
  exact ⟨k+1, by omega, d, hd, by rw [E y, V, h]⟩
