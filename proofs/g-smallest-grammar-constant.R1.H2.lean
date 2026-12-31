import OMAReductions.R_g_smallest_grammar_constant_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Formalized with Codex for the statement by @nlhoahiep.
-- @TheBeems proposed the cutoff and literal grammar in reduction #387205.

/- One extra stack stores the output symbols of a finite scan, flagged true on the original bits and
   false on the inserted tags and terminator. One drain loop then either restores the input for the
   original program (flagged bits only), or writes the one-rule grammar (everything).
   Both passes are linear, even on malformed encodings. -/

section
open Turing Function OMA.S_g_smallest_grammar_constant

namespace GrammarPatch

/-- Letters left before the cutoff (saturating at 0), second bit of a pair, start of a number. -/
abbrev Q (n : ℕ) := Fin (n + 2) × Bool × Bool

def adv {n : ℕ} (q : Q n) (b : Bool) : Q n :=
  if q.2.1 then (q.1, false, q.2.2) else (if b then q.1 else ⟨q.1 - 1, by omega⟩, true, !b)

/-- The extra stack after the scan, starting from `a`. -/
def mark {n : ℕ} : Q n → List Bool → List (Bool × Bool) → List (Bool × Bool)
  | _, [], a => (false, false) :: (false, false) :: a
  | q, b :: x, a => mark (adv q b) x
      ((b, true) :: if !q.2.1 && q.2.2 then (true, false) :: (true, false) :: a else a)

theorem kept {n : ℕ} {β : Type} (f : Bool → β) (x : List Bool) (q : Q n) (a) :
    (((mark q x a).filter Prod.snd).map fun p => f p.1).reverse =
      ((a.filter Prod.snd).map fun p => f p.1).reverse ++ x.map f ∧
    (mark q x a).length ≤ a.length + 3 * x.length + 2 := by
  induction x generalizing q a with
  | nil => simp [mark]
  | cons b x ih =>
    rw [mark, (ih _ _).1]
    refine ⟨?_, (ih _ _).2.trans ?_⟩ <;> split <;> simp <;> omega

theorem word {n : ℕ} (w : List ℕ) (c : Fin (n + 2)) (a : List (Bool × Bool)) :
    (encodeWord w).foldl adv (c, false, true) = (⟨c - w.length, by omega⟩, false, true) ∧
    ((mark (c, false, true) (encodeWord w) a).map Prod.fst).reverse =
      (a.map Prod.fst).reverse ++ encodeGrammar [w.map Sym.t] := by
  induction w generalizing c a with
  | nil => simp [encodeWord, encodeGrammar, mark]
  | cons m w ih =>
    have h : ∀ (l : List Bool) (t : Bool),
        (l.flatMap digit ++ false :: true :: encodeWord w).foldl adv (c, false, t) =
          (encodeWord w).foldl adv (⟨c - 1, by omega⟩, false, true) ∧
        ∀ a, ((mark (c, false, t) (l.flatMap digit ++ false :: true :: encodeWord w) a).map Prod.fst).reverse =
          (a.map Prod.fst).reverse ++ (if t then [true, true] else []) ++ l.flatMap digit ++
            false :: true :: encodeGrammar [w.map Sym.t] := by
      intro l
      induction l <;> intro t <;> cases t <;> simp [digit, adv, mark, *, -List.foldl_append]
    have e : encodeWord (m :: w) = m.bits.flatMap digit ++ false :: true :: encodeWord w := by
      simp [encodeWord, encodeNat]
    rw [e, (h _ _).1, (h _ _).2]
    simp [ih _ a, encodeGrammar, encodeSym, encodeNat, Nat.sub_sub, Nat.add_comm]

variable (M : TM2ComputableAux Bool Bool) (n : ℕ)

abbrev Label := M.tm.Λ ⊕ Q n ⊕ Bool
abbrev Reg := M.tm.σ × Option (Bool × Bool)
abbrev Stacks : M.tm.K ⊕ Unit → Type := Sum.rec M.tm.Γ fun _ => Bool × Bool
abbrev Cmd := TM2.Stmt (Stacks M) (Label M n) (Reg M)

def st (S : ∀ k, List (M.tm.Γ k)) (a : List (Bool × Bool)) : ∀ k, List (Stacks M k)
  | .inl k => S k
  | .inr _ => a

theorem updOld (S a k) (v : List (M.tm.Γ k)) : update (st M S a) (.inl k) v = st M (update S k v) a := by
  funext x
  cases x <;> simp [st, update_of_ne, update_apply_of_injective _ Sum.inl_injective]

theorem updNew (S a) (b : List (Bool × Bool)) : update (st M S a) (.inr ()) b = st M S b := by
  funext x
  cases x <;> simp [st, update_of_ne]

/-- Execute the original instructions on the old stacks. -/
def carry : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Cmd M n
  | .push k f r => .push (.inl k) (fun s => f s.1) (carry r)
  | .peek k f r => .peek (.inl k) (fun s x => (f s.1 x, s.2)) (carry r)
  | .pop k f r => .pop (.inl k) (fun s x => (f s.1 x, s.2)) (carry r)
  | .load f r => .load (fun s => (f s.1, s.2)) (carry r)
  | .branch f r s => .branch (fun v => f v.1) (carry r) (carry s)
  | .goto f => .goto fun s => .inl (f s.1)
  | .halt => .halt

def scan (q : Q n) : Cmd M n :=
  let p (x : Bool × Bool) : Cmd M n → Cmd M n := .push (.inr ()) fun _ => x
  let e : Cmd M n := .push (.inr ()) (fun v => v.2.getD default)
    (.goto fun v => .inr (.inl (adv q (v.2.getD default).1)))
  .pop (.inl M.tm.k₀) (fun v o => (v.1, o.map fun c => (M.inputAlphabet c, true))) <|
    .branch (fun v => v.2.isSome)
      (if !q.2.1 && q.2.2 then p (true, false) (p (true, false) e) else e)
      (p (false, false) <| p (false, false) <| .goto fun _ => .inr (.inr (q.1 = 0)))

def drain (k : M.tm.K) (f : Bool → M.tm.Γ k) (g : Bool → Bool) (l : Label M n) (c : Cmd M n) :
    Cmd M n :=
  .pop (.inr ()) (fun v o => (v.1, o)) <| .branch (fun v => v.2.isSome)
    (.branch (fun v => g (v.2.getD default).2)
      (.push (.inl k) (fun v => f (v.2.getD default).1) (.goto fun _ => l)) (.goto fun _ => l)) c

def prog : Label M n → Cmd M n
  | .inl i => carry M n (M.tm.m i)
  | .inr (.inl q) => scan M n q
  | .inr (.inr true) =>
    drain M n _ M.inputAlphabet.symm id (.inr (.inr true)) (.goto fun _ => .inl M.tm.main)
  | .inr (.inr false) =>
    drain M n _ M.outputAlphabet.symm (fun _ => true) (.inr (.inr false)) .halt

def aug : FinTM2 :=
  have := M.tm.kFin
  have := M.tm.ΛFin
  have := M.tm.σFin
  { K := M.tm.K ⊕ Unit, k₀ := .inl M.tm.k₀, k₁ := .inl M.tm.k₁, Γ := Stacks M, Λ := Label M n,
    main := .inr (.inl (Fin.last _, false, true)), σ := Reg M,
    initialState := (M.tm.initialState, none), Γk₀Fin := M.tm.Γk₀Fin, m := prog M n }

abbrev Runs {A : Type} (f : A → Option A) (n : ℕ) (a b : A) : Prop :=
  (flip bind f)^[n] (some a) = some b

theorem rstep {A : Type} {f : A → Option A} {n : ℕ} {a b c : A} (h : f a = some b)
    (e : Runs f n b c) : Runs f (n + 1) a c :=
  (congrArg ((flip bind f)^[n]) h).trans e

theorem radd {A : Type} {f : A → Option A} {n l : ℕ} {a b c : A} (h : Runs f n a b)
    (e : Runs f l b c) : Runs f (l + n) a c := by
  rw [Runs, iterate_add_apply, h, e]

def embed (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) : TM2.Cfg (Stacks M) (Label M n) (Reg M) :=
  ⟨c.l.map .inl, (c.var, none), st M c.stk []⟩

theorem carryAux (r : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v S) :
    TM2.stepAux (carry M n r) (v, none) (st M S []) = embed M n (TM2.stepAux r v S) := by
  induction r generalizing v S with
  | branch f r s ih₁ ih₂ => cases h : f v <;> simp [carry, TM2.stepAux, h, ih₁, ih₂]
  | _ => simp [carry, TM2.stepAux, embed, st, updOld, *]

theorem carryRuns {k a b} (h : Runs (TM2.step M.tm.m) k a b) :
    Runs (TM2.step (prog M n)) k (embed M n a) (embed M n b) := by
  have e : Semiconj (Option.map (embed M n)) (flip bind (TM2.step M.tm.m))
      (flip bind (TM2.step (prog M n))) := by
    rintro (_ | ⟨_ | i, v, S⟩)
    exacts [rfl, rfl, congrArg some (carryAux M n _ v S).symm]
  exact (e.iterate_right k _).symm.trans (congrArg (Option.map _) h)

theorem scanRuns (x : List Bool) (q : Q n) (v a) :
    Runs (TM2.step (prog M n)) (x.length + 1)
      ⟨some (.inr (.inl q)), (M.tm.initialState, v),
        st M (update (fun _ => []) M.tm.k₀ (x.map M.inputAlphabet.symm)) a⟩
      ⟨some (.inr (.inr ((x.foldl adv q).1 = 0))), (M.tm.initialState, none),
        st M (fun _ => []) (mark q x a)⟩ := by
  induction x generalizing q v a with
  | nil =>
    refine rstep ?_ rfl
    simp [TM2.step, prog, scan, TM2.stepAux, mark, updOld, updNew, update_eq_self]
    simp [st]
    rfl
  | cons b x ih =>
    refine rstep ?_ (ih (adv q b) (some (b, true)) _)
    by_cases h : (!q.2.1 && q.2.2) = true <;>
      simp [TM2.step, prog, scan, TM2.stepAux, h, updOld, updNew, st]

theorem drainRuns {k f g l c} (h : prog M n l = drain M n k f g l c) (a v S) :
    Runs (TM2.step (prog M n)) (a.length + 1) ⟨some l, (M.tm.initialState, v), st M S a⟩
      (TM2.stepAux c (M.tm.initialState, none)
        (st M (update S k (((a.filter fun p => g p.2).map fun p => f p.1).reverse ++ S k)) [])) := by
  induction a generalizing v S with
  | nil =>
    refine rstep ?_ rfl
    simp [TM2.step, h, drain, TM2.stepAux, updOld, updNew, st]
  | cons p a ih =>
    refine rstep (b := ⟨some l, (M.tm.initialState, some p),
      st M (update S k (if g p.2 then f p.1 :: S k else S k)) a⟩) ?_ ?_
    · cases e : g p.2 <;> simp [TM2.step, h, drain, TM2.stepAux, e, updOld, updNew, st]
    · have := ih (some p) (update S k (if g p.2 then f p.1 :: S k else S k))
      cases e : g p.2 <;> simpa [e] using this

theorem initStk (t : FinTM2) (a) :
    initList t a = ⟨some t.main, t.initialState, update (fun _ => []) t.k₀ a⟩ := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  by_cases h : k = t.k₀
  · subst h; simp
  · simp [h]

theorem haltStk (t : FinTM2) (a) :
    haltList t a = ⟨none, t.initialState, update (fun _ => []) t.k₁ a⟩ := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  by_cases h : k = t.k₁
  · subst h; simp
  · simp [h]

theorem single (k : M.tm.K) (a) : update (fun j => ([] : List (Stacks M j))) (.inl k) a =
    st M (update (fun _ => []) k a) [] := by
  rw [← updOld]
  congr
  funext x
  cases x <;> rfl

end GrammarPatch

open GrammarPatch

theorem OMA.solution : OMA.R_g_smallest_grammar_constant_R1.H2 := by
  intro n g ⟨P, hP⟩
  let M := P.toTM2ComputableAux
  let q : Q n := (Fin.last _, false, true)
  refine ⟨fun x => if (x.foldl adv q).1 = 0 then g x else ((mark q x []).map Prod.fst).reverse,
    ⟨⟨⟨aug M n, M.inputAlphabet, M.outputAlphabet⟩, P.time + 4 * (Polynomial.X + 1), fun x => ?_⟩, ?_⟩,
    fun w hw => if_pos ?_, fun w hw => ⟨[w.map Sym.t], ?_, ⟨by simp, by simp⟩, ?_, by simp [Grammar.size]⟩⟩
  · unfold TM2OutputsInTime
    rw [initStk, Option.map_some, haltStk]
    erw [single, single]
    have s := scanRuns M n x q none []
    obtain ⟨h, hl⟩ := kept M.inputAlphabet.symm x q []
    obtain ⟨⟨k, e⟩, hk⟩ := P.outputsFun x
    by_cases z : (x.foldl adv q).1 = 0
    · have d := drainRuns M n (l := .inr (.inr true)) rfl (mark q x []) none (fun _ => [])
      rw [initStk, Option.map_some, haltStk] at e
      have c := carryRuns M n e
      simp [z] at s
      simp [TM2.stepAux, h] at d
      simp only [id, if_pos z]
      refine ⟨⟨_, radd (radd s d) c⟩, ?_⟩
      simp at hk hl ⊢; omega
    · have d := drainRuns M n (l := .inr (.inr false)) (g := fun _ => true) rfl (mark q x []) none (fun _ => [])
      simp [z] at s
      simp [TM2.stepAux] at d
      simp only [id, if_neg z, List.map_reverse, List.map_map]
      refine ⟨⟨_, radd s d⟩, ?_⟩
      simp at hl ⊢; omega
  · rintro (k | _)
    exacts [hP k, inferInstanceAs (Finite (Bool × Bool))]
  · simp [(word w _ []).1, q, Fin.ext_iff]; omega
  · have : ¬(n + 1 - w.length = 0) := by omega
    simp [(word w _ []).1, q, Fin.ext_iff, this]
    exact (word w _ []).2
  · simp [Grammar.word, Grammar.expansions, List.flatMap_map]

end
