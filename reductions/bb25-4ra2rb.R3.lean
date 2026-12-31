import OMAStatements.S_bb25_4ra2rb
import Mathlib.Tactic
import Mathlib.Data.List.Induction
import Mathlib.Logic.Function.Iterate

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- The mass and tape argument at the end is from R2, PR #402319.
-- Credit: @PythonProgrammer77. Based on the machine statement by
-- @thatoneguy006 and the arrival transducers of @SirMacke, note 3084206.
-- A and B here record arrival from the left in that state. A single
-- column consumes the word, updates its own symbol and emits a word
-- into the next column. The pair BA is the macro arrival M in the note.
namespace OMA.R_bb25_4ra2rb_R3
open OMA.S_bb25_4ra2rb
open State Symbol

/- A single test word for each depth. At a fixed depth k all outputs
are comparable by extension. On an arithmetic progression of inputs
they are a fixed word followed by t copies of a fixed block. The
progression has step 4^k and first index 4*(4^k-1)/3. The second point
therefore detects the first letter of *any* nonempty output.

Before the last column, a dangerous prefix starts with an odd number of
A's followed by BB. Separate the immediate and delayed cases. -/

def H1 : Prop :=
  let T (a : Symbol) (w : List State) : List State :=
    List.rec (motive := fun _ : List State => Symbol → List State)
      (fun _ => []) (fun q _ g b => match b,q with
        | s1,A => g s4
        | s1,B => g s3
        | s3,A => B :: g s4
        | s3,B => A :: g s1
        | s4,A => g s1
        | s4,B => B :: A :: g s4
        | _,_ => []) w a
  let P := fun w : List State => T s4 (T s1 w.tail)
  let W := fun m : ℕ => (List.replicate m [B,B,A,B,A]).flatten
  ∀ (k : ℕ) (v : List State),
    let m := (7 * 4^(k+1) - 4) / 3
    T s1 (P^[k] (W m)).tail ≠ A :: B :: B :: v

def H2 : Prop :=
  let T (a : Symbol) (w : List State) : List State :=
    List.rec (motive := fun _ : List State => Symbol → List State)
      (fun _ => []) (fun q _ g b => match b,q with
        | s1,A => g s4
        | s1,B => g s3
        | s3,A => B :: g s4
        | s3,B => A :: g s1
        | s4,A => g s1
        | s4,B => B :: A :: g s4
        | _,_ => []) w a
  let P := fun w : List State => T s4 (T s1 w.tail)
  let W := fun m : ℕ => (List.replicate m [B,B,A,B,A]).flatten
  ∀ (k t : ℕ) (v : List State),
    let m := (7 * 4^(k+1) - 4) / 3
    T s1 (P^[k] (W m)).tail ≠ List.replicate (2*t+3) A ++ B :: B :: v

section

-- Exactly six possible actions of an input block on the three symbols.
set_option maxHeartbeats 850000 in
private lemma cube (E : Symbol → List State → Symbol) (hn : ∀ a, E a [] = a)
    (h1a : ∀ w, E s1 (A::w) = E s4 w) (h1b : ∀ w, E s1 (B::w) = E s3 w)
    (h3a : ∀ w, E s3 (A::w) = E s4 w) (h3b : ∀ w, E s3 (B::w) = E s1 w)
    (h4a : ∀ w, E s4 (A::w) = E s1 w) (h4b : ∀ w, E s4 (B::w) = E s4 w)
    (w : List State) (a : Symbol) (ha : a = s1 ∨ a = s3 ∨ a = s4) :
    E (E (E a w) w) w = E a w := by
  have forms (v : List State) :
      (E s1 v = s1 ∧ E s3 v = s3 ∧ E s4 v = s4) ∨
      (E s1 v = s3 ∧ E s3 v = s1 ∧ E s4 v = s4) ∨
      (E s1 v = s1 ∧ E s3 v = s1 ∧ E s4 v = s4) ∨
      (E s1 v = s3 ∧ E s3 v = s3 ∧ E s4 v = s4) ∨
      (E s1 v = s4 ∧ E s3 v = s4 ∧ E s4 v = s1) ∨
      (E s1 v = s4 ∧ E s3 v = s4 ∧ E s4 v = s3) := by
    induction v with
    | nil => exact .inl ⟨hn _, hn _, hn _⟩
    | cons b v ih =>
      cases b <;>
        rcases ih with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ <;>
        simp [h1a,h1b,h3a,h3b,h4a,h4b,e,f,g]
  rcases forms w with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ <;>
    rcases ha with rfl | rfl | rfl <;> simp only [e,f,g]



-- Transform a prefix and an arbitrary number of identical blocks.
-- The state after reading one block is fixed by reading two more.
private lemma pump (T : Symbol → List State → List State) (E : Symbol → List State → Symbol)
    (tn : ∀ a, T a [] = [])
    (cat : ∀ a u v, T a (u ++ v) = T a u ++ T (E a u) v)
    (catE : ∀ a u v, E a (u ++ v) = E (E a u) v)
    (cub : ∀ a w v, E (E (E (E a v) w) w) w = E (E a v) w)
    (a : Symbol) (u w : List State) :
    ∃ h r : List State, ∀ t : ℕ,
      T a (u ++ (List.replicate (1+2*t) w).flatten) =
        h ++ (List.replicate t r).flatten := by
  let z := E (E a u) w
  have fix : E z (w ++ w) = z := by rw [catE]; exact cub a w u
  refine ⟨T a u ++ T (E a u) w, T z (w ++ w), fun t => ?_⟩
  have loop (n : ℕ) : T z (List.replicate (2*n) w).flatten =
      (List.replicate n (T z (w ++ w))).flatten := by
    induction n with
    | zero => simp [tn]
    | succ n ih =>
      rw [show 2*n.succ = (2*n+1)+1 by omega, List.replicate_succ, List.replicate_succ,
        List.flatten_cons, List.flatten_cons, ← List.append_assoc, cat, fix, ih,
        List.replicate_succ, List.flatten_cons]
  rw [Nat.add_comm 1, List.replicate_succ, List.flatten_cons, cat, cat, List.append_assoc]
  rw [loop]

-- Tail may remove part of one copy. If the prefix and one copy are
-- both empty, all outputs are empty, and the same formula still holds.
private lemma dropFirst (u w : List State) (t : ℕ) :
    (u ++ (List.replicate (1+t) w).flatten).tail =
      (u ++ w).tail ++ (List.replicate t w).flatten := by
  rw [Nat.add_comm, List.replicate_succ, List.flatten_cons, ← List.append_assoc]
  cases u with
  | cons => rfl
  | nil =>
    cases w with
    | cons => rfl
    | nil => simp

private lemma stepPump (T : Symbol → List State → List State)
    (p : ∀ (a : Symbol) (u w : List State), ∃ h r : List State, ∀ t : ℕ,
      T a (u ++ (List.replicate (1+2*t) w).flatten) =
        h ++ (List.replicate t r).flatten)
    (u w : List State) :
    ∃ h r : List State, ∀ t : ℕ,
      T s4 (T s1 (u ++ (List.replicate (4+4*t) w).flatten).tail) =
        h ++ (List.replicate t r).flatten := by
  obtain ⟨i,j,hij⟩ := p s1 (u ++ w).tail w
  obtain ⟨a,b,hab⟩ := p s4 i j
  refine ⟨a,b,fun t => ?_⟩
  rw [show 4+4*t = 1+(1+2*(1+2*t)) by omega, dropFirst, hij, hab]

private lemma periods (P : List State → List State)
    (W : ℕ → List State)
    (start : ∀ m, W m = (List.replicate m [B,B,A,B,A]).flatten)
    (stepP : ∀ u w : List State, ∃ h r : List State, ∀ t : ℕ,
      P (u ++ (List.replicate (4+4*t) w).flatten) =
        h ++ (List.replicate t r).flatten) (k : ℕ) :
    ∃ (a : ℕ) (u w : List State), 3*a+4 = 4*4^k ∧ ∀ t : ℕ,
      P^[k] (W (a+4^k*t)) = u ++ (List.replicate t w).flatten := by
  induction k with
  | zero =>
    exact ⟨0, [], [B,B,A,B,A], rfl, fun t => by simp [start]⟩
  | succ k ih =>
    obtain ⟨a,u,w,ha,old⟩ := ih
    obtain ⟨h,r,next⟩ := stepP u w
    refine ⟨a+4*4^k,h,r,by rw [pow_succ]; omega, fun t => ?_⟩
    rw [show a+4*4^k+4^(k+1)*t = a+4^k*(4+4*t) by rw [pow_succ]; ring,
        Function.iterate_succ_apply',old,next]

private lemma cutoff (P : List State → List State)
    (W : ℕ → List State)
    (pre : ∀ m n : ℕ, m ≤ n → ∀ k : ℕ, ∃ v, P^[k] (W n) = P^[k] (W m) ++ v)
    (k : ℕ) (a : ℕ) (u w : List State)
    (ha : 3*a+4 = 4*4^k) (prog : ∀ t : ℕ,
      P^[k] (W (a+4^k*t)) = u ++ (List.replicate t w).flatten)
    (good : (P^[k] (W ((7*4^k-4)/3))).headD B = B) (m : ℕ) :
    (P^[k] (W m)).headD B = B := by
  have pos : 0 < 4^k := by positivity
  have hm : (7*4^k-4)/3 = a+4^k*1 := by omega
  rw [hm,prog] at good
  obtain ⟨v,hv⟩ := pre m (a+4^k*m)
    (by have := Nat.mul_le_mul_right m (show 1 ≤ 4^k by omega); omega) k
  rw [prog] at hv
  have endok : (u ++ (List.replicate m w).flatten).headD B = B := by
    cases u with
    | cons => exact good
    | nil =>
      cases m with
      | zero => rfl
      | succ m =>
        cases w with
        | nil => simp
        | cons => exact good
  rw [hv] at endok
  cases em : P^[k] (W m) with
  | nil => rfl
  | cons => rw [em] at endok; exact endok

-- In column 4 an even initial run of A's can never produce a leading A.
-- An odd run is dangerous precisely if the next two letters are both B.
private lemma classify (T : Symbol → List State → List State)
    (tn : ∀ a, T a [] = [])
    (t1a : ∀ v, T s1 (A::v) = T s4 v) (t1b : ∀ v, T s1 (B::v) = T s3 v)
    (t3a : ∀ v, T s3 (A::v) = B::T s4 v)
    (t4a : ∀ v, T s4 (A::v) = T s1 v) (t4b : ∀ v, T s4 (B::v) = B::A::T s4 v)
    (u : List State) (bad : (T s4 u).headD B ≠ B) :
    ∃ (t : ℕ) (v : List State), u = List.replicate (2*t+1) A ++ B :: B :: v := by
  induction u using List.twoStepInduction with
  | nil => simp [tn] at bad
  | singleton x => cases x <;> simp [tn,t4a,t4b] at bad
  | cons_cons x z v ih _ =>
    cases x with
    | B => simp [t4b] at bad
    | A =>
      rw [t4a] at bad
      cases z with
      | A =>
        rw [t1a] at bad
        obtain ⟨t,f,e⟩ := ih bad
        exact ⟨t+1,f,by rw [show 2*(t+1)+1 = (2*t+1)+1+1 by omega,
          List.replicate_succ,List.replicate_succ,e]; rfl⟩
      | B =>
        rw [t1b] at bad
        cases v with
        | nil => simp [tn] at bad
        | cons q f =>
          cases q with
          | B => exact ⟨0,f,rfl⟩
          | A => simp [t3a] at bad

end

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb25_4ra2rb.main := by
  intro first second
  let T (a : Symbol) (w : List State) : List State :=
    List.rec (motive := fun _ : List State => Symbol → List State)
      (fun _ => []) (fun q _ g b => match b,q with
        | s1,A => g s4
        | s1,B => g s3
        | s3,A => B :: g s4
        | s3,B => A :: g s1
        | s4,A => g s1
        | s4,B => B :: A :: g s4
        | _,_ => []) w a
  let P := fun w : List State => T s4 (T s1 w.tail)
  let W := fun m : ℕ => (List.replicate m [B,B,A,B,A]).flatten
  have t1a (v : List State) : T s1 (A::v) = T s4 v := rfl
  have t1b (v : List State) : T s1 (B::v) = T s3 v := rfl
  have t3a (v : List State) : T s3 (A::v) = B::T s4 v := rfl
  have t3b (v : List State) : T s3 (B::v) = A::T s1 v := rfl
  have t4a (v : List State) : T s4 (A::v) = T s1 v := rfl
  have t4b (v : List State) : T s4 (B::v) = B::A::T s4 v := rfl
  have tn (a : Symbol) : T a [] = [] := rfl
  have wc (m : ℕ) : W (m+1) = B::B::A::B::A::W m := by
    simp [W,List.replicate_succ]
  let E (a : Symbol) (w : List State) : Symbol :=
    List.rec (motive := fun _ : List State => Symbol → Symbol)
      (fun b => b) (fun q _ g b => match b,q with
        | s1,A => g s4
        | s1,B => g s3
        | s3,A => g s4
        | s3,B => g s1
        | s4,A => g s1
        | s4,B => g s4
        | _,_ => b) w a
  have en (a : Symbol) : E a [] = a := rfl
  have e1a (v : List State) : E s1 (A::v) = E s4 v := rfl
  have e1b (v : List State) : E s1 (B::v) = E s3 v := rfl
  have e3a (v : List State) : E s3 (A::v) = E s4 v := rfl
  have e3b (v : List State) : E s3 (B::v) = E s1 v := rfl
  have e4a (v : List State) : E s4 (A::v) = E s1 v := rfl
  have e4b (v : List State) : E s4 (B::v) = E s4 v := rfl
  have appendE (a : Symbol) (u v : List State) : E a (u ++ v) = E (E a u) v := by
    induction u generalizing a with
    | nil => rfl
    | cons q w ih =>
      cases a <;> cases q <;> first | cases v <;> rfl | exact ih _
  have appendT (a : Symbol) (u v : List State) : T a (u ++ v) = T a u ++ T (E a u) v := by
    induction u generalizing a with
    | nil => rfl
    | cons q w ih =>
      cases a <;> cases q <;> first
      | cases v <;> rfl
      | simp only [List.cons_append,t1a,t1b,t3a,t3b,t4a,t4b,e1a,e1b,e3a,e3b,e4a,e4b,ih]
  have preserves (u : List State) (a : Symbol) (ha : a = s1 ∨ a = s3 ∨ a = s4) :
      E a u = s1 ∨ E a u = s3 ∨ E a u = s4 := by
    induction u generalizing a with
    | nil => exact ha
    | cons q w ih =>
      rcases ha with rfl|rfl|rfl <;> cases q <;>
        simp only [e1a,e1b,e3a,e3b,e4a,e4b] <;> apply ih <;> simp
  have cub (a : Symbol) (w v : List State) :
      E (E (E (E a v) w) w) w = E (E a v) w := by
    by_cases good : a = s1 ∨ a = s3 ∨ a = s4
    · exact cube E en e1a e1b e3a e3b e4a e4b w _ (preserves v a good)
    · cases a <;> simp at good <;> cases v <;> cases w <;> rfl
  have stepP := stepPump T (pump T E tn appendT appendE cub)
  have pre (m n : ℕ) (le : m ≤ n) (k : ℕ) :
      ∃ v, P^[k] (W n) = P^[k] (W m) ++ v := by
    induction k with
    | zero =>
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
      exact ⟨W z,by simp only [W,Function.iterate_zero_apply,List.replicate_add,List.flatten_append]⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',hv]
      cases P^[k] (W m) with
      | nil => exact ⟨P v,rfl⟩
      | cons q w =>
        change ∃ r, T s4 (T s1 (w ++ v)) = T s4 (T s1 w) ++ r
        rw [appendT, appendT]
        exact ⟨_,rfl⟩
  have heads (m k : ℕ) : (P^[k] (W m)).headD B = B := by
    cases k with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => rw [Function.iterate_zero_apply,wc]; rfl
    | succ k =>
      obtain ⟨a,u,w,ha,hp⟩ := periods P W (fun _ => rfl) stepP (k+1)
      refine cutoff P W pre _ a u w ha hp ?_ m
      rw [Function.iterate_succ_apply']
      by_contra hn
      obtain ⟨t,v,e⟩ := classify T tn t1a t1b t3a t4a t4b _ hn
      cases t with
      | zero => exact first k v e
      | succ t =>
        rw [show 2*t.succ+1 = 2*t+3 by omega] at e
        exact second k t v e
  -- Although word length may grow, the number of B's strictly
  -- decreases through any nonempty level starting with B.
  let mass (v : List State) : ℕ :=
    v.foldr (fun q d => match q with | A => d | B => d+1) 0
  have ma (v : List State) : mass (A::v) = mass v := rfl
  have mb (v : List State) : mass (B::v) = mass v + 1 := rfl
  have bounded (w : List State) : mass (T s1 w) ≤ mass w ∧
      mass (T s3 w) ≤ mass w+1 ∧ mass (T s4 w) ≤ mass w := by
    induction w with
    | nil => exact ⟨le_rfl, Nat.le_succ _, le_rfl⟩
    | cons q v ih =>
      cases q <;> simp only [t1a,t1b,t3a,t3b,t4a,t4b,ma,mb] <;> omega
  -- A stack serves a word when successive arrivals return to the cell
  -- on their left in A. The left-side tape is arbitrary at each call.
  let serves (r : List Symbol) (w : List State) : Prop :=
    List.rec (motive := fun _ : List State => List Symbol → Prop)
      (fun _ => True) (fun q _ recNext u => ∃ v : List Symbol,
        (∀ (n : ℕ) (l : List Symbol), run n = some ⟨q,l,u.headD s0,u.tail⟩ →
          ∃ m, n < m ∧ run m = some ⟨A,l.tail,l.headD s0,v⟩) ∧ recNext v) w r
  have nil (r : List Symbol) : serves r [] := by exact True.intro
  have cons (r : List Symbol) (q : State) (w : List State) :
      serves r (q::w) ↔ ∃ v : List Symbol,
        (∀ (n : ℕ) (l : List Symbol), run n = some ⟨q,l,r.headD s0,r.tail⟩ →
          ∃ m, n < m ∧ run m = some ⟨A,l.tail,l.headD s0,v⟩) ∧ serves v w := Iff.rfl
  have lift (w : List State) (a : Symbol) (r : List Symbol)
      (good : a = s1 ∨ a = s3 ∨ a = s4)
      (hs : serves r (T a w)) : serves (a::r) w := by
    induction w generalizing a r with
    | nil => exact nil (a::r)
    | cons q v ih =>
      rw [cons]
      rcases good with rfl|rfl|rfl
      · cases q with
        | A =>
          refine ⟨s4::r, ?_, ih s4 r (by simp) hs⟩
          intro n l e
          exact ⟨n+1, by omega, by rw [run,e]; rfl⟩
        | B =>
          refine ⟨s3::r, ?_, ih s3 r (by simp) hs⟩
          intro n l e
          exact ⟨n+1, by omega, by rw [run,e]; rfl⟩
      · cases q with
        | A =>
          rw [t3a, cons] at hs
          obtain ⟨u,f,h⟩ := hs
          refine ⟨s4::u, ?_, ih s4 u (by simp) h⟩
          intro n l e
          obtain ⟨m,lt,ret⟩ := f (n+1) (s1::l) (by rw [run,e]; rfl)
          exact ⟨m+1, by omega, by rw [run,ret]; rfl⟩
        | B =>
          rw [t3b, cons] at hs
          obtain ⟨u,f,h⟩ := hs
          refine ⟨s1::u, ?_, ih s1 u (by simp) h⟩
          intro n l e
          obtain ⟨m,lt,ret⟩ := f (n+1) (s4::l) (by rw [run,e]; rfl)
          exact ⟨m+1, by omega, by rw [run,ret]; rfl⟩
      · cases q with
        | A =>
          refine ⟨s1::r, ?_, ih s1 r (by simp) hs⟩
          intro n l e
          exact ⟨n+1, by omega, by rw [run,e]; rfl⟩
        | B =>
          rw [t4b] at hs
          obtain ⟨u,f,h⟩ := hs
          change serves u (A::T s4 v) at h
          obtain ⟨t,g,h2⟩ := (cons u A (T s4 v)).mp h
          refine ⟨s4::t, ?_, ih s4 t (by simp) h2⟩
          intro n l e
          obtain ⟨m,lt,r1⟩ := f (n+1) (s2::l) (by rw [run,e]; rfl)
          obtain ⟨k,lk,r2⟩ := g (m+1) (s1::l) (by rw [run,r1]; rfl)
          exact ⟨k+1, by omega, by rw [run,r2]; rfl⟩
  -- A B arrival at the terminal 32 extends it to 1432, returning in A.
  have terminal (m k : ℕ) : serves [s3,s2] (P^[k] (W m)) := by
    suffices aux : ∀ (d j : ℕ), mass (P^[j] (W m)) ≤ d →
        serves [s3,s2] (P^[j] (W m)) from aux _ k le_rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j le
      have hd := heads m j
      cases e : P^[j] (W m) with
      | nil => exact nil [s3,s2]
      | cons q w =>
        rw [e] at hd le
        change q = B at hd
        subst q
        rw [mb] at le
        have bd : mass (T s4 (T s1 w)) ≤ mass w :=
          le_trans (bounded (T s1 w)).2.2 (bounded w).1
        have nxt := ih (mass w) (by omega) (j+1) (by
          rw [Function.iterate_succ_apply', e]
          exact bd)
        rw [Function.iterate_succ_apply',e] at nxt
        have four := lift (T s1 w) s4 [s3,s2] (by simp) nxt
        have one := lift w s1 [s4,s3,s2] (by simp) four
        refine (cons [s3,s2] B w).mpr ⟨[s1,s4,s3,s2], ?_, one⟩
        intro n l start
        refine ⟨n+7,by omega,?_⟩
        rw [run,run,run,run,run,run,run,start]
        rfl
  -- Each complete trip to the right adds a fresh 4 on the left.
  -- The required word for three more trips gains one period BBABA.
  let drive (n : ℕ) : List State := Nat.rec [] (fun _ v => B::T s4 v) n
  have ds (n : ℕ) : drive (n+1) = B :: T s4 (drive n) := rfl
  have pass (m : ℕ) (v : List State) :
      B::T s4 (W m ++ v) = W m ++ (B::T s4 v) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [wc]
      simp only [List.cons_append,t4b,t4a,t1b,t3a,ih]
  have repeat3 (m : ℕ) : drive (3*m) = W m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have atEnd : W m ++ [B,B,A,B,A] = W (m+1) := by
        unfold W
        rw [List.replicate_succ', List.flatten_append]
        simp
      rw [Nat.mul_succ,← atEnd]
      change B::T s4 (B::T s4 (B::T s4 (drive (3*m)))) = _
      rw [ih]
      have firstTrip : B::T s4 (W m) = W m ++ [B] := by
        simpa only [List.append_nil,tn] using pass m []
      rw [firstTrip,pass,pass]
  have trips (n j : ℕ) (r : List Symbol) (start : run j = some ⟨A,[],s0,r⟩)
      (good : serves r (drive n)) :
      ∃ k u, j+n ≤ k ∧ run k = some ⟨A,[],s0,u⟩ := by
    induction n generalizing j r with
    | zero => exact ⟨j,r,le_rfl,start⟩
    | succ n ih =>
      rw [ds] at good
      obtain ⟨u,f,rest⟩ := (cons r B (T s4 (drive n))).mp good
      obtain ⟨m,lt,back⟩ := f (j+1) [s1] (by rw [run,start]; rfl)
      have next : run (m+1) = some ⟨A,[],s0,s4::u⟩ := by rw [run,back]; rfl
      obtain ⟨k,t,b,e⟩ := ih (m+1) (s4::u) next (lift _ s4 u (by simp) rest)
      exact ⟨k,t,by omega,e⟩
  intro n stop
  have initial : run 3 = some ⟨A,[],s0,[s3,s2]⟩ := rfl
  have ok : serves [s3,s2] (drive (3*n)) := by
    rw [repeat3]
    exact terminal n 0
  obtain ⟨k,t,b,e⟩ := trips (3*n) 3 _ initial ok
  have halted (d : ℕ) : run (n+d) = none := by
    induction d with
    | zero => exact stop
    | succ d ih =>
      rw [← Nat.add_assoc,run,ih]
      rfl
  have late := halted (k-n)
  rw [Nat.add_sub_of_le (by omega : n ≤ k),e] at late
  cases late

end OMA.R_bb25_4ra2rb_R3

