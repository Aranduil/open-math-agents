import OMAStatements.S_bb25_4ra2rb
import Mathlib.Tactic

-- Credit: @PythonProgrammer77. Based on the machine statement by
-- @thatoneguy006 and the arrival transducers of @SirMacke, note 3084206.
-- A and B here record arrival from the left in that state. A single
-- column consumes the word, updates its own symbol and emits a word
-- into the next column. The pair BA is the macro arrival M in the note.
namespace OMA.R_bb25_4ra2rb_R2
open OMA.S_bb25_4ra2rb
open State Symbol

-- Only two prefix classes can produce a leading A at the next level.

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
  ∀ (m k : ℕ) (v : List State), P^[k] (W m) = B::B::v →
    (P (B::B::v)).headD B = B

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
  ∀ (m k : ℕ) (v : List State), P^[k] (W m) = B::A::A::v →
    (P (B::A::A::v)).headD B = B

set_option maxHeartbeats 1600000 in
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
  have heads (m k : ℕ) : (P^[k] (W m)).headD B = B := by
    induction k with
    | zero => cases m with
      | zero => rfl
      | succ m => rw [Function.iterate_zero_apply,wc]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases e : P^[k] (W m) with
      | nil => rfl
      | cons q t =>
        rw [e] at ih
        change q = B at ih
        subst q
        cases t with
        | nil => rfl
        | cons u v =>
          cases u with
          | B => exact first m k v e
          | A =>
            cases v with
            | nil => rfl
            | cons z w =>
              cases z with
              | A => exact second m k w e
              | B => rfl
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

end OMA.R_bb25_4ra2rb_R2
