import OMAReductions.R_bb25_sideway_spikes_R2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Function.Iterate

/-!
# Sideway Spikes: a finite right boundary for the deep return

Credit: @mikkolaaks0
Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
We use the nearest-first frame convention in @PythonProgrammer77's
reduction #403051, following the aligned pairs of @csjune and the
milestones of @kkvirani. The statement is by @thatoneguy006.

A cut is a suffix from the table below. Departures from a cut only
need to be checked with the head on the first symbol of a table word.
The two numbers give the return times in states A and B. The local
check stops before inspecting any part of the unknown left context.
The induction proves a restriction at every reachable right edge.
-/
namespace OMA.R_bb25_sideway_spikes_R2_H2_R1
open OMA.S_bb25_sideway_spikes State Symbol

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
private theorem edge (t : ℕ) (l : List Symbol) (at_t : run t = some ⟨A,l,s0,[]⟩) (ne : l ≠ []) :
    (s0::s2::[] <+: l) ∨ ([s0,s4,s0,s2] <+: l) ∨
    ([s0,s4,s0,s4,s0,s2] <+: l) ∨
    ([s0,s4,s0,s4,s0,s0,s0,s2] <+: l) ∨
    ([s0,s4,s0,s4,s0,s0,s0,s4] <+: l) ∨
    ([s0,s4,s0,s4,s0,s4,s0,s0] <+: l) ∨
    ([s0,s4,s0,s4,s0,s4,s0,s2] <+: l) ∨
    ([s0,s4,s0,s4,s0,s4,s0,s4] <+: l) := by
  let W : List (List Symbol × ℕ × ℕ) := [
    ([s2,s2,s2,s2,s3,s3], 37, 1),
    ([s2,s2,s2,s3,s3,s2], 15, 1),
    ([s2,s2,s2,s3,s3,s3], 35, 1),
    ([s2,s2,s3,s2,s2,s3], 9, 1),
    ([s2,s2,s3,s2,s3,s3], 9, 1),
    ([s2,s2,s3,s3,s2,s3], 36, 1),
    ([s2,s2,s3,s3,s3,s2], 13, 1),
    ([s2,s2,s3,s3,s3,s3], 35, 1),
    ([s2,s3,s2,s2,s3,s2], 15, 1),
    ([s2,s3,s2,s2,s3,s3], 35, 1),
    ([s2,s3,s2,s3,s3,s2], 15, 1),
    ([s2,s3,s2,s3,s3,s3], 33, 1),
    ([s2,s3,s3,s2,s2,s3], 9, 1),
    ([s2,s3,s3,s2,s3,s2], 9, 1),
    ([s2,s3,s3,s2,s3,s3], 9, 1),
    ([s2,s3,s3,s3,s2,s3], 34, 1),
    ([s2,s3,s3,s3,s3,s2], 13, 1),
    ([s2,s3,s3,s3,s3,s3], 33, 1),
    ([s3,s2,s2,s2,s3,s3], 3, 16),
    ([s3,s2,s2,s3,s2,s3], 3, 11),
    ([s3,s2,s2,s3,s3,s2], 3, 16),
    ([s3,s2,s2,s3,s3,s3], 3, 15),
    ([s3,s2,s3,s2,s2,s3], 3, 16),
    ([s3,s2,s3,s2,s3,s3], 3, 16),
    ([s3,s2,s3,s3,s2,s3], 3, 11),
    ([s3,s2,s3,s3,s3,s2], 3, 16),
    ([s3,s2,s3,s3,s3,s3], 3, 14),
    ([s3,s3,s2,s2,s3,s2], 13, 5),
    ([s3,s3,s2,s2,s3,s3], 35, 5),
    ([s3,s3,s2,s3,s2,s3], 34, 5),
    ([s3,s3,s2,s3,s3,s2], 13, 5),
    ([s3,s3,s2,s3,s3,s3], 33, 5),
    ([s3,s3,s3,s2,s2,s3], 7, 15),
    ([s3,s3,s3,s2,s3,s2], 7, 16),
    ([s3,s3,s3,s2,s3,s3], 7, 14),
    ([s3,s3,s3,s3,s2,s3], 34, 9),
    ([s3,s3,s3,s3,s3,s2], 11, 14),
    ([s3,s3,s3,s3,s3,s3], 33, 13),
    ([s2,s2,s2,s3,s2,s3,s2], 23, 1),
    ([s2,s3,s2,s2,s2,s3,s2], 23, 1),
    ([s2,s3,s2,s3,s2,s3,s2], 23, 1),
    ([s3,s2,s2,s2,s2,s3,s2], 3, 16),
    ([s3,s2,s2,s3,s2,s3,s2], 3, 10),
    ([s3,s3,s2,s2,s2,s3,s2], 21, 4),
    ([s3,s3,s2,s3,s2,s3,s2], 21, 4),
    ([s2,s2,s2,s3,s2,s3,s2,s3], 38, 1),
    ([s2,s3,s2,s2,s2,s3,s2,s3], 38, 1),
    ([s2,s3,s2,s3,s2,s3,s2,s3], 36, 1),
    ([s3,s2,s2,s2,s2,s3,s2,s3], 3, 3),
    ([s3,s2,s2,s3,s2,s3,s2,s3], 3, 3),
    ([s3,s3,s2,s2,s2,s3,s2,s3], 38, 3),
    ([s3,s3,s2,s3,s2,s3,s2,s3], 36, 3)]
  let code : Symbol → ℕ
    | s0 => 0
    | s1 => 1
    | s2 => 2
    | s3 => 3
    | s4 => 4
  let ends := fun r : List Symbol => W.any fun p => p.1.map code == r.map code
  let ok : List Symbol → Bool
    | s0::s2::_ | s0::s4::s0::s2::_ | s0::s4::s0::s4::s0::s2::_ => true
    | s0::s4::s0::s4::s0::s0::s0::s2::_ | s0::s4::s0::s4::s0::s0::s0::s4::_ => true
    | s0::s4::s0::s4::s0::s4::s0::s0::_ | s0::s4::s0::s4::s0::s4::s0::s2::_
    | s0::s4::s0::s4::s0::s4::s0::s4::_ => true
    | _ => false
  let check := fun n => Nat.rec (motive := fun _ => Cfg → Bool)
    (fun c => ends c.r) (fun _ f c =>
      (match c.q,c.h,c.r with
        | A,s0,[] => ok c.l
        | _,_,_ => true) &&
      (match table c.q c.h with
        | none => false
        | some (b,true,q) => f ⟨q,b::c.l,c.r.headD s0,c.r.tail⟩
        | some (b,false,q) => match c.l with
          | [] => ends (b::c.r)
          | x::xs => f ⟨q,xs,x,b::c.r⟩)) n
  have cert : (W.all fun p => match p.1 with
      | [] => false
      | x::r => check p.2.1 ⟨A,[],x,r⟩ && check p.2.2 ⟨B,[],x,r⟩) = true := by
    rfl

  have inj (a b : Symbol) (h : code a = code b) : a = b := by
    cases a <;> cases b <;> simp [code] at h <;> rfl
  have enter (q : State) (x : Symbol) (r : List Symbol)
      (e : ends (x::r) = true) : ∃ n, check n ⟨q,[],x,r⟩ = true := by
    obtain ⟨⟨w,i,j⟩,hw,same⟩ := List.any_eq_true.mp e
    have eq : w = x::r := List.map_injective_iff.mpr (fun _ _ => inj _ _) (eq_of_beq same)
    subst w
    have both : (check i ⟨A,[],x,r⟩ && check j ⟨B,[],x,r⟩) = true :=
      List.all_eq_true.mp cert _ hw
    cases q
    · exact ⟨i,(Bool.and_eq_true_iff.mp both).1⟩
    · exact ⟨j,(Bool.and_eq_true_iff.mp both).2⟩
  let cut := fun r : List Symbol => ∃ u v, r = u ++ v ∧ ends v = true
  let I := fun c : Cfg => cut c.r ∨ ∃ k p z, c.l = p ++ z ∧
    check (k+1) ⟨c.q,p,c.h,c.r⟩ = true
  have cover (q : State) (p : List Symbol) (x : Symbol) (r z : List Symbol)
      (n : ℕ) (h : check n ⟨q,p,x,r⟩ = true) : I ⟨q,p++z,x,r⟩ := by
    cases n with
    | zero => exact Or.inl ⟨[],r,rfl,h⟩
    | succ k => exact Or.inr ⟨k,p,z,rfl,h⟩
  have forward (c d : Cfg) (s : step c = some d) (ic : I c) : I d := by
    rcases c with ⟨q,l,x,r⟩
    change (match table q x with
      | none => none
      | some (b,true,p) => some (Cfg.mk p (b::l) (r.headD s0) r.tail)
      | some (b,false,p) => some (Cfg.mk p l.tail (l.headD s0) (b::r))) = some d at s
    cases m : table q x with
    | none => rw [m] at s; contradiction
    | some a =>
      rcases a with ⟨b,di,y⟩
      rw [m] at s
      rcases ic with ⟨u,v,ev,hv⟩ | ⟨k,p,z,ep,hp⟩
      · change r = u ++ v at ev
        subst r
        cases di with
        | false =>
          obtain rfl := Option.some.inj s
          exact .inl ⟨b::u,v,rfl,hv⟩
        | true =>
          obtain rfl := Option.some.inj s
          cases u with
          | cons a u => exact .inl ⟨u,v,rfl,hv⟩
          | nil =>
            cases v with
            | nil => exact (Bool.false_ne_true hv).elim
            | cons a v =>
              obtain ⟨n,h⟩ := enter y a v hv
              exact cover y [] a v (b::l) n h
      · change l = p ++ z at ep
        subst l
        have h := (Bool.and_eq_true_iff.mp hp).2
        change (match table q x with
          | none => false
          | some (b,true,y) => check k ⟨y,b::p,r.headD s0,r.tail⟩
          | some (b,false,y) => match (generalizing := false) p with
            | [] => ends (b::r)
            | a::w => check k ⟨y,w,a,b::r⟩) = true at h
        rw [m] at h
        cases di with
        | true =>
          obtain rfl := Option.some.inj s
          exact cover y (b::p) _ _ z k h
        | false =>
          obtain rfl := Option.some.inj s
          cases p with
          | nil => exact .inl ⟨[],b::r,rfl,h⟩
          | cons a p => exact cover y p a (b::r) z k h
  have after (j : ℕ) (hj : 46 ≤ j) (c : Cfg) (h : run j = some c) : I c := by
    induction j, hj using Nat.le_induction generalizing c with
    | base =>
      have init : run 46 = some ⟨A,[],s0,[s3,s2,s2,s2,s2,s3,s2,s3]⟩ := by rfl
      rw [init] at h
      obtain rfl := Option.some.inj h
      exact .inl ⟨[],[s3,s2,s2,s2,s2,s3,s2,s3],rfl,rfl⟩
    | succ j _ ih =>
      rw [run] at h
      cases o : run j with
      | none => rw [o] at h; contradiction
      | some b =>
        rw [o] at h
        exact forward b c h (ih b o)
  have late : 46 ≤ t := by
    let pass : Option Cfg → Bool := fun o => match o with
      | some ⟨A,_::_,s0,[]⟩ => false
      | _ => true
    have early : (List.range 46).all (fun n => pass (run n)) = true := by rfl
    by_cases ht : 46 ≤ t
    · exact ht
    have h : pass (run t) = true := List.all_eq_true.mp early t (List.mem_range.mpr (by omega))
    rw [at_t] at h
    cases l with
    | nil => exact (ne rfl).elim
    | cons => exact (Bool.false_ne_true h).elim
  rcases after t late _ at_t with ⟨u,v,e,h⟩ | ⟨k,p,z,e,h⟩
  · have eq : [] = u ++ v := e
    obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact (Bool.false_ne_true h).elim
  · change l = p ++ z at e
    subst l
    have nice : ok p = true := (Bool.and_eq_true_iff.mp h).1
    unfold ok at nice
    split at nice <;> first | exact (Bool.false_ne_true nice).elim | simp [List.cons_prefix_cons]


-- With only the three possible prefixes left, we will handle 4^k 2
-- for all k ≥ 2 directly and keep the first zero explicit elsewhere.
private lemma prefix_result (xs : List Symbol)
    (ok : ∀ x ∈ xs, x = s0 ∨ x = s2 ∨ x = s4)
    (no : s2 ∉ xs.take 6) (t : ℕ)
    (h : run t = some ⟨A,(xs.flatMap fun x => [s0,x]) ++ [s0,s1],s0,[]⟩) :
    ∃ ys, xs = s4::s4::s0::s4::ys ∨ xs = s4::s4::s4::s0::ys ∨
      xs = s4::s4::s4::s4::ys := by
  have e := edge t _ h (by cases xs <;> simp)
  have filter : ∀ (x y z u : Symbol) (xs' : List Symbol),
      xs = x::y::z::u::xs' →
      (x = s4 ∧ y = s4 ∧ (z = s0 ∧ u = s4 ∨ z = s4 ∧ u = s0 ∨ z = s4 ∧ u = s4)) := by
    rintro x y z u xs' rfl
    simp [List.cons_prefix_cons] at e
    simp at no
    rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
      simp_all
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
  · simp [List.cons_prefix_cons] at e
  · simp [List.cons_prefix_cons] at e; simp [e] at no
  · simp [List.cons_prefix_cons] at e
    rcases e with rfl | ⟨rfl,rfl⟩ <;> simp at no
  · simp [List.cons_prefix_cons] at e
    rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp at no
  · obtain ⟨rfl,rfl,h'⟩ := filter _ _ _ _ _ rfl
    refine ⟨l,?_⟩
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

-- Append a fixed number of transitions using only the table.
private theorem go (t : ℕ) {c : Cfg} (e : run t = some c) (d : ℕ) :
    run (t+d) = (fun o : Option Cfg => o.bind step)^[d] (some c) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

-- A sweep on pairs 22 and 23 with one last pair 32 or 33.
-- The output is again in the same language.
private theorem sweep (ps : List Bool) (x : Symbol) (xs : List Symbol)
    (b : Bool) (t : ℕ)
    (e : run t = some ⟨A,x::xs,
      ((ps.flatMap (fun a => [s2,if a then s3 else s2])) ++ [s3,if b then s3 else s2]).headD s0,
      ((ps.flatMap (fun a => [s2,if a then s3 else s2])) ++ [s3,if b then s3 else s2]).tail⟩) :
    ∃ t' > t, ∃ (qs : List Bool) (d : Bool),
      run t' = some ⟨B,xs,x,
        (qs.flatMap (fun a => [s2,if a then s3 else s2])) ++ [s3,if d then s3 else s2]⟩ := by
  induction ps generalizing x xs t with
  | nil =>
    cases b
    · exact ⟨t+3,by omega,[],true,go t e 3⟩
    · exact ⟨t+29,by omega,[true,false],false,go t e 29⟩
  | cons a ps ih =>
    cases a
    · obtain ⟨s,hs,qs,d,h⟩ := ih s0 (s0::x::xs) (t+4) (go t e 4)
      exact ⟨s+2,by omega,false::qs,d,go s h 2⟩
    · obtain ⟨s,hs,qs,d,h⟩ := ih s0 (s4::x::xs) (t+2) (go t e 2)
      exact ⟨s+4,by omega,true::qs,d,go s h 4⟩

-- When scanning the symbol of a frame, a 4 restores the input
-- language and a 2 exits the whole string of 4s.
private theorem fromFour (k : ℕ) (ps : List Bool) (b : Bool)
    (h : Symbol) (l : List Symbol) (t : ℕ)
    (e : run t = some ⟨A,
      ((List.replicate k [s4,s0]).flatten ++ s2::h::l).tail,
      ((List.replicate k [s4,s0]).flatten ++ s2::h::l).headD s0,
      s3 :: ((ps.flatMap (fun a => [s2,if a then s3 else s2])) ++ [s3,if b then s3 else s2])⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨B,l,h,v.map (fun d => if d then s3 else s2)⟩ := by
  induction k generalizing t ps b with
  | zero =>
    obtain ⟨s,hs,qs,d,back⟩ := sweep ps s0 (s4::h::l) b (t+2) (go t e 2)
    refine ⟨s+4,by omega,false::true::(qs.flatMap fun a => [false,a]) ++ [true,d],?_⟩
    have z :
        (qs.flatMap (fun a => [s2,if a then s3 else s2])) =
        (qs.flatMap (fun a => [false,a])).map (fun a => if a then s3 else s2) := by
      clear back
      induction qs with
      | nil => rfl
      | cons a qs ih => simp [ih]
    rw [List.map_append]
    simp only [List.map_cons]
    rw [← z]
    exact go s back 4
  | succ k ih =>
    let T := (List.replicate k [s4,s0]).flatten ++ s2::h::l
    obtain ⟨s,hs,qs,d,back⟩ := sweep ps s0 (s0::s1::T) b (t+4) (go t e 4)
    obtain ⟨u,hu,v,hv⟩ := ih (false::qs) d (s+3) (go s back 3)
    exact ⟨u,by omega,v,hv⟩


-- Turn a clean B pass on any remaining frames into the required fresh word.
private theorem drain (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4)
    (w : List Bool) (t : ℕ)
    (e : run t = some ⟨B,((ys.flatMap (fun x => [s0,x])) ++ [s0,s1]).tail,s0,
      w.map (fun d => if d then s3 else s2)⟩) :
    ∃ t' > t, ∃ v : List Bool,
      run t' = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  induction ys generalizing t w with
  | nil => exact ⟨t+2,by omega,false::w,go t e 2⟩
  | cons x ys ih =>
    have tail (y) (h : y ∈ ys) := hy y (List.mem_cons_of_mem _ h)
    let L := (ys.flatMap (fun x => [s0,x])) ++ [s0,s1]
    have eq : L = s0::L.tail := by cases ys <;> rfl
    change run t = some ⟨B,x::L,s0,_⟩ at e
    rw [eq] at e
    rcases hy x (by simp) with rfl | rfl | rfl
    · obtain ⟨s,h,v,hv⟩ := ih tail (false::false::w) (t+2) (go t e 2)
      exact ⟨s,by omega,v,hv⟩
    · obtain ⟨s,h,v,hv⟩ := ih tail (true::false::w) (t+2) (go t e 2)
      exact ⟨s,by omega,v,hv⟩
    · obtain ⟨s,h,v,hv⟩ := ih tail (false::true::w) (t+4) (go t e 4)
      exact ⟨s,by omega,v,hv⟩

private theorem manyFour (k : ℕ) (ys : List Symbol)
    (hy : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) (t : ℕ)
    (e : run t = some ⟨A,
      ((s4::List.replicate k s4 ++ s2::ys).flatMap (fun x => [s0,x])) ++ [s0,s1],s0,[]⟩) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
      run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩ := by
  let L := (ys.flatMap (fun x => [s0,x])) ++ [s0,s1]
  let Z := (List.replicate k [s4,s0]).flatten ++ s2::L
  have stack (m : ℕ) :
      ((List.replicate m s4 ++ s2::ys).flatMap (fun x => [s0,x])) ++ [s0,s1] =
      s0::((List.replicate m [s4,s0]).flatten ++ s2::L) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ,List.cons_append,List.flatMap_cons,
        List.flatten_cons,List.nil_append,ih]
  have e' : run t = some ⟨A,s0::s4::s0::Z,s0,[]⟩ := by
    rw [← stack k]
    exact e
  have nz : Z.headD s0 :: Z.tail = Z := by cases k <;> rfl
  rw [← nz] at e'
  obtain ⟨s,hs,v,hv⟩ := fromFour k [false,false] false s0 L.tail (t+28) (by
    have g : L = s0::L.tail := by cases ys <;> rfl
    change run (t+28) = some ⟨A,_,_,[s3,s2,s2,s2,s2,s3,s2]⟩
    have a : run (t+28) = some ⟨A,Z.tail,Z.headD s0,[s3,s2,s2,s2,s2,s3,s2]⟩ := go t e' 28
    dsimp only [Z] at a
    rw [g] at a
    exact a)
  obtain ⟨u,hu,w,hw⟩ := drain ys hy v s hv
  refine ⟨u-t,by omega,w,?_⟩
  rw [show t+(u-t) = u by omega]
  exact hw


private lemma initialFour (ys : List Symbol)
    (ok : ∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) :
    (∃ k, ys = List.replicate k s4) ∨
    (∃ k tail, ys = List.replicate k s4 ++ s2::tail) ∨
    (∃ k tail, ys = List.replicate k s4 ++ s0::tail) := by
  induction ys with
  | nil => exact .inl ⟨0,rfl⟩
  | cons x ys ih =>
    rcases ok x (by simp) with rfl | rfl | rfl
    · exact .inr (.inr ⟨0,ys,rfl⟩)
    · exact .inr (.inl ⟨0,ys,rfl⟩)
    rcases ih (fun a h => ok a (List.mem_cons_of_mem _ h)) with ⟨k,rfl⟩ | ⟨k,v,rfl⟩ | ⟨k,v,rfl⟩
    · exact .inl ⟨k+1,rfl⟩
    · exact .inr (.inl ⟨k+1,v,rfl⟩)
    · exact .inr (.inr ⟨k+1,v,rfl⟩)

/-- The pure stack must be unreachable. It has no 2 to end the pass. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ t,
    run t ≠ some ⟨A, (List.replicate k [s0,s4]).flatten ++ [s0,s1],s0,[]⟩

/-- Two initial 4s followed by 04. -/
def H2 : Prop :=
  ∀ ys : List Symbol, (∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) →
    s2 ∉ ys.take 2 →
    let l := ((s4::s4::s0::s4::ys).flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t = some ⟨A,l,s0,[]⟩ →
      ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
        run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩

/-- The first non-4 is a zero after at least three 4s. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ys : List Symbol, (∀ a ∈ ys, a = s0 ∨ a = s2 ∨ a = s4) →
    let xs := List.replicate k s4 ++ s0::ys
    s2 ∉ xs.take 6 →
    let l := (xs.flatMap fun x => [s0,x]) ++ [s0,s1]
    ∀ t, run t = some ⟨A,l,s0,[]⟩ →
      ∃ d : ℕ, 0 < d ∧ ∃ v : List Bool,
        run (t+d) = some ⟨A,[],s0,s3 :: (v.map fun b => if b then s3 else s2)⟩

theorem main : H1 → H2 → H3 → OMA.R_bb25_sideway_spikes_R2.H2 := by
  intro pure two more xs hx no l t h
  dsimp only [l] at h
  obtain ⟨ys,e⟩ := prefix_result xs hx no t h
  rcases e with rfl | e
  · refine two ys ?_ ?_ t h
    · exact fun a ha => hx a (by simp [ha])
    · simpa using no
  obtain ⟨zs, rfl⟩ : ∃ zs, xs = s4::s4::s4::zs := by
    rcases e with rfl | rfl
    · exact ⟨s0::ys,rfl⟩
    · exact ⟨s4::ys,rfl⟩
  have hz : ∀ a ∈ zs, a = s0 ∨ a = s2 ∨ a = s4 := fun a ha => hx a (by simp [ha])
  rcases initialFour zs hz with ⟨k,rfl⟩ | ⟨k,v,rfl⟩ | ⟨k,v,rfl⟩
  · have nk : 1 ≤ k := by
      cases k
      · simp at e
      · omega
    have eq (m : ℕ) : (List.replicate m s4).flatMap (fun x => [s0,x]) =
        (List.replicate m [s0,s4]).flatten := by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, ih]
    refine (pure (k+3) (by omega) t ?_).elim
    rw [← eq]
    exact h
  · exact manyFour (k+2) v (fun a ha => hz a (by simp [ha])) t h
  · exact more (k+3) (by omega) v (fun a ha => hz a (by simp [ha])) no t h

end OMA.R_bb25_sideway_spikes_R2_H2_R1
