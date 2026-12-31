import OMAStatements.S_bmo_11
import Mathlib.Logic.Function.Iterate

-- Credit: @PythonProgrammer77
-- Source: https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad
-- Source: https://lefttosolve.com/api/desk/board?problem=bmo-11
-- Word dynamics by @Harry-Jing, fixed prefix and carries by @csjune.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398198
-- The entry/return convention follows @bigdegenenergy's simulation.
-- Here F relates successful calls only. There is no assumption on
-- arbitrary forward-closed supersets of the orbit.
namespace OMA.R_bmo_11_R2
open OMA.S_bmo_11
open OMA.S_bmo_11.Symbol renaming s0 → O, s1 → I
-- Tokens 0,1,2,3 represent 010,110,100,1010. End every word with a single 1.
-- d is the bijective ternary expansion (digits numbered from zero).
-- A is computed from the right. The budgets for a pending 10, 0 or
-- empty prefix are a+1, b, 0 respectively where (a,b) = A w.
-- S reads from the left in these modes (c = 2,1,0), starting with m = 6.
-- Every branch makes just one recursive call on the remaining tokens.
-- H1 tests only iterates of the actual seed. H2 is a local simulation
-- for arbitrary words above the budget, independent of the orbit.

def H1 : Prop :=
  ∀ d : ℕ → List ℕ, d 0 = [] → (∀ n, d (n+1) = n%3 :: d (n/3)) →
  let A := fun w : List ℕ => w.foldr (fun t (p : ℕ × ℕ) =>
    let (a,b) := p
    if t=0 then (3*a,1) else if t=1 then (b/2,2)
    else if t=2 then ((b-1)/2,3*b) else (a/2,3*a+3)) (0,2)
  let S := fun w : List ℕ => w.foldr (fun t (f : ℕ → ℕ → List ℕ) c m =>
    let T := fun i n => n%3 :: f i (n/3)
    if c=2 then
      if t=0 then T 2 (m+2) else if t=1 then 3::f 1 (2*m-1)
      else if t=2 then 3::f 1 (2*m) else 3::f 2 (2*m)
    else if c=1 then
      if t<2 then 3::f 0 (2*(m-(t+1))) else if t=2 then T 1 m else T 2 m
    else if t<3 then T 0 (m+t) else 3::f 0 (2*m))
    (fun c m => if c=2 then 3::d (2*m-1) else if c=1 then d (m-2) else d m) 2 6
  ∀ n : ℕ, (A (S^[n] [2])).1 < 6

def H2 : Prop :=
  ∀ d : ℕ → List ℕ, d 0 = [] → (∀ n, d (n+1) = n%3 :: d (n/3)) →
  let A := fun w : List ℕ => w.foldr (fun t (p : ℕ × ℕ) =>
    let (a,b) := p
    if t=0 then (3*a,1) else if t=1 then (b/2,2)
    else if t=2 then ((b-1)/2,3*b) else (a/2,3*a+3)) (0,2)
  let S := fun w : List ℕ => w.foldr (fun t (f : ℕ → ℕ → List ℕ) c m =>
    let T := fun i n => n%3 :: f i (n/3)
    if c=2 then
      if t=0 then T 2 (m+2) else if t=1 then 3::f 1 (2*m-1)
      else if t=2 then 3::f 1 (2*m) else 3::f 2 (2*m)
    else if c=1 then
      if t<2 then 3::f 0 (2*(m-(t+1))) else if t=2 then T 1 m else T 2 m
    else if t<3 then T 0 (m+t) else 3::f 0 (2*m))
    (fun c m => if c=2 then 3::d (2*m-1) else if c=1 then d (m-2) else d m) 2 6
  let D := [I,O,I,O]
  let E := fun w : List Symbol => I::O::w
  let W := fun w : List ℕ => w.foldr (fun t r =>
    if t=0 then O::I::O::r else if t=1 then I::I::O::r
    else if t=2 then I::O::O::r else D++r) [I]
  ∀ F : List Symbol → List Symbol → Prop,
    F [I] [O,I,O,I] → F [I,I] [I] → F [I,O,I] (D++[O,I,O,I]) →
    (∀ r, F (O::r) (I::r)) →
    (∀ r, F (I::I::r) (E r)) →
    (∀ r s, F r s → F (I::O::O::r) (O::I::O::s)) →
    (∀ r s t, F r s → F s t → F (D++r) (D++t)) →
    (∀ r, F (I::O::I::I::O::r) (D++I::r)) →
    ∀ w, (A w).1 < 6 → ∃ a b c e g,
      F (E (W w)) a ∧ F a b ∧ F b c ∧ F c e ∧ F e g ∧ F g (W (S w))

theorem digits_exist : ∃ d : ℕ → List ℕ, d 0 = [] ∧ ∀ n, d (n+1) = n%3 :: d (n/3) := by
  let body : (n : ℕ) → ((m : ℕ) → m < n → List ℕ) → List ℕ
    | 0, _ => []
    | n+1, f => n%3 :: f (n/3) (by omega)
  refine ⟨WellFounded.fix (C := fun _ => List ℕ) Nat.lt_wfRel.wf body, ?_, ?_⟩
  · rw [WellFounded.fix_eq]
  · intro n; rw [WellFounded.fix_eq]

theorem ahead {n : ℕ} {c : Cfg} (h : run n = some c) (k : ℕ) :
    run (n+k) = (fun o : Option Cfg => o.bind step)^[k] (some c) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem no_early_stop {n m : ℕ} (le : n ≤ m) {c : Cfg} (h : run m = some c) :
    run n ≠ none := by
  intro hz
  have hz' : ∀ t, run (n+t) = none := by
    intro t
    induction t with
    | zero => exact hz
    | succ t ih => rw [Nat.add_succ, run, ih]; rfl
  have := hz' (m-n)
  rw [Nat.add_sub_of_le le, h] at this
  contradiction

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_bmo_11.main := by
  intro bound lift N
  let P := fun (x : List Symbol) i => x ++ List.replicate i O
  let C := fun l (r : List Symbol) => Cfg.mk .C (I::O::l) (r.headD O) r.tail
  let B := fun l (r : List Symbol) => Cfg.mk .C l O (O::r)
  let F := fun x y => ∀ (l : List Symbol) (i n : ℕ), run n = some (C l (P x i)) →
    ∃ m j, n < m ∧ run m = some (B l (P y j))
  have z : F [] [I] := by
    intro l i n h
    cases i with
    | zero => exact ⟨n+4, 0, by omega, by rw [ahead h]; rfl⟩
    | succ i => exact ⟨n+4, i, by omega, by rw [ahead h]; rfl⟩
  have zero : ∀ r, F (O::r) (I::r) := by
    intro r l i n h
    exact ⟨n+4, i, by omega, by rw [ahead h]; rfl⟩
  have two : ∀ r, F (I::I::r) (I::O::r) := by
    intro r l i n h
    exact ⟨n+6, i, by omega, by rw [ahead h]; rfl⟩
  have pair : F [I,I] [I] := by
    intro l i n h
    exact ⟨n+6, i+1, by omega, by rw [ahead h]; rfl⟩
  have digit : ∀ r s, F r s → F (I::O::O::r) (O::I::O::s) := by
    intro r s f l i n h
    obtain ⟨m,j,hm,hj⟩ := f (I::I::O::l) i (n+7) (by rw [ahead h]; rfl)
    exact ⟨m+3, j, by omega, by rw [ahead hj]; rfl⟩
  have one : F [I] [O,I,O,I] := by
    intro l i n h
    have h' : run (n+7) = some (C (I::I::O::l) (P [] (i-2))) := by
      rw [ahead h]; cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    obtain ⟨m,j,hm,hj⟩ := z _ _ _ h'
    exact ⟨m+3, j, by omega, by rw [ahead hj]; rfl⟩
  have dbl : ∀ r s t, F r s → F s t → F (I::O::I::O::r) (I::O::I::O::t) := by
    intro r s t f g l i n h
    obtain ⟨m,j,hm,hj⟩ := f (O::O::I::O::l) i (n+4) (by rw [ahead h]; rfl)
    obtain ⟨k,u,hk,hu⟩ := g (I::O::I::O::l) j (m+4) (by rw [ahead hj]; rfl)
    exact ⟨k+8, u, by omega, by rw [ahead hu]; rfl⟩
  have short : F [I,O,I] [I,O,I,O,O,I,O,I] := by
    intro l i n h
    have h' : run (n+4) = some (C (O::O::I::O::l) (P [] (i-1))) := by
      rw [ahead h]; cases i <;> rfl
    obtain ⟨m,j,hm,hj⟩ := z _ _ _ h'
    obtain ⟨k,u,hk,hu⟩ := one (I::O::I::O::l) j (m+4) (by rw [ahead hj]; rfl)
    exact ⟨k+8, u, by omega, by rw [ahead hu]; rfl⟩
  have fifth : ∀ r, F (I::O::I::I::O::r) (I::O::I::O::I::r) := by
    intro r l i n h
    exact ⟨n+22, i, by omega, by rw [ahead h]; rfl⟩
  let G := fun (x : List Symbol) (b : ℕ) => ∃ n i, b ≤ n ∧ run n = some (C [I] (P x i))
  have next : ∀ {x y b}, G x b → F x y → G (I::O::y) (b+1) := by
    rintro x y b ⟨n,i,hn,hi⟩ f
    obtain ⟨m,j,hm,hj⟩ := f _ _ _ hi
    exact ⟨m+8, j, by omega, by rw [ahead hj]; rfl⟩
  have start : G [] 0 := ⟨9,0,by omega,rfl⟩
  -- First eight rounds from the blank input, then a stable 33-symbol prefix.
  have s1 : G [I,O,I] 1 := next start z
  have s2 : G [I,O,I,O,I,O,O,I,O,I] 2 := next s1 short
  have s3 : G [I,O,I,O,I,O,I,I,O,I,O,I,O,O,I,O,I] 3 := next s2 (dbl _ _ _ (digit _ _ short) (zero _))
  have s4 : G [I,O,I,O,I,O,I,O,I,O,O,I,O,O,I,O,I,O,I,O,O,I,O,I] 4 := next s3 (dbl _ _ _ (fifth _) (dbl _ _ _ (two _) (digit _ _ (digit _ _ short))))
  have s5 : G [I,O,I,O,I,O,I,O,I,O,O,I,O,I,I,O,I,O,I,O,I,I,O,I,O,I,O,O,I,O,I] 5 := next s4 (dbl _ _ _ (dbl _ _ _ (digit _ _ (digit _ _ (dbl _ _ _ (digit _ _ short) (zero _)))) (zero _)) (dbl _ _ _ (two _) (digit _ _ (zero _))))
  have s6 : G [I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,O,O,I,O,I,O,I,O,I,I,O,I,O,O,I,O,I] 6 := next s5 (dbl _ _ _ (dbl _ _ _ (digit _ _ (fifth _)) (zero _)) (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (two _) (digit _ _ (fifth _))))))
  have s7 : G [I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,O,O,I,O,I,O,I,O,I,O,I,O,I,I,O,I,O,O,I] 7 := next s6 (dbl _ _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (fifth _) (dbl _ _ _ (two _) (digit _ _ (zero _))))) (zero _))) (zero _)) (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (dbl _ _ _ (zero _) (two _)) (dbl _ _ _ (digit _ _ (two _)) (zero _))))))))
  have s8 : G [I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,O,O,I,O,I,O,I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,O,I] 8 := next s7 (dbl _ _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (dbl _ _ _ (fifth _) (dbl _ _ _ (two _) (digit _ _ (zero _)))) (dbl _ _ _ (dbl _ _ _ (zero _) (two _)) (dbl _ _ _ (digit _ _ pair) (zero _))))) (zero _))) (zero _)) (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (dbl _ _ _ (dbl _ _ _ (two _) (digit _ _ one)) (dbl _ _ _ (zero _) (two _))) (dbl _ _ _ (dbl _ _ _ (digit _ _ (zero _)) (zero _)) (dbl _ _ _ (two _) (digit _ _ (two _))))))))))
  let K : List Symbol := [I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,O,O,I,O,I,O,I,O,I,O,I,O,I,O,I,O,O]
  have fixed : ∀ {x a b c e g y}, F x a → F a b → F b c → F c e → F e g → F g y →
      F (K ++ x) (K.tail.tail ++ I::O::y) := by
    intro x a b c e g y p1 p2 p3 p4 p5 p6
    exact (dbl _ _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (digit _ _ (dbl _ _ _ (dbl _ _ _ (dbl _ _ _ (digit _ _ p1) (zero _)) (dbl _ _ _ (two _) (digit _ _ p2))) (dbl _ _ _ (dbl _ _ _ (zero _) (two _)) (dbl _ _ _ (digit _ _ p3) (zero _))))) (zero _))) (zero _)) (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (two _) (digit _ _ (dbl _ _ _ (dbl _ _ _ (dbl _ _ _ (two _) (digit _ _ p4)) (dbl _ _ _ (zero _) (two _))) (dbl _ _ _ (dbl _ _ _ (digit _ _ p5) (zero _)) (dbl _ _ _ (two _) (digit _ _ p6)))))))))
  obtain ⟨d,d0,ds⟩ := digits_exist
  let A := fun w : List ℕ => w.foldr (fun t (p : ℕ × ℕ) =>
    let (a,b) := p
    if t=0 then (3*a,1) else if t=1 then (b/2,2)
    else if t=2 then ((b-1)/2,3*b) else (a/2,3*a+3)) (0,2)
  let S := fun w : List ℕ => w.foldr (fun t (f : ℕ → ℕ → List ℕ) c m =>
    let T := fun i n => n%3 :: f i (n/3)
    if c=2 then
      if t=0 then T 2 (m+2) else if t=1 then 3::f 1 (2*m-1)
      else if t=2 then 3::f 1 (2*m) else 3::f 2 (2*m)
    else if c=1 then
      if t<2 then 3::f 0 (2*(m-(t+1))) else if t=2 then T 1 m else T 2 m
    else if t<3 then T 0 (m+t) else 3::f 0 (2*m))
    (fun c m => if c=2 then 3::d (2*m-1) else if c=1 then d (m-2) else d m) 2 6
  let D := [I,O,I,O]
  let E := fun w : List Symbol => I::O::w
  let W := fun w : List ℕ => w.foldr (fun t r =>
    if t=0 then O::I::O::r else if t=1 then I::I::O::r
    else if t=2 then I::O::O::r else D++r) [I]
  have orbit : ∀ n : ℕ, G (K ++ E (W (S^[n] [2]))) (8+n) := by
    intro n
    induction n with
    | zero => exact s8
    | succ n ih =>
      obtain ⟨a,b,c,e,g,p1,p2,p3,p4,p5,p6⟩ :=
        lift d d0 ds F one pair short zero two digit dbl fifth _ (bound d d0 ds n)
      rw [Function.iterate_succ_apply']
      exact next ih (fixed p1 p2 p3 p4 p5 p6)
  obtain ⟨m,i,hm,hi⟩ := orbit N
  exact no_early_stop (by omega : N ≤ m) hi

end OMA.R_bmo_11_R2
