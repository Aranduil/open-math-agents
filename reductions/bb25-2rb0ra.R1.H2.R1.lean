import OMAReductions.R_bb25_2rb0ra_R1

-- Reduction bb25-2rb0ra.R1.H2.R1 of step bb25-2rb0ra.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_bb25_2rb0ra_R1_H2_R1

open OMA.S_bb25_2rb0ra State Symbol

-- First arrival at the blank cell 34 places right of the origin.
-- Stacks are in nearest-first order.
def H1 : Prop :=
  run 5968 = some ⟨B, s0 :: [s2,s0,s2,s0,s1,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s0,s1,s1], s0, []⟩ ∧
  ∀ n < 5968, ∀ l r, run n = some ⟨A,l,s3,r⟩ → r.headD s0 ≠ s4

-- R q u t v records an excursion on a single ternary stack u.
-- Start on the nearest symbol in q and stop on first exiting right,
-- now in t with stack v. The empty stack reads a blank.
-- Requiring the conclusion for every closed R permits induction
-- directly by these clauses, with no infinite derivations assumed.
def H2 : Prop :=
  ∀ R : State → List Symbol → State → List Symbol → Prop,
    (∀ q t v, R q [s0] t v → R q [] t v) →
    (∀ u, R A (s0::u) B (s1::u)) →
    (∀ u, R A (s1::u) A (s2::u)) →
    (∀ u, R B (s1::u) B (s0::u)) →
    (∀ u v, R B u B v → R A (s2::u) B (s2::v)) →
    (∀ u v w, R B u A v → R A v B w → R A (s2::u) A (s0::w)) →
    (∀ u v, R A u A v → R B (s2::u) A (s2::v)) →
    (∀ u v, R A u B v → R B (s2::u) B (s0::v)) →
    (∀ u t v p w, R A u t v → R t (s2::v) p w → R B (s0::u) p w) →
    ∃ S : Set (List Symbol), [s2,s0,s2,s0,s1,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s0,s2,s2,s0,s2,s0,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s2,s0,s2,s0,s1,s2,s2,s0,s2,s0,s1,s1] ∈ S ∧
      ∀ u ∈ S, ∃ f : ℕ → List Symbol, f 0 = u ∧
        (∀ j < 9, R A (f j) B (f (j+1))) ∧ s2::s0::s2::s0::f 9 ∈ S

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_bb25_2rb0ra_R1.H2 := by
  intro early pressure
  let Safe (x : Cfg) := x.q = A → x.h = s3 → x.r.headD s0 ≠ s4
  let ok (i : ℕ) := ∀ l r, run i = some ⟨A,l,s3,r⟩ → r.headD s0 ≠ s4
  let D (x y : Cfg) := ∀ n, run n = some x → ∃ m > n, run m = some y ∧
    ∀ i, n ≤ i → i < m → ok i
  have one {x y : Cfg} (s : Safe x) (h : step x = some y) : D x y := by
    intro n e
    refine ⟨n+1,by omega,by simp [run,e,h],?_⟩
    intro i a b l r p
    have : i = n := by omega
    subst i
    rw [e] at p
    cases p
    exact s rfl rfl
  have cat {x y z} (a : D x y) (b : D y z) : D x z := by
    intro n e
    obtain ⟨p,hp,ep,u⟩ := a n e
    obtain ⟨m,hm,em,v⟩ := b p ep
    refine ⟨m,by omega,em,fun i left right => ?_⟩
    by_cases lt : i < p
    · exact u i left lt
    · exact v i (by omega) right
  let atCell (q : State) (u r : List Symbol) : Cfg := ⟨q,u.tail,u.headD s0,r⟩
  let out (p : State) (v r : List Symbol) : Cfg := ⟨p,v,r.headD s0,r.tail⟩
  let R (q : State) (u : List Symbol) (p : State) (v : List Symbol) :=
    ∀ r : List Symbol, (r.headD s0 = s4 → p = B) → D (atCell q u r) (out p v r)
  have empty (q t v) (h : R q [s0] t v) : R q [] t v := h
  have zero (u) : R A (s0::u) B (s1::u) := by
    intro r _
    exact one (by simp [Safe,atCell]) rfl
  have inc (u) : R A (s1::u) A (s2::u) := by
    intro r _
    exact one (by simp [Safe,atCell]) rfl
  have clear (u) : R B (s1::u) B (s0::u) := by
    intro r _
    exact one (by simp [Safe,atCell]) rfl
  have twoB (u v) (h : R B u B v) : R A (s2::u) B (s2::v) := by
    intro r _
    exact cat (one (by simp [Safe,atCell]) rfl)
      (cat (h (s3::r) (fun _ => rfl)) (one (by simp [Safe,out]) rfl))
  have twoA (u v w) (h : R B u A v) (k : R A v B w) : R A (s2::u) A (s0::w) := by
    intro r live
    have hr : r.headD s0 ≠ s4 := fun e => by cases live e
    exact cat (one (by simp [Safe,atCell]) rfl)
      (cat (h (s3::r) (by simp))
        (cat (one (fun _ _ => hr) rfl)
          (cat (k (s4::r) (fun _ => rfl)) (one (by simp [Safe,out]) rfl))))
  have backA (u v) (h : R A u A v) : R B (s2::u) A (s2::v) := by
    intro r _
    exact cat (one (by simp [Safe,atCell]) rfl)
      (cat (h (s1::r) (by simp)) (one (by simp [Safe,out]) rfl))
  have backB (u v) (h : R A u B v) : R B (s2::u) B (s0::v) := by
    intro r _
    exact cat (one (by simp [Safe,atCell]) rfl)
      (cat (h (s1::r) (fun _ => rfl)) (one (by simp [Safe,out]) rfl))
  have blank (u t v p w) (h : R A u t v) (k : R t (s2::v) p w) : R B (s0::u) p w := by
    intro r live
    exact cat (one (by simp [Safe,atCell]) rfl)
      (cat (h (s2::r) (by simp)) (k r live))
  obtain ⟨S,seed,cycle⟩ := pressure R empty zero inc clear twoB twoA backA backB blank

  -- Two consecutive A-to-B returns lift across one extra pair 02
  -- (in spatial order). Four lift across two pairs.
  let T (u : List Symbol) := s2::s0::u
  have lift {u v w} (h : R A u B v) (k : R A v B w) : R A (T u) B (T w) :=
    twoB _ _ (blank _ _ _ _ _ h (backB _ _ k))
  let front (u : List Symbol) : Cfg := ⟨B,s0::u,s0,[]⟩
  have advance (u) (mem : u ∈ S) : ∃ v ∈ S, D (front u) (front v) := by
    obtain ⟨f,first,move,last⟩ := cycle u mem
    subst u
    have h : R B (s0::s0::f 0) A (s2::s2::f 0) :=
      blank _ _ _ _ _ (zero _) (backA _ _ (inc _))
    have k : R A (s0::s2::s2::f 0) B (s1::s2::s2::f 0) := zero _
    have l : R B (s0::s1::s2::s2::f 0) B (T (T (f 1))) :=
      blank _ _ _ _ _ (inc _) (twoB _ _ (backB _ _ (twoB _ _ (backB _ _ (move 0 (by decide))))))
    have a : R A (T (T (f 1))) B (T (T (f 5))) :=
      lift (lift (move 1 (by decide)) (move 2 (by decide)))
        (lift (move 3 (by decide)) (move 4 (by decide)))
    have b : R A (T (T (f 5))) B (T (T (f 9))) :=
      lift (lift (move 5 (by decide)) (move 6 (by decide)))
        (lift (move 7 (by decide)) (move 8 (by decide)))
    have m := blank _ _ _ _ _ a (backB _ _ b)
    exact ⟨_,last,cat (h [] (by simp)) (cat (k [] (by simp))
      (cat (l [] (by simp)) (m [] (by simp))))⟩
  have many (n : ℕ) : ∃ m ≥ n, ∃ w ∈ S, run m = some (front w) ∧ ∀ i < m, ok i := by
    induction n with
    | zero => exact ⟨5968,by decide,_,seed,early.1,early.2⟩
    | succ n ih =>
      obtain ⟨m,bm,w,hw,here,past⟩ := ih
      obtain ⟨v,hv,segment⟩ := advance w hw
      obtain ⟨p,hp,e,safe⟩ := segment m here
      refine ⟨p,by omega,v,hv,e,fun i lt => ?_⟩
      by_cases h : i < m
      · exact past i h
      · exact safe i (by omega) lt
  intro n
  obtain ⟨m,bm,_,_,_,all⟩ := many (n+1)
  exact all n (by omega)

end OMA.R_bb25_2rb0ra_R1_H2_R1
