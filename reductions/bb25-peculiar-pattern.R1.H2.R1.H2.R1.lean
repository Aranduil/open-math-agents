import OMAReductions.R_bb25_peculiar_pattern_R1_H2_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Return at a right-hand boundary of Peculiar Pattern

Credit: @mikkolaaks0
Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
The statement is by @thatoneguy006. We use the reductions of @TheBeems
and @ckpxgfnksd-max. The checked initial walk in the proof of the first
split's H1 by @Pampasgras inspired checking whole finite intervals here.

At time 316 the right list is S = 222222210111. While strictly to its
left, a move left pushes 1 or 2. State B only reads 1 or 2. Entering
S in B is safe for the entire excursion and after 111 steps restores
S, with 2111111 inserted in front of it. This return works over an
arbitrary left context. Thus it suffices to rule out the two ways to
enter S in A. Both conditions concern a single fixed right list.
-/

namespace OMA.R_bb25_peculiar_pattern_R1_H2_R1_H2_R1

open OMA.S_bb25_peculiar_pattern State Symbol

-- Check a finite interval in one scan, without assuming that it is
-- enough to inspect its endpoints.
private lemma scan (ok : Option Cfg → Bool) (d t : ℕ) (o : Option Cfg)
    (e : run t = o)
    (cert : Nat.rec (motive := fun _ => Option Cfg → Bool) (fun _ => true)
      (fun _ next a => ok a && next (a.bind step)) d o = true) :
    ∀ i < d, ok (run (t + i)) = true := by
  induction d generalizing t o with
  | zero => intro i hi; omega
  | succ d ih =>
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp cert
    intro i hi
    cases i with
    | zero => exact e.symm ▸ here
    | succ i =>
      rw [show t + i.succ = t + 1 + i by omega]
      exact ih (t+1) (o.bind step) (by rw [run,e]) rest i (by omega)

private lemma advance (t d : ℕ) :
    run (t+d) = (fun o : Option Cfg => o.bind step)^[d] (run t) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ,run,ih,Function.iterate_succ_apply']

/-- No entry in A by crossing the boundary with A4. -/
def H1 : Prop :=
  ∀ t : ℕ, 316 ≤ t → ∀ l : List Symbol,
    run t ≠ some ⟨A,l,s4,[s2,s2,s2,s2,s2,s2,s2,s1,s0,s1,s1,s1]⟩

/-- No entry in A by crossing the boundary with B1. -/
def H2 : Prop :=
  ∀ t : ℕ, 316 ≤ t → ∀ l : List Symbol,
    run t ≠ some ⟨B,l,s1,[s2,s2,s2,s2,s2,s2,s2,s1,s0,s1,s1,s1]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_bb25_peculiar_pattern_R1_H2_R1.H2 := by
  intro a4 b1
  let ok : Option Cfg → Bool := fun o => match o with
    | some ⟨B, _, s2, s1 :: s1 :: s0 :: _⟩ => false
    | _ => true
  let S : List Symbol := [s2,s2,s2,s2,s2,s2,s2,s1,s0,s1,s1,s1]
  have early : ∀ i < 316, ok (run i) = true := by
    intro i hi
    rw [← Nat.zero_add i]
    exact scan ok 316 0 (some ⟨A,[],s0,[]⟩) rfl (by rfl) i hi
  have start : run 316 =
      some ⟨A,[s2,s3,s2,s4,s4,s4,s3,s2,s4,s4,s4,s1],s1,S⟩ := by rfl
  have turn (t : ℕ) (x : Symbol) (l : List Symbol)
      (e : run t = some ⟨B, x :: l, s2, S.tail⟩) :
      run (t+111) = some ⟨A,l,x,[s2,s1,s1,s1,s1,s1,s1] ++ S⟩ ∧
      ∀ i < 111, ok (run (t+i)) = true := by
    constructor
    · rw [advance,e]
      rfl
    · exact scan ok 111 t _ e (by rfl)
  let inv : ℕ → Prop := fun t => ∃ (q : State) (l : List Symbol) (h : Symbol) (w : List Symbol),
    (∀ a ∈ w, a = s1 ∨ a = s2) ∧ (q = B → h = s1 ∨ h = s2) ∧
      run t = some ⟨q,l,h,w ++ S⟩
  have move (t : ℕ) (ht : 316 ≤ t) (v : inv t) :
      ∃ d : ℕ, 0 < d ∧ inv (t+d) ∧ ∀ i < d, ok (run (t+i)) = true := by
    obtain ⟨q,l,h,w,hw,hb,e⟩ := v
    have now : ok (run t) = true := by
      rw [e]
      cases q with
      | A => rfl
      | B =>
        rcases hb rfl with rfl | rfl
        · rfl
        · rcases w with _ | ⟨a,w⟩
          · rfl
          rcases hw a (by simp) with rfl | rfl
          · rcases w with _ | ⟨b,w⟩
            · rfl
            rcases hw b (by simp) with rfl | rfl
            · rcases w with _ | ⟨c,w⟩
              · rfl
              rcases hw c (by simp) with rfl | rfl <;> rfl
            · rfl
          · rfl
    let done : Prop := ∃ d : ℕ, 0 < d ∧ inv (t+d) ∧
        ∀ i < d, ok (run (t+i)) = true
    have single (v' : inv (t+1)) : done := by
      refine ⟨1,by omega,v',?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact now
    have left (b : Symbol) (good : b = s1 ∨ b = s2)
        (u : run (t+1) = some ⟨A,l.tail,l.headD s0,b :: (w ++ S)⟩) : done := by
      refine single ⟨A,_,_,b::w,?_,by simp,u⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hh
      · exact good
      · exact hw _ hh
    have right (p : State) (b : Symbol) (enter : w = [] → p = B)
        (u : run (t+1) =
            some ⟨p,b::l,(w ++ S).headD s0,(w ++ S).tail⟩) : done := by
      cases w with
      | cons a w =>
        refine single ⟨p,b::l,a,w,?_,fun _ => hw a (by simp),u⟩
        exact fun c hc => hw c (List.mem_cons_of_mem _ hc)
      | nil =>
        obtain rfl := enter rfl
        obtain ⟨back,inside⟩ := turn (t+1) b l u
        refine ⟨112,by omega,⟨A,l,b,[s2,s1,s1,s1,s1,s1,s1],?_,by simp,back⟩,?_⟩
        · simp
        · intro i hi
          cases i with
          | zero => exact now
          | succ i =>
            rw [show t+i.succ = t+1+i by omega]
            exact inside i (by omega)
    cases q with
    | A =>
      cases h
      · exact right B s1 (fun _ => rfl) (by rw [run,e]; rfl)
      · exact right B s3 (fun _ => rfl) (by rw [run,e]; rfl)
      · exact left s1 (.inl rfl) (by rw [run,e]; rfl)
      · exact left s2 (.inr rfl) (by rw [run,e]; rfl)
      · refine right A s3 ?_ (by rw [run,e]; rfl)
        rintro rfl
        exact (a4 t ht l e).elim
    | B =>
      rcases hb rfl with rfl | rfl
      · refine right A s2 ?_ (by rw [run,e]; rfl)
        rintro rfl
        exact (b1 t ht l e).elim
      · exact right B s4 (fun _ => rfl) (by rw [run,e]; rfl)
  have carry (m t : ℕ) (ht : 316 ≤ t) (v : inv t) :
      ∀ i < m, ok (run (t+i)) = true := by
    induction m generalizing t with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      obtain ⟨d,hd,next,good⟩ := move t ht v
      by_cases h : i < d
      · exact good i h
      rw [show t+i = t+d+(i-d) by omega]
      exact ih (t+d) (by omega) next (i-d) (by omega)
  have init : inv 316 := ⟨A,_,s1,[],by simp,by simp,start⟩
  intro n l r bad
  have all : ok (run n) = true := by
    by_cases h : n < 316
    · exact early n h
    rw [show n = 316 + (n-316) by omega]
    exact carry (n+1) 316 (Nat.le_refl _) init (n-316) (by omega)
  rw [bad] at all
  contradiction

end OMA.R_bb25_peculiar_pattern_R1_H2_R1_H2_R1
