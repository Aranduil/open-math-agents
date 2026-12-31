import OMAReductions.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1
import Mathlib

/-! A finite-state obstruction to failure of coNP separation.

We construct a one-stack FinTM2 scanner that takes exactly input length plus
one steps. For empty witnesses, the paired List Bool encoding has six bits
per letter and a trailing delimiter. The verifier only reads the fourth bit
of each block. This puts every regular language in NP and coNP directly.

Track the transition function on every state, saving short words exactly.
Any failure of separation must then yield arbitrarily long words on opposite
sides inducing identical transformations for every finite automaton. -/

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1

open Turing ComplexityTheory Computability BitstringEncoding


set_option maxHeartbeats 600000 in
theorem finiteScan {α Q : Type} [BitstringEncoding α] [Fintype Q]
    (init : Q) (go : Q → Bool → Q) (out : Q → Bool) :
    IsPolyTime (fun x : α => out ((bitEncode x).foldl go init)) := by
  let tm : FinTM2 := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := Q × Bool
    initialState := (init,false)
    m := fun _ =>
      .pop () (fun s b => match b with
        | some a => (go s.1 a, false)
        | none => (s.1, true))
        (.branch Prod.snd
          (.push () (fun s => out s.1) (.load (fun _ => (init,false)) .halt))
          (.goto (fun _ => ()))) }
  let runState := fun (q : Q) (xs : List Bool) =>
    (⟨some (), (q,false), fun _ => xs⟩ : Turing.TM2.Cfg (fun _ : Unit => Bool) Unit (Q × Bool))
  let done := fun (b : Bool) =>
    (⟨none, (init,false), fun _ => [b]⟩ : Turing.TM2.Cfg (fun _ : Unit => Bool) Unit (Q × Bool))
  have upd (xs ys : List Bool) : Function.update (fun _ : Unit => xs) () ys = fun _ => ys := by
    funext j
    cases j
    rfl
  have sStep (q : Q) (a : Bool) (xs : List Bool) :
      tm.step (runState q (a::xs)) = some (runState (go q a) xs) := by
    simp [FinTM2.step,tm,runState,TM2.step,TM2.stepAux,upd]
    rfl
  have sEnd (q : Q) : tm.step (runState q []) = some (done (out q)) := by
    simp [FinTM2.step,tm,runState,done,TM2.step,TM2.stepAux,upd]
    rfl
  have evaluate (xs : List Bool) (q : Q) :
      (flip bind tm.step)^[xs.length+1] (some (runState q xs)) =
        some (done (out (xs.foldl go q))) := by
    induction xs generalizing q with
    | nil => exact sEnd q
    | cons a xs ih =>
      rw [List.length_cons,Function.iterate_succ_apply,List.foldl_cons]
      change (flip bind tm.step)^[xs.length+1] (tm.step (runState q (a::xs))) = _
      rw [sStep]
      exact ih _
  refine ⟨{ tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 1, outputsFun := ?_ }⟩
  intro x
  refine { steps := (bitEncode x).length+1, evals_in_steps := ?_, steps_le_m := ?_ }
  · change (flip bind tm.step)^[((bitEncode x).length+1)]
        (some (initList tm ((bitEncode x).map id))) =
        some (haltList tm ([out ((bitEncode x).foldl go init)].map id))
    rw [List.map_id,List.map_id]
    exact evaluate _ _
  · simp [bitEncode]


theorem finite_np {Q : Type} [Fintype Q] (init : Q) (go : Q → Bool → Q) (out : Q → Bool) :
    (fun x : List Bool => out (x.foldl go init)) ∈ NP := by
  let next := fun (q : Q × Fin 6) (b : Bool) =>
    (if q.2 = 3 then go q.1 b else q.1, q.2+1)
  let R := fun x : List Bool × List Bool =>
    out (((bitEncode x).foldl next (init,0)).1)
  have he (x : List Bool) (q : Q) :
      ((bitEncode (x, ([] : List Bool))).foldl next (q,0)).1 = x.foldl go q := by
    induction x generalizing q with
    | nil => rfl
    | cons b x ih =>
      have enc : bitEncode (b::x, ([] : List Bool)) =
          true::true::true::b::true::false::bitEncode (x, ([] : List Bool)) := by rfl
      rw [enc]
      exact ih (go q b)
  refine ⟨0,R,finiteScan (init,(0 : Fin 6)) next (fun s => out s.1),?_⟩
  intro x
  have eq : R (x,[]) = out (x.foldl go init) := by unfold R; rw [he]
  constructor
  · intro h
    exact ⟨[], by simp, eq.trans h⟩
  · rintro ⟨w, hw,h⟩
    have e : w = [] := by simpa using hw
    subst w
    exact eq.symm.trans h

theorem finite_both {Q : Type} [Fintype Q] (init : Q) (go : Q → Bool → Q) (out : Q → Bool) :
    (fun x : List Bool => out (x.foldl go init)) ∈ NP ∩ coNP :=
  ⟨finite_np init go out, finite_np init go (fun q => !(out q))⟩

theorem regular_both {L : DecisionProblem} (h : Language.IsRegular (fun x => L x = true)) :
    L ∈ NP ∩ coNP := by
  classical
  obtain ⟨Q,hQ,M,e⟩ := h
  let _ := Fintype.ofFinite Q
  let out := fun q => decide (q ∈ M.accept)
  have eq : L = (fun x => out (x.foldl M.step M.start)) := by
    funext x
    have he : x ∈ M.accepts ↔ L x = true := by rw [e]; rfl
    change x.foldl M.step M.start ∈ M.accept ↔ L x = true at he
    simp [out,he]
  rw [eq]
  exact finite_both _ _ _


theorem finiteBuffer (N : ℕ) : Finite {x : List Bool // x.length < N} := by
  let code := fun x : {x : List Bool // x.length < N} => fun i : Fin N => x.val[i.val]?
  apply Finite.of_injective code
  intro x y he
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · exact congrFun he ⟨i,hi⟩
  have hx := x.property
  have hy := y.property
  rw [List.getElem?_eq_none (by omega : x.val.length ≤ i),
      List.getElem?_eq_none (by omega : y.val.length ≤ i)]

theorem separated {Q : Type} [Fintype Q] (A B : DecisionProblem)
    (disj : ∀ x, ¬ (A x ∧ B x))
    (go : Q → Bool → Q) (N : ℕ)
    (sep : ∀ x y : List Bool, N ≤ x.length → N ≤ y.length → A x → B y →
      ¬ (∀ q : Q, x.foldl go q = y.foldl go q)) :
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      (∀ x, A x → S x = true) ∧ (∀ x, B x → S x = false) := by
  classical
  let X := {x : List Bool // x.length < N}
  let _ : Finite X := finiteBuffer N
  let _ : Fintype X := Fintype.ofFinite X
  let buf (x : List Bool) : Option X := if h : x.length < N then some ⟨x,h⟩ else none
  let code (x : List Bool) := ((fun q : Q => x.foldl go q), buf x)
  let next := fun (s : (Q → Q) × Option X) (b : Bool) =>
    ((fun q => go (s.1 q) b),s.2.bind (fun x => buf (x.val ++ [b])))
  have run (x : List Bool) : x.foldl next (code []) = code x := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x b ih =>
      rw [List.foldl_append, ih]
      apply Prod.ext
      · funext q
        simp [code,next]
      · by_cases h : x.length < N
        · simp [code,next,buf,h]
        · simp [code,next,buf,h]
          omega
  let out := fun s => decide (∃ x, A x ∧ code x = s)
  refine ⟨_,finite_both (code []) next out,?_,?_⟩
  · intro x hx
    rw [run]
    exact decide_eq_true ⟨x,hx,rfl⟩
  · intro y hy
    rw [run]
    apply decide_eq_false
    rintro ⟨x,hx,e⟩
    have hu : buf x = buf y := congrArg Prod.snd e
    by_cases lx : x.length < N
    · by_cases ly : y.length < N
      · have xy : x = y := by
          simp [buf,lx,ly] at hu
          exact congrArg Subtype.val hu
        subst y
        exact disj x ⟨hx,hy⟩
      · simp [buf,lx,ly] at hu
    by_cases ly : y.length < N
    · simp [buf,lx,ly] at hu
    exact sep x y (by omega) (by omega) hx hy (congrFun (congrArg Prod.fst e))


/-- Closure of NP under deleting a single word. -/
def H1 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP → ∀ z : List Bool,
    (fun x => if x = z then false else L x) ∈ NP

/-- Only pairs with infinite unpromised set and unavoidable long collisions. -/
def H2 : Prop :=
  ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
    {x | A x = false ∧ B x = false}.Infinite →
    (∀ (Q : Type) [Fintype Q] (go : Q → Bool → Q) (N : ℕ),
      ∃ x y : List Bool, N ≤ x.length ∧ N ≤ y.length ∧ A x ∧ B y ∧
        ∀ q : Q, x.foldl go q = y.foldl go q) →
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      (∀ x, A x → S x = true) ∧ (∀ x, B x → S x = false)

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1.H2 := by
  classical
  intro erase hard A B hA hB disj
  let U := {x | A x = false ∧ B x = false}
  by_cases hu : U.Finite
  · have trim (T : Set (List Bool)) (ht : T.Finite) :
        (fun x => if x ∈ T then false else !B x) ∈ NP := by
      induction T, ht using Set.Finite.induction_on with
      | empty =>
          simp only [Set.notMem_empty,if_false]
          exact hB
      | @insert a T _ _ ih =>
          convert erase _ ih a using 1
          funext x
          by_cases h : x = a <;> simp [h]
    have ha : A ∈ NP := by
      convert trim U hu using 1
      funext x
      by_cases h : x ∈ U
      · rw [if_pos h]
        exact h.1
      rw [if_neg h]
      have hd := disj x
      change ¬(A x = false ∧ B x = false) at h
      cases ha : A x <;> cases hb : B x <;> simp [ha,hb] at h hd ⊢
    refine ⟨A,⟨ha,hA⟩,fun _ h => h,?_⟩
    intro x h
    cases he : A x
    · rfl
    · exact (disj x ⟨he,h⟩).elim
  · by_contra bad
    apply bad
    refine hard A B hA hB disj hu ?_
    intro Q inst go N
    by_contra h
    exact bad (separated A B disj go N
      (fun x y hx hy ha hb eq => h ⟨x,y,hx,hy,ha,hb,eq⟩))

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1
