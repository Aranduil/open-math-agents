import OMAReductions.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1
import Mathlib

/-! Reject one fixed input irrespective of the certificate.
The finite prefix test is compiled into a single TM2 instruction.
On mismatch it restores every popped symbol and simulates the old verifier.
On success it clears the remaining stack and outputs false. -/

namespace DeleteWord
open ComplexityTheory Turing Turing.TM2 BitstringEncoding

variable (T : FinTM2)

abbrev Label := Option (Option T.Λ)
abbrev Entry := T.Γ T.k₀
abbrev St := TM2.Stmt T.Γ (Label T) (T.σ × Bool)
abbrev Conf := TM2.Cfg T.Γ (Label T) (T.σ × Bool)
abbrev Stacks := ∀ k, List (T.Γ k)

def liftCfg (c : T.Cfg) : Conf T :=
  ⟨c.l.map (fun l => some (some l)), (c.var,false), c.stk⟩

def liftStmt : T.Stmt → St T
  | .halt => .halt
  | .goto f => .goto fun s => some (some (f s.1))
  | .push k f q => .push k (fun s => f s.1) (liftStmt q)
  | .pop k f q => .pop k (fun s t => (f s.1 t,false)) (liftStmt q)
  | .peek k f q => .peek k (fun s t => (f s.1 t,false)) (liftStmt q)
  | .load f q => .load (fun s => (f s.1,false)) (liftStmt q)
  | .branch f q r => .branch (fun s => f s.1) (liftStmt q) (liftStmt r)

theorem lift_aux (q : T.Stmt) (s : T.σ) (st : Stacks T) :
    stepAux (liftStmt T q) (s,false) st = liftCfg T (stepAux q s st) := by
  induction q generalizing s st with
  | halt => rfl
  | goto f => rfl
  | push k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r i j =>
    simp only [liftStmt,stepAux]
    cases f s
    · exact j _ _
    · exact i _ _

def input (l : List (Entry T)) : Stacks T := Function.update (fun _ => []) T.k₀ l

theorem input_eq (l : List (Entry T)) : input T l = (initList T l).stk := by
  funext k
  by_cases e : k = T.k₀
  · subst k
    simp [input,initList]
  · simp [input,initList,e]

theorem replace (l l' : List (Entry T)) :
    Function.update (input T l) T.k₀ l' = input T l' := by
  simp [input]
@[simp] theorem readInput (l : List (Entry T)) : input T l T.k₀ = l :=
  Function.update_self _ _ _

def checkPrefix (eq : Entry T → Entry T → Bool) : List (Entry T) → St T → St T
  | [], _ => .goto (fun _ => some none)
  | x::xs, back =>
    .peek T.k₀ (fun s top => (s.1, match top with | some b => eq x b | none => false))
      (.branch Prod.snd
        (.pop T.k₀ (fun s _ => (s.1,false))
          (checkPrefix eq xs (.push T.k₀ (fun _ => x) back))) back)

def clearing (l : List (Entry T)) : Conf T :=
  ⟨some (some none), (T.initialState,false), input T l⟩

theorem success (eq : Entry T → Entry T → Bool) (ref : ∀ x, eq x x = true)
    (xs l : List (Entry T)) (back : St T) :
    stepAux (checkPrefix T eq xs back) (T.initialState,false) (input T (xs++l)) =
      clearing T l := by
  induction xs generalizing back with
  | nil => rfl
  | cons a xs ih =>
    simp only [checkPrefix,stepAux,List.cons_append,readInput,List.head?_cons,
      ref,cond_true,List.tail_cons,replace]
    exact ih _

theorem failure (eq : Entry T → Entry T → Bool) (test : ∀ x y, eq x y = true ↔ x=y)
    (xs l : List (Entry T)) (back : St T) (h : ¬ xs <+: l) :
    stepAux (checkPrefix T eq xs back) (T.initialState,false) (input T l) =
      stepAux back (T.initialState,false) (input T l) := by
  induction xs generalizing l back with
  | nil => exact (h List.nil_prefix).elim
  | cons a xs ih =>
    cases l with
    | nil =>
      simp only [checkPrefix,stepAux,readInput,List.head?_nil,cond_false]
    | cons b l =>
      by_cases e : a=b
      · subst b
        have h' : ¬ xs <+: l := by simpa using h
        simp only [checkPrefix,stepAux,readInput,List.head?_cons,(test a a).mpr rfl,
          cond_true,List.tail_cons,replace]
        rw [ih _ _ h']
        simp only [stepAux,readInput,replace]
      · have d : eq a b = false := Bool.eq_false_iff.mpr (mt (test a b).mp e)
        simp only [checkPrefix,stepAux,readInput,List.head?_cons,d,cond_false]


def drain (reject : T.Γ T.k₁) : St T :=
  .pop T.k₀ (fun s b => (s.1,b.isNone))
        (.branch Prod.snd
          (.push T.k₁ (fun _ => reject) (.load (fun _ => (T.initialState,false)) .halt))
          (.goto (fun _ => some none)))

def wrap (eq : Entry T → Entry T → Bool) (xs : List (Entry T)) (reject : T.Γ T.k₁) :
    FinTM2 := {
  K := T.K
  kFin := T.kFin
  Γk₀Fin := T.Γk₀Fin
  ΛFin := by let _ := T.ΛFin; exact inferInstanceAs (Fintype (Option (Option T.Λ)))
  σFin := by let _ := T.σFin; exact inferInstanceAs (Fintype (T.σ × Bool))
  k₀ := T.k₀
  k₁ := T.k₁
  Γ := T.Γ
  Λ := Label T
  main := none
  σ := T.σ × Bool
  initialState := (T.initialState,false)
  m := fun label => match label with
    | none => checkPrefix T eq xs (.goto (fun _ => some (some T.main)))
    | some none => drain T reject
    | some (some l) => liftStmt T (T.m l)
  }

variable (eq : Entry T → Entry T → Bool) (xs : List (Entry T)) (reject : T.Γ T.k₁)

theorem liftStep (c : Option T.Cfg) :
    (flip bind (wrap T eq xs reject).step) (c.map (liftCfg T)) =
    ((flip bind T.step) c).map (liftCfg T) := by
  rcases c with _|⟨_|l,s,st⟩
  · rfl
  · rfl
  · exact congrArg some (lift_aux T (T.m l) s st)

theorem liftRun (steps : ℕ) (c : Option T.Cfg) :
    (flip bind (wrap T eq xs reject).step)^[steps] (c.map (liftCfg T)) =
    ((flip bind T.step)^[steps] c).map (liftCfg T) := by
  induction steps generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply, liftStep]
    exact ih _

theorem clearRun (l : List (Entry T)) :
    (flip bind (wrap T eq xs reject).step)^[l.length+1] (some (clearing T l)) =
      some (haltList (wrap T eq xs reject) [reject]) := by
  induction l with
  | nil =>
    change some (stepAux (drain T reject)
      (T.initialState,false) (input T [])) = _
    have empty : input T [] = fun _ => [] := by
      funext i
      by_cases e : i=T.k₀
      · subst i
        exact readInput T _
      · simp [input,e]
    rw [empty]
    simp only [drain,stepAux,List.head?_nil,Option.isNone_none,cond_true,List.tail_nil]
    have zero : Function.update (fun k => ([] : List (T.Γ k))) T.k₀ [] = fun _ => [] := empty
    rw [zero]
    congr 1
    change (⟨none,(T.initialState,false),Function.update (fun k => ([] : List (T.Γ k))) T.k₁ [reject]⟩ : Conf T) = liftCfg T (haltList T [reject])
    unfold liftCfg haltList
    congr 1
    funext j
    by_cases h : j=T.k₁
    · subst j
      simp
    · simp [h]
  | cons a l ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have e : (wrap T eq xs reject).step (clearing T (a::l)) = some (clearing T l) := by
      change some (stepAux (drain T reject)
        (T.initialState,false) (input T (a::l))) = _
      simp only [drain,stepAux,readInput,List.head?_cons,Option.isNone_some,cond_false,
        List.tail_cons,replace]
      rfl
    change (flip bind (wrap T eq xs reject).step)^[l.length+1]
      ((wrap T eq xs reject).step (clearing T (a::l))) = _
    rw [e]
    exact ih


theorem start_step (l : List (Entry T)) :
    (wrap T eq xs reject).step (initList (wrap T eq xs reject) l) =
      some (stepAux (checkPrefix T eq xs (.goto (fun _ => some (some T.main))))
        (T.initialState,false) (input T l)) := by
  rw [input_eq]
  rfl

theorem skip (l : List (Entry T)) (test : ∀ x y, eq x y = true ↔ x=y)
    (miss : ¬ xs <+: l) :
    (wrap T eq xs reject).step (initList (wrap T eq xs reject) l) =
      some (liftCfg T (initList T l)) := by
  rw [start_step,failure T eq test _ _ _ miss,input_eq]
  rfl

theorem eraseRun (l : List (Entry T)) (test : ∀ x, eq x x = true) :
    (flip bind (wrap T eq xs reject).step)^[l.length+1+1]
      (some (initList (wrap T eq xs reject) (xs++l))) =
      some (haltList (wrap T eq xs reject) [reject]) := by
  rw [Function.iterate_succ_apply]
  change (flip bind (wrap T eq xs reject).step)^[l.length+1]
    ((wrap T eq xs reject).step (initList (wrap T eq xs reject) (xs++l))) = _
  rw [start_step,success T eq test]
  exact clearRun _ _ _ _ _

theorem passRun (l : List (Entry T)) (test : ∀ x y, eq x y = true ↔ x=y)
    (miss : ¬ xs <+: l) (o : List (T.Γ T.k₁)) (steps : ℕ)
    (h : (flip bind T.step)^[steps] (some (initList T l)) = some (haltList T o)) :
    (flip bind (wrap T eq xs reject).step)^[steps+1]
      (some (initList (wrap T eq xs reject) l)) =
      some (haltList (wrap T eq xs reject) o) := by
  rw [Function.iterate_succ_apply]
  change (flip bind (wrap T eq xs reject).step)^[steps]
    ((wrap T eq xs reject).step (initList (wrap T eq xs reject) l)) = _
  rw [skip T eq xs reject l test miss]
  have e := liftRun T eq xs reject steps (some (initList T l))
  rw [h] at e
  exact e

theorem prefix_equal (z x w : List Bool) (h : delimit (bitEncode z) <+: bitEncode (x,w)) :
    z = x := by
  obtain ⟨l,hl⟩ := h
  change delimit (bitEncode z) ++ l = delimit (bitEncode x) ++ bitEncode w at hl
  have e := congrArg undelimit hl
  rw [undelimit_delimit,undelimit_delimit] at e
  exact bitEncode_injective (congrArg Prod.fst (Option.some.inj e))


set_option maxHeartbeats 800000 in
theorem override (R : List Bool × List Bool → Bool) (hR : IsPolyTime R) (z : List Bool) :
    IsPolyTime (fun t : List Bool × List Bool => if t.1 = z then false else R t) := by
  obtain ⟨old⟩ := hR
  let T := old.tm
  let en : Entry T ≃ Bool := old.inputAlphabet
  let ex : T.Γ T.k₁ ≃ Bool := old.outputAlphabet
  let b := ex.symm false
  let pref := delimit (bitEncode z)
  let xs := pref.map en.symm
  let eq := fun i j : Entry T => decide (en i = en j)
  have he (i j : Entry T) : eq i j = true ↔ i=j := by simp [eq]
  let tm := wrap T eq xs b
  refine ⟨{ tm := tm, inputAlphabet := en, outputAlphabet := ex,
            time := old.time + Polynomial.X + 2, outputsFun := ?_ }⟩
  rintro ⟨x,w⟩
  change TM2OutputsInTime tm ((bitEncode (x,w)).map en.symm)
    (some [ex.symm (if x=z then false else R (x,w))])
    ((old.time + Polynomial.X + 2).eval (bitEncode (x,w)).length)
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  by_cases hit : x = z
  · subst x
    rw [if_pos rfl]
    have ew : bitEncode (z,w) = pref ++ bitEncode w := rfl
    have mapped : (bitEncode (z,w)).map en.symm = xs ++ (bitEncode w).map en.symm := by
      rw [ew,List.map_append]
    erw [mapped]
    rw [ew,List.length_append]
    refine { steps := ((bitEncode w).map en.symm).length+1+1,
             evals_in_steps := ?_, steps_le_m := ?_ }
    · exact eraseRun T eq xs b _ (fun i => (he i i).mpr rfl)
    · rw [List.length_map]; omega
  · rw [if_neg hit]
    have miss : ¬ xs <+: (bitEncode (x,w)).map en.symm := by
      intro h
      have hh := h.map en
      unfold xs at hh
      simp only [List.map_map,Equiv.self_comp_symm,List.map_id] at hh
      exact hit (prefix_equal z x w hh).symm
    have oldrun := old.outputsFun (x,w)
    refine { steps := oldrun.steps+1, evals_in_steps := ?_, steps_le_m := ?_ }
    · exact passRun T eq xs b _ he miss [ex.symm (R (x,w))] oldrun.steps oldrun.evals_in_steps
    · have h : oldrun.steps ≤ old.time.eval (bitEncode (x,w)).length := oldrun.steps_le_m
      omega

theorem delete (L : DecisionProblem) (hL : L ∈ NP) (z : List Bool) :
    (fun x => if x = z then false else L x) ∈ NP := by
  obtain ⟨p,R,hR,eq⟩ := hL
  refine ⟨p,_,override R hR z,?_⟩
  intro x
  by_cases he : x=z
  · simp [he]
  · simpa only [if_neg he] using eq x

end DeleteWord

theorem OMA.solution : OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1.H1 :=
  DeleteWord.delete
