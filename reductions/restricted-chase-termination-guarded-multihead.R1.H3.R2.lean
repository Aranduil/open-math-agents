import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1
import Mathlib

-- Reduction restricted-chase-termination-guarded-multihead.R1.H3.R2
-- Credit: @bigdegenenergy
-- Splits static bounded-treewidth chase satisfiability (H3) into:
--   H1: Computable MSO (S2S) encoding of bounded-treewidth guarded chase runs.
--   H2: Computable emptiness decision procedure for parity tree automata.
--   H3: Computable complementation for nondeterministic parity tree automata.
-- The single open step H3 is standard parity tree automaton complementation,
-- decoupled from chase theory, TGDs, tree decompositions, and MSO structure.

namespace OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

open OMA.S_restricted_chase_termination_guarded_multihead Relation

def H1 : Prop :=
  ∀ W : List Bool → ℕ, Computable W →
  ∃ c : List Bool → List (ℕ × ℕ × ℕ × ℕ), Computable c ∧ ∀ rs, IsGuarded rs →
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  let step := fun (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) => match o with
    | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
    | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
    | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
    | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
    | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
    | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
    | _ => z::s
  (match (c (encRuleSet rs)).foldl step [] with | (0,P)::_ => P (fun _ => 0) | _ => False) ↔
  ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop),
  let A := fun P => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
  let T := A (fun _ => True)
  (∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ), (∀ i, (B i).card ≤ W (encRuleSet rs)) ∧
    (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧ (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t) ∧
  (∀ i, ¬ TransGen E i i) ∧ (∀ i, Set.Finite {j | TransGen E j i}) ∧
  (∀ i, let U := A (fun j => ¬ ReflTransGen E i j); ∃ r ∈ rs.rules, ∃ h,
    (∀ a ∈ r.body, applyAtom h a ∈ A (fun j => TransGen E j i)) ∧ ¬ TriggerSatisfied U r h ∧
    F i = applyAtom h '' {b | b ∈ r.head} ∧ Set.InjOn h {x | x ∉ bodyVars r} ∧
    ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
  ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ T) → TriggerSatisfied T r h

-- Step H2: Computable emptiness decision for nondeterministic parity tree automata.
def H2 : Prop :=
  ∃ emp : (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) → Bool, Computable emp ∧
    ∀ A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ),
      let path := fun (dir : ℕ → Bool) (n : ℕ) => List.ofFn (fun i : Fin n => dir i.val)
      let good := fun p : ℕ → ℕ =>
        ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
      emp A = true ↔
      ∃ (τ : List Bool → ℕ) (ρ : List Bool → ℕ),
        (∀ w, τ w < 2 ^ A.1) ∧
        ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
        (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
        ∀ dir : ℕ → Bool, good (fun n => A.2.2.2.1.getD (ρ (path dir n)) 0)

-- Step H3: Computable complementation for nondeterministic parity tree automata.
def H3 : Prop :=
  ∃ comp : (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) →
      (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)),
    Computable comp ∧
    ∀ A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ),
      let path := fun (dir : ℕ → Bool) (n : ℕ) => List.ofFn (fun i : Fin n => dir i.val)
      let good := fun p : ℕ → ℕ =>
        ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
      let acc := fun (M : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) (τ : List Bool → ℕ) =>
        ∃ ρ : List Bool → ℕ,
          ρ [] ∈ M.2.2.1 ∧ (∀ w, ρ w < M.2.1) ∧
          (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.2.2.2.2) ∧
          ∀ dir : ℕ → Bool, good (fun n => M.2.2.2.1.getD (ρ (path dir n)) 0)
      (comp A).1 = A.1 ∧
      ∀ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.1) →
        (acc (comp A) τ ↔ ¬ acc A τ)

lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : (fun n : ℕ => 2 ^ n) = fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => 2 * v) n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih]
  rw [h]
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))

lemma primrec_testBit : Primrec₂ (fun a i : ℕ => a.testBit i) := by
  have hbodd : ∀ n : ℕ, (n % 2 != 0) = n.bodd := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.bodd_succ]
      cases hm : m.bodd <;> simp [hm] at ih ⊢ <;> omega
  have h : (fun p : ℕ × ℕ => p.1.testBit p.2) = fun p => Nat.bodd (p.1 / 2 ^ p.2) := by
    funext ⟨a, i⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hbodd]
  exact Primrec.to₂ (Primrec.of_eq
    (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd)))
    (fun p => (congrFun h p).symm))

lemma primrec_list_range : Primrec List.range := by
  have h : List.range = fun n => (Nat.rec (motive := fun _ => List ℕ) [] (fun m acc => m :: acc) n).reverse := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ, ih, List.reverse_cons]
  rw [h]
  exact Primrec.list_reverse.comp
    (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List ℕ))
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

lemma primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : (fun a => (f a).filter (p a)) =
      fun a => List.rec (motive := fun _ => List β) [] (fun x _ acc => bif p a x then x :: acc else acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).map (g a)) := by
  have h : (fun a => (f a).map (g a)) =
      fun a => List.rec (motive := fun _ => List γ) [] (fun x _ acc => g a x :: acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.list_cons.comp
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_getD0 : Primrec₂ (fun l : List ℕ => fun q : ℕ => l.getD q 0) := by
  change Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

lemma computable_list_casesOn {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × List β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a => match f a with | [] => g a | x :: xs => h a (x, xs)) := by
  let split : List β → Option (β × List β) := fun l => match l with | [] => none | x :: xs => some (x, xs)
  have hsplit : Primrec split :=
    Primrec.of_eq
      (Primrec.list_rec Primrec.id (Primrec.const none)
        (Primrec.to₂ (Primrec.option_some.comp ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))))
      (fun l => by cases l <;> rfl)
  have heq : (fun a => match f a with | [] => g a | x :: xs => h a (x, xs)) =
      fun a => Option.casesOn (split (f a)) (g a) (fun p => h a p) := by
    funext a; cases f a <;> rfl
  rw [heq]
  exact Computable.option_casesOn (hsplit.to_comp.comp hf) hg hh

lemma computable_list_casesOn_id {β σ : Type} [Primcodable β] [Primcodable σ]
    {g : List β → σ} {h : List β → β × List β → σ}
    (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun l : List β => match l with | [] => g l | x :: xs => h l (x, xs)) :=
  Computable.of_eq (computable_list_casesOn Computable.id hg hh) (fun l => by cases l <;> rfl)

lemma list_foldl_eq_nat_rec {α β : Type} (f : β → α → β) (init : β) (l : List α) :
    l.foldl f init =
      Nat.rec (motive := fun _ => β) init
        (fun idx acc => match l[idx]? with | none => acc | some x => f acc x) l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    have hpref : ∀ n ≤ xs.length,
        Nat.rec (motive := fun _ => β) init
          (fun idx acc => match (xs ++ [x])[idx]? with | none => acc | some y => f acc y) n =
        Nat.rec (motive := fun _ => β) init
          (fun idx acc => match xs[idx]? with | none => acc | some y => f acc y) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ihm =>
        have hm : m < xs.length := Nat.lt_of_succ_le hn
        simp only [ihm (Nat.le_of_lt hm), List.getElem?_append_left hm]
    simp only [hpref xs.length le_rfl, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, ← ih]

lemma computable_foldl {α β : Type} [Primcodable α] [Primcodable β]
    {f : β → α → β} (hf : Computable₂ f) (init : β) :
    Computable (fun l : List α => l.foldl f init) := by
  have heq : (fun l : List α => l.foldl f init) =
      fun l => Nat.rec (motive := fun _ => β) init
        (fun idx acc => match l[idx]? with | none => acc | some x => f acc x) l.length :=
    funext fun l => list_foldl_eq_nat_rec f init l
  rw [heq]
  have hstep : Computable₂ (fun (l : List α) (p : ℕ × β) =>
      match l[p.1]? with | none => p.2 | some x => f p.2 x) := by
    change Computable (fun q : List α × ℕ × β =>
      match q.1[q.2.1]? with | none => q.2.2 | some x => f q.2.2 x)
    refine Computable.of_eq
      (Computable.option_casesOn
        (Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
        (Computable.to₂ (hf.comp ((Computable.snd.comp Computable.snd).comp Computable.fst) Computable.snd))) ?_
    rintro ⟨l, idx, acc⟩; dsimp only; cases l[idx]? <;> rfl
  refine Computable.of_eq (Computable.nat_rec (Primrec.list_length.to_comp) (Computable.const init) hstep) ?_
  intro l
  rfl

set_option maxHeartbeats 800000 in
lemma exists_s2s_decider : H2 → H3 →
    ∃ dec : List (ℕ × ℕ × ℕ × ℕ) → Bool, Computable dec ∧
      ∀ prog : List (ℕ × ℕ × ℕ × ℕ),
        let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
        let step := fun (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) => match o with
          | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
          | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
          | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
          | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
          | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
          | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
          | _ => z::s
        dec prog = true ↔
          match prog.foldl step [] with | (0,P)::_ => P (fun _ => 0) | _ => False := by
  intro h2 h3
  obtain ⟨emp, cemp, hemp⟩ := h2
  obtain ⟨comp, ccomp, hcomp⟩ := h3
  let PTAT := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)
  let path : (ℕ → Bool) → ℕ → List Bool := fun dir n => List.ofFn (fun i : Fin n => dir i.val)
  let good : (ℕ → ℕ) → Prop := fun p =>
    ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
  let acc : PTAT → (List Bool → ℕ) → Prop := fun M τ =>
    ∃ ρ : List Bool → ℕ,
      ρ [] ∈ M.2.2.1 ∧ (∀ w, ρ w < M.2.1) ∧
      (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.2.2.2.2) ∧
      ∀ dir : ℕ → Bool, good (fun n => M.2.2.2.1.getD (ρ (path dir n)) 0)
  let emptyA : ℕ → PTAT := fun k => (k, 0, [], [], [])
  let subA : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 1, [0], [0],
      ((List.range (2 ^ k)).filter (fun a => !a.testBit i || a.testBit j)).map (fun a => (0, a, 0, 0)))
  let succ0A : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 2, [0], [0, 0],
      (List.range (2 ^ k)).map (fun a => (0, a, if a.testBit i then 1 else 0, 0)) ++
      ((List.range (2 ^ k)).filter (fun a => a.testBit j)).map
        (fun a => (1, a, if a.testBit i then 1 else 0, 0)))
  let succ1A : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 2, [0], [0, 0],
      (List.range (2 ^ k)).map (fun a => (0, a, 0, if a.testBit i then 1 else 0)) ++
      ((List.range (2 ^ k)).filter (fun a => a.testBit j)).map
        (fun a => (1, a, 0, if a.testBit i then 1 else 0)))
  let unionA : PTAT → PTAT → PTAT := fun A₁ A₂ =>
    (A₁.1, A₁.2.1 + A₂.2.1,
      A₁.2.2.1.filter (fun q => decide (q < A₁.2.1)) ++
        (A₂.2.2.1.filter (fun q => decide (q < A₂.2.1))).map (· + A₁.2.1),
      (List.range A₁.2.1).map (fun q => A₁.2.2.2.1.getD q 0) ++
        (List.range A₂.2.1).map (fun q => A₂.2.2.2.1.getD q 0),
      A₁.2.2.2.2.filter (fun t => decide (t.1 < A₁.2.1 ∧ t.2.2.1 < A₁.2.1 ∧ t.2.2.2 < A₁.2.1)) ++
        (A₂.2.2.2.2.filter (fun t => decide (t.1 < A₂.2.1 ∧ t.2.2.1 < A₂.2.1 ∧ t.2.2.2 < A₂.2.1))).map
          (fun t => (t.1 + A₁.2.1, t.2.1, t.2.2.1 + A₁.2.1, t.2.2.2 + A₁.2.1)))
  let projA : PTAT → PTAT := fun A =>
    (A.1 - 1, A.2.1, A.2.2.1, A.2.2.2.1,
      (A.2.2.2.2.filter (fun t => decide (t.2.1 < 2 ^ A.1))).map
        (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2)))
  let ptaStep : List PTAT → ℕ × ℕ × ℕ × ℕ → List PTAT := fun st op =>
    match op with
    | (0, k, i, j) => subA k i j :: st
    | (1, k, i, j) => succ0A k i j :: st
    | (2, k, i, j) => succ1A k i j :: st
    | (3, _, _, _) =>
      match st with
      | A₂ :: A₁ :: r => if A₁.1 = A₂.1 then unionA A₁ A₂ :: r else emptyA 0 :: r
      | _ => emptyA 0 :: st
    | (4, _, _, _) =>
      match st with
      | A :: r => comp A :: r
      | [] => [emptyA 0]
    | (5, _, _, _) =>
      match st with
      | A :: r => match A.1 with | _ + 1 => projA A :: r | 0 => emptyA 0 :: st
      | [] => [emptyA 0]
    | _ => emptyA 0 :: st
  let evalProg : List (ℕ × ℕ × ℕ × ℕ) → Bool := fun prog =>
    match prog.foldl ptaStep [] with
    | A :: _ => if A.1 = 0 then emp A else false
    | [] => false
  have hgood0 : good (fun _ => 0) :=
    ⟨0, ⟨0, rfl⟩, fun N => ⟨N, le_rfl, rfl⟩, ⟨0, fun _ _ => le_rfl⟩⟩
  have hempty : ∀ k τ, ¬ acc (emptyA k) τ := by
    rintro k τ ⟨ρ, _, hlt, _, _⟩; exact Nat.not_lt_zero _ (hlt [])
  have hsub : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (subA k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ w).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, hlt, htr, _⟩ w hi
      have h0 : ∀ u, ρ u = 0 := fun u => Nat.lt_one_iff.mp (hlt u)
      have hm := htr w
      simp only [subA, h0, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
        true_and, and_true] at hm
      obtain ⟨a, ⟨_, hcond⟩, rfl⟩ := hm
      simp [hi] at hcond; exact hcond
    · intro h
      refine ⟨fun _ => 0, by simp [subA], fun _ => Nat.zero_lt_one, fun w => ?_, fun _ => ?_⟩
      · simp only [subA, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
          true_and, and_true]
        refine ⟨τ w, ⟨hb w, ?_⟩, rfl⟩
        cases hi : (τ w).testBit i
        · simp
        · simp [h w hi]
      · simpa [subA] using hgood0
  have hsucc0 : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (succ0A k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, _, htr, _⟩ w hi
      have hm1 := htr w
      simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm1
      have hleft : ρ (w ++ [false]) = 1 := by
        rcases hm1 with ⟨a, _, _, rfl, hL, _⟩ | ⟨a, _, _, rfl, hL, _⟩ <;> simpa [hi] using hL.symm
      have hm2 := htr (w ++ [false])
      rw [hleft] at hm2
      simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm2
      rcases hm2 with ⟨_, _, h01, _, _, _⟩ | ⟨a, ⟨_, hj⟩, _, rfl, _, _⟩
      · exact absurd h01 (by decide)
      · exact hj
    · intro h
      let ρ : List Bool → ℕ := fun w =>
        match w.reverse with | false :: u => if (τ u.reverse).testBit i then 1 else 0 | _ => 0
      refine ⟨ρ, by simp [succ0A, ρ], fun w => ?_, fun w => ?_, fun dir => ?_⟩
      · dsimp [ρ]; cases w.reverse with | nil => simp [succ0A] | cons b u =>
        cases b with | true => simp [succ0A] | false => dsimp only; split_ifs <;> simp [succ0A]
      · have hL : ρ (w ++ [false]) = if (τ w).testBit i = true then 1 else 0 := by simp [ρ]
        have hR : ρ (w ++ [true]) = 0 := by simp [ρ]
        rw [hL, hR]
        simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq]
        cases hrev : w.reverse with
        | nil => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
        | cons b u =>
          cases b with
          | true => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
          | false =>
            have hw : w = u.reverse ++ [false] := by have := congrArg List.reverse hrev; simpa using this
            cases hti : (τ u.reverse).testBit i with
            | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev, hti]⟩
            | true =>
              right; refine ⟨τ w, ⟨hb w, ?_⟩, by simp [ρ, hrev, hti]⟩
              rw [hw]; exact h u.reverse hti
      · have hp : (fun n => (succ0A k i j).2.2.2.1.getD (ρ (path dir n)) 0) = fun _ => 0 := by
          funext n; dsimp [succ0A]; cases ρ (path dir n) with | zero => rfl | succ m =>
          cases m with | zero => rfl | succ _ => rfl
        rw [hp]; exact hgood0
  have hsucc1 : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (succ1A k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, _, htr, _⟩ w hi
      have hm1 := htr w
      simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm1
      have hright : ρ (w ++ [true]) = 1 := by
        rcases hm1 with ⟨a, _, _, rfl, _, hR⟩ | ⟨a, _, _, rfl, _, hR⟩ <;> simpa [hi] using hR.symm
      have hm2 := htr (w ++ [true])
      rw [hright] at hm2
      simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm2
      rcases hm2 with ⟨_, _, h01, _, _, _⟩ | ⟨a, ⟨_, hj⟩, _, rfl, _, _⟩
      · exact absurd h01 (by decide)
      · exact hj
    · intro h
      let ρ : List Bool → ℕ := fun w =>
        match w.reverse with | true :: u => if (τ u.reverse).testBit i then 1 else 0 | _ => 0
      refine ⟨ρ, by simp [succ1A, ρ], fun w => ?_, fun w => ?_, fun dir => ?_⟩
      · dsimp [ρ]; cases w.reverse with | nil => simp [succ1A] | cons b u =>
        cases b with | false => simp [succ1A] | true => dsimp only; split_ifs <;> simp [succ1A]
      · have hL : ρ (w ++ [false]) = 0 := by simp [ρ]
        have hR : ρ (w ++ [true]) = if (τ w).testBit i = true then 1 else 0 := by simp [ρ]
        rw [hL, hR]
        simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq]
        cases hrev : w.reverse with
        | nil => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
        | cons b u =>
          cases b with
          | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
          | true =>
            have hw : w = u.reverse ++ [true] := by have := congrArg List.reverse hrev; simpa using this
            cases hti : (τ u.reverse).testBit i with
            | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev, hti]⟩
            | true =>
              right; refine ⟨τ w, ⟨hb w, ?_⟩, by simp [ρ, hrev, hti]⟩
              rw [hw]; exact h u.reverse hti
      · have hp : (fun n => (succ1A k i j).2.2.2.1.getD (ρ (path dir n)) 0) = fun _ => 0 := by
          funext n; dsimp [succ1A]; cases ρ (path dir n) with | zero => rfl | succ m =>
          cases m with | zero => rfl | succ _ => rfl
        rw [hp]; exact hgood0
  have hunion_pL : ∀ (A₁ A₂ : PTAT) {q}, q < A₁.2.1 →
      (unionA A₁ A₂).2.2.2.1.getD q 0 = A₁.2.2.2.1.getD q 0 := by
    intro A₁ A₂ q hq
    simp only [unionA, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hq])]; simp [hq]
  have hunion_pR : ∀ (A₁ A₂ : PTAT) {q}, q < A₂.2.1 →
      (unionA A₁ A₂).2.2.2.1.getD (q + A₁.2.1) 0 = A₂.2.2.2.1.getD q 0 := by
    intro A₁ A₂ q hq
    simp only [unionA, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]; simp [hq]
  have hunion : ∀ (A₁ A₂ : PTAT) τ, acc (unionA A₁ A₂) τ ↔ acc A₁ τ ∨ acc A₂ τ := by
    intro A₁ A₂ τ
    constructor
    · rintro ⟨ρ, hinit, hlt, htr, hpar⟩
      simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hinit
      rcases hinit with ⟨hi1, hlt0⟩ | ⟨q₀, ⟨hi2, _⟩, hq0⟩
      · have hltw : ∀ w, ρ w < A₁.2.1 := by
          intro w; induction w using List.reverseRecOn with
          | nil => exact hlt0
          | append_singleton u b ih =>
            have hm := htr u
            simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
            rcases hm with ⟨_, _, hL, hR⟩ | ⟨t, _, heq⟩
            · cases b <;> assumption
            · have : t.1 + A₁.2.1 = ρ u := congrArg Prod.fst heq; omega
        left; refine ⟨ρ, hi1, hltw, fun w => ?_, fun dir => ?_⟩
        · have hm := htr w
          simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
          rcases hm with ⟨hm1, _⟩ | ⟨t, _, heq⟩
          · exact hm1
          · have h1 := hltw w; have : t.1 + A₁.2.1 = ρ w := congrArg Prod.fst heq; omega
        · have hpeq : (fun n => A₁.2.2.2.1.getD (ρ (path dir n)) 0) =
              (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => (hunion_pL A₁ A₂ (hltw _)).symm
          rw [hpeq]; exact hpar dir
      · have hgew : ∀ w, A₁.2.1 ≤ ρ w := by
          intro w; induction w using List.reverseRecOn with
          | nil => omega
          | append_singleton u b ih =>
            have hm := htr u
            simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
            rcases hm with ⟨_, h1, _, _⟩ | ⟨t, _, heq⟩
            · omega
            · cases b
              · have : t.2.2.1 + A₁.2.1 = ρ (u ++ [false]) := congrArg (fun x => x.2.2.1) heq; omega
              · have : t.2.2.2 + A₁.2.1 = ρ (u ++ [true]) := congrArg (fun x => x.2.2.2) heq; omega
        have hstep : ∀ w, ρ w - A₁.2.1 < A₂.2.1 ∧
            (ρ w - A₁.2.1, τ w, ρ (w ++ [false]) - A₁.2.1, ρ (w ++ [true]) - A₁.2.1) ∈ A₂.2.2.2.2 := by
          intro w
          have hm := htr w
          simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
          rcases hm with ⟨_, h1, _, _⟩ | ⟨t, ⟨ht, ht1, htL, htR⟩, heq⟩
          · have := hgew w; omega
          · have h1 : t.1 + A₁.2.1 = ρ w := congrArg Prod.fst heq
            have h2 : t.2.1 = τ w := congrArg (fun x => x.2.1) heq
            have hL : t.2.2.1 + A₁.2.1 = ρ (w ++ [false]) := congrArg (fun x => x.2.2.1) heq
            have hR : t.2.2.2 + A₁.2.1 = ρ (w ++ [true]) := congrArg (fun x => x.2.2.2) heq
            refine ⟨by omega, ?_⟩
            have : (ρ w - A₁.2.1, τ w, ρ (w ++ [false]) - A₁.2.1, ρ (w ++ [true]) - A₁.2.1) = t := by
              rcases t with ⟨a, b, c, d⟩; dsimp at h1 h2 hL hR
              simp only [Prod.mk.injEq]
              exact ⟨by omega, by omega, by omega, by omega⟩
            rw [this]; exact ht
        right; refine ⟨fun w => ρ w - A₁.2.1, ?_, fun w => (hstep w).1, fun w => (hstep w).2, fun dir => ?_⟩
        · dsimp only
          have : ρ [] - A₁.2.1 = q₀ := by omega
          rw [this]; exact hi2
        · have hpeq : (fun n => A₂.2.2.2.1.getD (ρ (path dir n) - A₁.2.1) 0) =
              (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) := by
            funext n
            have := hunion_pR A₁ A₂ (hstep (path dir n)).1
            rw [Nat.sub_add_cancel (hgew (path dir n))] at this
            exact this.symm
          rw [hpeq]; exact hpar dir
    · rintro (⟨ρ, hinit, hlt, htr, hpar⟩ | ⟨ρ, hinit, hlt, htr, hpar⟩)
      · refine ⟨ρ, ?_, fun w => Nat.lt_add_right _ (hlt w), fun w => ?_, fun dir => ?_⟩
        · simp only [unionA, List.mem_append, List.mem_filter, decide_eq_true_eq]
          left; exact ⟨hinit, hlt []⟩
        · simp only [unionA, List.mem_append, List.mem_filter, decide_eq_true_eq]
          left; exact ⟨htr w, hlt w, hlt _, hlt _⟩
        · have hpeq : (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) =
              (fun n => A₁.2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => hunion_pL A₁ A₂ (hlt _)
          rw [hpeq]; exact hpar dir
      · refine ⟨fun w => ρ w + A₁.2.1, ?_, fun w => by dsimp only [unionA]; have := hlt w; omega, fun w => ?_, fun dir => ?_⟩
        · simp only [unionA, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
          right; exact ⟨ρ [], ⟨hinit, hlt []⟩, rfl⟩
        · simp only [unionA, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
          right; exact ⟨(ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])), ⟨htr w, hlt w, hlt _, hlt _⟩, rfl⟩
        · have hpeq : (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n) + A₁.2.1) 0) =
              (fun n => A₂.2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => hunion_pR A₁ A₂ (hlt _)
          rw [hpeq]; exact hpar dir
  have hproj : ∀ (A : PTAT) k, A.1 = k + 1 → ∀ τ, (∀ w, τ w < 2 ^ k) →
      (acc (projA A) τ ↔ ∃ X : List Bool → Bool, acc A (fun w => 2 * τ w + (X w).toNat)) := by
    intro A k ha τ hb
    constructor
    · rintro ⟨ρ, hinit, hlt, htr, hpar⟩
      have hex : ∀ w, ∃ b : Bool,
          (ρ w, 2 * τ w + b.toNat, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2 := by
        intro w
        have hm := htr w
        simp only [projA, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
        obtain ⟨⟨q, a, qL, qR⟩, ⟨ht, _⟩, heq⟩ := hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hdiv, rfl, rfl⟩ := heq
        refine ⟨decide (a % 2 = 1), ?_⟩
        have haeq : 2 * (a / 2) + (decide (a % 2 = 1)).toNat = a := by
          by_cases hmod : a % 2 = 1 <;> simp [hmod] <;> omega
        rw [← hdiv, haeq]; exact ht
      choose X hX using hex
      exact ⟨X, ρ, hinit, hlt, hX, hpar⟩
    · rintro ⟨X, ρ, hinit, hlt, htr, hpar⟩
      refine ⟨ρ, hinit, hlt, fun w => ?_, hpar⟩
      simp only [projA, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨(ρ w, 2 * τ w + (X w).toNat, ρ (w ++ [false]), ρ (w ++ [true])), ⟨htr w, ?_⟩, ?_⟩
      · rw [ha, pow_succ]; have := hb w; cases X w <;> simp <;> omega
      · simp only [Prod.mk.injEq, true_and, and_true]; cases X w <;> simp <;> omega
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  let semStep : List (ℕ × ((List Bool → ℕ) → Prop)) → ℕ × ℕ × ℕ × ℕ →
      List (ℕ × ((List Bool → ℕ) → Prop)) := fun s o => match o with
    | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
    | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
    | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
    | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
    | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
    | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
    | _ => z::s
  let StackRel : List PTAT → List (ℕ × ((List Bool → ℕ) → Prop)) → Prop := fun stA stP =>
    stA.length = stP.length ∧
    ∀ i (hA : i < stA.length) (hP : i < stP.length),
      (stA[i]'hA).1 = (stP[i]'hP).1 ∧
      ∀ τ, (∀ w, τ w < 2 ^ (stA[i]'hA).1) → (acc (stA[i]'hA) τ ↔ (stP[i]'hP).2 τ)
  have hcons : ∀ {A : PTAT} {k P stA stP}, A.1 = k →
      (∀ τ, (∀ w, τ w < 2 ^ k) → (acc A τ ↔ P τ)) → StackRel stA stP →
      StackRel (A :: stA) ((k, P) :: stP) := by
    intro A k P stA stP h1 h2 hr
    refine ⟨by simp [hr.1], fun i hA hP => ?_⟩
    cases i with
    | zero => exact ⟨h1, fun τ hb => h2 τ (h1 ▸ hb)⟩
    | succ m => exact hr.2 m (Nat.lt_of_succ_lt_succ hA) (Nat.lt_of_succ_lt_succ hP)
  have hstep_rel : ∀ {stA stP}, StackRel stA stP → ∀ op, StackRel (ptaStep stA op) (semStep stP op) := by
    intro stA stP hr ⟨tag, k, i, j⟩
    match tag with
    | 0 => exact hcons rfl (hsub k i j) hr
    | 1 => exact hcons rfl (hsucc0 k i j) hr
    | 2 => exact hcons rfl (hsucc1 k i j) hr
    | 3 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A₂ rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p₂ rP => cases rA with
          | nil => cases rP with
            | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
            | cons _ _ => exact absurd hr.1 (by simp)
          | cons A₁ rA' => cases rP with
            | nil => exact absurd hr.1 (by simp)
            | cons p₁ rP' =>
              have hrel2 := hr.2 0 (by simp) (by simp)
              have hrel1 := hr.2 1 (by simp) (by simp)
              have hrest : StackRel rA' rP' :=
                ⟨by have := hr.1; simp at this; omega,
                 fun m h1 h2 => hr.2 (m + 2) (by simp; omega) (by simp; omega)⟩
              dsimp [ptaStep, semStep, z]
              dsimp at hrel1 hrel2
              rw [hrel1.1, hrel2.1]
              split_ifs with heq
              · refine hcons (by simp [unionA, hrel1.1]) (fun τ hb => ?_) hrest
                rw [hunion, hrel1.2 τ (by rw [hrel1.1]; exact hb),
                  hrel2.2 τ (by rw [hrel2.1, ← heq]; exact hb)]
              · exact hcons rfl (fun τ _ => by simp [hempty]) hrest
    | 4 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p rP =>
          have hrel0 := hr.2 0 (by simp) (by simp)
          have hrest : StackRel rA rP :=
            ⟨by have := hr.1; simp at this; omega,
             fun m h1 h2 => hr.2 (m + 1) (by simp; omega) (by simp; omega)⟩
          dsimp [ptaStep, semStep]; dsimp at hrel0
          have hcompA := hcomp A
          dsimp only at hcompA
          refine hcons (hcompA.1.trans hrel0.1) (fun τ hb => ?_) hrest
          exact (hcompA.2 τ (by rw [hrel0.1]; exact hb)).trans
            (not_congr (hrel0.2 τ (by rw [hrel0.1]; exact hb)))
    | 5 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p rP =>
          have hrel0 := hr.2 0 (by simp) (by simp)
          have hrest : StackRel rA rP :=
            ⟨by have := hr.1; simp at this; omega,
             fun m h1 h2 => hr.2 (m + 1) (by simp; omega) (by simp; omega)⟩
          dsimp [ptaStep, semStep, z]; dsimp at hrel0
          rcases p with ⟨kp, P⟩; dsimp at hrel0
          cases kp with
          | zero => rw [hrel0.1]; exact hcons rfl (fun τ _ => by simp [hempty]) hr
          | succ k' =>
            have hAk : A.1 = k' + 1 := hrel0.1
            rw [hAk]
            refine hcons (by simp [projA, hAk]) (fun τ hb => ?_) hrest
            rw [hproj A k' hAk τ hb]
            constructor
            · rintro ⟨X, hacc⟩
              refine ⟨X, (hrel0.2 _ ?_).mp hacc⟩
              intro w; rw [hAk, pow_succ]; have := hb w; cases X w <;> simp <;> omega
            · rintro ⟨X, hP⟩
              refine ⟨X, (hrel0.2 _ ?_).mpr hP⟩
              intro w; rw [hAk, pow_succ]; have := hb w; cases X w <;> simp <;> omega
    | _ + 6 => exact hcons rfl (fun τ _ => by simp [hempty]) hr
  clear hgood0 hempty hsub hsucc0 hsucc1 hunion_pL hunion_pR hunion hproj hcons
  have hfold_rel : ∀ prog : List (ℕ × ℕ × ℕ × ℕ),
      StackRel (prog.foldl ptaStep []) (prog.foldl semStep []) := by
    intro prog
    suffices ∀ stA stP, StackRel stA stP → StackRel (prog.foldl ptaStep stA) (prog.foldl semStep stP) by
      exact this [] [] ⟨rfl, fun _ h _ => (Nat.not_lt_zero _ h).elim⟩
    induction prog with
    | nil => intro _ _ hr; exact hr
    | cons op rest ih => intro stA stP hr; exact ih _ _ (hstep_rel hr op)
  clear hstep_rel
  have hpr_sub : Primrec (fun x : ℕ × ℕ × ℕ => subA x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 1).pair ((Primrec.const [0]).pair ((Primrec.const [0]).pair ?_)))
    refine primrec_list_map ?_
      (Primrec.to₂ ((Primrec.const 0).pair (Primrec.snd.pair ((Primrec.const 0).pair (Primrec.const 0)))))
    refine primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
    change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => !p.2.testBit p.1.2.1 || p.2.testBit p.1.2.2)
    refine Primrec.of_eq
      (Primrec.cond
        (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const true)) ?_
    rintro ⟨⟨_, i, j⟩, a⟩; cases a.testBit i <;> cases a.testBit j <;> rfl
  have hpr_succ0 : Primrec (fun x : ℕ × ℕ × ℕ => succ0A x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 2).pair ((Primrec.const [0]).pair ((Primrec.const [0, 0]).pair ?_)))
    refine Primrec.list_append.comp ?_ ?_
    · refine primrec_list_map (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (0, p.2, if p.2.testBit p.1.2.1 = true then 1 else 0, 0))
      refine Primrec.of_eq
        ((Primrec.const 0).pair (Primrec.snd.pair
          ((Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0)).pair (Primrec.const 0)))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
    · refine primrec_list_map
        (primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst))
          (Primrec.to₂ (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (1, p.2, if p.2.testBit p.1.2.1 = true then 1 else 0, 0))
      refine Primrec.of_eq
        ((Primrec.const 1).pair (Primrec.snd.pair
          ((Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0)).pair (Primrec.const 0)))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
  have hpr_succ1 : Primrec (fun x : ℕ × ℕ × ℕ => succ1A x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 2).pair ((Primrec.const [0]).pair ((Primrec.const [0, 0]).pair ?_)))
    refine Primrec.list_append.comp ?_ ?_
    · refine primrec_list_map (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (0, p.2, 0, if p.2.testBit p.1.2.1 = true then 1 else 0))
      refine Primrec.of_eq
        ((Primrec.const 0).pair (Primrec.snd.pair
          ((Primrec.const 0).pair (Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0))))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
    · refine primrec_list_map
        (primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst))
          (Primrec.to₂ (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (1, p.2, 0, if p.2.testBit p.1.2.1 = true then 1 else 0))
      refine Primrec.of_eq
        ((Primrec.const 1).pair (Primrec.snd.pair
          ((Primrec.const 0).pair (Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0))))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
  have hltb : Primrec₂ (fun a b : ℕ => decide (a < b)) := Primrec.to₂ (PrimrecPred.decide Primrec.nat_lt)
  have hfilterLt : Primrec₂ (fun (l : List ℕ) (n : ℕ) => l.filter (fun q => decide (q < n))) :=
    Primrec.to₂ (primrec_list_filter Primrec.fst (Primrec.to₂ (hltb.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
  have hmapAdd : Primrec₂ (fun (l : List ℕ) (n : ℕ) => l.map (· + n)) :=
    Primrec.to₂ (primrec_list_map Primrec.fst (Primrec.to₂ (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
  have hprioPad : Primrec₂ (fun (p : List ℕ) (n : ℕ) => (List.range n).map (fun q => p.getD q 0)) :=
    Primrec.to₂ (primrec_list_map (primrec_list_range.comp Primrec.snd)
      (Primrec.to₂ (primrec_getD0.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  have htransFilter : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) =>
      ts.filter (fun t => decide (t.1 < n ∧ t.2.2.1 < n ∧ t.2.2.2 < n))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      p.1.filter (fun t => decide (t.1 < p.2 ∧ t.2.2.1 < p.2 ∧ t.2.2.2 < p.2)))
    refine primrec_list_filter Primrec.fst ?_
    change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      decide (x.2.1 < x.1.2 ∧ x.2.2.2.1 < x.1.2 ∧ x.2.2.2.2 < x.1.2))
    have hn : Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have c1 := hltb.comp (Primrec.fst.comp Primrec.snd) hn
    have c2 := hltb.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn
    have c3 := hltb.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn
    refine Primrec.of_eq (Primrec.cond c1 (Primrec.cond c2 c3 (Primrec.const false)) (Primrec.const false)) ?_
    rintro ⟨⟨_, n⟩, t⟩
    by_cases h1 : t.1 < n <;> by_cases h2 : t.2.2.1 < n <;> by_cases h3 : t.2.2.2 < n <;> simp [h1, h2, h3]
  have htransShift : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) =>
      ts.map (fun t => (t.1 + n, t.2.1, t.2.2.1 + n, t.2.2.2 + n))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      p.1.map (fun t => (t.1 + p.2, t.2.1, t.2.2.1 + p.2, t.2.2.2 + p.2)))
    refine primrec_list_map Primrec.fst ?_
    change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (x.2.1 + x.1.2, x.2.2.1, x.2.2.2.1 + x.1.2, x.2.2.2.2 + x.1.2))
    have hn : Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) hn).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn).pair
         (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn)))
  have htransProj : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) =>
      (ts.filter (fun t => decide (t.2.1 < 2 ^ k))).map (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (p.1.filter (fun t => decide (t.2.1 < 2 ^ p.2))).map (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2)))
    refine primrec_list_map ?_ ?_
    · refine primrec_list_filter Primrec.fst ?_
      change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        decide (x.2.2.1 < 2 ^ x.1.2))
      exact hltb.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_pow2.comp (Primrec.snd.comp Primrec.fst))
    · change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        (x.2.1, x.2.2.1 / 2, x.2.2.2.1, x.2.2.2.2))
      exact (Primrec.fst.comp Primrec.snd).pair
        ((Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hpr_union : Primrec (fun p : PTAT × PTAT => unionA p.1 p.2) := by
    have hA1s : Primrec (fun p : PTAT × PTAT => p.1.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.fst
    have hA2s : Primrec (fun p : PTAT × PTAT => p.2.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.snd
    have hA1i : Primrec (fun p : PTAT × PTAT => p.1.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.fst
    have hA2i : Primrec (fun p : PTAT × PTAT => p.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd
    have hA1p : Primrec (fun p : PTAT × PTAT => p.1.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
    have hA2p : Primrec (fun p : PTAT × PTAT => p.2.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.snd
    have hA1t : Primrec (fun p : PTAT × PTAT => p.1.2.2.2.2) := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
    have hA2t : Primrec (fun p : PTAT × PTAT => p.2.2.2.2.2) := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.snd
    have u1 : Primrec (fun p : PTAT × PTAT => p.1.1) := Primrec.fst.comp Primrec.fst
    have u2 : Primrec (fun p : PTAT × PTAT => p.1.2.1 + p.2.2.1) := Primrec.nat_add.comp hA1s hA2s
    have u3 : Primrec (fun p : PTAT × PTAT =>
        p.1.2.2.1.filter (fun q => decide (q < p.1.2.1)) ++
        (p.2.2.2.1.filter (fun q => decide (q < p.2.2.1))).map (· + p.1.2.1)) :=
      Primrec.list_append.comp (hfilterLt.comp hA1i hA1s) (hmapAdd.comp (hfilterLt.comp hA2i hA2s) hA1s)
    have u4 : Primrec (fun p : PTAT × PTAT =>
        (List.range p.1.2.1).map (fun q => p.1.2.2.2.1.getD q 0) ++
        (List.range p.2.2.1).map (fun q => p.2.2.2.2.1.getD q 0)) :=
      Primrec.list_append.comp (hprioPad.comp hA1p hA1s) (hprioPad.comp hA2p hA2s)
    have u5 : Primrec (fun p : PTAT × PTAT =>
        p.1.2.2.2.2.filter (fun t => decide (t.1 < p.1.2.1 ∧ t.2.2.1 < p.1.2.1 ∧ t.2.2.2 < p.1.2.1)) ++
        (p.2.2.2.2.2.filter (fun t => decide (t.1 < p.2.2.1 ∧ t.2.2.1 < p.2.2.1 ∧ t.2.2.2 < p.2.2.1))).map
          (fun t => (t.1 + p.1.2.1, t.2.1, t.2.2.1 + p.1.2.1, t.2.2.2 + p.1.2.1))) :=
      Primrec.list_append.comp (htransFilter.comp hA1t hA1s)
        (htransShift.comp (htransFilter.comp hA2t hA2s) hA1s)
    exact u1.pair (u2.pair (u3.pair (u4.pair u5)))
  have hpr_proj : Primrec projA :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (htransProj.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst))))
  have hc_step3 : Computable (fun st : List PTAT =>
      match st with
      | A₂ :: A₁ :: r => if A₁.1 = A₂.1 then unionA A₁ A₂ :: r else emptyA 0 :: r
      | _ => emptyA 0 :: st) := by
    have h3c : Computable₂ (fun (q : List PTAT × PTAT × List PTAT) (p : PTAT × List PTAT) =>
        if p.1.1 = q.2.1.1 then unionA p.1 q.2.1 :: p.2 else emptyA 0 :: p.2) := by
      change Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT =>
        if r.2.1.1 = r.1.2.1.1 then unionA r.2.1 r.1.2.1 :: r.2.2 else emptyA 0 :: r.2.2)
      have hA1 : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.2.1) :=
        Computable.fst.comp Computable.snd
      have hA2 : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.1.2.1) :=
        (Computable.fst.comp Computable.snd).comp Computable.fst
      have hrest : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.2.2) :=
        Computable.snd.comp Computable.snd
      have heqb : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT =>
          decide (r.2.1.1 = r.1.2.1.1)) :=
        (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.comp ((Computable.fst.comp hA1).pair (Computable.fst.comp hA2))
      exact Computable.of_eq
        (Computable.cond heqb
          (Computable.list_cons.comp (hpr_union.to_comp.comp (hA1.pair hA2)) hrest)
          (Computable.list_cons.comp (Computable.const (emptyA 0)) hrest))
        (fun r => by by_cases h : r.2.1.1 = r.1.2.1.1 <;> simp [h])
    have h3b : Computable₂ (fun (st : List PTAT) (p : PTAT × List PTAT) =>
        match p.2 with
        | [] => emptyA 0 :: st
        | A₁ :: r => if A₁.1 = p.1.1 then unionA A₁ p.1 :: r else emptyA 0 :: r) :=
      Computable.to₂ (computable_list_casesOn (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.fst) h3c)
    exact Computable.of_eq
      (computable_list_casesOn_id (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.id) h3b)
      (fun st => by cases st with | nil => rfl | cons A₂ rest => cases rest <;> rfl)
  have hc_step4 : Computable (fun st : List PTAT =>
      match st with | A :: r => comp A :: r | [] => [emptyA 0]) :=
    Computable.of_eq
      (computable_list_casesOn_id (Computable.const [emptyA 0])
        (Computable.to₂ (Computable.list_cons.comp (ccomp.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd))))
      (fun st => by cases st <;> rfl)
  have hc_step5 : Computable (fun st : List PTAT =>
      match st with
      | A :: r => match A.1 with | _ + 1 => projA A :: r | 0 => emptyA 0 :: st
      | [] => [emptyA 0]) := by
    have h5b : Computable₂ (fun (st : List PTAT) (p : PTAT × List PTAT) =>
        match p.1.1 with | _ + 1 => projA p.1 :: p.2 | 0 => emptyA 0 :: st) := by
      change Computable (fun q : List PTAT × PTAT × List PTAT =>
        match q.2.1.1 with | _ + 1 => projA q.2.1 :: q.2.2 | 0 => emptyA 0 :: q.1)
      refine Computable.of_eq
        (Computable.nat_casesOn
          (Computable.fst.comp (Computable.fst.comp Computable.snd))
          (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.fst)
          (Computable.to₂ (Computable.list_cons.comp
            (hpr_proj.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
            (Computable.snd.comp (Computable.snd.comp Computable.fst))))) ?_
      rintro ⟨st, A, r⟩; cases A.1 <;> rfl
    exact Computable.of_eq (computable_list_casesOn_id (Computable.const [emptyA 0]) h5b)
      (fun st => by cases st <;> rfl)
  have hc_step : Computable₂ ptaStep := by
    change Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => ptaStep p.1 p.2)
    have htag : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.2.1) := Computable.fst.comp Computable.snd
    have hargs : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
    have hst : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.1) := Computable.fst
    have hc0 := Computable.list_cons.comp (hpr_sub.to_comp.comp hargs) hst
    have hc1 := Computable.list_cons.comp (hpr_succ0.to_comp.comp hargs) hst
    have hc2 := Computable.list_cons.comp (hpr_succ1.to_comp.comp hargs) hst
    have hdef := Computable.list_cons.comp (Computable.const (emptyA 0)) hst
    have hc3 := hc_step3.comp hst
    have hc4 := hc_step4.comp hst
    have hc5 := hc_step5.comp hst
    refine Computable.of_eq
      (Computable.nat_casesOn htag hc0
        (Computable.to₂ (Computable.nat_casesOn Computable.snd (hc1.comp Computable.fst)
          (Computable.to₂ (Computable.nat_casesOn Computable.snd (hc2.comp (Computable.fst.comp Computable.fst))
            (Computable.to₂ (Computable.nat_casesOn Computable.snd
              (hc3.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
              (Computable.to₂ (Computable.nat_casesOn Computable.snd
                (hc4.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
                (Computable.to₂ (Computable.nat_casesOn Computable.snd
                  (hc5.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
                    (Computable.fst.comp Computable.fst)))))
                  (Computable.to₂ (hdef.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
                    (Computable.fst.comp (Computable.fst.comp Computable.fst))))))))))))))))))
      fun ⟨st, tag, k, i, j⟩ => by match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  have hc_fold : Computable (fun prog : List (ℕ × ℕ × ℕ × ℕ) => prog.foldl ptaStep []) :=
    computable_foldl hc_step []
  have hc_eval : Computable evalProg := by
    have hbody : Computable₂ (fun (_ : List PTAT) (p : PTAT × List PTAT) =>
        if p.1.1 = 0 then emp p.1 else false) := by
      change Computable (fun p : List PTAT × PTAT × List PTAT => if p.2.1.1 = 0 then emp p.2.1 else false)
      have hA : Computable (fun p : List PTAT × PTAT × List PTAT => p.2.1) := Computable.fst.comp Computable.snd
      have h0 : Computable (fun p : List PTAT × PTAT × List PTAT => decide (p.2.1.1 = 0)) :=
        (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.comp ((Computable.fst.comp hA).pair (Computable.const 0))
      exact Computable.of_eq (Computable.cond h0 (cemp.comp hA) (Computable.const false))
        (fun p => by by_cases h : p.2.1.1 = 0 <;> simp [h])
    have hhead : Computable (fun st : List PTAT => match st with | [] => false | A :: _ => if A.1 = 0 then emp A else false) :=
      Computable.of_eq (computable_list_casesOn_id (Computable.const false) hbody)
        (fun st => by cases st <;> rfl)
    exact Computable.of_eq (hhead.comp hc_fold) (fun prog => by
      dsimp only [evalProg, Function.comp]
      generalize prog.foldl ptaStep [] = st
      cases st <;> rfl)
  refine ⟨evalProg, hc_eval, fun prog => ?_⟩
  have hr := hfold_rel prog
  dsimp only [evalProg]
  cases hA : prog.foldl ptaStep [] with
  | nil =>
    cases hP : prog.foldl semStep [] with
    | nil => simp
    | cons _ _ => rw [hA, hP] at hr; exact absurd hr.1 (by simp)
  | cons A rA =>
    cases hP : prog.foldl semStep [] with
    | nil => rw [hA, hP] at hr; exact absurd hr.1 (by simp)
    | cons p rP =>
      rw [hA, hP] at hr
      have h0 := hr.2 0 (by simp) (by simp)
      rcases p with ⟨k, P⟩; dsimp at h0
      dsimp only
      rw [h0.1]
      cases k with
      | zero =>
        simp only [ite_true]
        have hempA := hemp A
        dsimp only at hempA
        rw [hempA]
        constructor
        · rintro ⟨τ, ρ, hlt, hrest⟩
          have hτ : τ = fun _ => 0 := funext fun w => Nat.lt_one_iff.mp (by simpa [h0.1] using hlt w)
          rw [hτ] at hrest
          exact (h0.2 (fun _ => 0) (fun _ => by simp [h0.1])).mp ⟨ρ, hrest⟩
        · intro hP0
          obtain ⟨ρ, hrest⟩ := (h0.2 (fun _ => 0) (fun _ => by simp [h0.1])).mpr hP0
          exact ⟨fun _ => 0, ρ, fun _ => by simp [h0.1], hrest⟩
      | succ k' => simp

theorem main : H1 → H2 → H3 → OMA.R_restricted_chase_termination_guarded_multihead_R1.H3 := by
  intro h1 h2 h3 W cW
  obtain ⟨c, cc, hc⟩ := h1 W cW
  obtain ⟨dec, cdec, hdec⟩ := exists_s2s_decider h2 h3
  exact ⟨fun l => dec (c l), cdec.comp cc, fun rs guard => (hdec (c (encRuleSet rs))).trans (hc rs guard)⟩

end OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2
