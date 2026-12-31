import OMAReductions.R_restricted_chase_termination_guarded_multihead_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1

open OMA.S_restricted_chase_termination_guarded_multihead
open OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

/-! Part 1: Concrete RawRuleSet and Primrec decoder for encRuleSet -/

abbrev RawAtom := ℕ × List ℕ
abbrev RawRule := List RawAtom × List RawAtom
abbrev RawRuleSet := List ℕ × List RawRule

def toRaw (rs : RuleSet) : RawRuleSet :=
  (List.ofFn rs.arity,
   rs.rules.map fun r =>
     (r.body.map fun a => (a.rel.val, List.ofFn a.args),
      r.head.map fun a => (a.rel.val, List.ofFn a.args)))

def decNatStep (st : ℕ × List Bool × List Bool) : ℕ × List Bool × List Bool :=
  match st with
  | (0, acc, true :: b :: rest) => (0, b :: acc, rest)
  | (0, acc, false :: false :: rest) => (1, acc, rest)
  | (0, acc, _) => (2, acc, [])
  | s => s

def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldr (fun b n => Nat.bit b n) 0

def decNat (l : List Bool) : Option (ℕ × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length with
  | (1, acc, rest) => some (bitsToNat acc.reverse, rest)
  | _ => none

def decNatsStep (st : ℕ × List ℕ × List Bool) : ℕ × List ℕ × List Bool :=
  match st with
  | (0, acc, cur) =>
    match decNat cur with
    | some (n, rem) => (0, n :: acc, rem)
    | none => (1, [], [])
  | s => s

def decNats (cnt : ℕ) (l : List Bool) : Option (List ℕ × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], l) (fun _ st => decNatsStep st) cnt with
  | (0, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decAtom (arities : List ℕ) (l : List Bool) : Option (RawAtom × List Bool) :=
  match decNat l with
  | none => none
  | some (rel, r1) =>
    match arities[rel]? with
    | none => none
    | some ar =>
      match decNats ar r1 with
      | none => none
      | some (args, r2) => some ((rel, args), r2)

def decAtomListStep (arities : List ℕ) (st : ℕ × List RawAtom × List Bool) :
    ℕ × List RawAtom × List Bool :=
  match st with
  | (0, acc, false :: rest) => (1, acc, rest)
  | (0, acc, true :: rest) =>
    match decAtom arities rest with
    | some (a, rem) => (0, a :: acc, rem)
    | none => (2, [], [])
  | (0, _, []) => (2, [], [])
  | s => s

def decAtomList (arities : List ℕ) (l : List Bool) : Option (List RawAtom × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], l) (fun _ st => decAtomListStep arities st) l.length with
  | (1, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decRuleListStep (arities : List ℕ) (st : ℕ × List RawRule × List Bool) :
    ℕ × List RawRule × List Bool :=
  match st with
  | (0, acc, false :: rest) => (1, acc, rest)
  | (0, acc, true :: rest) =>
    match decAtomList arities rest with
    | some (b, r1) =>
      match decAtomList arities r1 with
      | some (h, r2) => (0, (b, h) :: acc, r2)
      | none => (2, [], [])
    | none => (2, [], [])
  | (0, _, []) => (2, [], [])
  | s => s

def decRuleList (arities : List ℕ) (l : List Bool) : Option (List RawRule × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], l) (fun _ st => decRuleListStep arities st) l.length with
  | (1, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decRuleSet (l : List Bool) : Option RawRuleSet :=
  match decNat l with
  | none => none
  | some (numRels, r1) =>
    match decNats numRels r1 with
    | none => none
    | some (arities, r2) =>
      match decRuleList arities r2 with
      | none => none
      | some (rules, _) => some (arities, rules)

lemma bitsToNat_bits (n : ℕ) : bitsToNat (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp [bitsToNat]
    · have hne : Nat.bit b m ≠ 0 := by
        intro hz
        rcases Nat.bit_eq_zero_iff.mp hz with ⟨rfl, rfl⟩
        exact h ⟨rfl, rfl⟩
      rw [Nat.bits_append_bit m b (fun hm => by subst hm; cases b; exact (h ⟨rfl, rfl⟩).elim; rfl)]
      simp only [bitsToNat, List.foldr_cons]
      rw [show List.foldr (fun b n => Nat.bit b n) 0 (Nat.bits m) = bitsToNat (Nat.bits m) from rfl, ih]

lemma decNatStep_iter_done (m : ℕ) (acc rest : List Bool) :
    Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (1, acc, rest) (fun _ st => decNatStep st) m = (1, acc, rest) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show decNatStep (Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (1, acc, rest) (fun _ st => decNatStep st) k) = (1, acc, rest)
    rw [ih]; rfl

lemma natRec_shift {α : Type} (f : α → α) (init : α) (k : ℕ) :
    Nat.rec (motive := fun _ => α) init (fun _ st => f st) (k + 1) =
    Nat.rec (motive := fun _ => α) (f init) (fun _ st => f st) k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    show f (Nat.rec (motive := fun _ => α) init (fun _ st => f st) (r + 1)) =
      f (Nat.rec (motive := fun _ => α) (f init) (fun _ st => f st) r)
    rw [ih]

lemma decNatStep_iter_bits (bs acc rest : List Bool) (fuel : ℕ) (hf : bs.length + 1 ≤ fuel) :
    Nat.rec (motive := fun _ => ℕ × List Bool × List Bool)
      (0, acc, bs.flatMap (fun b => [true, b]) ++ [false, false] ++ rest)
      (fun _ st => decNatStep st) fuel = (1, bs.reverse ++ acc, rest) := by
  induction bs generalizing acc fuel with
  | nil =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [natRec_shift]
    simp only [List.flatMap_nil, List.nil_append, List.reverse_nil]
    simpa [decNatStep] using decNatStep_iter_done f acc rest
  | cons b bs ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hstep : decNatStep (0, acc, (b :: bs).flatMap (fun b => [true, b]) ++ [false, false] ++ rest) =
        (0, b :: acc, bs.flatMap (fun b => [true, b]) ++ [false, false] ++ rest) := rfl
    rw [natRec_shift, hstep, ih (b :: acc) f (by simp at hf; omega)]
    simp [List.reverse_cons]

lemma decNat_encNat (n : ℕ) (rest : List Bool) :
    decNat (encNat n ++ rest) = some (n, rest) := by
  unfold decNat encNat
  have hlen : (Nat.bits n).length + 1 ≤
      ((Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false] ++ rest).length := by
    have h1 : ((Nat.bits n).flatMap (fun b => [true, b])).length = 2 * (Nat.bits n).length := by
      induction Nat.bits n with
      | nil => simp
      | cons b bs ih => simp [ih]; omega
    simp only [List.length_append, h1, List.length_cons, List.length_nil]
    omega
  rw [decNatStep_iter_bits (Nat.bits n) [] rest _ hlen]
  simp [bitsToNat_bits]

lemma decNats_encNats (ns : List ℕ) (rest : List Bool) :
    decNats ns.length ((ns.map encNat).flatten ++ rest) = some (ns, rest) := by
  unfold decNats
  suffices ∀ acc, Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, acc, (ns.map encNat).flatten ++ rest)
      (fun _ st => decNatsStep st) ns.length = (0, ns.reverse ++ acc, rest) by
    rw [this []]; simp
  induction ns with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, natRec_shift]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decNatsStep, decNat_encNat,
      List.reverse_cons, List.singleton_append]
    exact ih (x :: acc)

lemma decAtom_encAtom (rs : RuleSet) (a : Atom rs.numRels rs.arity) (rest : List Bool) :
    decAtom (List.ofFn rs.arity) (encAtom a ++ rest) =
      some ((a.rel.val, List.ofFn a.args), rest) := by
  unfold decAtom encAtom
  rw [List.append_assoc, decNat_encNat]
  simp only [List.getElem?_ofFn, a.rel.isLt, dite_true]
  have hmap : (List.ofFn fun i => encNat (a.args i)) = (List.ofFn a.args).map encNat := by
    rw [List.map_ofFn]; rfl
  have hlen : (List.ofFn a.args).length = rs.arity a.rel := List.length_ofFn
  have hdn := decNats_encNats (List.ofFn a.args) rest
  rw [hlen] at hdn
  rw [hmap, hdn]

lemma decAtomList_encAtomList (rs : RuleSet) (xs : List (Atom rs.numRels rs.arity))
    (rest : List Bool) :
    decAtomList (List.ofFn rs.arity) (encAtomList xs ++ rest) =
      some (xs.map (fun a => (a.rel.val, List.ofFn a.args)), rest) := by
  unfold decAtomList encAtomList
  have hdone : ∀ m acc r,
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (1, acc, r) (fun _ st => decAtomListStep (List.ofFn rs.arity) st) m = (1, acc, r) := by
    intro m acc r
    induction m with
    | zero => rfl
    | succ k ih =>
      show decAtomListStep (List.ofFn rs.arity)
        (Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (1, acc, r) (fun _ st => decAtomListStep (List.ofFn rs.arity) st) k) = (1, acc, r)
      rw [ih]; rfl
  have hiter : ∀ (ys : List (Atom rs.numRels rs.arity)) acc fuel,
      ys.length + 1 ≤ fuel →
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, acc, ys.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest)
        (fun _ st => decAtomListStep (List.ofFn rs.arity) st) fuel =
      (1, (ys.map (fun a => (a.rel.val, List.ofFn a.args))).reverse ++ acc, rest) := by
    intro ys
    induction ys with
    | nil =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [natRec_shift]
      simpa [decAtomListStep] using hdone f acc rest
    | cons a ys ih =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hstep : decAtomListStep (List.ofFn rs.arity)
          (0, acc, (a :: ys).flatMap (fun a => true :: encAtom a) ++ [false] ++ rest) =
          (0, (a.rel.val, List.ofFn a.args) :: acc, ys.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest) := by
        simp only [List.flatMap_cons, List.cons_append, decAtomListStep]
        rw [List.append_assoc, List.append_assoc, decAtom_encAtom]
        simp only [List.append_assoc]
      rw [natRec_shift, hstep, ih ((a.rel.val, List.ofFn a.args) :: acc) f (by simp at hf; omega)]
      simp [List.map_cons, List.reverse_cons]
  have hlen : xs.length + 1 ≤ (xs.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest).length := by
    have h1 : xs.length ≤ (xs.flatMap (fun a => true :: encAtom a)).length := by
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hiter xs [] _ hlen]
  simp

lemma decRuleList_encRuleList (rs : RuleSet) (rules : List (TGD rs.numRels rs.arity))
    (rest : List Bool) :
    decRuleList (List.ofFn rs.arity)
      (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) =
      some (rules.map (fun r =>
        (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
         r.head.map (fun a => (a.rel.val, List.ofFn a.args)))), rest) := by
  unfold decRuleList
  have hdone : ∀ m acc r,
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (1, acc, r) (fun _ st => decRuleListStep (List.ofFn rs.arity) st) m = (1, acc, r) := by
    intro m acc r
    induction m with
    | zero => rfl
    | succ k ih =>
      show decRuleListStep (List.ofFn rs.arity)
        (Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (1, acc, r) (fun _ st => decRuleListStep (List.ofFn rs.arity) st) k) = (1, acc, r)
      rw [ih]; rfl
  have hiter : ∀ (ys : List (TGD rs.numRels rs.arity)) acc fuel,
      ys.length + 1 ≤ fuel →
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, acc, ys.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest)
        (fun _ st => decRuleListStep (List.ofFn rs.arity) st) fuel =
      (1, (ys.map (fun r =>
        (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
         r.head.map (fun a => (a.rel.val, List.ofFn a.args))))).reverse ++ acc, rest) := by
    intro ys
    induction ys with
    | nil =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [natRec_shift]
      simpa [decRuleListStep] using hdone f acc rest
    | cons r ys ih =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hstep : decRuleListStep (List.ofFn rs.arity)
          (0, acc, (r :: ys).flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) =
          (0, (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
               r.head.map (fun a => (a.rel.val, List.ofFn a.args))) :: acc,
           ys.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) := by
        simp only [List.flatMap_cons, List.cons_append, decRuleListStep]
        rw [List.append_assoc, List.append_assoc, List.append_assoc, decAtomList_encAtomList]
        dsimp only
        rw [decAtomList_encAtomList]
        simp only [List.append_assoc]
      rw [natRec_shift, hstep, ih ((r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
        r.head.map (fun a => (a.rel.val, List.ofFn a.args))) :: acc) f (by simp at hf; omega)]
      simp [List.map_cons, List.reverse_cons]
  have hlen : rules.length + 1 ≤
      (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest).length := by
    have h1 : rules.length ≤
        (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head)).length := by
      induction rules with
      | nil => simp
      | cons r rs' ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hiter rules [] _ hlen]
  simp

lemma decRuleSet_encRuleSet (rs : RuleSet) : decRuleSet (encRuleSet rs) = some (toRaw rs) := by
  unfold decRuleSet encRuleSet toRaw
  simp only [List.append_assoc]
  rw [decNat_encNat]
  dsimp only
  have hmap : (List.ofFn fun r => encNat (rs.arity r)) = (List.ofFn rs.arity).map encNat := by
    rw [List.map_ofFn]; rfl
  have hlen : (List.ofFn rs.arity).length = rs.numRels := List.length_ofFn
  have hdn := decNats_encNats (List.ofFn rs.arity)
    ((rs.rules.flatMap fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false])
  rw [hlen] at hdn
  rw [hmap, hdn]
  dsimp only
  have htail := decRuleList_encRuleList rs rs.rules []
  simp only [List.append_nil] at htail
  rw [htail]

/-! Part 2: S2S postfix combinators and MSO macros -/

abbrev S2SProg := List (ℕ × ℕ × ℕ × ℕ)

def evalStep (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) :
    List (ℕ × ((List Bool → ℕ) → Prop)) :=
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  match o with
  | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
  | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
  | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
  | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
  | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
  | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
  | _ => z::s

def Represents (p : S2SProg) (k : ℕ) (P : (List Bool → ℕ) → Prop) : Prop :=
  ∀ st, p.foldl evalStep st = (k, P) :: st

def pushSet (X : List Bool → Bool) (τ : List Bool → ℕ) : List Bool → ℕ :=
  fun w => 2 * τ w + (X w).toNat

def singSet (u : List Bool) : List Bool → Bool :=
  fun w => decide (w = u)

lemma testBit_pushSet_zero (X : List Bool → Bool) (τ : List Bool → ℕ) (w : List Bool) :
    (pushSet X τ w).testBit 0 = X w := by
  unfold pushSet
  cases X w <;> simp

lemma testBit_pushSet_succ (X : List Bool → Bool) (τ : List Bool → ℕ) (i : ℕ) (w : List Bool) :
    (pushSet X τ w).testBit (i + 1) = (τ w).testBit i := by
  unfold pushSet
  cases X w
  · simp only [Bool.toNat_false, Nat.add_zero]
    rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
  · simp only [Bool.toNat_true]
    rw [Nat.testBit_succ, show (2 * τ w + 1) / 2 = τ w from by omega]

def fSub (k i j : ℕ) : S2SProg := [(0, k, i, j)]
def fSucc0 (k i j : ℕ) : S2SProg := [(1, k, i, j)]
def fSucc1 (k i j : ℕ) : S2SProg := [(2, k, i, j)]
def fOr (p₁ p₂ : S2SProg) : S2SProg := p₁ ++ p₂ ++ [(3, 0, 0, 0)]
def fNeg (p : S2SProg) : S2SProg := p ++ [(4, 0, 0, 0)]
def fEx (p : S2SProg) : S2SProg := p ++ [(5, 0, 0, 0)]

def fAnd (p₁ p₂ : S2SProg) : S2SProg := fNeg (fOr (fNeg p₁) (fNeg p₂))
def fImp (p₁ p₂ : S2SProg) : S2SProg := fOr (fNeg p₁) p₂
def fIff (p₁ p₂ : S2SProg) : S2SProg := fAnd (fImp p₁ p₂) (fImp p₂ p₁)
def fAll (p : S2SProg) : S2SProg := fNeg (fEx (fNeg p))
def fTrue (k : ℕ) : S2SProg := fSub k 0 0
def fFalse (k : ℕ) : S2SProg := fNeg (fTrue k)
def fAndList (k : ℕ) (ps : List S2SProg) : S2SProg := ps.foldr fAnd (fTrue k)
def fOrList (k : ℕ) (ps : List S2SProg) : S2SProg := ps.foldr fOr (fFalse k)
def fExN (n : ℕ) (p : S2SProg) : S2SProg := p ++ List.replicate n (5, 0, 0, 0)

def fEmpty (k i : ℕ) : S2SProg := fAll (fSub (k + 1) (i + 1) 0)
def fNonempty (k i : ℕ) : S2SProg := fNeg (fEmpty k i)
def fDisjoint (k i j : ℕ) : S2SProg :=
  fNeg (fEx (fAnd (fNonempty (k + 1) 0) (fAnd (fSub (k + 1) 0 (i + 1)) (fSub (k + 1) 0 (j + 1)))))
def fSing (k i : ℕ) : S2SProg :=
  fAnd (fNonempty k i)
    (fAll (fImp (fSub (k + 1) 0 (i + 1)) (fOr (fEmpty (k + 1) 0) (fSub (k + 1) (i + 1) 0))))
def fExSing (k : ℕ) (p : S2SProg) : S2SProg := fEx (fAnd (fSing (k + 1) 0) p)
def fAllSing (k : ℕ) (p : S2SProg) : S2SProg := fAll (fImp (fSing (k + 1) 0) p)
def fIsRoot (k u : ℕ) : S2SProg :=
  fNeg (fExSing k (fOr (fSucc0 (k + 1) 0 (u + 1)) (fSucc1 (k + 1) 0 (u + 1))))
def fPrefix (k u v : ℕ) : S2SProg :=
  fAll (fImp (fAnd (fSub (k + 1) (u + 1) 0) (fAnd (fSucc0 (k + 1) 0 0) (fSucc1 (k + 1) 0 0)))
    (fSub (k + 1) (v + 1) 0))
def fStrictPrefix (k u v : ℕ) : S2SProg :=
  fAnd (fPrefix k u v) (fNeg (fSub k u v))
def fInfinite (k x : ℕ) : S2SProg :=
  fEx (fAnd (fExSing (k + 1) (fAnd (fIsRoot (k + 2) 0) (fSub (k + 2) 0 1)))
    (fAllSing (k + 1) (fImp (fSub (k + 2) 0 1)
      (fAnd
        (fAllSing (k + 2) (fImp (fSub (k + 3) 0 2)
          (fOr (fPrefix (k + 3) 1 0) (fPrefix (k + 3) 0 1))))
        (fAnd
          (fOr (fSucc0 (k + 2) 0 1) (fSucc1 (k + 2) 0 1))
          (fExSing (k + 2) (fAnd (fSub (k + 3) 0 (x + 3)) (fPrefix (k + 3) 1 0))))))))
def fFinite (k x : ℕ) : S2SProg := fNeg (fInfinite k x)

lemma represents_congr {p : S2SProg} {k : ℕ} {P Q : (List Bool → ℕ) → Prop}
    (hp : Represents p k P) (h : ∀ τ, P τ ↔ Q τ) : Represents p k Q := by
  have heq : P = Q := funext fun τ => propext (h τ)
  rwa [← heq]

lemma rep_fSub (k i j : ℕ) :
    Represents (fSub k i j) k (fun τ => ∀ w, (τ w).testBit i = true → (τ w).testBit j = true) :=
  fun _ => rfl

lemma rep_fSucc0 (k i j : ℕ) :
    Represents (fSucc0 k i j) k
      (fun τ => ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true) :=
  fun _ => rfl

lemma rep_fSucc1 (k i j : ℕ) :
    Represents (fSucc1 k i j) k
      (fun τ => ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true) :=
  fun _ => rfl

lemma rep_fOr {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fOr p₁ p₂) k (fun τ => P₁ τ ∨ P₂ τ) := by
  intro st; rw [fOr, List.foldl_append, List.foldl_append, h₁, h₂]; simp [evalStep]

lemma rep_fNeg {p k P} (h : Represents p k P) :
    Represents (fNeg p) k (fun τ => ¬ P τ) := by
  intro st; rw [fNeg, List.foldl_append, h]; rfl

lemma rep_fEx {p k P} (h : Represents p (k + 1) P) :
    Represents (fEx p) k (fun τ => ∃ X : List Bool → Bool, P (pushSet X τ)) := by
  intro st; rw [fEx, List.foldl_append, h]; rfl

lemma rep_fAnd {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fAnd p₁ p₂) k (fun τ => P₁ τ ∧ P₂ τ) :=
  represents_congr (rep_fNeg (rep_fOr (rep_fNeg h₁) (rep_fNeg h₂))) (fun _ => by tauto)

lemma rep_fImp {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fImp p₁ p₂) k (fun τ => P₁ τ → P₂ τ) :=
  represents_congr (rep_fOr (rep_fNeg h₁) h₂) (fun _ => by tauto)

lemma rep_fIff {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fIff p₁ p₂) k (fun τ => P₁ τ ↔ P₂ τ) :=
  represents_congr (rep_fAnd (rep_fImp h₁ h₂) (rep_fImp h₂ h₁)) (fun _ => by tauto)

lemma rep_fAll {p k P} (h : Represents p (k + 1) P) :
    Represents (fAll p) k (fun τ => ∀ X : List Bool → Bool, P (pushSet X τ)) :=
  represents_congr (rep_fNeg (rep_fEx (rep_fNeg h))) (fun _ => by push_neg; rfl)

lemma rep_fTrue (k : ℕ) : Represents (fTrue k) k (fun _ => True) :=
  represents_congr (rep_fSub k 0 0) (fun _ => by simp)

lemma rep_fFalse (k : ℕ) : Represents (fFalse k) k (fun _ => False) :=
  represents_congr (rep_fNeg (rep_fTrue k)) (fun _ => by simp)

lemma rep_fAndList {α : Type} (k : ℕ) (xs : List α) (f : α → S2SProg)
    (P : α → (List Bool → ℕ) → Prop) (h : ∀ a ∈ xs, Represents (f a) k (P a)) :
    Represents (fAndList k (xs.map f)) k (fun τ => ∀ a ∈ xs, P a τ) := by
  induction xs with
  | nil => exact represents_congr (rep_fTrue k) (fun _ => by simp)
  | cons a xs ih =>
    simp only [List.map_cons, fAndList, List.foldr_cons]
    refine represents_congr
      (rep_fAnd (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))) (fun _ => by simp)

lemma rep_fOrList {α : Type} (k : ℕ) (xs : List α) (f : α → S2SProg)
    (P : α → (List Bool → ℕ) → Prop) (h : ∀ a ∈ xs, Represents (f a) k (P a)) :
    Represents (fOrList k (xs.map f)) k (fun τ => ∃ a ∈ xs, P a τ) := by
  induction xs with
  | nil => exact represents_congr (rep_fFalse k) (fun _ => by simp)
  | cons a xs ih =>
    simp only [List.map_cons, fOrList, List.foldr_cons]
    refine represents_congr
      (rep_fOr (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))) (fun _ => by simp)

lemma rep_fEmpty (k i : ℕ) :
    Represents (fEmpty k i) k (fun τ => ∀ w, (τ w).testBit i = false) := by
  refine represents_congr (rep_fAll (rep_fSub (k + 1) (i + 1) 0)) (fun τ => ?_)
  constructor
  · intro h w
    have h0 := h (fun _ => false) w
    rw [testBit_pushSet_succ, testBit_pushSet_zero] at h0
    cases htb : (τ w).testBit i
    · rfl
    · exact absurd (h0 htb) (by decide)
  · intro h X w ht
    rw [testBit_pushSet_succ, h w] at ht
    exact absurd ht (by decide)

lemma rep_fNonempty (k i : ℕ) :
    Represents (fNonempty k i) k (fun τ => ∃ w, (τ w).testBit i = true) := by
  refine represents_congr (rep_fNeg (rep_fEmpty k i)) (fun τ => ?_)
  simp only [not_forall, Bool.not_eq_false]

lemma rep_fDisjoint (k i j : ℕ) :
    Represents (fDisjoint k i j) k
      (fun τ => ∀ w, ¬ ((τ w).testBit i = true ∧ (τ w).testBit j = true)) := by
  refine represents_congr
    (rep_fNeg (rep_fEx (rep_fAnd (rep_fNonempty (k + 1) 0)
      (rep_fAnd (rep_fSub (k + 1) 0 (i + 1)) (rep_fSub (k + 1) 0 (j + 1)))))) (fun τ => ?_)
  constructor
  · intro h w ⟨hi, hj⟩
    apply h
    refine ⟨singSet w, ⟨w, by rw [testBit_pushSet_zero]; simp [singSet]⟩, ?_, ?_⟩
    · intro u hu; rw [testBit_pushSet_zero] at hu; simp [singSet] at hu; subst hu
      rw [testBit_pushSet_succ]; exact hi
    · intro u hu; rw [testBit_pushSet_zero] at hu; simp [singSet] at hu; subst hu
      rw [testBit_pushSet_succ]; exact hj
  · rintro h ⟨X, ⟨w, hw⟩, h1, h2⟩
    rw [testBit_pushSet_zero] at hw
    have hi := h1 w (by rw [testBit_pushSet_zero]; exact hw)
    have hj := h2 w (by rw [testBit_pushSet_zero]; exact hw)
    rw [testBit_pushSet_succ] at hi hj
    exact h w ⟨hi, hj⟩

lemma rep_fSing (k i : ℕ) :
    Represents (fSing k i) k (fun τ => ∃ u, ∀ w, (τ w).testBit i = true ↔ w = u) := by
  refine represents_congr
    (rep_fAnd (rep_fNonempty k i)
      (rep_fAll (rep_fImp (rep_fSub (k + 1) 0 (i + 1))
        (rep_fOr (rep_fEmpty (k + 1) 0) (rep_fSub (k + 1) (i + 1) 0))))) (fun τ => ?_)
  constructor
  · rintro ⟨⟨u, hu⟩, hall⟩
    refine ⟨u, fun w => ⟨fun hw => ?_, fun hwu => hwu ▸ hu⟩⟩
    have hZ := hall (singSet u) (fun z hz => by
      rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
      rw [testBit_pushSet_succ]; exact hu)
    rcases hZ with hemp | hsup
    · have := hemp u; rw [testBit_pushSet_zero] at this; simp [singSet] at this
    · have := hsup w (by rw [testBit_pushSet_succ]; exact hw)
      rw [testBit_pushSet_zero] at this; simpa [singSet] using this
  · rintro ⟨u, hu⟩
    refine ⟨⟨u, (hu u).mpr rfl⟩, fun X hsub => ?_⟩
    by_cases hXu : X u = true
    · right; intro w hw
      rw [testBit_pushSet_succ] at hw
      have := (hu w).mp hw; subst this
      rw [testBit_pushSet_zero]; exact hXu
    · left; intro w
      cases hXw : X w
      · rw [testBit_pushSet_zero]; exact hXw
      · have := hsub w (by rw [testBit_pushSet_zero]; exact hXw)
        rw [testBit_pushSet_succ] at this
        have := (hu w).mp this; subst this
        exact absurd hXw hXu

lemma rep_fExSing {p k P} (h : Represents p (k + 1) P) :
    Represents (fExSing k p) k (fun τ => ∃ u : List Bool, P (pushSet (singSet u) τ)) := by
  refine represents_congr (rep_fEx (rep_fAnd (rep_fSing (k + 1) 0) h)) (fun τ => ?_)
  constructor
  · rintro ⟨X, ⟨u, hu⟩, hP⟩
    have hX : X = singSet u := by
      funext w
      have hwu := hu w
      rw [testBit_pushSet_zero] at hwu
      cases hxw : X w <;> simp [singSet]
      · intro hwe; exact absurd (hwu.mpr hwe) (by simp [hxw])
      · exact hwu.mp hxw
    exact ⟨u, hX ▸ hP⟩
  · rintro ⟨u, hP⟩
    exact ⟨singSet u, ⟨u, fun w => by rw [testBit_pushSet_zero]; simp [singSet]⟩, hP⟩

lemma rep_fAllSing {p k P} (h : Represents p (k + 1) P) :
    Represents (fAllSing k p) k (fun τ => ∀ u : List Bool, P (pushSet (singSet u) τ)) := by
  refine represents_congr (rep_fAll (rep_fImp (rep_fSing (k + 1) 0) h)) (fun τ => ?_)
  constructor
  · intro hall u
    exact hall (singSet u) ⟨u, fun w => by rw [testBit_pushSet_zero]; simp [singSet]⟩
  · intro hall X ⟨u, hu⟩
    have hX : X = singSet u := by
      funext w
      have hwu := hu w
      rw [testBit_pushSet_zero] at hwu
      cases hxw : X w <;> simp [singSet]
      · intro hwe; exact absurd (hwu.mpr hwe) (by simp [hxw])
      · exact hwu.mp hxw
    rw [hX]; exact hall u

lemma rep_fIsRoot (k u : ℕ) :
    Represents (fIsRoot k u) k
      (fun τ => ∀ w, (τ w).testBit u = true → w = []) := by
  refine represents_congr
    (rep_fNeg (rep_fExSing (rep_fOr (rep_fSucc0 (k + 1) 0 (u + 1))
      (rep_fSucc1 (k + 1) 0 (u + 1))))) (fun τ => ?_)
  constructor
  · intro h w hw
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b =>
      exfalso; apply h; refine ⟨v, ?_⟩
      cases b
      · left; intro z hz
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ]; exact hw
      · right; intro z hz
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ]; exact hw
  · rintro h ⟨v, h0 | h1⟩
    · have hv := h0 v (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ] at hv
      have := h _ hv; simp at this
    · have hv := h1 v (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ] at hv
      have := h _ hv; simp at this

lemma rep_fPrefix (k u v : ℕ) :
    Represents (fPrefix k u v) k
      (fun τ => ∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) := by
  refine represents_congr
    (rep_fAll (rep_fImp
      (rep_fAnd (rep_fSub (k + 1) (u + 1) 0)
        (rep_fAnd (rep_fSucc0 (k + 1) 0 0) (rep_fSucc1 (k + 1) 0 0)))
      (rep_fSub (k + 1) (v + 1) 0))) (fun τ => ?_)
  constructor
  · intro hall w₂ hw₂
    classical
    let Z : List Bool → Bool := fun w => decide (∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w)
    have hZ := hall Z ⟨fun w hw => by
        rw [testBit_pushSet_succ] at hw; rw [testBit_pushSet_zero]
        exact decide_eq_true ⟨w, hw, List.prefix_refl w⟩,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw ⊢
        obtain ⟨w₁, hw₁, hp⟩ := of_decide_eq_true hw
        exact decide_eq_true ⟨w₁, hw₁, hp.trans (List.prefix_append w [false])⟩,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw ⊢
        obtain ⟨w₁, hw₁, hp⟩ := of_decide_eq_true hw
        exact decide_eq_true ⟨w₁, hw₁, hp.trans (List.prefix_append w [true])⟩⟩
    have hz₂ := hZ w₂ (by rw [testBit_pushSet_succ]; exact hw₂)
    rw [testBit_pushSet_zero] at hz₂
    exact of_decide_eq_true hz₂
  · rintro hex X ⟨hsub, hc0, hc1⟩ w₂ hw₂
    rw [testBit_pushSet_succ] at hw₂
    obtain ⟨w₁, hw₁, ⟨suf, rfl⟩⟩ := hex w₂ hw₂
    have hbase : X w₁ = true := by
      have := hsub w₁ (by rw [testBit_pushSet_succ]; exact hw₁)
      rwa [testBit_pushSet_zero] at this
    rw [testBit_pushSet_zero]
    clear hw₂
    induction suf using List.reverseRecOn with
    | nil => simpa using hbase
    | append_singleton s b ih =>
      rw [← List.append_assoc]
      cases b
      · have := hc0 (w₁ ++ s) (by rw [testBit_pushSet_zero]; exact ih)
        rwa [testBit_pushSet_zero] at this
      · have := hc1 (w₁ ++ s) (by rw [testBit_pushSet_zero]; exact ih)
        rwa [testBit_pushSet_zero] at this

lemma rep_fInfinite (k x : ℕ) :
    Represents (fInfinite k x) k
      (fun τ => Set.Infinite {w : List Bool | (τ w).testBit x = true}) := by
  refine represents_congr
    (rep_fEx (rep_fAnd
      (rep_fExSing (rep_fAnd (rep_fIsRoot (k + 2) 0) (rep_fSub (k + 2) 0 1)))
      (rep_fAllSing (rep_fImp (rep_fSub (k + 2) 0 1)
        (rep_fAnd
          (rep_fAllSing (rep_fImp (rep_fSub (k + 3) 0 2)
            (rep_fOr (rep_fPrefix (k + 3) 1 0) (rep_fPrefix (k + 3) 0 1))))
          (rep_fAnd
            (rep_fOr (rep_fSucc0 (k + 2) 0 1) (rep_fSucc1 (k + 2) 0 1))
            (rep_fExSing (rep_fAnd (rep_fSub (k + 3) 0 (x + 3))
              (rep_fPrefix (k + 3) 1 0))))))))) (fun τ => ?_)
  constructor
  · rintro ⟨P, ⟨r, hr0, hrP⟩, hall⟩
    have hnilP : P [] = true := by
      have hr_nil : r = [] := hr0 r (by rw [testBit_pushSet_zero]; simp [singSet])
      subst hr_nil
      have := hrP [] (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
    have hstep : ∀ u, P u = true → (P (u ++ [false]) = true ∨ P (u ++ [true]) = true) ∧
        ∃ v, (τ v).testBit x = true ∧ u <+: v := by
      intro u hu
      have h := hall u (fun z hz => by
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ, testBit_pushSet_zero]; exact hu)
      refine ⟨?_, ?_⟩
      · rcases h.2.1 with h0 | h1
        · left
          have := h0 u (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
        · right
          have := h1 u (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
      · obtain ⟨v, hvx, hpref⟩ := h.2.2
        have hv1 : (τ v).testBit x = true := by
          have := hvx v (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_succ] at this; exact this
        obtain ⟨u', hu', hup⟩ := hpref v (by rw [testBit_pushSet_zero]; simp [singSet])
        rw [testBit_pushSet_succ, testBit_pushSet_zero] at hu'
        simp [singSet] at hu'; subst hu'
        exact ⟨v, hv1, hup⟩
    -- Build sequence u_n in P of length n
    have hex_len : ∀ n, ∃ u, P u = true ∧ u.length = n := by
      intro n
      induction n with
      | zero => exact ⟨[], hnilP, rfl⟩
      | succ m ih =>
        obtain ⟨u, hu, hlen⟩ := ih
        rcases (hstep u hu).1 with h0 | h1
        · exact ⟨u ++ [false], h0, by simp [hlen]⟩
        · exact ⟨u ++ [true], h1, by simp [hlen]⟩
    -- Unbounded length in {w | (τ w).testBit x = true} implies infinite
    intro hfin
    let M := hfin.toFinset.sup List.length
    obtain ⟨u, hu, hlen⟩ := hex_len (M + 1)
    obtain ⟨v, hvx, hpref⟩ := (hstep u hu).2
    have hvmem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hvx
    have hle : v.length ≤ M := Finset.le_sup (f := List.length) hvmem
    have hge : M + 1 ≤ v.length := hlen ▸ hpref.length_le
    omega
  · intro hinf
    classical
    -- Build an infinite branch keeping infinitely many elements of X below every prefix
    let S : List Bool → Set (List Bool) := fun u => {w | (τ w).testBit x = true ∧ u <+: w}
    have hS_split : ∀ u, S u ⊆ {u} ∪ S (u ++ [false]) ∪ S (u ++ [true]) := by
      rintro u w ⟨hwx, suf, rfl⟩
      cases suf with
      | nil => left; left; simp
      | cons b bs =>
        cases b
        · left; right; exact ⟨hwx, bs, by simp⟩
        · right; exact ⟨hwx, bs, by simp⟩
    have hnext : ∀ u, (S u).Infinite → (S (u ++ [false])).Infinite ∨ (S (u ++ [true])).Infinite := by
      intro u hu
      by_contra hboth
      push_neg at hboth
      have hfin : ({u} ∪ S (u ++ [false]) ∪ S (u ++ [true])).Finite :=
        ((Set.finite_singleton u).union hboth.1).union hboth.2
      exact hu (hfin.subset (hS_split u))
    let branch : ℕ → List Bool :=
      Nat.rec (motive := fun _ => List Bool) [] (fun _ u => if (S (u ++ [false])).Infinite then u ++ [false] else u ++ [true])
    have hbr_inf : ∀ n, (S (branch n)).Infinite := by
      intro n
      induction n with
      | zero =>
        have : S [] = {w | (τ w).testBit x = true} := by ext w; simp [S]
        simpa [branch, this] using hinf
      | succ m ih =>
        dsimp [branch]
        split_ifs with h0
        · exact h0
        · exact (hnext (branch m) ih).resolve_left h0
    have hbr_pref : ∀ a b, a ≤ b → branch a <+: branch b := by
      intro a b hab
      induction hab with
      | refl => exact List.prefix_refl _
      | @step m _ ih =>
        refine ih.trans ?_
        dsimp [branch]
        split_ifs <;> exact List.prefix_append _ _
    let P : List Bool → Bool := fun w => @decide (∃ n : ℕ, branch n = w) (Classical.propDecidable _)
    refine ⟨P, ⟨[], fun w hw => by
        rw [testBit_pushSet_zero] at hw; simpa [singSet] using hw,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨0, rfl⟩⟩, ?_⟩
    intro u hu
    have huP : P u = true := by
      have := hu u (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
    obtain ⟨n, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) huP
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hvP : P v = true := by
        have := hv v (by rw [testBit_pushSet_zero]; simp [singSet])
        rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
      obtain ⟨m, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hvP
      rcases le_total n m with hle | hle
      · left; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch n, by rw [testBit_pushSet_succ, testBit_pushSet_zero]; simp [singSet],
          hbr_pref n m hle⟩
      · right; intro w hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch m, by rw [testBit_pushSet_zero]; simp [singSet], hbr_pref m n hle⟩
    · by_cases h0 : (S (branch n ++ [false])).Infinite
      · left; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨n + 1, by simp [branch, h0]⟩
      · right; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨n + 1, by simp [branch, h0]⟩
    · obtain ⟨v, hvx, hvp⟩ := (hbr_inf n).nonempty
      refine ⟨v, fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_succ]; exact hvx,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch n, by rw [testBit_pushSet_succ, testBit_pushSet_zero]; simp [singSet], hvp⟩⟩

lemma rep_fFinite (k x : ℕ) :
    Represents (fFinite k x) k
      (fun τ => Set.Finite {w : List Bool | (τ w).testBit x = true}) :=
  represents_congr (rep_fNeg (rep_fInfinite k x)) (fun _ => not_not)

/-! Part 3: Binary tree encoding of bounded-treewidth chase runs -/

def allTuples (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range k).flatMap (fun x => (allTuples k m).map (fun xs => x :: xs))

lemma mem_allTuples (k m : ℕ) (xs : List ℕ) :
    xs ∈ allTuples k m ↔ xs.length = m ∧ ∀ x ∈ xs, x < k := by
  induction m generalizing xs with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ m ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      obtain ⟨hl, hall⟩ := (ih ys).mp hys
      refine ⟨by simp [hl], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · exact hx
      · exact hall z hzm
    · rintro ⟨hl, hall⟩
      cases xs with
      | nil => simp at hl
      | cons x ys =>
        refine ⟨x, hall x (by simp), ys, (ih ys).mpr ⟨by simp at hl; omega,
          fun z hz => hall z (by simp [hz])⟩, rfl⟩

def memNat (xs : List ℕ) (x : ℕ) : Bool :=
  xs.any (fun y => decide (y = x))

def idxOfNat (xs : List ℕ) (x : ℕ) : ℕ :=
  xs.foldr (fun y acc => if y = x then 0 else acc + 1) 0

lemma memNat_eq_true (xs : List ℕ) (x : ℕ) : memNat xs x = true ↔ x ∈ xs := by
  simp only [memNat, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

lemma memNat_eq_false (xs : List ℕ) (x : ℕ) : memNat xs x = false ↔ x ∉ xs := by
  rw [← Bool.not_eq_true, memNat_eq_true]

lemma idxOfNat_lt {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : idxOfNat xs x < xs.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    unfold idxOfNat
    simp only [List.foldr_cons, List.length_cons]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ite_false]
      have hmem : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact (hy rfl).elim; exact h
      have := ih hmem
      unfold idxOfNat at this
      omega

lemma getD_idxOfNat {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : xs.getD (idxOfNat xs x) 0 = x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    unfold idxOfNat
    simp only [List.foldr_cons]
    by_cases hy : y = x
    · subst hy; simp
    · simp only [hy, ite_false]
      have hmem : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact (hy rfl).elim; exact h
      simpa [idxOfNat] using ih hmem

lemma idxOfNat_getD {xs : List ℕ} (hnd : xs.Nodup) {j : ℕ} (hj : j < xs.length) :
    idxOfNat xs (xs.getD j 0) = j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    cases j with
    | zero => simp [idxOfNat]
    | succ m =>
      simp only [List.length_cons] at hj
      have hm : m < ys.length := by omega
      have hmem : ys.getD m 0 ∈ ys := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      have hne : y ≠ ys.getD m 0 := fun h => hy (h ▸ hmem)
      unfold idxOfNat
      simp only [List.foldr_cons, List.getD_cons_succ, hne, ite_false]
      have := ih hnd' hm
      unfold idxOfNat at this
      omega

def dedup (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => if memNat acc x then acc else acc ++ [x]) []

def listNodupB (xs : List ℕ) : Bool :=
  (xs.foldr (fun x p => (!memNat p.2 x && p.1, x :: p.2)) (true, [])).1

lemma mem_dedup_aux (acc xs : List ℕ) (y : ℕ) :
    y ∈ xs.foldl (fun a x => if memNat a x then a else a ++ [x]) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hc : memNat acc x = true
    · have hx : x ∈ acc := (memNat_eq_true acc x).mp hc
      simp only [hc, ite_true]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hx; exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton]
      tauto

lemma mem_dedup (xs : List ℕ) (y : ℕ) : y ∈ dedup xs ↔ y ∈ xs := by
  simpa [dedup] using mem_dedup_aux [] xs y

lemma nodup_dedup_aux (acc xs : List ℕ) (hacc : acc.Nodup) :
    (xs.foldl (fun a x => if memNat a x then a else a ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hc : memNat acc x = true
    · simp only [hc, ite_true]; exact ih acc hacc
    · simp only [hc, Bool.false_eq_true, ite_false]
      apply ih
      rw [List.nodup_append]
      refine ⟨hacc, List.nodup_singleton x, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      intro heq; subst heq
      exact hc ((memNat_eq_true acc a).mpr ha)

lemma nodup_dedup (xs : List ℕ) : (dedup xs).Nodup :=
  nodup_dedup_aux [] xs List.nodup_nil

lemma listNodupB_snd (xs : List ℕ) :
    (xs.foldr (fun x p => (!memNat p.2 x && p.1, x :: p.2)) (true, [])).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.foldr_cons, ih]

lemma listNodupB_eq_true (xs : List ℕ) : listNodupB xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [listNodupB]
  | cons x xs ih =>
    unfold listNodupB at ih ⊢
    simp only [List.foldr_cons, listNodupB_snd, Bool.and_eq_true, Bool.not_eq_true',
      List.nodup_cons, memNat_eq_false]
    rw [ih]

def atomListVars (as : List RawAtom) : List ℕ :=
  dedup (as.flatMap Prod.snd)

def rBodyVars (r : RawRule) : List ℕ := atomListVars r.1
def rHeadVars (r : RawRule) : List ℕ := atomListVars r.2
def rExistVars (r : RawRule) : List ℕ := (rHeadVars r).filter (fun x => !memNat (rBodyVars r) x)
def rBodyOnlyVars (r : RawRule) : List ℕ := (rBodyVars r).filter (fun x => !memNat (rHeadVars r) x)

def allRawAtoms (k : ℕ) (arities : List ℕ) : List RawAtom :=
  (List.range arities.length).flatMap (fun rel =>
    (allTuples k (arities.getD rel 0)).map (fun args => (rel, args)))

def firingExistNodup (r : RawRule) (hSlots : List ℕ) : Bool :=
  let hv := rHeadVars r
  listNodupB ((rExistVars r).map (fun x => hSlots.getD (idxOfNat hv x) 0))

def allRawFirings (k : ℕ) (rules : List RawRule) : List (ℕ × ℕ × List ℕ) :=
  (List.range k).flatMap (fun evS =>
    (List.range rules.length).flatMap (fun rIdx =>
      let r := rules.getD rIdx ([], [])
      ((allTuples k (rHeadVars r).length).filter (firingExistNodup r)).map
        (fun hSlots => (evS, rIdx, hSlots))))

-- Tree code bijection ℕ ≃ List Bool with parent (j - 1) / 2 < j.
def treeCode : List Bool → ℕ
  | [] => 0
  | w =>
    match hrev : w.reverse with
    | [] => 0
    | b :: rev => 2 * treeCode rev.reverse + if b = false then 1 else 2
termination_by w => w.length
decreasing_by
  have : rev.reverse.length = rev.length := List.length_reverse
  have hlen : w.length = (b :: rev).length := by
    rw [← List.length_reverse (as := w), hrev]
  simp at hlen; omega

lemma treeCode_nil : treeCode [] = 0 := by simp [treeCode]

lemma treeCode_append_false (w : List Bool) :
    treeCode (w ++ [false]) = 2 * treeCode w + 1 := by
  have hne : w ++ [false] ≠ [] := by simp
  conv_lhs => unfold treeCode
  cases h : w ++ [false] with
  | nil => exact absurd h hne
  | cons a l =>
    have hrev : (a :: l).reverse = false :: w.reverse := by rw [← h]; simp
    dsimp only
    split
    · next h0 => rw [hrev] at h0; cases h0
    · next b rev h0 => rw [hrev] at h0; injection h0 with hb hr; subst hb; subst hr; simp

lemma treeCode_append_true (w : List Bool) :
    treeCode (w ++ [true]) = 2 * treeCode w + 2 := by
  have hne : w ++ [true] ≠ [] := by simp
  conv_lhs => unfold treeCode
  cases h : w ++ [true] with
  | nil => exact absurd h hne
  | cons a l =>
    have hrev : (a :: l).reverse = true :: w.reverse := by rw [← h]; simp
    dsimp only
    split
    · next h0 => rw [hrev] at h0; cases h0
    · next b rev h0 => rw [hrev] at h0; injection h0 with hb hr; subst hb; subst hr; simp

def treeUncode : ℕ → List Bool
  | 0 => []
  | n + 1 => treeUncode (n / 2) ++ [decide (n % 2 = 1)]
termination_by n => n
decreasing_by omega

lemma treeUncode_treeCode (w : List Bool) : treeUncode (treeCode w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [treeCode_nil, treeUncode]
  | append_singleton u b ih =>
    cases b
    · rw [treeCode_append_false]
      unfold treeUncode
      have hdiv : (2 * treeCode u) / 2 = treeCode u := by omega
      simp [hdiv, ih]
    · rw [treeCode_append_true]
      have heq : 2 * treeCode u + 2 = (2 * treeCode u + 1) + 1 := by omega
      rw [heq]
      unfold treeUncode
      have hdiv : (2 * treeCode u + 1) / 2 = treeCode u := by omega
      have hmod : (2 * treeCode u + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, ih]

lemma treeCode_treeUncode (n : ℕ) : treeCode (treeUncode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [treeUncode, treeCode_nil]
    | succ m =>
      unfold treeUncode
      by_cases hmod : m % 2 = 1
      · simp only [hmod, decide_true]
        rw [treeCode_append_true, ih (m / 2) (by omega)]
        omega
      · simp only [hmod, decide_false]
        rw [treeCode_append_false, ih (m / 2) (by omega)]
        omega

lemma treeCode_prefix_le {u v : List Bool} (h : u <+: v) : treeCode u ≤ treeCode v := by
  obtain ⟨suf, rfl⟩ := h
  induction suf using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [← List.append_assoc]
    cases b
    · rw [treeCode_append_false]; omega
    · rw [treeCode_append_true]; omega

-- Slot-tree model abstraction directly corresponding to our MSO predicates!
structure SlotModel (k : ℕ) (raw : RawRuleSet) where
  pres : ℕ → List Bool → Bool
  keep : ℕ → List Bool → Bool
  kind : ℕ → List Bool → Bool
  edge : ℕ → ℕ → List Bool → Bool
  dAtom : ℕ → List Bool → Bool
  fire : ℕ → List Bool → Bool

def SlotModel.born {k raw} (M : SlotModel k raw) (s : ℕ) (u : List Bool) : Prop :=
  M.pres s u = true ∧ M.keep s u = false

def SlotModel.birthOf {k raw} (M : SlotModel k raw) (s : ℕ) (u w : List Bool) : Prop :=
  M.born s u ∧ u <+: w ∧ ∀ z, u <+: z → u ≠ z → z <+: w → M.keep s z = true

def SlotModel.directE {k raw} (M : SlotModel k raw) (s₁ : ℕ) (u₁ : List Bool)
    (s₂ : ℕ) (u₂ : List Bool) : Prop :=
  s₁ < k ∧ s₂ < k ∧ ∃ w, M.birthOf s₁ u₁ w ∧ M.birthOf s₂ u₂ w ∧ M.edge s₁ s₂ w = true

def SlotModel.Valid {k raw} (M : SlotModel k raw) : Prop :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  -- Structural
  (∀ s < k, M.keep s [] = false) ∧
  (∀ s < k, ∀ w, M.keep s w = true → M.pres s w = true) ∧
  (∀ s < k, ∀ w (b : Bool), M.keep s (w ++ [b]) = true →
    M.pres s w = true ∧ M.kind s w = M.kind s (w ++ [b])) ∧
  (∀ aIdx < atoms.length, ∀ w, M.dAtom aIdx w = true →
    ∀ s ∈ (atoms.getD aIdx (0, [])).2, M.pres s w = true ∧ M.kind s w = false) ∧
  (∀ s₁ < k, ∀ s₂ < k, ∀ w, M.edge s₁ s₂ w = true →
    M.pres s₁ w = true ∧ M.kind s₁ w = true ∧ M.pres s₂ w = true ∧ M.kind s₂ w = true) ∧
  (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
    let f := firings.getD fIdx (0, 0, [])
    M.pres f.1 w = true ∧ M.kind f.1 w = true ∧
    ∀ s ∈ f.2.2, M.pres s w = true ∧ M.kind s w = false) ∧
  -- D finite
  (∀ aIdx < atoms.length, Set.Finite {w | M.dAtom aIdx w = true}) ∧
  -- Infinitely many events
  (∃ s < k, Set.Infinite {u | M.born s u ∧ M.kind s u = true}) ∧
  -- Every event fires at a unique (w, fIdx)
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
    (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
      M.birthOf s u w ∧ M.fire fIdx w = true) ∧
    (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
      (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
      M.birthOf s u w₁ → M.birthOf s u w₂ →
      M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂)) ∧
  -- Reachability on (s, u) pairs
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop :=
    fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u)) ∧
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
    ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧
      Relation.TransGen Erel (s', v) (s, u)}) ∧
  -- Atom membership helpers in terms of value-birth pairs (s, u)
  let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
      (atoms.getD aIdx (0, [])).1 = rel ∧
      (atoms.getD aIdx (0, [])).2.length = vals.length ∧
      ∀ j < vals.length,
        (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
        M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
  let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
      M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
      let f := firings.getD fIdx (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
        ∀ j < vals.length,
          let x := b.2.getD j 0
          let pos := idxOfNat hv x
          f.2.2.getD pos 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
  let inInst := fun (P : (ℕ × List Bool) → Prop) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
      P (evS, evU) ∧ inF (evS, evU) rel vals
  let occInInst := fun (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool) =>
    (∃ w, M.birthOf val.1 val.2 w ∧ ∃ aIdx < atoms.length,
      M.dAtom aIdx w = true ∧ val.1 ∈ (atoms.getD aIdx (0, [])).2) ∨
    (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
      ∃ w, M.birthOf evS evU w ∧ M.birthOf val.1 val.2 w ∧
      ∃ fIdx < firings.length, M.fire fIdx w = true ∧
        (firings.getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ (firings.getD fIdx (0, 0, [])).2.2)
  -- Firing condition
  (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
    let f := firings.getD fIdx (0, 0, [])
    let r := raw.2.getD f.2.1 ([], [])
    let hv := rHeadVars r
    ∃ evU, M.birthOf f.1 evU w ∧
    ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
      (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
        M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
      let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
      -- Body matched in L = TransGen Erel · (f.1, evU)
      (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
        (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
          M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
        let evalB := fun x =>
          if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
          else evalHead x
        ∀ a ∈ r.1, inInst (fun ev => Relation.TransGen Erel ev (f.1, evU)) a.1 (a.2.map evalB)) ∧
      -- Head NOT satisfied in U = ¬ ReflTransGen Erel (f.1, evU) ·
      (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalU := fun x =>
          if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
          else evalHead x
        ∀ b ∈ r.2, inInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) b.1 (b.2.map evalU)) ∧
      -- Fresh existential head variables do not occur in U
      (∀ x ∈ rExistVars r, ¬ occInInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) (evalHead x))) ∧
  -- Model condition
  (∀ rIdx < raw.2.length,
    let r := raw.2.getD rIdx ([], [])
    ∀ bVals : List (ℕ × List Bool), bVals.length = (rBodyVars r).length →
      (∀ j < bVals.length, (bVals.getD j (0, [])).1 < k ∧
        M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
      let evalB := fun x => bVals.getD (idxOfNat (rBodyVars r) x) (0, [])
      (∀ a ∈ r.1, inInst (fun _ => True) a.1 (a.2.map evalB)) →
      ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalH := fun x =>
          if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
          else evalB x
        ∀ b ∈ r.2, inInst (fun _ => True) b.1 (b.2.map evalH))

/-! Part 4: Equivalence between H3Target and SlotModel.Valid -/

def H3Target (rs : RuleSet) (k : ℕ) : Prop :=
  ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop),
  let A := fun P => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
  let T := A (fun _ => True)
  (∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ), (∀ i, (B i).card ≤ k) ∧
    (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧ (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t) ∧
  (∀ i, ¬ Relation.TransGen E i i) ∧ (∀ i, Set.Finite {j | Relation.TransGen E j i}) ∧
  (∀ i, let U := A (fun j => ¬ Relation.ReflTransGen E i j); ∃ r ∈ rs.rules, ∃ h,
    (∀ a ∈ r.body, applyAtom h a ∈ A (fun j => Relation.TransGen E j i)) ∧ ¬ TriggerSatisfied U r h ∧
    F i = applyAtom h '' {b | b ∈ r.head} ∧ Set.InjOn h {x | x ∉ bodyVars r} ∧
    ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
  ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ T) → TriggerSatisfied T r h

def toRawAtom {rs : RuleSet} (a : Atom rs.numRels rs.arity) : RawAtom :=
  (a.rel.val, List.ofFn a.args)

def toRawRule {rs : RuleSet} (r : TGD rs.numRels rs.arity) : RawRule :=
  (r.body.map toRawAtom, r.head.map toRawAtom)

lemma toRaw_eq (rs : RuleSet) :
    toRaw rs = (List.ofFn rs.arity, rs.rules.map toRawRule) := rfl

lemma toRaw_rules_getD (rs : RuleSet) {rIdx : ℕ} (h : rIdx < rs.rules.length) :
    (toRaw rs).2.getD rIdx ([], []) = toRawRule (rs.rules[rIdx]'h) := by
  simp [toRaw_eq, List.getD_eq_getElem?_getD, h]

lemma prefix_or_prefix_of_prefix {α : Type} {u v w : List α} (hu : u <+: w) (hv : v <+: w) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => left; exact List.nil_prefix
  | cons a us ih =>
    cases v with
    | nil => right; exact List.nil_prefix
    | cons b vs =>
      cases w with
      | nil => obtain ⟨t, ht⟩ := hu; simp at ht
      | cons c ws =>
        obtain ⟨t1, ht1⟩ := hu; obtain ⟨t2, ht2⟩ := hv
        simp only [List.cons_append, List.cons.injEq] at ht1 ht2
        obtain ⟨rfl, ht1'⟩ := ht1; obtain ⟨rfl, ht2'⟩ := ht2
        rcases ih ⟨t1, ht1'⟩ ⟨t2, ht2'⟩ with h1 | h2
        · left; exact List.cons_prefix_cons.mpr ⟨rfl, h1⟩
        · right; exact List.cons_prefix_cons.mpr ⟨rfl, h2⟩

lemma prefix_antisymm {α : Type} {u v : List α} (h1 : u <+: v) (h2 : v <+: u) : u = v := by
  obtain ⟨s, rfl⟩ := h1
  have hle := h2.length_le
  simp only [List.length_append] at hle
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hs]

lemma nat_find_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ n, p n) (hq : ∃ n, q n) (h : ∀ n, p n ↔ q n) :
    Nat.find hp = Nat.find hq :=
  le_antisymm (Nat.find_min' hp ((h _).mpr (Nat.find_spec hq)))
    (Nat.find_min' hq ((h _).mp (Nat.find_spec hp)))

lemma mem_atomListVars (as : List RawAtom) (x : ℕ) :
    x ∈ atomListVars as ↔ ∃ a ∈ as, x ∈ a.2 := by
  simp [atomListVars, mem_dedup, List.mem_flatMap]

lemma nodup_rBodyVars (r : RawRule) : (rBodyVars r).Nodup := nodup_dedup _
lemma nodup_rHeadVars (r : RawRule) : (rHeadVars r).Nodup := nodup_dedup _
lemma nodup_rExistVars (r : RawRule) : (rExistVars r).Nodup :=
  (nodup_rHeadVars r).filter _
lemma nodup_rBodyOnlyVars (r : RawRule) : (rBodyOnlyVars r).Nodup :=
  (nodup_rBodyVars r).filter _

lemma mem_toRawAtom_args {rs : RuleSet} (a : Atom rs.numRels rs.arity) (x : ℕ) :
    x ∈ (toRawAtom a).2 ↔ x ∈ atomVars a := by
  simp [toRawAtom, atomVars, List.mem_ofFn]

lemma mem_rBodyVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rBodyVars (toRawRule r) ↔ x ∈ bodyVars r := by
  simp only [rBodyVars, toRawRule, mem_atomListVars, List.mem_map, bodyVars]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, (mem_toRawAtom_args a x).mp hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨toRawAtom a, ⟨a, ha, rfl⟩, (mem_toRawAtom_args a x).mpr hx⟩

lemma mem_rHeadVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rHeadVars (toRawRule r) ↔ ∃ b ∈ r.head, x ∈ atomVars b := by
  simp only [rHeadVars, toRawRule, mem_atomListVars, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩
    exact ⟨b, hb, (mem_toRawAtom_args b x).mp hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨toRawAtom b, ⟨b, hb, rfl⟩, (mem_toRawAtom_args b x).mpr hx⟩

lemma mem_rExistVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rExistVars (toRawRule r) ↔ (∃ b ∈ r.head, x ∈ atomVars b) ∧ x ∉ bodyVars r := by
  simp only [rExistVars, List.mem_filter, Bool.not_eq_true', memNat_eq_false,
    mem_rHeadVars_toRaw, mem_rBodyVars_toRaw]

lemma mem_rBodyOnlyVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rBodyOnlyVars (toRawRule r) ↔ x ∈ bodyVars r ∧ ¬ ∃ b ∈ r.head, x ∈ atomVars b := by
  simp only [rBodyOnlyVars, List.mem_filter, Bool.not_eq_true', memNat_eq_false,
    mem_rBodyVars_toRaw, mem_rHeadVars_toRaw]

lemma mem_allRawAtoms (k : ℕ) (arities : List ℕ) (a : RawAtom) :
    a ∈ allRawAtoms k arities ↔
      a.1 < arities.length ∧ a.2.length = arities.getD a.1 0 ∧ ∀ s ∈ a.2, s < k := by
  simp only [allRawAtoms, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨rel, hrel, args, hargs, rfl⟩
    obtain ⟨hl, hall⟩ := (mem_allTuples k _ args).mp hargs
    exact ⟨hrel, hl, hall⟩
  · rintro ⟨hrel, hl, hall⟩
    exact ⟨a.1, hrel, a.2, (mem_allTuples k _ a.2).mpr ⟨hl, hall⟩, rfl⟩

lemma firingExistNodup_iff (r : RawRule) (hSlots : List ℕ) :
    firingExistNodup r hSlots = true ↔
      ∀ x ∈ rExistVars r, ∀ y ∈ rExistVars r,
        hSlots.getD (idxOfNat (rHeadVars r) x) 0 = hSlots.getD (idxOfNat (rHeadVars r) y) 0 → x = y := by
  unfold firingExistNodup
  rw [listNodupB_eq_true, List.nodup_map_iff_inj_on (nodup_rExistVars r)]

lemma mem_allRawFirings (k : ℕ) (rules : List RawRule) (f : ℕ × ℕ × List ℕ) :
    f ∈ allRawFirings k rules ↔
      f.1 < k ∧ f.2.1 < rules.length ∧
      f.2.2.length = (rHeadVars (rules.getD f.2.1 ([], []))).length ∧
      (∀ s ∈ f.2.2, s < k) ∧
      firingExistNodup (rules.getD f.2.1 ([], [])) f.2.2 = true := by
  simp only [allRawFirings, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨evS, hev, rIdx, hr, hSlots, ⟨htup, hnd⟩, rfl⟩
    obtain ⟨hl, hall⟩ := (mem_allTuples k _ hSlots).mp htup
    exact ⟨hev, hr, hl, hall, hnd⟩
  · rintro ⟨hev, hr, hl, hall, hnd⟩
    exact ⟨f.1, hev, f.2.1, hr, f.2.2, ⟨(mem_allTuples k _ f.2.2).mpr ⟨hl, hall⟩, hnd⟩, rfl⟩

lemma getD_mem_of_lt {α : Type} (xs : List α) {i : ℕ} (hi : i < xs.length) (d : α) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

lemma getD_of_lt {α : Type} (xs : List α) {i : ℕ} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

lemma exists_idx_of_mem {α : Type} (xs : List α) {x : α} (hx : x ∈ xs) (d : α) :
    ∃ i < xs.length, xs.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, getD_of_lt xs hi d⟩

lemma getD_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (hi : i < xs.length) :
    (xs.map f).getD i d₂ = f (xs.getD i d₁) := by
  rw [getD_of_lt (xs.map f) (by simpa using hi), getD_of_lt xs hi]
  simp

-- Binary tree embedding helpers for Part 4A
def stripTrueRev : List Bool → List Bool × ℕ
  | true :: r => let p := stripTrueRev r; (p.1, p.2 + 1)
  | r => (r.reverse, 0)

def stripTrue (w : List Bool) : List Bool × ℕ := stripTrueRev w.reverse

lemma stripTrueRev_spec (r : List Bool) :
    r.reverse = (stripTrueRev r).1 ++ List.replicate (stripTrueRev r).2 true := by
  induction r with
  | nil => simp [stripTrueRev]
  | cons b r ih =>
    cases b with
    | false => simp [stripTrueRev]
    | true =>
      simp only [stripTrueRev, List.reverse_cons, List.replicate_succ', ← List.append_assoc]
      rw [← ih]

lemma stripTrue_replicate (base : List Bool) (m : ℕ)
    (hb : base = [] ∨ ∃ u, base = u ++ [false]) :
    stripTrue (base ++ List.replicate m true) = (base, m) := by
  unfold stripTrue
  rw [List.reverse_append, List.reverse_replicate]
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases hb with rfl | ⟨u, rfl⟩
    · rfl
    · simp [stripTrueRev]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, stripTrueRev, ih]

def childRank (p : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun j' => j' > 0 ∧ p j' = p j)).card

def embedTree (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) : ℕ → List Bool
  | 0 => []
  | j + 1 => embedTree p hp (p (j + 1)) ++ List.replicate (childRank p (j + 1)) true ++ [false]
termination_by j => j
decreasing_by exact hp (j + 1) (Nat.succ_pos j)

lemma embedTree_zero (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) : embedTree p hp 0 = [] := by
  unfold embedTree; rfl

lemma embedTree_succ (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) (j : ℕ) :
    embedTree p hp (j + 1) =
      embedTree p hp (p (j + 1)) ++ List.replicate (childRank p (j + 1)) true ++ [false] := by
  conv_lhs => unfold embedTree

lemma embedTree_base (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) (t : ℕ) :
    embedTree p hp t = [] ∨ ∃ u, embedTree p hp t = u ++ [false] := by
  cases t with
  | zero => left; exact embedTree_zero p hp
  | succ j => right; exact ⟨_, embedTree_succ p hp j⟩

lemma embedTree_inj (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) :
    Function.Injective (embedTree p hp) := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    intro hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        rw [embedTree_zero, embedTree_succ] at hab
        exact absurd (congrArg List.length hab) (by simp)
    | succ a' =>
      cases b with
      | zero =>
        rw [embedTree_zero, embedTree_succ] at hab
        exact absurd (congrArg List.length hab) (by simp)
      | succ b' =>
        rw [embedTree_succ, embedTree_succ] at hab
        have h1 : embedTree p hp (p (a' + 1)) ++ List.replicate (childRank p (a' + 1)) true =
            embedTree p hp (p (b' + 1)) ++ List.replicate (childRank p (b' + 1)) true :=
          List.append_inj_left' hab rfl
        have hst := congrArg stripTrue h1
        rw [stripTrue_replicate _ _ (embedTree_base p hp _),
          stripTrue_replicate _ _ (embedTree_base p hp _)] at hst
        have hp_eq : p (a' + 1) = p (b' + 1) := by
          have ha_lt := hp (a' + 1) (Nat.succ_pos a')
          have hb_lt := hp (b' + 1) (Nat.succ_pos b')
          exact ih (p (a' + 1) + p (b' + 1)) (by omega) rfl (Prod.mk.inj hst).1
        have hr_eq : childRank p (a' + 1) = childRank p (b' + 1) := (Prod.mk.inj hst).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) ⊂
              (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              exact ⟨by omega, hx.2.1, hx.2.2.trans hp_eq⟩
            · have hm : a' + 1 ∈ (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) := by
                simp [hlt, hp_eq]
              rw [← heq] at hm
              simp at hm
          exact absurd hr_eq (ne_of_lt (Finset.card_lt_card hsub))
        · have hsub : (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) ⊂
              (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              exact ⟨by omega, hx.2.1, hx.2.2.trans hp_eq.symm⟩
            · have hm : b' + 1 ∈ (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) := by
                simp [hgt, hp_eq]
              rw [← heq] at hm
              simp at hm
          exact absurd hr_eq.symm (ne_of_lt (Finset.card_lt_card hsub))

lemma embedTree_spine_inj (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j)
    {t₁ t₂ m₁ m₂ : ℕ}
    (h : embedTree p hp t₁ ++ List.replicate m₁ true =
         embedTree p hp t₂ ++ List.replicate m₂ true) :
    t₁ = t₂ ∧ m₁ = m₂ := by
  have hst := congrArg stripTrue h
  rw [stripTrue_replicate _ _ (embedTree_base p hp _),
    stripTrue_replicate _ _ (embedTree_base p hp _)] at hst
  exact ⟨embedTree_inj p hp (Prod.mk.inj hst).1, (Prod.mk.inj hst).2⟩

-- Slot assignment step preserving kept elements in the same slot
noncomputable def slotStep (k : ℕ) (S : Finset ℕ) (hS : S.card ≤ k)
    (prev : Fin k → Option ℕ)
    (hprev : ∀ s₁ s₂ x, prev s₁ = some x → prev s₂ = some x → s₁ = s₂) :
    { f : Fin k → Option ℕ //
      (∀ s₁ s₂ x, f s₁ = some x → f s₂ = some x → s₁ = s₂) ∧
      (∀ x, (∃ s, f s = some x) ↔ x ∈ S) ∧
      (∀ s x, prev s = some x → x ∈ S → f s = some x) } := by
  classical
  let kept : Finset (Fin k) := Finset.univ.filter (fun s => ∃ x ∈ S, prev s = some x)
  let free : Finset (Fin k) := Finset.univ \ kept
  let oldE : Finset ℕ := S.filter (fun x => ∃ s : Fin k, prev s = some x)
  let newE : Finset ℕ := S.filter (fun x => ¬ ∃ s : Fin k, prev s = some x)
  have hcard_old : kept.card = oldE.card := by
    refine Finset.card_bij (fun s hs => (Finset.mem_filter.mp hs).2.choose) ?_ ?_ ?_
    · intro s hs
      have hspec := (Finset.mem_filter.mp hs).2.choose_spec
      exact Finset.mem_filter.mpr ⟨hspec.1, s, hspec.2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.mem_filter.mp hs₁).2.choose_spec.2
      have h2 := (Finset.mem_filter.mp hs₂).2.choose_spec.2
      rw [heq] at h1
      exact hprev s₁ s₂ _ h1 h2
    · intro x hx
      obtain ⟨hxS, s, hs⟩ := Finset.mem_filter.mp hx
      have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hs⟩
      refine ⟨s, hsk, ?_⟩
      have hsp := (Finset.mem_filter.mp hsk).2.choose_spec.2
      exact Option.some.inj (hsp.symm.trans hs)
  have hsum_S : oldE.card + newE.card = S.card := by
    have hdisj : Disjoint oldE newE := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : oldE ∪ newE = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, oldE, newE]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_k : kept.card + free.card = k := by
    have hsub : kept ⊆ Finset.univ := Finset.subset_univ kept
    have := Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have hle : kept.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ kept
    dsimp only [free]
    omega
  have hnew_le : newE.card ≤ free.card := by omega
  let eFree : free ≃ Fin free.card := Finset.equivFin free
  let eNew : newE ≃ Fin newE.card := Finset.equivFin newE
  let f : Fin k → Option ℕ := fun s =>
    if hs : s ∈ kept then prev s
    else
      let idx := (eFree ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩).val
      if hidx : idx < newE.card then some (eNew.symm ⟨idx, hidx⟩).val else none
  have hkept_val : ∀ s (hs : s ∈ kept), ∃ x ∈ S, f s = some x := by
    intro s hs
    obtain ⟨x, hxS, hpx⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨x, hxS, by simp [f, hs, hpx]⟩
  have hfree_val : ∀ s (hs : s ∉ kept) x, f s = some x → x ∈ newE := by
    intro s hs x hx
    simp only [f, hs, dite_false] at hx
    split_ifs at hx with hidx
    · cases hx; exact (eNew.symm ⟨_, hidx⟩).2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s₁ s₂ x h1 h2
    by_cases hs1 : s₁ ∈ kept <;> by_cases hs2 : s₂ ∈ kept
    · simp only [f, hs1, hs2, dite_true] at h1 h2
      exact hprev s₁ s₂ x h1 h2
    · exfalso
      simp only [f, hs1, dite_true] at h1
      have hnew := hfree_val s₂ hs2 x h2
      exact (Finset.mem_filter.mp hnew).2 ⟨s₁, h1⟩
    · exfalso
      simp only [f, hs2, dite_true] at h2
      have hnew := hfree_val s₁ hs1 x h1
      exact (Finset.mem_filter.mp hnew).2 ⟨s₂, h2⟩
    · simp only [f, hs1, hs2, dite_false] at h1 h2
      split_ifs at h1 with hi1
      · split_ifs at h2 with hi2
        · have heq : (eNew.symm ⟨_, hi1⟩).val = (eNew.symm ⟨_, hi2⟩).val := Option.some.inj (h1.trans h2.symm)
          have hsub : eNew.symm ⟨_, hi1⟩ = eNew.symm ⟨_, hi2⟩ := Subtype.ext heq
          have hfin : (⟨(eFree ⟨s₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs1⟩⟩).val, hi1⟩ : Fin newE.card) =
              ⟨(eFree ⟨s₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs2⟩⟩).val, hi2⟩ := eNew.symm.injective hsub
          have hval : (eFree ⟨s₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs1⟩⟩).val =
              (eFree ⟨s₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs2⟩⟩).val :=
            congrArg (Fin.val : Fin newE.card → ℕ) hfin
          have hfr := eFree.injective (Fin.ext hval)
          exact congrArg Subtype.val hfr
  · intro x
    constructor
    · rintro ⟨s, hs⟩
      by_cases hsk : s ∈ kept
      · obtain ⟨y, hyS, hfy⟩ := hkept_val s hsk
        have : x = y := Option.some.inj (hs.symm.trans hfy)
        exact this ▸ hyS
      · exact (Finset.mem_filter.mp (hfree_val s hsk x hs)).1
    · intro hxS
      by_cases hold : ∃ s : Fin k, prev s = some x
      · obtain ⟨s, hs⟩ := hold
        have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hs⟩
        exact ⟨s, by simp [f, hsk, hs]⟩
      · have hxnew : x ∈ newE := Finset.mem_filter.mpr ⟨hxS, hold⟩
        let idx := (eNew ⟨x, hxnew⟩).val
        have hidx_new : idx < newE.card := (eNew ⟨x, hxnew⟩).isLt
        have hidx_free : idx < free.card := lt_of_lt_of_le hidx_new hnew_le
        let sf := eFree.symm ⟨idx, hidx_free⟩
        have hsnk : sf.val ∉ kept := (Finset.mem_sdiff.mp sf.2).2
        refine ⟨sf.val, ?_⟩
        simp only [f, hsnk, dite_false]
        have heq_f : eFree ⟨sf.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnk⟩⟩ = ⟨idx, hidx_free⟩ := by
          have : (⟨sf.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnk⟩⟩ : free) = sf := Subtype.ext rfl
          rw [this]; exact eFree.apply_symm_apply _
        simp only [heq_f, hidx_new, dite_true]
        have : (⟨idx, hidx_new⟩ : Fin newE.card) = eNew ⟨x, hxnew⟩ := Fin.ext rfl
        rw [this, eNew.symm_apply_apply]
  · intro s x hps hxS
    have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hps⟩
    simp [f, hsk, hps]

noncomputable def buildSlotMapRev (k : ℕ) (bag : List Bool → Finset ℕ) (hcard : ∀ w, (bag w).card ≤ k) :
    (r : List Bool) →
    { f : Fin k → Option ℕ //
      (∀ s₁ s₂ x, f s₁ = some x → f s₂ = some x → s₁ = s₂) ∧
      (∀ x, (∃ s, f s = some x) ↔ x ∈ bag r.reverse) }
  | [] =>
    let res := slotStep k (bag []) (hcard []) (fun _ => none) (fun _ _ _ h => by cases h)
    ⟨res.1, res.2.1, res.2.2.1⟩
  | b :: r =>
    let prev := buildSlotMapRev k bag hcard r
    let res := slotStep k (bag (r.reverse ++ [b])) (hcard _) prev.1 prev.2.1
    ⟨res.1, res.2.1, by simpa [List.reverse_cons] using res.2.2.1⟩

lemma buildSlotMapRev_keep (k : ℕ) (bag : List Bool → Finset ℕ) (hcard : ∀ w, (bag w).card ≤ k)
    (w : List Bool) (b : Bool) (s : Fin k) (x : ℕ)
    (hprev : (buildSlotMapRev k bag hcard w.reverse).1 s = some x)
    (hmem : x ∈ bag (w ++ [b])) :
    (buildSlotMapRev k bag hcard (w ++ [b]).reverse).1 s = some x := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  dsimp only [buildSlotMapRev]
  let res := slotStep k (bag (w.reverse.reverse ++ [b])) (hcard _)
    (buildSlotMapRev k bag hcard w.reverse).1 (buildSlotMapRev k bag hcard w.reverse).2.1
  have := res.2.2.2 s x hprev (by simpa using hmem)
  exact this

-- Helper: prefix induction step for reverse-growing words
lemma prefix_append_cases {u v : List Bool} {b : Bool} (h : u <+: v ++ [b]) :
    u <+: v ∨ u = v ++ [b] := by
  obtain ⟨s, hs⟩ := h
  cases s using List.reverseRecOn with
  | nil => right; simpa using hs
  | append_singleton s' c =>
    left
    rw [← List.append_assoc] at hs
    have h1 := List.append_inj_left' hs rfl
    exact ⟨s', h1⟩

lemma prefix_replicate_cases {u v : List Bool} {m : ℕ} (h : u <+: v ++ List.replicate m true) :
    u <+: v ∨ ∃ r ≤ m, u = v ++ List.replicate r true := by
  induction m generalizing u with
  | zero => left; simpa using h
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc] at h
    rcases prefix_append_cases h with h1 | rfl
    · rcases ih h1 with h2 | ⟨r, hr, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨r, Nat.le_succ_of_le hr, rfl⟩
    · exact Or.inr ⟨m + 1, le_refl _, by rw [List.replicate_succ', ← List.append_assoc]⟩

set_option maxHeartbeats 800000 in
lemma h3Target_to_slotModel {rs : RuleSet} {k : ℕ} (ht : H3Target rs k) :
    ∃ M : SlotModel k (toRaw rs), M.Valid := by
  classical
  obtain ⟨D, F, E, ⟨B, p, hcard, hpar, hD_cov, hF_cov, hE_cov⟩, hdag, hfin, hfire, hmodel⟩ := ht
  have hp : ∀ j > 0, p j < j := fun j hj => (hpar 0 j hj).1
  let emb : ℕ → List Bool := embedTree p hp
  let bag : List Bool → Finset ℕ := fun w =>
    if h : ∃ t m, w = emb t ++ List.replicate m true then B h.choose else ∅
  have hbag_emb : ∀ t m, bag (emb t ++ List.replicate m true) = B t := by
    intro t m
    have hex : ∃ t' m', emb t ++ List.replicate m true = emb t' ++ List.replicate m' true := ⟨t, m, rfl⟩
    simp only [bag, hex, dite_true]
    obtain ⟨m', hm'⟩ := hex.choose_spec
    have hteq := (embedTree_spine_inj p hp hm').1
    exact congrArg B hteq.symm
  have hbag0 : ∀ t, bag (emb t) = B t := fun t => by simpa using hbag_emb t 0
  have hbag_card : ∀ w, (bag w).card ≤ k := by
    intro w
    simp only [bag]
    split_ifs with h
    · exact hcard _
    · simp
  have hbag_in_B : ∀ w x, x ∈ bag w → ∃ t, x ∈ B t := by
    intro w x hx
    simp only [bag] at hx
    split_ifs at hx with h
    · exact ⟨h.choose, hx⟩
    · simp at hx
  -- Connectedness of {w | x ∈ bag w} rooted at emb (Nat.find ⟨t, hx⟩)
  have hconn_emb : ∀ x (hex : ∃ t, x ∈ B t),
      let t₀ := Nat.find hex
      ∀ t, x ∈ B t → emb t₀ <+: emb t ∧
        ∀ z, emb t₀ <+: z → z <+: emb t → x ∈ bag z := by
    intro x hex t₀ t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hxt
      by_cases heq : t = t₀
      · subst heq
        refine ⟨List.prefix_refl _, fun z h1 h2 => ?_⟩
        have hz : z = emb t₀ := prefix_antisymm h2 h1
        rw [hz, hbag0]
        exact hxt
      · have hle : t₀ ≤ t := Nat.find_min' hex hxt
        have hlt : t₀ < t := lt_of_le_of_ne hle (Ne.symm heq)
        have ht0 : x ∈ B t₀ := Nat.find_spec hex
        have hpt_lt : p t < t := (hpar t₀ t hlt).1
        have hxpt : x ∈ B (p t) := (hpar t₀ t hlt).2 (Finset.mem_inter.mpr ⟨ht0, hxt⟩)
        obtain ⟨hpref, hmid⟩ := ih (p t) hpt_lt hxpt
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        have hemb_eq : emb (t' + 1) =
            emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true ++ [false] :=
          embedTree_succ p hp t'
        refine ⟨?_, fun z hz1 hz2 => ?_⟩
        · rw [hemb_eq]
          exact hpref.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
        · rw [hemb_eq] at hz2
          rcases prefix_append_cases hz2 with h1 | rfl
          · rcases prefix_replicate_cases h1 with h2 | ⟨r, _, rfl⟩
            · exact hmid z hz1 h2
            · rw [hbag_emb]; exact hxpt
          · rw [← hemb_eq, hbag0]; exact hxt
  have hconn : ∀ x (hex : ∃ t, x ∈ B t),
      let t₀ := Nat.find hex
      ∀ w, x ∈ bag w → emb t₀ <+: w ∧
        ∀ z, emb t₀ <+: z → z <+: w → x ∈ bag z := by
    intro x hex t₀ w hxw
    have hw : ∃ t m, w = emb t ++ List.replicate m true := by
      by_contra hn; simp [bag, hn] at hxw
    obtain ⟨t, m, rfl⟩ := hw
    rw [hbag_emb] at hxw
    obtain ⟨hp1, hm1⟩ := hconn_emb x hex t hxw
    refine ⟨hp1.trans (List.prefix_append _ _), fun z hz1 hz2 => ?_⟩
    rcases prefix_replicate_cases hz2 with h2 | ⟨r, _, rfl⟩
    · exact hm1 z hz1 h2
    · rw [hbag_emb]; exact hxw
  let sm : List Bool → Fin k → Option ℕ := fun w => (buildSlotMapRev k bag hbag_card w.reverse).1
  have hsm_inj : ∀ w (s₁ s₂ : Fin k) x, sm w s₁ = some x → sm w s₂ = some x → s₁ = s₂ :=
    fun w => (buildSlotMapRev k bag hbag_card w.reverse).2.1
  have hsm_mem : ∀ w x, (∃ s : Fin k, sm w s = some x) ↔ x ∈ bag w := by
    intro w x
    simpa [sm] using (buildSlotMapRev k bag hbag_card w.reverse).2.2 x
  have hsm_keep : ∀ w b (s : Fin k) x, sm w s = some x → x ∈ bag (w ++ [b]) → sm (w ++ [b]) s = some x :=
    buildSlotMapRev_keep k bag hbag_card
  -- Witness choices for D atoms and firing events
  let raw := toRaw rs
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  have hd_w : ∀ a : Atom rs.numRels rs.arity, a ∈ D →
      ∃ t, ∀ x ∈ atomVars a, 2 * x ∈ B t := hD_cov
  -- For each a ∈ D, choose witness node wD a and atom index aIdxD a
  have hD_ex : ∀ a : Atom rs.numRels rs.arity, a ∈ D →
      ∃ (w : List Bool) (aIdx : ℕ), aIdx < atoms.length ∧
        (atoms.getD aIdx (0, [])).1 = a.rel.val ∧
        (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
        ∀ j (hj : j < rs.arity a.rel),
          ∃ hs : (atoms.getD aIdx (0, [])).2.getD j 0 < k,
            sm w ⟨_, hs⟩ = some (2 * a.args ⟨j, hj⟩) := by
    intro a ha
    obtain ⟨t, ht⟩ := hD_cov a ha
    let w := emb t
    have hbw : bag w = B t := by simpa [w] using hbag_emb t 0
    have hslot_arg : ∀ j : Fin (rs.arity a.rel), ∃ s : Fin k, sm w s = some (2 * a.args j) := by
      intro j
      exact (hsm_mem w _).mpr (hbw ▸ ht (a.args j) ⟨j, rfl⟩)
    let slots : List ℕ := List.ofFn (fun j : Fin (rs.arity a.rel) => (hslot_arg j).choose.val)
    have hmem_at : (a.rel.val, slots) ∈ atoms := by
      rw [mem_allRawAtoms]
      refine ⟨by simp [raw, toRaw, a.rel.isLt], ?_, ?_⟩
      · simp [raw, toRaw, slots, List.getD_eq_getElem?_getD, a.rel.isLt]
      · intro s hs
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
        exact (hslot_arg j).choose.isLt
    obtain ⟨aIdx, haIdx, hget⟩ := exists_idx_of_mem atoms hmem_at (0, [])
    refine ⟨w, aIdx, haIdx, by rw [hget], by rw [hget]; simp [slots], fun j hj => ?_⟩
    rw [hget]
    have hgj : slots.getD j 0 = (hslot_arg ⟨j, hj⟩).choose.val := by
      simp [slots, List.getD_eq_getElem?_getD, hj]
    refine ⟨by rw [hgj]; exact (hslot_arg ⟨j, hj⟩).choose.isLt, ?_⟩
    have hfe : (⟨slots.getD j 0, by rw [hgj]; exact (hslot_arg ⟨j, hj⟩).choose.isLt⟩ : Fin k) =
        (hslot_arg ⟨j, hj⟩).choose := Fin.ext hgj
    rw [hfe]
    exact (hslot_arg ⟨j, hj⟩).choose_spec
  -- For each event i : ℕ, choose witness rule rIdx, homomorphism h, node wF i, and firing index fIdxF i
  have hF_ex : ∀ i : ℕ,
      ∃ (rIdx : ℕ) (h : ℕ → ℕ) (w : List Bool) (fIdx : ℕ),
        rIdx < rs.rules.length ∧
        let r := rs.rules.getD rIdx ⟨[], []⟩
        let U := (D : Set _) ∪ {a | ∃ j, ¬ Relation.ReflTransGen E i j ∧ a ∈ F j}
        (∀ a ∈ r.body, applyAtom h a ∈ (D : Set _) ∪ {a | ∃ j, Relation.TransGen E j i ∧ a ∈ F j}) ∧
        ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        (∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
        fIdx < firings.length ∧
        (firings.getD fIdx (0, 0, [])).2.1 = rIdx ∧
        (∃ hs : (firings.getD fIdx (0, 0, [])).1 < k, sm w ⟨_, hs⟩ = some (2 * i + 1)) ∧
        (firings.getD fIdx (0, 0, [])).2.2.length = (rHeadVars (toRawRule r)).length ∧
        ∀ j (hj : j < (rHeadVars (toRawRule r)).length),
          ∃ hs : (firings.getD fIdx (0, 0, [])).2.2.getD j 0 < k,
            sm w ⟨_, hs⟩ = some (2 * h ((rHeadVars (toRawRule r)).getD j 0)) := by
    intro i
    obtain ⟨r, hr_mem, h, hL, hU_nsat, hFi, hinj, hfresh⟩ := hfire i
    obtain ⟨rIdx, hrIdx, hr_eq⟩ := List.mem_iff_getElem.mp hr_mem
    subst hr_eq
    have hr_getD : rs.rules.getD rIdx ⟨[], []⟩ = rs.rules[rIdx]'hrIdx := getD_of_lt rs.rules hrIdx ⟨[], []⟩
    obtain ⟨t, ht_ev, ht_F⟩ := hF_cov i
    let w := emb t
    have hbw : bag w = B t := hbag0 t
    have hev_slot : ∃ s : Fin k, sm w s = some (2 * i + 1) := (hsm_mem w _).mpr (hbw ▸ ht_ev)
    let rr := toRawRule (rs.rules[rIdx]'hrIdx)
    have hvar_slot : ∀ j : Fin (rHeadVars rr).length,
        ∃ s : Fin k, sm w s = some (2 * h ((rHeadVars rr).getD j.val 0)) := by
      intro j
      have hmem_hv : (rHeadVars rr).getD j.val 0 ∈ rHeadVars rr := getD_mem_of_lt _ j.isLt 0
      obtain ⟨b, hb, hxb⟩ := (mem_rHeadVars_toRaw _ _).mp hmem_hv
      have hab : applyAtom h b ∈ F i := by rw [hFi]; exact ⟨b, hb, rfl⟩
      have hxab : h ((rHeadVars rr).getD j.val 0) ∈ atomVars (applyAtom h b) := by
        obtain ⟨idx, hidx⟩ := hxb
        exact ⟨idx, by simp [applyAtom, hidx]⟩
      exact (hsm_mem w _).mpr (hbw ▸ ht_F _ hab _ hxab)
    let hSlots : List ℕ := List.ofFn (fun j : Fin (rHeadVars rr).length => (hvar_slot j).choose.val)
    have hraw_get : raw.2.getD rIdx ([], []) = rr := toRaw_rules_getD rs hrIdx
    have hnodup : firingExistNodup rr hSlots = true := by
      rw [firingExistNodup_iff]
      intro x hx y hy heq
      have hxh : x ∈ rHeadVars rr := (List.mem_filter.mp hx).1
      have hyh : y ∈ rHeadVars rr := (List.mem_filter.mp hy).1
      have hix := idxOfNat_lt hxh
      have hiy := idxOfNat_lt hyh
      have hsx : hSlots.getD (idxOfNat (rHeadVars rr) x) 0 = (hvar_slot ⟨_, hix⟩).choose.val := by
        simp [hSlots, List.getD_eq_getElem?_getD, hix]
      have hsy : hSlots.getD (idxOfNat (rHeadVars rr) y) 0 = (hvar_slot ⟨_, hiy⟩).choose.val := by
        simp [hSlots, List.getD_eq_getElem?_getD, hiy]
      rw [hsx, hsy] at heq
      have hfin : (hvar_slot ⟨_, hix⟩).choose = (hvar_slot ⟨_, hiy⟩).choose := Fin.ext heq
      have h1 := (hvar_slot ⟨_, hix⟩).choose_spec
      have h2 := (hvar_slot ⟨_, hiy⟩).choose_spec
      rw [hfin] at h1
      have hval := Option.some.inj (h1.symm.trans h2)
      rw [getD_idxOfNat hxh, getD_idxOfNat hyh] at hval
      have hhxy : h x = h y := by omega
      exact hinj ((mem_rExistVars_toRaw _ x).mp hx).2 ((mem_rExistVars_toRaw _ y).mp hy).2 hhxy
    have hmem_f : (hev_slot.choose.val, rIdx, hSlots) ∈ firings := by
      rw [mem_allRawFirings]
      refine ⟨hev_slot.choose.isLt, by simp [raw, toRaw, hrIdx], ?_, ?_, ?_⟩
      · rw [hraw_get]; simp [hSlots]
      · intro s hs; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; exact (hvar_slot j).choose.isLt
      · rw [hraw_get]; exact hnodup
    obtain ⟨fIdx, hfIdx, hget⟩ := exists_idx_of_mem firings hmem_f (0, 0, [])
    refine ⟨rIdx, h, w, fIdx, hrIdx, ?_⟩
    dsimp only
    rw [hr_getD]
    refine ⟨hL, hU_nsat, hFi, hinj, hfresh, hfIdx, by rw [hget], ?_, ?_, ?_⟩
    · rw [hget]; exact ⟨hev_slot.choose.isLt, hev_slot.choose_spec⟩
    · rw [hget]; simp [hSlots, rr]
    · intro j hj
      rw [hget]
      have hgj : hSlots.getD j 0 = (hvar_slot ⟨j, hj⟩).choose.val := by
        simp [hSlots, rr, List.getD_eq_getElem?_getD, hj]
      refine ⟨by rw [hgj]; exact (hvar_slot ⟨j, hj⟩).choose.isLt, ?_⟩
      have hfe : (⟨hSlots.getD j 0, by rw [hgj]; exact (hvar_slot ⟨j, hj⟩).choose.isLt⟩ : Fin k) =
          (hvar_slot ⟨j, hj⟩).choose := Fin.ext hgj
      rw [hfe]
      exact (hvar_slot ⟨j, hj⟩).choose_spec
  let wD : ∀ a ∈ D, List Bool := fun a ha => (hD_ex a ha).choose
  let aIdxD : ∀ a ∈ D, ℕ := fun a ha => (hD_ex a ha).choose_spec.choose
  let rIdxF : ℕ → ℕ := fun i => (hF_ex i).choose
  let hFunF : ℕ → (ℕ → ℕ) := fun i => (hF_ex i).choose_spec.choose
  let wF : ℕ → List Bool := fun i => (hF_ex i).choose_spec.choose_spec.choose
  let fIdxF : ℕ → ℕ := fun i => (hF_ex i).choose_spec.choose_spec.choose_spec.choose
  let M : SlotModel k raw := {
    pres := fun s w => if hs : s < k then (sm w ⟨s, hs⟩).isSome else false
    keep := fun s w =>
      if hs : s < k then
        match w.reverse with
        | [] => false
        | _ :: r => decide (sm r.reverse ⟨s, hs⟩ = sm w ⟨s, hs⟩ ∧ (sm w ⟨s, hs⟩).isSome)
      else false
    kind := fun s w =>
      if hs : s < k then
        match sm w ⟨s, hs⟩ with
        | some v => decide (v % 2 = 1)
        | none => false
      else false
    edge := fun s₁ s₂ w =>
      if h1 : s₁ < k then if h2 : s₂ < k then
        decide (∃ i j, sm w ⟨s₁, h1⟩ = some (2 * i + 1) ∧ sm w ⟨s₂, h2⟩ = some (2 * j + 1) ∧ E i j)
      else false else false
    dAtom := fun aIdx w => decide (∃ (a : Atom rs.numRels rs.arity) (ha : a ∈ D), w = wD a ha ∧ aIdx = aIdxD a ha)
    fire := fun fIdx w => decide (∃ i : ℕ, w = wF i ∧ fIdx = fIdxF i)
  }
  have hkeep_append : ∀ s (hs : s < k) (w : List Bool) (b : Bool),
      M.keep s (w ++ [b]) = decide (sm w ⟨s, hs⟩ = sm (w ++ [b]) ⟨s, hs⟩ ∧ (sm (w ++ [b]) ⟨s, hs⟩).isSome) := by
    intro s hs w b
    simp [M, hs, List.reverse_append]
  -- Fundamental birth characterization: M.birthOf s u w ↔ ∃ x, sm w s = some x ∧ u = emb (first bag of x)
  have hbirth_iff : ∀ s (hs : s < k) (u w : List Bool),
      M.birthOf s u w ↔ ∃ x, sm w ⟨s, hs⟩ = some x ∧
        ∃ (hex : ∃ t, x ∈ B t), u = emb (Nat.find hex) := by
    intro s hs u w
    constructor
    · rintro ⟨⟨hpres, hkeep_u⟩, hpref, hmid⟩
      simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpres
      obtain ⟨x, hx_u⟩ := hpres
      have hsm_all : ∀ z, u <+: z → z <+: w → sm z ⟨s, hs⟩ = some x := by
        intro z h1 h2
        obtain ⟨suf, rfl⟩ := h1
        induction suf using List.reverseRecOn with
        | nil => simpa using hx_u
        | append_singleton suf' b ih =>
          rw [← List.append_assoc] at h2 ⊢
          have hprev := ih (List.prefix_append _ _ |>.trans h2)
          have hne : u ≠ u ++ suf' ++ [b] := by
            intro heq; have := congrArg List.length heq; simp at this
          have hkz := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne h2
          rw [hkeep_append s hs] at hkz
          have heq := (of_decide_eq_true hkz).1
          rw [← heq, hprev]
      have hx_w : sm w ⟨s, hs⟩ = some x := hsm_all w hpref (List.prefix_refl w)
      have hxb_u : x ∈ bag u := (hsm_mem u x).mp ⟨⟨s, hs⟩, hx_u⟩
      have hex : ∃ t, x ∈ B t := hbag_in_B u x hxb_u
      refine ⟨x, hx_w, hex, ?_⟩
      obtain ⟨hpref0, hmid0⟩ := hconn x hex u hxb_u
      by_contra hne
      cases u using List.reverseRecOn with
      | nil =>
        have hlen := hpref0.length_le
        have hnil : emb (Nat.find hex) = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        exact hne hnil.symm
      | append_singleton v b =>
        rcases prefix_append_cases hpref0 with hv | heq
        · have hxv : x ∈ bag v := hmid0 v hv (List.prefix_append v [b])
          obtain ⟨s', hs'⟩ := (hsm_mem v x).mpr hxv
          have hs'_u : sm (v ++ [b]) s' = some x := hsm_keep v b s' x hs' hxb_u
          have hseq : s' = ⟨s, hs⟩ := hsm_inj (v ++ [b]) s' ⟨s, hs⟩ x hs'_u hx_u
          rw [hseq] at hs'
          have hkt : M.keep s (v ++ [b]) = true := by
            rw [hkeep_append s hs]
            exact decide_eq_true ⟨hs'.trans hx_u.symm, by simp [hx_u]⟩
          rw [hkt] at hkeep_u
          exact absurd hkeep_u (by decide)
        · exact hne heq.symm
    · rintro ⟨x, hxw, hex, rfl⟩
      have hxb_w : x ∈ bag w := (hsm_mem w x).mp ⟨⟨s, hs⟩, hxw⟩
      obtain ⟨hpref, hmid⟩ := hconn x hex w hxb_w
      have hxb_u : x ∈ bag (emb (Nat.find hex)) := hmid _ (List.prefix_refl _) hpref
      obtain ⟨s', hs'_u⟩ := (hsm_mem _ x).mpr hxb_u
      have hsm_all : ∀ z, emb (Nat.find hex) <+: z → z <+: w → sm z s' = some x := by
        intro z h1 h2
        obtain ⟨suf, rfl⟩ := h1
        induction suf using List.reverseRecOn with
        | nil => simpa using hs'_u
        | append_singleton suf' b ih =>
          rw [← List.append_assoc] at h2 ⊢
          have hprev := ih ((List.prefix_append _ _).trans h2)
          have hxz : x ∈ bag (emb (Nat.find hex) ++ suf' ++ [b]) :=
            hmid _ ((List.prefix_append _ _).trans (List.prefix_append _ _)) h2
          exact hsm_keep _ b s' x hprev hxz
      have hsw' : sm w s' = some x := hsm_all w hpref (List.prefix_refl w)
      have hseq : s' = ⟨s, hs⟩ := hsm_inj w s' ⟨s, hs⟩ x hsw' hxw
      subst hseq
      refine ⟨⟨by simp [M, hs, hs'_u], ?_⟩, hpref, fun z hz1 hne hz2 => ?_⟩
      · cases ht0 : Nat.find hex with
        | zero =>
          have : emb 0 = [] := embedTree_zero p hp
          simp [M, hs, this]
        | succ t' =>
          have hemb_eq : emb (t' + 1) =
              emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true ++ [false] :=
            embedTree_succ p hp t'
          rw [hemb_eq, hkeep_append s hs]
          apply decide_eq_false
          rintro ⟨heq, _⟩
          have hxp : x ∈ bag (emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true) := by
            apply (hsm_mem _ x).mp
            refine ⟨⟨s, hs⟩, heq.trans ?_⟩
            rw [← hemb_eq, ← ht0]; exact hs'_u
          rw [hbag_emb] at hxp
          have hlt : p (t' + 1) < Nat.find hex := by rw [ht0]; exact hp (t' + 1) (Nat.succ_pos t')
          exact Nat.find_min hex hlt hxp
      · cases z using List.reverseRecOn with
        | nil =>
          have := List.eq_nil_of_length_eq_zero (by simpa using hz1.length_le)
          exact absurd this hne
        | append_singleton v b =>
          rcases prefix_append_cases hz1 with hv | heq
          · rw [hkeep_append s hs]
            have h1 := hsm_all v hv ((List.prefix_append v [b]).trans hz2)
            have h2 := hsm_all (v ++ [b]) hz1 hz2
            exact decide_eq_true ⟨h1.trans h2.symm, by simp [h2]⟩
          · exact absurd heq hne
  -- Cleaner: birthOf implies sm w s = sm u s
  have hbirth_sm_eq : ∀ s (hs : s < k) u w, M.birthOf s u w → sm w ⟨s, hs⟩ = sm u ⟨s, hs⟩ := by
    intro s hs u w ⟨_, hpref, hmid⟩
    obtain ⟨suf, rfl⟩ := hpref
    induction suf using List.reverseRecOn with
    | nil => simp
    | append_singleton suf' b ih =>
      rw [← List.append_assoc]
      have hprev := ih (fun z h1 h2 h3 => hmid z h1 h2 (h3.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)))
      have hne : u ≠ u ++ suf' ++ [b] := by intro h; have := congrArg List.length h; simp at this
      have hkz := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne (by rw [List.append_assoc])
      rw [hkeep_append s hs] at hkz
      exact (of_decide_eq_true hkz).1.symm.trans hprev
  -- Value birth helper: map any x ∈ ⋃_t B t to its unique birth pair (s, u)
  have hval_birth : ∀ x (hex : ∃ t, x ∈ B t),
      ∃ s < k, let u := emb (Nat.find hex);
        M.born s u ∧ M.kind s u = decide (x % 2 = 1) ∧
        ∀ w, M.birthOf s u w ↔ ∃ hs : s < k, sm w ⟨s, hs⟩ = some x := by
    intro x hex
    let t₀ := Nat.find hex
    let u := emb t₀
    have hxu : x ∈ bag u := (hbag0 t₀).symm ▸ Nat.find_spec hex
    obtain ⟨s, hs⟩ := (hsm_mem u x).mpr hxu
    refine ⟨s.val, s.isLt, ?_, ?_, ?_⟩
    · exact ((hbirth_iff s.val s.isLt u u).mpr ⟨x, hs, hex, rfl⟩).1
    · simp only [M, s.isLt, dite_true, u, t₀] at hs ⊢; simp [hs]
    · intro w
      rw [hbirth_iff s.val s.isLt u w]
      constructor
      · rintro ⟨y, hyw, hey, hueq⟩
        have hyu : M.birthOf s.val u w := (hbirth_iff s.val s.isLt u w).mpr ⟨y, hyw, hey, hueq⟩
        exact ⟨s.isLt, (hbirth_sm_eq s.val s.isLt u w hyu).trans hs⟩
      · rintro ⟨_, hxw⟩
        exact ⟨x, hxw, hex, rfl⟩
  -- Every birth (s, u) with s < k corresponds to a unique x : ℕ
  let valOf : (ℕ × List Bool) → Option ℕ := fun p =>
    if hs : p.1 < k then sm p.2 ⟨p.1, hs⟩ else none
  have hbirth_valOf : ∀ s (hs : s < k) u w x, M.birthOf s u w → sm w ⟨s, hs⟩ = some x → valOf (s, u) = some x := by
    intro s hs u w x hb hxw
    simp only [valOf, hs, dite_true]
    rw [← hbirth_sm_eq s hs u w hb, hxw]
  have hvalOf_inj : ∀ p₁ p₂ x, p₁.1 < k → p₂.1 < k → M.born p₁.1 p₁.2 → M.born p₂.1 p₂.2 →
      valOf p₁ = some x → valOf p₂ = some x → p₁ = p₂ := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ x hs1 hs2 hb1 hb2 h1 h2
    simp only [valOf, hs1, hs2, dite_true] at h1 h2
    have hbo1 : M.birthOf s₁ u₁ u₁ := ⟨hb1, List.prefix_refl _, fun z hz1 hne hz2 => (hne (prefix_antisymm hz1 hz2)).elim⟩
    have hbo2 : M.birthOf s₂ u₂ u₂ := ⟨hb2, List.prefix_refl _, fun z hz1 hne hz2 => (hne (prefix_antisymm hz1 hz2)).elim⟩
    obtain ⟨x₁, hx1, hex1, hu1⟩ := (hbirth_iff s₁ hs1 u₁ u₁).mp hbo1
    obtain ⟨x₂, hx2, hex2, hu2⟩ := (hbirth_iff s₂ hs2 u₂ u₂).mp hbo2
    have hx1' : x₁ = x := Option.some.inj (hx1.symm.trans h1)
    have hx2' : x₂ = x := Option.some.inj (hx2.symm.trans h2)
    subst hx1'; subst hx2'
    have hu_eq : u₁ = u₂ := hu1.trans hu2.symm
    subst hu_eq
    have hs_eq : (⟨s₁, hs1⟩ : Fin k) = ⟨s₂, hs2⟩ := hsm_inj u₁ _ _ _ h1 h2
    exact Prod.ext (congrArg Fin.val hs_eq) rfl
  -- Direct edge correspondence
  have hdirectE_iff : ∀ p₁ p₂, M.directE p₁.1 p₁.2 p₂.1 p₂.2 ↔
      ∃ i j, p₁.1 < k ∧ p₂.1 < k ∧ M.born p₁.1 p₁.2 ∧ M.born p₂.1 p₂.2 ∧
        valOf p₁ = some (2 * i + 1) ∧ valOf p₂ = some (2 * j + 1) ∧ E i j := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩
    constructor
    · rintro ⟨hs1, hs2, w, hb1, hb2, hedge⟩
      simp only [M, hs1, hs2, dite_true, decide_eq_true_eq] at hedge
      obtain ⟨i, j, hi, hj, hij⟩ := hedge
      exact ⟨i, j, hs1, hs2, hb1.1, hb2.1, hbirth_valOf s₁ hs1 u₁ w _ hb1 hi,
        hbirth_valOf s₂ hs2 u₂ w _ hb2 hj, hij⟩
    · rintro ⟨i, j, hs1, hs2, hb1, hb2, hv1, hv2, hij⟩
      obtain ⟨t, hti, htj⟩ := hE_cov i j hij
      let w := emb t
      have hbw : bag w = B t := by simpa [w] using hbag_emb t 0
      obtain ⟨si, hsi⟩ := (hsm_mem w _).mpr (hbw ▸ hti)
      obtain ⟨sj, hsj⟩ := (hsm_mem w _).mpr (hbw ▸ htj)
      have hbo1 : M.birthOf s₁ u₁ u₁ := ⟨hb1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      have hbo2 : M.birthOf s₂ u₂ u₂ := ⟨hb2, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      obtain ⟨_, h1u, hex1, hu1⟩ := (hbirth_iff s₁ hs1 u₁ u₁).mp hbo1
      obtain ⟨_, h2u, hex2, hu2⟩ := (hbirth_iff s₂ hs2 u₂ u₂).mp hbo2
      simp only [valOf, hs1, hs2, dite_true] at hv1 hv2
      have hx1 : _ = 2 * i + 1 := Option.some.inj (h1u.symm.trans hv1)
      have hx2 : _ = 2 * j + 1 := Option.some.inj (h2u.symm.trans hv2)
      have hbi_w : M.birthOf si.val u₁ w := (hbirth_iff si.val si.isLt u₁ w).mpr ⟨2 * i + 1, hsi, ⟨t, hti⟩, by rw [hu1]; congr 1; apply nat_find_congr; simp [hx1]⟩
      have hbj_w : M.birthOf sj.val u₂ w := (hbirth_iff sj.val sj.isLt u₂ w).mpr ⟨2 * j + 1, hsj, ⟨t, htj⟩, by rw [hu2]; congr 1; apply nat_find_congr; simp [hx2]⟩
      have hsi_eq : (si.val, u₁) = (s₁, u₁) := hvalOf_inj (si.val, u₁) (s₁, u₁) (2 * i + 1) si.isLt hs1 hbi_w.1 hb1
        (hbirth_valOf si.val si.isLt u₁ w _ hbi_w hsi) (by simp [valOf, hs1, hv1])
      have hsj_eq : (sj.val, u₂) = (s₂, u₂) := hvalOf_inj (sj.val, u₂) (s₂, u₂) (2 * j + 1) sj.isLt hs2 hbj_w.1 hb2
        (hbirth_valOf sj.val sj.isLt u₂ w _ hbj_w hsj) (by simp [valOf, hs2, hv2])
      have hsi_v : si.val = s₁ := congrArg Prod.fst hsi_eq
      have hsj_v : sj.val = s₂ := congrArg Prod.fst hsj_eq
      refine ⟨hs1, hs2, w, hsi_v ▸ hbi_w, hsj_v ▸ hbj_w, ?_⟩
      simp only [M, hs1, hs2, dite_true, decide_eq_true_eq]
      refine ⟨i, j, ?_, ?_, hij⟩
      · have : (⟨s₁, hs1⟩ : Fin k) = si := Fin.ext hsi_v.symm
        rw [this]; exact hsi
      · have : (⟨s₂, hs2⟩ : Fin k) = sj := Fin.ext hsj_v.symm
        rw [this]; exact hsj
  -- Event birth map evBirth : ℕ → ℕ × List Bool
  have hev_ex : ∀ i : ℕ, ∃ t, 2 * i + 1 ∈ B t := fun i => ⟨(hF_cov i).choose, (hF_cov i).choose_spec.1⟩
  let evBirth : ℕ → ℕ × List Bool := fun i =>
    ((hval_birth (2 * i + 1) (hev_ex i)).choose, emb (Nat.find (hev_ex i)))
  have hevBirth_spec : ∀ i, (evBirth i).1 < k ∧ M.born (evBirth i).1 (evBirth i).2 ∧
      M.kind (evBirth i).1 (evBirth i).2 = true ∧ valOf (evBirth i) = some (2 * i + 1) := by
    intro i
    have hs := (hval_birth (2 * i + 1) (hev_ex i)).choose_spec
    refine ⟨hs.1, hs.2.1, by dsimp only [evBirth]; rw [hs.2.2.1]; simp, ?_⟩
    have hbo := (hs.2.2.2 (evBirth i).2).mp ⟨hs.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
    obtain ⟨hlt, hsm⟩ := hbo
    simp only [valOf, evBirth, hlt, dite_true]
    exact hsm
  have hevBirth_inj : Function.Injective evBirth := by
    intro i j hij
    have h1 := (hevBirth_spec i).2.2.2
    have h2 := (hevBirth_spec j).2.2.2
    rw [hij] at h1
    have := Option.some.inj (h1.symm.trans h2)
    omega
  -- TransGen / ReflTransGen correspondence
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have htrans_iff : ∀ i j, Relation.TransGen Erel (evBirth i) (evBirth j) ↔ Relation.TransGen E i j := by
    intro i j
    constructor
    · intro ht
      have hgen : ∀ p₁ p₂, Relation.TransGen Erel p₁ p₂ →
          ∀ i₁ i₂, p₁ = evBirth i₁ → p₂ = evBirth i₂ → Relation.TransGen E i₁ i₂ := by
        intro p₁ p₂ htr
        induction htr with
        | single hstep =>
          intro i₁ i₂ rfl rfl
          obtain ⟨a, b, _, _, _, _, ha, hb, hab⟩ := (hdirectE_iff _ _).mp hstep
          have h1 := Option.some.inj (ha.symm.trans (hevBirth_spec i₁).2.2.2)
          have h2 := Option.some.inj (hb.symm.trans (hevBirth_spec i₂).2.2.2)
          have hae : a = i₁ := by omega
          have hbe : b = i₂ := by omega
          subst hae; subst hbe
          exact Relation.TransGen.single hab
        | @tail b c h1 h2 ih =>
          intro i₁ i₂ hp1 hc
          obtain ⟨a, d, hs_b, hs_c, hb_b, hb_c, hv_b, hv_c, had⟩ := (hdirectE_iff b c).mp h2
          have hb_eq : b = evBirth a := hvalOf_inj b (evBirth a) (2 * a + 1) hs_b (hevBirth_spec a).1
            hb_b (hevBirth_spec a).2.1 hv_b (hevBirth_spec a).2.2.2
          have hc_eq : d = i₂ := by
            rw [hc] at hv_c
            have := Option.some.inj (hv_c.symm.trans (hevBirth_spec i₂).2.2.2)
            omega
          subst hc_eq
          exact (ih i₁ a hp1 hb_eq).tail had
      exact hgen _ _ ht i j rfl rfl
    · intro ht
      induction ht with
      | single h =>
        exact Relation.TransGen.single ((hdirectE_iff _ _).mpr
          ⟨_, _, (hevBirth_spec _).1, (hevBirth_spec _).1, (hevBirth_spec _).2.1, (hevBirth_spec _).2.1,
            (hevBirth_spec _).2.2.2, (hevBirth_spec _).2.2.2, h⟩)
      | tail _ h ih =>
        exact ih.tail ((hdirectE_iff _ _).mpr
          ⟨_, _, (hevBirth_spec _).1, (hevBirth_spec _).1, (hevBirth_spec _).2.1, (hevBirth_spec _).2.1,
            (hevBirth_spec _).2.2.2, (hevBirth_spec _).2.2.2, h⟩)
  have hreflTrans_iff : ∀ i j, Relation.ReflTransGen Erel (evBirth i) (evBirth j) ↔ Relation.ReflTransGen E i j := by
    intro i j
    rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
      htrans_iff, hevBirth_inj.eq_iff]
  -- Helper: any event birth (s, u) equals evBirth i for a unique i
  have hev_surj : ∀ s < k, ∀ u, M.born s u → M.kind s u = true → ∃ i, (s, u) = evBirth i := by
    intro s hs u hb hk
    have hpr := hb.1
    simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpr
    obtain ⟨x, hx⟩ := hpr
    simp only [M, hs, dite_true, hx, decide_eq_true_eq] at hk
    refine ⟨x / 2, ?_⟩
    have hxodd : x = 2 * (x / 2) + 1 := by omega
    rw [hxodd] at hx
    exact hvalOf_inj (s, u) (evBirth (x / 2)) (2 * (x / 2) + 1) hs (hevBirth_spec _).1
      hb (hevBirth_spec _).2.1 (by simp [valOf, hs, hx]) (hevBirth_spec _).2.2.2
  -- Helper: value birth correspondence
  have hval_surj : ∀ s < k, ∀ u, M.born s u → M.kind s u = false → ∃ v, valOf (s, u) = some (2 * v) := by
    intro s hs u hb hk
    have hpr := hb.1
    simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpr
    obtain ⟨x, hx⟩ := hpr
    simp only [M, hs, dite_true, hx, decide_eq_false_iff_not] at hk
    exact ⟨x / 2, by simp [valOf, hs, hx]; omega⟩
  -- Helper: inD rel vals ↔ ∃ a ∈ D, a.rel.val = rel ∧ args match valOf
  have hinD_iff : ∀ (rel : ℕ) (vals : List (ℕ × List Bool)),
      (∀ p ∈ vals, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false) →
      ((∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
       ∃ a ∈ D, a.rel.val = rel ∧ ∃ har : rs.arity a.rel = vals.length,
        ∀ j (hj : j < vals.length), valOf (vals.getD j (0, [])) = some (2 * a.args ⟨j, har.symm ▸ hj⟩)) := by
    intro rel vals hvals
    constructor
    · rintro ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩
      simp only [M, decide_eq_true_eq] at hda
      obtain ⟨a, ha, rfl, rfl⟩ := hda
      have hsp := (hD_ex a ha).choose_spec.choose_spec
      dsimp only [aIdxD, wD] at hrel hlen hargs
      refine ⟨a, ha, hsp.2.1.symm.trans hrel, hsp.2.2.1.symm.trans hlen, fun j hj => ?_⟩
      have hj' : j < rs.arity a.rel := (hsp.2.2.1.symm.trans hlen).symm ▸ hj
      obtain ⟨hsj, hsmj⟩ := hsp.2.2.2 j hj'
      obtain ⟨hslot_eq, hbo⟩ := hargs j hj
      have hlt_v : (vals.getD j (0, [])).1 < k := (hvals _ (getD_mem_of_lt vals hj (0, []))).1
      exact hbirth_valOf _ hlt_v _ _ _ hbo (by convert hsmj using 2; exact Fin.ext hslot_eq.symm)
    · rintro ⟨a, ha, hrel, har, hargs⟩
      have hsp := (hD_ex a ha).choose_spec.choose_spec
      refine ⟨wD a ha, aIdxD a ha, hsp.1, by simp only [M, decide_eq_true_eq]; exact ⟨a, ha, rfl, rfl⟩, hsp.2.1.trans hrel, hsp.2.2.1.trans har, fun j hj => ?_⟩
      have hj' : j < rs.arity a.rel := har.symm ▸ hj
      obtain ⟨hsj, hsmj⟩ := hsp.2.2.2 j hj'
      have hvj := hargs j hj
      have hvm := hvals _ (getD_mem_of_lt vals hj (0, []))
      have hbo_a : M.birthOf ((atoms.getD (aIdxD a ha) (0, [])).2.getD j 0)
          (emb (Nat.find (hbag_in_B (wD a ha) (2 * a.args ⟨j, hj'⟩) ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩))))
          (wD a ha) :=
        (hbirth_iff _ hsj _ _).mpr ⟨_, hsmj, _, rfl⟩
      have hp_eq := hvalOf_inj (_, _) (vals.getD j (0, [])) (2 * a.args ⟨j, hj'⟩) hsj hvm.1
        hbo_a.1 hvm.2.1 (hbirth_valOf _ hsj _ _ _ hbo_a hsmj) hvj
      have hs_eq : (atoms.getD (aIdxD a ha) (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 := congrArg Prod.fst hp_eq
      have hu_eq : emb (Nat.find _) = (vals.getD j (0, [])).2 := congrArg Prod.snd hp_eq
      exact ⟨hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_a⟩
  -- Helper: inF (evBirth i) rel vals ↔ ∃ a ∈ F i, a.rel.val = rel ∧ args match valOf
  have hinF_iff : ∀ (i : ℕ) (rel : ℕ) (vals : List (ℕ × List Bool)),
      (∀ p ∈ vals, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false) →
      ((∃ w, M.birthOf (evBirth i).1 (evBirth i).2 w ∧ ∃ fIdx < firings.length,
        M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = (evBirth i).1 ∧
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length,
            let x := b.2.getD j 0
            let pos := idxOfNat hv x
            f.2.2.getD pos 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
       ∃ a ∈ F i, a.rel.val = rel ∧ ∃ har : rs.arity a.rel = vals.length,
        ∀ j (hj : j < vals.length), valOf (vals.getD j (0, [])) = some (2 * a.args ⟨j, har.symm ▸ hj⟩)) := by
    intro i rel vals hvals
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    let r0 := rs.rules.getD (rIdxF i) ⟨[], []⟩
    have hr0_eq : r0 = rs.rules[rIdxF i]'hsp.1 := getD_of_lt rs.rules hsp.1 ⟨[], []⟩
    let h0 := hFunF i
    have hraw_r : raw.2.getD (rIdxF i) ([], []) = toRawRule r0 := hr0_eq ▸ toRaw_rules_getD rs hsp.1
    constructor
    · rintro ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_mem, hbrel, hblen, hbargs⟩
      simp only [M, decide_eq_true_eq] at hmf
      obtain ⟨i', rfl, rfl⟩ := hmf
      have hsp' := (hF_ex i').choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨hs1', hsm1'⟩ := hsp'.2.2.2.2.2.2.2.2.1
      have hvi' := hbirth_valOf (evBirth i).1 (hevBirth_spec i).1 (evBirth i).2 (wF i') (2 * i' + 1) hbo_ev
        (by convert hsm1' using 2; exact Fin.ext hf1.symm)
      have hii' : i = i' := by
        have := Option.some.inj ((hevBirth_spec i).2.2.2.symm.trans hvi')
        omega
      subst hii'
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r] at hb_mem
      simp only [toRawRule, List.mem_map] at hb_mem
      obtain ⟨b0, hb0_mem, rfl⟩ := hb_mem
      refine ⟨applyAtom h0 b0, by rw [hsp.2.2.2.1]; exact ⟨b0, hb0_mem, rfl⟩, hbrel, by simpa [toRawAtom, applyAtom] using hblen, fun j hj => ?_⟩
      have hj' : j < rs.arity b0.rel := by simp only [toRawAtom, List.length_ofFn] at hblen; omega
      have harg_eq : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj'⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
      have hxm : b0.args ⟨j, hj'⟩ ∈ rHeadVars (toRawRule r0) :=
        (mem_rHeadVars_toRaw r0 _).mpr ⟨b0, hb0_mem, ⟨⟨j, hj'⟩, rfl⟩⟩
      have hpos_lt : idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩) < (rHeadVars (toRawRule r0)).length :=
        idxOfNat_lt hxm
      obtain ⟨hs_pos, hsm_pos⟩ := hsp.2.2.2.2.2.2.2.2.2.2 _ hpos_lt
      rw [getD_idxOfNat hxm] at hsm_pos
      obtain ⟨hslot_eq, hbo_j⟩ := hbargs j hj
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r, harg_eq] at hslot_eq
      have hlt_v : (vals.getD j (0, [])).1 < k := (hvals _ (getD_mem_of_lt vals hj (0, []))).1
      have hval := hbirth_valOf _ hlt_v _ _ _ hbo_j (by convert hsm_pos using 2; exact Fin.ext hslot_eq.symm)
      exact hval
    · rintro ⟨a, ha_F, harel, har, hargs⟩
      rw [hsp.2.2.2.1] at ha_F
      obtain ⟨b0, hb0_mem, rfl⟩ := ha_F
      obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
      have hbo_ev : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
        (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
      have hs1_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = (evBirth i).1 := by
        have := hvalOf_inj (_, (evBirth i).2) (evBirth i) (2 * i + 1) hs1 (hevBirth_spec i).1
          hbo_ev.1 (hevBirth_spec i).2.1 (hbirth_valOf _ hs1 _ _ _ hbo_ev hsm1) (hevBirth_spec i).2.2.2
        exact congrArg Prod.fst this
      refine ⟨wF i, hs1_eq ▸ hbo_ev, fIdxF i, hsp.2.2.2.2.2.2.1, by simp only [M, decide_eq_true_eq]; exact ⟨i, rfl, rfl⟩, hs1_eq, ?_⟩
      dsimp only
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r]
      refine ⟨toRawAtom b0, List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩, harel, by simpa [toRawAtom, applyAtom] using har, fun j hj => ?_⟩
      have hj' : j < rs.arity b0.rel := by simp only [applyAtom] at har; omega
      have harg_eq : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj'⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
      rw [harg_eq]
      have hxm : b0.args ⟨j, hj'⟩ ∈ rHeadVars (toRawRule r0) :=
        (mem_rHeadVars_toRaw r0 _).mpr ⟨b0, hb0_mem, ⟨⟨j, hj'⟩, rfl⟩⟩
      have hpos_lt := idxOfNat_lt hxm
      obtain ⟨hs_pos, hsm_pos⟩ := hsp.2.2.2.2.2.2.2.2.2.2 _ hpos_lt
      rw [getD_idxOfNat hxm] at hsm_pos
      have hvj := hargs j hj
      have hvm := hvals _ (getD_mem_of_lt vals hj (0, []))
      have hbo_a : M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩)) 0)
          (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hs_pos⟩, hsm_pos⟩)))) (wF i) :=
        (hbirth_iff _ hs_pos _ _).mpr ⟨_, hsm_pos, _, rfl⟩
      have hp_eq := hvalOf_inj (_, _) (vals.getD j (0, [])) (2 * h0 (b0.args ⟨j, hj'⟩)) hs_pos hvm.1
        hbo_a.1 hvm.2.1 (hbirth_valOf _ hs_pos _ _ _ hbo_a hsm_pos) hvj
      have hs_eq : (firings.getD (fIdxF i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩)) 0 =
          (vals.getD j (0, [])).1 := congrArg Prod.fst hp_eq
      have hu_eq : emb (Nat.find _) = (vals.getD j (0, [])).2 := congrArg Prod.snd hp_eq
      exact ⟨hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_a⟩
  -- Now verify M.Valid!
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- keep s [] = false
    intro s hs; simp [M, hs]
  · -- keep s w = true → pres s w = true
    intro s hs w hk
    cases w using List.reverseRecOn with
    | nil => simp [M, hs] at hk
    | append_singleton v b =>
      rw [hkeep_append s hs] at hk
      simp [M, hs, (of_decide_eq_true hk).2]
  · -- keep s (w ++ [b]) = true → pres s w = true ∧ kind s w = kind s (w ++ [b])
    intro s hs w b hk
    rw [hkeep_append s hs] at hk
    obtain ⟨heq, hsome⟩ := of_decide_eq_true hk
    refine ⟨by simp [M, hs, heq, hsome], by simp [M, hs, heq]⟩
  · -- dAtom well-typed
    intro aIdx haIdx w hd s hs_mem
    simp only [M, decide_eq_true_eq] at hd
    obtain ⟨a, ha, rfl, rfl⟩ := hd
    have hsp := (hD_ex a ha).choose_spec.choose_spec
    dsimp only [aIdxD, wD] at hs_mem ⊢
    obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_mem 0
    have hj' : j < rs.arity a.rel := by rw [← hsp.2.2.1]; exact hj
    obtain ⟨hslt, hsmj⟩ := hsp.2.2.2 j hj'
    have hfe : (⟨s, hgj ▸ hslt⟩ : Fin k) = ⟨_, hslt⟩ := Fin.ext hgj.symm
    have hsm_s : sm (hD_ex a ha).choose ⟨s, hgj ▸ hslt⟩ = some (2 * a.args ⟨j, hj'⟩) := by rw [hfe]; exact hsmj
    refine ⟨by simp only [M, hgj ▸ hslt, dite_true, hsm_s, Option.isSome_some],
      by simp only [M, hgj ▸ hslt, dite_true, hsm_s, decide_eq_false_iff_not]; omega⟩
  · -- edge well-typed
    intro s₁ hs1 s₂ hs2 w he
    simp only [M, hs1, hs2, dite_true, decide_eq_true_eq] at he
    obtain ⟨i, j, hi, hj, _⟩ := he
    refine ⟨by simp [M, hs1, hi], by simp [M, hs1, hi], by simp [M, hs2, hj], by simp [M, hs2, hj]⟩
  · -- fire well-typed
    intro fIdx hfIdx w hf
    simp only [M, decide_eq_true_eq] at hf
    obtain ⟨i, rfl, rfl⟩ := hf
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    dsimp only [rIdxF, hFunF, wF, fIdxF] at ⊢
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    dsimp only [firings, raw] at hs1 hsm1
    refine ⟨by simp only [M, hs1, dite_true, hsm1, Option.isSome_some],
      by simp only [M, hs1, dite_true, hsm1, decide_eq_true_eq]; omega, fun s hs_mem => ?_⟩
    obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_mem 0
    have hj' : j < (rHeadVars (toRawRule (rs.rules.getD (hF_ex i).choose ⟨[], []⟩))).length := by
      rw [← hsp.2.2.2.2.2.2.2.2.2.1]; exact hj
    obtain ⟨hslt, hsmj⟩ := hsp.2.2.2.2.2.2.2.2.2.2 j hj'
    have hfe : (⟨s, hgj ▸ hslt⟩ : Fin k) = ⟨_, hslt⟩ := Fin.ext hgj.symm
    have hsm_s : sm (hF_ex i).choose_spec.choose_spec.choose ⟨s, hgj ▸ hslt⟩ =
        some (2 * (hF_ex i).choose_spec.choose ((rHeadVars (toRawRule (rs.rules.getD (hF_ex i).choose ⟨[], []⟩))).getD j 0)) := by
      rw [hfe]; exact hsmj
    exact ⟨by simp only [M, hgj ▸ hslt, dite_true, hsm_s, Option.isSome_some],
      by simp only [M, hgj ▸ hslt, dite_true, hsm_s, decide_eq_false_iff_not]; omega⟩
  · -- D finite
    intro aIdx _
    refine (D.finite_toSet.image (fun a => if ha : a ∈ D then wD a ha else [])).subset ?_
    intro w hw
    simp only [Set.mem_setOf_eq, M, decide_eq_true_eq] at hw
    obtain ⟨a, ha, rfl, _⟩ := hw
    exact ⟨a, ha, by simp [ha]⟩
  · -- Infinitely many events (pigeonhole over Fin k)
    by_contra hno
    push_neg at hno
    have hfin_all : (⋃ s : Fin k, {u | M.born s.val u ∧ M.kind s.val u = true}).Finite :=
      Set.finite_iUnion fun s => hno s.val s.isLt
    have hfin_ev : (Set.range evBirth).Finite := by
      refine ((Set.finite_Iio k).prod hfin_all).subset ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨(hevBirth_spec i).1, Set.mem_iUnion.mpr ⟨⟨(evBirth i).1, (hevBirth_spec i).1⟩,
        (hevBirth_spec i).2.1, (hevBirth_spec i).2.2.1⟩⟩
    exact Set.infinite_range_of_injective hevBirth_inj hfin_ev
  · -- Unique firing per event
    intro s hs u hb hk
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    have hbo_i : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
      (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
    have hs_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = s := by
      have hp_eq := hvalOf_inj (_, (evBirth i).2) (s, u) (2 * i + 1) hs1 hs hbo_i.1 hb
        (hbirth_valOf _ hs1 _ _ _ hbo_i hsm1) (by rw [hi_eq]; exact (hevBirth_spec i).2.2.2)
      exact congrArg Prod.fst hp_eq
    have hu_eq : (evBirth i).2 = u := congrArg Prod.snd hi_eq.symm
    refine ⟨⟨wF i, fIdxF i, hsp.2.2.2.2.2.2.1, hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_i,
      by simp only [M, decide_eq_true_eq]; exact ⟨i, rfl, rfl⟩⟩, ?_⟩
    intro w₁ w₂ f₁ hf1 f₂ hf2 hfe1 hfe2 hbo1 hbo2 hmf1 hmf2
    simp only [M, decide_eq_true_eq] at hmf1 hmf2
    obtain ⟨i₁, rfl, rfl⟩ := hmf1
    obtain ⟨i₂, rfl, rfl⟩ := hmf2
    have hsp1 := (hF_ex i₁).choose_spec.choose_spec.choose_spec.choose_spec
    have hsp2 := (hF_ex i₂).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hs1', hsm1'⟩ := hsp1.2.2.2.2.2.2.2.2.1
    obtain ⟨hs2', hsm2'⟩ := hsp2.2.2.2.2.2.2.2.2.1
    have hv1 := hbirth_valOf s hs u (wF i₁) (2 * i₁ + 1) hbo1 (by convert hsm1' using 2; exact Fin.ext hfe1.symm)
    have hv2 := hbirth_valOf s hs u (wF i₂) (2 * i₂ + 1) hbo2 (by convert hsm2' using 2; exact Fin.ext hfe2.symm)
    have hi12 : i₁ = i₂ := by
      have := Option.some.inj (hv1.symm.trans hv2)
      omega
    subst hi12
    exact ⟨rfl, rfl⟩
  · -- Acyclicity of Erel
    intro s hs u hb hk hcyc
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    rw [hi_eq, htrans_iff] at hcyc
    exact hdag i hcyc
  · -- Finite past of Erel
    intro s hs u hb hk s' hs'
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    refine ((hfin i).image (fun j => (evBirth j).2)).subset ?_
    intro v ⟨hbv, hkv, htr⟩
    obtain ⟨j, hj_eq⟩ := hev_surj s' hs' v hbv hkv
    rw [hi_eq, hj_eq, htrans_iff] at htr
    exact ⟨j, htr, congrArg Prod.snd hj_eq.symm⟩
  · -- Firing condition
    intro fIdx hfIdx w hmf
    simp only [M, decide_eq_true_eq] at hmf
    obtain ⟨i, rfl, rfl⟩ := hmf
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    let r0 := rs.rules.getD (rIdxF i) ⟨[], []⟩
    have hr0_eq : r0 = rs.rules[rIdxF i]'hsp.1 := getD_of_lt rs.rules hsp.1 ⟨[], []⟩
    let h0 := hFunF i
    have hraw_r : raw.2.getD (rIdxF i) ([], []) = toRawRule r0 := hr0_eq ▸ toRaw_rules_getD rs hsp.1
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    have hbo_ev : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
      (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
    have hs1_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = (evBirth i).1 := by
      have := hvalOf_inj (_, (evBirth i).2) (evBirth i) (2 * i + 1) hs1 (hevBirth_spec i).1
        hbo_ev.1 (hevBirth_spec i).2.1 (hbirth_valOf _ hs1 _ _ _ hbo_ev hsm1) (hevBirth_spec i).2.2.2
      exact congrArg Prod.fst this
    have hev_pair : ((firings.getD (fIdxF i) (0, 0, [])).1, (evBirth i).2) = evBirth i :=
      Prod.ext hs1_eq rfl
    -- Construct hBirths for head vars
    let hv := rHeadVars (toRawRule r0)
    have hval_in_B : ∀ v, (∃ a ∈ (D : Set _) ∪ {a | ∃ j, a ∈ F j}, v ∈ atomVars a) → ∃ t, 2 * v ∈ B t := by
      rintro v ⟨a, ha | ⟨j, hj⟩, hva⟩
      · obtain ⟨t, ht⟩ := hD_cov a ha; exact ⟨t, ht v hva⟩
      · obtain ⟨t, _, ht⟩ := hF_cov j; exact ⟨t, ht a hj v hva⟩
    let hBirths : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin hv.length =>
        let hsj := (hsp.2.2.2.2.2.2.2.2.2.2 j.val j.isLt).choose
        let hsmj := (hsp.2.2.2.2.2.2.2.2.2.2 j.val j.isLt).choose_spec
        ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j.val 0,
          emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩)))))
    have hhBirths_spec : ∀ j (hj : j < hv.length),
        (hBirths.getD j (0, [])).1 = (firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0 ∧
        M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 (wF i) ∧
        (hBirths.getD j (0, [])).1 < k ∧
        M.born (hBirths.getD j (0, [])).1 (hBirths.getD j (0, [])).2 ∧
        M.kind (hBirths.getD j (0, [])).1 (hBirths.getD j (0, [])).2 = false ∧
        valOf (hBirths.getD j (0, [])) = some (2 * h0 (hv.getD j 0)) := by
      intro j hj
      have hgj : hBirths.getD j (0, []) =
          ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0,
            emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose⟩,
              (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose_spec⟩)))) := by
        simp [hBirths, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      have hsj := (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose
      have hsmj := (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose_spec
      have hbo : M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0)
          (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩)))) (wF i) :=
        (hbirth_iff _ hsj _ _).mpr ⟨_, hsmj, _, rfl⟩
      have hvo := hbirth_valOf _ hsj _ _ _ hbo hsmj
      refine ⟨rfl, hbo, hsj, hbo.1, ?_, hvo⟩
      have hsj' : (firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0 < k := hsj
      have hvo' : sm (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩))))
          ⟨(firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0, hsj'⟩ = some (2 * h0 (hv.getD j 0)) := by
        dsimp only [valOf] at hvo
        rw [dif_pos hsj] at hvo
        exact hvo
      dsimp only [M]
      rw [dif_pos hsj', hvo']
      simp
    dsimp only
    rw [hsp.2.2.2.2.2.2.2.1, hraw_r]
    refine ⟨(evBirth i).2, hbo_ev, hBirths, by simp [hBirths, hv],
      fun j hj => ⟨(hhBirths_spec j hj).1, (hhBirths_spec j hj).2.1⟩, ?_, ?_, ?_⟩
    · -- Body matched in L
      let bov := rBodyOnlyVars (toRawRule r0)
      have hbov_ex : ∀ j : Fin bov.length, ∃ t, 2 * h0 (bov.getD j.val 0) ∈ B t := by
        intro j
        have hxm : bov.getD j.val 0 ∈ bodyVars r0 := ((mem_rBodyOnlyVars_toRaw r0 _).mp (getD_mem_of_lt bov j.isLt 0)).1
        obtain ⟨a, ha, hxa⟩ := hxm
        have haL := hsp.2.1 a ha
        apply hval_in_B
        refine ⟨applyAtom h0 a, ?_, ?_⟩
        · rcases haL with h1 | ⟨j', _, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j', h2⟩
        · obtain ⟨idx, hidx⟩ := hxa; exact ⟨idx, by simp [applyAtom, hidx]⟩
      let bOnly : List (ℕ × List Bool) :=
        List.ofFn (fun j : Fin bov.length =>
          ((hval_birth (2 * h0 (bov.getD j.val 0)) (hbov_ex j)).choose, emb (Nat.find (hbov_ex j))))
      have hbOnly_spec : ∀ j (hj : j < bov.length),
          (bOnly.getD j (0, [])).1 < k ∧
          M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false ∧
          valOf (bOnly.getD j (0, [])) = some (2 * h0 (bov.getD j 0)) := by
        intro j hj
        have hgj : bOnly.getD j (0, []) =
            ((hval_birth (2 * h0 (bov.getD j 0)) (hbov_ex ⟨j, hj⟩)).choose, emb (Nat.find (hbov_ex ⟨j, hj⟩))) := by
          simp [bOnly, List.getD_eq_getElem?_getD, hj]
        rw [hgj]
        have hvb := (hval_birth (2 * h0 (bov.getD j 0)) (hbov_ex ⟨j, hj⟩)).choose_spec
        have hbo := (hvb.2.2.2 _).mp ⟨hvb.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
        obtain ⟨hlt, hsm⟩ := hbo
        refine ⟨hvb.1, hvb.2.1, by simpa using hvb.2.2.1, by simp only [valOf, hlt, dite_true]; exact hsm⟩
      refine ⟨bOnly, by simp [bOnly, bov], fun j hj => by
        have h := hbOnly_spec j (by simpa [bOnly] using hj)
        exact ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
      intro a ha_raw
      simp only [toRawRule, List.mem_map] at ha_raw
      obtain ⟨a0, ha0_mem, rfl⟩ := ha_raw
      have hvals_ok : ∀ p ∈ (toRawAtom a0).2.map (fun x =>
          if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])),
          p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
        intro p hp_m
        obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, (mem_toRawAtom_args a0 x).mp hx_m⟩
        by_cases hbo : memNat bov x = true
        · simp only [hbo, ite_true]
          have hxm := (memNat_eq_true bov x).mp hbo
          have h := hbOnly_spec _ (idxOfNat_lt hxm)
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · simp only [hbo, Bool.false_eq_true, ite_false]
          have hxh : x ∈ hv := by
            by_contra hn
            exact hbo ((memNat_eq_true bov x).mpr ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hn ((mem_rHeadVars_toRaw r0 x).mpr hh)⟩))
          have h := hhBirths_spec _ (idxOfNat_lt hxh)
          exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      have heval_val : ∀ j (hj : j < ((toRawAtom a0).2.map (fun x =>
          if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).length),
          valOf (((toRawAtom a0).2.map (fun x =>
            if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).getD j (0, [])) =
          some (2 * (applyAtom h0 a0).args ⟨j, by simpa [toRawAtom, applyAtom] using hj⟩) := by
        intro j hj
        have hj' : j < (toRawAtom a0).2.length := by simpa using hj
        rw [getD_map _ _ j 0 (0, []) hj']
        have hj_ar : j < rs.arity a0.rel := by simpa [toRawAtom] using hj'
        have harg : (toRawAtom a0).2.getD j 0 = a0.args ⟨j, hj_ar⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
        rw [harg]
        set x := a0.args ⟨j, hj_ar⟩
        dsimp only [applyAtom]
        change valOf (if memNat bov x = true then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h0 x)
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, ⟨j, hj_ar⟩, rfl⟩
        by_cases hbo : memNat bov x = true
        · simp only [hbo, ite_true]
          have hxm := (memNat_eq_true bov x).mp hbo
          have h := (hbOnly_spec _ (idxOfNat_lt hxm)).2.2.2
          rwa [getD_idxOfNat hxm] at h
        · simp only [hbo, Bool.false_eq_true, ite_false]
          have hxh : x ∈ hv := by
            by_contra hn
            exact hbo ((memNat_eq_true bov x).mpr ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hn ((mem_rHeadVars_toRaw r0 x).mpr hh)⟩))
          have h := (hhBirths_spec _ (idxOfNat_lt hxh)).2.2.2.2.2
          rwa [getD_idxOfNat hxh] at h
      rcases hsp.2.1 a0 ha0_mem with hD_m | ⟨j, htr_j, hFj_m⟩
      · left
        exact (hinD_iff _ _ hvals_ok).mpr ⟨applyAtom h0 a0, hD_m, rfl, by simp [toRawAtom, applyAtom], heval_val⟩
      · right
        refine ⟨(evBirth j).1, (hevBirth_spec j).1, (evBirth j).2, (hevBirth_spec j).2.1, (hevBirth_spec j).2.2.1, ?_, ?_⟩
        · rw [Prod.eta, hev_pair, htrans_iff]; exact htr_j
        · exact (hinF_iff j _ _ hvals_ok).mpr ⟨applyAtom h0 a0, hFj_m, rfl, by simp [toRawAtom, applyAtom], heval_val⟩
    · -- Head NOT satisfied in U
      rintro ⟨exVals, hex_len, hex_ok, hhead_sat⟩
      let evars := rExistVars (toRawRule r0)
      -- Construct h' : ℕ → ℕ agreeing with h0 on bodyVars r0 and mapping exist vars to exVals
      let h' : ℕ → ℕ := fun x =>
        if memNat evars x then
          match valOf (exVals.getD (idxOfNat evars x) (0, [])) with
          | some n => n / 2
          | none => 0
        else h0 x
      apply hsp.2.2.1
      refine ⟨h', fun x hx => ?_, fun b0 hb0_mem => ?_⟩
      · have hne : memNat evars x = false := (memNat_eq_false evars x).mpr (fun hm => ((mem_rExistVars_toRaw r0 x).mp hm).2 hx)
        simp only [h', hne, Bool.false_eq_true, ite_false]; rfl
      · have hb_raw := hhead_sat (toRawAtom b0) (List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩)
        have hvals_ok : ∀ p ∈ (toRawAtom b0).2.map (fun x =>
            if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])),
            p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
          intro p hp_m
          obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
          by_cases he : memNat evars x = true
          · simp only [he, ite_true]
            exact hex_ok _ (by rw [hex_len]; exact idxOfNat_lt ((memNat_eq_true evars x).mp he))
          · simp only [he, Bool.false_eq_true, ite_false]
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, (mem_toRawAtom_args b0 x).mp hx_m⟩
            have h := hhBirths_spec _ (idxOfNat_lt hxh)
            exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        have heval_h' : ∀ j (hj : j < ((toRawAtom b0).2.map (fun x =>
            if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).length),
            valOf (((toRawAtom b0).2.map (fun x =>
              if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).getD j (0, [])) =
            some (2 * h' (b0.args ⟨j, by simpa [toRawAtom] using hj⟩)) := by
          intro j hj
          have hj' : j < (toRawAtom b0).2.length := by simpa using hj
          rw [getD_map _ _ j 0 (0, []) hj']
          have hj_ar : j < rs.arity b0.rel := by simpa [toRawAtom] using hj'
          have harg : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj_ar⟩ := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
          rw [harg]
          set x := b0.args ⟨j, hj_ar⟩
          change valOf (if memNat evars x = true then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h' x)
          by_cases he : memNat evars x = true
          · simp only [he, ite_true, h']
            have hok := hex_ok _ (by rw [hex_len]; exact idxOfNat_lt ((memNat_eq_true evars x).mp he))
            obtain ⟨v, hv⟩ := hval_surj _ hok.1 _ hok.2.1 hok.2.2
            have hv' : valOf (exVals.getD (idxOfNat evars x) (0, [])) = some (2 * v) := hv
            rw [hv']; simp
          · simp only [he, Bool.false_eq_true, ite_false, h']
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, ⟨j, hj_ar⟩, rfl⟩
            have h := (hhBirths_spec _ (idxOfNat_lt hxh)).2.2.2.2.2
            rwa [getD_idxOfNat hxh] at h
        let evalU : ℕ → ℕ × List Bool := fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])
        have hat_eq : ∀ a : Atom rs.numRels rs.arity,
            a.rel.val = (toRawAtom b0).1 →
            (har_a : rs.arity a.rel = ((toRawAtom b0).2.map evalU).length) →
            (∀ j (hj : j < ((toRawAtom b0).2.map evalU).length),
              valOf (((toRawAtom b0).2.map evalU).getD j (0, [])) = some (2 * a.args ⟨j, har_a.symm ▸ hj⟩)) →
            a = applyAtom h' b0 := by
          intro a hrel_a har_a hargs_a
          cases a with | mk rel_a args_a =>
          have hreq : rel_a = b0.rel := Fin.ext hrel_a
          subst hreq
          unfold applyAtom
          congr 1
          funext idx
          have hj : idx.val < ((toRawAtom b0).2.map evalU).length := by simpa [toRawAtom] using idx.isLt
          have h1 := hargs_a idx.val hj
          have h2 := heval_h' idx.val hj
          simp only [Fin.eta] at h1 h2
          have := Option.some.inj (h1.symm.trans h2)
          omega
        rcases hb_raw with hD_sat | ⟨evS, hevS, evU, hbe, hke, hne_rt, hF_sat⟩
        · obtain ⟨a, haD, h1, h2, h3⟩ := (hinD_iff _ _ hvals_ok).mp hD_sat
          exact Or.inl (hat_eq a h1 h2 h3 ▸ haD)
        · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
          rw [hev_pair, hj_eq, hreflTrans_iff] at hne_rt
          have hj1 : evS = (evBirth j).1 := congrArg Prod.fst hj_eq
          have hj2 : evU = (evBirth j).2 := congrArg Prod.snd hj_eq
          rw [hj1, hj2] at hF_sat
          obtain ⟨a, haF, h1, h2, h3⟩ := (hinF_iff j _ _ hvals_ok).mp hF_sat
          exact Or.inr ⟨j, hne_rt, hat_eq a h1 h2 h3 ▸ haF⟩
    · -- Fresh existential head variables do not occur in U
      intro x hx hocc
      have hxh : x ∈ hv := (List.mem_filter.mp hx).1
      have hxspec := hhBirths_spec _ (idxOfNat_lt hxh)
      have hval_x : valOf (hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h0 x) := by
        have h := hxspec.2.2.2.2.2
        rwa [getD_idxOfNat hxh] at h
      obtain ⟨⟨b0, hb0, hxb0⟩, hxnB⟩ := (mem_rExistVars_toRaw r0 x).mp hx
      rcases hocc with ⟨wd, hbo_d, aIdx, haIdx, hda, hs_in⟩ | ⟨evS, hevS, evU, hbe, hke, hne_rt, wf, hbo_ev, hbo_v, fIdx', hfIdx', hmf', hf1', hs_in⟩
      · simp only [M, decide_eq_true_eq] at hda
        obtain ⟨a, ha, rfl, rfl⟩ := hda
        have hsp_d := (hD_ex a ha).choose_spec.choose_spec
        obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_in 0
        have hj' : j < rs.arity a.rel := by rw [← hsp_d.2.2.1]; exact hj
        obtain ⟨hsj, hsmj⟩ := hsp_d.2.2.2 j hj'
        have hv2 := hbirth_valOf _ hxspec.2.2.1 _ _ (2 * a.args ⟨j, hj'⟩) hbo_d
          (by rwa [show (⟨_, hxspec.2.2.1⟩ : Fin k) = ⟨_, hsj⟩ from Fin.ext hgj.symm])
        have hxeq : h0 x = a.args ⟨j, hj'⟩ := by
          have := Option.some.inj (hval_x.symm.trans hv2)
          omega
        exact hsp.2.2.2.2.2.1 b0 hb0 x hxb0 hxnB a (Or.inl ha) ⟨⟨j, hj'⟩, hxeq.symm⟩
      · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
        rw [hev_pair, hj_eq, hreflTrans_iff] at hne_rt
        simp only [M, decide_eq_true_eq] at hmf'
        obtain ⟨j', rfl, rfl⟩ := hmf'
        have hsp' := (hF_ex j').choose_spec.choose_spec.choose_spec.choose_spec
        obtain ⟨hs1', hsm1'⟩ := hsp'.2.2.2.2.2.2.2.2.1
        have hv_ev := hbirth_valOf evS hevS evU (wF j') (2 * j' + 1) hbo_ev
          (by rwa [show (⟨evS, hevS⟩ : Fin k) = ⟨_, hs1'⟩ from Fin.ext hf1'.symm])
        have hjj' : j = j' := by
          have hv_j : valOf (evS, evU) = some (2 * j + 1) := by rw [hj_eq]; exact (hevBirth_spec j).2.2.2
          have := Option.some.inj (hv_j.symm.trans hv_ev)
          omega
        subst hjj'
        obtain ⟨idx, hidx, hgidx⟩ := exists_idx_of_mem _ hs_in 0
        have hidx' : idx < (rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).length := by
          rw [← hsp'.2.2.2.2.2.2.2.2.2.1]; exact hidx
        obtain ⟨hsj, hsmj⟩ := hsp'.2.2.2.2.2.2.2.2.2.2 idx hidx'
        have hv2 := hbirth_valOf _ hxspec.2.2.1 _ _
          (2 * hFunF j ((rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).getD idx 0)) hbo_v
          (by rwa [show (⟨_, hxspec.2.2.1⟩ : Fin k) = ⟨_, hsj⟩ from Fin.ext hgidx.symm])
        have hxeq : h0 x = hFunF j ((rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).getD idx 0) := by
          have := Option.some.inj (hval_x.symm.trans hv2)
          omega
        obtain ⟨b', hb', hxb'⟩ := (mem_rHeadVars_toRaw _ _).mp (getD_mem_of_lt _ hidx' 0)
        have hab' : applyAtom (hFunF j) b' ∈ F j := by rw [hsp'.2.2.2.1]; exact ⟨b', hb', rfl⟩
        obtain ⟨argIdx, hargIdx⟩ := hxb'
        exact hsp.2.2.2.2.2.1 b0 hb0 x hxb0 hxnB (applyAtom (hFunF j) b') (Or.inr ⟨j, hne_rt, hab'⟩)
          ⟨argIdx, by dsimp only [applyAtom]; rw [hargIdx]; exact hxeq.symm⟩
  · -- Model condition (reuses hinD_iff and hinF_iff cleanly!)
    dsimp only
    intro rIdx hrIdx bVals hb_len hb_ok hbody_sat
    have hrIdx' : rIdx < rs.rules.length := by simpa [raw, toRaw] using hrIdx
    let r0 := rs.rules[rIdx]'hrIdx'
    have hraw_r : raw.2.getD rIdx ([], []) = toRawRule r0 := toRaw_rules_getD rs hrIdx'
    rw [hraw_r] at hb_len hbody_sat ⊢
    let bv := rBodyVars (toRawRule r0)
    let evars := rExistVars (toRawRule r0)
    let hB : ℕ → ℕ := fun x =>
      match valOf (bVals.getD (idxOfNat bv x) (0, [])) with
      | some n => n / 2
      | none => 0
    have hB_val : ∀ x ∈ bv, valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * hB x) := by
      intro x hx
      have hok := hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hx)
      obtain ⟨v, hv⟩ := hval_surj _ hok.1 _ hok.2.1 hok.2.2
      have hv' : valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * v) := hv
      simp only [hB, hv']; exact congrArg some (by omega)
    have hbody_T : ∀ a ∈ r0.body, applyAtom hB a ∈ (D : Set _) ∪ {a | ∃ j, True ∧ a ∈ F j} := by
      intro a0 ha0_mem
      have ha_sat := hbody_sat (toRawAtom a0) (List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩)
      have hvals_ok : ∀ p ∈ (toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, [])),
          p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
        intro p hp_m
        obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
        have hxb : x ∈ bv := (mem_rBodyVars_toRaw r0 x).mpr ⟨a0, ha0_mem, (mem_toRawAtom_args a0 x).mp hx_m⟩
        exact hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hxb)
      have heval_B : ∀ j (hj : j < ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).length),
          valOf (((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD j (0, [])) =
          some (2 * hB (a0.args ⟨j, by simpa [toRawAtom] using hj⟩)) := by
        intro j hj
        have hj' : j < (toRawAtom a0).2.length := by simpa using hj
        rw [getD_map _ _ j 0 (0, []) hj']
        have hj_ar : j < rs.arity a0.rel := by simpa [toRawAtom] using hj'
        have harg : (toRawAtom a0).2.getD j 0 = a0.args ⟨j, hj_ar⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
        rw [harg]
        exact hB_val _ ((mem_rBodyVars_toRaw r0 _).mpr ⟨a0, ha0_mem, ⟨j, hj_ar⟩, rfl⟩)
      let evalB : ℕ → ℕ × List Bool := fun x => bVals.getD (idxOfNat bv x) (0, [])
      have hat_eq : ∀ a : Atom rs.numRels rs.arity,
          a.rel.val = (toRawAtom a0).1 →
          (har_a : rs.arity a.rel = ((toRawAtom a0).2.map evalB).length) →
          (∀ j (hj : j < ((toRawAtom a0).2.map evalB).length),
            valOf (((toRawAtom a0).2.map evalB).getD j (0, [])) = some (2 * a.args ⟨j, har_a.symm ▸ hj⟩)) →
          a = applyAtom hB a0 := by
        intro a hrel_a har_a hargs_a
        cases a with | mk rel_a args_a =>
        have hreq : rel_a = a0.rel := Fin.ext hrel_a
        subst hreq
        unfold applyAtom; congr 1; funext idx
        have hj : idx.val < ((toRawAtom a0).2.map evalB).length := by simp [toRawAtom]
        have h1 := hargs_a idx.val hj
        have h2 := heval_B idx.val hj
        simp only [Fin.eta] at h1 h2
        have := Option.some.inj (h1.symm.trans h2)
        omega
      rcases ha_sat with hD_sat | ⟨evS, hevS, evU, hbe, hke, _, hF_sat⟩
      · obtain ⟨a, haD, h1, h2, h3⟩ := (hinD_iff _ _ hvals_ok).mp hD_sat
        exact Or.inl (hat_eq a h1 h2 h3 ▸ haD)
      · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
        have hj1 : evS = (evBirth j).1 := congrArg Prod.fst hj_eq
        have hj2 : evU = (evBirth j).2 := congrArg Prod.snd hj_eq
        rw [hj1, hj2] at hF_sat
        obtain ⟨a, haF, h1, h2, h3⟩ := (hinF_iff j _ _ hvals_ok).mp hF_sat
        exact Or.inr ⟨j, trivial, hat_eq a h1 h2 h3 ▸ haF⟩
    obtain ⟨h', h'ag, h'head⟩ := hmodel r0 (List.getElem_mem hrIdx') hB hbody_T
    have hex_B : ∀ j : Fin evars.length, ∃ t, 2 * h' (evars.getD j.val 0) ∈ B t := by
      intro j
      obtain ⟨⟨b0, hb0, hxb0⟩, _⟩ := (mem_rExistVars_toRaw r0 _).mp (getD_mem_of_lt evars j.isLt 0)
      have hbT := h'head b0 hb0
      obtain ⟨idx, hidx⟩ := hxb0
      have hv : h' (evars.getD j.val 0) ∈ atomVars (applyAtom h' b0) := ⟨idx, by simp [applyAtom, hidx]⟩
      rcases hbT with h1 | ⟨i', _, h2⟩
      · obtain ⟨t, ht⟩ := hD_cov _ h1; exact ⟨t, ht _ hv⟩
      · obtain ⟨t, _, ht⟩ := hF_cov i'; exact ⟨t, ht _ h2 _ hv⟩
    let exVals : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin evars.length =>
        ((hval_birth (2 * h' (evars.getD j.val 0)) (hex_B j)).choose, emb (Nat.find (hex_B j))))
    have hexVals_spec : ∀ j (hj : j < evars.length),
        (exVals.getD j (0, [])).1 < k ∧
        M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
        M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false ∧
        valOf (exVals.getD j (0, [])) = some (2 * h' (evars.getD j 0)) := by
      intro j hj
      have hgj : exVals.getD j (0, []) =
          ((hval_birth (2 * h' (evars.getD j 0)) (hex_B ⟨j, hj⟩)).choose, emb (Nat.find (hex_B ⟨j, hj⟩))) := by
        simp [exVals, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      have hvb := (hval_birth (2 * h' (evars.getD j 0)) (hex_B ⟨j, hj⟩)).choose_spec
      have hbo := (hvb.2.2.2 _).mp ⟨hvb.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      obtain ⟨hlt, hsm⟩ := hbo
      exact ⟨hvb.1, hvb.2.1, by simpa using hvb.2.2.1, by simp only [valOf, hlt, dite_true]; exact hsm⟩
    refine ⟨exVals, by simp [exVals, evars], fun j hj => by
      have h := hexVals_spec j (by simpa [exVals] using hj)
      exact ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    intro b hb_raw
    simp only [toRawRule, List.mem_map] at hb_raw
    obtain ⟨b0, hb0_mem, rfl⟩ := hb_raw
    have hvals_ok : ∀ p ∈ (toRawAtom b0).2.map (fun x =>
        if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, [])),
        p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
      intro p hp_m
      obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
      by_cases he : memNat evars x = true
      · simp only [he, ite_true]
        have h := hexVals_spec _ (idxOfNat_lt ((memNat_eq_true evars x).mp he))
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · simp only [he, Bool.false_eq_true, ite_false]
        have hxb : x ∈ bv := by
          by_contra hn
          exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr
            ⟨⟨b0, hb0_mem, (mem_toRawAtom_args b0 x).mp hx_m⟩, fun h => hn ((mem_rBodyVars_toRaw r0 x).mpr h)⟩))
        exact hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hxb)
    have heval_H : ∀ j (hj : j < ((toRawAtom b0).2.map (fun x =>
        if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, []))).length),
        valOf (((toRawAtom b0).2.map (fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, []))).getD j (0, [])) =
        some (2 * (applyAtom h' b0).args ⟨j, by simpa [toRawAtom, applyAtom] using hj⟩) := by
      intro j hj
      have hj' : j < (toRawAtom b0).2.length := by simpa using hj
      rw [getD_map _ _ j 0 (0, []) hj']
      have hj_ar : j < rs.arity b0.rel := by simpa [toRawAtom] using hj'
      have harg : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj_ar⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
      rw [harg]
      set x := b0.args ⟨j, hj_ar⟩
      by_cases he : memNat evars x = true
      · simp only [he, ite_true]
        have hxm := (memNat_eq_true evars x).mp he
        have h := (hexVals_spec _ (idxOfNat_lt hxm)).2.2.2
        rw [getD_idxOfNat hxm] at h
        simpa [applyAtom] using h
      · simp only [he, Bool.false_eq_true, ite_false]
        have hxb : x ∈ bv := by
          by_contra hn
          exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr
            ⟨⟨b0, hb0_mem, ⟨j, hj_ar⟩, rfl⟩, fun h => hn ((mem_rBodyVars_toRaw r0 x).mpr h)⟩))
        have h := hB_val x hxb
        have hag := h'ag x ((mem_rBodyVars_toRaw r0 x).mp hxb)
        dsimp only [applyAtom]
        change valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * h' x)
        rw [hag]; exact h
    rcases h'head b0 hb0_mem with hD_m | ⟨j, _, hFj_m⟩
    · left
      exact (hinD_iff _ _ hvals_ok).mpr ⟨applyAtom h' b0, hD_m, rfl, by simp [toRawAtom, applyAtom], heval_H⟩
    · right
      refine ⟨(evBirth j).1, (hevBirth_spec j).1, (evBirth j).2, (hevBirth_spec j).2.1, (hevBirth_spec j).2.2.1, trivial, ?_⟩
      exact (hinF_iff j _ _ hvals_ok).mpr ⟨applyAtom h' b0, hFj_m, rfl, by simp [toRawAtom, applyAtom], heval_H⟩

lemma slotModel_to_h3Target {rs : RuleSet} {k : ℕ}
    (hM : ∃ M : SlotModel k (toRaw rs), M.Valid) : H3Target rs k := by
  classical
  obtain ⟨M, hkeep0, hkeep_pres, hkeep_step, hdAtom_ty, hedge_ty, hfire_ty,
    hD_fin, hev_inf, hev_uniq, hdag, hfin_past, hfire_cond, hmodel_cond⟩ := hM
  let raw := toRaw rs
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  -- Basic birthOf properties
  have hbirth_ex : ∀ s < k, ∀ w, M.pres s w = true → ∃ u, M.birthOf s u w := by
    intro s hs w
    induction w using List.reverseRecOn with
    | nil =>
      intro hpr
      exact ⟨[], ⟨hpr, hkeep0 s hs⟩, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
    | append_singleton v b ih =>
      intro hpr
      cases hk : M.keep s (v ++ [b]) with
      | false =>
        exact ⟨v ++ [b], ⟨hpr, hk⟩, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      | true =>
        have hv_pr := (hkeep_step s hs v b hk).1
        obtain ⟨u, hbu, hpref, hmid⟩ := ih hv_pr
        refine ⟨u, hbu, hpref.trans (List.prefix_append v [b]), fun z hz1 hne hz2 => ?_⟩
        rcases prefix_append_cases hz2 with hv | rfl
        · exact hmid z hz1 hne hv
        · exact hk
  have hbirth_uniq : ∀ s u₁ u₂ w, M.birthOf s u₁ w → M.birthOf s u₂ w → u₁ = u₂ := by
    intro s u₁ u₂ w ⟨hb1, hp1, hm1⟩ ⟨hb2, hp2, hm2⟩
    by_contra hne
    rcases prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
    · have hk := hm1 u₂ h12 hne hp2
      rw [hb2.2] at hk; exact absurd hk (by decide)
    · have hk := hm2 u₁ h21 (Ne.symm hne) hp1
      rw [hb1.2] at hk; exact absurd hk (by decide)
  have hbirth_kind : ∀ s < k, ∀ u w, M.birthOf s u w → M.kind s w = M.kind s u := by
    intro s hs u w ⟨_, hpref, hmid⟩
    obtain ⟨suf, rfl⟩ := hpref
    induction suf using List.reverseRecOn with
    | nil => simp
    | append_singleton suf' b ih =>
      rw [← List.append_assoc]
      have hne : u ≠ u ++ suf' ++ [b] := by intro h; have := congrArg List.length h; simp at this
      have hk := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne (by rw [List.append_assoc])
      rw [← (hkeep_step s hs (u ++ suf') b hk).2]
      exact ih (fun z h1 h2 h3 => hmid z h1 h2 (h3.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)))
  have hbirth_pres : ∀ s < k, ∀ u w, M.birthOf s u w → M.pres s w = true := by
    intro s hs u w ⟨hb, hpref, hmid⟩
    by_cases heq : u = w
    · exact heq ▸ hb.1
    · exact hkeep_pres s hs w (hmid w hpref heq (List.prefix_refl w))
  have hbirth_pref : ∀ s u w v, M.birthOf s u w → u <+: v → v <+: w → M.birthOf s u v := by
    intro s u w v ⟨hb, _, hmid⟩ huv hvw
    exact ⟨hb, huv, fun z h1 hne h2 => hmid z h1 hne (h2.trans hvw)⟩
  -- Enumerate Ev = {(s, u) | s < k ∧ born s u ∧ kind s u = true} bijectively with ℕ
  let Ev : Set (ℕ × List Bool) := {p | p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = true}
  let encP : (ℕ × List Bool) → ℕ := Encodable.encode
  have henc_inj : Function.Injective encP := Encodable.encode_injective
  let EvCodes : Set ℕ := encP '' Ev
  have hEv_inf : Ev.Infinite := by
    obtain ⟨s0, hs0, hinf0⟩ := hev_inf
    exact (hinf0.image (f := fun u => (s0, u)) (fun u₁ _ u₂ _ h => congrArg Prod.snd h)).mono (by
      rintro _ ⟨u, ⟨hbu, hku⟩, rfl⟩; exact ⟨hs0, hbu, hku⟩)
  have hCodes_inf : EvCodes.Infinite := hEv_inf.image (henc_inj.injOn)
  let evCodeOfNat : ℕ → ℕ := Nat.nth (fun n => n ∈ EvCodes)
  have hevCode_mem : ∀ i, evCodeOfNat i ∈ EvCodes := fun i => Nat.nth_mem_of_infinite hCodes_inf i
  have hevCode_range : Set.range evCodeOfNat = EvCodes := Nat.range_nth_of_infinite hCodes_inf
  have hevCode_strict : StrictMono evCodeOfNat := Nat.nth_strictMono hCodes_inf
  let evOfNat : ℕ → ℕ × List Bool := fun i => (hevCode_mem i).choose
  have hevOfNat_mem : ∀ i, evOfNat i ∈ Ev := fun i => (hevCode_mem i).choose_spec.1
  have hevOfNat_enc : ∀ i, encP (evOfNat i) = evCodeOfNat i := fun i => (hevCode_mem i).choose_spec.2
  have hevOfNat_inj : Function.Injective evOfNat := by
    intro i j hij
    exact hevCode_strict.injective ((hevOfNat_enc i).symm.trans ((congrArg encP hij).trans (hevOfNat_enc j)))
  have hevOfNat_surj : ∀ p ∈ Ev, ∃ i, evOfNat i = p := by
    intro p hp
    have hmc : encP p ∈ Set.range evCodeOfNat := by rw [hevCode_range]; exact ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hmc
    exact ⟨i, henc_inj ((hevOfNat_enc i).trans hi)⟩
  let natOfEv : (ℕ × List Bool) → ℕ := fun p =>
    if hp : p ∈ Ev then (hevOfNat_surj p hp).choose else 0
  have hnatOfEv_right : ∀ p ∈ Ev, evOfNat (natOfEv p) = p := by
    intro p hp; simp only [natOfEv, hp, dite_true]; exact (hevOfNat_surj p hp).choose_spec
  have hnatOfEv_left : ∀ i, natOfEv (evOfNat i) = i := by
    intro i; exact hevOfNat_inj (hnatOfEv_right (evOfNat i) (hevOfNat_mem i))
  -- Value IDs: just Encodable.encode on ℕ × List Bool!
  let valId : (ℕ × List Bool) → ℕ := encP
  -- Construct tree decomposition (B, p)
  let slotVal : List Bool → ℕ → Option ℕ := fun w s =>
    if hs : s < k ∧ M.pres s w = true then
      let u := (hbirth_ex s hs.1 w hs.2).choose
      if M.kind s u = false then some (2 * valId (s, u))
      else some (2 * natOfEv (s, u) + 1)
    else none
  let B : ℕ → Finset ℕ := fun n => ((List.range k).filterMap (slotVal (treeUncode n))).toFinset
  let p : ℕ → ℕ := fun n => (n - 1) / 2
  have hB_card : ∀ n, (B n).card ≤ k := by
    intro n
    calc (B n).card ≤ ((List.range k).filterMap (slotVal (treeUncode n))).length := List.toFinset_card_le _
      _ ≤ (List.range k).length := List.length_filterMap_le _ _
      _ = k := List.length_range
  have hB_mem_val : ∀ n s u, s < k → M.birthOf s u (treeUncode n) → M.kind s u = false →
      2 * valId (s, u) ∈ B n := by
    intro n s u hs hbo hku
    have hpr := hbirth_pres s hs u _ hbo
    have hmem : 2 * valId (s, u) ∈ (List.range k).filterMap (slotVal (treeUncode n)) := by
      rw [List.mem_filterMap]
      refine ⟨s, List.mem_range.mpr hs, ?_⟩
      have hu_eq : (hbirth_ex s hs (treeUncode n) hpr).choose = u :=
        hbirth_uniq s _ u _ (hbirth_ex s hs (treeUncode n) hpr).choose_spec hbo
      simp [slotVal, hs, hpr, hu_eq, hku]
    exact List.mem_toFinset.mpr hmem
  have hB_mem_ev : ∀ n i, M.birthOf (evOfNat i).1 (evOfNat i).2 (treeUncode n) →
      2 * i + 1 ∈ B n := by
    intro n i hbo
    have hev := hevOfNat_mem i
    have hpr := hbirth_pres _ hev.1 _ _ hbo
    have hmem : 2 * i + 1 ∈ (List.range k).filterMap (slotVal (treeUncode n)) := by
      rw [List.mem_filterMap]
      refine ⟨(evOfNat i).1, List.mem_range.mpr hev.1, ?_⟩
      have hu_eq : (hbirth_ex _ hev.1 (treeUncode n) hpr).choose = (evOfNat i).2 :=
        hbirth_uniq _ _ _ _ (hbirth_ex _ hev.1 (treeUncode n) hpr).choose_spec hbo
      simp [slotVal, hev.1, hpr, hu_eq, hev.2.2, hnatOfEv_left i]
    exact List.mem_toFinset.mpr hmem
  have hB_par : ∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j) := by
    intro i j hij
    refine ⟨by simp [p]; omega, fun v hv => ?_⟩
    obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
    rw [List.mem_toFinset, List.mem_filterMap] at hvi hvj
    obtain ⟨s₁, hs1_r, hsv1⟩ := hvi
    obtain ⟨s₂, hs2_r, hsv2⟩ := hvj
    simp only [slotVal] at hsv1 hsv2
    split_ifs at hsv1 with h1 h1k
    · split_ifs at hsv2 with h2 h2k
      · have hv_eq : 2 * valId (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) =
            2 * valId (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := Option.some.inj (hsv1.trans hsv2.symm)
        dsimp only [valId] at hv_eq
        have hp_eq : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) :=
          henc_inj (by omega)
        have hs_eq : s₁ = s₂ := congrArg Prod.fst hp_eq
        have hu_eq : (hbirth_ex s₁ h1.1 _ h1.2).choose = (hbirth_ex s₂ h2.1 _ h2.2).choose := congrArg Prod.snd hp_eq
        let u := (hbirth_ex s₁ h1.1 _ h1.2).choose
        have hbo1 : M.birthOf s₁ u (treeUncode i) := (hbirth_ex s₁ h1.1 _ h1.2).choose_spec
        have hbo2 : M.birthOf s₁ u (treeUncode j) := by
          have hb2 : M.birthOf s₂ (hbirth_ex s₂ h2.1 _ h2.2).choose (treeUncode j) := (hbirth_ex s₂ h2.1 _ h2.2).choose_spec
          rw [← hu_eq] at hb2
          exact hs_eq.symm ▸ hb2
        have hcode_le : treeCode u ≤ i := by
          have := treeCode_prefix_le hbo1.2.1; rwa [treeCode_treeUncode] at this
        have hne_uj : u ≠ treeUncode j := by
          intro heq; have := congrArg treeCode heq; rw [treeCode_treeUncode] at this; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hunc : treeUncode (m + 1) = treeUncode (m / 2) ++ [decide (m % 2 = 1)] := by
          conv_lhs => unfold treeUncode
        have hup : u <+: treeUncode (p (m + 1)) := by
          rw [hunc] at hbo2 hne_uj
          exact (prefix_append_cases hbo2.2.1).resolve_right hne_uj
        have hbo_p : M.birthOf s₁ u (treeUncode (p (m + 1))) :=
          hbirth_pref s₁ u (treeUncode (m + 1)) (treeUncode (p (m + 1))) hbo2 hup
            (by rw [hunc]; exact List.prefix_append _ _)
        have hv_is : v = 2 * valId (s₁, u) := (Option.some.inj hsv1).symm
        exact hv_is ▸ hB_mem_val (p (m + 1)) s₁ u h1.1 hbo_p h1k
      · exfalso; have := Option.some.inj (hsv1.trans hsv2.symm); omega
    · split_ifs at hsv2 with h2 h2k
      · exfalso; have := Option.some.inj (hsv1.trans hsv2.symm); omega
      · have hv_eq : 2 * natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) + 1 =
            2 * natOfEv (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) + 1 := Option.some.inj (hsv1.trans hsv2.symm)
        have hn_eq : natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) =
            natOfEv (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := by omega
        have hbo1 := (hbirth_ex s₁ h1.1 _ h1.2).choose_spec
        have hbo2 := (hbirth_ex s₂ h2.1 _ h2.2).choose_spec
        have hm1 : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) ∈ Ev :=
          ⟨h1.1, hbo1.1, Bool.eq_true_of_not_eq_false h1k⟩
        have hm2 : (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) ∈ Ev :=
          ⟨h2.1, hbo2.1, Bool.eq_true_of_not_eq_false h2k⟩
        have hp_eq : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := by
          rw [← hnatOfEv_right _ hm1, ← hnatOfEv_right _ hm2, hn_eq]
        let idx := natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose)
        have hev_eq1 : evOfNat idx = (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) := hnatOfEv_right _ hm1
        have hev_eq2 : evOfNat idx = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := hev_eq1.trans hp_eq
        have hbo1' : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode i) := by rw [hev_eq1]; exact hbo1
        have hbo2' : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode j) := by rw [hev_eq2]; exact hbo2
        have hcode_le : treeCode (evOfNat idx).2 ≤ i := by
          have := treeCode_prefix_le hbo1'.2.1; rwa [treeCode_treeUncode] at this
        have hne_uj : (evOfNat idx).2 ≠ treeUncode j := by
          intro heq; have := congrArg treeCode heq; rw [treeCode_treeUncode] at this; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hunc : treeUncode (m + 1) = treeUncode (m / 2) ++ [decide (m % 2 = 1)] := by
          conv_lhs => unfold treeUncode
        have hup : (evOfNat idx).2 <+: treeUncode (p (m + 1)) := by
          rw [hunc] at hbo2' hne_uj
          exact (prefix_append_cases hbo2'.2.1).resolve_right hne_uj
        have hbo_p : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode (p (m + 1))) :=
          hbirth_pref _ _ (treeUncode (m + 1)) (treeUncode (p (m + 1))) hbo2' hup
            (by rw [hunc]; exact List.prefix_append _ _)
        have hv_is : v = 2 * idx + 1 := (Option.some.inj hsv1).symm
        exact hv_is ▸ hB_mem_ev (p (m + 1)) idx hbo_p
  -- Construct E on ℕ
  let E : ℕ → ℕ → Prop := fun i j => M.directE (evOfNat i).1 (evOfNat i).2 (evOfNat j).1 (evOfNat j).2
  have hdirectE_in_Ev : ∀ p₁ p₂, Erel p₁ p₂ → p₁ ∈ Ev ∧ p₂ ∈ Ev := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ ⟨hs1, hs2, w, hb1, hb2, hedge⟩
    have hty := hedge_ty s₁ hs1 s₂ hs2 w hedge
    exact ⟨⟨hs1, hb1.1, (hbirth_kind s₁ hs1 u₁ w hb1).symm.trans hty.2.1⟩,
      ⟨hs2, hb2.1, (hbirth_kind s₂ hs2 u₂ w hb2).symm.trans hty.2.2.2⟩⟩
  have htrans_iff : ∀ i j, Relation.TransGen E i j ↔ Relation.TransGen Erel (evOfNat i) (evOfNat j) := by
    intro i j
    constructor
    · intro ht
      induction ht with
      | single h => exact Relation.TransGen.single h
      | tail _ h ih => exact ih.tail h
    · intro ht
      have hgen : ∀ p₁ p₂, Relation.TransGen Erel p₁ p₂ →
          ∀ i₁ i₂, p₁ = evOfNat i₁ → p₂ = evOfNat i₂ → Relation.TransGen E i₁ i₂ := by
        intro p₁ p₂ htr
        induction htr with
        | single h => intro i₁ i₂ rfl rfl; exact Relation.TransGen.single h
        | @tail b c _ hbc ih =>
          intro i₁ i₂ hp1 rfl
          have hb_ev := (hdirectE_in_Ev b _ hbc).1
          obtain ⟨j', hj'⟩ := hevOfNat_surj b hb_ev
          exact (ih i₁ j' hp1 hj'.symm).tail (by dsimp only [E]; rw [hj']; exact hbc)
      exact hgen _ _ ht i j rfl rfl
  have hreflTrans_iff : ∀ i j, Relation.ReflTransGen E i j ↔ Relation.ReflTransGen Erel (evOfNat i) (evOfNat j) := by
    intro i j
    rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
      htrans_iff, hevOfNat_inj.eq_iff]
  -- Construct D : Finset (Atom rs.numRels rs.arity)
  let DSet : Set (Atom rs.numRels rs.arity) :=
    {a | ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
      (atoms.getD aIdx (0, [])).1 = a.rel.val ∧
      (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
      ∀ j : Fin (rs.arity a.rel),
        ∃ u, M.birthOf ((atoms.getD aIdx (0, [])).2.getD j.val 0) u w ∧
          a.args j = valId ((atoms.getD aIdx (0, [])).2.getD j.val 0, u)}
  have hDSet_fin : DSet.Finite := by
    -- Each (aIdx, w) with aIdx < atoms.length and M.dAtom aIdx w = true determines at most one atom
    let pairSet : Set (ℕ × List Bool) :=
      ⋃ aIdx : Fin atoms.length, (fun w => (aIdx.val, w)) '' {w | M.dAtom aIdx.val w = true}
    have hpair_fin : pairSet.Finite :=
      Set.finite_iUnion fun aIdx => (hD_fin aIdx.val aIdx.isLt).image _
    -- Map each pair (aIdx, w) to the atom if it exists
    let mkAt : (ℕ × List Bool) → Option (Atom rs.numRels rs.arity) := fun pw =>
      if h : ∃ a : Atom rs.numRels rs.arity,
          pw.1 < atoms.length ∧ M.dAtom pw.1 pw.2 = true ∧
          (atoms.getD pw.1 (0, [])).1 = a.rel.val ∧
          (atoms.getD pw.1 (0, [])).2.length = rs.arity a.rel ∧
          ∀ j : Fin (rs.arity a.rel),
            ∃ u, M.birthOf ((atoms.getD pw.1 (0, [])).2.getD j.val 0) u pw.2 ∧
              a.args j = valId ((atoms.getD pw.1 (0, [])).2.getD j.val 0, u)
      then some h.choose else none
    have hsub : DSet ⊆ {a | some a ∈ mkAt '' pairSet} := by
      rintro a ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩
      refine ⟨(aIdx, w), Set.mem_iUnion.mpr ⟨⟨aIdx, haIdx⟩, w, hda, rfl⟩, ?_⟩
      have hex : ∃ a' : Atom rs.numRels rs.arity,
          aIdx < atoms.length ∧ M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = a'.rel.val ∧
          (atoms.getD aIdx (0, [])).2.length = rs.arity a'.rel ∧
          ∀ j : Fin (rs.arity a'.rel),
            ∃ u, M.birthOf ((atoms.getD aIdx (0, [])).2.getD j.val 0) u w ∧
              a'.args j = valId ((atoms.getD aIdx (0, [])).2.getD j.val 0, u) :=
        ⟨a, haIdx, hda, hrel, hlen, hargs⟩
      simp only [mkAt, hex, dite_true]
      congr 1
      obtain ⟨_, _, hrel', hlen', hargs'⟩ := hex.choose_spec
      rcases hch : hex.choose with ⟨rel', args'⟩
      rw [hch] at hrel' hlen' hargs'
      rcases a with ⟨rel, args⟩
      dsimp at hrel hrel' hargs hargs'
      have hr : rel' = rel := Fin.ext (hrel'.symm.trans hrel)
      subst hr
      congr 1; funext j
      obtain ⟨u1, hb1, ha1⟩ := hargs' j
      obtain ⟨u2, hb2, ha2⟩ := hargs j
      have hu := hbirth_uniq _ u1 u2 w hb1 hb2
      rw [ha1, ha2, hu]
    exact (hpair_fin.image mkAt).preimage (fun _ _ _ _ h => Option.some.inj h) |>.subset hsub
  let D : Finset (Atom rs.numRels rs.arity) := hDSet_fin.toFinset
  have hmem_D : ∀ a, a ∈ D ↔ a ∈ DSet := fun a => hDSet_fin.mem_toFinset
  -- Helper: unique firing witness for each event i : ℕ
  have hF_wit : ∀ i : ℕ,
      ∃ (w : List Bool) (fIdx : ℕ), fIdx < firings.length ∧
        (firings.getD fIdx (0, 0, [])).1 = (evOfNat i).1 ∧
        M.birthOf (evOfNat i).1 (evOfNat i).2 w ∧
        M.fire fIdx w = true := by
    intro i
    have hev := hevOfNat_mem i
    exact (hev_uniq (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2).1
  let wEv : ℕ → List Bool := fun i => (hF_wit i).choose
  let fIdxEv : ℕ → ℕ := fun i => (hF_wit i).choose_spec.choose
  have hfIdxEv_spec : ∀ i, fIdxEv i < firings.length ∧
      (firings.getD (fIdxEv i) (0, 0, [])).1 = (evOfNat i).1 ∧
      M.birthOf (evOfNat i).1 (evOfNat i).2 (wEv i) ∧
      M.fire (fIdxEv i) (wEv i) = true := fun i => (hF_wit i).choose_spec.choose_spec
  have hfire_info : ∀ i,
      let f := firings.getD (fIdxEv i) (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
        (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
          M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 (wEv i)) ∧
        let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
        (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
          (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
            M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
            M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
          let evalB := fun x =>
            if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
            else evalHead x
          ∀ a ∈ r.1,
            (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
              (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
              ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
                M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              Relation.TransGen Erel (evS, evU) (evOfNat i) ∧
              ∃ w, M.birthOf evS evU w ∧ ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                let f' := firings.getD fIdx' (0, 0, [])
                let r' := raw.2.getD f'.2.1 ([], [])
                let hv' := rHeadVars r'
                ∃ b ∈ r'.2, b.1 = a.1 ∧ b.2.length = (a.2.map evalB).length ∧
                  ∀ j < (a.2.map evalB).length,
                    f'.2.2.getD (idxOfNat hv' (b.2.getD j 0)) 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
                    M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w)) ∧
        (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
          (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
            M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
            M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
          let evalU := fun x =>
            if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
            else evalHead x
          ∀ b ∈ r.2,
            (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
              (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalU).length ∧
              ∀ j < (b.2.map evalU).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
                M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              ¬ Relation.ReflTransGen Erel (evOfNat i) (evS, evU) ∧
              ∃ w, M.birthOf evS evU w ∧ ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                let f' := firings.getD fIdx' (0, 0, [])
                let r' := raw.2.getD f'.2.1 ([], [])
                let hv' := rHeadVars r'
                ∃ b' ∈ r'.2, b'.1 = b.1 ∧ b'.2.length = (b.2.map evalU).length ∧
                  ∀ j < (b.2.map evalU).length,
                    f'.2.2.getD (idxOfNat hv' (b'.2.getD j 0)) 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
                    M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w)) ∧
        (∀ x ∈ rExistVars r,
          ¬ ((∃ w, M.birthOf (evalHead x).1 (evalHead x).2 w ∧ ∃ aIdx < atoms.length,
              M.dAtom aIdx w = true ∧ (evalHead x).1 ∈ (atoms.getD aIdx (0, [])).2) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              ¬ Relation.ReflTransGen Erel (evOfNat i) (evS, evU) ∧
              ∃ w, M.birthOf evS evU w ∧ M.birthOf (evalHead x).1 (evalHead x).2 w ∧
              ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                (evalHead x).1 ∈ (firings.getD fIdx' (0, 0, [])).2.2))) := by
    intro i
    have hsp := hfIdxEv_spec i
    obtain ⟨evU, hbo_ev, hBirths, hblen, hbok, hBcond, hUcond, hFcond⟩ := hfire_cond (fIdxEv i) hsp.1 (wEv i) hsp.2.2.2
    have hevU_eq : evU = (evOfNat i).2 := hbirth_uniq _ evU (evOfNat i).2 (wEv i) hbo_ev (by rw [hsp.2.1]; exact hsp.2.2.1)
    have hpair_eq : ((firings.getD (fIdxEv i) (0, 0, [])).1, evU) = evOfNat i := Prod.ext hsp.2.1 hevU_eq
    rw [hpair_eq] at hBcond hUcond hFcond
    exact ⟨hBirths, hblen, hbok, hBcond, hUcond, hFcond⟩
  -- For each event i, extract rIdx < rs.rules.length, hBirths, bOnly, and define hEv i and F i
  have hf_mem : ∀ i, firings.getD (fIdxEv i) (0, 0, []) ∈ firings := fun i => getD_mem_of_lt firings (hfIdxEv_spec i).1 (0, 0, [])
  have hrIdx_lt : ∀ i, (firings.getD (fIdxEv i) (0, 0, [])).2.1 < rs.rules.length := by
    intro i
    have h := (mem_allRawFirings k raw.2 _).mp (hf_mem i)
    simpa [raw, toRaw] using h.2.1
  let rEv : ℕ → TGD rs.numRels rs.arity := fun i => rs.rules[(firings.getD (fIdxEv i) (0, 0, [])).2.1]'(hrIdx_lt i)
  have hraw_rEv : ∀ i, raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []) = toRawRule (rEv i) :=
    fun i => toRaw_rules_getD rs (hrIdx_lt i)
  let hBirthsEv : ℕ → List (ℕ × List Bool) := fun i => (hfire_info i).choose
  let bOnlyEv : ℕ → List (ℕ × List Bool) := fun i => (hfire_info i).choose_spec.2.2.1.choose
  let hEv : ℕ → (ℕ → ℕ) := fun i x =>
    let rr := toRawRule (rEv i)
    let hv := rHeadVars rr
    let bov := rBodyOnlyVars rr
    if memNat hv x then valId ((hBirthsEv i).getD (idxOfNat hv x) (0, []))
    else if memNat bov x then valId ((bOnlyEv i).getD (idxOfNat bov x) (0, []))
    else (1 + ((hBirthsEv i).map valId).foldr max 0) + x
  let F : ℕ → Set (Atom rs.numRels rs.arity) := fun i => applyAtom (hEv i) '' {b | b ∈ (rEv i).head}
  -- Helper: foldr max upper bound
  have hle_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  -- Helper: inD rel (vals) ↔ atom (rel, vals.map valId) ∈ D
  have hD_from_inD : ∀ (rel : ℕ) (hrel : rel < rs.numRels) (vals : List (ℕ × List Bool))
      (hlen : vals.length = rs.arity ⟨rel, hrel⟩),
      (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) →
      (⟨⟨rel, hrel⟩, fun j : Fin (rs.arity ⟨rel, hrel⟩) => valId (vals.getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) ∈ D := by
    intro rel hrel vals hlen ⟨w, aIdx, haIdx, hda, hare, hal, hargs⟩
    rw [hmem_D]
    refine ⟨w, aIdx, haIdx, hda, hare, hal.trans hlen, fun j => ?_⟩
    have hj : j.val < vals.length := by rw [hlen]; exact j.isLt
    obtain ⟨hs, hbo⟩ := hargs j.val hj
    exact ⟨(vals.getD j.val (0, [])).2, hs.symm ▸ hbo, by rw [hs]⟩
  -- Helper: inF (evOfNat i) rel vals → atom (rel, vals.map valId) ∈ F i
  have hF_from_inF : ∀ (i : ℕ) (rel : ℕ) (hrel : rel < rs.numRels) (vals : List (ℕ × List Bool))
      (hlen : vals.length = rs.arity ⟨rel, hrel⟩),
      (∃ w, M.birthOf (evOfNat i).1 (evOfNat i).2 w ∧ ∃ fIdx' < firings.length,
        M.fire fIdx' w = true ∧ (firings.getD fIdx' (0, 0, [])).1 = (evOfNat i).1 ∧
        let f' := firings.getD fIdx' (0, 0, [])
        let r' := raw.2.getD f'.2.1 ([], [])
        let hv' := rHeadVars r'
        ∃ b ∈ r'.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length,
            f'.2.2.getD (idxOfNat hv' (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) →
      (⟨⟨rel, hrel⟩, fun j : Fin (rs.arity ⟨rel, hrel⟩) => valId (vals.getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) ∈ F i := by
    intro i rel hrel vals hlen ⟨w, hbo_ev, fIdx', hfIdx', hmf', hf1', b, hb_mem, hbrel, hblen, hbargs⟩
    have hev := hevOfNat_mem i
    have hsp := hfIdxEv_spec i
    have huniq := (hev_uniq (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2).2
      w (wEv i) fIdx' hfIdx' (fIdxEv i) hsp.1 hf1' hsp.2.1 hbo_ev hsp.2.2.1 hmf' hsp.2.2.2
    obtain ⟨rfl, rfl⟩ := huniq
    rw [hraw_rEv i] at hb_mem
    simp only [toRawRule, List.mem_map] at hb_mem
    obtain ⟨b0, hb0_mem, rfl⟩ := hb_mem
    refine ⟨b0, hb0_mem, ?_⟩
    have hreq : b0.rel = ⟨rel, hrel⟩ := Fin.ext hbrel
    cases b0 with | mk brel bargs =>
    dsimp at hreq hb0_mem hblen hbargs
    subst hreq
    unfold applyAtom; congr 1; funext j
    have hj : j.val < vals.length := by rw [hlen]; exact j.isLt
    have hxm : bargs j ∈ rHeadVars (toRawRule (rEv i)) :=
      (mem_rHeadVars_toRaw (rEv i) _).mpr ⟨⟨⟨rel, hrel⟩, bargs⟩, hb0_mem, ⟨j, rfl⟩⟩
    have harg_eq : (toRawAtom ⟨⟨rel, hrel⟩, bargs⟩).2.getD j.val 0 = bargs j := by
      simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
    obtain ⟨hs_eq, hbo_j⟩ := hbargs j.val hj
    rw [hraw_rEv i, harg_eq] at hs_eq
    have hpos_lt : idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j) < (rHeadVars (toRawRule (rEv i))).length :=
      idxOfNat_lt hxm
    have hbi := (hfire_info i).choose_spec.2.1 _ (by rw [hraw_rEv i]; exact hpos_lt)
    have hu_eq : ((hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j)) (0, [])).2 =
        (vals.getD j.val (0, [])).2 :=
      hbirth_uniq _ _ _ (wEv i) hbi.2 (hs_eq.symm ▸ hbo_j)
    have hp_eq : (hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j)) (0, []) =
        vals.getD j.val (0, []) := Prod.ext (hbi.1.trans hs_eq) hu_eq
    simp only [hEv, (memNat_eq_true _ _).mpr hxm, ite_true, hp_eq]
  -- Helper: converse for a ∈ D gives inD and value births
  have hD_to_inD : ∀ a ∈ D,
      ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = a.rel.val ∧ (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
        ∀ j : Fin (rs.arity a.rel),
          ∃ s u, s < k ∧ M.born s u ∧ M.kind s u = false ∧
            (atoms.getD aIdx (0, [])).2.getD j.val 0 = s ∧ M.birthOf s u w ∧ a.args j = valId (s, u) := by
    intro a ha
    rw [hmem_D] at ha
    obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := ha
    refine ⟨w, aIdx, haIdx, hda, hrel, hlen, fun j => ?_⟩
    obtain ⟨u, hbo, harg⟩ := hargs j
    have hs_mem : (atoms.getD aIdx (0, [])).2.getD j.val 0 ∈ (atoms.getD aIdx (0, [])).2 :=
      getD_mem_of_lt _ (by have := j.isLt; omega) 0
    have hs_lt : (atoms.getD aIdx (0, [])).2.getD j.val 0 < k :=
      ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt atoms haIdx (0, []))).2.2 _ hs_mem
    have hty := hdAtom_ty aIdx haIdx w hda _ hs_mem
    exact ⟨_, u, hs_lt, hbo.1, (hbirth_kind _ hs_lt u w hbo).symm.trans hty.2, rfl, hbo, harg⟩
  -- Helper: converse for a ∈ F j gives inF and value births
  have hF_to_inF : ∀ (i : ℕ) (a : Atom rs.numRels rs.arity), a ∈ F i →
      ∃ b ∈ (rEv i).head, ∃ hrel_eq : a.rel = b.rel, a = applyAtom (hEv i) b ∧
        ∀ j : Fin (rs.arity a.rel),
          ∃ s u, s < k ∧ M.born s u ∧ M.kind s u = false ∧
            M.birthOf s u (wEv i) ∧ a.args j = valId (s, u) ∧
            (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (toRawRule (rEv i))) (b.args (hrel_eq ▸ j))) 0 = s := by
    rintro i a ⟨b0, hb0_mem, rfl⟩
    refine ⟨b0, hb0_mem, rfl, rfl, fun j => ?_⟩
    have hxm : b0.args j ∈ rHeadVars (toRawRule (rEv i)) :=
      (mem_rHeadVars_toRaw (rEv i) _).mpr ⟨b0, hb0_mem, ⟨j, rfl⟩⟩
    have hpos_lt := idxOfNat_lt hxm
    have hbi := (hfire_info i).choose_spec.2.1 _ (by rw [hraw_rEv i]; exact hpos_lt)
    have hsp := hfIdxEv_spec i
    have hf_len := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.1
    have hs_mem : (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (b0.args j)) 0 ∈
        (firings.getD (fIdxEv i) (0, 0, [])).2.2 :=
      getD_mem_of_lt _ (by rw [hf_len, hraw_rEv i]; exact hpos_lt) 0
    have hs_lt : _ < k := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.2.1 _ hs_mem
    have hty := (hfire_ty (fIdxEv i) hsp.1 (wEv i) hsp.2.2.2).2.2 _ hs_mem
    refine ⟨_, ((hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (b0.args j)) (0, [])).2,
      hs_lt, hbi.2.1, (hbirth_kind _ hs_lt _ (wEv i) hbi.2).symm.trans hty.2, hbi.2, ?_, rfl⟩
    simp only [applyAtom, hEv, (memNat_eq_true _ _).mpr hxm, ite_true]
    congr 1; exact Prod.ext hbi.1 rfl
  -- Now assemble H3Target!
  refine ⟨D, F, E, ⟨B, p, hB_card, hB_par, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- D covered by B
    intro a ha
    obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD a ha
    refine ⟨treeCode w, fun x ⟨j, hj⟩ => ?_⟩
    obtain ⟨s, u, hs, _, hku, _, hbo, hval⟩ := hargs j
    rw [← hj, hval]
    exact hB_mem_val (treeCode w) s u hs (by rwa [treeUncode_treeCode]) hku
  · -- F i covered by B
    intro i
    refine ⟨treeCode (wEv i), hB_mem_ev (treeCode (wEv i)) i (by rw [treeUncode_treeCode]; exact (hfIdxEv_spec i).2.2.1), ?_⟩
    intro a ha x ⟨j, hj⟩
    obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF i a ha
    obtain ⟨s, u, hs, _, hku, hbo, hval, _⟩ := hargs j
    rw [← hj, hval]
    exact hB_mem_val (treeCode (wEv i)) s u hs (by rwa [treeUncode_treeCode]) hku
  · -- E covered by B
    intro i j hij
    obtain ⟨_, _, w, hb1, hb2, _⟩ := hij
    exact ⟨treeCode w,
      hB_mem_ev (treeCode w) i (by rwa [treeUncode_treeCode]),
      hB_mem_ev (treeCode w) j (by rwa [treeUncode_treeCode])⟩
  · -- Acyclic E
    intro i hcyc
    rw [htrans_iff] at hcyc
    have hev := hevOfNat_mem i
    exact hdag (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2 hcyc
  · -- Finite past of E
    intro i
    have hev := hevOfNat_mem i
    have hfin_u : (⋃ s' : Fin k, (fun v => (s'.val, v)) ''
        {v | M.born s'.val v ∧ M.kind s'.val v = true ∧ Relation.TransGen Erel (s'.val, v) (evOfNat i)}).Finite :=
      Set.finite_iUnion fun s' => (hfin_past _ hev.1 _ hev.2.1 hev.2.2 s'.val s'.isLt).image _
    refine (hfin_u.image natOfEv).subset ?_
    intro j hj
    rw [Set.mem_setOf_eq, htrans_iff] at hj
    have hevj := hevOfNat_mem j
    refine ⟨evOfNat j, Set.mem_iUnion.mpr ⟨⟨(evOfNat j).1, hevj.1⟩, (evOfNat j).2,
      ⟨hevj.2.1, hevj.2.2, hj⟩, Prod.eta _⟩, hnatOfEv_left j⟩
  · -- Firing condition for each i
    intro i
    let r0 := rEv i
    let rr := toRawRule r0
    let hv := rHeadVars rr
    let bov := rBodyOnlyVars rr
    let evars := rExistVars rr
    have hfi := (hfire_info i).choose_spec
    have hbo_spec := hfi.2.2.1.choose_spec
    refine ⟨r0, List.getElem_mem (hrIdx_lt i), hEv i, ?_, ?_, rfl, ?_, ?_⟩
    · -- Body matched in L
      intro a0 ha0_mem
      have ha_raw := hbo_spec.2.2 (toRawAtom a0) (by rw [hraw_rEv i]; exact List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩)
      let evalB := fun x =>
        if memNat bov x then (bOnlyEv i).getD (idxOfNat bov x) (0, [])
        else (hBirthsEv i).getD (idxOfNat hv x) (0, [])
      have heval_eq : ∀ j : Fin (rs.arity a0.rel),
          valId (((toRawAtom a0).2.map evalB).getD j.val (0, [])) = hEv i (a0.args j) := by
        intro j
        have hj : j.val < (toRawAtom a0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map evalB _ j.val 0 (0, []) hj]
        have harg : (toRawAtom a0).2.getD j.val 0 = a0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        set x := a0.args j
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, ⟨j, rfl⟩⟩
        by_cases hxh : memNat hv x = true
        · have hnb : memNat bov x = false := (memNat_eq_false bov x).mpr (fun hm =>
            ((mem_rBodyOnlyVars_toRaw r0 x).mp hm).2 ((mem_rHeadVars_toRaw r0 x).mp ((memNat_eq_true hv x).mp hxh)))
          simp only [evalB, hEv, hv, bov, rr, r0] at hxh hnb ⊢
          simp [hxh, hnb]
        · have hxbov : memNat bov x = true := (memNat_eq_true bov x).mpr
            ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hxh ((memNat_eq_true hv x).mpr ((mem_rHeadVars_toRaw r0 x).mpr hh))⟩)
          simp only [evalB, hEv, hv, bov, rr, r0] at hxh hxbov ⊢
          simp [hxh, hxbov]
      have hat_eq : (⟨⟨(toRawAtom a0).1, a0.rel.isLt⟩,
          fun j : Fin (rs.arity ⟨(toRawAtom a0).1, a0.rel.isLt⟩) =>
            valId (((toRawAtom a0).2.map evalB).getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) =
          applyAtom (hEv i) a0 := by
        unfold applyAtom; congr 1; funext j; exact heval_eq j
      have hlen_m : ((toRawAtom a0).2.map evalB).length = rs.arity ⟨(toRawAtom a0).1, a0.rel.isLt⟩ := by
        simp [toRawAtom]
      have hevalB_eq : (fun x =>
          if memNat (rBodyOnlyVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x then
            (bOnlyEv i).getD (idxOfNat (rBodyOnlyVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])
          else (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])) = evalB := by
        funext x; dsimp only [evalB, bov, hv, rr, r0]; rw [hraw_rEv i]
      rw [hevalB_eq] at ha_raw
      rcases ha_raw with hD_m | ⟨evS, hevS, evU, hbe, hke, htr, hF_m⟩
      · left; exact hat_eq ▸ hD_from_inD (toRawAtom a0).1 a0.rel.isLt _ hlen_m hD_m
      · right
        obtain ⟨j, hj_eq⟩ := hevOfNat_surj (evS, evU) ⟨hevS, hbe, hke⟩
        refine ⟨j, (htrans_iff j i).mpr (hj_eq.symm ▸ htr), ?_⟩
        have hj1 : (evOfNat j).1 = evS := congrArg Prod.fst hj_eq
        have hj2 : (evOfNat j).2 = evU := congrArg Prod.snd hj_eq
        rw [← hj1, ← hj2] at hF_m
        exact hat_eq ▸ hF_from_inF j (toRawAtom a0).1 a0.rel.isLt _ hlen_m hF_m
    · -- ¬ TriggerSatisfied U r0 (hEv i)
      rintro ⟨h', h'ag, h'head⟩
      -- Every x ∈ evars occurs in some b ∈ r0.head, so h' x = valId p for some valid value birth p
      have hex_birth : ∀ x ∈ evars,
          ∃ p : ℕ × List Bool, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false ∧ h' x = valId p := by
        intro x hx
        obtain ⟨⟨b0, hb0, ⟨idx, hidx⟩⟩, _⟩ := (mem_rExistVars_toRaw r0 x).mp hx
        have hbU := h'head b0 hb0
        rcases hbU with hbD | ⟨j, _, hbF⟩
        · obtain ⟨_, _, _, _, _, _, hargs⟩ := hD_to_inD (applyAtom h' b0) hbD
          obtain ⟨s, u, hs, hbo, hku, _, _, harg⟩ := hargs idx
          exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
        · obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF j (applyAtom h' b0) hbF
          obtain ⟨s, u, hs, hbo, hku, _, harg, _⟩ := hargs idx
          exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
      let exVals : List (ℕ × List Bool) :=
        List.ofFn (fun j : Fin evars.length => (hex_birth (evars.getD j.val 0) (getD_mem_of_lt evars j.isLt 0)).choose)
      apply hfi.2.2.2.1
      refine ⟨exVals, by rw [hraw_rEv i]; simp [exVals, evars, rr, r0], fun j hj => ?_, ?_⟩
      · have hj' : j < evars.length := by simpa [exVals] using hj
        have hgj : exVals.getD j (0, []) = (hex_birth (evars.getD j 0) (getD_mem_of_lt evars hj' 0)).choose := by
          simp [exVals, List.getD_eq_getElem?_getD, hj']
        rw [hgj]
        have hsp := (hex_birth (evars.getD j 0) (getD_mem_of_lt evars hj' 0)).choose_spec
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
      · dsimp only
        intro b hb_raw
        rw [hraw_rEv i] at hb_raw
        simp only [toRawRule, List.mem_map] at hb_raw
        obtain ⟨b0, hb0_mem, rfl⟩ := hb_raw
        let evalU := fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, [])
          else (hBirthsEv i).getD (idxOfNat hv x) (0, [])
        have hevalU_eq : (fun x =>
            if memNat (rExistVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x then
              exVals.getD (idxOfNat (rExistVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])
            else (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])) = evalU := by
          funext x; dsimp only [evalU, evars, hv, rr, r0]; rw [hraw_rEv i]
        rw [hevalU_eq]
        have hevalU_val : ∀ j : Fin (rs.arity b0.rel),
            valId (((toRawAtom b0).2.map evalU).getD j.val (0, [])) = (applyAtom h' b0).args j := by
          intro j
          have hj : j.val < (toRawAtom b0).2.length := by simpa [toRawAtom] using j.isLt
          rw [getD_map evalU _ j.val 0 (0, []) hj]
          have harg : (toRawAtom b0).2.getD j.val 0 = b0.args j := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
          rw [harg]
          set x := b0.args j
          by_cases he : memNat evars x = true
          · simp only [evalU, he, ite_true, applyAtom]
            have hxm := (memNat_eq_true evars x).mp he
            have hix := idxOfNat_lt hxm
            have hgj : exVals.getD (idxOfNat evars x) (0, []) =
                (hex_birth (evars.getD (idxOfNat evars x) 0) (getD_mem_of_lt evars hix 0)).choose := by
              simp [exVals, List.getD_eq_getElem?_getD, hix]
            rw [hgj]
            have hsp := (hex_birth (evars.getD (idxOfNat evars x) 0) (getD_mem_of_lt evars hix 0)).choose_spec.2.2.2
            exact hsp.symm.trans (congrArg h' (getD_idxOfNat hxm))
          · simp only [evalU, he, Bool.false_eq_true, ite_false, applyAtom]
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, ⟨j, rfl⟩⟩
            have hxb : x ∈ bodyVars r0 := by
              by_contra hnb
              exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr ⟨⟨b0, hb0_mem, ⟨j, rfl⟩⟩, hnb⟩))
            rw [h'ag x hxb]
            have hm := (memNat_eq_true hv x).mpr hxh
            simp only [hv, rr, r0] at hm
            simp [hEv, hm, hv, rr, r0]
        rcases h'head b0 hb0_mem with hbD | ⟨j, hne_rt, hbF⟩
        · left
          obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD (applyAtom h' b0) hbD
          refine ⟨w, aIdx, haIdx, hda, hrel, by simpa [toRawAtom, applyAtom] using hlen, fun idx hidx => ?_⟩
          have hj : idx < rs.arity b0.rel := by simpa [toRawAtom] using hidx
          obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs ⟨idx, hj⟩
          have hp_eq : ((toRawAtom b0).2.map evalU).getD idx (0, []) = (s, u) :=
            henc_inj ((hevalU_val ⟨idx, hj⟩).trans hval)
          rw [hp_eq]
          exact ⟨hslot, hbo⟩
        · right
          have hevj := hevOfNat_mem j
          have hspj := hfIdxEv_spec j
          refine ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2,
            fun hrt => hne_rt ((hreflTrans_iff i j).mpr hrt),
            wEv j, hspj.2.2.1, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1, ?_⟩
          rw [hraw_rEv j]
          obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j (applyAtom h' b0) hbF
          have hbrel : b'.rel = b0.rel := hrel_eq.symm
          refine ⟨toRawAtom b', List.mem_map.mpr ⟨b', hb'_mem, rfl⟩, congrArg Fin.val hbrel,
            by simp [toRawAtom, hbrel], fun idx hidx => ?_⟩
          have hj : idx < rs.arity b0.rel := by simpa [toRawAtom] using hidx
          have hj' : idx < rs.arity b'.rel := hbrel.symm ▸ hj
          have harg' : (toRawAtom b').2.getD idx 0 = b'.args ⟨idx, hj'⟩ := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
          rw [harg']
          obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs ⟨idx, hj⟩
          have hp_eq : ((toRawAtom b0).2.map evalU).getD idx (0, []) = (s, u) :=
            henc_inj ((hevalU_val ⟨idx, hj⟩).trans hval)
          rw [hp_eq]
          have hslot' : (firings.getD (fIdxEv j) (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (toRawRule (rEv j))) (b'.args ⟨idx, hj'⟩)) 0 = s := by
            cases b' with | mk brel' bargs' =>
            dsimp at hrel_eq hbrel hslot
            subst hrel_eq
            exact hslot
          exact ⟨hslot', hbo⟩
    · -- Set.InjOn (hEv i) {x | x ∉ bodyVars r0}
      intro x hx y hy heq
      change x ∉ bodyVars r0 at hx
      change y ∉ bodyVars r0 at hy
      have hxbov : memNat bov x = false := (memNat_eq_false bov x).mpr (fun hm => hx ((mem_rBodyOnlyVars_toRaw r0 x).mp hm).1)
      have hybov : memNat bov y = false := (memNat_eq_false bov y).mpr (fun hm => hy ((mem_rBodyOnlyVars_toRaw r0 y).mp hm).1)
      by_cases hxh : memNat hv x = true <;> by_cases hyh : memNat hv y = true
      · simp only [hv, rr, r0] at hxh hyh
        simp only [hEv, hxh, hyh, ite_true] at heq
        have hp_eq := henc_inj heq
        have hxm := (memNat_eq_true hv x).mp hxh
        have hym := (memNat_eq_true hv y).mp hyh
        have hxe : x ∈ evars := (mem_rExistVars_toRaw r0 x).mpr ⟨(mem_rHeadVars_toRaw r0 x).mp hxm, hx⟩
        have hye : y ∈ evars := (mem_rExistVars_toRaw r0 y).mpr ⟨(mem_rHeadVars_toRaw r0 y).mp hym, hy⟩
        have hbx := (hfi.2.1 (idxOfNat hv x) (by rw [hraw_rEv i]; exact idxOfNat_lt hxm)).1
        have hby := (hfi.2.1 (idxOfNat hv y) (by rw [hraw_rEv i]; exact idxOfNat_lt hym)).1
        have hslot_eq : (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat hv x) 0 =
            (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat hv y) 0 := by
          rw [← hbx, ← hby, hp_eq]
        have hnd := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.2.2
        rw [hraw_rEv i] at hnd
        exact (firingExistNodup_iff rr _).mp hnd x hxe y hye hslot_eq
      · exfalso
        simp only [hv, bov, rr, r0] at hxh hyh hybov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_true, ite_false, hybov] at heq
        have hxm := (memNat_eq_true hv x).mp hxh
        have hlt_len : idxOfNat hv x < (hBirthsEv i).length := by rw [hfi.1, hraw_rEv i]; exact idxOfNat_lt hxm
        have hmem_m : valId ((hBirthsEv i).getD (idxOfNat hv x) (0, [])) ∈ (hBirthsEv i).map valId :=
          List.mem_map.mpr ⟨_, getD_mem_of_lt _ hlt_len (0, []), rfl⟩
        have hle := hle_foldr_max _ _ hmem_m
        dsimp only [hv, rr, r0] at hle
        omega
      · exfalso
        simp only [hv, bov, rr, r0] at hxh hyh hxbov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_true, ite_false, hxbov] at heq
        have hym := (memNat_eq_true hv y).mp hyh
        have hlt_len : idxOfNat hv y < (hBirthsEv i).length := by rw [hfi.1, hraw_rEv i]; exact idxOfNat_lt hym
        have hmem_m : valId ((hBirthsEv i).getD (idxOfNat hv y) (0, [])) ∈ (hBirthsEv i).map valId :=
          List.mem_map.mpr ⟨_, getD_mem_of_lt _ hlt_len (0, []), rfl⟩
        have hle := hle_foldr_max _ _ hmem_m
        dsimp only [hv, rr, r0] at hle
        omega
      · simp only [hv, bov, rr, r0] at hxh hyh hxbov hybov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_false, hxbov, hybov] at heq
        omega
    · -- Fresh existential head variables do not occur in U
      intro b0 hb0 x hxb0 hxnB a haU ⟨argIdx, hargIdx⟩
      have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0, hxb0⟩
      have hxe : x ∈ evars := (mem_rExistVars_toRaw r0 x).mpr ⟨⟨b0, hb0, hxb0⟩, hxnB⟩
      have hval_x : hEv i x = valId ((hBirthsEv i).getD (idxOfNat hv x) (0, [])) := by
        have hm := (memNat_eq_true hv x).mpr hxh
        simp only [hv, rr, r0] at hm
        simp only [hEv, hv, rr, r0, hm, ite_true]
      have hnotocc := hfi.2.2.2.2 x (by rw [hraw_rEv i]; exact hxe)
      apply hnotocc
      have hhv_eq : rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], [])) = hv :=
        congrArg rHeadVars (hraw_rEv i)
      have hval_eq : (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, []) =
          (hBirthsEv i).getD (idxOfNat hv x) (0, []) := by rw [hhv_eq]
      dsimp only
      rw [hval_eq]
      rcases haU with haD | ⟨j, hne_rt, haF⟩
      · left
        obtain ⟨w, aIdx, haIdx, hda, _, hlen, hargs⟩ := hD_to_inD a haD
        obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs argIdx
        have hp_eq : (hBirthsEv i).getD (idxOfNat hv x) (0, []) = (s, u) :=
          henc_inj (hval_x.symm.trans (hargIdx.symm.trans hval))
        rw [hp_eq]
        exact ⟨w, hbo, aIdx, haIdx, hda, hslot ▸ getD_mem_of_lt _ (by have := argIdx.isLt; omega) 0⟩
      · right
        obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j a haF
        obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs argIdx
        have hp_eq : (hBirthsEv i).getD (idxOfNat hv x) (0, []) = (s, u) :=
          henc_inj (hval_x.symm.trans (hargIdx.symm.trans hval))
        have hevj := hevOfNat_mem j
        have hspj := hfIdxEv_spec j
        have hf_len := ((mem_allRawFirings k raw.2 _).mp (hf_mem j)).2.2.1
        have hb'_arg_mem : b'.args (hrel_eq ▸ argIdx) ∈ rHeadVars (toRawRule (rEv j)) :=
          (mem_rHeadVars_toRaw (rEv j) _).mpr ⟨b', hb'_mem, ⟨_, rfl⟩⟩
        rw [hp_eq]
        exact ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2,
          fun hrt => hne_rt ((hreflTrans_iff i j).mpr hrt),
          wEv j, hspj.2.2.1, hbo, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1,
          hslot ▸ getD_mem_of_lt _ (by rw [hf_len, hraw_rEv j]; exact idxOfNat_lt hb'_arg_mem) 0⟩
  · -- Model condition
    intro r0 hr0_mem h hbody_T
    obtain ⟨rIdx, hrIdx, rfl⟩ := List.mem_iff_getElem.mp hr0_mem
    let rr := toRawRule (rs.rules[rIdx]'hrIdx)
    let bv := rBodyVars rr
    let evars := rExistVars rr
    have hraw_r : raw.2.getD rIdx ([], []) = rr := toRaw_rules_getD rs hrIdx
    have hbv_birth : ∀ x ∈ bv,
        ∃ p : ℕ × List Bool, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false ∧ h x = valId p := by
      intro x hx
      obtain ⟨a0, ha0, ⟨idx, hidx⟩⟩ := (mem_rBodyVars_toRaw _ x).mp hx
      rcases hbody_T a0 ha0 with haD | ⟨j, _, haF⟩
      · obtain ⟨_, _, _, _, _, _, hargs⟩ := hD_to_inD (applyAtom h a0) haD
        obtain ⟨s, u, hs, hbo, hku, _, _, harg⟩ := hargs idx
        exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
      · obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF j (applyAtom h a0) haF
        obtain ⟨s, u, hs, hbo, hku, _, harg, _⟩ := hargs idx
        exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
    let bVals : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin bv.length => (hbv_birth (bv.getD j.val 0) (getD_mem_of_lt bv j.isLt 0)).choose)
    have hbVals_spec : ∀ j (hj : j < bv.length),
        (bVals.getD j (0, [])).1 < k ∧
        M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false ∧
        h (bv.getD j 0) = valId (bVals.getD j (0, [])) := by
      intro j hj
      have hgj : bVals.getD j (0, []) = (hbv_birth (bv.getD j 0) (getD_mem_of_lt bv hj 0)).choose := by
        simp [bVals, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      exact (hbv_birth (bv.getD j 0) (getD_mem_of_lt bv hj 0)).choose_spec
    have hm := hmodel_cond rIdx (by simpa [raw, toRaw] using hrIdx) bVals (by rw [hraw_r]; simp [bVals, bv])
      (fun j hj => by have h := hbVals_spec j (by simpa [bVals] using hj); exact ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [hraw_r] at hm
    obtain ⟨exVals, hex_len, hex_ok, hhead_sat⟩ := hm (by
      intro a ha_raw
      simp only [rr, toRawRule, List.mem_map] at ha_raw
      obtain ⟨a0, ha0_mem, rfl⟩ := ha_raw
      have hevalB : ∀ j : Fin (rs.arity a0.rel),
          valId (((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD j.val (0, [])) =
          (applyAtom h a0).args j := by
        intro j
        have hj : j.val < (toRawAtom a0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map _ _ j.val 0 (0, []) hj]
        have harg : (toRawAtom a0).2.getD j.val 0 = a0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        have hxm : a0.args j ∈ bv := (mem_rBodyVars_toRaw _ _).mpr ⟨a0, ha0_mem, ⟨j, rfl⟩⟩
        have hsp := (hbVals_spec _ (idxOfNat_lt hxm)).2.2.2
        rw [getD_idxOfNat hxm] at hsp
        simpa [applyAtom] using hsp.symm
      rcases hbody_T a0 ha0_mem with haD | ⟨j, _, haF⟩
      · left
        obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD (applyAtom h a0) haD
        refine ⟨w, aIdx, haIdx, hda, hrel, by simpa [toRawAtom, applyAtom] using hlen, fun idx hidx => ?_⟩
        have hj : idx < rs.arity a0.rel := by simpa [toRawAtom] using hidx
        obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs ⟨idx, hj⟩
        have hp_eq : ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD idx (0, []) = (s, u) :=
          henc_inj ((hevalB ⟨idx, hj⟩).trans hval)
        rw [hp_eq]
        exact ⟨hslot, hbo⟩
      · right
        have hevj := hevOfNat_mem j
        have hspj := hfIdxEv_spec j
        refine ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2, trivial,
          wEv j, hspj.2.2.1, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1, ?_⟩
        dsimp only
        rw [hraw_rEv j]
        obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j (applyAtom h a0) haF
        have hbrel : b'.rel = a0.rel := hrel_eq.symm
        refine ⟨toRawAtom b', List.mem_map.mpr ⟨b', hb'_mem, rfl⟩, congrArg Fin.val hbrel,
          by simp [toRawAtom, hbrel], fun idx hidx => ?_⟩
        have hj : idx < rs.arity a0.rel := by simpa [toRawAtom] using hidx
        have hj' : idx < rs.arity b'.rel := hbrel.symm ▸ hj
        have harg' : (toRawAtom b').2.getD idx 0 = b'.args ⟨idx, hj'⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
        rw [harg']
        obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs ⟨idx, hj⟩
        have hp_eq : ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD idx (0, []) = (s, u) :=
          henc_inj ((hevalB ⟨idx, hj⟩).trans hval)
        rw [hp_eq]
        have hslot' : (firings.getD (fIdxEv j) (0, 0, [])).2.2.getD
            (idxOfNat (rHeadVars (toRawRule (rEv j))) (b'.args ⟨idx, hj'⟩)) 0 = s := by
          cases b' with | mk brel' bargs' =>
          dsimp at hrel_eq hbrel hslot
          subst hrel_eq
          exact hslot
        exact ⟨hslot', hbo⟩)
    let evalH := fun x =>
      if memNat evars x then exVals.getD (idxOfNat evars x) (0, [])
      else bVals.getD (idxOfNat bv x) (0, [])
    let h' : ℕ → ℕ := fun x =>
      if memNat evars x then valId (exVals.getD (idxOfNat evars x) (0, []))
      else h x
    refine ⟨h', fun x hx => ?_, fun b0 hb0_mem => ?_⟩
    · have hne : memNat evars x = false := (memNat_eq_false evars x).mpr (fun hm => ((mem_rExistVars_toRaw _ x).mp hm).2 hx)
      simp [h', hne]
    · have hb_sat := hhead_sat (toRawAtom b0) (List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩)
      have heval_eq : ∀ j : Fin (rs.arity b0.rel),
          valId (((toRawAtom b0).2.map evalH).getD j.val (0, [])) = h' (b0.args j) := by
        intro j
        have hj : j.val < (toRawAtom b0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map evalH _ j.val 0 (0, []) hj]
        have harg : (toRawAtom b0).2.getD j.val 0 = b0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        set x := b0.args j
        by_cases he : memNat evars x = true
        · simp [evalH, h', he]
        · simp only [evalH, h', he, Bool.false_eq_true, ite_false]
          have hxb : x ∈ bv := by
            by_contra hnb
            exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw _ x).mpr
              ⟨⟨b0, hb0_mem, ⟨j, rfl⟩⟩, fun h => hnb ((mem_rBodyVars_toRaw _ x).mpr h)⟩))
          have hsp := (hbVals_spec _ (idxOfNat_lt hxb)).2.2.2
          rw [getD_idxOfNat hxb] at hsp
          exact hsp.symm
      have hat_eq : (⟨⟨(toRawAtom b0).1, b0.rel.isLt⟩,
          fun j : Fin (rs.arity ⟨(toRawAtom b0).1, b0.rel.isLt⟩) =>
            valId (((toRawAtom b0).2.map evalH).getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) =
          applyAtom h' b0 := by
        unfold applyAtom; congr 1; funext j; exact heval_eq j
      have hlen_m : ((toRawAtom b0).2.map evalH).length = rs.arity ⟨(toRawAtom b0).1, b0.rel.isLt⟩ := by
        simp [toRawAtom]
      rcases hb_sat with hD_m | ⟨evS, hevS, evU, hbe, hke, _, hF_m⟩
      · left; exact hat_eq ▸ hD_from_inD (toRawAtom b0).1 b0.rel.isLt _ hlen_m hD_m
      · right
        obtain ⟨j, hj_eq⟩ := hevOfNat_surj (evS, evU) ⟨hevS, hbe, hke⟩
        rw [← hj_eq] at hF_m
        exact ⟨j, trivial, hat_eq ▸ hF_from_inF j (toRawAtom b0).1 b0.rel.isLt _ hlen_m hF_m⟩

lemma h3Target_iff_slotModel {rs : RuleSet} {k : ℕ} :
    H3Target rs k ↔ ∃ M : SlotModel k (toRaw rs), M.Valid :=
  ⟨h3Target_to_slotModel, slotModel_to_h3Target⟩

/-! Part 5: S2S formula builder and semantic equivalence with SlotModel.Valid -/

def fAllN (n : ℕ) (p : S2SProg) : S2SProg :=
  fNeg (fExN n (fNeg p))

def fExSingN : ℕ → ℕ → S2SProg → S2SProg
  | _, 0, p => p
  | ar, n + 1, p => fExSing ar (fExSingN (ar + 1) n p)

def fAllSingN : ℕ → ℕ → S2SProg → S2SProg
  | _, 0, p => p
  | ar, n + 1, p => fAllSing ar (fAllSingN (ar + 1) n p)

def pushSets : List (List Bool → Bool) → (List Bool → ℕ) → (List Bool → ℕ)
  | [], τ => τ
  | X :: Xs, τ => pushSets Xs (pushSet X τ)

lemma testBit_pushSets_shift (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) (i : ℕ) (w : List Bool) :
    (pushSets Xs τ w).testBit (i + Xs.length) = (τ w).testBit i := by
  induction Xs generalizing τ i with
  | nil => simp [pushSets]
  | cons X Xs ih =>
    simp only [pushSets, List.length_cons, ← Nat.add_assoc]
    have h1 := ih (pushSet X τ) (i + 1)
    rw [show i + 1 + Xs.length = i + Xs.length + 1 from by omega] at h1
    rw [h1, testBit_pushSet_succ]

lemma testBit_pushSets_lt (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) {j : ℕ}
    (hj : j < Xs.length) (w : List Bool) :
    (pushSets Xs τ w).testBit (Xs.length - 1 - j) = Xs.getD j (fun _ => false) w := by
  induction Xs generalizing τ j with
  | nil => simp at hj
  | cons X Xs ih =>
    cases j with
    | zero =>
      simp only [pushSets, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero]
      have h := testBit_pushSets_shift Xs (pushSet X τ) 0 w
      rw [Nat.zero_add, testBit_pushSet_zero] at h
      exact h
    | succ m =>
      simp only [pushSets, List.length_cons, List.getD_cons_succ]
      have hm : m < Xs.length := by simp at hj; omega
      have hidx : Xs.length + 1 - 1 - (m + 1) = Xs.length - 1 - m := by omega
      rw [hidx]
      exact ih (pushSet X τ) hm

lemma rep_fExN {p : S2SProg} {k n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (k + n) P) :
    Represents (fExN n p) k (fun τ => ∃ Xs : List (List Bool → Bool), Xs.length = n ∧ P (pushSets Xs τ)) := by
  induction n generalizing k P with
  | zero =>
    refine represents_congr (by simpa [fExN] using hp) (fun τ => ?_)
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨Xs, hl, h⟩; rw [List.eq_nil_of_length_eq_zero hl] at h; exact h
  | succ m ih =>
    have heq : fExN (m + 1) p = fEx (fExN m p) := by
      simp [fExN, fEx, List.replicate_succ', List.append_assoc]
    rw [heq]
    have h1 : Represents (fExN m p) (k + 1) (fun τ => ∃ Xs : List (List Bool → Bool), Xs.length = m ∧ P (pushSets Xs τ)) :=
      ih (by rw [show k + 1 + m = k + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fEx h1) (fun τ => ?_)
    constructor
    · rintro ⟨X, Xs, hl, hP⟩
      exact ⟨X :: Xs, by simp [hl], hP⟩
    · rintro ⟨Xs, hl, hP⟩
      cases Xs with
      | nil => simp at hl
      | cons X Xs' => exact ⟨X, Xs', by simp at hl; omega, hP⟩

lemma rep_fAllN {p : S2SProg} {k n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (k + n) P) :
    Represents (fAllN n p) k (fun τ => ∀ Xs : List (List Bool → Bool), Xs.length = n → P (pushSets Xs τ)) := by
  refine represents_congr (rep_fNeg (rep_fExN (rep_fNeg hp))) (fun τ => ?_)
  push_neg; rfl

lemma rep_fExSingN {p : S2SProg} {ar n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (ar + n) P) :
    Represents (fExSingN ar n p) ar
      (fun τ => ∃ us : List (List Bool), us.length = n ∧ P (pushSets (us.map singSet) τ)) := by
  induction n generalizing ar P with
  | zero =>
    refine represents_congr (by simpa [fExSingN] using hp) (fun τ => ?_)
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨us, hl, h⟩; rw [List.eq_nil_of_length_eq_zero hl] at h; exact h
  | succ m ih =>
    simp only [fExSingN]
    have h1 := ih (ar := ar + 1) (by rw [show ar + 1 + m = ar + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fExSing h1) (fun τ => ?_)
    constructor
    · rintro ⟨u, us, hl, hP⟩; exact ⟨u :: us, by simp [hl], hP⟩
    · rintro ⟨us, hl, hP⟩
      cases us with
      | nil => simp at hl
      | cons u us' => exact ⟨u, us', by simp at hl; omega, hP⟩

lemma rep_fAllSingN {p : S2SProg} {ar n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (ar + n) P) :
    Represents (fAllSingN ar n p) ar
      (fun τ => ∀ us : List (List Bool), us.length = n → P (pushSets (us.map singSet) τ)) := by
  induction n generalizing ar P with
  | zero =>
    refine represents_congr (by simpa [fAllSingN] using hp) (fun τ => ?_)
    constructor
    · intro h us hl; rw [List.eq_nil_of_length_eq_zero hl]; exact h
    · intro h; exact h [] rfl
  | succ m ih =>
    simp only [fAllSingN]
    have h1 := ih (ar := ar + 1) (by rw [show ar + 1 + m = ar + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fAllSing h1) (fun τ => ?_)
    constructor
    · intro h us hl
      cases us with
      | nil => simp at hl
      | cons u us' => exact h u us' (by simp at hl; omega)
    · intro h u us hl; exact h (u :: us) (by simp [hl])

-- Bit layout for SlotModel k raw
def nAtoms (k : ℕ) (raw : RawRuleSet) : ℕ := (allRawAtoms k raw.1).length
def nFirings (k : ℕ) (raw : RawRuleSet) : ℕ := (allRawFirings k raw.2).length
def idxPres (s : ℕ) : ℕ := s
def idxKeep (k s : ℕ) : ℕ := k + s
def idxKind (k s : ℕ) : ℕ := 2 * k + s
def idxEdge (k s₁ s₂ : ℕ) : ℕ := 3 * k + s₁ * k + s₂
def idxDAtom (k aIdx : ℕ) : ℕ := 3 * k + k * k + aIdx
def idxFire (k nA fIdx : ℕ) : ℕ := 3 * k + k * k + nA + fIdx
def baseArity (k : ℕ) (raw : RawRuleSet) : ℕ :=
  3 * k + k * k + nAtoms k raw + nFirings k raw

def slotModelAt (k : ℕ) (raw : RawRuleSet) (off : ℕ) (τ : List Bool → ℕ) : SlotModel k raw where
  pres s w := (τ w).testBit (off + idxPres s)
  keep s w := (τ w).testBit (off + idxKeep k s)
  kind s w := (τ w).testBit (off + idxKind k s)
  edge s₁ s₂ w := (τ w).testBit (off + idxEdge k s₁ s₂)
  dAtom aIdx w := (τ w).testBit (off + idxDAtom k aIdx)
  fire fIdx w := (τ w).testBit (off + idxFire k (nAtoms k raw) fIdx)

lemma slotModelAt_pushSet (k : ℕ) (raw : RawRuleSet) (off : ℕ) (X : List Bool → Bool) (τ : List Bool → ℕ) :
    slotModelAt k raw (off + 1) (pushSet X τ) = slotModelAt k raw off τ := by
  have h : ∀ idx w, (pushSet X τ w).testBit (off + 1 + idx) = (τ w).testBit (off + idx) := by
    intro idx w
    rw [show off + 1 + idx = (off + idx) + 1 from by omega, testBit_pushSet_succ]
  simp only [slotModelAt, h]

lemma slotModelAt_pushSets (k : ℕ) (raw : RawRuleSet) (off : ℕ) (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) :
    slotModelAt k raw (off + Xs.length) (pushSets Xs τ) = slotModelAt k raw off τ := by
  induction Xs generalizing off τ with
  | nil => simp [pushSets]
  | cons X Xs ih =>
    simp only [pushSets, List.length_cons]
    rw [show off + (Xs.length + 1) = (off + 1) + Xs.length from by omega, ih, slotModelAt_pushSet]

-- Singleton tracking predicate
def IsSing (τ : List Bool → ℕ) (i : ℕ) (u : List Bool) : Prop :=
  ∀ w, (τ w).testBit i = true ↔ w = u

lemma isSing_pushSet_zero (u : List Bool) (τ : List Bool → ℕ) :
    IsSing (pushSet (singSet u) τ) 0 u := by
  intro w; rw [testBit_pushSet_zero]; simp [singSet]

lemma isSing_pushSet_succ {τ : List Bool → ℕ} {i : ℕ} {u : List Bool}
    (h : IsSing τ i u) (X : List Bool → Bool) :
    IsSing (pushSet X τ) (i + 1) u := by
  intro w; rw [testBit_pushSet_succ]; exact h w

lemma isSing_pushSets_shift {τ : List Bool → ℕ} {i : ℕ} {u : List Bool}
    (h : IsSing τ i u) (Xs : List (List Bool → Bool)) :
    IsSing (pushSets Xs τ) (i + Xs.length) u := by
  intro w; rw [testBit_pushSets_shift]; exact h w

lemma isSing_pushSets_map {τ : List Bool → ℕ} {us : List (List Bool)} {j : ℕ} (hj : j < us.length) :
    IsSing (pushSets (us.map singSet) τ) (us.length - 1 - j) (us.getD j []) := by
  intro w
  have hj' : j < (us.map singSet).length := by simpa using hj
  have h1 := testBit_pushSets_lt (us.map singSet) τ hj' w
  simp only [List.length_map] at h1
  rw [h1, getD_map singSet us j [] (fun _ => false) hj]
  simp [singSet]

lemma sing_sub_iff {τ : List Bool → ℕ} {i j : ℕ} {u : List Bool} (hu : IsSing τ i u) :
    (∀ w, (τ w).testBit i = true → (τ w).testBit j = true) ↔ (τ u).testBit j = true := by
  constructor
  · intro h; exact h u ((hu u).mpr rfl)
  · intro h w hw; rw [(hu w).mp hw]; exact h

lemma sing_eq_iff {τ : List Bool → ℕ} {i₁ i₂ : ℕ} {u₁ u₂ : List Bool}
    (h1 : IsSing τ i₁ u₁) (h2 : IsSing τ i₂ u₂) :
    (∀ w, (τ w).testBit i₁ = true → (τ w).testBit i₂ = true) ↔ u₁ = u₂ := by
  rw [sing_sub_iff h1, h2 u₁]

lemma sing_prefix_iff {τ : List Bool → ℕ} {i₁ i₂ : ℕ} {u₁ u₂ : List Bool}
    (h1 : IsSing τ i₁ u₁) (h2 : IsSing τ i₂ u₂) :
    (∀ w₂, (τ w₂).testBit i₂ = true → ∃ w₁, (τ w₁).testBit i₁ = true ∧ w₁ <+: w₂) ↔ u₁ <+: u₂ := by
  constructor
  · intro h
    obtain ⟨w₁, hw1, hp⟩ := h u₂ ((h2 u₂).mpr rfl)
    rw [(h1 w₁).mp hw1] at hp; exact hp
  · intro hp w₂ hw2
    rw [(h2 w₂).mp hw2]
    exact ⟨u₁, (h1 u₁).mpr rfl, hp⟩

lemma rep_fStrictPrefix (k u v : ℕ) :
    Represents (fStrictPrefix k u v) k
      (fun τ => (∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) ∧
        ¬ (∀ w, (τ w).testBit u = true → (τ w).testBit v = true)) :=
  rep_fAnd (rep_fPrefix k u v) (rep_fNeg (rep_fSub k u v))

-- MSO macros for SlotModel predicates
def fBorn (k ar off s u : ℕ) : S2SProg :=
  fAnd (fSub ar u (off + idxPres s)) (fNeg (fSub ar u (off + idxKeep k s)))

def fBirthOf (k ar off s u w : ℕ) : S2SProg :=
  fAnd (fBorn k ar off s u)
    (fAnd (fPrefix ar u w)
      (fAllSing ar (fImp
        (fAnd (fStrictPrefix (ar + 1) (u + 1) 0) (fPrefix (ar + 1) 0 (w + 1)))
        (fSub (ar + 1) 0 (off + 1 + idxKeep k s)))))

def fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) s₁ (u₁ + 1) 0)
    (fAnd (fBirthOf k (ar + 1) (off + 1) s₂ (u₂ + 1) 0)
      (fSub (ar + 1) 0 (off + 1 + idxEdge k s₁ s₂))))

def fClosedE (k ar off : ℕ) : S2SProg :=
  -- Assumes bits 0 .. k-1 are Z_{k-1} .. Z_0 (so Z_a is at bit k - 1 - a), and off ≥ k
  fAndList ar ((List.range k).flatMap fun a =>
    (List.range k).map fun b =>
      fAllSing ar (fAllSing (ar + 1) (fImp
        (fAnd (fSub (ar + 2) 1 (k - 1 - a + 2))
          (fDirectE k (ar + 2) (off + 2) a 1 b 0))
        (fSub (ar + 2) 0 (k - 1 - b + 2)))))

def fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fAllN k (fImp
    (fAnd (fSub (ar + k) (u₁ + k) (k - 1 - s₁)) (fClosedE k (ar + k) (off + k)))
    (fSub (ar + k) (u₂ + k) (k - 1 - s₂)))

def fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fAllN k (fImp
    (fAnd
      (fAndList (ar + k) ((List.range k).map fun b =>
        fAllSing (ar + k) (fImp
          (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
          (fSub (ar + k + 1) 0 (k - 1 - b + 1)))))
      (fClosedE k (ar + k) (off + k)))
    (fSub (ar + k) (u₂ + k) (k - 1 - s₂)))

-- Helper: list of bit positions for a list of (slot, bitIdx) pairs
def fInD (k ar off : ℕ) (atoms : List RawAtom) (rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOrList ar ((List.range atoms.length).map fun aIdx =>
    let ra := atoms.getD aIdx (0, [])
    if decide (ra.1 = rel ∧ ra.2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide (ra.2.getD j 0 = (vals.getD j (0, 0)).1))) then
      fExSing ar (fAnd (fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx))
        (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)))
    else fFalse ar)

def fInF (k nA ar off : ℕ) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (evS evU rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOrList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    let r := rules.getD f.2.1 ([], [])
    let hv := rHeadVars r
    if decide (f.1 = evS ∧
        r.2.any (fun b => decide (b.1 = rel ∧ b.2.length = vals.length ∧
          (List.range vals.length).all (fun j =>
            decide (f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, 0)).1))))) then
      fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxFire k nA fIdx))
          (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0))))
    else fFalse ar)

def fEvCond (k ar off mode curS curU evS evU : ℕ) : S2SProg :=
  match mode with
  | 0 => fTrue ar
  | 1 => fTransE k ar off evS evU curS curU
  | _ => fNeg (fReflTransE k ar off curS curU evS evU)

def fInInst (k nA ar off mode curS curU : ℕ)
    (atoms : List RawAtom) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOr (fInD k ar off atoms rel vals)
    (fOrList ar ((List.range k).map fun evS =>
      fExSing ar (fAnd (fBorn k (ar + 1) (off + 1) evS 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxKind k evS))
          (fAnd (fEvCond k (ar + 1) (off + 1) mode curS (curU + 1) evS 0)
            (fInF k nA (ar + 1) (off + 1) rules firings evS 0 rel
              (vals.map fun p => (p.1, p.2 + 1))))))))

def fOccInU (k nA ar off curS curU : ℕ)
    (atoms : List RawAtom) (firings : List (ℕ × ℕ × List ℕ)) (valS valU : ℕ) : S2SProg :=
  fOr
    (fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) valS (valU + 1) 0)
      (fOrList (ar + 1) ((List.range atoms.length).map fun aIdx =>
        if memNat (atoms.getD aIdx (0, [])).2 valS then
          fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx)
        else fFalse (ar + 1)))))
    (fOrList ar ((List.range k).map fun evS =>
      fExSing ar (fAnd (fBorn k (ar + 1) (off + 1) evS 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxKind k evS))
          (fAnd (fNeg (fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0))
            (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) (off + 2) evS 1 0)
              (fAnd (fBirthOf k (ar + 2) (off + 2) valS (valU + 2) 0)
                (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
                  let f := firings.getD fIdx (0, 0, [])
                  if decide (f.1 = evS ∧ memNat f.2.2 valS = true) then
                    fSub (ar + 2) 0 (off + 2 + idxFire k nA fIdx)
                  else fFalse (ar + 2)))))))))))

-- Split SlotModel.Valid S2S body into 4 modular pieces (arity = baseArity k raw, offset = 0)
def fValidStruct (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  let c1 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fIsRoot (ar + 1) 0) (fNeg (fSub (ar + 1) 0 (1 + idxKeep k s)))))
  let c2 := fAndList ar ((List.range k).map fun s =>
    fSub ar (idxKeep k s) (idxPres s))
  let c3 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fAnd
      (fImp (fSucc0 (ar + 1) 0 (1 + idxKeep k s))
        (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
          (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc0 (ar + 1) 0 (1 + idxKind k s)))))
      (fImp (fSucc1 (ar + 1) 0 (1 + idxKeep k s))
        (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
          (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc1 (ar + 1) 0 (1 + idxKind k s)))))))
  let c4 := fAndList ar ((List.range nA).map fun aIdx =>
    fAndList ar ((atoms.getD aIdx (0, [])).2.map fun s =>
      fAnd (fSub ar (idxDAtom k aIdx) (idxPres s))
        (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))))
  let c5 := fAndList ar ((List.range k).flatMap fun s₁ =>
    (List.range k).map fun s₂ =>
      fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₁))
        (fAnd (fSub ar (idxEdge k s₁ s₂) (idxKind k s₁))
          (fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₂))
            (fSub ar (idxEdge k s₁ s₂) (idxKind k s₂)))))
  let c6 := fAndList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    fAnd (fSub ar (idxFire k nA fIdx) (idxPres f.1))
      (fAnd (fSub ar (idxFire k nA fIdx) (idxKind k f.1))
        (fAndList ar (f.2.2.map fun s =>
          fAnd (fSub ar (idxFire k nA fIdx) (idxPres s))
            (fDisjoint ar (idxFire k nA fIdx) (idxKind k s))))))
  let c7 := fAndList ar ((List.range nA).map fun aIdx =>
    fFinite ar (idxDAtom k aIdx))
  fAndList ar [c1, c2, c3, c4, c5, c6, c7]

def fValidEv (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let firings := allRawFirings k raw.2
  let nA := nAtoms k raw
  let ar := baseArity k raw
  let c8 := fOrList ar ((List.range k).map fun s =>
    fEx (fAnd
      (fAllSing (ar + 1) (fIff (fSub (ar + 2) 0 1)
        (fAnd (fBorn k (ar + 2) 2 s 0) (fSub (ar + 2) 0 (2 + idxKind k s)))))
      (fInfinite (ar + 1) 0)))
  let c9 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fAnd
        (fExSing (ar + 1) (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
          if (firings.getD fIdx (0, 0, [])).1 = s then
            fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k nA fIdx))
          else fFalse (ar + 2))))
        (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
          ((List.range firings.length).flatMap fun f₁ =>
            (List.range firings.length).map fun f₂ =>
              if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
                fImp
                  (fAnd (fBirthOf k (ar + 3) 3 s 2 1)
                    (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
                      (fAnd (fSub (ar + 3) 1 (3 + idxFire k nA f₁))
                        (fSub (ar + 3) 0 (3 + idxFire k nA f₂)))))
                  (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
              else fTrue (ar + 3))))))))
  let c10 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fNeg (fTransE k (ar + 1) 1 s 0 s 0))))
  let c11 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fAndList (ar + 1) ((List.range k).map fun s' =>
        fEx (fAnd
          (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
            (fAnd (fBorn k (ar + 3) 3 s' 0)
              (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
                (fTransE k (ar + 3) 3 s' 0 s 2)))))
          (fFinite (ar + 2) 0))))))
  fAndList ar [c8, c9, c10, c11]

def fValidFire (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  fAndList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    let r := raw.2.getD f.2.1 ([], [])
    let hv := rHeadVars r
    let bov := rBodyOnlyVars r
    let evars := rExistVars r
    let nh := hv.length
    let nb := bov.length
    let ne := evars.length
    fAllSing ar (fImp (fSub (ar + 1) 0 (1 + idxFire k nA fIdx))
      (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) 2 f.1 0 1)
        (fExSingN (ar + 2) nh (fAnd
          (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
            fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
          (fAnd
            (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
              fExSingN (ar + 2 + nh) nb (fAnd
                (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                  fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                    (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
                (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                  fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                    (a.2.map fun x =>
                      if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                      else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
            (fAnd
              (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
                fExSingN (ar + 2 + nh) ne (fAnd
                  (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                    fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                      (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                  (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                    fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                      (b.2.map fun x =>
                        if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                        else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
              (fAndList (ar + 2 + nh) (evars.map fun x =>
                fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                  (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x))))))))))))

def fValidModel (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  fAndList ar ((List.range raw.2.length).map fun rIdx =>
    let r := raw.2.getD rIdx ([], [])
    let bv := rBodyVars r
    let evars := rExistVars r
    let nb := bv.length
    let ne := evars.length
    fAndList ar ((allTuples k nb).map fun bSlots =>
      fAllSingN ar nb (fImp
        (fAnd
          (fAndList (ar + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + nb) (r.1.map fun a =>
            fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
              (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
        (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
          fExSingN (ar + nb) ne (fAnd
            (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
              fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
            (fAndList (ar + nb + ne) (r.2.map fun b =>
              fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                (b.2.map fun x =>
                  if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                  else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne))))))))))

def fValidBody (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  fAnd (fValidStruct k raw) (fAnd (fValidEv k raw) (fAnd (fValidFire k raw) (fValidModel k raw)))

def buildS2S (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  fExN (baseArity k raw) (fValidBody k raw)

/-! Part 5B: HasArity + semOf semantic proofs for buildS2S -/

def semOfRaw (p : S2SProg) : (List Bool → ℕ) → Prop :=
  match p.foldl evalStep [] with
  | (_, P) :: _ => P
  | [] => fun _ => False

structure semOf (p : S2SProg) (τ : List Bool → ℕ) : Prop where
  val : semOfRaw p τ

structure HasArity (p : S2SProg) (ar : ℕ) : Prop where
  rep : Represents p ar (semOf p)

lemma hasArity_of_rep {p : S2SProg} {ar : ℕ} {P : (List Bool → ℕ) → Prop}
    (h : Represents p ar P) : HasArity p ar ∧ ∀ τ, semOf p τ ↔ P τ := by
  have hraw : semOfRaw p = P := by
    unfold semOfRaw; rw [h []]
  have hiff : ∀ τ, semOf p τ ↔ P τ := fun τ =>
    ⟨fun hs => hraw ▸ hs.val, fun hp => ⟨hraw.symm ▸ hp⟩⟩
  have hsem : semOf p = P := funext fun τ => propext (hiff τ)
  exact ⟨⟨by rwa [hsem]⟩, hiff⟩

lemma ha_fSub (k i j : ℕ) : HasArity (fSub k i j) k := (hasArity_of_rep (rep_fSub k i j)).1
lemma sem_fSub (k i j : ℕ) (τ) : semOf (fSub k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ w).testBit j = true :=
  (hasArity_of_rep (rep_fSub k i j)).2 τ

lemma ha_fSucc0 (k i j : ℕ) : HasArity (fSucc0 k i j) k := (hasArity_of_rep (rep_fSucc0 k i j)).1
lemma sem_fSucc0 (k i j : ℕ) (τ) : semOf (fSucc0 k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true :=
  (hasArity_of_rep (rep_fSucc0 k i j)).2 τ

lemma ha_fSucc1 (k i j : ℕ) : HasArity (fSucc1 k i j) k := (hasArity_of_rep (rep_fSucc1 k i j)).1
lemma sem_fSucc1 (k i j : ℕ) (τ) : semOf (fSucc1 k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true :=
  (hasArity_of_rep (rep_fSucc1 k i j)).2 τ

lemma ha_fTrue (k : ℕ) : HasArity (fTrue k) k := (hasArity_of_rep (rep_fTrue k)).1
lemma sem_fTrue (k : ℕ) (τ) : semOf (fTrue k) τ ↔ True := (hasArity_of_rep (rep_fTrue k)).2 τ

lemma ha_fFalse (k : ℕ) : HasArity (fFalse k) k := (hasArity_of_rep (rep_fFalse k)).1
lemma sem_fFalse (k : ℕ) (τ) : semOf (fFalse k) τ ↔ False := (hasArity_of_rep (rep_fFalse k)).2 τ

lemma ha_fOr {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fOr p₁ p₂) k :=
  (hasArity_of_rep (rep_fOr h₁.rep h₂.rep)).1
lemma sem_fOr {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fOr p₁ p₂) τ ↔ semOf p₁ τ ∨ semOf p₂ τ := (hasArity_of_rep (rep_fOr h₁.rep h₂.rep)).2 τ

lemma ha_fNeg {p k} (h : HasArity p k) : HasArity (fNeg p) k := (hasArity_of_rep (rep_fNeg h.rep)).1
lemma sem_fNeg {p k} (h : HasArity p k) (τ) : semOf (fNeg p) τ ↔ ¬ semOf p τ :=
  (hasArity_of_rep (rep_fNeg h.rep)).2 τ

lemma ha_fAnd {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fAnd p₁ p₂) k :=
  (hasArity_of_rep (rep_fAnd h₁.rep h₂.rep)).1
lemma sem_fAnd {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fAnd p₁ p₂) τ ↔ semOf p₁ τ ∧ semOf p₂ τ := (hasArity_of_rep (rep_fAnd h₁.rep h₂.rep)).2 τ

lemma ha_fImp {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fImp p₁ p₂) k :=
  (hasArity_of_rep (rep_fImp h₁.rep h₂.rep)).1
lemma sem_fImp {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fImp p₁ p₂) τ ↔ (semOf p₁ τ → semOf p₂ τ) := (hasArity_of_rep (rep_fImp h₁.rep h₂.rep)).2 τ

lemma ha_fIff {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fIff p₁ p₂) k :=
  (hasArity_of_rep (rep_fIff h₁.rep h₂.rep)).1
lemma sem_fIff {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fIff p₁ p₂) τ ↔ (semOf p₁ τ ↔ semOf p₂ τ) := (hasArity_of_rep (rep_fIff h₁.rep h₂.rep)).2 τ

lemma ha_fEx {p k} (h : HasArity p (k + 1)) : HasArity (fEx p) k := (hasArity_of_rep (rep_fEx h.rep)).1
lemma sem_fEx {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fEx p) τ ↔ ∃ X, semOf p (pushSet X τ) := (hasArity_of_rep (rep_fEx h.rep)).2 τ

lemma ha_fAll {p k} (h : HasArity p (k + 1)) : HasArity (fAll p) k := (hasArity_of_rep (rep_fAll h.rep)).1
lemma sem_fAll {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fAll p) τ ↔ ∀ X, semOf p (pushSet X τ) := (hasArity_of_rep (rep_fAll h.rep)).2 τ

lemma ha_fExSing {p k} (h : HasArity p (k + 1)) : HasArity (fExSing k p) k :=
  (hasArity_of_rep (rep_fExSing h.rep)).1
lemma sem_fExSing {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fExSing k p) τ ↔ ∃ u, semOf p (pushSet (singSet u) τ) :=
  (hasArity_of_rep (rep_fExSing h.rep)).2 τ

lemma ha_fAllSing {p k} (h : HasArity p (k + 1)) : HasArity (fAllSing k p) k :=
  (hasArity_of_rep (rep_fAllSing h.rep)).1
lemma sem_fAllSing {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fAllSing k p) τ ↔ ∀ u, semOf p (pushSet (singSet u) τ) :=
  (hasArity_of_rep (rep_fAllSing h.rep)).2 τ

lemma ha_fExN {p k n} (h : HasArity p (k + n)) : HasArity (fExN n p) k :=
  (hasArity_of_rep (rep_fExN h.rep)).1
lemma sem_fExN {p k n} (h : HasArity p (k + n)) (τ) :
    semOf (fExN n p) τ ↔ ∃ Xs : List (List Bool → Bool), Xs.length = n ∧ semOf p (pushSets Xs τ) :=
  (hasArity_of_rep (rep_fExN h.rep)).2 τ

lemma ha_fAllN {p k n} (h : HasArity p (k + n)) : HasArity (fAllN n p) k :=
  (hasArity_of_rep (rep_fAllN h.rep)).1
lemma sem_fAllN {p k n} (h : HasArity p (k + n)) (τ) :
    semOf (fAllN n p) τ ↔ ∀ Xs : List (List Bool → Bool), Xs.length = n → semOf p (pushSets Xs τ) :=
  (hasArity_of_rep (rep_fAllN h.rep)).2 τ

lemma ha_fExSingN {p ar n} (h : HasArity p (ar + n)) : HasArity (fExSingN ar n p) ar :=
  (hasArity_of_rep (rep_fExSingN h.rep)).1
lemma sem_fExSingN {p ar n} (h : HasArity p (ar + n)) (τ) :
    semOf (fExSingN ar n p) τ ↔ ∃ us : List (List Bool), us.length = n ∧ semOf p (pushSets (us.map singSet) τ) :=
  (hasArity_of_rep (rep_fExSingN h.rep)).2 τ

lemma ha_fAllSingN {p ar n} (h : HasArity p (ar + n)) : HasArity (fAllSingN ar n p) ar :=
  (hasArity_of_rep (rep_fAllSingN h.rep)).1
lemma sem_fAllSingN {p ar n} (h : HasArity p (ar + n)) (τ) :
    semOf (fAllSingN ar n p) τ ↔ ∀ us : List (List Bool), us.length = n → semOf p (pushSets (us.map singSet) τ) :=
  (hasArity_of_rep (rep_fAllSingN h.rep)).2 τ

lemma ha_fAndList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) :
    HasArity (fAndList k ps) k := by
  induction ps with
  | nil => exact ha_fTrue k
  | cons p ps ih => exact ha_fAnd (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma sem_fAndList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) (τ) :
    semOf (fAndList k ps) τ ↔ ∀ p ∈ ps, semOf p τ := by
  induction ps with
  | nil => simp [fAndList, sem_fTrue]
  | cons p ps ih =>
    change semOf (fAnd p (fAndList k ps)) τ ↔ ∀ q ∈ p :: ps, semOf q τ
    rw [sem_fAnd (h p (by simp)) (ha_fAndList fun q hq => h q (by simp [hq])),
      ih (fun q hq => h q (by simp [hq]))]
    simp

lemma ha_fOrList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) :
    HasArity (fOrList k ps) k := by
  induction ps with
  | nil => exact ha_fFalse k
  | cons p ps ih => exact ha_fOr (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma sem_fOrList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) (τ) :
    semOf (fOrList k ps) τ ↔ ∃ p ∈ ps, semOf p τ := by
  induction ps with
  | nil => simp [fOrList, sem_fFalse]
  | cons p ps ih =>
    change semOf (fOr p (fOrList k ps)) τ ↔ ∃ q ∈ p :: ps, semOf q τ
    rw [sem_fOr (h p (by simp)) (ha_fOrList fun q hq => h q (by simp [hq])),
      ih (fun q hq => h q (by simp [hq]))]
    simp

private lemma ha_fAndList_nil (k : ℕ) : HasArity (fAndList k []) k := ha_fTrue k

private lemma ha_fAndList_cons {k : ℕ} {p : S2SProg} {ps : List S2SProg}
    (hp : HasArity p k) (hps : HasArity (fAndList k ps) k) :
    HasArity (fAndList k (p :: ps)) k :=
  ha_fAnd hp hps

private lemma sem_fAndList_cons {k : ℕ} {p : S2SProg} {ps : List S2SProg}
    (hp : HasArity p k) (hps : HasArity (fAndList k ps) k) (τ) :
    semOf (fAndList k (p :: ps)) τ ↔ semOf p τ ∧ semOf (fAndList k ps) τ :=
  sem_fAnd hp hps τ

private lemma forall_mem_map_iff {α β : Type*} {l : List α} {f : α → β} {P : β → Prop} :
    (∀ y ∈ l.map f, P y) ↔ ∀ x ∈ l, P (f x) := by
  constructor
  · intro h x hx; exact h (f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx

private lemma exists_mem_map_iff {α β : Type*} {l : List α} {f : α → β} {P : β → Prop} :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by
  constructor
  · rintro ⟨_, hy, hP⟩; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact ⟨x, hx, hP⟩
  · rintro ⟨x, hx, hP⟩; exact ⟨f x, List.mem_map.mpr ⟨x, hx, rfl⟩, hP⟩

private lemma ha_fAndList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) : HasArity (fAndList ar (l.map f)) ar :=
  ha_fAndList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx)

private lemma ha_fOrList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) : HasArity (fOrList ar (l.map f)) ar :=
  ha_fOrList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx)

private lemma ha_fAndList_flatMap {α β : Type*} {ar : ℕ} {l₁ : List α} {l₂ : α → List β} {f : α → β → S2SProg}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂ x, HasArity (f x y) ar) :
    HasArity (fAndList ar (l₁.flatMap fun x => (l₂ x).map fun y => f x y)) ar :=
  ha_fAndList (by
    intro p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact h x hx y hy)

private lemma sem_fAndList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) (τ) :
    semOf (fAndList ar (l.map f)) τ ↔ ∀ x ∈ l, semOf (f x) τ := by
  rw [sem_fAndList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx), forall_mem_map_iff]

private lemma sem_fOrList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) (τ) :
    semOf (fOrList ar (l.map f)) τ ↔ ∃ x ∈ l, semOf (f x) τ := by
  rw [sem_fOrList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx), exists_mem_map_iff]

private lemma sem_fAndList_flatMap {α β : Type*} {ar : ℕ} {l₁ : List α} {l₂ : α → List β} {f : α → β → S2SProg}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂ x, HasArity (f x y) ar) (τ) :
    semOf (fAndList ar (l₁.flatMap fun x => (l₂ x).map fun y => f x y)) τ ↔
      ∀ x ∈ l₁, ∀ y ∈ l₂ x, semOf (f x y) τ := by
  rw [sem_fAndList (by
    intro p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact h x hx y hy)]
  constructor
  · intro hall x hx y hy
    exact hall _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)
  · intro hall p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact hall x hx y hy

private lemma ha_fAndList7 {ar : ℕ} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : S2SProg}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar)
    (h5 : HasArity p₅ ar) (h6 : HasArity p₆ ar) (h7 : HasArity p₇ ar) :
    HasArity (fAndList ar [p₁, p₂, p₃, p₄, p₅, p₆, p₇]) ar :=
  ha_fAndList_cons h1 (ha_fAndList_cons h2 (ha_fAndList_cons h3
    (ha_fAndList_cons h4 (ha_fAndList_cons h5 (ha_fAndList_cons h6 (ha_fAndList_cons h7 (ha_fAndList_nil ar)))))))

private lemma ha_fAndList4 {ar : ℕ} {p₁ p₂ p₃ p₄ : S2SProg}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar) :
    HasArity (fAndList ar [p₁, p₂, p₃, p₄]) ar :=
  ha_fAndList_cons h1 (ha_fAndList_cons h2 (ha_fAndList_cons h3 (ha_fAndList_cons h4 (ha_fAndList_nil ar))))

private lemma sem_fAndList7 {ar : ℕ} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : S2SProg} {τ}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar)
    (h5 : HasArity p₅ ar) (h6 : HasArity p₆ ar) (h7 : HasArity p₇ ar) :
    semOf (fAndList ar [p₁, p₂, p₃, p₄, p₅, p₆, p₇]) τ ↔
      semOf p₁ τ ∧ semOf p₂ τ ∧ semOf p₃ τ ∧ semOf p₄ τ ∧ semOf p₅ τ ∧ semOf p₆ τ ∧ semOf p₇ τ := by
  have ha7 := ha_fAndList_cons h7 (ha_fAndList_nil ar)
  have ha6 := ha_fAndList_cons h6 ha7
  have ha5 := ha_fAndList_cons h5 ha6
  have ha4 := ha_fAndList_cons h4 ha5
  have ha3 := ha_fAndList_cons h3 ha4
  have ha2 := ha_fAndList_cons h2 ha3
  rw [sem_fAndList_cons h1 ha2, sem_fAndList_cons h2 ha3, sem_fAndList_cons h3 ha4,
    sem_fAndList_cons h4 ha5, sem_fAndList_cons h5 ha6, sem_fAndList_cons h6 ha7,
    sem_fAndList_cons h7 (ha_fAndList_nil ar),
    show semOf (fAndList ar []) τ ↔ True from sem_fTrue ar τ, and_true]

private lemma sem_fAndList4 {ar : ℕ} {p₁ p₂ p₃ p₄ : S2SProg} {τ}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar) :
    semOf (fAndList ar [p₁, p₂, p₃, p₄]) τ ↔ semOf p₁ τ ∧ semOf p₂ τ ∧ semOf p₃ τ ∧ semOf p₄ τ := by
  have ha4 := ha_fAndList_cons h4 (ha_fAndList_nil ar)
  have ha3 := ha_fAndList_cons h3 ha4
  have ha2 := ha_fAndList_cons h2 ha3
  rw [sem_fAndList_cons h1 ha2, sem_fAndList_cons h2 ha3, sem_fAndList_cons h3 ha4,
    sem_fAndList_cons h4 (ha_fAndList_nil ar),
    show semOf (fAndList ar []) τ ↔ True from sem_fTrue ar τ, and_true]

lemma ha_fDisjoint (k i j : ℕ) : HasArity (fDisjoint k i j) k := (hasArity_of_rep (rep_fDisjoint k i j)).1
lemma sem_fDisjoint (k i j : ℕ) (τ) :
    semOf (fDisjoint k i j) τ ↔ ∀ w, ¬ ((τ w).testBit i = true ∧ (τ w).testBit j = true) :=
  (hasArity_of_rep (rep_fDisjoint k i j)).2 τ

lemma ha_fIsRoot (k u : ℕ) : HasArity (fIsRoot k u) k := (hasArity_of_rep (rep_fIsRoot k u)).1
lemma sem_fIsRoot (k u : ℕ) (τ) :
    semOf (fIsRoot k u) τ ↔ ∀ w, (τ w).testBit u = true → w = [] :=
  (hasArity_of_rep (rep_fIsRoot k u)).2 τ

lemma ha_fPrefix (k u v : ℕ) : HasArity (fPrefix k u v) k := (hasArity_of_rep (rep_fPrefix k u v)).1
lemma sem_fPrefix (k u v : ℕ) (τ) :
    semOf (fPrefix k u v) τ ↔ ∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂ :=
  (hasArity_of_rep (rep_fPrefix k u v)).2 τ

lemma ha_fStrictPrefix (k u v : ℕ) : HasArity (fStrictPrefix k u v) k :=
  (hasArity_of_rep (rep_fStrictPrefix k u v)).1
lemma sem_fStrictPrefix (k u v : ℕ) (τ) :
    semOf (fStrictPrefix k u v) τ ↔
      (∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) ∧
      ¬ (∀ w, (τ w).testBit u = true → (τ w).testBit v = true) :=
  (hasArity_of_rep (rep_fStrictPrefix k u v)).2 τ

lemma ha_fInfinite (k x : ℕ) : HasArity (fInfinite k x) k := (hasArity_of_rep (rep_fInfinite k x)).1
lemma sem_fInfinite (k x : ℕ) (τ) :
    semOf (fInfinite k x) τ ↔ Set.Infinite {w : List Bool | (τ w).testBit x = true} :=
  (hasArity_of_rep (rep_fInfinite k x)).2 τ

lemma ha_fFinite (k x : ℕ) : HasArity (fFinite k x) k := (hasArity_of_rep (rep_fFinite k x)).1
lemma sem_fFinite (k x : ℕ) (τ) :
    semOf (fFinite k x) τ ↔ Set.Finite {w : List Bool | (τ w).testBit x = true} :=
  (hasArity_of_rep (rep_fFinite k x)).2 τ

-- HasArity + semOf for SlotModel macros
lemma ha_fBorn (k ar off s u : ℕ) : HasArity (fBorn k ar off s u) ar :=
  ha_fAnd (ha_fSub _ _ _) (ha_fNeg (ha_fSub _ _ _))

lemma sem_fBorn (k ar off s u : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) (u₀ : List Bool)
    (hu : IsSing τ u u₀) :
    semOf (fBorn k ar off s u) τ ↔ (slotModelAt k raw off τ).born s u₀ := by
  unfold fBorn
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fNeg (ha_fSub _ _ _)),
    sem_fNeg (ha_fSub _ _ _), sem_fSub, sem_fSub, sing_sub_iff hu, sing_sub_iff hu]
  simp [SlotModel.born, slotModelAt]

lemma ha_fBirthOf (k ar off s u w : ℕ) : HasArity (fBirthOf k ar off s u w) ar :=
  ha_fAnd (ha_fBorn _ _ _ _ _)
    (ha_fAnd (ha_fPrefix _ _ _)
      (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))))

lemma sem_fBirthOf (k ar off s u w : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) (u₀ w₀ : List Bool)
    (hu : IsSing τ u u₀) (hw : IsSing τ w w₀) :
    semOf (fBirthOf k ar off s u w) τ ↔ (slotModelAt k raw off τ).birthOf s u₀ w₀ := by
  unfold fBirthOf
  rw [sem_fAnd (ha_fBorn _ _ _ _ _)
        (ha_fAnd (ha_fPrefix _ _ _) (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _)))),
    sem_fBorn k ar off s u raw τ u₀ hu,
    sem_fAnd (ha_fPrefix _ _ _)
        (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))),
    sem_fPrefix, sing_prefix_iff hu hw,
    sem_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))]
  simp only [SlotModel.birthOf]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun z => ?_
  have hz := isSing_pushSet_zero z τ
  have hu' := isSing_pushSet_succ hu (singSet z)
  have hw' := isSing_pushSet_succ hw (singSet z)
  rw [sem_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _),
    sem_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _),
    sem_fStrictPrefix, sem_fPrefix, sem_fSub,
    sing_prefix_iff hu' hz, sing_eq_iff hu' hz, sing_prefix_iff hz hw', sing_sub_iff hz]
  have hkeep : (pushSet (singSet z) τ z).testBit (off + 1 + idxKeep k s) =
      (slotModelAt k raw off τ).keep s z := by
    rw [show off + 1 + idxKeep k s = (off + idxKeep k s) + 1 from by omega, testBit_pushSet_succ]
    rfl
  rw [hkeep]
  tauto

lemma ha_fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fDirectE k ar off s₁ u₁ s₂ u₂) ar :=
  ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)))

lemma sem_fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fDirectE k ar off s₁ u₁ s₂ u₂) τ ↔ (slotModelAt k raw off τ).directE s₁ u₁₀ s₂ u₂₀ := by
  unfold fDirectE
  rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)))]
  simp only [SlotModel.directE, hs1, hs2, true_and]
  refine exists_congr fun w => ?_
  have hw := isSing_pushSet_zero w τ
  have hu1' := isSing_pushSet_succ hu1 (singSet w)
  have hu2' := isSing_pushSet_succ hu2 (singSet w)
  rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)),
    sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBirthOf k (ar + 1) (off + 1) s₁ (u₁ + 1) 0 raw _ u₁₀ w hu1' hw,
    sem_fBirthOf k (ar + 1) (off + 1) s₂ (u₂ + 1) 0 raw _ u₂₀ w hu2' hw,
    slotModelAt_pushSet, sem_fSub, sing_sub_iff hw]
  have hedge : (pushSet (singSet w) τ w).testBit (off + 1 + idxEdge k s₁ s₂) =
      (slotModelAt k raw off τ).edge s₁ s₂ w := by
    rw [show off + 1 + idxEdge k s₁ s₂ = (off + idxEdge k s₁ s₂) + 1 from by omega, testBit_pushSet_succ]
    rfl
  rw [hedge]

lemma ha_fClosedE (k ar off : ℕ) : HasArity (fClosedE k ar off) ar := by
  unfold fClosedE
  refine ha_fAndList ?_
  intro p hp
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨a, _, b, _, rfl⟩ := hp
  exact ha_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))

lemma sem_fClosedE (k ar off : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fClosedE k ar off) τ ↔
      ∀ a < k, ∀ b < k, ∀ x y : List Bool,
        (τ x).testBit (k - 1 - a) = true →
        (slotModelAt k raw off τ).directE a x b y →
        (τ y).testBit (k - 1 - b) = true := by
  dsimp only [fClosedE]
  rw [sem_fAndList_flatMap fun _ _ _ _ =>
    ha_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun a => imp_congr_right fun ha => forall_congr' fun b => imp_congr_right fun hb => ?_
  rw [sem_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))]
  refine forall_congr' fun x => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _))]
  refine forall_congr' fun y => ?_
  let τ2 := pushSet (singSet y) (pushSet (singSet x) τ)
  have hx : IsSing τ2 1 x := isSing_pushSet_succ (isSing_pushSet_zero x τ) (singSet y)
  have hy : IsSing τ2 0 y := isSing_pushSet_zero y _
  rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _),
    sem_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _),
    sem_fSub, sing_sub_iff hx,
    sem_fDirectE k (ar + 2) (off + 2) a 1 b 0 ha hb raw τ2 x y hx hy,
    sem_fSub, sing_sub_iff hy]
  have hsm : slotModelAt k raw (off + 2) τ2 = slotModelAt k raw off τ := by
    simp only [τ2, show off + 2 = (off + 1) + 1 from rfl, slotModelAt_pushSet]
  have htb : ∀ i w, (τ2 w).testBit (i + 2) = (τ w).testBit i := by
    intro i w; simp only [τ2, testBit_pushSet_succ]
  rw [hsm, htb, htb, and_imp]

lemma ha_fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fReflTransE k ar off s₁ u₁ s₂ u₂) ar :=
  ha_fAllN (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))

lemma sem_fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fReflTransE k ar off s₁ u₁ s₂ u₂) τ ↔
      Relation.ReflTransGen (fun p₁ p₂ => (slotModelAt k raw off τ).directE p₁.1 p₁.2 p₂.1 p₂.2)
        (s₁, u₁₀) (s₂, u₂₀) := by
  classical
  let M := slotModelAt k raw off τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  unfold fReflTransE
  rw [sem_fAllN (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))]
  constructor
  · intro hall
    let Xs : List (List Bool → Bool) :=
      (List.range k).map (fun a w => decide (Relation.ReflTransGen Erel (s₁, u₁₀) (a, w)))
    have hlen : Xs.length = k := by simp [Xs]
    have h1 := hall Xs hlen
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _),
      sem_fSub, sing_sub_iff hu1', sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2'] at h1
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm] at h1
    have hbit : ∀ a < k, ∀ w, (pushSets Xs τ w).testBit (k - 1 - a) =
        decide (Relation.ReflTransGen Erel (s₁, u₁₀) (a, w)) := by
      intro a ha w
      have h := testBit_pushSets_lt Xs τ (by rw [hlen]; exact ha) w
      rw [hlen] at h; rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, ha]
    have hres := h1 ⟨by rw [hbit s₁ hs1]; exact decide_eq_true Relation.ReflTransGen.refl,
      fun a ha b hb x y hxa hdir => by
        rw [hbit a ha] at hxa; rw [hbit b hb]
        exact decide_eq_true ((of_decide_eq_true hxa).tail hdir)⟩
    rw [hbit s₂ hs2] at hres
    exact of_decide_eq_true hres
  · intro hrt Xs hlen
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _),
      sem_fSub, sing_sub_iff hu1', sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2']
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm]
    rintro ⟨hbase, hcl⟩
    have hind : ∀ p, Relation.ReflTransGen Erel (s₁, u₁₀) p → p.1 < k →
        (pushSets Xs τ p.2).testBit (k - 1 - p.1) = true := by
      intro p hp
      induction hp with
      | refl => intro _; exact hbase
      | @tail b c _ hbc ih =>
        intro _
        exact hcl b.1 hbc.1 c.1 hbc.2.1 b.2 c.2 (ih hbc.1) hbc
    exact hind (s₂, u₂₀) hrt hs2

lemma ha_fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fTransE k ar off s₁ u₁ s₂ u₂) ar := by
  unfold fTransE
  refine ha_fAllN (ha_fImp (ha_fAnd (ha_fAndList ?_) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨b, _, rfl⟩ := hp
  exact ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))

set_option maxHeartbeats 1600000 in
lemma sem_fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fTransE k ar off s₁ u₁ s₂ u₂) τ ↔
      Relation.TransGen (fun p₁ p₂ => (slotModelAt k raw off τ).directE p₁.1 p₁.2 p₂.1 p₂.2)
        (s₁, u₁₀) (s₂, u₂₀) := by
  classical
  let M := slotModelAt k raw off τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have ha_base : HasArity (fAndList (ar + k) ((List.range k).map fun b =>
      fAllSing (ar + k) (fImp (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
        (fSub (ar + k + 1) 0 (k - 1 - b + 1))))) (ar + k) := by
    refine ha_fAndList ?_; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨b, _, rfl⟩ := hp; exact ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))
  have hbase_iff : ∀ (Xs : List (List Bool → Bool)), Xs.length = k →
      (semOf (fAndList (ar + k) ((List.range k).map fun b =>
        fAllSing (ar + k) (fImp (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
          (fSub (ar + k + 1) 0 (k - 1 - b + 1))))) (pushSets Xs τ) ↔
       ∀ b < k, ∀ y, M.directE s₁ u₁₀ b y → (pushSets Xs τ y).testBit (k - 1 - b) = true) := by
    intro Xs hlen
    rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))]
    simp only [List.mem_range]
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    refine forall_congr' fun b => imp_congr_right fun hb => ?_
    rw [sem_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))]
    refine forall_congr' fun y => ?_
    have hy : IsSing (pushSet (singSet y) (pushSets Xs τ)) 0 y := isSing_pushSet_zero y _
    have hu1'' : IsSing (pushSet (singSet y) (pushSets Xs τ)) (u₁ + k + 1) u₁₀ := isSing_pushSet_succ hu1' (singSet y)
    rw [sem_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _),
      sem_fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0 hs1 hb raw _ u₁₀ y hu1'' hy,
      slotModelAt_pushSet, hsm, sem_fSub, sing_sub_iff hy, testBit_pushSet_succ]
  unfold fTransE
  rw [sem_fAllN (ha_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _))]
  constructor
  · intro hall
    let Xs : List (List Bool → Bool) :=
      (List.range k).map (fun a w => decide (Relation.TransGen Erel (s₁, u₁₀) (a, w)))
    have hlen : Xs.length = k := by simp [Xs]
    have h1 := hall Xs hlen
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd ha_base (ha_fClosedE _ _ _),
      hbase_iff Xs hlen, sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2'] at h1
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm] at h1
    have hbit : ∀ a < k, ∀ w, (pushSets Xs τ w).testBit (k - 1 - a) =
        decide (Relation.TransGen Erel (s₁, u₁₀) (a, w)) := by
      intro a ha w
      have h := testBit_pushSets_lt Xs τ (by rw [hlen]; exact ha) w
      rw [hlen] at h; rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, ha]
    have hres := h1 ⟨fun b hb y hdir => by rw [hbit b hb]; exact decide_eq_true (Relation.TransGen.single hdir),
      fun a ha b hb x y hxa hdir => by
        rw [hbit a ha] at hxa; rw [hbit b hb]
        exact decide_eq_true ((of_decide_eq_true hxa).tail hdir)⟩
    rw [hbit s₂ hs2] at hres
    exact of_decide_eq_true hres
  · intro htr Xs hlen
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd ha_base (ha_fClosedE _ _ _),
      hbase_iff Xs hlen, sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2']
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm]
    rintro ⟨hbase, hcl⟩
    have hind : ∀ p, Relation.TransGen Erel (s₁, u₁₀) p → (pushSets Xs τ p.2).testBit (k - 1 - p.1) = true := by
      intro p hp
      induction hp with
      | single h => exact hbase _ h.2.1 _ h
      | @tail b c _ hbc ih => exact hcl b.1 hbc.1 c.1 hbc.2.1 b.2 c.2 ih hbc
    exact hind (s₂, u₂₀) htr

-- Now HasArity + semOf for fInD, fInF, fEvCond, fInInst, fOccInU
lemma ha_fInD (k ar off : ℕ) (atoms : List RawAtom) (rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInD k ar off atoms rel vals) ar := by
  unfold fInD
  refine ha_fOrList ?_
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨aIdx, _, rfl⟩ := hp
  split_ifs
  · exact ha_fExSing (ha_fAnd (ha_fSub _ _ _) (ha_fAndList (by
      intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fBirthOf _ _ _ _ _ _)))
  · exact ha_fFalse ar

lemma sem_fInD (k ar off : ℕ) (raw : RawRuleSet) (rel : ℕ)
    (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    semOf (fInD k ar off (allRawAtoms k raw.1) rel vals) τ ↔
      let M := slotModelAt k raw off τ
      let atoms := allRawAtoms k raw.1
      ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length,
          (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1 ∧
          M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
  let M := slotModelAt k raw off τ
  let atoms := allRawAtoms k raw.1
  have haL : HasArity (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)) (ar + 1) :=
    ha_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _
  dsimp only [fInD]
  rw [sem_fOrList_map fun aIdx _ => by
    split_ifs
    · exact ha_fExSing (ha_fAnd (ha_fSub _ _ _) haL)
    · exact ha_fFalse ar]
  simp only [List.mem_range]
  have hcond_iff : ∀ aIdx,
      (decide ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide ((atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, 0)).1))) = true) ↔
      ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1) := by
    intro aIdx
    simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, hlen]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [(hmatch j (hlen.symm ▸ hj)).1]
  have hbody_iff : ∀ aIdx w,
      semOf (fAnd (fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx))
        (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)))
        (pushSet (singSet w) τ) ↔
      M.dAtom aIdx w = true ∧ ∀ j < valNodes.length, M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
    intro aIdx w
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fSub _ _ _) haL, sem_fSub, sing_sub_iff hw,
      sem_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _]
    have hda : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
      rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hda]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hall j hj
      have hjv : j < vals.length := hlen.symm ▸ hj
      have h1 := hall (vals.getD j (0, 0)) (getD_mem_of_lt vals hjv (0, 0))
      have hm := hmatch j hjv
      rw [sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1] at h1
      exact h1
    · intro hall p hp
      obtain ⟨j, hjv, hgj⟩ := exists_idx_of_mem vals hp (0, 0)
      have hm := hmatch j hjv
      rw [← hgj, sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1]
      exact hall j (hlen ▸ hjv)
  constructor
  · rintro ⟨aIdx, haIdx, hsem⟩
    split_ifs at hsem with hc
    · rw [sem_fExSing (ha_fAnd (ha_fSub _ _ _) haL)] at hsem
      obtain ⟨w, hw⟩ := hsem
      obtain ⟨hrel, hal, hargs⟩ := (hcond_iff aIdx).mp hc
      obtain ⟨hda, hbo⟩ := (hbody_iff aIdx w).mp hw
      exact ⟨w, aIdx, haIdx, hda, hrel, hal, fun j hj => ⟨hargs j hj, hbo j hj⟩⟩
    · rw [sem_fFalse] at hsem; exact hsem.elim
  · rintro ⟨w, aIdx, haIdx, hda, hrel, hal, hargs⟩
    refine ⟨aIdx, haIdx, ?_⟩
    have hc : decide ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide ((atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, 0)).1))) = true :=
      (hcond_iff aIdx).mpr ⟨hrel, hal, fun j hj => (hargs j hj).1⟩
    rw [if_pos hc, sem_fExSing (ha_fAnd (ha_fSub _ _ _) haL)]
    exact ⟨w, (hbody_iff aIdx w).mpr ⟨hda, fun j hj => (hargs j hj).2⟩⟩

lemma ha_fInF (k nA ar off : ℕ) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (evS evU rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInF k nA ar off rules firings evS evU rel vals) ar := by
  unfold fInF
  refine ha_fOrList ?_
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨fIdx, _, rfl⟩ := hp
  split_ifs
  · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAndList (by
        intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fBirthOf _ _ _ _ _ _))))
  · exact ha_fFalse ar

lemma sem_fInF (k ar off : ℕ) (raw : RawRuleSet) (evS evU rel : ℕ) (evU₀ : List Bool)
    (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hev : IsSing τ evU evU₀) (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    semOf (fInF k (nAtoms k raw) ar off raw.2 (allRawFirings k raw.2) evS evU rel vals) τ ↔
      let M := slotModelAt k raw off τ
      let firings := allRawFirings k raw.2
      ∃ w, M.birthOf evS evU₀ w ∧ ∃ fIdx < firings.length,
        M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = valNodes.length ∧
          ∀ j < valNodes.length,
            f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (valNodes.getD j (0, [])).1 ∧
            M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
  let M := slotModelAt k raw off τ
  let firings := allRawFirings k raw.2
  have haL : HasArity (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)) (ar + 1) :=
    ha_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _
  dsimp only [fInF]
  rw [sem_fOrList_map fun fIdx _ => by
    split_ifs
    · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))
    · exact ha_fFalse ar]
  simp only [List.mem_range]
  have hcond_iff : ∀ fIdx,
      (decide ((firings.getD fIdx (0, 0, [])).1 = evS ∧
        (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], [])).2.any (fun b =>
          decide (b.1 = rel ∧ b.2.length = vals.length ∧
            (List.range vals.length).all (fun j =>
              decide ((firings.getD fIdx (0, 0, [])).2.2.getD
                (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                (vals.getD j (0, 0)).1)))) = true) = true) ↔
      ((firings.getD fIdx (0, 0, [])).1 = evS ∧
        ∃ b ∈ (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], [])).2,
          b.1 = rel ∧ b.2.length = valNodes.length ∧
          ∀ j < valNodes.length,
            (firings.getD fIdx (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
              (valNodes.getD j (0, [])).1) := by
    intro fIdx
    simp only [decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range, hlen]
    refine and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [(hmatch j (hlen.symm ▸ hj)).1]
  have hbody_iff : ∀ fIdx w,
      semOf (fAnd (fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxFire k (nAtoms k raw) fIdx))
          (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0))))
        (pushSet (singSet w) τ) ↔
      M.birthOf evS evU₀ w ∧ M.fire fIdx w = true ∧
        ∀ j < valNodes.length, M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
    intro fIdx w
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL),
      sem_fAnd (ha_fSub _ _ _) haL,
      sem_fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0 raw _ evU₀ w (isSing_pushSet_succ hev _) hw,
      slotModelAt_pushSet, sem_fSub, sing_sub_iff hw,
      sem_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _]
    have hfi : (pushSet (singSet w) τ w).testBit (off + 1 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
      rw [show off + 1 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 from by omega,
        testBit_pushSet_succ]; rfl
    rw [hfi]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hall j hj
      have hjv : j < vals.length := hlen.symm ▸ hj
      have h1 := hall (vals.getD j (0, 0)) (getD_mem_of_lt vals hjv (0, 0))
      have hm := hmatch j hjv
      rw [sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1] at h1
      exact h1
    · intro hall p hp
      obtain ⟨j, hjv, hgj⟩ := exists_idx_of_mem vals hp (0, 0)
      have hm := hmatch j hjv
      rw [← hgj, sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1]
      exact hall j (hlen ▸ hjv)
  constructor
  · rintro ⟨fIdx, hfIdx, hsem⟩
    split_ifs at hsem with hc
    · rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))] at hsem
      obtain ⟨w, hw⟩ := hsem
      obtain ⟨hf1, b, hb_m, hbrel, hblen, hbargs⟩ := (hcond_iff fIdx).mp hc
      obtain ⟨hbo_ev, hmf, hbo_v⟩ := (hbody_iff fIdx w).mp hw
      exact ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_m, hbrel, hblen, fun j hj => ⟨hbargs j hj, hbo_v j hj⟩⟩
    · rw [sem_fFalse] at hsem; exact hsem.elim
  · rintro ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_m, hbrel, hblen, hbargs⟩
    refine ⟨fIdx, hfIdx, ?_⟩
    have hc := (hcond_iff fIdx).mpr ⟨hf1, b, hb_m, hbrel, hblen, fun j hj => (hbargs j hj).1⟩
    rw [if_pos hc, sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))]
    exact ⟨w, (hbody_iff fIdx w).mpr ⟨hbo_ev, hmf, fun j hj => (hbargs j hj).2⟩⟩

lemma ha_fEvCond (k ar off mode curS curU evS evU : ℕ) :
    HasArity (fEvCond k ar off mode curS curU evS evU) ar := by
  unfold fEvCond
  cases mode with
  | zero => exact ha_fTrue ar
  | succ m =>
    cases m with
    | zero => exact ha_fTransE _ _ _ _ _ _ _
    | succ _ => exact ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _)

lemma ha_fInInst (k nA ar off mode curS curU : ℕ)
    (atoms : List RawAtom) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInInst k nA ar off mode curS curU atoms rules firings rel vals) ar := by
  unfold fInInst
  refine ha_fOr (ha_fInD _ _ _ _ _ _) (ha_fOrList ?_)
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨evS, _, rfl⟩ := hp
  exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
    (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))

set_option maxHeartbeats 1600000 in
lemma sem_fInInst (k ar off mode curS curU : ℕ) (raw : RawRuleSet) (rel : ℕ)
    (curU₀ : List Bool) (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hcur : mode = 0 ∨ (curS < k ∧ IsSing τ curU curU₀))
    (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    let M := slotModelAt k raw off τ
    let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
    let P : (ℕ × List Bool) → Prop :=
      match mode with
      | 0 => fun _ => True
      | 1 => fun ev => Relation.TransGen Erel ev (curS, curU₀)
      | _ => fun ev => ¬ Relation.ReflTransGen Erel (curS, curU₀) ev
    semOf (fInInst k (nAtoms k raw) ar off mode curS curU
      (allRawAtoms k raw.1) raw.2 (allRawFirings k raw.2) rel vals) τ ↔
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length,
          (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1 ∧
          M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w) ∨
      (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
        ∃ w, M.birthOf evS evU w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = valNodes.length ∧
            ∀ j < valNodes.length,
              f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (valNodes.getD j (0, [])).1 ∧
              M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w) := by
  intro M Erel P
  dsimp only [fInInst]
  rw [sem_fOr (ha_fInD _ _ _ _ _ _) (ha_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))),
    sem_fInD k ar off raw rel vals valNodes τ hlen hmatch,
    sem_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))]
  simp only [List.mem_range]
  refine or_congr_right (exists_congr fun evS => and_congr_right fun hevS => ?_)
  rw [sem_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
    (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))]
  refine exists_congr fun evU => ?_
  have hev_s := isSing_pushSet_zero evU τ
  rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _)),
    sem_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _),
    sem_fBorn k (ar + 1) (off + 1) evS 0 raw _ evU hev_s, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hev_s,
    sem_fInF k (ar + 1) (off + 1) raw evS 0 rel evU _ valNodes _ hev_s (by simpa using hlen) (fun j hj => by
      have hj' : j < vals.length := by simpa using hj
      rw [getD_map _ vals j (0, 0) (0, 0) hj']
      exact ⟨(hmatch j hj').1, isSing_pushSet_succ (hmatch j hj').2 _⟩), slotModelAt_pushSet]
  have hkd : (pushSet (singSet evU) τ evU).testBit (off + 1 + idxKind k evS) = M.kind evS evU := by
    rw [show off + 1 + idxKind k evS = (off + idxKind k evS) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  dsimp only [P]
  clear P
  cases mode with
  | zero =>
    exact sem_fTrue (ar + 1) _
  | succ m =>
    cases m with
    | zero =>
      have hc := hcur.resolve_left (by omega)
      exact (sem_fTransE k (ar + 1) (off + 1) evS 0 curS (curU + 1) hevS hc.1 raw (pushSet (singSet evU) τ) evU curU₀
        hev_s (isSing_pushSet_succ hc.2 (singSet evU))).trans (by simp only [slotModelAt_pushSet]; exact Iff.rfl)
    | succ m =>
      have hc := hcur.resolve_left (by omega)
      exact (sem_fNeg (ha_fReflTransE _ _ _ _ _ _ _) _).trans
        (not_congr ((sem_fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0 hc.1 hevS raw (pushSet (singSet evU) τ) curU₀ evU
          (isSing_pushSet_succ hc.2 (singSet evU)) hev_s).trans (by simp only [slotModelAt_pushSet]; exact Iff.rfl)))

lemma ha_fOccInU (k nA ar off curS curU : ℕ)
    (atoms : List RawAtom) (firings : List (ℕ × ℕ × List ℕ)) (valS valU : ℕ) :
    HasArity (fOccInU k nA ar off curS curU atoms firings valS valU) ar := by
  unfold fOccInU
  refine ha_fOr ?_ (ha_fOrList ?_)
  · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList (by
      intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
      split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))
  · intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
    exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList (by
            intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
            split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))

set_option maxHeartbeats 1600000 in
lemma sem_fOccInU (k ar off curS curU : ℕ) (raw : RawRuleSet) (valS valU : ℕ)
    (curU₀ valU₀ : List Bool) (τ : List Bool → ℕ)
    (hcurS : curS < k) (hcurU : IsSing τ curU curU₀) (hvalU : IsSing τ valU valU₀) :
    let M := slotModelAt k raw off τ
    let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
    let atoms := allRawAtoms k raw.1
    let firings := allRawFirings k raw.2
    semOf (fOccInU k (nAtoms k raw) ar off curS curU atoms firings valS valU) τ ↔
      (∃ w, M.birthOf valS valU₀ w ∧ ∃ aIdx < atoms.length,
        M.dAtom aIdx w = true ∧ valS ∈ (atoms.getD aIdx (0, [])).2) ∨
      (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
        ¬ Relation.ReflTransGen Erel (curS, curU₀) (evS, evU) ∧
        ∃ w, M.birthOf evS evU w ∧ M.birthOf valS valU₀ w ∧
        ∃ fIdx < firings.length, M.fire fIdx w = true ∧
          (firings.getD fIdx (0, 0, [])).1 = evS ∧ valS ∈ (firings.getD fIdx (0, 0, [])).2.2) := by
  intro M Erel atoms firings
  dsimp only [fOccInU]
  rw [sem_fOr
    (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))
    (ha_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))]
  refine or_congr ?_ ?_
  · rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))]
    refine exists_congr fun w => ?_
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _),
      sem_fBirthOf k (ar + 1) (off + 1) valS (valU + 1) 0 raw _ valU₀ w (isSing_pushSet_succ hvalU _) hw,
      slotModelAt_pushSet,
      sem_fOrList (by
        intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
        split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)]
    simp only [exists_mem_map_iff, List.mem_range]
    refine and_congr_right fun _ => exists_congr fun aIdx => and_congr_right fun _ => ?_
    constructor
    · intro hsem
      split_ifs at hsem with hm
      · rw [sem_fSub, sing_sub_iff hw] at hsem
        have hda : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
          rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
        exact ⟨hda ▸ hsem, (memNat_eq_true _ _).mp hm⟩
      · rw [sem_fFalse] at hsem; exact hsem.elim
    · rintro ⟨hda, hm⟩
      simp only [(memNat_eq_true _ _).mpr hm, ite_true]
      rw [sem_fSub, sing_sub_iff hw]
      have hda' : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
        rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
      exact hda'.symm ▸ hda
  · rw [sem_fOrList (by
      intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
      exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
        (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
          (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
            (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))]
    simp only [exists_mem_map_iff, List.mem_range]
    refine exists_congr fun evS => and_congr_right fun hevS => ?_
    rw [sem_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
      (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))))))]
    refine exists_congr fun evU => ?_
    have hev := isSing_pushSet_zero evU τ
    rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))))),
      sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))),
      sem_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))),
      sem_fBorn k (ar + 1) (off + 1) evS 0 raw _ evU hev, slotModelAt_pushSet,
      sem_fSub, sing_sub_iff hev,
      sem_fNeg (ha_fReflTransE _ _ _ _ _ _ _),
      sem_fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0 hcurS hevS raw _ curU₀ evU
        (isSing_pushSet_succ hcurU _) hev, slotModelAt_pushSet,
      sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))]
    have hkd : (pushSet (singSet evU) τ evU).testBit (off + 1 + idxKind k evS) = M.kind evS evU := by
      rw [show off + 1 + idxKind k evS = (off + idxKind k evS) + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hkd]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun w => ?_
    let τ2 := pushSet (singSet w) (pushSet (singSet evU) τ)
    have hw := isSing_pushSet_zero w (pushSet (singSet evU) τ)
    have hev2 := isSing_pushSet_succ hev (singSet w)
    have hv := isSing_pushSet_succ (isSing_pushSet_succ hvalU (singSet evU)) (singSet w)
    have hsm2 : slotModelAt k raw (off + 2) τ2 = M := by
      simp only [τ2, show off + 2 = (off + 1) + 1 from rfl, slotModelAt_pushSet, M]
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)),
      sem_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _),
      sem_fBirthOf k (ar + 2) (off + 2) evS 1 0 raw τ2 evU w hev2 hw,
      sem_fBirthOf k (ar + 2) (off + 2) valS (valU + 2) 0 raw τ2 valU₀ w hv hw,
      hsm2,
      sem_fOrList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                      split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)]
    simp only [exists_mem_map_iff, List.mem_range]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun fIdx => and_congr_right fun _ => ?_
    constructor
    · intro hsem
      split_ifs at hsem with hc
      · obtain ⟨hf1, hfm⟩ := of_decide_eq_true hc
        rw [sem_fSub, sing_sub_iff hw] at hsem
        have hfi : (τ2 w).testBit (off + 2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
          simp only [τ2, show off + 2 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
            testBit_pushSet_succ]; rfl
        exact ⟨hfi ▸ hsem, hf1, (memNat_eq_true _ _).mp hfm⟩
      · rw [sem_fFalse] at hsem; exact hsem.elim
    · rintro ⟨hmf, hf1, hfm⟩
      have hc : decide ((firings.getD fIdx (0, 0, [])).1 = evS ∧ memNat (firings.getD fIdx (0, 0, [])).2.2 valS = true) = true :=
        decide_eq_true ⟨hf1, (memNat_eq_true _ _).mpr hfm⟩
      rw [if_pos hc]
      rw [sem_fSub, sing_sub_iff hw]
      have hfi : (τ2 w).testBit (off + 2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
        simp only [τ2, show off + 2 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      exact hfi.symm ▸ hmf

/-! Part 5C: Semantic proofs for fValidStruct, fValidEv, fValidFire, fValidModel, buildS2S -/

-- Helper: zipping slots and nodes of equal length into List (ℕ × List Bool)
lemma exists_list_pair_iff {k n : ℕ} (P : List (ℕ × List Bool) → Prop) :
    (∃ slots ∈ allTuples k n, ∃ us : List (List Bool), us.length = n ∧ P (slots.zip us)) ↔
    (∃ ps : List (ℕ × List Bool), ps.length = n ∧ (∀ j < ps.length, (ps.getD j (0, [])).1 < k) ∧ P ps) := by
  constructor
  · rintro ⟨slots, hsl, us, hus, hP⟩
    obtain ⟨hsl_len, hsl_lt⟩ := (mem_allTuples k n slots).mp hsl
    refine ⟨slots.zip us, by simp [hsl_len, hus], fun j hj => ?_, hP⟩
    have hj' : j < slots.length := by simp [hsl_len, hus] at hj; omega
    have hj2 : j < us.length := by simp [hsl_len, hus] at hj; omega
    have hgz : ((slots.zip us).getD j (0, [])).1 = slots.getD j 0 := by
      rw [getD_of_lt _ (by simp [hsl_len, hus]; omega), getD_of_lt _ hj']
      simp [List.getElem_zip]
    rw [hgz]
    exact hsl_lt _ (getD_mem_of_lt slots hj' 0)
  · rintro ⟨ps, hlen, hlt, hP⟩
    refine ⟨ps.map Prod.fst, (mem_allTuples k n _).mpr ⟨by simp [hlen], fun s hs => ?_⟩,
      ps.map Prod.snd, by simp [hlen], ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem ps hp (0, [])
      have := hlt j hj; rwa [hgj] at this
    · have hzip : (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
        clear hlen hlt hP
        induction ps with
        | nil => rfl
        | cons x xs ih => simp [List.zip_cons_cons, ih]
      rwa [hzip]

lemma forall_list_pair_iff {k n : ℕ} (P : List (ℕ × List Bool) → Prop) :
    (∀ slots ∈ allTuples k n, ∀ us : List (List Bool), us.length = n → P (slots.zip us)) ↔
    (∀ ps : List (ℕ × List Bool), ps.length = n → (∀ j < ps.length, (ps.getD j (0, [])).1 < k) → P ps) := by
  have h := exists_list_pair_iff (k := k) (n := n) (fun ps => ¬ P ps)
  constructor
  · intro hall ps hlen hlt
    by_contra hnp
    obtain ⟨slots, hsl, us, hus, hnp'⟩ := h.mpr ⟨ps, hlen, hlt, hnp⟩
    exact hnp' (hall slots hsl us hus)
  · intro hall slots hsl us hus
    by_contra hnp
    obtain ⟨ps, hlen, hlt, hnp'⟩ := h.mp ⟨slots, hsl, us, hus, hnp⟩
    exact hnp' (hall ps hlen hlt)

lemma getD_zip_eq {slots : List ℕ} {us : List (List Bool)} {j : ℕ}
    (hj1 : j < slots.length) (hj2 : j < us.length) :
    (slots.zip us).getD j (0, []) = (slots.getD j 0, us.getD j []) := by
  rw [getD_of_lt (slots.zip us) (by simp; omega), getD_of_lt slots hj1, getD_of_lt us hj2]
  simp [List.getElem_zip]

-- Helper for all j < n have born and kind = false
lemma sem_valList_ok (k ar off n : ℕ) (raw : RawRuleSet) (slots : List ℕ)
    (us : List (List Bool)) (τ : List Bool → ℕ)
    (hlen_s : slots.length = n) (hlen_u : us.length = n) :
    HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))) (ar + n) ∧
    (semOf (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0))))))
      (pushSets (us.map singSet) τ) ↔
     ∀ j < (slots.zip us).length,
       (slotModelAt k raw off τ).born ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 ∧
       (slotModelAt k raw off τ).kind ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 = false) := by
  have ha : HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))) (ar + n) :=
    ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
                    exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))
  refine ⟨ha, ?_⟩
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
                       exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))]
  simp only [List.mem_map, List.mem_range]
  have hlen_z : (slots.zip us).length = n := by simp [hlen_s, hlen_u]
  have hsm : slotModelAt k raw (off + n) (pushSets (us.map singSet) τ) = slotModelAt k raw off τ := by
    have hml : (us.map singSet).length = n := by simp [hlen_u]
    simpa [hml] using slotModelAt_pushSets k raw off (us.map singSet) τ
  have hstep : ∀ j < n,
      semOf (fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))
        (pushSets (us.map singSet) τ) ↔
      (slotModelAt k raw off τ).born ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 ∧
      (slotModelAt k raw off τ).kind ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 = false := by
    intro j hj
    have hj_s : j < slots.length := hlen_s.symm ▸ hj
    have hj_u : j < us.length := hlen_u.symm ▸ hj
    have hsing : IsSing (pushSets (us.map singSet) τ) (n - 1 - j) (us.getD j []) :=
      hlen_u ▸ isSing_pushSets_map hj_u
    rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)),
      sem_fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j) raw _ (us.getD j []) hsing, hsm,
      sem_fNeg (ha_fSub _ _ _), sem_fSub, sing_sub_iff hsing, getD_zip_eq hj_s hj_u]
    have hkd : (pushSets (us.map singSet) τ (us.getD j [])).testBit (off + n + idxKind k (slots.getD j 0)) =
        (slotModelAt k raw off τ).kind (slots.getD j 0) (us.getD j []) := by
      have : (slotModelAt k raw (off + n) (pushSets (us.map singSet) τ)).kind (slots.getD j 0) (us.getD j []) =
          (slotModelAt k raw off τ).kind (slots.getD j 0) (us.getD j []) := by rw [hsm]
      exact this
    rw [hkd, Bool.not_eq_true]
  rw [hlen_z]
  constructor
  · intro hall j hj; exact (hstep j hj).mp (hall _ ⟨j, hj, rfl⟩)
  · rintro hall _ ⟨j, hj, rfl⟩; exact (hstep j hj).mpr (hall j hj)

private lemma ha_valList_conj (k ar off' n : ℕ) (slots : List ℕ) :
    HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) off' (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off' + idxKind k (slots.getD j 0)))))) (ar + n) :=
  ha_fAndList_map (fun _ _ => ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))

private lemma sem_fValidStruct_c1 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fIsRoot (ar + 1) 0) (fNeg (fSub (ar + 1) 0 (1 + idxKeep k s)))))) τ ↔
      ∀ s < k, (slotModelAt k raw 0 τ).keep s [] = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))]
  constructor
  · intro h
    have h0 := h []
    have hr := isSing_pushSet_zero [] τ
    rw [sem_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)), sem_fIsRoot, sem_fNeg (ha_fSub _ _ _),
      sem_fSub, sing_sub_iff hr] at h0
    have htb : (pushSet (singSet []) τ []).testBit (1 + idxKeep k s) = (slotModelAt k raw 0 τ).keep s [] := by
      rw [show 1 + idxKeep k s = idxKeep k s + 1 from by omega, testBit_pushSet_succ]; simp [slotModelAt]
    rw [htb, Bool.not_eq_true] at h0
    exact h0 (fun w hw => (hr w).mp hw)
  · intro h u
    have hu := isSing_pushSet_zero u τ
    rw [sem_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)), sem_fIsRoot, sem_fNeg (ha_fSub _ _ _),
      sem_fSub, sing_sub_iff hu]
    intro hr
    have hunil : u = [] := hr u ((hu u).mpr rfl)
    subst hunil
    have htb : (pushSet (singSet []) τ []).testBit (1 + idxKeep k s) = (slotModelAt k raw 0 τ).keep s [] := by
      rw [show 1 + idxKeep k s = idxKeep k s + 1 from by omega, testBit_pushSet_succ]; simp [slotModelAt]
    rw [htb, h]; decide

private lemma sem_fValidStruct_c2 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s => fSub ar (idxKeep k s) (idxPres s))) τ ↔
      ∀ s < k, ∀ w, (slotModelAt k raw 0 τ).keep s w = true → (slotModelAt k raw 0 τ).pres s w = true := by
  rw [sem_fAndList_map fun _ _ => ha_fSub _ _ _]
  simp only [List.mem_range, sem_fSub, slotModelAt, Nat.zero_add]

private lemma sem_fValidStruct_c3 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fAnd
        (fImp (fSucc0 (ar + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
            (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc0 (ar + 1) 0 (1 + idxKind k s)))))
        (fImp (fSucc1 (ar + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
            (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc1 (ar + 1) 0 (1 + idxKind k s)))))))) τ ↔
      ∀ s < k, ∀ w (b : Bool), (slotModelAt k raw 0 τ).keep s (w ++ [b]) = true →
        (slotModelAt k raw 0 τ).pres s w = true ∧
        (slotModelAt k raw 0 τ).kind s w = (slotModelAt k raw 0 τ).kind s (w ++ [b]) := by
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fAnd
    (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
    (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fAnd
    (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
    (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))]
  refine forall_congr' fun w => ?_
  have hw := isSing_pushSet_zero w τ
  have hsucc0_s : ∀ j, (∀ z, (pushSet (singSet w) τ z).testBit 0 = true →
      (pushSet (singSet w) τ (z ++ [false])).testBit (1 + j) = true) ↔ (τ (w ++ [false])).testBit j = true := by
    intro j
    constructor
    · intro h; have := h w ((hw w).mpr rfl)
      rwa [show 1 + j = j + 1 from by omega, testBit_pushSet_succ] at this
    · intro h z hz; rw [(hw z).mp hz, show 1 + j = j + 1 from by omega, testBit_pushSet_succ]; exact h
  have hsucc1_s : ∀ j, (∀ z, (pushSet (singSet w) τ z).testBit 0 = true →
      (pushSet (singSet w) τ (z ++ [true])).testBit (1 + j) = true) ↔ (τ (w ++ [true])).testBit j = true := by
    intro j
    constructor
    · intro h; have := h w ((hw w).mpr rfl)
      rwa [show 1 + j = j + 1 from by omega, testBit_pushSet_succ] at this
    · intro h z hz; rw [(hw z).mp hz, show 1 + j = j + 1 from by omega, testBit_pushSet_succ]; exact h
  have hsub_s : ∀ j, (pushSet (singSet w) τ w).testBit (1 + j) = (τ w).testBit j := by
    intro j; rw [show 1 + j = j + 1 from by omega, testBit_pushSet_succ]
  rw [sem_fAnd (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
      (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))),
    sem_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))),
    sem_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _)),
    sem_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)),
    sem_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _),
    sem_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _),
    sem_fSucc0, sem_fSucc0, sem_fSucc1, sem_fSucc1, sem_fSub, sem_fSub,
    sing_sub_iff hw, sing_sub_iff hw, hsub_s, hsub_s, hsucc0_s, hsucc0_s, hsucc1_s, hsucc1_s]
  simp [slotModelAt, Bool.forall_bool]

private lemma sem_fValidStruct_c4 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fAndList ar (((allRawAtoms k raw.1).getD aIdx (0, [])).2.map fun s =>
        fAnd (fSub ar (idxDAtom k aIdx) (idxPres s))
          (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))))) τ ↔
      ∀ aIdx < (allRawAtoms k raw.1).length, ∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true →
        ∀ s ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2,
          (slotModelAt k raw 0 τ).pres s w = true ∧ (slotModelAt k raw 0 τ).kind s w = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  simp only [List.mem_range]
  refine forall_congr' fun aIdx => imp_congr_right fun _ => ?_
  rw [sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  have h4step : ∀ s, semOf (fAnd (fSub ar (idxDAtom k aIdx) (idxPres s)) (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))) τ ↔
      (∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true → (slotModelAt k raw 0 τ).pres s w = true) ∧
      (∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true → (slotModelAt k raw 0 τ).kind s w = false) := fun s => by
    rw [sem_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _), sem_fSub, sem_fDisjoint]
    simp [slotModelAt, not_and, Bool.not_eq_true]
  simp only [h4step]
  constructor
  · intro h w hda s hs; exact ⟨(h s hs).1 w hda, (h s hs).2 w hda⟩
  · intro h s hs; exact ⟨fun w hda => (h w hda s hs).1, fun w hda => (h w hda s hs).2⟩

private lemma sem_fValidStruct_c5 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).flatMap fun s₁ =>
      (List.range k).map fun s₂ =>
        fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₁))
          (fAnd (fSub ar (idxEdge k s₁ s₂) (idxKind k s₁))
            (fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₂))
              (fSub ar (idxEdge k s₁ s₂) (idxKind k s₂)))))) τ ↔
      ∀ s₁ < k, ∀ s₂ < k, ∀ w, (slotModelAt k raw 0 τ).edge s₁ s₂ w = true →
        (slotModelAt k raw 0 τ).pres s₁ w = true ∧ (slotModelAt k raw 0 τ).kind s₁ w = true ∧
        (slotModelAt k raw 0 τ).pres s₂ w = true ∧ (slotModelAt k raw 0 τ).kind s₂ w = true := by
  rw [sem_fAndList_flatMap fun _ _ _ _ =>
    ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s₁ => imp_congr_right fun _ => forall_congr' fun s₂ => imp_congr_right fun _ => ?_
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)),
    sem_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _), sem_fSub, sem_fSub, sem_fSub, sem_fSub]
  simp only [slotModelAt, Nat.zero_add]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ w he; exact ⟨h1 w he, h2 w he, h3 w he, h4 w he⟩
  · intro h; exact ⟨fun w he => (h w he).1, fun w he => (h w he).2.1, fun w he => (h w he).2.2.1, fun w he => (h w he).2.2.2⟩

private lemma sem_fValidStruct_c6 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
      let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
      fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres f.1))
        (fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k f.1))
          (fAndList ar (f.2.2.map fun s =>
            fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
              (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))))))) τ ↔
      ∀ fIdx < (allRawFirings k raw.2).length, ∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true →
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        (slotModelAt k raw 0 τ).pres f.1 w = true ∧ (slotModelAt k raw 0 τ).kind f.1 w = true ∧
        ∀ s ∈ f.2.2, (slotModelAt k raw 0 τ).pres s w = true ∧ (slotModelAt k raw 0 τ).kind s w = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _)
    (ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun fIdx => imp_congr_right fun _ => ?_
  have haL : HasArity (fAndList ar (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.map fun s =>
      fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
        (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s)))) ar :=
    ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) haL), sem_fAnd (ha_fSub _ _ _) haL,
    sem_fSub, sem_fSub,
    sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  have h6step : ∀ s, semOf (fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
        (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))) τ ↔
      (∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true → (slotModelAt k raw 0 τ).pres s w = true) ∧
      (∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true → (slotModelAt k raw 0 τ).kind s w = false) := fun s => by
    rw [sem_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _), sem_fSub, sem_fDisjoint]
    simp [slotModelAt, not_and, Bool.not_eq_true, nAtoms]
  simp only [h6step, slotModelAt, Nat.zero_add, nAtoms]
  constructor
  · rintro ⟨h1, h2, h3⟩ w hf
    exact ⟨h1 w hf, h2 w hf, fun s hs => ⟨(h3 s hs).1 w hf, (h3 s hs).2 w hf⟩⟩
  · intro h
    exact ⟨fun w hf => (h w hf).1, fun w hf => (h w hf).2.1,
      fun s hs => ⟨fun w hf => ((h w hf).2.2 s hs).1, fun w hf => ((h w hf).2.2 s hs).2⟩⟩

private lemma sem_fValidStruct_c7 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fFinite ar (idxDAtom k aIdx))) τ ↔
      ∀ aIdx < (allRawAtoms k raw.1).length, Set.Finite {w | (slotModelAt k raw 0 τ).dAtom aIdx w = true} := by
  rw [sem_fAndList_map fun _ _ => ha_fFinite _ _]
  simp only [List.mem_range, sem_fFinite, slotModelAt, Nat.zero_add]

lemma ha_sem_fValidStruct (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidStruct k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidStruct k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      (∀ s < k, M.keep s [] = false) ∧
      (∀ s < k, ∀ w, M.keep s w = true → M.pres s w = true) ∧
      (∀ s < k, ∀ w (b : Bool), M.keep s (w ++ [b]) = true →
        M.pres s w = true ∧ M.kind s w = M.kind s (w ++ [b])) ∧
      (∀ aIdx < atoms.length, ∀ w, M.dAtom aIdx w = true →
        ∀ s ∈ (atoms.getD aIdx (0, [])).2, M.pres s w = true ∧ M.kind s w = false) ∧
      (∀ s₁ < k, ∀ s₂ < k, ∀ w, M.edge s₁ s₂ w = true →
        M.pres s₁ w = true ∧ M.kind s₁ w = true ∧ M.pres s₂ w = true ∧ M.kind s₂ w = true) ∧
      (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
        let f := firings.getD fIdx (0, 0, [])
        M.pres f.1 w = true ∧ M.kind f.1 w = true ∧
        ∀ s ∈ f.2.2, M.pres s w = true ∧ M.kind s w = false) ∧
      (∀ aIdx < atoms.length, Set.Finite {w | M.dAtom aIdx w = true}) := by
  have ha1 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fIsRoot (baseArity k raw + 1) 0)
        (fNeg (fSub (baseArity k raw + 1) 0 (1 + idxKeep k s)))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))
  have ha2 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fSub (baseArity k raw) (idxKeep k s) (idxPres s))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fSub _ _ _
  have ha3 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fAnd
        (fImp (fSucc0 (baseArity k raw + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (baseArity k raw + 1) 0 (1 + idxPres s))
            (fIff (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)) (fSucc0 (baseArity k raw + 1) 0 (1 + idxKind k s)))))
        (fImp (fSucc1 (baseArity k raw + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (baseArity k raw + 1) 0 (1 + idxPres s))
            (fIff (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)) (fSucc1 (baseArity k raw + 1) 0 (1 + idxKind k s)))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fAnd
      (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
      (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))
  have ha4 : HasArity (fAndList (baseArity k raw) ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fAndList (baseArity k raw) (((allRawAtoms k raw.1).getD aIdx (0, [])).2.map fun s =>
        fAnd (fSub (baseArity k raw) (idxDAtom k aIdx) (idxPres s))
          (fDisjoint (baseArity k raw) (idxDAtom k aIdx) (idxKind k s))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)
  have ha5 : HasArity (fAndList (baseArity k raw) ((List.range k).flatMap fun s₁ =>
      (List.range k).map fun s₂ =>
        fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxPres s₁))
          (fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxKind k s₁))
            (fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxPres s₂))
              (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxKind k s₂)))))) (baseArity k raw) :=
    ha_fAndList_flatMap fun _ _ _ _ =>
      ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))
  have ha6 : HasArity (fAndList (baseArity k raw) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
      let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
      fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres f.1))
        (fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k f.1))
          (fAndList (baseArity k raw) (f.2.2.map fun s =>
            fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
              (fDisjoint (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)))
  have ha7 : HasArity (fAndList (baseArity k raw) ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fFinite (baseArity k raw) (idxDAtom k aIdx))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fFinite _ _
  refine ⟨by dsimp only [fValidStruct]; exact ha_fAndList7 ha1 ha2 ha3 ha4 ha5 ha6 ha7, fun τ => ?_⟩
  dsimp only [fValidStruct]
  exact (sem_fAndList7 ha1 ha2 ha3 ha4 ha5 ha6 ha7).trans
    (and_congr (sem_fValidStruct_c1 k (baseArity k raw) raw τ)
      (and_congr (sem_fValidStruct_c2 k (baseArity k raw) raw τ)
        (and_congr (sem_fValidStruct_c3 k (baseArity k raw) raw τ)
          (and_congr (sem_fValidStruct_c4 k (baseArity k raw) raw τ)
            (and_congr (sem_fValidStruct_c5 k (baseArity k raw) raw τ)
              (and_congr (sem_fValidStruct_c6 k (baseArity k raw) raw τ)
                (sem_fValidStruct_c7 k (baseArity k raw) raw τ)))))))

private lemma sem_fValidEv_c8 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fOrList ar ((List.range k).map fun s =>
      fEx (fAnd
        (fAllSing (ar + 1) (fIff (fSub (ar + 2) 0 1)
          (fAnd (fBorn k (ar + 2) 2 s 0) (fSub (ar + 2) 0 (2 + idxKind k s)))))
        (fInfinite (ar + 1) 0)))) τ ↔
      ∃ s < k, Set.Infinite {u | (slotModelAt k raw 0 τ).born s u ∧ (slotModelAt k raw 0 τ).kind s u = true} := by
  let M := slotModelAt k raw 0 τ
  rw [sem_fOrList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
    (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))]
  simp only [List.mem_range]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [sem_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))]
  constructor
  · rintro ⟨X, hX⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _),
      sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))),
      sem_fInfinite] at hX
    have hset : {w : List Bool | (pushSet X τ w).testBit 0 = true} = {u | M.born s u ∧ M.kind s u = true} := by
      ext u
      have hu := hX.1 u
      have hsing := isSing_pushSet_zero u (pushSet X τ)
      rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)),
        sem_fSub, sing_sub_iff hsing,
        sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBorn k (ar + 2) 2 s 0 raw _ u hsing,
        show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, slotModelAt_pushSet,
        sem_fSub, sing_sub_iff hsing, testBit_pushSet_succ, testBit_pushSet_zero] at hu
      have hkd : (pushSet (singSet u) (pushSet X τ) u).testBit (0 + 1 + 1 + idxKind k s) = M.kind s u := by
        rw [show 0 + 1 + 1 + idxKind k s = (0 + idxKind k s) + 1 + 1 from by omega,
          testBit_pushSet_succ, testBit_pushSet_succ]; rfl
      rw [hkd] at hu
      simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]
      exact hu
    rw [← hset]; exact hX.2
  · intro hinf
    classical
    let X : List Bool → Bool := fun u => decide (M.born s u ∧ M.kind s u = true)
    refine ⟨X, ?_⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _),
      sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))),
      sem_fInfinite]
    refine ⟨fun u => ?_, ?_⟩
    · have hsing := isSing_pushSet_zero u (pushSet X τ)
      rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)),
        sem_fSub, sing_sub_iff hsing,
        sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBorn k (ar + 2) 2 s 0 raw _ u hsing,
        show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, slotModelAt_pushSet,
        sem_fSub, sing_sub_iff hsing, testBit_pushSet_succ, testBit_pushSet_zero]
      have hkd : (pushSet (singSet u) (pushSet X τ) u).testBit (0 + 1 + 1 + idxKind k s) = M.kind s u := by
        rw [show 0 + 1 + 1 + idxKind k s = (0 + idxKind k s) + 1 + 1 from by omega,
          testBit_pushSet_succ, testBit_pushSet_succ]; rfl
      rw [hkd]; simp [X, M]
    · have hset : {w : List Bool | (pushSet X τ w).testBit 0 = true} = {u | M.born s u ∧ M.kind s u = true} := by
        ext u; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]; simp [X]
      rwa [hset]

private lemma sem_fValidEv_c9 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fAnd
          (fExSing (ar + 1) (fOrList (ar + 2) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
            if ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = s then
              fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
            else fFalse (ar + 2))))
          (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
            ((List.range (allRawFirings k raw.2).length).flatMap fun f₁ =>
              (List.range (allRawFirings k raw.2).length).map fun f₂ =>
                if decide (((allRawFirings k raw.2).getD f₁ (0, 0, [])).1 = s ∧
                    ((allRawFirings k raw.2).getD f₂ (0, 0, [])).1 = s) then
                  fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
                    (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
                      (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
                    (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
                else fTrue (ar + 3))))))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let firings := allRawFirings k raw.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
          M.birthOf s u w ∧ M.fire fIdx w = true) ∧
        (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
          (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
          M.birthOf s u w₁ → M.birthOf s u w₂ →
          M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂) := by
  let M := slotModelAt k raw 0 τ
  let firings := allRawFirings k raw.2
  have ha9_ex : ∀ s, HasArity (fExSing (ar + 1) (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
      if (firings.getD fIdx (0, 0, [])).1 = s then
        fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
      else fFalse (ar + 2)))) (ar + 1) := fun s =>
    ha_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _)
  have ha9_un : ∀ s, HasArity (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
      ((List.range firings.length).flatMap fun f₁ => (List.range firings.length).map fun f₂ =>
        if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
          fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
            (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
              (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
            (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
        else fTrue (ar + 3))))) (ar + 1) := fun s =>
    ha_fAllSing (ha_fAllSing (ha_fAndList_flatMap fun _ _ _ _ => by
      split_ifs with h1 h2
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
      · exact ha_fTrue _))
  rw [sem_fAndList_map fun s _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fAnd (ha9_ex s) (ha9_un s)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAnd (ha9_ex s) (ha9_un s)))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAnd (ha9_ex s) (ha9_un s)),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu, sem_fAnd (ha9_ex s) (ha9_un s)]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]
  refine imp_congr_right fun _ => imp_congr_right fun _ => and_congr ?_ ?_
  · rw [sem_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _)]
    refine exists_congr fun w => ?_
    rw [sem_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _]
    simp only [List.mem_range]
    let τ2 := pushSet (singSet w) (pushSet (singSet u) τ)
    have hw := isSing_pushSet_zero w (pushSet (singSet u) τ)
    have hu2 := isSing_pushSet_succ hu (singSet w)
    have hsm2 : slotModelAt k raw 2 τ2 = M := by simp only [τ2, show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    refine exists_congr fun fIdx => and_congr_right fun _ => ?_
    by_cases hfs : (firings.getD fIdx (0, 0, [])).1 = s
    · rw [if_pos hfs, sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBirthOf k (ar + 2) 2 s 1 0 raw τ2 u w hu2 hw, hsm2, sem_fSub, sing_sub_iff hw]
      have hfi : (τ2 w).testBit (2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
        simp only [τ2, show 2 + idxFire k (nAtoms k raw) fIdx = (0 + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      rw [hfi]
      exact ⟨fun h => ⟨hfs, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
    · rw [if_neg hfs, sem_fFalse]
      exact ⟨False.elim, fun h => hfs h.1⟩
  · have ha_inner : ∀ f₁ ∈ List.range firings.length, ∀ f₂ ∈ List.range firings.length,
        HasArity (if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
          fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
            (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
              (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
            (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
        else fTrue (ar + 3)) (ar + 3) := fun _ _ _ _ => by
      split_ifs with h1 h2
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
      · exact ha_fTrue _
    rw [sem_fAllSing (ha_fAllSing (ha_fAndList_flatMap ha_inner))]
    refine forall_congr' fun w₁ => ?_
    rw [sem_fAllSing (ha_fAndList_flatMap ha_inner)]
    refine forall_congr' fun w₂ => ?_
    rw [sem_fAndList_flatMap ha_inner]
    simp only [List.mem_range]
    let τ3 := pushSet (singSet w₂) (pushSet (singSet w₁) (pushSet (singSet u) τ))
    have hw2 : IsSing τ3 0 w₂ := isSing_pushSet_zero w₂ _
    have hw1 : IsSing τ3 1 w₁ := isSing_pushSet_succ (isSing_pushSet_zero w₁ _) (singSet w₂)
    have hu3 : IsSing τ3 2 u := isSing_pushSet_succ (isSing_pushSet_succ hu (singSet w₁)) (singSet w₂)
    have hsm3 : slotModelAt k raw 3 τ3 = M := by
      simp only [τ3, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    refine forall_congr' fun f₁ => imp_congr_right fun _ => forall_congr' fun f₂ => imp_congr_right fun _ => ?_
    change semOf _ τ3 ↔ _
    by_cases hc : (firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s
    · rw [if_pos (decide_eq_true hc)]
      have haC : HasArity (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3)) (ar + 3) := by
        split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _
      rw [sem_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) haC,
        sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _))),
        sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)),
        sem_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _),
        sem_fBirthOf k (ar + 3) 3 s 2 1 raw τ3 u w₁ hu3 hw1,
        sem_fBirthOf k (ar + 3) 3 s 2 0 raw τ3 u w₂ hu3 hw2, hsm3,
        sem_fSub, sing_sub_iff hw1, sem_fSub, sing_sub_iff hw2]
      have hfi1 : (τ3 w₁).testBit (3 + idxFire k (nAtoms k raw) f₁) = M.fire f₁ w₁ := by
        simp only [τ3, show 3 + idxFire k (nAtoms k raw) f₁ = (0 + idxFire k (nAtoms k raw) f₁) + 1 + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      have hfi2 : (τ3 w₂).testBit (3 + idxFire k (nAtoms k raw) f₂) = M.fire f₂ w₂ := by
        simp only [τ3, show 3 + idxFire k (nAtoms k raw) f₂ = (0 + idxFire k (nAtoms k raw) f₂) + 1 + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      rw [hfi1, hfi2]
      by_cases hf12 : f₁ = f₂
      · rw [if_pos hf12, sem_fSub, sing_eq_iff hw1 hw2]
        exact ⟨fun h _ _ hb1 hb2 hf1 hf2 => ⟨h ⟨hb1, hb2, hf1, hf2⟩, hf12⟩,
          fun h ⟨hb1, hb2, hf1, hf2⟩ => (h hc.1 hc.2 hb1 hb2 hf1 hf2).1⟩
      · rw [if_neg hf12, sem_fFalse]
        exact ⟨fun h _ _ hb1 hb2 hf1 hf2 => (h ⟨hb1, hb2, hf1, hf2⟩).elim,
          fun h ⟨hb1, hb2, hf1, hf2⟩ => hf12 (h hc.1 hc.2 hb1 hb2 hf1 hf2).2⟩
    · rw [if_neg (by rw [decide_eq_false hc]; decide), sem_fTrue]
      exact ⟨fun _ h1 h2 => (hc ⟨h1, h2⟩).elim, fun _ => trivial⟩

private lemma sem_fValidEv_c10 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fNeg (fTransE k (ar + 1) 1 s 0 s 0))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u) := by
  let M := slotModelAt k raw 0 τ
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun hs => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu, sem_fNeg (ha_fTransE _ _ _ _ _ _ _),
    sem_fTransE k (ar + 1) 1 s 0 s 0 hs hs raw _ u u hu hu, slotModelAt_pushSet]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]

private lemma sem_fValidEv_c11 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fAndList (ar + 1) ((List.range k).map fun s' =>
          fEx (fAnd
            (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
              (fAnd (fBorn k (ar + 3) 3 s' 0)
                (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
                  (fTransE k (ar + 3) 3 s' 0 s 2)))))
            (fFinite (ar + 2) 0))))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
  let M := slotModelAt k raw 0 τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have ha_inner : ∀ s s', HasArity (fEx (fAnd
      (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
        (fAnd (fBorn k (ar + 3) 3 s' 0) (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
          (fTransE k (ar + 3) 3 s' 0 s 2)))))
      (fFinite (ar + 2) 0))) (ar + 1) := fun _ _ =>
    ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _))
  rw [sem_fAndList_map fun s _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fAndList_map fun s' _ => ha_inner s s'))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun hs => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAndList_map fun s' _ => ha_inner s s'))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAndList_map fun s' _ => ha_inner s s'),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [sem_fAndList_map fun s' _ => ha_inner s s']
  simp only [List.mem_range]
  refine forall_congr' fun s' => imp_congr_right fun hs' => ?_
  rw [sem_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
    (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _))]
  have hiff_Y : ∀ Y : List Bool → Bool,
      semOf (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
        (fAnd (fBorn k (ar + 3) 3 s' 0) (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
          (fTransE k (ar + 3) 3 s' 0 s 2))))) (pushSet Y (pushSet (singSet u) τ)) ↔
      ∀ v, Y v = true ↔ (M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)) := by
    intro Y
    rw [sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))]
    refine forall_congr' fun v => ?_
    let τ3 := pushSet (singSet v) (pushSet Y (pushSet (singSet u) τ))
    have hv : IsSing τ3 0 v := isSing_pushSet_zero v _
    have hu3 : IsSing τ3 2 u := isSing_pushSet_succ (isSing_pushSet_succ hu Y) (singSet v)
    have hsm3 : slotModelAt k raw 3 τ3 = M := by
      simp only [τ3, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))),
      sem_fSub, sing_sub_iff hv,
      sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _)),
      sem_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _),
      sem_fBorn k (ar + 3) 3 s' 0 raw τ3 v hv,
      sem_fSub, sing_sub_iff hv,
      sem_fTransE k (ar + 3) 3 s' 0 s 2 hs' hs raw τ3 v u hv hu3, hsm3]
    have hy : (τ3 v).testBit 1 = Y v := by
      dsimp only [τ3]; rw [show (1 : ℕ) = 0 + 1 from rfl, testBit_pushSet_succ, testBit_pushSet_zero]
    have hkd' : (τ3 v).testBit (3 + idxKind k s') = M.kind s' v := by
      simp only [τ3, show 3 + idxKind k s' = (0 + idxKind k s') + 1 + 1 + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hy, hkd']
  constructor
  · rintro ⟨Y, hY⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _),
      hiff_Y Y, sem_fFinite] at hY
    have hset : {v | (pushSet Y (pushSet (singSet u) τ) v).testBit 0 = true} =
        {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
      ext v; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero, hY.1 v]
    rw [← hset]; exact hY.2
  · intro hfin
    classical
    let Y : List Bool → Bool := fun v => decide (M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u))
    refine ⟨Y, ?_⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _),
      hiff_Y Y, sem_fFinite]
    refine ⟨fun v => by simp [Y], ?_⟩
    have hset : {v | (pushSet Y (pushSet (singSet u) τ) v).testBit 0 = true} =
        {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
      ext v; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]; simp [Y]
    rwa [hset]

lemma ha_sem_fValidEv (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidEv k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidEv k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let firings := allRawFirings k raw.2
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      (∃ s < k, Set.Infinite {u | M.born s u ∧ M.kind s u = true}) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
          M.birthOf s u w ∧ M.fire fIdx w = true) ∧
        (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
          (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
          M.birthOf s u w₁ → M.birthOf s u w₂ →
          M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂)) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u)) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)}) := by
  have ha8 : HasArity (fOrList (baseArity k raw) ((List.range k).map fun s =>
      fEx (fAnd
        (fAllSing (baseArity k raw + 1) (fIff (fSub (baseArity k raw + 2) 0 1)
          (fAnd (fBorn k (baseArity k raw + 2) 2 s 0) (fSub (baseArity k raw + 2) 0 (2 + idxKind k s)))))
        (fInfinite (baseArity k raw + 1) 0)))) (baseArity k raw) :=
    ha_fOrList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))
  have ha9 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fAnd
          (fExSing (baseArity k raw + 1) (fOrList (baseArity k raw + 2) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
            if ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = s then
              fAnd (fBirthOf k (baseArity k raw + 2) 2 s 1 0) (fSub (baseArity k raw + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
            else fFalse (baseArity k raw + 2))))
          (fAllSing (baseArity k raw + 1) (fAllSing (baseArity k raw + 2) (fAndList (baseArity k raw + 3)
            ((List.range (allRawFirings k raw.2).length).flatMap fun f₁ =>
              (List.range (allRawFirings k raw.2).length).map fun f₂ =>
                if decide (((allRawFirings k raw.2).getD f₁ (0, 0, [])).1 = s ∧
                    ((allRawFirings k raw.2).getD f₂ (0, 0, [])).1 = s) then
                  fImp (fAnd (fBirthOf k (baseArity k raw + 3) 3 s 2 1) (fAnd (fBirthOf k (baseArity k raw + 3) 3 s 2 0)
                    (fAnd (fSub (baseArity k raw + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
                      (fSub (baseArity k raw + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
                    (if f₁ = f₂ then fSub (baseArity k raw + 3) 1 0 else fFalse (baseArity k raw + 3))
                else fTrue (baseArity k raw + 3))))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fAnd
        (ha_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _))
        (ha_fAllSing (ha_fAllSing (ha_fAndList_flatMap fun _ _ _ _ => by
          split_ifs with h1 h2
          · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
              (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
          · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
              (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
          · exact ha_fTrue _)))))
  have ha10 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fNeg (fTransE k (baseArity k raw + 1) 1 s 0 s 0))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))
  have ha11 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fAndList (baseArity k raw + 1) ((List.range k).map fun s' =>
          fEx (fAnd
            (fAllSing (baseArity k raw + 2) (fIff (fSub (baseArity k raw + 3) 0 1)
              (fAnd (fBorn k (baseArity k raw + 3) 3 s' 0)
                (fAnd (fSub (baseArity k raw + 3) 0 (3 + idxKind k s'))
                  (fTransE k (baseArity k raw + 3) 3 s' 0 s 2)))))
            (fFinite (baseArity k raw + 2) 0))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fAndList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
        (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _)))))
        (ha_fFinite _ _))))
  refine ⟨by dsimp only [fValidEv]; exact ha_fAndList4 ha8 ha9 ha10 ha11, fun τ => ?_⟩
  dsimp only [fValidEv]
  exact (sem_fAndList4 ha8 ha9 ha10 ha11).trans
    (and_congr (sem_fValidEv_c8 k (baseArity k raw) raw τ)
      (and_congr (sem_fValidEv_c9 k (baseArity k raw) raw τ)
        (and_congr (sem_fValidEv_c10 k (baseArity k raw) raw τ)
          (sem_fValidEv_c11 k (baseArity k raw) raw τ))))

lemma list_eq_zip_snd {slots : List ℕ} {ps : List (ℕ × List Bool)}
    (hlen : ps.length = slots.length)
    (hfst : ∀ j < slots.length, (ps.getD j (0, [])).1 = slots.getD j 0) :
    slots.zip (ps.map Prod.snd) = ps := by
  apply List.ext_getElem
  · simp [hlen]
  · intro j h1 h2
    have hjs : j < slots.length := by simp [hlen] at h1; exact h1
    have hjp : j < ps.length := h2
    have hgz := getD_zip_eq (slots := slots) (us := ps.map Prod.snd) hjs (by simpa using hjp)
    rw [getD_of_lt _ h1, getD_of_lt _ hjs] at hgz
    have hgetp : ps[j]'hjp = ps.getD j (0, []) := (getD_of_lt ps hjp (0, [])).symm
    rw [hgz, getD_map Prod.snd ps j (0, []) [] hjp, hgetp]
    rw [← getD_of_lt slots hjs 0]
    exact Prod.ext (hfst j hjs).symm rfl

set_option maxHeartbeats 1600000 in
lemma ha_sem_fValidFire (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidFire k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidFire k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
            ∀ j < vals.length, f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
              M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inInst := fun (P : (ℕ × List Bool) → Prop) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧ inF (evS, evU) rel vals
      let occInInst := fun (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool) =>
        (∃ w, M.birthOf val.1 val.2 w ∧ ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧ val.1 ∈ (atoms.getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M.birthOf evS evU w ∧ M.birthOf val.1 val.2 w ∧
          ∃ fIdx < firings.length, M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
            val.1 ∈ (firings.getD fIdx (0, 0, [])).2.2)
      ∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ evU, M.birthOf f.1 evU w ∧
        ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
          (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
            M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
          let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
          (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
            (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
              M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
              M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
            let evalB := fun x =>
              if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
              else evalHead x
            ∀ a ∈ r.1, inInst (fun ev => Relation.TransGen Erel ev (f.1, evU)) a.1 (a.2.map evalB)) ∧
          (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
            (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
              M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
              M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
            let evalU := fun x =>
              if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
              else evalHead x
            ∀ b ∈ r.2, inInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) b.1 (b.2.map evalU)) ∧
          (∀ x ∈ rExistVars r, ¬ occInInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) (evalHead x)) := by
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  have ha_one : ∀ fIdx,
      let f := firings.getD fIdx (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      let bov := rBodyOnlyVars r
      let evars := rExistVars r
      let nh := hv.length
      let nb := bov.length
      let ne := evars.length
      HasArity
        (fAllSing ar (fImp (fSub (ar + 1) 0 (1 + idxFire k nA fIdx))
          (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) 2 f.1 0 1)
            (fExSingN (ar + 2) nh (fAnd
              (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
                fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
              (fAnd
                (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
                  fExSingN (ar + 2 + nh) nb (fAnd
                    (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                      fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                        (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
                    (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                      fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                        (a.2.map fun x =>
                          if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                          else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
                (fAnd
                  (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
                    fExSingN (ar + 2 + nh) ne (fAnd
                      (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                        fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                          (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                      (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                        fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                          (b.2.map fun x =>
                            if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
                  (fAndList (ar + 2 + nh) (evars.map fun x =>
                    fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                      (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))))))))))) ar := by
    intro fIdx
    refine ha_fAllSing (ha_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
      (ha_fExSingN (ha_fAnd
        (ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _))
        (ha_fAnd
          (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd
                            (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                             exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                            (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))
          (ha_fAnd
            (ha_fNeg (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                                     exact ha_fExSingN (ha_fAnd
                                       (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                        exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                       (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))))
            (ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))))))))))
  have ha_all : HasArity (fValidFire k raw) ar := by
    unfold fValidFire
    exact ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨fIdx, _, rfl⟩ := hp; exact ha_one fIdx)
  refine ⟨ha_all, fun τ => ?_⟩
  let M := slotModelAt k raw 0 τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  unfold fValidFire
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨fIdx, _, rfl⟩ := hp; exact ha_one fIdx)]
  simp only [forall_mem_map_iff, List.mem_range]
  refine forall_congr' fun fIdx => imp_congr_right fun hfIdx => ?_
  have hf_sp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt firings hfIdx (0, 0, []))
  let f := firings.getD fIdx (0, 0, [])
  let r := raw.2.getD f.2.1 ([], [])
  let hv := rHeadVars r
  let bov := rBodyOnlyVars r
  let evars := rExistVars r
  let nh := hv.length
  let nb := bov.length
  let ne := evars.length
  have hf1_lt : f.1 < k := hf_sp.1
  have hf2_len : f.2.2.length = nh := hf_sp.2.2.1
  have ha_hb : HasArity (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
      fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1))) (ar + 2 + nh) :=
    ha_fAndList_map (fun _ _ => ha_fBirthOf _ _ _ _ _ _)
  have ha_b : HasArity (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
      fExSingN (ar + 2 + nh) nb (fAnd
        (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
          fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
            (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
        (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
          fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
            (a.2.map fun x =>
              if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb))))))) (ar + 2 + nh) :=
    ha_fOrList_map (fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))
  have ha_u : HasArity (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
      fExSingN (ar + 2 + nh) ne (fAnd
        (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
          fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
            (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
        (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
          fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
            (b.2.map fun x =>
              if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)))))))) (ar + 2 + nh) :=
    ha_fNeg (ha_fOrList_map (fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))
  have ha_f : HasArity (fAndList (ar + 2 + nh) (evars.map fun x =>
      fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
        (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))) (ar + 2 + nh) :=
    ha_fAndList_map (fun _ _ => ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))
  have ha_body := ha_fAnd ha_hb (ha_fAnd ha_b (ha_fAnd ha_u ha_f))
  rw [sem_fAllSing (ha_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))))]
  refine forall_congr' fun w => ?_
  have hw := isSing_pushSet_zero w τ
  rw [sem_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))), sem_fSub, sing_sub_iff hw]
  have hfi : (pushSet (singSet w) τ w).testBit (1 + idxFire k nA fIdx) = M.fire fIdx w := by
    rw [show 1 + idxFire k nA fIdx = (0 + idxFire k nA fIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hfi]
  refine imp_congr_right fun _ => ?_
  rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))]
  refine exists_congr fun evU => ?_
  let τ2 := pushSet (singSet evU) (pushSet (singSet w) τ)
  have hev2 : IsSing τ2 0 evU := isSing_pushSet_zero evU _
  have hw2 : IsSing τ2 1 w := isSing_pushSet_succ hw (singSet evU)
  have hsm2 : slotModelAt k raw 2 τ2 = M := by simp only [τ2, show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, M]
  rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body),
    sem_fBirthOf k (ar + 2) 2 f.1 0 1 raw τ2 evU w hev2 hw2, hsm2]
  refine and_congr_right fun _ => ?_
  rw [sem_fExSingN ha_body]
  -- Show correspondence between hUs : List (List Bool) of length nh and hBirths = f.2.2.zip hUs
  have hbody_eq : ∀ (hUs : List (List Bool)), hUs.length = nh →
      let τh := pushSets (hUs.map singSet) τ2
      let hBirths := f.2.2.zip hUs
      semOf (fAnd
        (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
          fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
        (fAnd
          (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
            fExSingN (ar + 2 + nh) nb (fAnd
              (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                  (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
              (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                  (a.2.map fun x =>
                    if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                    else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
          (fAnd
            (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
              fExSingN (ar + 2 + nh) ne (fAnd
                (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                  fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                    (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                  fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                    (b.2.map fun x =>
                      if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                      else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
            (fAndList (ar + 2 + nh) (evars.map fun x =>
              fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x))))))) τh ↔
      ((∀ j < nh, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
          M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
       let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
       (∃ bOnly : List (ℕ × List Bool), bOnly.length = nb ∧
         (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
           M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
           M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
         let evalB := fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else evalHead x
         ∀ a ∈ r.1,
           (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
             (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
             ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
               M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w') ∨
           (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
             Relation.TransGen Erel (evS, evU') (f.1, evU) ∧
             ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
               (firings.getD fIdx' (0, 0, [])).1 = evS ∧
               ∃ b ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                 b.1 = a.1 ∧ b.2.length = (a.2.map evalB).length ∧
                 ∀ j < (a.2.map evalB).length,
                   (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                     ((a.2.map evalB).getD j (0, [])).1 ∧
                   M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w')) ∧
       (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = ne ∧
         (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
           M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
           M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
         let evalU := fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else evalHead x
         ∀ b ∈ r.2,
           (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
             (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalU).length ∧
             ∀ j < (b.2.map evalU).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
               M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w') ∨
           (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
             ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
             ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
               (firings.getD fIdx' (0, 0, [])).1 = evS ∧
               ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                 b'.1 = b.1 ∧ b'.2.length = (b.2.map evalU).length ∧
                 ∀ j < (b.2.map evalU).length,
                   (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                     ((b.2.map evalU).getD j (0, [])).1 ∧
                   M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w')) ∧
       (∀ x ∈ evars, ¬ ((∃ w', M.birthOf (evalHead x).1 (evalHead x).2 w' ∧ ∃ aIdx < atoms.length,
           M.dAtom aIdx w' = true ∧ (evalHead x).1 ∈ (atoms.getD aIdx (0, [])).2) ∨
         (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
           ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
           ∃ w', M.birthOf evS evU' w' ∧ M.birthOf (evalHead x).1 (evalHead x).2 w' ∧
           ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧ (firings.getD fIdx' (0, 0, [])).1 = evS ∧
             (evalHead x).1 ∈ (firings.getD fIdx' (0, 0, [])).2.2)))) := by
    intro hUs hhUs τh hBirths
    have hml : (hUs.map singSet).length = nh := by simp [hhUs]
    have hsmh : slotModelAt k raw (2 + nh) τh = M := by
      simpa [τh, hml, hsm2] using slotModelAt_pushSets k raw 2 (hUs.map singSet) τ2
    have hw_h : IsSing τh (nh + 1) w := by
      simpa [τh, hml, Nat.add_comm] using isSing_pushSets_shift hw2 (hUs.map singSet)
    have hev_h : IsSing τh nh evU := by
      simpa [τh, hml] using isSing_pushSets_shift hev2 (hUs.map singSet)
    have hh_sing : ∀ j < nh, IsSing τh (nh - 1 - j) (hUs.getD j []) := fun j hj =>
      hhUs ▸ isSing_pushSets_map (hhUs.symm ▸ hj)
    have ha_hb : HasArity (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
        fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1))) (ar + 2 + nh) :=
      ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _)
    have ha_b : HasArity (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
        fExSingN (ar + 2 + nh) nb (fAnd
          (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
            fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
              (a.2.map fun x =>
                if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb))))))) (ar + 2 + nh) :=
      ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                     exact ha_fExSingN (ha_fAnd
                       (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                        exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                       (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))
    have ha_u : HasArity (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
        fExSingN (ar + 2 + nh) ne (fAnd
          (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
            fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
              (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
          (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
            fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
              (b.2.map fun x =>
                if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)))))))) (ar + 2 + nh) :=
      ha_fNeg (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                              exact ha_fExSingN (ha_fAnd
                                (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                 exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))
    have ha_f : HasArity (fAndList (ar + 2 + nh) (evars.map fun x =>
        fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
          (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))) (ar + 2 + nh) :=
      ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))
    rw [sem_fAnd ha_hb (ha_fAnd ha_b (ha_fAnd ha_u ha_f)),
      sem_fAnd ha_b (ha_fAnd ha_u ha_f), sem_fAnd ha_u ha_f]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · -- hBirths match f.2.2 and birthOf at w
      rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _)]
      simp only [forall_mem_map_iff, List.mem_range]
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [sem_fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1) raw τh (hUs.getD j []) w (hh_sing j hj) hw_h,
        hsmh, getD_zip_eq (hf2_len.symm ▸ hj) (hhUs.symm ▸ hj)]
      simp
    · -- Body matched in L
      rw [sem_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PbF : List (ℕ × List Bool) → Prop := fun bOnly =>
        (∀ j < bOnly.length, M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
        ∀ a ∈ r.1,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
            ∀ j < (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
            Relation.TransGen Erel (evS, evU') (f.1, evU) ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b.1 = a.1 ∧ b.2.length = (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
                ∀ j < (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                    ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                    ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun bSlots => and_congr_right fun hbS => ?_).trans ((exists_list_pair_iff PbF).trans ?_)
      · obtain ⟨hbs_len, _⟩ := (mem_allTuples k nb bSlots).mp hbS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun bUs => and_congr_right fun hbU => ?_
        dsimp only [PbF]
        have hok := sem_valList_ok k (ar + 2 + nh) (2 + nh) nb raw bSlots bUs τh hbs_len hbU
        rw [sem_fAnd hok.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hok.2, hsmh,
          sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun ha_m => ?_
        let τb := pushSets (bUs.map singSet) τh
        have hmlb : (bUs.map singSet).length = nb := by simp [hbU]
        have hsmb : slotModelAt k raw (2 + nh + nb) τb = M := by
          simpa [τb, hmlb, hsmh] using slotModelAt_pushSets k raw (2 + nh) (bUs.map singSet) τh
        have hev_b : IsSing τb (nh + nb) evU := hmlb ▸ isSing_pushSets_shift hev_h (bUs.map singSet)
        have hmatch : ∀ j < (a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).length,
            (((a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).getD j (0, 0)).1 =
             ((a.2.map fun x => if memNat bov x then (bSlots.zip bUs).getD (idxOfNat bov x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1) ∧
            IsSing τb ((a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).getD j (0, 0)).2
              ((a.2.map fun x => if memNat bov x then (bSlots.zip bUs).getD (idxOfNat bov x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hja : j < a.2.length := by simpa using hj
          rw [getD_map _ a.2 j 0 (0, 0) hja, getD_map _ a.2 j 0 (0, []) hja]
          set x := a.2.getD j 0
          have hxm_a : x ∈ a.2 := getD_mem_of_lt a.2 hja 0
          by_cases hbx : memNat bov x = true
          · simp only [hbx, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true bov x).mp hbx)
            rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
            exact ⟨rfl, hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)⟩
          · simp only [hbx, Bool.false_eq_true, ite_false]
            have hxbv : x ∈ rBodyVars r := (mem_atomListVars r.1 x).mpr ⟨a, ha_m, hxm_a⟩
            have hxhv : x ∈ hv := by
              by_contra hnh
              exact hbx ((memNat_eq_true bov x).mpr (List.mem_filter.mpr ⟨hxbv, by simp [memNat_eq_false]; exact hnh⟩))
            have hix := idxOfNat_lt hxhv
            rw [getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
            exact ⟨rfl, hmlb ▸ isSing_pushSets_shift (hh_sing _ hix) (bUs.map singSet)⟩
        simpa [hsmb, nAtoms] using sem_fInInst k (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) raw a.1 evU _ _ τb
          (Or.inr ⟨hf1_lt, hev_b⟩) (by simp) hmatch
      · refine exists_congr fun bOnly => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
    · -- Head NOT satisfied in U
      rw [sem_fNeg (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))]
      refine not_congr ?_
      rw [sem_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PeF : List (ℕ × List Bool) → Prop := fun exVals =>
        (∀ j < exVals.length, M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
            ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
            ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
                ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun eSlots => and_congr_right fun heS => ?_).trans ((exists_list_pair_iff PeF).trans ?_)
      · obtain ⟨hes_len, _⟩ := (mem_allTuples k ne eSlots).mp heS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun eUs => and_congr_right fun heU => ?_
        dsimp only [PeF]
        have hok := sem_valList_ok k (ar + 2 + nh) (2 + nh) ne raw eSlots eUs τh hes_len heU
        rw [sem_fAnd hok.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hok.2, hsmh,
          sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun hb_m => ?_
        let τe := pushSets (eUs.map singSet) τh
        have hmle : (eUs.map singSet).length = ne := by simp [heU]
        have hsme : slotModelAt k raw (2 + nh + ne) τe = M := by
          simpa [τe, hmle, hsmh] using slotModelAt_pushSets k raw (2 + nh) (eUs.map singSet) τh
        have hev_e : IsSing τe (nh + ne) evU := hmle ▸ isSing_pushSets_shift hev_h (eUs.map singSet)
        have hmatch : ∀ j < (b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).length,
            (((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).getD j (0, 0)).1 =
             ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1) ∧
            IsSing τe ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).getD j (0, 0)).2
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hjb : j < b.2.length := by simpa using hj
          rw [getD_map _ b.2 j 0 (0, 0) hjb, getD_map _ b.2 j 0 (0, []) hjb]
          set x := b.2.getD j 0
          have hxm_b : x ∈ b.2 := getD_mem_of_lt b.2 hjb 0
          by_cases hex : memNat evars x = true
          · simp only [hex, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true evars x).mp hex)
            rw [getD_zip_eq (hes_len.symm ▸ hix) (heU.symm ▸ hix)]
            exact ⟨rfl, heU ▸ isSing_pushSets_map (heU.symm ▸ hix)⟩
          · simp only [hex, Bool.false_eq_true, ite_false]
            have hxhv : x ∈ hv := (mem_atomListVars r.2 x).mpr ⟨b, hb_m, hxm_b⟩
            have hix := idxOfNat_lt hxhv
            rw [getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
            exact ⟨rfl, hmle ▸ isSing_pushSets_shift (hh_sing _ hix) (eUs.map singSet)⟩
        simpa [hsme, nAtoms] using sem_fInInst k (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) raw b.1 evU _ _ τe
          (Or.inr ⟨hf1_lt, hev_e⟩) (by simp) hmatch
      · refine exists_congr fun exVals => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
    · -- Fresh existential vars do not occur in U
      rw [sem_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))]
      simp only [forall_mem_map_iff]
      refine forall_congr' fun x => imp_congr_right fun hx => ?_
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hocc := sem_fOccInU k (ar + 2 + nh) (2 + nh) f.1 nh raw (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)
          evU (hUs.getD (idxOfNat hv x) []) τh hf1_lt hev_h (hh_sing _ hix)
      dsimp only at hocc
      rw [sem_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _)]
      refine not_congr ?_
      have hocc' : semOf (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
          (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)) τh ↔ _ := hocc
      rw [hocc', hsmh, getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
  constructor
  · rintro ⟨hUs, hhUs, hsem⟩
    exact ⟨f.2.2.zip hUs, by rw [List.length_zip, hf2_len, hhUs, min_self], (hbody_eq hUs hhUs).mp hsem⟩
  · rintro ⟨hBirths, hblen, hrest⟩
    have hblen' : hBirths.length = nh := hblen
    have hzip : f.2.2.zip (hBirths.map Prod.snd) = hBirths :=
      list_eq_zip_snd (hblen'.trans hf2_len.symm) (fun j hj => (hrest.1 j (by change j < nh; rw [← hf2_len]; exact hj)).1)
    refine ⟨hBirths.map Prod.snd, by simp [hblen'], (hbody_eq (hBirths.map Prod.snd) (by simp [hblen'])).mpr ?_⟩
    rwa [hzip]

set_option maxHeartbeats 1600000 in
lemma ha_sem_fValidModel (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidModel k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidModel k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
            ∀ j < vals.length, f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
              M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inInst := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ True ∧ inF (evS, evU) rel vals
      ∀ rIdx < raw.2.length,
        let r := raw.2.getD rIdx ([], [])
        ∀ bVals : List (ℕ × List Bool), bVals.length = (rBodyVars r).length →
          (∀ j < bVals.length, (bVals.getD j (0, [])).1 < k ∧
            M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
            M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
          let evalB := fun x => bVals.getD (idxOfNat (rBodyVars r) x) (0, [])
          (∀ a ∈ r.1, inInst a.1 (a.2.map evalB)) →
          ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
            (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
              M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
              M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
            let evalH := fun x =>
              if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
              else evalB x
            ∀ b ∈ r.2, inInst b.1 (b.2.map evalH) := by
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  have ha_one : ∀ rIdx,
      let r := raw.2.getD rIdx ([], [])
      let bv := rBodyVars r
      let evars := rExistVars r
      let nb := bv.length
      let ne := evars.length
      HasArity (fAndList ar ((allTuples k nb).map fun bSlots =>
        fAllSingN ar nb (fImp
          (fAnd
            (fAndList (ar + nb) ((List.range nb).map fun j =>
              fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
                (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
            (fAndList (ar + nb) (r.1.map fun a =>
              fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
                (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
          (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
            fExSingN (ar + nb) ne (fAnd
              (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
                fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                  (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
              (fAndList (ar + nb + ne) (r.2.map fun b =>
                fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                  (b.2.map fun x =>
                    if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                    else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)))))))))) ar := by
    intro rIdx
    refine ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                           exact ha_fAllSingN (ha_fImp
                             (ha_fAnd
                               (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                               (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))
                             (ha_fOrList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
                                             exact ha_fExSingN (ha_fAnd
                                               (ha_fAndList (by intro z hz; simp only [List.mem_map, List.mem_range] at hz; obtain ⟨_, _, rfl⟩ := hz
                                                                exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                               (ha_fAndList (by intro z hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))))
  have ha_all : HasArity (fValidModel k raw) ar := by
    unfold fValidModel
    exact ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨rIdx, _, rfl⟩ := hp; exact ha_one rIdx)
  refine ⟨ha_all, fun τ => ?_⟩
  let M := slotModelAt k raw 0 τ
  unfold fValidModel
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨rIdx, _, rfl⟩ := hp; exact ha_one rIdx)]
  simp only [forall_mem_map_iff, List.mem_range]
  refine forall_congr' fun rIdx => imp_congr_right fun hrIdx => ?_
  let r := raw.2.getD rIdx ([], [])
  let bv := rBodyVars r
  let evars := rExistVars r
  let nb := bv.length
  let ne := evars.length
  rw [sem_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                       exact ha_fAllSingN (ha_fImp
                         (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
                         (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))]
  simp only [forall_mem_map_iff]
  let Pb : List (ℕ × List Bool) → Prop := fun bVals =>
    ((∀ j < bVals.length, M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
      let evalB := fun x => bVals.getD (idxOfNat bv x) (0, [])
      (∀ a ∈ r.1,
        (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
          (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
          ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
            M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w') ∨
        (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
          ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
            (firings.getD fIdx' (0, 0, [])).1 = evS ∧
            ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
              b'.1 = a.1 ∧ b'.2.length = (a.2.map evalB).length ∧
              ∀ j < (a.2.map evalB).length,
                (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                  ((a.2.map evalB).getD j (0, [])).1 ∧
                M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w')) →
      ∃ exVals : List (ℕ × List Bool), exVals.length = ne ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalH := fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else evalB x
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalH).length ∧
            ∀ j < (b.2.map evalH).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalH).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map evalH).getD j (0, [])).1 ((b.2.map evalH).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map evalH).length ∧
                ∀ j < (b.2.map evalH).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map evalH).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map evalH).getD j (0, [])).1 ((b.2.map evalH).getD j (0, [])).2 w'))
  have hinner : ∀ bSlots ∈ allTuples k nb, ∀ bUs : List (List Bool), bUs.length = nb →
      (semOf (fImp
        (fAnd
          (fAndList (ar + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + nb) (r.1.map fun a =>
            fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
              (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
        (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
          fExSingN (ar + nb) ne (fAnd
            (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
              fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
            (fAndList (ar + nb + ne) (r.2.map fun b =>
              fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                (b.2.map fun x =>
                  if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                  else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne))))))))
        (pushSets (bUs.map singSet) τ) ↔ Pb (bSlots.zip bUs)) := by
    intro bSlots hbS bUs hbU
    dsimp only [Pb]
    obtain ⟨hbs_len, _⟩ := (mem_allTuples k nb bSlots).mp hbS
    let τb := pushSets (bUs.map singSet) τ
    have hmlb : (bUs.map singSet).length = nb := by simp [hbU]
    have hsmb : slotModelAt k raw nb τb = M := by
      simpa [τb, hmlb, M] using slotModelAt_pushSets k raw 0 (bUs.map singSet) τ
    have hokB := sem_valList_ok k ar 0 nb raw bSlots bUs τ hbs_len hbU
    simp only [Nat.zero_add] at hokB
    rw [sem_fImp
        (ha_fAnd hokB.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
        (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
      sem_fAnd hokB.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hokB.2, and_imp]
    refine imp_congr_right fun _ => imp_congr ?_ ?_
    · rw [sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [forall_mem_map_iff]
      refine forall_congr' fun a => imp_congr_right fun ha_m => ?_
      have hmatch : ∀ j < (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).length,
          ((a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).getD j (0, 0)).1 =
            ((a.2.map fun x => (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
          IsSing τb ((a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).getD j (0, 0)).2
            ((a.2.map fun x => (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 := by
        intro j hj
        have hja : j < a.2.length := by simpa using hj
        rw [getD_map _ a.2 j 0 (0, 0) hja, getD_map _ a.2 j 0 (0, []) hja]
        have hxbv : a.2.getD j 0 ∈ bv := (mem_atomListVars r.1 _).mpr ⟨a, ha_m, getD_mem_of_lt a.2 hja 0⟩
        have hix := idxOfNat_lt hxbv
        rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
        exact ⟨rfl, hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)⟩
      simpa [hsmb, nAtoms] using sem_fInInst k (ar + nb) nb 0 0 0 raw a.1 [] _ _ τb (Or.inl rfl) (by simp) hmatch
    · rw [sem_fOrList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PeM : List (ℕ × List Bool) → Prop := fun exVals =>
        (∀ j < exVals.length, M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length ∧
            ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1
                ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length ∧
                ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun eSlots => and_congr_right fun heS => ?_).trans ((exists_list_pair_iff PeM).trans ?_)
      · obtain ⟨hes_len, _⟩ := (mem_allTuples k ne eSlots).mp heS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun eUs => and_congr_right fun heU => ?_
        dsimp only [PeM]
        have hokE := sem_valList_ok k (ar + nb) nb ne raw eSlots eUs τb hes_len heU
        rw [sem_fAnd hokE.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hokE.2, hsmb,
          sem_fAndList (by intro z hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun hb_m => ?_
        let τe := pushSets (eUs.map singSet) τb
        have hmle : (eUs.map singSet).length = ne := by simp [heU]
        have hsme : slotModelAt k raw (nb + ne) τe = M := by
          simpa [τe, hmle, hsmb] using slotModelAt_pushSets k raw nb (eUs.map singSet) τb
        have hmatch : ∀ j < (b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
            else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).length,
            ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).getD j (0, 0)).1 =
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
                else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
            IsSing τe ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).getD j (0, 0)).2
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
                else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hjb : j < b.2.length := by simpa using hj
          rw [getD_map _ b.2 j 0 (0, 0) hjb, getD_map _ b.2 j 0 (0, []) hjb]
          set x := b.2.getD j 0
          have hxm_b : x ∈ b.2 := getD_mem_of_lt b.2 hjb 0
          by_cases hex : memNat evars x = true
          · simp only [hex, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true evars x).mp hex)
            rw [getD_zip_eq (hes_len.symm ▸ hix) (heU.symm ▸ hix)]
            exact ⟨rfl, heU ▸ isSing_pushSets_map (heU.symm ▸ hix)⟩
          · simp only [hex, Bool.false_eq_true, ite_false]
            have hxhv : x ∈ rHeadVars r := (mem_atomListVars r.2 x).mpr ⟨b, hb_m, hxm_b⟩
            have hxbv : x ∈ bv := by
              by_contra hnb
              exact hex ((memNat_eq_true evars x).mpr (List.mem_filter.mpr ⟨hxhv, by simp [memNat_eq_false]; exact hnb⟩))
            have hix := idxOfNat_lt hxbv
            rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
            exact ⟨rfl, hmle ▸ isSing_pushSets_shift (hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)) (eUs.map singSet)⟩
        simpa [hsme, nAtoms] using sem_fInInst k (ar + nb + ne) (nb + ne) 0 0 0 raw b.1 [] _ _ τe
          (Or.inl rfl) (by simp) hmatch
      · refine exists_congr fun exVals => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
  refine (forall_congr' fun bSlots => imp_congr_right fun hbS =>
    (sem_fAllSingN (ha_fImp
      (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
      (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))) τ).trans
    (forall_congr' fun bUs => imp_congr_right fun hbU => hinner bSlots hbS bUs hbU)).trans
    ((forall_list_pair_iff Pb).trans ?_)
  refine forall_congr' fun bVals => imp_congr_right fun _ => ?_
  dsimp only [Pb]
  constructor
  · intro h hok; exact h (fun j hj => (hok j hj).1) (fun j hj => ⟨(hok j hj).2.1, (hok j hj).2.2⟩)
  · intro h hlt hbk; exact h (fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩)

lemma ha_sem_fValidBody (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidBody k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidBody k raw) τ ↔ (slotModelAt k raw 0 τ).Valid := by
  have h1 := ha_sem_fValidStruct k raw
  have h2 := ha_sem_fValidEv k raw
  have h3 := ha_sem_fValidFire k raw
  have h4 := ha_sem_fValidModel k raw
  refine ⟨ha_fAnd h1.1 (ha_fAnd h2.1 (ha_fAnd h3.1 h4.1)), fun τ => ?_⟩
  unfold fValidBody SlotModel.Valid
  rw [sem_fAnd h1.1 (ha_fAnd h2.1 (ha_fAnd h3.1 h4.1)),
    sem_fAnd h2.1 (ha_fAnd h3.1 h4.1), sem_fAnd h3.1 h4.1,
    h1.2 τ, h2.2 τ, h3.2 τ, h4.2 τ]
  tauto

-- Congruence: SlotModel.Valid only inspects valid indices (< k, < nAtoms, < nFirings)
lemma slotModel_valid_congr {k : ℕ} {raw : RawRuleSet} {M₁ M₂ : SlotModel k raw}
    (hpres : ∀ s < k, ∀ w, M₁.pres s w = M₂.pres s w)
    (hkeep : ∀ s < k, ∀ w, M₁.keep s w = M₂.keep s w)
    (hkind : ∀ s < k, ∀ w, M₁.kind s w = M₂.kind s w)
    (hedge : ∀ s₁ < k, ∀ s₂ < k, ∀ w, M₁.edge s₁ s₂ w = M₂.edge s₁ s₂ w)
    (hdAtom : ∀ aIdx < (allRawAtoms k raw.1).length, ∀ w, M₁.dAtom aIdx w = M₂.dAtom aIdx w)
    (hfire : ∀ fIdx < (allRawFirings k raw.2).length, ∀ w, M₁.fire fIdx w = M₂.fire fIdx w) :
    M₁.Valid ↔ M₂.Valid := by
  have hborn : ∀ s < k, ∀ u, M₁.born s u ↔ M₂.born s u := fun s hs u => by
    simp [SlotModel.born, hpres s hs u, hkeep s hs u]
  have hbirth : ∀ s < k, ∀ u w, M₁.birthOf s u w ↔ M₂.birthOf s u w := fun s hs u w => by
    simp only [SlotModel.birthOf, hborn s hs u]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [hkeep s hs z]
  have hdir : ∀ p₁ p₂ : ℕ × List Bool, M₁.directE p₁.1 p₁.2 p₂.1 p₂.2 ↔ M₂.directE p₁.1 p₁.2 p₂.1 p₂.2 := fun p₁ p₂ => by
    simp only [SlotModel.directE]
    refine and_congr_right fun h1 => and_congr_right fun h2 => exists_congr fun w => ?_
    rw [hbirth p₁.1 h1 p₁.2 w, hbirth p₂.1 h2 p₂.2 w, hedge p₁.1 h1 p₂.1 h2 w]
  have hEeq : (fun p₁ p₂ : ℕ × List Bool => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) =
      (fun p₁ p₂ : ℕ × List Bool => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) :=
    funext fun p₁ => funext fun p₂ => propext (hdir p₁ p₂)
  have hinD : ∀ rel (vals : List (ℕ × List Bool)),
      (∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₁.dAtom aIdx w = true ∧
        ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      (∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₂.dAtom aIdx w = true ∧
        ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro rel vals
    refine exists_congr fun w => exists_congr fun aIdx => and_congr_right fun haIdx => ?_
    rw [hdAtom aIdx haIdx w]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hlen =>
      forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun hslot => ?_
    have hs_lt : ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 < k :=
      ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt _ haIdx (0, []))).2.2 _
        (getD_mem_of_lt _ (hlen.symm ▸ hj) 0)
    rw [← hslot, hbirth _ hs_lt]
  have hinF : ∀ (ev : ℕ × List Bool), ev.1 < k → ∀ rel (vals : List (ℕ × List Bool)),
      (∃ w, M₁.birthOf ev.1 ev.2 w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
        M₁.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = ev.1 ∧
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      (∃ w, M₂.birthOf ev.1 ev.2 w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
        M₂.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = ev.1 ∧
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro ev hev rel vals
    refine exists_congr fun w => and_congr (hbirth ev.1 hev ev.2 w) ?_
    refine exists_congr fun fIdx => and_congr_right fun hfIdx => ?_
    rw [hfire fIdx hfIdx w]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun b =>
      and_congr_right fun hb_m => and_congr_right fun _ => and_congr_right fun hblen =>
      forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun hslot => ?_
    have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
    have hxm : b.2.getD j 0 ∈ rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], [])) :=
      (mem_atomListVars _ _).mpr ⟨b, hb_m, getD_mem_of_lt b.2 (hblen.symm ▸ hj) 0⟩
    have hs_lt : ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD (idxOfNat _ (b.2.getD j 0)) 0 < k :=
      hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ idxOfNat_lt hxm) 0)
    rw [← hslot, hbirth _ hs_lt]
  have hinInst : ∀ (P : (ℕ × List Bool) → Prop) rel (vals : List (ℕ × List Bool)),
      ((∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₁.dAtom aIdx w = true ∧
          ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ∨
        ∃ evS < k, ∃ evU, M₁.born evS evU ∧ M₁.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₁.birthOf evS evU w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
            M₁.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧
            let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
            let r := raw.2.getD f.2.1 ([], [])
            ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
              ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
                M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      ((∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₂.dAtom aIdx w = true ∧
          ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ∨
        ∃ evS < k, ∃ evU, M₂.born evS evU ∧ M₂.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₂.birthOf evS evU w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
            M₂.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧
            let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
            let r := raw.2.getD f.2.1 ([], [])
            ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
              ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
                M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro P rel vals
    refine or_congr (hinD rel vals) (exists_congr fun evS => and_congr_right fun hevS => exists_congr fun evU => ?_)
    rw [hborn evS hevS evU, hkind evS hevS evU]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => hinF (evS, evU) hevS rel vals
  have hocc : ∀ (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool), val.1 < k →
      (((∃ w, M₁.birthOf val.1 val.2 w ∧ ∃ aIdx < (allRawAtoms k raw.1).length,
          M₁.dAtom aIdx w = true ∧ val.1 ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M₁.born evS evU ∧ M₁.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₁.birthOf evS evU w ∧ M₁.birthOf val.1 val.2 w ∧
          ∃ fIdx < (allRawFirings k raw.2).length, M₁.fire fIdx w = true ∧
            ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2)) ↔
      ((∃ w, M₂.birthOf val.1 val.2 w ∧ ∃ aIdx < (allRawAtoms k raw.1).length,
          M₂.dAtom aIdx w = true ∧ val.1 ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M₂.born evS evU ∧ M₂.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₂.birthOf evS evU w ∧ M₂.birthOf val.1 val.2 w ∧
          ∃ fIdx < (allRawFirings k raw.2).length, M₂.fire fIdx w = true ∧
            ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2))) := by
    intro P val hval
    refine or_congr
      (exists_congr fun w => and_congr (hbirth val.1 hval val.2 w)
        (exists_congr fun aIdx => and_congr_right fun haIdx => by rw [hdAtom aIdx haIdx w]))
      (exists_congr fun evS => and_congr_right fun hevS => exists_congr fun evU => by
        rw [hborn evS hevS evU, hkind evS hevS evU]
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun w => and_congr (hbirth evS hevS evU w) (and_congr (hbirth val.1 hval val.2 w)
            (exists_congr fun fIdx => and_congr_right fun hfIdx => by rw [hfire fIdx hfIdx w])))
  unfold SlotModel.Valid
  refine and_congr (forall_congr' fun s => imp_congr_right fun hs => by rw [hkeep s hs])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun w => by rw [hkeep s hs, hpres s hs])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun w => forall_congr' fun b => by rw [hkeep s hs, hpres s hs, hkind s hs, hkind s hs])
    (and_congr (forall_congr' fun aIdx => imp_congr_right fun haIdx => forall_congr' fun w => by
      rw [hdAtom aIdx haIdx w]
      exact imp_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs_m => by
        have hs := ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt _ haIdx (0, []))).2.2 s hs_m
        rw [hpres s hs, hkind s hs])
    (and_congr (forall_congr' fun s₁ => imp_congr_right fun h1 => forall_congr' fun s₂ => imp_congr_right fun h2 =>
      forall_congr' fun w => by rw [hedge s₁ h1 s₂ h2, hpres s₁ h1, hkind s₁ h1, hpres s₂ h2, hkind s₂ h2])
    (and_congr (forall_congr' fun fIdx => imp_congr_right fun hfIdx => forall_congr' fun w => by
      rw [hfire fIdx hfIdx w]
      have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
      exact imp_congr_right fun _ => by
        dsimp only
        rw [hpres _ hfsp.1, hkind _ hfsp.1]
        exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs_m => by
          have hs := hfsp.2.2.2.1 s hs_m
          rw [hpres s hs, hkind s hs])
    (and_congr (forall_congr' fun aIdx => imp_congr_right fun haIdx => by
      have : {w | M₁.dAtom aIdx w = true} = {w | M₂.dAtom aIdx w = true} := by ext w; simp only [Set.mem_setOf_eq, hdAtom aIdx haIdx w]
      rw [this])
    (and_congr (exists_congr fun s => and_congr_right fun hs => by
      have : {u | M₁.born s u ∧ M₁.kind s u = true} = {u | M₂.born s u ∧ M₂.kind s u = true} := by
        ext u; simp [hborn s hs u, hkind s hs u]
      rw [this])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u]
      exact imp_congr_right fun _ => imp_congr_right fun _ => and_congr
        (exists_congr fun w => exists_congr fun fIdx => and_congr_right fun hfIdx => by
          rw [hbirth s hs u w, hfire fIdx hfIdx w])
        (forall_congr' fun w₁ => forall_congr' fun w₂ => forall_congr' fun f₁ => imp_congr_right fun hf1 =>
          forall_congr' fun f₂ => imp_congr_right fun hf2 => by
            rw [hbirth s hs u w₁, hbirth s hs u w₂, hfire f₁ hf1 w₁, hfire f₂ hf2 w₂]))
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u, hEeq])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u]
      exact imp_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun s' => imp_congr_right fun hs' => by
        have : {v | M₁.born s' v ∧ M₁.kind s' v = true ∧ Relation.TransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) (s', v) (s, u)} =
            {v | M₂.born s' v ∧ M₂.kind s' v = true ∧ Relation.TransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) (s', v) (s, u)} := by
          ext v; simp [hborn s' hs' v, hkind s' hs' v, hEeq]
        rw [this])
    (and_congr ?_ ?_)))))))))))
  · -- Firing condition
    refine forall_congr' fun fIdx => imp_congr_right fun hfIdx => forall_congr' fun w => ?_
    rw [hfire fIdx hfIdx w]
    have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
    refine imp_congr_right fun _ => exists_congr fun evU => and_congr (hbirth _ hfsp.1 evU w) ?_
    refine exists_congr fun hBirths => and_congr_right fun hblen => ?_
    have hhb_iff : (∀ j < (rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))).length,
        (hBirths.getD j (0, [])).1 = ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 ∧
        M₁.birthOf (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ↔
      (∀ j < (rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))).length,
        (hBirths.getD j (0, [])).1 = ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 ∧
        M₂.birthOf (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 w) := by
      refine forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun _ => ?_
      have hs_lt : ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 < k :=
        hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hj) 0)
      exact hbirth _ hs_lt _ w
    refine ⟨fun ⟨hhb, hB, hU, hF⟩ => ⟨hhb_iff.mp hhb, ?_, ?_, ?_⟩,
            fun ⟨hhb, hB, hU, hF⟩ => ⟨hhb_iff.mpr hhb, ?_, ?_, ?_⟩⟩
    · rcases hB with ⟨bOnly, hl, hok, hat⟩
      exact ⟨bOnly, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mp (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).symm.trans (hok j hj).2.2⟩,
        fun a ha => by
          rw [← hEeq]
          exact (hinInst (fun ev => Relation.TransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) ev _) a.1 _).mp (hat a ha)⟩
    · intro ⟨exVals, hl, hok, hat⟩
      apply hU
      exact ⟨exVals, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mpr (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).trans (hok j hj).2.2⟩,
        fun b hb => by
          rw [hEeq]
          exact (hinInst (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) b.1 _).mpr (hat b hb)⟩
    · intro x hx
      let hv := rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hlt : (hBirths.getD (idxOfNat hv x) (0, [])).1 < k := by
        rw [(hhb _ hix).1]
        exact hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hix) 0)
      rw [← hEeq]
      exact fun h => hF x hx ((hocc (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) _ hlt).mpr h)
    · rcases hB with ⟨bOnly, hl, hok, hat⟩
      exact ⟨bOnly, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mpr (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).trans (hok j hj).2.2⟩,
        fun a ha => by
          rw [hEeq]
          exact (hinInst (fun ev => Relation.TransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) ev _) a.1 _).mpr (hat a ha)⟩
    · intro ⟨exVals, hl, hok, hat⟩
      apply hU
      exact ⟨exVals, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mp (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).symm.trans (hok j hj).2.2⟩,
        fun b hb => by
          rw [← hEeq]
          exact (hinInst (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) b.1 _).mp (hat b hb)⟩
    · intro x hx
      let hv := rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hlt : (hBirths.getD (idxOfNat hv x) (0, [])).1 < k := by
        rw [(hhb _ hix).1]
        exact hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hix) 0)
      rw [hEeq]
      exact fun h => hF x hx ((hocc (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) _ hlt).mp h)
  · -- Model condition
    refine forall_congr' fun rIdx => imp_congr_right fun _ => forall_congr' fun bVals => imp_congr_right fun _ =>
      imp_congr (forall_congr' fun j => imp_congr_right fun _ => and_congr_right fun hlt => by rw [hborn _ hlt, hkind _ hlt])
      (imp_congr (forall_congr' fun a => imp_congr_right fun _ => hinInst (fun _ => True) a.1 _)
        (exists_congr fun exVals => and_congr_right fun _ => and_congr
          (forall_congr' fun j => imp_congr_right fun _ => and_congr_right fun hlt => by rw [hborn _ hlt, hkind _ hlt])
          (forall_congr' fun b => imp_congr_right fun _ => hinInst (fun _ => True) b.1 _)))

lemma ha_sem_buildS2S (k : ℕ) (raw : RawRuleSet) :
    HasArity (buildS2S k raw) 0 ∧
    (semOf (buildS2S k raw) (fun _ => 0) ↔ ∃ M : SlotModel k raw, M.Valid) := by
  have hvb := ha_sem_fValidBody k raw
  have ha : HasArity (buildS2S k raw) 0 := by
    unfold buildS2S
    exact ha_fExN (k := 0) (by simpa using hvb.1)
  refine ⟨ha, ?_⟩
  unfold buildS2S
  rw [sem_fExN (k := 0) (by simpa using hvb.1)]
  constructor
  · rintro ⟨Xs, _, hsem⟩
    exact ⟨slotModelAt k raw 0 (pushSets Xs (fun _ => 0)), (hvb.2 _).mp hsem⟩
  · rintro ⟨M, hMV⟩
    let nA := nAtoms k raw
    let N := baseArity k raw
    let bitFn : ℕ → List Bool → Bool := fun i =>
      if i < k then M.pres i
      else if i < 2 * k then M.keep (i - k)
      else if i < 3 * k then M.kind (i - 2 * k)
      else if i < 3 * k + k * k then M.edge ((i - 3 * k) / k) ((i - 3 * k) % k)
      else if i < 3 * k + k * k + nA then M.dAtom (i - (3 * k + k * k))
      else M.fire (i - (3 * k + k * k + nA))
    let Xs : List (List Bool → Bool) := (List.range N).map (fun j => bitFn (N - 1 - j))
    have hlen : Xs.length = N := by simp [Xs]
    refine ⟨Xs, hlen, (hvb.2 _).mpr ?_⟩
    have hbit : ∀ i < N, ∀ w, (pushSets Xs (fun _ => 0) w).testBit i = bitFn i w := by
      intro i hi w
      have hj : N - 1 - i < Xs.length := by rw [hlen]; omega
      have h := testBit_pushSets_lt Xs (fun _ => 0) hj w
      rw [hlen, show N - 1 - (N - 1 - i) = i from by omega] at h
      rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, show N - 1 - i < N from by omega,
        show N - 1 - (N - 1 - i) = i from by omega]
    have hcongr := slotModel_valid_congr
      (M₁ := slotModelAt k raw 0 (pushSets Xs (fun _ => 0))) (M₂ := M)
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxPres]
        rw [hbit s (by unfold N baseArity; omega) w]
        simp [bitFn, hs])
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxKeep]
        rw [hbit (k + s) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (k + s < k) from by omega, show k + s < 2 * k from by omega,
          ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxKind]
        rw [hbit (2 * k + s) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (2 * k + s < k) from by omega, show ¬ (2 * k + s < 2 * k) from by omega,
          show 2 * k + s < 3 * k from by omega, ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun s₁ h1 s₂ h2 w => by
        simp only [slotModelAt, Nat.zero_add, idxEdge]
        have hlt_kk : s₁ * k + s₂ < k * k := by nlinarith
        rw [hbit (3 * k + s₁ * k + s₂) (by unfold N baseArity; omega) w]
        have hsub : 3 * k + s₁ * k + s₂ - 3 * k = s₁ * k + s₂ := by omega
        have hdiv : (s₁ * k + s₂) / k = s₁ := by
          rw [Nat.mul_comm s₁ k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hmod : (s₁ * k + s₂) % k = s₂ := by
          rw [Nat.mul_comm s₁ k, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        simp only [bitFn, show ¬ (3 * k + s₁ * k + s₂ < k) from by omega,
          show ¬ (3 * k + s₁ * k + s₂ < 2 * k) from by omega,
          show ¬ (3 * k + s₁ * k + s₂ < 3 * k) from by omega,
          show 3 * k + s₁ * k + s₂ < 3 * k + k * k from by omega,
          ite_false, ite_true, hsub, hdiv, hmod])
      (fun aIdx haIdx w => by
        simp only [slotModelAt, Nat.zero_add, idxDAtom]
        have ha' : aIdx < nA := haIdx
        rw [hbit (3 * k + k * k + aIdx) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (3 * k + k * k + aIdx < k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 2 * k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 3 * k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 3 * k + k * k) from by omega,
          show 3 * k + k * k + aIdx < 3 * k + k * k + nA from by omega,
          ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun fIdx hfIdx w => by
        simp only [slotModelAt, Nat.zero_add, idxFire]
        have hf' : fIdx < nFirings k raw := hfIdx
        rw [hbit (3 * k + k * k + nA + fIdx) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (3 * k + k * k + nA + fIdx < k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 2 * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k + k * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k + k * k + nA) from by omega,
          ite_false, Nat.add_sub_cancel_left])
    exact hcongr.mpr hMV

/-! Part 6: Primrec proofs for decRuleSet and buildS2S, and OMA.solution -/

lemma pr_eq_b {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.eq)

lemma pr_and_b : Primrec₂ (fun a b : Bool => a && b) := by
  change Primrec (fun p : Bool × Bool => p.1 && p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

lemma pr_or_b : Primrec₂ (fun a b : Bool => a || b) := by
  change Primrec (fun p : Bool × Bool => p.1 || p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

lemma pr_not_b : Primrec (fun a : Bool => !a) := by
  refine Primrec.of_eq (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)) ?_
  intro a; cases a <;> rfl

lemma pr_list_foldr {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fi : α → γ} {fs : α → β → γ → γ}
    (hfl : Primrec fl) (hfi : Primrec fi)
    (hfs : Primrec (fun p : α × β × γ => fs p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (fl a).foldr (fs a) (fi a)) := by
  have heq : (fun a => (fl a).foldr (fs a) (fi a)) =
      fun a => List.rec (fi a) (fun b _ acc => fs a b acc) (fl a) := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.foldr_cons, ih]
  rw [heq]
  exact Primrec.list_rec hfl hfi
    (Primrec.to₂ (hfs.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))

lemma pr_list_foldl {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fi : α → γ} {fs : α → γ → β → γ}
    (hfl : Primrec fl) (hfi : Primrec fi)
    (hfs : Primrec (fun p : α × γ × β => fs p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (fl a).foldl (fs a) (fi a)) := by
  have heq : (fun a => (fl a).foldl (fs a) (fi a)) =
      fun a => (fl a).reverse.foldr (fun b acc => fs a acc b) (fi a) := by
    funext a
    rw [List.foldr_reverse]
  rw [heq]
  exact pr_list_foldr (Primrec.list_reverse.comp hfl) hfi
    (hfs.comp (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))))

lemma pr_list_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {f : α → β → List γ}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).flatMap (f a)) := by
  have heq : (fun a => (fl a).flatMap (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b ++ acc) [] := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const [])
    (Primrec.list_append.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma pr_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {f : α → β → Bool}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).any (f a)) := by
  have heq : (fun a => (fl a).any (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b || acc) false := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.any_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const false)
    (pr_or_b.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

lemma pr_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {f : α → β → Bool}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).all (f a)) := by
  have heq : (fun a => (fl a).all (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b && acc) true := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.all_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const true)
    (pr_and_b.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

lemma pr_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (fun n : ℕ => fun a : α => List.replicate n a) := by
  have heq : (fun p : ℕ × α => List.replicate p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List α) [] (fun _ acc => p.2 :: acc) p.1 := by
    funext ⟨n, a⟩
    induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  change Primrec (fun p : ℕ × α => List.replicate p.1 p.2)
  rw [heq]
  exact Primrec.nat_rec' (Primrec.fst : Primrec (fun p : ℕ × α => p.1)) (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

lemma pr_getD {β : Type} [Primcodable β] (d : β) :
    Primrec₂ (fun l : List β => fun i : ℕ => l.getD i d) := by
  change Primrec (fun p : List β × ℕ => p.1.getD p.2 d)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const d) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, i⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[i]? <;> rfl

lemma pr_list_cases {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fnil : α → γ} {fcons : α → β → List β → γ}
    (hfl : Primrec fl) (hnil : Primrec fnil)
    (hcons : Primrec (fun p : α × β × List β => fcons p.1 p.2.1 p.2.2)) :
    Primrec (fun a => match fl a with | [] => fnil a | b :: bs => fcons a b bs) := by
  have heq : (fun a => match fl a with | [] => fnil a | b :: bs => fcons a b bs) =
      fun a => List.rec (fnil a) (fun b bs _ => fcons a b bs) (fl a) := by
    funext a; cases fl a <;> rfl
  rw [heq]
  exact Primrec.list_rec hfl hnil
    (Primrec.to₂ (hcons.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))))

lemma pr_list_cases' {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fnil : α → γ} {fcons : α × β × List β → γ}
    (hfl : Primrec fl) (hnil : Primrec fnil) (hcons : Primrec fcons) :
    Primrec (fun a => match fl a with | [] => fnil a | b :: bs => fcons (a, b, bs)) :=
  pr_list_cases hfl hnil hcons

lemma pr_nat_cases {α γ : Type} [Primcodable α] [Primcodable γ]
    {fn : α → ℕ} {f0 : α → γ} {fs : α → ℕ → γ}
    (hfn : Primrec fn) (hf0 : Primrec f0) (hfs : Primrec₂ fs) :
    Primrec (fun a => match fn a with | 0 => f0 a | m + 1 => fs a m) := by
  have heq : (fun a => match fn a with | 0 => f0 a | m + 1 => fs a m) =
      fun a => Nat.rec (f0 a) (fun m _ => fs a m) (fn a) := by
    funext a; cases fn a <;> rfl
  rw [heq]
  exact Primrec.nat_rec' hfn hf0 (Primrec.to₂ (hfs.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))

lemma pr_nat_iter {α β : Type} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fi : α → β} {fs : α → β → β}
    (hfn : Primrec fn) (hfi : Primrec fi) (hfs : Primrec₂ fs) :
    Primrec (fun a => Nat.rec (motive := fun _ => β) (fi a) (fun _ st => fs a st) (fn a)) :=
  Primrec.nat_rec' hfn hfi (Primrec.to₂ (hfs.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

lemma pr_ite_bool {α β : Type} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t f : α → β}
    (hc : Primrec c) (ht : Primrec t) (hf : Primrec f) :
    Primrec (fun a => if c a then t a else f a) :=
  Primrec.of_eq (Primrec.cond hc ht hf) (fun a => by cases c a <;> rfl)

lemma pr_option_match {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fo : α → Option β} {fnone : α → γ} {fsome : α → β → γ}
    (hfo : Primrec fo) (hnone : Primrec fnone) (hsome : Primrec₂ fsome) :
    Primrec (fun a => match fo a with | none => fnone a | some b => fsome a b) :=
  Primrec.of_eq (Primrec.option_casesOn hfo hnone hsome) (fun a => by cases fo a <;> rfl)

lemma pr_ite_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {f1 f2 : α → β} {t e : α → γ}
    (h1 : Primrec f1) (h2 : Primrec f2) (ht : Primrec t) (he : Primrec e) :
    Primrec (fun a => if f1 a = f2 a then t a else e a) :=
  Primrec.of_eq (Primrec.cond (pr_eq_b.comp h1 h2) ht he) (fun a => by by_cases h : f1 a = f2 a <;> simp [h])

lemma pr_ite_and_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {a1 b1 a2 b2 : α → β} {t e : α → γ}
    (ha1 : Primrec a1) (hb1 : Primrec b1) (ha2 : Primrec a2) (hb2 : Primrec b2)
    (ht : Primrec t) (he : Primrec e) :
    Primrec (fun x => if decide (a1 x = b1 x ∧ a2 x = b2 x) then t x else e x) :=
  Primrec.of_eq (Primrec.cond (pr_and_b.comp (pr_eq_b.comp ha1 hb1) (pr_eq_b.comp ha2 hb2)) ht he)
    (fun x => by by_cases h1 : a1 x = b1 x <;> by_cases h2 : a2 x = b2 x <;> simp [h1, h2])

lemma pr_ite_eq_and_bool {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {a1 b1 : α → β} {c : α → Bool} {t e : α → γ}
    (ha1 : Primrec a1) (hb1 : Primrec b1) (hc : Primrec c)
    (ht : Primrec t) (he : Primrec e) :
    Primrec (fun x => if decide (a1 x = b1 x ∧ c x = true) then t x else e x) :=
  Primrec.of_eq (Primrec.cond (pr_and_b.comp (pr_eq_b.comp ha1 hb1) hc) ht he)
    (fun x => by by_cases h1 : a1 x = b1 x <;> cases h2 : c x <;> simp [h1, h2])

-- Primrec for decRuleSet
lemma pr_bitsToNat : Primrec bitsToNat := by
  unfold bitsToNat
  refine pr_list_foldr Primrec.id (Primrec.const 0) ?_
  have hbit : Primrec (fun p : List Bool × Bool × ℕ =>
      if p.2.1 then 2 * p.2.2 + 1 else 2 * p.2.2) :=
    pr_ite_bool (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  exact Primrec.of_eq hbit (fun ⟨_, b, n⟩ => by cases b <;> simp [Nat.bit])

lemma pr_decNatStep : Primrec decNatStep := by
  have hcons2 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool =>
      if p.1.2.1 then (0, p.2.1 :: p.1.1.2.1, p.2.2)
      else if !p.2.1 then (1, p.1.1.2.1, p.2.2)
      else (2, p.1.1.2.1, ([] : List Bool))) := by
    have hacc : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb1 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hb2 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hrest : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact pr_ite_bool hb1
      ((Primrec.const 0).pair ((Primrec.list_cons.comp hb2 hacc).pair hrest))
      (pr_ite_bool (pr_not_b.comp hb2)
        ((Primrec.const 1).pair (hacc.pair hrest))
        ((Primrec.const 2).pair (hacc.pair (Primrec.const ([] : List Bool)))))
  have hcons1 := pr_list_cases' (α := (ℕ × List Bool × List Bool) × Bool × List Bool) (β := Bool) (γ := ℕ × List Bool × List Bool)
    (Primrec.snd.comp Primrec.snd)
    ((Primrec.const 2).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.const ([] : List Bool))))
    hcons2
  have h0 := pr_list_cases' (α := ℕ × List Bool × List Bool) (β := Bool) (γ := ℕ × List Bool × List Bool)
    (Primrec.snd.comp Primrec.snd)
    ((Primrec.const 2).pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const ([] : List Bool))))
    hcons1
  refine Primrec.of_eq (pr_nat_cases Primrec.fst h0 (Primrec.to₂ Primrec.fst)) ?_
  rintro ⟨tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b1 r1 =>
      cases r1 with
      | nil => cases b1 <;> rfl
      | cons b2 rest => cases b1 <;> cases b2 <;> rfl

lemma pr_decNat : Primrec decNat := by
  have hiter : Primrec (fun l : List Bool =>
      Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length) :=
    pr_nat_iter Primrec.list_length
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.id))
      (Primrec.to₂ (pr_decNatStep.comp Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List Bool × List Bool =>
      match st.1 with
      | 1 => some (bitsToNat st.2.1.reverse, st.2.2)
      | _ => none) := by
    refine Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const none)
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((pr_bitsToNat.comp (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const none))))) ?_
    rintro ⟨tag, acc, rest⟩
    match tag with | 0 | 1 | _ + 2 => rfl
  exact Primrec.of_eq (hfin.comp hiter) (fun l => by
    unfold decNat
    generalize Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length = st
    rcases st with ⟨tag, acc, rest⟩
    match tag with | 0 | 1 | _ + 2 => rfl)

lemma pr_decNatsStep : Primrec decNatsStep := by
  have h0 := Primrec.option_casesOn (α := ℕ × List ℕ × List Bool) (β := ℕ × List Bool) (σ := ℕ × List ℕ × List Bool)
    (pr_decNat.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (1, ([] : List ℕ), ([] : List Bool)))
    (Primrec.to₂ ((Primrec.const 0).pair
      ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.snd))))
  refine Primrec.of_eq (pr_nat_cases Primrec.fst h0 (Primrec.to₂ Primrec.fst)) ?_
  rintro ⟨tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero => cases h : decNat cur <;> simp [decNatsStep, h]

lemma pr_decNats : Primrec₂ decNats := by
  have hiter : Primrec (fun p : ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], p.2) (fun _ st => decNatsStep st) p.1) :=
    pr_nat_iter Primrec.fst
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decNatsStep.comp Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List ℕ × List Bool =>
      match st.1 with
      | 0 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst
      (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.to₂ (Primrec.const (none : Option (List ℕ × List Bool)))))
      (fun ⟨tag, acc, rest⟩ => by cases tag <;> rfl)
  change Primrec (fun p : ℕ × List Bool => decNats p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨cnt, l⟩
  unfold decNats
  generalize Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], l) (fun _ st => decNatsStep st) cnt = st
  rcases st with ⟨tag, acc, rest⟩
  cases tag <;> rfl

lemma pr_decAtom : Primrec₂ decAtom := by
  change Primrec (fun p : List ℕ × List Bool => decAtom p.1 p.2)
  refine Primrec.of_eq
    (Primrec.option_casesOn (pr_decNat.comp Primrec.snd) (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
          (Primrec.option_casesOn
            (pr_decNats.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
              (Primrec.option_some.comp
                (((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))))))) ?_
  rintro ⟨arities, l⟩
  unfold decAtom
  cases decNat l with
  | none => rfl
  | some p1 =>
    dsimp only
    cases arities[p1.1]? with
    | none => rfl
    | some ar =>
      dsimp only
      cases decNats ar p1.2 <;> rfl

lemma pr_decAtomListStep : Primrec₂ decAtomListStep := by
  have har : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcons := pr_ite_bool hb
    (Primrec.option_casesOn (pr_decAtom.comp har hrest) (Primrec.const (2, ([] : List RawAtom), ([] : List Bool)))
      (Primrec.to₂ ((Primrec.const 0).pair
        ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (hacc.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.snd)))))
    ((Primrec.const 1).pair (hacc.pair hrest))
  have h0 := pr_list_cases' (α := List ℕ × (ℕ × List RawAtom × List Bool)) (β := Bool) (γ := ℕ × List RawAtom × List Bool)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (2, ([] : List RawAtom), ([] : List Bool))) hcons
  change Primrec (fun p : List ℕ × (ℕ × List RawAtom × List Bool) => decAtomListStep p.1 p.2)
  refine Primrec.of_eq (pr_nat_cases (Primrec.fst.comp Primrec.snd) h0 (Primrec.to₂ (Primrec.snd.comp Primrec.fst))) ?_
  rintro ⟨arities, tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => rfl
      | true => cases h : decAtom arities rest <;> simp [decAtomListStep, h]

lemma pr_decAtomList : Primrec₂ decAtomList := by
  have hiter : Primrec (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], p.2) (fun _ st => decAtomListStep p.1 st) p.2.length) :=
    pr_nat_iter (Primrec.list_length.comp Primrec.snd)
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decAtomListStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List RawAtom × List Bool =>
      match st.1 with
      | 1 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const (none : Option (List RawAtom × List Bool)))
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const (none : Option (List RawAtom × List Bool)))))))
      (fun ⟨tag, acc, rest⟩ => by match tag with | 0 | 1 | _ + 2 => rfl)
  change Primrec (fun p : List ℕ × List Bool => decAtomList p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨arities, l⟩
  unfold decAtomList
  generalize Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], l) (fun _ st => decAtomListStep arities st) l.length = st
  rcases st with ⟨tag, acc, rest⟩
  match tag with | 0 | 1 | _ + 2 => rfl

lemma pr_decRuleListStep : Primrec₂ decRuleListStep := by
  have har : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcons := pr_ite_bool hb
    (Primrec.option_casesOn (pr_decAtomList.comp har hrest) (Primrec.const (2, ([] : List RawRule), ([] : List Bool)))
      (Primrec.to₂
        (Primrec.option_casesOn (pr_decAtomList.comp (har.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.const (2, ([] : List RawRule), ([] : List Bool)))
          (Primrec.to₂ ((Primrec.const 0).pair
            ((Primrec.list_cons.comp
              ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))
              (hacc.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp Primrec.snd)))))))
    ((Primrec.const 1).pair (hacc.pair hrest))
  have h0 := pr_list_cases' (α := List ℕ × (ℕ × List RawRule × List Bool)) (β := Bool) (γ := ℕ × List RawRule × List Bool)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (2, ([] : List RawRule), ([] : List Bool))) hcons
  change Primrec (fun p : List ℕ × (ℕ × List RawRule × List Bool) => decRuleListStep p.1 p.2)
  refine Primrec.of_eq (pr_nat_cases (Primrec.fst.comp Primrec.snd) h0 (Primrec.to₂ (Primrec.snd.comp Primrec.fst))) ?_
  rintro ⟨arities, tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => rfl
      | true =>
        cases h1 : decAtomList arities rest with
        | none => simp [decRuleListStep, h1]
        | some q1 => cases h2 : decAtomList arities q1.2 <;> simp [decRuleListStep, h1, h2]

lemma pr_decRuleList : Primrec₂ decRuleList := by
  have hiter : Primrec (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], p.2) (fun _ st => decRuleListStep p.1 st) p.2.length) :=
    pr_nat_iter (Primrec.list_length.comp Primrec.snd)
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decRuleListStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List RawRule × List Bool =>
      match st.1 with
      | 1 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const (none : Option (List RawRule × List Bool)))
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const (none : Option (List RawRule × List Bool)))))))
      (fun ⟨tag, acc, rest⟩ => by match tag with | 0 | 1 | _ + 2 => rfl)
  change Primrec (fun p : List ℕ × List Bool => decRuleList p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨arities, l⟩
  unfold decRuleList
  generalize Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], l) (fun _ st => decRuleListStep arities st) l.length = st
  rcases st with ⟨tag, acc, rest⟩
  match tag with | 0 | 1 | _ + 2 => rfl

lemma pr_decRuleSet : Primrec decRuleSet := by
  refine Primrec.of_eq
    (Primrec.option_casesOn pr_decNat (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
      (Primrec.option_casesOn
        (pr_decNats.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
          (Primrec.option_casesOn
            (pr_decRuleList.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
            (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
              (Primrec.option_some.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
                (Primrec.fst.comp Primrec.snd))))))))) ?_
  intro l; unfold decRuleSet
  cases decNat l with
  | none => rfl
  | some p1 =>
    dsimp only
    cases decNats p1.1 p1.2 with
    | none => rfl
    | some p2 =>
      dsimp only
      cases decRuleList p2.1 p2.2 <;> rfl

-- Primrec for list/rule helpers
lemma pr_memNat : Primrec₂ memNat :=
  Primrec.to₂ (pr_list_any Primrec.fst (Primrec.to₂ (pr_eq_b.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))

lemma pr_idxOfNat : Primrec₂ idxOfNat := by
  change Primrec (fun p : List ℕ × ℕ => idxOfNat p.1 p.2)
  exact pr_list_foldr Primrec.fst (Primrec.const 0)
    (pr_ite_eq (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
      (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

lemma pr_dedup : Primrec dedup :=
  pr_list_foldl Primrec.id (Primrec.const [])
    (pr_ite_bool (pr_memNat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))

lemma pr_listNodupB : Primrec listNodupB := by
  unfold listNodupB
  refine Primrec.fst.comp (pr_list_foldr Primrec.id (Primrec.const (true, [])) ?_)
  exact (pr_and_b.comp (pr_not_b.comp (pr_memNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

lemma pr_allTuples : Primrec₂ allTuples := by
  have heq : (fun p : ℕ × ℕ => allTuples p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List (List ℕ)) [[]]
        (fun _ acc => (List.range p.1).flatMap (fun x => acc.map (fun xs => x :: xs))) p.2 := by
    funext ⟨k, m⟩
    induction m with
    | zero => rfl
    | succ m ih => simp [allTuples, ih]
  change Primrec (fun p : ℕ × ℕ => allTuples p.1 p.2)
  rw [heq]
  let D0 := ℕ × ℕ
  let D1 := D0 × List (List ℕ)
  let D2 := D1 × ℕ
  let D3 := D2 × List ℕ
  have hcons : Primrec (fun q : D3 => q.1.2 :: q.2) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap : Primrec (fun q : D2 => q.1.2.map (fun xs => q.2 :: xs)) :=
    primrec_list_map (Primrec.snd.comp (Primrec.fst : Primrec (fun q : D2 => q.1))) (Primrec.to₂ hcons)
  have hstep : Primrec (fun q : D1 => (List.range q.1.1).flatMap (fun x => q.2.map (fun xs => x :: xs))) :=
    pr_list_flatMap (primrec_list_range.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : D1 => q.1)))) (Primrec.to₂ hmap)
  exact pr_nat_iter (Primrec.snd : Primrec (fun p : D0 => p.2))
    (Primrec.const ([[]] : List (List ℕ))) (Primrec.to₂ hstep)

lemma pr_atomListVars : Primrec atomListVars :=
  pr_dedup.comp (pr_list_flatMap Primrec.id (Primrec.to₂ (Primrec.snd.comp Primrec.snd)))

lemma pr_rBodyVars : Primrec rBodyVars := pr_atomListVars.comp Primrec.fst
lemma pr_rHeadVars : Primrec rHeadVars := pr_atomListVars.comp Primrec.snd

lemma pr_rExistVars : Primrec rExistVars :=
  primrec_list_filter pr_rHeadVars
    (Primrec.to₂ (pr_not_b.comp (pr_memNat.comp (pr_rBodyVars.comp Primrec.fst) Primrec.snd)))

lemma pr_rBodyOnlyVars : Primrec rBodyOnlyVars :=
  primrec_list_filter pr_rBodyVars
    (Primrec.to₂ (pr_not_b.comp (pr_memNat.comp (pr_rHeadVars.comp Primrec.fst) Primrec.snd)))

lemma pr_allRawAtoms : Primrec₂ allRawAtoms :=
  Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.to₂ (primrec_list_map
      (pr_allTuples.comp (Primrec.fst.comp Primrec.fst)
        (primrec_getD0.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.to₂ ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))))

lemma pr_firingExistNodup : Primrec₂ firingExistNodup :=
  Primrec.to₂ (pr_listNodupB.comp
    (primrec_list_map (pr_rExistVars.comp Primrec.fst)
      (Primrec.to₂ (primrec_getD0.comp (Primrec.snd.comp Primrec.fst)
        (pr_idxOfNat.comp (pr_rHeadVars.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))))

lemma pr_allRawFirings : Primrec₂ allRawFirings :=
  Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp Primrec.fst)
    (Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.to₂ (primrec_list_map
        (primrec_list_filter
          (pr_allTuples.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_length.comp (pr_rHeadVars.comp
              ((pr_getD ([], [])).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))
          (Primrec.to₂ (pr_firingExistNodup.comp
            ((pr_getD ([], [])).comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)))
        (Primrec.to₂ ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))))))

-- Primrec for S2S combinators
lemma pr_fSub : Primrec (fun p : ℕ × ℕ × ℕ => fSub p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 0).pair Primrec.id) (Primrec.const [])
lemma pr_fSucc0 : Primrec (fun p : ℕ × ℕ × ℕ => fSucc0 p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 1).pair Primrec.id) (Primrec.const [])
lemma pr_fSucc1 : Primrec (fun p : ℕ × ℕ × ℕ => fSucc1 p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 2).pair Primrec.id) (Primrec.const [])
lemma pr_fOr : Primrec₂ fOr :=
  Primrec.to₂ (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [(3, 0, 0, 0)]))
lemma pr_fNeg : Primrec fNeg :=
  Primrec.list_append.comp Primrec.id (Primrec.const [(4, 0, 0, 0)])
lemma pr_fEx : Primrec fEx :=
  Primrec.list_append.comp Primrec.id (Primrec.const [(5, 0, 0, 0)])
lemma pr_fAnd : Primrec₂ fAnd :=
  Primrec.to₂ (pr_fNeg.comp (pr_fOr.comp (pr_fNeg.comp Primrec.fst) (pr_fNeg.comp Primrec.snd)))
lemma pr_fImp : Primrec₂ fImp :=
  Primrec.to₂ (pr_fOr.comp (pr_fNeg.comp Primrec.fst) Primrec.snd)
lemma pr_fIff : Primrec₂ fIff :=
  Primrec.to₂ (pr_fAnd.comp (pr_fImp.comp Primrec.fst Primrec.snd) (pr_fImp.comp Primrec.snd Primrec.fst))
lemma pr_fAll : Primrec fAll := pr_fNeg.comp (pr_fEx.comp pr_fNeg)
lemma pr_fTrue : Primrec fTrue := pr_fSub.comp (Primrec.id.pair ((Primrec.const 0).pair (Primrec.const 0)))
lemma pr_fFalse : Primrec fFalse := pr_fNeg.comp pr_fTrue
lemma pr_fAndList : Primrec₂ fAndList := by
  change Primrec (fun p : ℕ × List S2SProg => fAndList p.1 p.2)
  exact pr_list_foldr Primrec.snd (pr_fTrue.comp Primrec.fst)
    (pr_fAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
lemma pr_fOrList : Primrec₂ fOrList := by
  change Primrec (fun p : ℕ × List S2SProg => fOrList p.1 p.2)
  exact pr_list_foldr Primrec.snd (pr_fFalse.comp Primrec.fst)
    (pr_fOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
lemma pr_fExN : Primrec₂ fExN :=
  Primrec.to₂ (Primrec.list_append.comp Primrec.snd (pr_list_replicate.comp Primrec.fst (Primrec.const (5, 0, 0, 0))))
lemma pr_fAllN : Primrec₂ fAllN :=
  Primrec.to₂ (pr_fNeg.comp (pr_fExN.comp Primrec.fst (pr_fNeg.comp Primrec.snd)))

lemma pr_fEmpty : Primrec₂ fEmpty :=
  Primrec.to₂ (pr_fAll.comp (pr_fSub.comp
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).pair (Primrec.const 0)))))
lemma pr_fNonempty : Primrec₂ fNonempty := Primrec.to₂ (pr_fNeg.comp pr_fEmpty)
lemma pr_fDisjoint : Primrec (fun p : ℕ × ℕ × ℕ => fDisjoint p.1 p.2.1 p.2.2) :=
  pr_fNeg.comp (pr_fEx.comp (pr_fAnd.comp
    (pr_fNonempty.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0))
    (pr_fAnd.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))))
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))))))
lemma pr_fSing : Primrec₂ fSing :=
  Primrec.to₂ (pr_fAnd.comp pr_fNonempty
    (pr_fAll.comp (pr_fImp.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
      (pr_fOr.comp
        (pr_fEmpty.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0))
        (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
          ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).pair (Primrec.const 0))))))))
lemma pr_fExSing : Primrec₂ fExSing :=
  Primrec.to₂ (pr_fEx.comp (pr_fAnd.comp
    (pr_fSing.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0)) Primrec.snd))
lemma pr_fAllSing : Primrec₂ fAllSing :=
  Primrec.to₂ (pr_fAll.comp (pr_fImp.comp
    (pr_fSing.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0)) Primrec.snd))
lemma pr_fIsRoot : Primrec₂ fIsRoot :=
  Primrec.to₂ (pr_fNeg.comp (pr_fExSing.comp Primrec.fst
    (pr_fOr.comp
      (pr_fSucc0.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
      (pr_fSucc1.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))))))
lemma pr_fPrefix : Primrec (fun p : ℕ × ℕ × ℕ => fPrefix p.1 p.2.1 p.2.2) :=
  pr_fAll.comp (pr_fImp.comp
    (pr_fAnd.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair (Primrec.const 0))))
      (pr_fAnd.comp
        (pr_fSucc0.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair ((Primrec.const 0).pair (Primrec.const 0))))
        (pr_fSucc1.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair ((Primrec.const 0).pair (Primrec.const 0))))))
    (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)).pair (Primrec.const 0)))))
lemma pr_fStrictPrefix : Primrec (fun p : ℕ × ℕ × ℕ => fStrictPrefix p.1 p.2.1 p.2.2) :=
  pr_fAnd.comp pr_fPrefix (pr_fNeg.comp pr_fSub)
lemma pr_fInfinite : Primrec₂ fInfinite := by
  change Primrec (fun p : ℕ × ℕ => fInfinite p.1 p.2)
  have hk : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hx : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have c0 : Primrec (fun _ : ℕ × ℕ => 0) := Primrec.const 0
  have c1 : Primrec (fun _ : ℕ × ℕ => 1) := Primrec.const 1
  have c2 : Primrec (fun _ : ℕ × ℕ => 2) := Primrec.const 2
  have c3 : Primrec (fun _ : ℕ × ℕ => 3) := Primrec.const 3
  have hk1 := Primrec.nat_add.comp hk c1
  have hk2 := Primrec.nat_add.comp hk c2
  have hk3 := Primrec.nat_add.comp hk c3
  have h := pr_fEx.comp (pr_fAnd.comp
    (pr_fExSing.comp hk1 (pr_fAnd.comp (pr_fIsRoot.comp hk2 c0)
      (pr_fSub.comp (hk2.pair (c0.pair c1)))))
    (pr_fAllSing.comp hk1 (pr_fImp.comp
      (pr_fSub.comp (hk2.pair (c0.pair c1)))
      (pr_fAnd.comp
        (pr_fAllSing.comp hk2 (pr_fImp.comp
          (pr_fSub.comp (hk3.pair (c0.pair c2)))
          (pr_fOr.comp
            (pr_fPrefix.comp (hk3.pair (c1.pair c0)))
            (pr_fPrefix.comp (hk3.pair (c0.pair c1))))))
        (pr_fAnd.comp
          (pr_fOr.comp
            (pr_fSucc0.comp (hk2.pair (c0.pair c1)))
            (pr_fSucc1.comp (hk2.pair (c0.pair c1))))
          (pr_fExSing.comp hk2 (pr_fAnd.comp
            (pr_fSub.comp (hk3.pair (c0.pair (Primrec.nat_add.comp hx c3))))
            (pr_fPrefix.comp (hk3.pair (c1.pair c0))))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fInfinite])

lemma pr_fFinite : Primrec₂ fFinite := by
  change Primrec (fun p : ℕ × ℕ => fFinite p.1 p.2)
  exact Primrec.of_eq (pr_fNeg.comp pr_fInfinite) (fun p => by dsimp only [fFinite, Function.uncurry])

lemma fExSingN_eq_foldr (ar n : ℕ) (p : S2SProg) :
    fExSingN ar n p = (List.range n).foldr (fun j acc => fExSing (ar + j) acc) p := by
  induction n generalizing ar with
  | zero => simp [fExSingN]
  | succ m ih =>
    rw [fExSingN, ih (ar + 1)]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldr_cons, List.foldr_map]
    have hfn : (fun j acc => fExSing (ar + 1 + j) acc) = (fun x y => fExSing (ar + (x + 1)) y) := by
      funext j acc; congr 1; omega
    simp only [Nat.add_zero, hfn]

lemma fAllSingN_eq_foldr (ar n : ℕ) (p : S2SProg) :
    fAllSingN ar n p = (List.range n).foldr (fun j acc => fAllSing (ar + j) acc) p := by
  induction n generalizing ar with
  | zero => simp [fAllSingN]
  | succ m ih =>
    rw [fAllSingN, ih (ar + 1)]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldr_cons, List.foldr_map]
    have hfn : (fun j acc => fAllSing (ar + 1 + j) acc) = (fun x y => fAllSing (ar + (x + 1)) y) := by
      funext j acc; congr 1; omega
    simp only [Nat.add_zero, hfn]

lemma pr_fExSingN : Primrec (fun p : (ℕ × ℕ) × S2SProg => fExSingN p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℕ × ℕ) × S2SProg => fExSingN p.1.1 p.1.2 p.2) =
      fun p => (List.range p.1.2).foldr (fun j acc => fExSing (p.1.1 + j) acc) p.2 :=
    funext fun ⟨⟨ar, n⟩, p⟩ => fExSingN_eq_foldr ar n p
  rw [heq]
  exact pr_list_foldr (primrec_list_range.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    (pr_fExSing.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma pr_fAllSingN : Primrec (fun p : (ℕ × ℕ) × S2SProg => fAllSingN p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℕ × ℕ) × S2SProg => fAllSingN p.1.1 p.1.2 p.2) =
      fun p => (List.range p.1.2).foldr (fun j acc => fAllSing (p.1.1 + j) acc) p.2 :=
    funext fun ⟨⟨ar, n⟩, p⟩ => fAllSingN_eq_foldr ar n p
  rw [heq]
  exact pr_list_foldr (primrec_list_range.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    (pr_fAllSing.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

-- Primrec for SlotModel S2S macros and fValid*
lemma pr_idxKeep : Primrec₂ idxKeep := Primrec.nat_add
lemma pr_idxKind : Primrec₂ idxKind :=
  Primrec.to₂ (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd)
lemma pr_idxEdge : Primrec (fun p : ℕ × ℕ × ℕ => idxEdge p.1 p.2.1 p.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
    (Primrec.snd.comp Primrec.snd)
lemma pr_idxDAtom : Primrec₂ idxDAtom :=
  Primrec.to₂ (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
    Primrec.snd)
lemma pr_idxFire : Primrec (fun p : ℕ × ℕ × ℕ => idxFire p.1 p.2.1 p.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

lemma pr_nAtoms : Primrec₂ nAtoms :=
  Primrec.to₂ (Primrec.list_length.comp (pr_allRawAtoms.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
lemma pr_nFirings : Primrec₂ nFirings :=
  Primrec.to₂ (Primrec.list_length.comp (pr_allRawFirings.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
lemma pr_baseArity : Primrec₂ baseArity :=
  Primrec.to₂ (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
      (pr_nAtoms.comp Primrec.fst Primrec.snd))
    (pr_nFirings.comp Primrec.fst Primrec.snd))

lemma pr_fBorn : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => fBorn p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : D => p.2.2) := Primrec.snd.comp Primrec.snd
  have h := pr_fAnd.comp
    (pr_fSub.comp (har.pair (hu.pair (Primrec.nat_add.comp hoff hs))))
    (pr_fNeg.comp (pr_fSub.comp (har.pair (hu.pair (Primrec.nat_add.comp hoff (pr_idxKeep.comp hk hs))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fBorn, idxPres])

lemma pr_fBirthOf : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => fBirthOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have h := pr_fAnd.comp
    (pr_fBorn.comp ((hk.pair (har.pair hoff)).pair (hs.pair hu)))
    (pr_fAnd.comp
      (pr_fPrefix.comp (har.pair (hu.pair hw)))
      (pr_fAllSing.comp har (pr_fImp.comp
        (pr_fAnd.comp
          (pr_fStrictPrefix.comp (har1.pair ((Primrec.nat_add.comp hu (Primrec.const 1)).pair (Primrec.const 0))))
          (pr_fPrefix.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hw (Primrec.const 1))))))
        (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxKeep.comp hk hs))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fBirthOf])

lemma pr_fDirectE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fDirectE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have h := pr_fExSing.comp har (pr_fAnd.comp
    (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hs1.pair ((Primrec.nat_add.comp hu1 (Primrec.const 1)).pair (Primrec.const 0)))))
    (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hs2.pair ((Primrec.nat_add.comp hu2 (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxEdge.comp (hk.pair (hs1.pair hs2)))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fDirectE])

lemma pr_fClosedE : Primrec (fun p : ℕ × ℕ × ℕ => fClosedE p.1 p.2.1 p.2.2) := by
  let D0 := ℕ × ℕ × ℕ
  have hk0 : Primrec (fun p : D0 => p.1) := Primrec.fst
  have har0 : Primrec (fun p : D0 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hoff0 : Primrec (fun p : D0 => p.2.2) := Primrec.snd.comp Primrec.snd
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk0.comp Primrec.fst
  let D2 := D1 × ℕ
  have p0 : Primrec (fun q : D2 => q.1.1) := Primrec.fst.comp Primrec.fst
  have hk := hk0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have ha : Primrec (fun q : D2 => q.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun q : D2 => q.2) := Primrec.snd
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have har2 := Primrec.nat_add.comp har (Primrec.const 2)
  have hoff2 := Primrec.nat_add.comp hoff (Primrec.const 2)
  have hka := Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) ha) (Primrec.const 2)
  have hkb := Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hb) (Primrec.const 2)
  have hbody2 := pr_fAllSing.comp har (pr_fAllSing.comp har1 (pr_fImp.comp
    (pr_fAnd.comp (pr_fSub.comp (har2.pair ((Primrec.const 1).pair hka)))
      (pr_fDirectE.comp ((hk.pair (har2.pair hoff2)).pair ((ha.pair (Primrec.const 1)).pair (hb.pair (Primrec.const 0))))))
    (pr_fSub.comp (har2.pair ((Primrec.const 0).pair hkb)))))
  have hbody1 := primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂ hbody2)
  have h := pr_fAndList.comp har0 (pr_list_flatMap (primrec_list_range.comp hk0) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fClosedE])

lemma pr_fReflTransE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fReflTransE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hark := Primrec.nat_add.comp har hk
  have hoffk := Primrec.nat_add.comp hoff hk
  have h := pr_fAllN.comp hk (pr_fImp.comp
    (pr_fAnd.comp
      (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu1 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs1))))
      (pr_fClosedE.comp (hk.pair (hark.pair hoffk))))
    (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu2 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs2)))))
  exact Primrec.of_eq h (fun p => by dsimp only [fReflTransE])

lemma pr_fTransE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fTransE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hark := Primrec.nat_add.comp har hk
  have hoffk := Primrec.nat_add.comp hoff hk
  have hbase :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let hb : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hk' := hk.comp p0
    let hark' := hark.comp p0
    let hoffk' := hoffk.comp p0
    let hs1' := hs1.comp p0
    let hu1' := hu1.comp p0
    let hark1 := Primrec.nat_add.comp hark' (Primrec.const 1)
    let hoffk1 := Primrec.nat_add.comp hoffk' (Primrec.const 1)
    pr_fAndList.comp hark (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp hark' (pr_fImp.comp
        (pr_fDirectE.comp ((hk'.pair (hark1.pair hoffk1)).pair
          ((hs1'.pair (Primrec.nat_add.comp (Primrec.nat_add.comp hu1' hk') (Primrec.const 1))).pair (hb.pair (Primrec.const 0)))))
        (pr_fSub.comp (hark1.pair ((Primrec.const 0).pair
          (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk' (Primrec.const 1)) hb) (Primrec.const 1)))))))))
  have h := pr_fAllN.comp hk (pr_fImp.comp
    (pr_fAnd.comp hbase (pr_fClosedE.comp (hk.pair (hark.pair hoffk))))
    (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu2 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs2)))))
  exact Primrec.of_eq h (fun p => by dsimp only [fTransE])

lemma pr_fInD : Primrec (fun p : (ℕ × ℕ × ℕ) × (List RawAtom × ℕ × List (ℕ × ℕ)) =>
    fInD p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let D0 := (ℕ × ℕ × ℕ) × (List RawAtom × ℕ × List (ℕ × ℕ))
  have hk0 : Primrec (fun p : D0 => p.1.1) := Primrec.fst.comp Primrec.fst
  have har0 : Primrec (fun p : D0 => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff0 : Primrec (fun p : D0 => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hatoms0 : Primrec (fun p : D0 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hrel0 : Primrec (fun p : D0 => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hvals0 : Primrec (fun p : D0 => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let D1 := D0 × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk := hk0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have hat := hatoms0.comp p0
  have hrel := hrel0.comp p0
  have hvals := hvals0.comp p0
  have hra := (pr_getD (0, [])).comp hat haIdx
  have hcond : Primrec (fun q : D1 =>
      decide ((q.1.2.1.getD q.2 (0, [])).1 = q.1.2.2.1 ∧
        (q.1.2.1.getD q.2 (0, [])).2.length = q.1.2.2.2.length ∧
        (List.range q.1.2.2.2.length).all (fun j =>
          decide ((q.1.2.1.getD q.2 (0, [])).2.getD j 0 = (q.1.2.2.2.getD j (0, 0)).1)))) := by
    have h1 := pr_eq_b.comp (Primrec.fst.comp hra) hrel
    have h2 := pr_eq_b.comp (Primrec.list_length.comp (Primrec.snd.comp hra)) (Primrec.list_length.comp hvals)
    let D2 := D1 × ℕ
    have p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    have hj : Primrec (fun q : D2 => q.2) := Primrec.snd
    have h3 := pr_list_all (primrec_list_range.comp (Primrec.list_length.comp hvals)) (Primrec.to₂
      (pr_eq_b.comp (primrec_getD0.comp (Primrec.snd.comp (hra.comp p1)) hj)
        (Primrec.fst.comp ((pr_getD (0, 0)).comp (hvals.comp p1) hj))))
    refine Primrec.of_eq (pr_and_b.comp h1 (pr_and_b.comp h2 h3)) ?_
    intro q; apply Bool.eq_iff_iff.mpr; simp [Bool.and_eq_true, decide_eq_true_eq]
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hthen :=
    let D2 := D1 × (ℕ × ℕ)
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxDAtom.comp hk haIdx)))))
      (pr_fAndList.comp har1 (primrec_list_map hvals (Primrec.to₂
        (pr_fBirthOf.comp (((hk.comp p1).pair ((har1.comp p1).pair (hoff1.comp p1))).pair
          ((Primrec.fst.comp hp).pair ((Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1)).pair (Primrec.const 0)))))))))
  have hbody1 := pr_ite_bool hcond hthen (pr_fFalse.comp har)
  have h := pr_fOrList.comp har0 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hatoms0)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fInD])

lemma pr_fInF : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((List RawRule × List (ℕ × ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ)))) =>
    fInF p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D0 := ((ℕ × ℕ) × (ℕ × ℕ)) × ((List RawRule × List (ℕ × ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ))))
  have hk0 : Primrec (fun p : D0 => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA0 : Primrec (fun p : D0 => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har0 : Primrec (fun p : D0 => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff0 : Primrec (fun p : D0 => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hrules0 : Primrec (fun p : D0 => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hfirs0 : Primrec (fun p : D0 => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hevS0 : Primrec (fun p : D0 => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hevU0 : Primrec (fun p : D0 => p.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hrel0 : Primrec (fun p : D0 => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvals0 : Primrec (fun p : D0 => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let D1 := D0 × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk := hk0.comp p0
  have hnA := hnA0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have hrules := hrules0.comp p0
  have hfirs := hfirs0.comp p0
  have hevS := hevS0.comp p0
  have hevU := hevU0.comp p0
  have hrel := hrel0.comp p0
  have hvals := hvals0.comp p0
  have hf := (pr_getD (0, 0, [])).comp hfirs hfIdx
  have hr := (pr_getD ([], [])).comp hrules (Primrec.fst.comp (Primrec.snd.comp hf))
  have hhv := pr_rHeadVars.comp hr
  have hcond_any :=
    let D2 := D1 × RawAtom
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hb : Primrec (fun q : D2 => q.2) := Primrec.snd
    let h1 := pr_eq_b.comp (Primrec.fst.comp hb) (hrel.comp p1)
    let h2 := pr_eq_b.comp (Primrec.list_length.comp (Primrec.snd.comp hb)) (Primrec.list_length.comp (hvals.comp p1))
    let D3 := D2 × ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let p1' : Primrec (fun q : D3 => q.1.1) := p1.comp p2
    let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
    let h3 := pr_list_all (primrec_list_range.comp (Primrec.list_length.comp (hvals.comp p1))) (Primrec.to₂
      (pr_eq_b.comp
        (primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1')))
          (pr_idxOfNat.comp (hhv.comp p1')
            (primrec_getD0.comp (Primrec.snd.comp (hb.comp p2)) hj)))
        (Primrec.fst.comp ((pr_getD (0, 0)).comp (hvals.comp p1') hj))))
    pr_list_any (Primrec.snd.comp hr) (Primrec.to₂ (pr_and_b.comp h1 (pr_and_b.comp h2 h3)))
  have hcond : Primrec (fun q : D1 =>
      decide ((q.1.2.1.2.getD q.2 (0, 0, [])).1 = q.1.2.2.1.1 ∧
      (q.1.2.1.1.getD (q.1.2.1.2.getD q.2 (0, 0, [])).2.1 ([], [])).2.any (fun b =>
        decide (b.1 = q.1.2.2.2.1 ∧ b.2.length = q.1.2.2.2.2.length ∧
          (List.range q.1.2.2.2.2.length).all (fun j =>
            decide ((q.1.2.1.2.getD q.2 (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (q.1.2.1.1.getD (q.1.2.1.2.getD q.2 (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
              (q.1.2.2.2.2.getD j (0, 0)).1)))) = true)) :=
    Primrec.of_eq (pr_and_b.comp (pr_eq_b.comp (Primrec.fst.comp hf) hevS) hcond_any)
      (fun q => by
        apply Bool.eq_iff_iff.mpr
        simp [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true])
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hthen :=
    let D2 := D1 × (ℕ × ℕ)
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hevS.pair ((Primrec.nat_add.comp hevU (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fAnd.comp
        (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxFire.comp (hk.pair (hnA.pair hfIdx)))))))
        (pr_fAndList.comp har1 (primrec_list_map hvals (Primrec.to₂
          (pr_fBirthOf.comp (((hk.comp p1).pair ((har1.comp p1).pair (hoff1.comp p1))).pair
            ((Primrec.fst.comp hp).pair ((Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1)).pair (Primrec.const 0))))))))))
  have hbody1 := pr_ite_bool hcond hthen (pr_fFalse.comp har)
  have h := pr_fOrList.comp har0 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs0)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fInF])

lemma pr_fEvCond : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) =>
    fEvCond p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hmode : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hcur : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hev : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.of_eq (pr_nat_cases hmode (pr_fTrue.comp har) (Primrec.to₂
    (pr_nat_cases Primrec.snd
      (pr_fTransE.comp (((hk.comp Primrec.fst).pair ((har.comp Primrec.fst).pair (hoff.comp Primrec.fst))).pair
        ((hev.comp Primrec.fst).pair (hcur.comp Primrec.fst))))
      (Primrec.to₂ (pr_fNeg.comp (pr_fReflTransE.comp
        (((hk.comp (Primrec.fst.comp Primrec.fst)).pair
          ((har.comp (Primrec.fst.comp Primrec.fst)).pair (hoff.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((hcur.comp (Primrec.fst.comp Primrec.fst)).pair (hev.comp (Primrec.fst.comp Primrec.fst)))))))))) ?_
  rintro ⟨⟨k, ar, off⟩, mode, ⟨curS, curU⟩, ⟨evS, evU⟩⟩
  match mode with | 0 | 1 | _ + 2 => rfl

lemma pr_fInInst : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((List RawAtom × List RawRule × List (ℕ × ℕ × List ℕ)) × (ℕ × List (ℕ × ℕ)))) =>
    fInInst p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((List RawAtom × List RawRule × List (ℕ × ℕ × List ℕ)) × (ℕ × List (ℕ × ℕ))))
  have hk : Primrec (fun p : D => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA : Primrec (fun p : D => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hmode : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hcurS : Primrec (fun p : D => p.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hcurU : Primrec (fun p : D => p.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hatoms : Primrec (fun p : D => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hrules : Primrec (fun p : D => p.2.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hfirs : Primrec (fun p : D => p.2.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hrel : Primrec (fun p : D => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvals : Primrec (fun p : D => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let D1 := D × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have hevS : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk' := hk.comp p0
  have hnA' := hnA.comp p0
  have har' := har.comp p0
  have hoff' := hoff.comp p0
  have har1 := Primrec.nat_add.comp har' (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff' (Primrec.const 1)
  have hvals' :=
    let D2 := D1 × (ℕ × ℕ)
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    primrec_list_map (hvals.comp p0)
      (Primrec.to₂ ((Primrec.fst.comp hp).pair (Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1))))
  have hbody1 := pr_fExSing.comp har' (pr_fAnd.comp
    (pr_fBorn.comp ((hk'.pair (har1.pair hoff1)).pair (hevS.pair (Primrec.const 0))))
    (pr_fAnd.comp
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxKind.comp hk' hevS)))))
      (pr_fAnd.comp
        (pr_fEvCond.comp ((hk'.pair (har1.pair hoff1)).pair
          ((hmode.comp p0).pair (((hcurS.comp p0).pair (Primrec.nat_add.comp (hcurU.comp p0) (Primrec.const 1))).pair (hevS.pair (Primrec.const 0))))))
        (pr_fInF.comp (((hk'.pair hnA').pair (har1.pair hoff1)).pair
          (((hrules.comp p0).pair (hfirs.comp p0)).pair
            ((hevS.pair (Primrec.const 0)).pair ((hrel.comp p0).pair hvals'))))))))
  have h := pr_fOr.comp
    (pr_fInD.comp ((hk.pair (har.pair hoff)).pair (hatoms.pair (hrel.pair hvals))))
    (pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂ hbody1)))
  exact Primrec.of_eq h (fun p => by dsimp only [fInInst])

lemma pr_fOccInU : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((List RawAtom × List (ℕ × ℕ × List ℕ)) × (ℕ × ℕ))) =>
    fOccInU p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((List RawAtom × List (ℕ × ℕ × List ℕ)) × (ℕ × ℕ)))
  have hk : Primrec (fun p : D => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA : Primrec (fun p : D => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hcurS : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hcurU : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hatoms : Primrec (fun p : D => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hfirs : Primrec (fun p : D => p.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hvalS : Primrec (fun p : D => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvalU : Primrec (fun p : D => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hleft :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hvalS.pair ((Primrec.nat_add.comp hvalU (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fOrList.comp har1 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hatoms)) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp (Primrec.snd.comp ((pr_getD (0, [])).comp (hatoms.comp p0) haIdx)) (hvalS.comp p0))
          (pr_fSub.comp ((har1.comp p0).pair ((Primrec.const 0).pair
            (Primrec.nat_add.comp (hoff1.comp p0) (pr_idxDAtom.comp (hk.comp p0) haIdx)))))
          (pr_fFalse.comp (har1.comp p0)))))))
  have hright :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let hevS : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hk' := hk.comp p0
    let hnA' := hnA.comp p0
    let har' := har.comp p0
    let hoff' := hoff.comp p0
    let har1' := Primrec.nat_add.comp har' (Primrec.const 1)
    let hoff1' := Primrec.nat_add.comp hoff' (Primrec.const 1)
    let har2' := Primrec.nat_add.comp har' (Primrec.const 2)
    let hoff2' := Primrec.nat_add.comp hoff' (Primrec.const 2)
    let hvalS' := hvalS.comp p0
    let hvalU' := hvalU.comp p0
    let hfirs' := hfirs.comp p0
    let horF :=
      let D2 := D1 × ℕ
      let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
      let hfIdx : Primrec (fun q : D2 => q.2) := Primrec.snd
      let hf := (pr_getD (0, 0, [])).comp (hfirs'.comp p1) hfIdx
      pr_fOrList.comp har2' (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs')) (Primrec.to₂
        (pr_ite_eq_and_bool (Primrec.fst.comp hf) (hevS.comp p1)
          (pr_memNat.comp (Primrec.snd.comp (Primrec.snd.comp hf)) (hvalS'.comp p1))
          (pr_fSub.comp ((har2'.comp p1).pair ((Primrec.const 0).pair
            (Primrec.nat_add.comp (hoff2'.comp p1)
              (pr_idxFire.comp ((hk'.comp p1).pair ((hnA'.comp p1).pair hfIdx)))))))
          (pr_fFalse.comp (har2'.comp p1)))))
    pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fExSing.comp har' (pr_fAnd.comp
        (pr_fBorn.comp ((hk'.pair (har1'.pair hoff1')).pair (hevS.pair (Primrec.const 0))))
        (pr_fAnd.comp
          (pr_fSub.comp (har1'.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1' (pr_idxKind.comp hk' hevS)))))
          (pr_fAnd.comp
            (pr_fNeg.comp (pr_fReflTransE.comp ((hk'.pair (har1'.pair hoff1')).pair
              (((hcurS.comp p0).pair (Primrec.nat_add.comp (hcurU.comp p0) (Primrec.const 1))).pair (hevS.pair (Primrec.const 0))))))
            (pr_fExSing.comp har1' (pr_fAnd.comp
              (pr_fBirthOf.comp ((hk'.pair (har2'.pair hoff2')).pair (hevS.pair ((Primrec.const 1).pair (Primrec.const 0)))))
              (pr_fAnd.comp
                (pr_fBirthOf.comp ((hk'.pair (har2'.pair hoff2')).pair (hvalS'.pair ((Primrec.nat_add.comp hvalU' (Primrec.const 2)).pair (Primrec.const 0)))))
                horF)))))))))
  exact Primrec.of_eq (pr_fOr.comp hleft hright) (fun p => by dsimp only [fOccInU])

lemma pr_fValidStruct : Primrec₂ fValidStruct := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidStruct p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  have hc1 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp (pr_fIsRoot.comp har1p (Primrec.const 0))
        (pr_fNeg.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair
          (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKeep.comp hk1 hs))))))))))
  have hc2 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fSub.comp (har1.pair ((pr_idxKeep.comp hk1 hs).pair hs)))))
  have hc3 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hkp := Primrec.nat_add.comp (Primrec.const 1) (pr_idxKeep.comp hk1 hs)
    let hpr := Primrec.nat_add.comp (Primrec.const 1) hs
    let hkd := Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs)
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fAnd.comp
        (pr_fImp.comp (pr_fSucc0.comp (har1p.pair ((Primrec.const 0).pair hkp)))
          (pr_fAnd.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hpr)))
            (pr_fIff.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hkd)))
              (pr_fSucc0.comp (har1p.pair ((Primrec.const 0).pair hkd))))))
        (pr_fImp.comp (pr_fSucc1.comp (har1p.pair ((Primrec.const 0).pair hkp)))
          (pr_fAnd.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hpr)))
            (pr_fIff.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hkd)))
              (pr_fSucc1.comp (har1p.pair ((Primrec.const 0).pair hkd))))))))))
  have hc4 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let hat1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hda := pr_idxDAtom.comp hk1 haIdx
    let D2 := D1 × ℕ
    let hk2 : Primrec (fun q : D2 => q.1.1.1) := hk1.comp Primrec.fst
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hda2 := hda.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAndList.comp har1 (primrec_list_map
      (Primrec.snd.comp ((pr_getD (0, [])).comp hat1 haIdx)) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fSub.comp (har2.pair (hda2.pair hs2)))
          (pr_fDisjoint.comp (har2.pair (hda2.pair (pr_idxKind.comp hk2 hs2)))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hnA) (Primrec.to₂ hinner))
  have hc5 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let D2 := D1 × ℕ
    let hk2 : Primrec (fun q : D2 => q.1.1.1) := hk1.comp Primrec.fst
    let har2 := har.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : D2 => q.1)))
    let hs1 : Primrec (fun q : D2 => q.1.2) := Primrec.snd.comp Primrec.fst
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hed := pr_idxEdge.comp (hk2.pair (hs1.pair hs2))
    let hinner := primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂
      (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair hs1)))
        (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair (pr_idxKind.comp hk2 hs1))))
          (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair hs2)))
            (pr_fSub.comp (har2.pair (hed.pair (pr_idxKind.comp hk2 hs2))))))))
    pr_fAndList.comp har (pr_list_flatMap (primrec_list_range.comp hk) (Primrec.to₂ hinner))
  have hc6 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hf := (pr_getD (0, 0, [])).comp hfirs1 hfIdx
    let hfi := pr_idxFire.comp (hk1.pair (hnA1.pair hfIdx))
    let D2 := D1 × ℕ
    let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hfi2 := hfi.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAnd.comp (pr_fSub.comp (har1.pair (hfi.pair (Primrec.fst.comp hf))))
      (pr_fAnd.comp (pr_fSub.comp (har1.pair (hfi.pair (pr_idxKind.comp hk1 (Primrec.fst.comp hf)))))
        (pr_fAndList.comp har1 (primrec_list_map (Primrec.snd.comp (Primrec.snd.comp hf)) (Primrec.to₂
          (pr_fAnd.comp
            (pr_fSub.comp (har2.pair (hfi2.pair hs2)))
            (pr_fDisjoint.comp (har2.pair (hfi2.pair (pr_idxKind.comp hk2 hs2)))))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs)) (Primrec.to₂ hinner))
  have hc7 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hnA) (Primrec.to₂
      (pr_fFinite.comp har1 (pr_idxDAtom.comp hk1 haIdx))))
  have h := pr_fAndList.comp har
    (Primrec.list_cons.comp hc1 (Primrec.list_cons.comp hc2 (Primrec.list_cons.comp hc3
      (Primrec.list_cons.comp hc4 (Primrec.list_cons.comp hc5 (Primrec.list_cons.comp hc6
        (Primrec.list_cons.comp hc7 (Primrec.const ([] : List S2SProg)))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidStruct, idxPres])

lemma pr_fValidEv : Primrec₂ fValidEv := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidEv p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := pr_nAtoms.comp hk hraw
  have har := pr_baseArity.comp hk hraw
  have hc8 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fEx.comp (pr_fAnd.comp
        (pr_fAllSing.comp har1p (pr_fIff.comp (pr_fSub.comp (har2p.pair ((Primrec.const 0).pair (Primrec.const 1))))
          (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har2p.pair (Primrec.const 2))).pair (hs.pair (Primrec.const 0))))
            (pr_fSub.comp (har2p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 2) (pr_idxKind.comp hk1 hs))))))))
        (pr_fInfinite.comp har1p (Primrec.const 0))))))
  have hc9 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
    let har3p := Primrec.nat_add.comp har1 (Primrec.const 3)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hex_part :=
      let D2 := D1 × ℕ
      let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hnA2 := hnA1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hfirs2 := hfirs1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let har2p2 := har2p.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hs2 := hs.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hfIdx : Primrec (fun q : D2 => q.2) := Primrec.snd
      pr_fExSing.comp har1p (pr_fOrList.comp har2p
        (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs1)) (Primrec.to₂
          (pr_ite_eq (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs2 hfIdx)) hs2
            (pr_fAnd.comp
              (pr_fBirthOf.comp ((hk2.pair (har2p2.pair (Primrec.const 2))).pair (hs2.pair ((Primrec.const 1).pair (Primrec.const 0)))))
              (pr_fSub.comp (har2p2.pair ((Primrec.const 0).pair
                (Primrec.nat_add.comp (Primrec.const 2) (pr_idxFire.comp (hk2.pair (hnA2.pair hfIdx))))))))
            (pr_fFalse.comp har2p2)))))
    let hun_part :=
      let D2 := D1 × ℕ
      let hfirs2 := hfirs1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let D3 := D2 × ℕ
      let hbase : Primrec (fun q : D3 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hk3 := hk1.comp hbase
      let hnA3 := hnA1.comp hbase
      let hfirs3 := hfirs1.comp hbase
      let har3p3 := har3p.comp hbase
      let hs3 := hs.comp hbase
      let hf1 : Primrec (fun q : D3 => q.1.2) := Primrec.snd.comp Primrec.fst
      let hf2 : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hconcl := pr_ite_eq hf1 hf2
        (pr_fSub.comp (har3p3.pair ((Primrec.const 1).pair (Primrec.const 0))))
        (pr_fFalse.comp har3p3)
      let hthen := pr_fImp.comp
        (pr_fAnd.comp (pr_fBirthOf.comp ((hk3.pair (har3p3.pair (Primrec.const 3))).pair (hs3.pair ((Primrec.const 2).pair (Primrec.const 1)))))
          (pr_fAnd.comp (pr_fBirthOf.comp ((hk3.pair (har3p3.pair (Primrec.const 3))).pair (hs3.pair ((Primrec.const 2).pair (Primrec.const 0)))))
            (pr_fAnd.comp
              (pr_fSub.comp (har3p3.pair ((Primrec.const 1).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxFire.comp (hk3.pair (hnA3.pair hf1)))))))
              (pr_fSub.comp (har3p3.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxFire.comp (hk3.pair (hnA3.pair hf2))))))))))
        hconcl
      let hbody3 := pr_ite_and_eq
        (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs3 hf1)) hs3
        (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs3 hf2)) hs3
        hthen (pr_fTrue.comp har3p3)
      pr_fAllSing.comp har1p (pr_fAllSing.comp har2p (pr_fAndList.comp har3p
        (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp hfirs1)) (Primrec.to₂
          (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs2)) (Primrec.to₂ hbody3))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        (pr_fAnd.comp hex_part hun_part)))))
  have hc10 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        (pr_fNeg.comp (pr_fTransE.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair ((hs.pair (Primrec.const 0)).pair (hs.pair (Primrec.const 0))))))))))
  have hc11 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let D2 := D1 × ℕ
    let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2p := Primrec.nat_add.comp har2 (Primrec.const 2)
    let har3p := Primrec.nat_add.comp har2 (Primrec.const 3)
    let hs2 := hs.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs' : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAndList.comp har1p (primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂
      (pr_fEx.comp (pr_fAnd.comp
        (pr_fAllSing.comp har2p (pr_fIff.comp (pr_fSub.comp (har3p.pair ((Primrec.const 0).pair (Primrec.const 1))))
          (pr_fAnd.comp (pr_fBorn.comp ((hk2.pair (har3p.pair (Primrec.const 3))).pair (hs'.pair (Primrec.const 0))))
            (pr_fAnd.comp (pr_fSub.comp (har3p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxKind.comp hk2 hs')))))
              (pr_fTransE.comp ((hk2.pair (har3p.pair (Primrec.const 3))).pair ((hs'.pair (Primrec.const 0)).pair (hs2.pair (Primrec.const 2)))))))))
        (pr_fFinite.comp har2p (Primrec.const 0))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        hinner))))
  have h := pr_fAndList.comp har
    (Primrec.list_cons.comp hc8 (Primrec.list_cons.comp hc9
      (Primrec.list_cons.comp hc10 (Primrec.list_cons.comp hc11 (Primrec.const ([] : List S2SProg))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidEv])

lemma pr_fValidFire : Primrec₂ fValidFire := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidFire p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
  have hraw1 : Primrec (fun q : D1 => q.1.2) := hraw.comp Primrec.fst
  have hatoms1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hf := (pr_getD (0, 0, [])).comp hfirs1 hfIdx
  have hr := (pr_getD ([], [])).comp (Primrec.snd.comp hraw1) (Primrec.fst.comp (Primrec.snd.comp hf))
  have hhv := pr_rHeadVars.comp hr
  have hbov := pr_rBodyOnlyVars.comp hr
  have hevars := pr_rExistVars.comp hr
  have hnh := Primrec.list_length.comp hhv
  have hnb := Primrec.list_length.comp hbov
  have hne := Primrec.list_length.comp hevars
  have har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
  have har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
  have har2h := Primrec.nat_add.comp har2p hnh
  have hoff2h := Primrec.nat_add.comp (Primrec.const 2) hnh
  have hhb_part :=
    let D2 := D1 × ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hj : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fAndList.comp har2h (primrec_list_map (primrec_list_range.comp hnh) (Primrec.to₂
      (pr_fBirthOf.comp (((hk1.comp p1).pair ((har2h.comp p1).pair (hoff2h.comp p1))).pair
        ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1))) hj).pair
          ((Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnh.comp p1) (Primrec.const 1)) hj).pair
            (Primrec.nat_add.comp (hnh.comp p1) (Primrec.const 1))))))))
  have hbody_part :=
    let D2 := D1 × List ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hk2 := hk1.comp p1
    let hraw2 := hraw1.comp p1
    let hatoms2 := hatoms1.comp p1
    let hfirs2 := hfirs1.comp p1
    let hnA2 := hnA1.comp p1
    let hf2 := hf.comp p1
    let hr2 := hr.comp p1
    let hhv2 := hhv.comp p1
    let hbov2 := hbov.comp p1
    let har2h2 := har2h.comp p1
    let hoff2h2 := hoff2h.comp p1
    let hnb2 := hnb.comp p1
    let hnh2 := hnh.comp p1
    let harB := Primrec.nat_add.comp har2h2 hnb2
    let hoffB := Primrec.nat_add.comp hoff2h2 hnb2
    let hbSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hokB :=
      let D3 := D2 × ℕ
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (hbSlots.comp p2) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnb2.comp p2) (Primrec.const 1)) hj
      pr_fAndList.comp harB (primrec_list_map (primrec_list_range.comp hnb2) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk2.comp p2).pair ((harB.comp p2).pair (hoffB.comp p2))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harB.comp p2).pair (hidx.pair
            (Primrec.nat_add.comp (hoffB.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
    let hatB :=
      let D3 := D2 × RawAtom
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let ha : Primrec (fun q : D3 => q.2) := Primrec.snd
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hbov4 := hbov2.comp p3
      let hhv4 := hhv2.comp p3
      let hf4 := hf2.comp p3
      let hnb4 := hnb2.comp p3
      let hnh4 := hnh2.comp p3
      let hbSlots4 := hbSlots.comp p3
      let hmap := primrec_list_map (Primrec.snd.comp ha) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hbov4 hx)
          ((primrec_getD0.comp hbSlots4 (pr_idxOfNat.comp hbov4 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb4 (Primrec.const 1)) (pr_idxOfNat.comp hbov4 hx)))
          ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp hf4)) (pr_idxOfNat.comp hhv4 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnh4 (Primrec.const 1)) (pr_idxOfNat.comp hhv4 hx)) hnb4))))
      pr_fAndList.comp harB (primrec_list_map (Primrec.fst.comp hr2) (Primrec.to₂
        (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harB.comp p2).pair (hoffB.comp p2))).pair
          (((Primrec.const 1).pair ((Primrec.fst.comp (hf2.comp p2)).pair (Primrec.nat_add.comp (hnh2.comp p2) (hnb2.comp p2)))).pair
            (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
              ((Primrec.fst.comp ha).pair hmap)))))))
    pr_fOrList.comp har2h (primrec_list_map (pr_allTuples.comp hk1 hnb) (Primrec.to₂
      (pr_fExSingN.comp ((har2h2.pair hnb2).pair (pr_fAnd.comp hokB hatB)))))
  have hhead_part :=
    let D2 := D1 × List ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hk2 := hk1.comp p1
    let hraw2 := hraw1.comp p1
    let hatoms2 := hatoms1.comp p1
    let hfirs2 := hfirs1.comp p1
    let hnA2 := hnA1.comp p1
    let hf2 := hf.comp p1
    let hr2 := hr.comp p1
    let hhv2 := hhv.comp p1
    let hev2 := hevars.comp p1
    let har2h2 := har2h.comp p1
    let hoff2h2 := hoff2h.comp p1
    let hne2 := hne.comp p1
    let hnh2 := hnh.comp p1
    let harE := Primrec.nat_add.comp har2h2 hne2
    let hoffE := Primrec.nat_add.comp hoff2h2 hne2
    let heSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hokE :=
      let D3 := D2 × ℕ
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (heSlots.comp p2) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hne2.comp p2) (Primrec.const 1)) hj
      pr_fAndList.comp harE (primrec_list_map (primrec_list_range.comp hne2) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk2.comp p2).pair ((harE.comp p2).pair (hoffE.comp p2))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harE.comp p2).pair (hidx.pair
            (Primrec.nat_add.comp (hoffE.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
    let hatE :=
      let D3 := D2 × RawAtom
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hb : Primrec (fun q : D3 => q.2) := Primrec.snd
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hev4 := hev2.comp p3
      let hhv4 := hhv2.comp p3
      let hf4 := hf2.comp p3
      let hne4 := hne2.comp p3
      let hnh4 := hnh2.comp p3
      let heSlots4 := heSlots.comp p3
      let hmap := primrec_list_map (Primrec.snd.comp hb) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hev4 hx)
          ((primrec_getD0.comp heSlots4 (pr_idxOfNat.comp hev4 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hne4 (Primrec.const 1)) (pr_idxOfNat.comp hev4 hx)))
          ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp hf4)) (pr_idxOfNat.comp hhv4 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnh4 (Primrec.const 1)) (pr_idxOfNat.comp hhv4 hx)) hne4))))
      pr_fAndList.comp harE (primrec_list_map (Primrec.snd.comp hr2) (Primrec.to₂
        (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harE.comp p2).pair (hoffE.comp p2))).pair
          (((Primrec.const 2).pair ((Primrec.fst.comp (hf2.comp p2)).pair (Primrec.nat_add.comp (hnh2.comp p2) (hne2.comp p2)))).pair
            (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
              ((Primrec.fst.comp hb).pair hmap)))))))
    pr_fNeg.comp (pr_fOrList.comp har2h (primrec_list_map (pr_allTuples.comp hk1 hne) (Primrec.to₂
      (pr_fExSingN.comp ((har2h2.pair hne2).pair (pr_fAnd.comp hokE hatE))))))
  have hfresh_part :=
    let D2 := D1 × ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hx : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hix := pr_idxOfNat.comp (hhv.comp p1) hx
    pr_fAndList.comp har2h (primrec_list_map hevars (Primrec.to₂
      (pr_fNeg.comp (pr_fOccInU.comp ((((hk1.comp p1).pair (hnA1.comp p1)).pair ((har2h.comp p1).pair (hoff2h.comp p1))).pair
        (((Primrec.fst.comp (hf.comp p1)).pair (hnh.comp p1)).pair
          (((hatoms1.comp p1).pair (hfirs1.comp p1)).pair
            ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1))) hix).pair
              (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnh.comp p1) (Primrec.const 1)) hix)))))))))
  have hbody1 := pr_fAllSing.comp har1 (pr_fImp.comp
    (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxFire.comp (hk1.pair (hnA1.pair hfIdx)))))))
    (pr_fExSing.comp har1p (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk1.pair (har2p.pair (Primrec.const 2))).pair ((Primrec.fst.comp hf).pair ((Primrec.const 0).pair (Primrec.const 1)))))
      (pr_fExSingN.comp ((har2p.pair hnh).pair (pr_fAnd.comp hhb_part (pr_fAnd.comp hbody_part (pr_fAnd.comp hhead_part hfresh_part))))))))
  have h := pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidFire])

lemma pr_fValidModel : Primrec₂ fValidModel := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidModel p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
  have hraw1 : Primrec (fun q : D1 => q.1.2) := hraw.comp Primrec.fst
  have hatoms1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hrIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hr := (pr_getD ([], [])).comp (Primrec.snd.comp hraw1) hrIdx
  have hbv := pr_rBodyVars.comp hr
  have hevars := pr_rExistVars.comp hr
  have hnb := Primrec.list_length.comp hbv
  have hne := Primrec.list_length.comp hevars
  let D2 := D1 × List ℕ
  have p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
  have hk2 := hk1.comp p1
  have hraw2 := hraw1.comp p1
  have hatoms2 := hatoms1.comp p1
  have hfirs2 := hfirs1.comp p1
  have hnA2 := hnA1.comp p1
  have har2 := har1.comp p1
  have hr2 := hr.comp p1
  have hbv2 := hbv.comp p1
  have hev2 := hevars.comp p1
  have hnb2 := hnb.comp p1
  have hne2 := hne.comp p1
  have harB := Primrec.nat_add.comp har2 hnb2
  have hbSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
  have hokB :=
    let D3 := D2 × ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
    let hsl := primrec_getD0.comp (hbSlots.comp p2) hj
    let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnb2.comp p2) (Primrec.const 1)) hj
    pr_fAndList.comp harB (primrec_list_map (primrec_list_range.comp hnb2) (Primrec.to₂
      (pr_fAnd.comp
        (pr_fBorn.comp (((hk2.comp p2).pair ((harB.comp p2).pair (hnb2.comp p2))).pair (hsl.pair hidx)))
        (pr_fNeg.comp (pr_fSub.comp ((harB.comp p2).pair (hidx.pair
          (Primrec.nat_add.comp (hnb2.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
  have hatB :=
    let D3 := D2 × RawAtom
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let ha : Primrec (fun q : D3 => q.2) := Primrec.snd
    let D4 := D3 × ℕ
    let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
    let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
    let hbv4 := hbv2.comp p3
    let hnb4 := hnb2.comp p3
    let hbSlots4 := hbSlots.comp p3
    let hmap := primrec_list_map (Primrec.snd.comp ha) (Primrec.to₂
      ((primrec_getD0.comp hbSlots4 (pr_idxOfNat.comp hbv4 hx)).pair
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb4 (Primrec.const 1)) (pr_idxOfNat.comp hbv4 hx))))
    pr_fAndList.comp harB (primrec_list_map (Primrec.fst.comp hr2) (Primrec.to₂
      (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harB.comp p2).pair (hnb2.comp p2))).pair
        (((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.const 0))).pair
          (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
            ((Primrec.fst.comp ha).pair hmap)))))))
  have hex_part :=
    let D3 := D2 × List ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let hk3 := hk2.comp p2
    let hraw3 := hraw2.comp p2
    let hatoms3 := hatoms2.comp p2
    let hfirs3 := hfirs2.comp p2
    let hnA3 := hnA2.comp p2
    let hr3 := hr2.comp p2
    let hbv3 := hbv2.comp p2
    let hev3 := hev2.comp p2
    let hbSlots3 := hbSlots.comp p2
    let harB3 := harB.comp p2
    let hnb3 := hnb2.comp p2
    let hne3 := hne2.comp p2
    let harE := Primrec.nat_add.comp harB3 hne3
    let hoffE := Primrec.nat_add.comp hnb3 hne3
    let heSlots : Primrec (fun q : D3 => q.2) := Primrec.snd
    let hokE :=
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (heSlots.comp p3) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hne3.comp p3) (Primrec.const 1)) hj
      pr_fAndList.comp harE (primrec_list_map (primrec_list_range.comp hne3) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk3.comp p3).pair ((harE.comp p3).pair (hoffE.comp p3))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harE.comp p3).pair (hidx.pair
            (Primrec.nat_add.comp (hoffE.comp p3) (pr_idxKind.comp (hk3.comp p3) hsl)))))))))
    let hatE :=
      let D4 := D3 × RawAtom
      let p3 : Primrec (fun q : D4 => q.1) := Primrec.fst
      let hb : Primrec (fun q : D4 => q.2) := Primrec.snd
      let D5 := D4 × ℕ
      let p4 : Primrec (fun q : D5 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D5 => q.2) := Primrec.snd
      let hev5 := hev3.comp p4
      let hbv5 := hbv3.comp p4
      let hnb5 := hnb3.comp p4
      let hne5 := hne3.comp p4
      let hbSlots5 := hbSlots3.comp p4
      let heSlots5 := heSlots.comp p4
      let hmap := primrec_list_map (Primrec.snd.comp hb) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hev5 hx)
          ((primrec_getD0.comp heSlots5 (pr_idxOfNat.comp hev5 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hne5 (Primrec.const 1)) (pr_idxOfNat.comp hev5 hx)))
          ((primrec_getD0.comp hbSlots5 (pr_idxOfNat.comp hbv5 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb5 (Primrec.const 1)) (pr_idxOfNat.comp hbv5 hx)) hne5))))
      pr_fAndList.comp harE (primrec_list_map (Primrec.snd.comp hr3) (Primrec.to₂
        (pr_fInInst.comp ((((hk3.comp p3).pair (hnA3.comp p3)).pair ((harE.comp p3).pair (hoffE.comp p3))).pair
          (((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.const 0))).pair
            (((hatoms3.comp p3).pair ((Primrec.snd.comp (hraw3.comp p3)).pair (hfirs3.comp p3))).pair
              ((Primrec.fst.comp hb).pair hmap)))))))
    pr_fOrList.comp harB (primrec_list_map (pr_allTuples.comp hk2 hne2) (Primrec.to₂
      (pr_fExSingN.comp ((harB3.pair hne3).pair (pr_fAnd.comp hokE hatE)))))
  have hbody2 := pr_fAllSingN.comp ((har2.pair hnb2).pair (pr_fImp.comp (pr_fAnd.comp hokB hatB) hex_part))
  have hbody1 := pr_fAndList.comp har1 (primrec_list_map (pr_allTuples.comp hk1 hnb) (Primrec.to₂ hbody2))
  have h := pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp (Primrec.snd.comp hraw))) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidModel])

lemma pr_fValidBody : Primrec₂ fValidBody := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidBody p.1 p.2)
  exact Primrec.of_eq
    (pr_fAnd.comp pr_fValidStruct (pr_fAnd.comp pr_fValidEv (pr_fAnd.comp pr_fValidFire pr_fValidModel)))
    (fun p => by dsimp only [fValidBody, Function.uncurry])

lemma pr_buildS2S : Primrec₂ buildS2S := by
  change Primrec (fun p : ℕ × RawRuleSet => buildS2S p.1 p.2)
  exact Primrec.of_eq (pr_fExN.comp pr_baseArity pr_fValidBody)
    (fun p => by dsimp only [buildS2S, Function.uncurry])

theorem solve_H1 : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H1 := by
  intro W cW
  let c : List Bool → List (ℕ × ℕ × ℕ × ℕ) := fun l =>
    match decRuleSet l with
    | none => []
    | some raw => buildS2S (W l) raw
  have hc : Computable c :=
    Computable.of_eq
      (Computable.option_casesOn pr_decRuleSet.to_comp (Computable.const ([] : List (ℕ × ℕ × ℕ × ℕ)))
        (Computable.to₂ (pr_buildS2S.to_comp.comp (cW.comp Computable.fst) Computable.snd)))
      (fun l => by cases h : decRuleSet l <;> simp [c, h])
  refine ⟨c, hc, fun rs _ => ?_⟩
  have hdec : c (encRuleSet rs) = buildS2S (W (encRuleSet rs)) (toRaw rs) := by
    simp [c, decRuleSet_encRuleSet]
  rw [hdec]
  have hsem := ha_sem_buildS2S (W (encRuleSet rs)) (toRaw rs)
  have hfold : (buildS2S (W (encRuleSet rs)) (toRaw rs)).foldl evalStep [] =
      [(0, semOf (buildS2S (W (encRuleSet rs)) (toRaw rs)))] := hsem.1.rep []
  change (match (buildS2S (W (encRuleSet rs)) (toRaw rs)).foldl evalStep [] with
      | (0, P) :: _ => P (fun _ => 0)
      | _ => False) ↔ H3Target rs (W (encRuleSet rs))
  rw [hfold]
  exact hsem.2.trans h3Target_iff_slotModel.symm

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1

theorem OMA.solution : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H1 :=
  OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1.solve_H1
