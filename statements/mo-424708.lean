import Mathlib.ModelTheory.Semantics

/-
# Predicative typed set theory and the consistency strength of PA and Z₂

Source: https://mathoverflow.net/questions/424708

Extend the first-order language of set theory `{∈}` with a total unary function symbol `τ` and a
binary relation symbol `<`, defining types by `∃ x, α = τ(x)`. The predicative typed set theory
`PTSTheory` comprises Extensionality, the type axioms (Transitivity, Connectedness, the
Well-Foundedness schema, Increment, and Infinity), Typing
`(∀ y ∈ x, τ(y) < τ(k)) ↔ τ(x) ≤ τ(k)`, the strict predicative typed comprehension schema (with
parameter types `< α`, all quantifiers restricted to `τ(k) < α`, and `lim τ `` φ^α = α`),
Countability, and Choice. The modified theory `ImpPTSTheory` replaces `<` by `≤` in the parameter
and quantifier restrictions of typed comprehension and omits Countability.

This formalizes both questions: `PTSTheory` interprets first-order Peano arithmetic `PA`, and
`ImpPTSTheory` interprets full second-order arithmetic `Z₂`.
-/

namespace OMA.S_mo_424708

open FirstOrder FirstOrder.Language

universe u

/-- Shift a bounded-variable substitution under a universal quantifier. -/
def shiftSubst {m k : ℕ} (σ : Fin m → Fin k) : Fin (m + 1) → Fin (k + 1) :=
  Fin.lastCases (Fin.last k) (fun i => Fin.castSucc (σ i))

/-- Reindex the bounded variables of a formula without free variables. -/
def substVars {L : FirstOrder.Language} :
    ∀ {m k : ℕ}, (Fin m → Fin k) → L.BoundedFormula Empty m → L.BoundedFormula Empty k
  | _, _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, σ, BoundedFormula.equal t₁ t₂ =>
      BoundedFormula.equal (t₁.relabel (Sum.map id σ)) (t₂.relabel (Sum.map id σ))
  | _, _, σ, BoundedFormula.rel R ts =>
      BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map id σ))
  | _, _, σ, BoundedFormula.imp f₁ f₂ =>
      BoundedFormula.imp (substVars σ f₁) (substVars σ f₂)
  | _, _, σ, BoundedFormula.all f =>
      BoundedFormula.all (substVars (shiftSubst σ) f)

/-- Bounded variable term `&i` in a formula with no free variables. -/
def bv {L : FirstOrder.Language} {k : ℕ} (i : Fin k) : L.Term (Empty ⊕ Fin k) :=
  Term.var (Sum.inr i)

/-- Atomic equality `bv i = bv j`. -/
def vEq {L : FirstOrder.Language} {k : ℕ} (i j : Fin k) : L.BoundedFormula Empty k :=
  Term.bdEqual (bv i) (bv j)

/-- Universal closure of a bounded formula without free variables. -/
def closeAll {L : FirstOrder.Language} : ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => closeAll (BoundedFormula.all φ)

/-- Two-element tuple `Fin 2 → α`. -/
def pair2 {α : Type*} (a b : α) : Fin 2 → α :=
  Fin.cases a (fun _ => b)

/-! ## Predicative and impredicative typed set theories in `{∈, τ, <}` -/

/-- Relational symbols of typed set theory: membership `∈` and type order `<`. -/
inductive TSRel : Type
  | mem : TSRel
  | lt : TSRel

/-- The mono-sorted language of set theory augmented with a total unary function symbol `τ` and a
binary relation symbol `<`. -/
def tsLang : FirstOrder.Language where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations
    | 2 => TSRel
    | _ => Empty

/-- Term `τ(t)` in `tsLang`. -/
def fTau {k : ℕ} (t : tsLang.Term (Empty ⊕ Fin k)) : tsLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := tsLang) (l := 1) () (fun _ => t)

/-- Lift a term across one new bound variable. -/
def wkTerm {L : FirstOrder.Language} {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    L.Term (Empty ⊕ Fin (k + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- Atomic membership `t₁ ∈ t₂` in `tsLang`. -/
def fMem {k : ℕ} (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := tsLang) (l := 2) TSRel.mem (pair2 t₁ t₂)

/-- Atomic order `t₁ < t₂` in `tsLang`. -/
def fLt {k : ℕ} (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := tsLang) (l := 2) TSRel.lt (pair2 t₁ t₂)

/-- Reflexive order `t₁ ≤ t₂ ⇔ t₁ < t₂ ∨ t₁ = t₂`. -/
def fLe {k : ℕ} (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) : tsLang.BoundedFormula Empty k :=
  fLt t₁ t₂ ⊔ Term.bdEqual t₁ t₂

/-- `α` is a type iff `∃ x, α = τ(x)`. -/
def fIsType {k : ℕ} (tα : tsLang.Term (Empty ⊕ Fin k)) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.ex (Term.bdEqual (wkTerm tα) (fTau (bv (Fin.last k))))

/-- Bounded universal quantification over types: `∀ α (type), φ`. -/
def forAllType {k : ℕ} (φ : tsLang.BoundedFormula Empty (k + 1)) :
    tsLang.BoundedFormula Empty k :=
  BoundedFormula.all ((fIsType (bv (Fin.last k))).imp φ)

/-- Bounded existential quantification over types: `∃ α (type), φ`. -/
def existsType {k : ℕ} (φ : tsLang.BoundedFormula Empty (k + 1)) :
    tsLang.BoundedFormula Empty k :=
  BoundedFormula.ex (fIsType (bv (Fin.last k)) ⊓ φ)

/-- Extensionality: `∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`. -/
def tsExtensionality : tsLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    ((BoundedFormula.all ((fMem (bv 2) (bv 0)).iff (fMem (bv 2) (bv 1)))).imp (vEq 0 1)))

/-- Types — Transitive: `∀ α β γ, α < β ∧ β < γ → α < γ`. -/
def tsTypeTrans : tsLang.Sentence :=
  forAllType (forAllType (forAllType
    ((fLt (bv 0) (bv 1) ⊓ fLt (bv 1) (bv 2)).imp (fLt (bv 0) (bv 2)))))

/-- Types — Connected: `∀ α β, α ≠ β ↔ (α < β ∨ β < α)`. -/
def tsTypeConn : tsLang.Sentence :=
  forAllType (forAllType ((vEq 0 1).not.iff (fLt (bv 0) (bv 1) ⊔ fLt (bv 1) (bv 0))))

/-- Types — Well-founded schema:
`∀ ū, (∃ α, φ(ū, α)) → ∃ β, φ(ū, β) ∧ ∀ α, φ(ū, α) → ¬ (α < β)`. -/
def tsTypeWF (n : ℕ) (φ : tsLang.BoundedFormula Empty (n + 1)) : tsLang.Sentence :=
  let σ : Fin (n + 1) → Fin (n + 2) :=
    Fin.lastCases (Fin.last (n + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
  closeAll ((existsType φ).imp
    (existsType (φ ⊓ forAllType
      ((substVars σ φ).imp (fLt (bv (Fin.last (n + 1)))
        (bv (Fin.castSucc (Fin.last n)))).not))))

/-- Types — Increment: `∀ α, ∃ β, α < β`. -/
def tsTypeIncr : tsLang.Sentence :=
  forAllType (existsType (fLt (bv 0) (bv 1)))

/-- Types — Infinity: `∃ λ ≠ 0, ∀ α < λ, ∃ β, α < β ∧ β < λ`, where `0` is the least type. -/
def tsTypeInf : tsLang.Sentence :=
  let isNotZero : tsLang.BoundedFormula Empty 1 := existsType (fLt (bv 1) (bv 0))
  existsType (isNotZero ⊓
    forAllType ((fLt (bv 1) (bv 0)).imp
      (existsType (fLt (bv 1) (bv 2) ⊓ fLt (bv 2) (bv 0)))))

/-- Typing: `∀ x k, (∀ y ∈ x, τ(y) < τ(k)) ↔ τ(x) ≤ τ(k)`. -/
def tsTyping : tsLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    ((BoundedFormula.all ((fMem (bv 2) (bv 0)).imp (fLt (fTau (bv 2)) (fTau (bv 1))))).iff
      (fLe (fTau (bv 0)) (fTau (bv 1)))))

/-- Relativize every quantifier in `φ` to `τ(k) < bv iα` (when `strict = true`) or
`τ(k) ≤ bv iα` (when `strict = false`). -/
def boundQuant (strict : Bool) :
    ∀ {k : ℕ}, Fin k → tsLang.BoundedFormula Empty k → tsLang.BoundedFormula Empty k
  | _, _, BoundedFormula.falsum => BoundedFormula.falsum
  | _, _, BoundedFormula.equal t₁ t₂ => BoundedFormula.equal t₁ t₂
  | _, _, BoundedFormula.rel R ts => BoundedFormula.rel R ts
  | _, iα, BoundedFormula.imp f₁ f₂ =>
      BoundedFormula.imp (boundQuant strict iα f₁) (boundQuant strict iα f₂)
  | k, iα, BoundedFormula.all f =>
      let guard : tsLang.BoundedFormula Empty (k + 1) :=
        if strict then fLt (fTau (bv (Fin.last k))) (bv (Fin.castSucc iα))
        else fLe (fTau (bv (Fin.last k))) (bv (Fin.castSucc iα))
      BoundedFormula.all (guard.imp (boundQuant strict (Fin.castSucc iα) f))

/-- Conjunction `⋀_{i < n} τ(x_i) < α` (for `strict = true`) or `⋀_{i < n} τ(x_i) ≤ α`
(for `strict = false`), in context `(α, x₀, …, x_{n-1})`. -/
def paramBounds (strict : Bool) (n : ℕ) :
    ∀ m : ℕ, (Fin m → Fin (n + 1)) → tsLang.BoundedFormula Empty (n + 1)
  | 0, _ => ⊤
  | m + 1, idx =>
      let one : tsLang.BoundedFormula Empty (n + 1) :=
        if strict then fLt (fTau (bv (idx (Fin.last m)))) (bv 0)
        else fLe (fTau (bv (idx (Fin.last m)))) (bv 0)
      paramBounds strict n m (fun i => idx (Fin.castSucc i)) ⊓ one

/-- Limit condition `lim τ `` ψ = α ⇔ ∀ ζ (type), (∀ y, ψ(α, x̄, y) → τ(y) < ζ) ↔ α ≤ ζ`. -/
def limTauEq (n : ℕ) (ψ : tsLang.BoundedFormula Empty (n + 2)) :
    tsLang.BoundedFormula Empty (n + 1) :=
  let σ : Fin (n + 2) → Fin (n + 3) :=
    Fin.lastCases (Fin.last (n + 2)) (fun i => Fin.castSucc (Fin.castSucc i))
  let iζ : Fin (n + 2) := Fin.last (n + 1)
  forAllType
    ((BoundedFormula.all
        ((substVars σ ψ).imp (fLt (fTau (bv (Fin.last (n + 2)))) (bv (Fin.castSucc iζ))))).iff
      (fLe (bv 0) (bv iζ)))

/-- Typed comprehension schema (strict `<` for `strict = true`, weak `≤` for `strict = false`):
for `φ` with free variables `(x₀, …, x_{n-1}, y)` (not containing `α`),
`∀ α (type) x₀ … x_{n-1}, (⋀_i τ(x_i) ◁ α) ∧ lim τ `` φ^α = α → ∃ x, ∀ y, y ∈ x ↔ φ^α`. -/
def tsTypedComp (strict : Bool) (n : ℕ)
    (φ : tsLang.BoundedFormula Empty (n + 1)) : tsLang.Sentence :=
  let liftφ : tsLang.BoundedFormula Empty (n + 2) := substVars Fin.succ φ
  let φα : tsLang.BoundedFormula Empty (n + 2) := boundQuant strict 0 liftφ
  let σ : Fin (n + 2) → Fin (n + 3) :=
    Fin.lastCases (Fin.last (n + 2)) (fun i => Fin.castSucc (Fin.castSucc i))
  let pbd : tsLang.BoundedFormula Empty (n + 1) := paramBounds strict n n Fin.succ
  let body : tsLang.BoundedFormula Empty (n + 1) :=
    (pbd ⊓ limTauEq n φα).imp
      (BoundedFormula.ex (BoundedFormula.all
        ((fMem (bv (Fin.last (n + 2))) (bv (Fin.castSucc (Fin.last (n + 1))))).iff
          (substVars σ φα))))
  closeAll ((fIsType (bv 0)).imp body)

/-- Pair formula `p = {a, b}` in `tsLang`. -/
def tsIsPair {k : ℕ} (ip ia ib : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.all
    ((fMem (bv (Fin.last k)) (bv (Fin.castSucc ip))).iff
      (vEq (Fin.last k) (Fin.castSucc ia) ⊔ vEq (Fin.last k) (Fin.castSucc ib)))

/-- Kuratowski ordered pair `p = ⟨a, b⟩ = {{a}, {a, b}}` in `tsLang`. -/
def tsIsKPair {k : ℕ} (ip ia ib : Fin k) : tsLang.BoundedFormula Empty k :=
  let wk : Fin k → Fin (k + 2) := fun i => Fin.castSucc (Fin.castSucc i)
  let is_ : Fin (k + 2) := Fin.castSucc (Fin.last k)
  let it_ : Fin (k + 2) := Fin.last (k + 1)
  BoundedFormula.ex (BoundedFormula.ex
    (tsIsPair is_ (wk ia) (wk ia) ⊓
      (tsIsPair it_ (wk ia) (wk ib) ⊓ tsIsPair (wk ip) is_ it_)))

/-- Membership of an ordered pair `⟨a, b⟩ ∈ r` in `tsLang`. -/
def tsMemPair {k : ℕ} (ia ib ir : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.ex
    (tsIsKPair (Fin.last k) (Fin.castSucc ia) (Fin.castSucc ib) ⊓
      fMem (bv (Fin.last k)) (bv (Fin.castSucc ir)))

/-- Choice: every set `x` admits a set `r` of ordered pairs strictly well-ordering `x`. -/
def tsChoice : tsLang.Sentence :=
  let rTrans : tsLang.BoundedFormula Empty 2 :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fMem (bv 2) (bv 0) ⊓ (fMem (bv 3) (bv 0) ⊓ fMem (bv 4) (bv 0))).imp
        ((tsMemPair 2 3 1 ⊓ tsMemPair 3 4 1).imp (tsMemPair 2 4 1)))))
  let rConn : tsLang.BoundedFormula Empty 2 :=
    BoundedFormula.all (BoundedFormula.all
      ((fMem (bv 2) (bv 0) ⊓ fMem (bv 3) (bv 0)).imp
        ((vEq 2 3).not.iff (tsMemPair 2 3 1 ⊔ tsMemPair 3 2 1))))
  let rWF : tsLang.BoundedFormula Empty 2 :=
    BoundedFormula.all
      ((BoundedFormula.ex (fMem (bv 3) (bv 2) ⊓ fMem (bv 3) (bv 0))).imp
        (BoundedFormula.ex
          ((fMem (bv 3) (bv 2) ⊓ fMem (bv 3) (bv 0)) ⊓
            BoundedFormula.all
              ((fMem (bv 4) (bv 2) ⊓ fMem (bv 4) (bv 0)).imp (tsMemPair 4 3 1).not))))
  BoundedFormula.all (BoundedFormula.ex (rTrans ⊓ (rConn ⊓ rWF)))

/-- Finite von Neumann ordinal predicate used to express `ω` for Countability. -/
def tsIsFinOrd {k : ℕ} (in_ : Fin k) : tsLang.BoundedFormula Empty k :=
  let isTr : ∀ {m : ℕ}, Fin m → tsLang.BoundedFormula Empty m := fun {m} ix =>
    BoundedFormula.all ((fMem (bv (Fin.last m)) (bv (Fin.castSucc ix))).imp
      (BoundedFormula.all
        ((fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.last m)))).imp
          (fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.castSucc ix)))))))
  let zOrS : ∀ {m : ℕ}, Fin m → tsLang.BoundedFormula Empty m := fun {m} ix =>
    BoundedFormula.all (fMem (bv (Fin.last m)) (bv (Fin.castSucc ix))).not ⊔
      BoundedFormula.ex (BoundedFormula.all
        ((fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.castSucc ix)))).iff
          (fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.last m))) ⊔
            vEq (Fin.last (m + 1)) (Fin.castSucc (Fin.last m)))))
  isTr in_ ⊓
    (BoundedFormula.all ((fMem (bv (Fin.last k)) (bv (Fin.castSucc in_))).imp
        (isTr (Fin.last k))) ⊓
      (zOrS in_ ⊓
        BoundedFormula.all ((fMem (bv (Fin.last k)) (bv (Fin.castSucc in_))).imp
          (zOrS (Fin.last k)))))

/-- Countability: every set `x` admits a set function `f` injecting `x` into finite ordinals. -/
def tsCountability : tsLang.Sentence :=
  let totalSingle : tsLang.BoundedFormula Empty 2 :=
    BoundedFormula.all ((fMem (bv 2) (bv 0)).imp
      (BoundedFormula.ex
        ((tsIsFinOrd 3 ⊓ tsMemPair 2 3 1) ⊓
          BoundedFormula.all ((tsMemPair 2 4 1).imp (vEq 4 3)))))
  let injective : tsLang.BoundedFormula Empty 2 :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fMem (bv 2) (bv 0) ⊓ fMem (bv 3) (bv 0)).imp
        ((tsMemPair 2 4 1 ⊓ tsMemPair 3 4 1).imp (vEq 2 3)))))
  BoundedFormula.all (BoundedFormula.ex (totalSingle ⊓ injective))

/-- The predicative typed set theory (with strict `<` comprehension, Countability, and Choice). -/
def PTSTheory : tsLang.Theory :=
  {tsExtensionality, tsTypeTrans, tsTypeConn, tsTypeIncr, tsTypeInf,
    tsTyping, tsCountability, tsChoice} ∪
  {σ | ∃ (n : ℕ) (φ : tsLang.BoundedFormula Empty (n + 1)), σ = tsTypeWF n φ} ∪
  {σ | ∃ (n : ℕ) (φ : tsLang.BoundedFormula Empty (n + 1)), σ = tsTypedComp true n φ}

/-- The modified typed set theory obtained by replacing `<` with `≤` in the quantifier and free-
variable restrictions of typed comprehension and removing the Countability principle. -/
def ImpPTSTheory : tsLang.Theory :=
  {tsExtensionality, tsTypeTrans, tsTypeConn, tsTypeIncr, tsTypeInf,
    tsTyping, tsChoice} ∪
  {σ | ∃ (n : ℕ) (φ : tsLang.BoundedFormula Empty (n + 1)), σ = tsTypeWF n φ} ∪
  {σ | ∃ (n : ℕ) (φ : tsLang.BoundedFormula Empty (n + 1)), σ = tsTypedComp false n φ}

/-! ## First-order Peano arithmetic `PA` and full second-order arithmetic `Z₂` -/

/-- Binary function symbols `+` and `×` of arithmetic. -/
inductive ArithBin : Type
  | add : ArithBin
  | mul : ArithBin

/-- The first-order language `{0, S, +, ×}` of Peano arithmetic. -/
def paLang : FirstOrder.Language where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => ArithBin
    | _ => Empty
  Relations _ := Empty

def paZero {k : ℕ} : paLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := paLang) (l := 0) () Fin.elim0

def paSucc {k : ℕ} (t : paLang.Term (Empty ⊕ Fin k)) : paLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := paLang) (l := 1) () (fun _ => t)

def paAdd {k : ℕ} (t₁ t₂ : paLang.Term (Empty ⊕ Fin k)) : paLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := paLang) (l := 2) ArithBin.add (pair2 t₁ t₂)

def paMul {k : ℕ} (t₁ t₂ : paLang.Term (Empty ⊕ Fin k)) : paLang.Term (Empty ⊕ Fin k) :=
  Term.func (L := paLang) (l := 2) ArithBin.mul (pair2 t₁ t₂)

def paSuccNeZero : paLang.Sentence :=
  BoundedFormula.all (Term.bdEqual (paSucc (bv 0)) paZero).not

def paSuccInj : paLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    ((Term.bdEqual (paSucc (bv 0)) (paSucc (bv 1))).imp (vEq 0 1)))

def paAddZero : paLang.Sentence :=
  BoundedFormula.all (Term.bdEqual (paAdd (bv 0) paZero) (bv 0))

def paAddSucc : paLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    (Term.bdEqual (paAdd (bv 0) (paSucc (bv 1))) (paSucc (paAdd (bv 0) (bv 1)))))

def paMulZero : paLang.Sentence :=
  BoundedFormula.all (Term.bdEqual (paMul (bv 0) paZero) paZero)

def paMulSucc : paLang.Sentence :=
  BoundedFormula.all (BoundedFormula.all
    (Term.bdEqual (paMul (bv 0) (paSucc (bv 1))) (paAdd (paMul (bv 0) (bv 1)) (bv 0))))

/-- Induction schema of `PA`: `∀ ū, φ(ū, 0) ∧ (∀ x, φ(ū, x) → φ(ū, S(x))) → ∀ x, φ(ū, x)`. -/
def paInduction (n : ℕ) (φ : paLang.BoundedFormula Empty (n + 1)) : paLang.Sentence :=
  let σ : Fin (n + 1) → Fin (n + 2) :=
    Fin.lastCases (Fin.last (n + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
  let φ0 : paLang.BoundedFormula Empty n :=
    BoundedFormula.all ((Term.bdEqual (bv (Fin.last n)) paZero).imp φ)
  let φStep : paLang.BoundedFormula Empty n :=
    BoundedFormula.all (φ.imp
      (BoundedFormula.all
        ((Term.bdEqual (bv (Fin.last (n + 1))) (paSucc (bv (Fin.castSucc (Fin.last n))))).imp
          (substVars σ φ))))
  closeAll ((φ0 ⊓ φStep).imp (BoundedFormula.all φ))

/-- First-order Peano arithmetic `PA`. -/
def PATheory : paLang.Theory :=
  {paSuccNeZero, paSuccInj, paAddZero, paAddSucc, paMulZero, paMulSucc} ∪
  {σ | ∃ (n : ℕ) (φ : paLang.BoundedFormula Empty (n + 1)), σ = paInduction n φ}

/-- Unary sort predicates `Num` (first-order numbers) and `Set` (second-order sets of numbers) of
`Z₂`. -/
inductive Z2Sort : Type
  | num : Z2Sort
  | set : Z2Sort

/-- Standard presentation of the language of second-order arithmetic `Z₂` with number sort `Num`,
set sort `Set`, arithmetic operations `{0, S, +, ×}`, and membership `∈`. -/
def z2Lang : FirstOrder.Language where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => ArithBin
    | _ => Empty
  Relations
    | 1 => Z2Sort
    | 2 => Unit
    | _ => Empty

def z2Zero {k : ℕ} : z2Lang.Term (Empty ⊕ Fin k) :=
  Term.func (L := z2Lang) (l := 0) () Fin.elim0

def z2Succ {k : ℕ} (t : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.Term (Empty ⊕ Fin k) :=
  Term.func (L := z2Lang) (l := 1) () (fun _ => t)

def z2Add {k : ℕ} (t₁ t₂ : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.Term (Empty ⊕ Fin k) :=
  Term.func (L := z2Lang) (l := 2) ArithBin.add (pair2 t₁ t₂)

def z2Mul {k : ℕ} (t₁ t₂ : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.Term (Empty ⊕ Fin k) :=
  Term.func (L := z2Lang) (l := 2) ArithBin.mul (pair2 t₁ t₂)

def z2IsNum {k : ℕ} (t : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := z2Lang) (l := 1) Z2Sort.num (fun _ => t)

def z2IsSet {k : ℕ} (t : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := z2Lang) (l := 1) Z2Sort.set (fun _ => t)

def z2Mem {k : ℕ} (tn tX : z2Lang.Term (Empty ⊕ Fin k)) : z2Lang.BoundedFormula Empty k :=
  BoundedFormula.rel (L := z2Lang) (l := 2) () (pair2 tn tX)

def forAllNum {k : ℕ} (φ : z2Lang.BoundedFormula Empty (k + 1)) :
    z2Lang.BoundedFormula Empty k :=
  BoundedFormula.all ((z2IsNum (bv (Fin.last k))).imp φ)

def forAllSet {k : ℕ} (φ : z2Lang.BoundedFormula Empty (k + 1)) :
    z2Lang.BoundedFormula Empty k :=
  BoundedFormula.all ((z2IsSet (bv (Fin.last k))).imp φ)

/-- The universe of `Z₂` is partitioned into disjoint sorts `Num` and `Set`, with `∈ ⊆ Num × Set`
and `Num` closed under `0, S, +, ×`. -/
def z2Sorts : z2Lang.Sentence :=
  BoundedFormula.all
    ((z2IsNum (bv 0) ⊔ z2IsSet (bv 0)) ⊓ (z2IsNum (bv 0) ⊓ z2IsSet (bv 0)).not) ⊓
  (BoundedFormula.all (BoundedFormula.all
      ((z2Mem (bv 0) (bv 1)).imp (z2IsNum (bv 0) ⊓ z2IsSet (bv 1)))) ⊓
    (z2IsNum z2Zero ⊓
      (forAllNum (z2IsNum (z2Succ (bv 0))) ⊓
        forAllNum (forAllNum
          (z2IsNum (z2Add (bv 0) (bv 1)) ⊓ z2IsNum (z2Mul (bv 0) (bv 1)))))))

/-- Basic Peano arithmetic laws on `Num` in `Z₂`. -/
def z2BasicArith : z2Lang.Sentence :=
  forAllNum (Term.bdEqual (z2Succ (bv 0)) z2Zero).not ⊓
  (forAllNum (forAllNum ((Term.bdEqual (z2Succ (bv 0)) (z2Succ (bv 1))).imp (vEq 0 1))) ⊓
    (forAllNum (Term.bdEqual (z2Add (bv 0) z2Zero) (bv 0)) ⊓
      (forAllNum (forAllNum
          (Term.bdEqual (z2Add (bv 0) (z2Succ (bv 1))) (z2Succ (z2Add (bv 0) (bv 1))))) ⊓
        (forAllNum (Term.bdEqual (z2Mul (bv 0) z2Zero) z2Zero) ⊓
          forAllNum (forAllNum
            (Term.bdEqual (z2Mul (bv 0) (z2Succ (bv 1)))
              (z2Add (z2Mul (bv 0) (bv 1)) (bv 0))))))))

/-- Set extensionality in `Z₂`: sets with the same number elements are equal. -/
def z2SetExt : z2Lang.Sentence :=
  forAllSet (forAllSet
    ((forAllNum ((z2Mem (bv 2) (bv 0)).iff (z2Mem (bv 2) (bv 1)))).imp (vEq 0 1)))

/-- Second-order induction in `Z₂`:
`∀ X ∈ Set, 0 ∈ X ∧ (∀ n ∈ Num, n ∈ X → S(n) ∈ X) → ∀ n ∈ Num, n ∈ X`. -/
def z2Induction : z2Lang.Sentence :=
  forAllSet
    ((z2Mem z2Zero (bv 0) ⊓
        forAllNum ((z2Mem (bv 1) (bv 0)).imp (z2Mem (z2Succ (bv 1)) (bv 0)))).imp
      (forAllNum (z2Mem (bv 1) (bv 0))))

/-- Full impredicative (`Π¹_∞`) comprehension schema of `Z₂`:
`∀ u₀ … u_{m-1}, ∃ X ∈ Set, ∀ n ∈ Num, n ∈ X ↔ φ(ū, n)` for every `z2Lang`-formula `φ` not
containing `X` free (allowing arbitrary number and set parameters and quantifiers). -/
def z2Comprehension (m : ℕ) (φ : z2Lang.BoundedFormula Empty (m + 1)) : z2Lang.Sentence :=
  let iX : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let in_ : Fin (m + 2) := Fin.last (m + 1)
  let σ : Fin (m + 1) → Fin (m + 2) :=
    Fin.lastCases in_ (fun i => Fin.castSucc (Fin.castSucc i))
  closeAll (BoundedFormula.ex
    (z2IsSet (bv (Fin.last m)) ⊓
      forAllNum ((z2Mem (bv in_) (bv iX)).iff (substVars σ φ))))

/-- Full second-order arithmetic `Z₂`. -/
def Z2Theory : z2Lang.Theory :=
  {z2Sorts, z2BasicArith, z2SetExt, z2Induction} ∪
  {σ | ∃ (m : ℕ) (φ : z2Lang.BoundedFormula Empty (m + 1)), σ = z2Comprehension m φ}

/-! ## First-order interpretability -/

/-- A one-dimensional parameter-free first-order syntactic translation from `L₁` into `L₂`. -/
structure Translation (L₁ L₂ : FirstOrder.Language) where
  dom : L₂.BoundedFormula Empty 1
  eqRel : L₂.BoundedFormula Empty 2
  rel : ∀ {k : ℕ}, L₁.Relations k → L₂.BoundedFormula Empty k
  funGraph : ∀ {k : ℕ}, L₁.Functions k → L₂.BoundedFormula Empty (k + 1)

def Translation.Carrier {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Type u :=
  {x : M // τ.dom.Realize Empty.elim (fun _ => x)}

def Translation.Eqv {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (a b : τ.Carrier M) : Prop :=
  τ.eqRel.Realize Empty.elim (pair2 a.1 b.1)

def Translation.QuotDom {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Type u :=
  Quot (τ.Eqv M)

def Translation.Admissible {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] : Prop :=
  Nonempty (τ.Carrier M) ∧
  Equivalence (τ.Eqv M) ∧
  (∀ {k : ℕ} (R : L₁.Relations k) (xs ys : Fin k → τ.Carrier M),
    (∀ i, τ.Eqv M (xs i) (ys i)) →
    (τ.rel R).Realize Empty.elim (fun i => (xs i).1) →
    (τ.rel R).Realize Empty.elim (fun i => (ys i).1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs ys : Fin k → τ.Carrier M) (a b : τ.Carrier M),
    (∀ i, τ.Eqv M (xs i) (ys i)) → τ.Eqv M a b →
    (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) →
    (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (ys i).1) b.1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs : Fin k → τ.Carrier M),
    ∃ a : τ.Carrier M,
      (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ∧
      ∀ b : τ.Carrier M,
        (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) b.1) →
        τ.Eqv M a b)

def Translation.InducesStructure {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (inst : L₁.Structure (τ.QuotDom M)) : Prop :=
  (∀ {k : ℕ} (R : L₁.Relations k) (xs : Fin k → τ.Carrier M),
    @Language.Structure.RelMap L₁ (τ.QuotDom M) inst k R
      (fun i => Quot.mk (τ.Eqv M) (xs i)) ↔
      (τ.rel R).Realize Empty.elim (fun i => (xs i).1)) ∧
  (∀ {k : ℕ} (f : L₁.Functions k) (xs : Fin k → τ.Carrier M) (a : τ.Carrier M),
    @Language.Structure.funMap L₁ (τ.QuotDom M) inst k f
      (fun i => Quot.mk (τ.Eqv M) (xs i)) = Quot.mk (τ.Eqv M) a ↔
      (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1))

/-- Theory `T₂` interprets theory `T₁` (`Interprets T₁ T₂`) if there exists a parameter-free
first-order translation `τ` from `L₁` into `L₂` that is admissible in every model `M ⊨ T₂` and
induces a model `τ(M) ⊨ T₁` (entailing in particular relative consistency of `T₁` from `T₂`). -/
def Interprets {L₁ L₂ : FirstOrder.Language} (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ τ : Translation L₁ L₂,
    ∀ (M : Type u) [L₂.Structure M], M ⊨ T₂ →
      τ.Admissible M ∧
      ∃ inst : L₁.Structure (τ.QuotDom M),
        τ.InducesStructure M inst ∧ @Theory.Model L₁ (τ.QuotDom M) inst T₁

/-- `PTSTheory` interprets first-order Peano arithmetic `PA`, and the `≤`-comprehension variant
`ImpPTSTheory` (without Countability) interprets full second-order arithmetic `Z₂`. -/
theorem main : Interprets.{u} PATheory PTSTheory ∧ Interprets.{u} Z2Theory ImpPTSTheory := by
  sorry

end OMA.S_mo_424708
