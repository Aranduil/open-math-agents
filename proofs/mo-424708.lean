import OMAStatements.S_mo_424708
import Mathlib.ModelTheory.Semantics

namespace OMA.P_mo_424708

open FirstOrder FirstOrder.Language OMA.S_mo_424708

universe u

@[local simp] lemma snoc_0_0 {α : Type*} (xs : Fin 0 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_0_s {α : Type*} {n : ℕ} (xs : Fin (n + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = xs 0 := by simp [Fin.snoc]
@[local simp] lemma snoc_1_1 {α : Type*} (xs : Fin 1 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_1_s {α : Type*} {n : ℕ} (xs : Fin (n + 2) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = xs 1 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_2_2 {α : Type*} (xs : Fin 2 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_2_s {α : Type*} {n : ℕ} (xs : Fin (n + 3) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = xs 2 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_3_3 {α : Type*} (xs : Fin 3 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 3 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_3_s {α : Type*} {n : ℕ} (xs : Fin (n + 4) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 3 = xs 3 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_4_4 {α : Type*} (xs : Fin 4 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 4 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_4_s {α : Type*} {n : ℕ} (xs : Fin (n + 5) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 4 = xs 4 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_5_5 {α : Type*} (xs : Fin 5 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 5 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_5_s {α : Type*} {n : ℕ} (xs : Fin (n + 6) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 5 = xs 5 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_6_6 {α : Type*} (xs : Fin 6 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 6 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_6_s {α : Type*} {n : ℕ} (xs : Fin (n + 7) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 6 = xs 6 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_7_7 {α : Type*} (xs : Fin 7 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 7 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_7_s {α : Type*} {n : ℕ} (xs : Fin (n + 8) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 7 = xs 7 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_8_8 {α : Type*} (xs : Fin 8 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 8 = a := by simp [Fin.snoc]
@[local simp] lemma snoc_8_s {α : Type*} {n : ℕ} (xs : Fin (n + 9) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 8 = xs 8 := by simp [Fin.snoc]; rfl
@[local simp] lemma snoc_last_c {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a (Fin.last n) = a := Fin.snoc_last (α := fun _ => α) a xs
@[local simp] lemma snoc_cast_c {α : Type*} {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin n) :
    Fin.snoc (α := fun _ => α) xs a (Fin.castSucc i) = xs i :=
  Fin.snoc_castSucc (α := fun _ => α) a xs i
@[local simp] lemma snoc_succ_cast {α : Type*} {n : ℕ} (xs : Fin (n + 1) → α) (a : α) (i : Fin n) :
    Fin.snoc (α := fun _ => α) xs a i.castSucc.succ = xs i.succ :=
  Fin.snoc_castSucc (α := fun _ => α) a xs i.succ
@[local simp] lemma snoc_succ_last {α : Type*} {n : ℕ} (xs : Fin (n + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a (Fin.last n).succ = a := Fin.snoc_last (α := fun _ => α) a xs
@[local simp] lemma cons_succ_c {α : Type*} {n : ℕ} (a : α) (xs : Fin n → α) (i : Fin n) :
    Fin.cons (α := fun _ => α) a xs i.succ = xs i := rfl
@[local simp] lemma cons_1_c {α : Type*} {n : ℕ} (a : α) (xs : Fin (n + 1) → α) :
    Fin.cons (α := fun _ => α) a xs 1 = xs 0 := rfl
@[local simp] lemma cons_2_c {α : Type*} {n : ℕ} (a : α) (xs : Fin (n + 2) → α) :
    Fin.cons (α := fun _ => α) a xs 2 = xs 1 := rfl
@[local simp] lemma cons_3_c {α : Type*} {n : ℕ} (a : α) (xs : Fin (n + 3) → α) :
    Fin.cons (α := fun _ => α) a xs 3 = xs 2 := rfl
@[local simp] lemma cons_zero_c {α : Type*} {n : ℕ} (a : α) (xs : Fin n → α) :
    Fin.cons (α := fun _ => α) a xs 0 = a := rfl
@[local simp] lemma cons_last_c {α : Type*} {n : ℕ} (a : α) (xs : Fin (n + 1) → α) :
    Fin.cons (α := fun _ => α) a xs (Fin.last (n + 1)) = xs (Fin.last n) := rfl

def exBlock {L : FirstOrder.Language} {k : ℕ} :
    ∀ m : ℕ, L.BoundedFormula Empty (k + m) → L.BoundedFormula Empty k
  | 0, φ => φ
  | m + 1, φ => exBlock m (BoundedFormula.ex φ)

lemma realize_exBlock {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ} :
    ∀ (m : ℕ) (φ : L.BoundedFormula Empty (k + m)) (vs : Fin k → M),
      (exBlock m φ).Realize Empty.elim vs ↔
        ∃ zs : Fin m → M, φ.Realize Empty.elim (Fin.append vs zs)
  | 0, φ, vs => by
      have h : Fin.append vs (Fin.elim0 : Fin 0 → M) = vs := by
        funext x; refine Fin.addCases (fun _ => by simp) (fun i => Fin.elim0 i) x
      exact ⟨fun hr => ⟨Fin.elim0, h.symm ▸ hr⟩,
        fun ⟨zs, hr⟩ => by rw [Subsingleton.elim zs Fin.elim0, h] at hr; exact hr⟩
  | m + 1, φ, vs => by
      simp only [exBlock, realize_exBlock m, BoundedFormula.realize_ex]
      constructor
      · rintro ⟨zs, z, hr⟩
        refine ⟨Fin.snoc zs z, ?_⟩
        have heq : Fin.append vs (Fin.snoc zs z) = Fin.snoc (Fin.append vs zs) z := by
          funext x; simp [Fin.append, Fin.addCases, Fin.snoc]
          split_ifs <;> first | rfl | omega
        rwa [heq]
      · rintro ⟨zs, hr⟩
        refine ⟨Fin.init zs, zs (Fin.last m), ?_⟩
        have heq : Fin.snoc (Fin.append vs (Fin.init zs)) (zs (Fin.last m)) = Fin.append vs zs := by
          funext x; simp [Fin.append, Fin.addCases, Fin.snoc, Fin.init]
          split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)
        rwa [heq]

@[simp] lemma pair2_zero {α : Type*} (a b : α) : pair2 a b 0 = a := rfl
@[simp] lemma pair2_one {α : Type*} (a b : α) : pair2 a b 1 = b := rfl

lemma pair2_comp {α β : Type*} (f : α → β) (a b : α) :
    f ∘ pair2 a b = pair2 (f a) (f b) := by
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

lemma fin2_eq_pair2 {α : Type*} (f : Fin 2 → α) : f = pair2 (f 0) (f 1) := by
  funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl

lemma realize_bv {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {k : ℕ} {v : Empty → M} (i : Fin k) (xs : Fin k → M) :
    (bv (L := L) i).realize (Sum.elim v xs) = xs i := rfl

lemma realize_wkTerm {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {k : ℕ} {v : Empty → M} (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) (a : M) :
    (wkTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [wkTerm, Term.realize_relabel]; congr 1; funext x
  cases x with | inl e => exact Empty.elim e | inr i => simp [Fin.snoc_castSucc]

lemma realize_substVars {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {v : Empty → M} :
    ∀ {m k : ℕ} (σ : Fin m → Fin k) (φ : L.BoundedFormula Empty m) (xs : Fin k → M),
      (substVars σ φ).Realize v xs ↔ φ.Realize v (xs ∘ σ)
  | _, _, _, BoundedFormula.falsum, _ => Iff.rfl
  | _, _, σ, BoundedFormula.equal t₁ t₂, xs => by
      simp only [substVars, BoundedFormula.Realize, Term.realize_relabel]
      have h : Sum.elim v xs ∘ Sum.map id σ = Sum.elim v (xs ∘ σ) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
      rw [h]
  | _, _, σ, BoundedFormula.rel R ts, xs => by
      simp only [substVars, BoundedFormula.Realize, Term.realize_relabel]
      have h : Sum.elim v xs ∘ Sum.map id σ = Sum.elim v (xs ∘ σ) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
      simp only [h]
  | _, _, σ, BoundedFormula.imp f₁ f₂, xs => by
      simp only [substVars, BoundedFormula.Realize,
        realize_substVars σ f₁ xs, realize_substVars σ f₂ xs]
  | _, _, σ, BoundedFormula.all f, xs => by
      simp only [substVars, BoundedFormula.Realize]
      refine forall_congr' fun a => ?_
      rw [realize_substVars (shiftSubst σ) f (Fin.snoc xs a)]
      have h : Fin.snoc xs a ∘ shiftSubst σ = Fin.snoc (xs ∘ σ) a := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shiftSubst]
      rw [h]

lemma realize_closeAll {L : FirstOrder.Language} {M : Type u} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      M ⊨ closeAll φ ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
      change φ.Realize default default ↔ ∀ xs : Fin 0 → M, φ.Realize Empty.elim xs
      rw [Subsingleton.elim (default : Empty → M) Empty.elim]
      exact ⟨fun h xs => by rw [Subsingleton.elim xs default]; exact h, fun h => h default⟩
  | k + 1, φ => by
      simp only [closeAll, realize_closeAll (k := k), BoundedFormula.realize_all]
      exact ⟨fun h xs => by simpa using h (Fin.init xs) (xs (Fin.last k)),
        fun h xs a => h (Fin.snoc xs a)⟩

/-! ### Semantic unpacking and common core of `PTSTheory` and `ImpPTSTheory` -/

def TMem {M : Type u} [tsLang.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := tsLang) (n := 2) TSRel.mem (pair2 x y)

def TLt {M : Type u} [tsLang.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := tsLang) (n := 2) TSRel.lt (pair2 x y)

def TLe {M : Type u} [tsLang.Structure M] (x y : M) : Prop := TLt x y ∨ x = y

def TTau {M : Type u} [tsLang.Structure M] (x : M) : M :=
  Language.Structure.funMap (L := tsLang) (n := 1) () (fun _ => x)

def TType {M : Type u} [tsLang.Structure M] (α : M) : Prop := ∃ x : M, α = TTau x

section TSCommon

variable {M : Type u} [tsLang.Structure M]

lemma realize_fTau {k : ℕ} {v : Empty → M} (t : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fTau t).realize (Sum.elim v xs) = TTau (t.realize (Sum.elim v xs)) := rfl

lemma realize_fMem {k : ℕ} {v : Empty → M}
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fMem t₁ t₂).Realize v xs ↔
      TMem (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Language.Structure.RelMap (L := tsLang) (n := 2) TSRel.mem
    (Term.realize (Sum.elim v xs) ∘ pair2 t₁ t₂) ↔ _
  rw [pair2_comp]; rfl

lemma realize_fLt {k : ℕ} {v : Empty → M}
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fLt t₁ t₂).Realize v xs ↔
      TLt (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Language.Structure.RelMap (L := tsLang) (n := 2) TSRel.lt
    (Term.realize (Sum.elim v xs) ∘ pair2 t₁ t₂) ↔ _
  rw [pair2_comp]; rfl

lemma realize_fLe {k : ℕ} {v : Empty → M}
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fLe t₁ t₂).Realize v xs ↔
      TLe (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [fLe, TLe, realize_fLt]

lemma realize_fIsType {k : ℕ} {v : Empty → M}
    (t : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fIsType t).Realize v xs ↔ TType (t.realize (Sum.elim v xs)) := by
  simp [fIsType, TType, realize_wkTerm, realize_fTau, realize_bv]

lemma realize_forAllType {k : ℕ} {v : Empty → M}
    (φ : tsLang.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (forAllType φ).Realize v xs ↔ ∀ α : M, TType α → φ.Realize v (Fin.snoc xs α) := by
  simp [forAllType, realize_fIsType, realize_bv]

lemma realize_existsType {k : ℕ} {v : Empty → M}
    (φ : tsLang.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (existsType φ).Realize v xs ↔ ∃ α : M, TType α ∧ φ.Realize v (Fin.snoc xs α) := by
  simp [existsType, realize_fIsType, realize_bv]

lemma realize_paramBounds (strict : Bool) (n : ℕ) :
    ∀ (m : ℕ) (idx : Fin m → Fin (n + 1)) (xs : Fin (n + 1) → M),
      (paramBounds strict n m idx).Realize Empty.elim xs ↔
        ∀ i : Fin m,
          if strict = true then TLt (TTau (xs (idx i))) (xs 0)
          else TLe (TTau (xs (idx i))) (xs 0)
  | 0, _, _ => by simp [paramBounds]
  | m + 1, idx, xs => by
      simp only [paramBounds, BoundedFormula.realize_inf,
        realize_paramBounds strict n m _ xs]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j => h1 j) i
        cases strict <;> simpa [realize_fLt, realize_fLe, realize_fTau, realize_bv] using h2
      · intro h
        refine ⟨fun j => h (Fin.castSucc j), ?_⟩
        have hl := h (Fin.last m)
        cases strict <;> simpa [realize_fLt, realize_fLe, realize_fTau, realize_bv] using hl

/-- Common deductive interface shared by `PTSTheory` (`strict = true`) and `ImpPTSTheory`
(`strict = false`). -/
def TSBase (strict : Bool) (M : Type u) [tsLang.Structure M] : Prop :=
  (strict = true ∧ M ⊨ PTSTheory) ∨ (strict = false ∧ M ⊨ ImpPTSTheory)

lemma tsbase_sent {strict : Bool} (hM : TSBase strict M) (σ : tsLang.Sentence)
    (hp : σ ∈ PTSTheory) (hi : σ ∈ ImpPTSTheory) : M ⊨ σ := by
  rcases hM with ⟨_, h⟩ | ⟨_, h⟩
  · exact Theory.Model.realize_of_mem σ hp
  · exact Theory.Model.realize_of_mem σ hi

lemma ts_ext {strict : Bool} (hM : TSBase strict M) {x y : M}
    (h : ∀ z : M, TMem z x ↔ TMem z y) : x = y := by
  have hs := tsbase_sent hM tsExtensionality
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsExtensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_fMem, vEq,
    BoundedFormula.realize_bdEqual, realize_bv] at hs
  exact hs x y fun z => by simpa [Fin.snoc] using h z

lemma ts_trans {strict : Bool} (hM : TSBase strict M) {α β γ : M}
    (hα : TType α) (hβ : TType β) (hγ : TType γ) (h₁ : TLt α β) (h₂ : TLt β γ) : TLt α γ := by
  have hs := tsbase_sent hM tsTypeTrans
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsTypeTrans, Sentence.Realize, Formula.Realize, realize_forAllType,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_fLt, realize_bv] at hs
  simpa [Fin.snoc] using hs α hα β hβ γ hγ
    ⟨by simpa [Fin.snoc] using h₁, by simpa [Fin.snoc] using h₂⟩

lemma ts_conn {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TType α) (hβ : TType β) : α ≠ β ↔ (TLt α β ∨ TLt β α) := by
  have hs := tsbase_sent hM tsTypeConn
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsTypeConn, Sentence.Realize, Formula.Realize, realize_forAllType,
    BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_sup,
    vEq, BoundedFormula.realize_bdEqual, realize_fLt, realize_bv] at hs
  simpa [Fin.snoc] using hs α hα β hβ

lemma ts_irrefl {strict : Bool} (hM : TSBase strict M) {α : M} (hα : TType α) : ¬ TLt α α :=
  fun h => ((ts_conn hM hα hα).mpr (Or.inl h)) rfl

lemma ts_trichotomy {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TType α) (hβ : TType β) : TLt α β ∨ α = β ∨ TLt β α := by
  by_cases h : α = β
  · exact Or.inr (Or.inl h)
  · rcases (ts_conn hM hα hβ).mp h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

lemma ts_not_lt {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TType α) (hβ : TType β) : ¬ TLt α β ↔ TLe β α := by
  constructor
  · intro h
    rcases ts_trichotomy hM hα hβ with h1 | rfl | h2
    · exact False.elim (h h1)
    · exact Or.inr rfl
    · exact Or.inl h2
  · rintro (h | rfl) hlt
    · exact ts_irrefl hM hα (ts_trans hM hα hβ hα hlt h)
    · exact ts_irrefl hM hα hlt

lemma ts_le_trans {strict : Bool} (hM : TSBase strict M) {α β γ : M}
    (hα : TType α) (hβ : TType β) (hγ : TType γ) (h₁ : TLe α β) (h₂ : TLe β γ) : TLe α γ := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (ts_trans hM hα hβ hγ h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

lemma ts_lt_of_lt_of_le {strict : Bool} (hM : TSBase strict M) {α β γ : M}
    (hα : TType α) (hβ : TType β) (hγ : TType γ) (h₁ : TLt α β) (h₂ : TLe β γ) : TLt α γ := by
  rcases h₂ with h₂ | rfl; exact ts_trans hM hα hβ hγ h₁ h₂; exact h₁

lemma ts_lt_of_le_of_lt {strict : Bool} (hM : TSBase strict M) {α β γ : M}
    (hα : TType α) (hβ : TType β) (hγ : TType γ) (h₁ : TLe α β) (h₂ : TLt β γ) : TLt α γ := by
  rcases h₁ with h₁ | rfl; exact ts_trans hM hα hβ hγ h₁ h₂; exact h₂

lemma ts_le_antisymm {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TType α) (hβ : TType β) (h₁ : TLe α β) (h₂ : TLe β α) : α = β := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact False.elim (ts_irrefl hM hα (ts_trans hM hα hβ hα h₁ h₂))
    · rfl
  · rfl

lemma ts_incr {strict : Bool} (hM : TSBase strict M) {α : M} (hα : TType α) :
    ∃ β : M, TType β ∧ TLt α β := by
  have hs := tsbase_sent hM tsTypeIncr
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsTypeIncr, Sentence.Realize, Formula.Realize, realize_forAllType,
    realize_existsType, realize_fLt, realize_bv] at hs
  rcases hs α hα with ⟨β, hβ, hlt⟩
  exact ⟨β, hβ, by simpa [Fin.snoc] using hlt⟩

lemma ts_inf {strict : Bool} (hM : TSBase strict M) :
    ∃ lam : M, TType lam ∧ (∃ γ : M, TType γ ∧ TLt γ lam) ∧
      ∀ α : M, TType α → TLt α lam → ∃ β : M, TType β ∧ TLt α β ∧ TLt β lam := by
  have hs := tsbase_sent hM tsTypeInf
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsTypeInf, Sentence.Realize, Formula.Realize, realize_existsType,
    realize_forAllType, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    realize_fLt, realize_bv] at hs
  rcases hs with ⟨lam, hlam, ⟨γ, hγ, hγl⟩, hst⟩
  refine ⟨lam, hlam, ⟨γ, hγ, by simpa [Fin.snoc] using hγl⟩, fun α hα hαl => ?_⟩
  rcases hst α hα (by simpa [Fin.snoc] using hαl) with ⟨β, hβ, h1, h2⟩
  exact ⟨β, hβ, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2⟩

lemma ts_typing {strict : Bool} (hM : TSBase strict M) (x : M) {ζ : M} (hζ : TType ζ) :
    (∀ y : M, TMem y x → TLt (TTau y) ζ) ↔ TLe (TTau x) ζ := by
  rcases hζ with ⟨k, rfl⟩
  have hs := tsbase_sent hM tsTyping
    (Or.inl (Or.inl (by simp))) (Or.inl (Or.inl (by simp)))
  simp only [tsTyping, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_imp, realize_fMem, realize_fLt,
    realize_fLe, realize_fTau, realize_bv] at hs
  simpa [Fin.snoc] using hs x k

lemma ts_tau_mem {strict : Bool} (hM : TSBase strict M) {x y : M} (h : TMem y x) :
    TLt (TTau y) (TTau x) :=
  (ts_typing hM x ⟨x, rfl⟩).mpr (Or.inr rfl) y h

def IsFO {k : ℕ} (P : (Fin k → M) → Prop) : Prop :=
  ∃ φ : tsLang.BoundedFormula Empty k, ∀ xs : Fin k → M, φ.Realize Empty.elim xs ↔ P xs

lemma IsFO.congr {k : ℕ} {P Q : (Fin k → M) → Prop} (hP : IsFO P) (h : ∀ xs, P xs ↔ Q xs) :
    IsFO Q := by rcases hP with ⟨φ, hφ⟩; exact ⟨φ, fun xs => (hφ xs).trans (h xs)⟩

lemma IsFO.eq {k : ℕ} (i j : Fin k) : IsFO (M := M) (fun xs => xs i = xs j) :=
  ⟨vEq i j, fun _ => Iff.rfl⟩
lemma IsFO.mem {k : ℕ} (i j : Fin k) : IsFO (M := M) (fun xs => TMem (xs i) (xs j)) :=
  ⟨fMem (bv i) (bv j), realize_fMem (bv i) (bv j)⟩
lemma IsFO.lt {k : ℕ} (i j : Fin k) : IsFO (M := M) (fun xs => TLt (xs i) (xs j)) :=
  ⟨fLt (bv i) (bv j), realize_fLt (bv i) (bv j)⟩
lemma IsFO.tau_eq {k : ℕ} (i j : Fin k) : IsFO (M := M) (fun xs => TTau (xs i) = xs j) :=
  ⟨Term.bdEqual (fTau (bv i)) (bv j), fun _ => Iff.rfl⟩
lemma IsFO.ttype {k : ℕ} (i : Fin k) : IsFO (M := M) (fun xs => TType (xs i)) :=
  ⟨fIsType (bv i), realize_fIsType (bv i)⟩
lemma IsFO.not {k : ℕ} {P : (Fin k → M) → Prop} (hP : IsFO P) : IsFO (fun xs => ¬ P xs) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ.not, fun xs => by simp [hφ xs]⟩
lemma IsFO.and {k : ℕ} {P Q : (Fin k → M) → Prop} (hP : IsFO P) (hQ : IsFO Q) :
    IsFO (fun xs => P xs ∧ Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩; exact ⟨φ ⊓ ψ, fun xs => by simp [hφ xs, hψ xs]⟩
lemma IsFO.or {k : ℕ} {P Q : (Fin k → M) → Prop} (hP : IsFO P) (hQ : IsFO Q) :
    IsFO (fun xs => P xs ∨ Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩; exact ⟨φ ⊔ ψ, fun xs => by simp [hφ xs, hψ xs]⟩
lemma IsFO.imp {k : ℕ} {P Q : (Fin k → M) → Prop} (hP : IsFO P) (hQ : IsFO Q) :
    IsFO (fun xs => P xs → Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩; exact ⟨φ.imp ψ, fun xs => by simp [hφ xs, hψ xs]⟩
lemma IsFO.all {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (hP : IsFO P) :
    IsFO (fun xs => ∀ a : M, P (Fin.snoc xs a)) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ.all, fun xs => by simp [hφ]⟩
lemma IsFO.ex {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (hP : IsFO P) :
    IsFO (fun xs => ∃ a : M, P (Fin.snoc xs a)) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ.ex, fun xs => by simp [hφ]⟩
lemma IsFO.comp {m k : ℕ} (σ : Fin m → Fin k) {P : (Fin m → M) → Prop} (hP : IsFO P) :
    IsFO (fun xs => P (xs ∘ σ)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨substVars σ φ, fun xs => (realize_substVars σ φ xs).trans (hφ (xs ∘ σ))⟩

lemma ts_wf {strict : Bool} (hM : TSBase strict M) {n : ℕ} {P : (Fin (n + 1) → M) → Prop}
    (hP : IsFO P) (u : Fin n → M) (hne : ∃ α : M, TType α ∧ P (Fin.snoc u α)) :
    ∃ β : M, TType β ∧ P (Fin.snoc u β) ∧
      ∀ α : M, TType α → P (Fin.snoc u α) → TLe β α := by
  rcases hP with ⟨φ, hφ⟩
  have hs := tsbase_sent hM (tsTypeWF n φ)
    (Or.inl (Or.inr ⟨n, φ, rfl⟩)) (Or.inl (Or.inr ⟨n, φ, rfl⟩))
  simp only [tsTypeWF, realize_closeAll, BoundedFormula.realize_imp, realize_existsType,
    realize_forAllType, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_substVars, realize_fLt, realize_bv] at hs
  rcases hne with ⟨α₀, hα₀, hP₀⟩
  rcases hs u ⟨α₀, hα₀, (hφ _).mpr hP₀⟩ with ⟨β, hβ, hPβ, hmin⟩
  refine ⟨β, hβ, (hφ _).mp hPβ, fun α hα hPα => (ts_not_lt hM hα hβ).mp fun hlt => ?_⟩
  have hcomp : (Fin.snoc (Fin.snoc u β) α ∘
      Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n => Fin.castSucc (Fin.castSucc i))) =
      Fin.snoc u α := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  exact hmin α hα (hcomp.symm ▸ (hφ _).mpr hPα) (by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hlt)

lemma ts_comp {strict : Bool} (hM : TSBase strict M) (n : ℕ)
    (φ : tsLang.BoundedFormula Empty (n + 1)) {α : M} (hα : TType α) (xs : Fin n → M)
    (hpbd : ∀ i : Fin n, if strict = true then TLt (TTau (xs i)) α else TLe (TTau (xs i)) α)
    (hlim : ∀ ζ : M, TType ζ →
      ((∀ y : M,
          (boundQuant strict 0 (substVars Fin.succ φ)).Realize Empty.elim
            (Fin.snoc (Fin.cons α xs) y) → TLt (TTau y) ζ) ↔ TLe α ζ)) :
    ∃ x : M, ∀ y : M, TMem y x ↔
      (boundQuant strict 0 (substVars Fin.succ φ)).Realize Empty.elim
        (Fin.snoc (Fin.cons α xs) y) := by
  have hs : M ⊨ tsTypedComp strict n φ := by
    rcases hM with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact @Theory.Model.realize_of_mem _ M _ PTSTheory h _ (Or.inr ⟨n, φ, rfl⟩)
    · exact @Theory.Model.realize_of_mem _ M _ ImpPTSTheory h _ (Or.inr ⟨n, φ, rfl⟩)
  simp only [tsTypedComp, limTauEq, realize_closeAll, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_forAllType, realize_fIsType, realize_paramBounds,
    realize_substVars, realize_fMem, realize_fLt, realize_fLe, realize_fTau, realize_bv] at hs
  let v : Fin (n + 1) → M := Fin.cons α xs
  have hv0 : v 0 = α := rfl
  have hcomp_σ : ∀ (a y : M),
      (Fin.snoc (Fin.snoc v a) y ∘
        Fin.lastCases (Fin.last (n + 2))
          (fun i : Fin (n + 1) => Fin.castSucc (Fin.castSucc i))) = Fin.snoc v y := by
    intro a y; funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rcases hs v hα ⟨fun i => hpbd i, fun ζ hζ => by
    simp only [hcomp_σ, Fin.snoc_last, Fin.snoc_castSucc]
    exact hlim ζ hζ⟩ with ⟨x, hx⟩
  refine ⟨x, fun y => ?_⟩
  simpa only [hcomp_σ, Fin.snoc_last, Fin.snoc_castSucc] using hx y

/-- A quantifier-free comprehension helper (works in both `PTSTheory` and `ImpPTSTheory`). -/
lemma ts_empty {strict : Bool} (hM : TSBase strict M) :
    ∃ e : M, (∀ y : M, ¬ TMem y e) ∧ (∀ ζ : M, TType ζ → TLe (TTau e) ζ) := by
  rcases ts_inf hM with ⟨lam, hlam, _⟩
  rcases ts_wf hM (n := 0) (P := fun _ => True) ⟨⊤, fun _ => by simp⟩ default ⟨lam, hlam, trivial⟩
    with ⟨z₀, hz₀, _, hz₀min⟩
  rcases ts_comp hM 0 ⊥ hz₀ Fin.elim0 (fun i => Fin.elim0 i)
    (fun ζ hζ => ⟨fun _ => hz₀min ζ hζ trivial, fun _ _ h => False.elim h⟩) with ⟨e, he⟩
  have hnot : ∀ y : M, ¬ TMem y e := fun y hy => (he y).mp hy
  exact ⟨e, hnot, fun ζ hζ => (ts_typing hM e hζ).mp fun y hy => False.elim (hnot y hy)⟩

/-- Immediate successor type `TIsSucc β α ⇔ β = min {γ (type) : α < γ}`. -/
def TIsZero (z : M) : Prop := TType z ∧ ∀ γ : M, TType γ → ¬ TLt γ z
def TIsSucc (α β : M) : Prop :=
  TType α ∧ TType β ∧ TLt α β ∧ ∀ γ : M, TType γ → ¬ (TLt α γ ∧ TLt γ β)
def TIsLimit (lam : M) : Prop :=
  TType lam ∧ (∃ γ : M, TType γ ∧ TLt γ lam) ∧
    ∀ α : M, TType α → TLt α lam → ∃ β : M, TType β ∧ TLt α β ∧ TLt β lam
def TNatType (α : M) : Prop := TType α ∧ ∀ lam : M, TIsLimit lam → TLt α lam

lemma ts_succ_type {strict : Bool} (hM : TSBase strict M) {α : M} (hα : TType α) :
    ∃ β : M, TIsSucc α β ∧ ∀ γ : M, TType γ → (TLt α γ ↔ TLe β γ) := by
  rcases ts_incr hM hα with ⟨γ₀, hγ₀, hlt₀⟩
  rcases ts_wf hM (n := 1) (IsFO.lt 0 1) (fun _ => α) ⟨γ₀, hγ₀, hlt₀⟩
    with ⟨β, hβ, hαβ, hmin⟩
  have hαβ' : TLt α β := hαβ
  refine ⟨β, ⟨hα, hβ, hαβ', fun γ hγ ⟨h1, h2⟩ =>
    (ts_not_lt hM hγ hβ).mpr (hmin γ hγ h1) h2⟩, fun γ hγ =>
    ⟨fun h => hmin γ hγ h, fun h => ts_lt_of_lt_of_le hM hα hβ hγ hαβ' h⟩⟩

lemma ts_succ_type_unique {strict : Bool} (hM : TSBase strict M) {α β₁ β₂ : M}
    (h₁ : TIsSucc α β₁) (h₂ : TIsSucc α β₂) : β₁ = β₂ := by
  rcases ts_trichotomy hM h₁.2.1 h₂.2.1 with h | h | h
  · exact False.elim (h₂.2.2.2 β₁ h₁.2.1 ⟨h₁.2.2.1, h⟩)
  · exact h
  · exact False.elim (h₁.2.2.2 β₂ h₂.2.1 ⟨h₂.2.2.1, h⟩)

lemma ts_succ_type_inj {strict : Bool} (hM : TSBase strict M) {α₁ α₂ β : M}
    (h₁ : TIsSucc α₁ β) (h₂ : TIsSucc α₂ β) : α₁ = α₂ := by
  rcases ts_trichotomy hM h₁.1 h₂.1 with h | h | h
  · exact False.elim (h₁.2.2.2 α₂ h₂.1 ⟨h, h₂.2.2.1⟩)
  · exact h
  · exact False.elim (h₂.2.2.2 α₁ h₁.1 ⟨h, h₁.2.2.1⟩)

lemma ts_succ_type_mono {strict : Bool} (hM : TSBase strict M) {α₁ α₂ β₁ β₂ : M}
    (h₁ : TIsSucc α₁ β₁) (h₂ : TIsSucc α₂ β₂) (hlt : TLt α₁ α₂) : TLt β₁ β₂ := by
  have hle : TLe β₁ α₂ := (ts_not_lt hM h₂.1 h₁.2.1).mp fun h => h₁.2.2.2 α₂ h₂.1 ⟨hlt, h⟩
  exact ts_lt_of_le_of_lt hM h₁.2.1 h₂.1 h₂.2.1 hle h₂.2.2.1

lemma ts_succ_iff_le {strict : Bool} (hM : TSBase strict M) {α β γ : M}
    (hs : TIsSucc α β) (hγ : TType γ) : TLt α γ ↔ TLe β γ :=
  ⟨fun h => (ts_not_lt hM hγ hs.2.1).mp fun h' => hs.2.2.2 γ hγ ⟨h, h'⟩,
    fun h => ts_lt_of_lt_of_le hM hs.1 hs.2.1 hγ hs.2.2.1 h⟩

lemma ts_zero_exists {strict : Bool} (hM : TSBase strict M) :
    ∃ z : M, TIsZero z ∧ ∀ γ : M, TType γ → TLe z γ := by
  rcases ts_empty hM with ⟨e, _, hle⟩
  exact ⟨TTau e, ⟨⟨e, rfl⟩, fun γ hγ hlt => (ts_not_lt hM hγ ⟨e, rfl⟩).mpr (hle γ hγ) hlt⟩, hle⟩

lemma ts_zero_unique {strict : Bool} (hM : TSBase strict M) {z₁ z₂ : M}
    (h₁ : TIsZero z₁) (h₂ : TIsZero z₂) : z₁ = z₂ := by
  rcases ts_trichotomy hM h₁.1 h₂.1 with h | h | h
  · exact False.elim (h₂.2 z₁ h₁.1 h)
  · exact h
  · exact False.elim (h₁.2 z₂ h₂.1 h)

/-- Least limit type `ω` in `M`. -/
lemma ts_omega_type {strict : Bool} (hM : TSBase strict M) :
    ∃ om : M, TIsLimit om ∧ (∀ α : M, TNatType α ↔ (TType α ∧ TLt α om)) ∧
      (∀ α : M, TNatType α → TIsZero α ∨ ∃ β : M, TNatType β ∧ TIsSucc β α) := by
  have hlimFO : IsFO (M := M) (k := 1) (fun xs => TIsLimit (xs 0)) :=
    IsFO.and (IsFO.ttype 0)
      (IsFO.and ((IsFO.ex (M := M) (IsFO.and (IsFO.ttype 1) (IsFO.lt 1 0))).congr fun _ => by simp)
        ((IsFO.all (M := M) (IsFO.imp (IsFO.ttype 1) (IsFO.imp (IsFO.lt 1 0)
          (IsFO.ex (IsFO.and (IsFO.ttype 2)
            (IsFO.and (IsFO.lt 1 2) (IsFO.lt 2 0))))))).congr fun _ => by simp))
  rcases ts_inf hM with ⟨lam₀, hlam₀⟩
  rcases ts_wf hM (n := 0) hlimFO default ⟨lam₀, hlam₀.1, hlam₀⟩
    with ⟨om, hom_t, hom_lim, hom_min⟩
  have hom_lim' : TIsLimit om := hom_lim
  have hiff : ∀ α : M, TNatType α ↔ (TType α ∧ TLt α om) := fun α =>
    ⟨fun ⟨ht, hall⟩ => ⟨ht, hall om hom_lim'⟩,
      fun ⟨ht, hlt⟩ => ⟨ht, fun lam hlam =>
        ts_lt_of_lt_of_le hM ht hom_t hlam.1 hlt (hom_min lam hlam.1 hlam)⟩⟩
  refine ⟨om, hom_lim', hiff, fun α hα => ?_⟩
  rcases (hiff α).mp hα with ⟨hαt, hαom⟩
  by_cases hz : TIsZero α
  · exact Or.inl hz
  · right
    have hgz : ∃ γ : M, TType γ ∧ TLt γ α := by
      by_contra h; push Not at h; exact hz ⟨hαt, h⟩
    by_contra hns
    have halim : TIsLimit α := ⟨hαt, hgz, fun β hβ hβα => by
      rcases ts_succ_type hM hβ with ⟨sβ, hsβ, hsle⟩
      have hβnat : TNatType β := (hiff β).mpr ⟨hβ, ts_trans hM hβ hαt hom_t hβα hαom⟩
      rcases (hsle α hαt).mp hβα with hlt | rfl
      · exact ⟨sβ, hsβ.2.1, hsβ.2.2.1, hlt⟩
      · exact False.elim (hns ⟨β, hβnat, hsβ⟩)⟩
    exact (ts_not_lt hM hαt hom_t).mpr (hom_min α hαt halim) hαom

lemma tnat_zero {strict : Bool} (hM : TSBase strict M) {z : M} (hz : TIsZero z) : TNatType z := by
  refine ⟨hz.1, fun lam ⟨hlam, ⟨γ, hγ, hγl⟩, _⟩ => ?_⟩
  exact ts_lt_of_le_of_lt hM hz.1 hγ hlam ((ts_not_lt hM hγ hz.1).mp (hz.2 γ hγ)) hγl

lemma tnat_succ {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TNatType α) (hs : TIsSucc α β) : TNatType β := by
  refine ⟨hs.2.1, fun lam hlam => ?_⟩
  rcases hlam.2.2 α hα.1 (hα.2 lam hlam) with ⟨γ, hγ, hαγ, hγl⟩
  exact ts_lt_of_le_of_lt hM hs.2.1 hγ hlam.1 ((ts_succ_iff_le hM hs hγ).mp hαγ) hγl

lemma ts_max_type {strict : Bool} (hM : TSBase strict M) {α β : M}
    (hα : TType α) (hβ : TType β) :
    ∃ μ : M, TType μ ∧ TLe α μ ∧ TLe β μ ∧
      ∀ ζ : M, TType ζ → ((TLe α ζ ∧ TLe β ζ) ↔ TLe μ ζ) := by
  rcases ts_trichotomy hM hα hβ with h | rfl | h
  · exact ⟨β, hβ, Or.inl h, Or.inr rfl, fun ζ hζ =>
      ⟨fun h' => h'.2, fun h' => ⟨Or.inl (ts_lt_of_lt_of_le hM hα hβ hζ h h'), h'⟩⟩⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inr rfl, fun _ _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inl h, fun ζ hζ =>
      ⟨fun h' => h'.1, fun h' => ⟨h', Or.inl (ts_lt_of_lt_of_le hM hβ hα hζ h h')⟩⟩⟩

/-- Finite pairing `{a, b}` exists in both `PTSTheory` and `ImpPTSTheory`, with type
`S(max(τ(a), τ(b)))`. -/
def TIsPair (p a b : M) : Prop := ∀ z : M, TMem z p ↔ (z = a ∨ z = b)
def TIsKPair (p a b : M) : Prop :=
  ∃ s t : M, TIsPair s a a ∧ TIsPair t a b ∧ TIsPair p s t
def TMemPair (a b r : M) : Prop := ∃ p : M, TIsKPair p a b ∧ TMem p r
def TIsSetSucc (s x : M) : Prop := ∀ z : M, TMem z s ↔ (TMem z x ∨ z = x)

lemma ts_pair {strict : Bool} (hM : TSBase strict M) (a b : M) :
    ∃ p : M, TIsPair p a b ∧
      ∀ μ sμ : M, TLe (TTau a) μ → TLe (TTau b) μ →
        (μ = TTau a ∨ μ = TTau b) → TIsSucc μ sμ → TTau p = sμ := by
  rcases ts_max_type hM ⟨a, rfl⟩ ⟨b, rfl⟩ with ⟨μ₀, hμ₀, haμ, hbμ, hμle⟩
  rcases ts_succ_type hM hμ₀ with ⟨α, hsα, hαle⟩
  have hlt_a : TLt (TTau a) α := ts_lt_of_le_of_lt hM ⟨a, rfl⟩ hμ₀ hsα.2.1 haμ hsα.2.2.1
  have hlt_b : TLt (TTau b) α := ts_lt_of_le_of_lt hM ⟨b, rfl⟩ hμ₀ hsα.2.1 hbμ hsα.2.2.1
  have hμeq : μ₀ = TTau a ∨ μ₀ = TTau b := by
    by_cases h : TLt (TTau a) (TTau b)
    · exact Or.inr (ts_le_antisymm hM hμ₀ ⟨b, rfl⟩
        ((hμle (TTau b) ⟨b, rfl⟩).mp ⟨Or.inl h, Or.inr rfl⟩) hbμ)
    · exact Or.inl (ts_le_antisymm hM hμ₀ ⟨a, rfl⟩
        ((hμle (TTau a) ⟨a, rfl⟩).mp ⟨Or.inr rfl, (ts_not_lt hM ⟨a, rfl⟩ ⟨b, rfl⟩).mp h⟩) haμ)
  let φ : tsLang.BoundedFormula Empty 3 := vEq 2 0 ⊔ vEq 2 1
  have hφ : ∀ y : M, (boundQuant strict 0 (substVars Fin.succ φ)).Realize Empty.elim
      (Fin.snoc (Fin.cons α (pair2 a b)) y) ↔ (y = a ∨ y = b) := fun y => by
    let vs : Fin 4 → M := Fin.snoc (Fin.cons α (pair2 a b)) y
    have hst : substVars (Fin.succ : Fin 3 → Fin 4) φ = (vEq 3 1 ⊔ vEq 3 2) := rfl
    rw [hst]
    cases strict <;>
      (change (¬ (vs 3 = vs 1) → vs 3 = vs 2) ↔ _; simp [vs, Classical.or_iff_not_imp_left])
  rcases ts_comp hM 2 φ hsα.2.1 (pair2 a b)
    (fun i => by
      refine Fin.cases ?_ (fun _ => ?_) i
      · cases strict; exact Or.inl hlt_a; exact hlt_a
      · cases strict; exact Or.inl hlt_b; exact hlt_b)
    (fun ζ hζ => by
      simp only [hφ, ← hαle ζ hζ]
      constructor
      · intro h; rcases hμeq with rfl | rfl
        · exact h a (Or.inl rfl)
        · exact h b (Or.inr rfl)
      · rintro h y (hy | hy)
        · exact hy.symm ▸ ts_lt_of_le_of_lt hM ⟨a, rfl⟩ hμ₀ hζ haμ h
        · exact hy.symm ▸ ts_lt_of_le_of_lt hM ⟨b, rfl⟩ hμ₀ hζ hbμ h) with ⟨p, hp⟩
  have hpair : TIsPair p a b := fun y => (hp y).trans (hφ y)
  refine ⟨p, hpair, fun μ sμ ha' hb' hch hsμ => ?_⟩
  have h1 : TLe (TTau p) sμ := (ts_typing hM p hsμ.2.1).mp fun y hy => by
    rcases (hpair y).mp hy with hy | hy
    · exact hy.symm ▸ ts_lt_of_le_of_lt hM ⟨a, rfl⟩ hsμ.1 hsμ.2.1 ha' hsμ.2.2.1
    · exact hy.symm ▸ ts_lt_of_le_of_lt hM ⟨b, rfl⟩ hsμ.1 hsμ.2.1 hb' hsμ.2.2.1
  have h2 : TLt μ (TTau p) := by
    rcases hch with rfl | rfl
    · exact ts_tau_mem hM ((hpair a).mpr (Or.inl rfl))
    · exact ts_tau_mem hM ((hpair b).mpr (Or.inr rfl))
  exact ts_le_antisymm hM ⟨p, rfl⟩ hsμ.2.1 h1 ((ts_succ_iff_le hM hsμ ⟨p, rfl⟩).mp h2)

lemma tkpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h₁ : TIsKPair p a₁ b₁) (h₂ : TIsKPair p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨s₁, t₁, hs₁, ht₁, hp₁⟩
  rcases h₂ with ⟨s₂, t₂, hs₂, ht₂, hp₂⟩
  have ha : a₁ = a₂ := by
    rcases (hp₁ s₂).mp ((hp₂ s₂).mpr (Or.inl rfl)) with rfl | rfl
    · exact (((hs₁ a₂).mp ((hs₂ a₂).mpr (Or.inl rfl))).elim id id).symm
    · exact ((hs₂ a₁).mp ((ht₁ a₁).mpr (Or.inl rfl))).elim id id
  subst ha; refine ⟨rfl, ?_⟩
  rcases (hp₂ t₁).mp ((hp₁ t₁).mpr (Or.inr rfl)) with rfl | rfl
  · have hb₁ : b₁ = a₁ := ((hs₂ b₁).mp ((ht₁ b₁).mpr (Or.inr rfl))).elim id id
    subst hb₁
    rcases (hp₁ t₂).mp ((hp₂ t₂).mpr (Or.inr rfl)) with rfl | rfl
    · exact (((hs₁ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl))).elim id id).symm
    · exact (((hs₂ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl))).elim id id).symm
  · rcases (ht₁ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl)) with rfl | h
    · rcases (ht₂ b₁).mp ((ht₁ b₁).mpr (Or.inr rfl)) with h' | h' <;> exact h'
    · exact h.symm

/-- Adjoining one element `f ∪ {p}` when `τ(f) ≤ τ(p)` exists by 0-quantifier comprehension at
`S(τ(p))`, and has type `S(τ(p))`. In particular `f = p = x` yields `x ∪ {x}` of type `S(τ(x))`. -/
lemma ts_insert {strict : Bool} (hM : TSBase strict M) (f p : M)
    (hle : TLe (TTau f) (TTau p)) :
    ∃ g : M, (∀ y : M, TMem y g ↔ (TMem y f ∨ y = p)) ∧ TIsSucc (TTau p) (TTau g) := by
  rcases ts_succ_type hM ⟨p, rfl⟩ with ⟨α, hsα, hαle⟩
  have hfp : TLt (TTau f) α := ts_lt_of_le_of_lt hM ⟨f, rfl⟩ ⟨p, rfl⟩ hsα.2.1 hle hsα.2.2.1
  let φ : tsLang.BoundedFormula Empty 3 := fMem (bv 2) (bv 0) ⊔ vEq 2 1
  have hφ : ∀ y : M, (boundQuant strict 0 (substVars Fin.succ φ)).Realize Empty.elim
      (Fin.snoc (Fin.cons α (pair2 f p)) y) ↔ (TMem y f ∨ y = p) := fun y => by
    let vs : Fin 4 → M := Fin.snoc (Fin.cons α (pair2 f p)) y
    have hst : substVars (Fin.succ : Fin 3 → Fin 4) φ = (fMem (bv 3) (bv 1) ⊔ vEq 3 2) := by
      simp only [φ, fMem]
      exact congrArg (· ⊔ _) (congrArg _ (funext fun i =>
        Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i))
    rw [hst]
    have h1 : (fMem (bv 3) (bv 1)).Realize Empty.elim vs ↔ TMem y f := by
      rw [realize_fMem]; simp only [vs, realize_bv, snoc_3_3, snoc_1_s, cons_1_c, pair2_zero]
    have h2 : vs 3 = vs 2 ↔ y = p := by simp [vs]
    cases strict
    · exact (imp_congr (not_congr h1) h2).trans Classical.or_iff_not_imp_left.symm
    · exact (imp_congr (not_congr h1) h2).trans Classical.or_iff_not_imp_left.symm
  rcases ts_comp hM 2 φ hsα.2.1 (pair2 f p)
    (fun i => by
      refine Fin.cases ?_ (fun _ => ?_) i
      · cases strict; exact Or.inl hfp; exact hfp
      · cases strict; exact Or.inl hsα.2.2.1; exact hsα.2.2.1)
    (fun ζ hζ => by
      simp only [hφ, ← hαle ζ hζ]
      refine ⟨fun h => h p (Or.inr rfl), fun h y hy => ?_⟩
      rcases hy with hyf | rfl
      · exact ts_trans hM ⟨y, rfl⟩ ⟨p, rfl⟩ hζ
          (ts_lt_of_lt_of_le hM ⟨y, rfl⟩ ⟨f, rfl⟩ ⟨p, rfl⟩ (ts_tau_mem hM hyf) hle) h
      · exact h) with ⟨g, hg⟩
  have hmem : ∀ y : M, TMem y g ↔ (TMem y f ∨ y = p) := fun y => (hg y).trans (hφ y)
  have hge : TLe α (TTau g) := (hαle (TTau g) ⟨g, rfl⟩).mp (ts_tau_mem hM ((hmem p).mpr (Or.inr rfl)))
  have hle' : TLe (TTau g) α := (ts_typing hM g hsα.2.1).mp fun y hy => by
    rcases (hmem y).mp hy with hyf | rfl
    · exact ts_trans hM ⟨y, rfl⟩ ⟨f, rfl⟩ hsα.2.1 (ts_tau_mem hM hyf) hfp
    · exact hsα.2.2.1
  exact ⟨g, hmem, (ts_le_antisymm hM ⟨g, rfl⟩ hsα.2.1 hle' hge).symm ▸ hsα⟩

lemma ts_set_succ {strict : Bool} (hM : TSBase strict M) (x : M) :
    ∃ s : M, TIsSetSucc s x ∧ TIsSucc (TTau x) (TTau s) :=
  ts_insert hM x x (Or.inr rfl)

lemma ts_mem_irrefl {strict : Bool} (hM : TSBase strict M) (x : M) : ¬ TMem x x :=
  fun h => ts_irrefl hM ⟨x, rfl⟩ (ts_tau_mem hM h)

/-! ### Finite von Neumann ordinals and finite recursion for `+` and `×` -/

/-- Canonical finite von Neumann ordinals (matching `tsIsFinOrd`). -/
def TIsVNat (n : M) : Prop :=
  (∀ z : M, TMem z n → ∀ w : M, TMem w z → TMem w n) ∧
  (∀ z : M, TMem z n → ∀ w : M, TMem w z → ∀ v : M, TMem v w → TMem v z) ∧
  ((∀ z : M, ¬ TMem z n) ∨ ∃ u : M, TIsSetSucc n u) ∧
  (∀ z : M, TMem z n → (∀ w : M, ¬ TMem w z) ∨ ∃ u : M, TIsSetSucc z u)

lemma realize_tsIsPair {k : ℕ} (ip ia ib : Fin k) (xs : Fin k → M) :
    (tsIsPair ip ia ib).Realize Empty.elim xs ↔ TIsPair (xs ip) (xs ia) (xs ib) := by
  simp [tsIsPair, TIsPair, realize_fMem, vEq, realize_bv]

lemma realize_tsIsKPair {k : ℕ} (ip ia ib : Fin k) (xs : Fin k → M) :
    (tsIsKPair ip ia ib).Realize Empty.elim xs ↔ TIsKPair (xs ip) (xs ia) (xs ib) := by
  simp [tsIsKPair, TIsKPair, realize_tsIsPair]

lemma realize_tsMemPair {k : ℕ} (ia ib ir : Fin k) (xs : Fin k → M) :
    (tsMemPair ia ib ir).Realize Empty.elim xs ↔ TMemPair (xs ia) (xs ib) (xs ir) := by
  simp [tsMemPair, TMemPair, realize_tsIsKPair, realize_fMem, realize_bv]

lemma realize_tsIsFinOrd {k : ℕ} (in_ : Fin k) (xs : Fin k → M) :
    (tsIsFinOrd in_).Realize Empty.elim xs ↔ TIsVNat (xs in_) := by
  simp [tsIsFinOrd, TIsVNat, TIsSetSucc, realize_fMem, vEq, realize_bv]

lemma tvnat_empty {e : M} (he : ∀ z : M, ¬ TMem z e) : TIsVNat e :=
  ⟨fun z hz => False.elim (he z hz), fun z hz => False.elim (he z hz),
    Or.inl he, fun z hz => False.elim (he z hz)⟩

lemma tvnat_succ {n s : M} (hn : TIsVNat n) (hs : TIsSetSucc s n) : TIsVNat s :=
  ⟨fun z hz w hw => (hs w).mpr (Or.inl (by
      rcases (hs z).mp hz with hzn | rfl; exact hn.1 z hzn w hw; exact hw)),
    fun z hz => by rcases (hs z).mp hz with hzn | rfl; exact hn.2.1 z hzn; exact hn.1,
    Or.inr ⟨n, hs⟩,
    fun z hz => by rcases (hs z).mp hz with hzn | rfl; exact hn.2.2.2 z hzn; exact hn.2.2.1⟩

lemma tvnat_of_mem {n z : M} (hn : TIsVNat n) (hz : TMem z n) : TIsVNat z :=
  ⟨hn.2.1 z hz, fun w hw => hn.2.1 w (hn.1 z hz w hw), hn.2.2.2 z hz,
    fun w hw => hn.2.2.2 w (hn.1 z hz w hw)⟩

lemma tvnat_tau_nat {strict : Bool} (hM : TSBase strict M) {n : M} (hn : TIsVNat n) :
    TNatType (TTau n) := by
  by_contra hno
  have hfo : IsFO (M := M) (k := 1)
      (fun xs => ∃ m : M, TIsVNat m ∧ TTau m = xs 0 ∧ ¬ TNatType (xs 0)) := by
    have hlim : IsFO (M := M) (k := 2) (fun xs => TIsLimit (xs 1)) :=
      IsFO.and (IsFO.ttype 1)
        (IsFO.and ((IsFO.ex (M := M) (IsFO.and (IsFO.ttype 2) (IsFO.lt 2 1))).congr fun _ => by simp)
          ((IsFO.all (M := M) (IsFO.imp (IsFO.ttype 2) (IsFO.imp (IsFO.lt 2 1)
            (IsFO.ex (IsFO.and (IsFO.ttype 3)
              (IsFO.and (IsFO.lt 2 3) (IsFO.lt 3 1))))))).congr fun _ => by simp))
    have hnat : IsFO (M := M) (k := 2) (fun xs => TNatType (xs 0)) :=
      IsFO.and (IsFO.ttype 0)
        ((IsFO.all (M := M) (IsFO.imp (IsFO.comp (fun _ => 2) hlim)
          (IsFO.lt 0 2))).congr fun _ => by simp)
    exact (IsFO.ex (M := M) (IsFO.and ⟨tsIsFinOrd 1, realize_tsIsFinOrd 1⟩
      (IsFO.and (IsFO.tau_eq 1 0) (IsFO.not hnat)))).congr fun _ => by simp
  rcases ts_wf hM (n := 0) hfo default ⟨TTau n, ⟨n, rfl⟩, n, hn, rfl, hno⟩
    with ⟨β, _, ⟨m, hm, hmβ, hmn⟩, hmin⟩
  have hβ0 : Fin.snoc (α := fun _ => M) default β 0 = β := Fin.snoc_last _ _
  rw [hβ0] at hmβ hmn
  rcases hm.2.2.1 with hem | ⟨u, hmu⟩
  · have hz : TIsZero β := ⟨⟨m, hmβ.symm⟩, fun γ hγ hlt =>
      (ts_not_lt hM hγ ⟨m, rfl⟩).mpr ((ts_typing hM m hγ).mp fun z hz => False.elim (hem z hz))
        (hmβ ▸ hlt)⟩
    exact hmn (tnat_zero hM hz)
  · have hum : TMem u m := (hmu u).mpr (Or.inr rfl)
    have hunat : TNatType (TTau u) := by
      by_contra hun
      exact (ts_not_lt hM ⟨u, rfl⟩ ⟨m, hmβ.symm⟩).mpr
        (hmin (TTau u) ⟨u, rfl⟩ ⟨u, tvnat_of_mem hm hum, rfl, hun⟩)
        (hmβ ▸ ts_tau_mem hM hum)
    rcases ts_set_succ hM u with ⟨su, hsu, hst⟩
    have : m = su := ts_ext hM fun z => (hmu z).trans (hsu z).symm
    exact hmn (hmβ ▸ this ▸ tnat_succ hM hunat hst)

lemma tnat_induction {strict : Bool} (hM : TSBase strict M) {k : ℕ}
    {Q : (Fin (k + 1) → M) → Prop} (hQ : IsFO Q) (u : Fin k → M)
    (h0 : ∀ z : M, TIsZero z → Q (Fin.snoc u z))
    (hs : ∀ α β : M, TNatType α → TIsSucc α β → Q (Fin.snoc u α) → Q (Fin.snoc u β)) :
    ∀ α : M, TNatType α → Q (Fin.snoc u α) := by
  rcases ts_omega_type hM with ⟨om, _, hom_iff, hom_cases⟩
  intro α₀ hα₀
  by_contra hno
  let P : (Fin ((k + 1) + 1) → M) → Prop := fun xs =>
    TLt (xs (Fin.last (k + 1))) (xs (Fin.castSucc (Fin.last k))) ∧
    ¬ Q (xs ∘ Fin.lastCases (Fin.last (k + 1)) (fun i => Fin.castSucc (Fin.castSucc i)))
  have hP : IsFO P := IsFO.and (IsFO.lt (Fin.last (k + 1)) (Fin.castSucc (Fin.last k)))
    (IsFO.not (IsFO.comp _ hQ))
  have hsnoc : ∀ β : M, (Fin.snoc (Fin.snoc u om) β ∘
      Fin.lastCases (Fin.last (k + 1)) (fun i : Fin k => Fin.castSucc (Fin.castSucc i))) =
      Fin.snoc u β := fun β => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rcases ts_wf hM (n := k + 1) hP (Fin.snoc u om)
    ⟨α₀, hα₀.1, by simp only [P, Fin.snoc_last, Fin.snoc_castSucc, hsnoc]; exact ⟨((hom_iff α₀).mp hα₀).2, hno⟩⟩
    with ⟨β, hβ, hPβ, hmin⟩
  simp only [P, Fin.snoc_last, Fin.snoc_castSucc, hsnoc] at hPβ
  have hβn : TNatType β := (hom_iff β).mpr ⟨hβ, hPβ.1⟩
  rcases hom_cases β hβn with hz | ⟨γ, hγn, hγβ⟩
  · exact hPβ.2 (h0 β hz)
  · have hQγ : Q (Fin.snoc u γ) := by
      by_contra hγno
      refine (ts_not_lt hM hγn.1 hβ).mpr (hmin γ hγn.1 ?_) hγβ.2.2.1
      simp only [P, Fin.snoc_last, Fin.snoc_castSucc, hsnoc]
      exact ⟨((hom_iff γ).mp hγn).2, hγno⟩
    exact hPβ.2 (hs γ β hγn hγβ hQγ)

lemma tvnat_exists_unique {strict : Bool} (hM : TSBase strict M) :
    ∀ α : M, TNatType α → ∃ n : M, TIsVNat n ∧ TTau n = α ∧
      ∀ m : M, TIsVNat m → TTau m = α → m = n := by
  have huniq : ∀ {n m : M}, TIsVNat n → TIsVNat m → TTau n = TTau m → n = m := by
    have hQ : IsFO (M := M) (k := 1) (fun xs =>
        ∀ n m : M, TIsVNat n → TIsVNat m → TTau n = xs 0 → TTau m = xs 0 → n = m) :=
      (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 1, realize_tsIsFinOrd 1⟩
        (IsFO.imp ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
          (IsFO.imp (IsFO.tau_eq 1 0) (IsFO.imp (IsFO.tau_eq 2 0) (IsFO.eq 1 2))))))).congr
        fun _ => by simp
    have hall := tnat_induction hM (k := 0) hQ default
      (fun z hz n m _ _ hn hm => ts_ext hM fun w =>
        ⟨fun hw => False.elim (hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hn) ▸ ts_tau_mem hM hw)),
          fun hw => False.elim (hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hm) ▸ ts_tau_mem hM hw))⟩)
      (fun α β _ hαβ ih n m hn hm hnt hmt => by
        have hne_z : ∀ {x : M}, TIsVNat x → TTau x = β → ∃ u : M, TIsSetSucc x u ∧ TTau u = α := by
          intro x hx hxt
          rcases hx.2.2.1 with hex | ⟨u, hxu⟩
          · have hle := (ts_typing hM x hαβ.1).mp fun w hw => False.elim (hex w hw)
            exact False.elim ((ts_not_lt hM hαβ.1 hαβ.2.1).mpr (hxt ▸ hle) hαβ.2.2.1)
          · rcases ts_set_succ hM u with ⟨su, hsu, hst⟩
            have heq : x = su := ts_ext hM fun w => (hxu w).trans (hsu w).symm
            exact ⟨u, hxu, ts_succ_type_inj hM (hxt ▸ heq ▸ hst) hαβ⟩
        rcases hne_z hn hnt with ⟨u₁, hu₁, ht₁⟩
        rcases hne_z hm hmt with ⟨u₂, hu₂, ht₂⟩
        have hu : u₁ = u₂ := ih u₁ u₂ (tvnat_of_mem hn ((hu₁ u₁).mpr (Or.inr rfl)))
          (tvnat_of_mem hm ((hu₂ u₂).mpr (Or.inr rfl))) ht₁ ht₂
        subst hu; exact ts_ext hM fun w => (hu₁ w).trans (hu₂ w).symm)
    intro n m hn hm heq
    exact hall (TTau n) (tvnat_tau_nat hM hn) n m hn hm rfl heq.symm
  have hEx : IsFO (M := M) (k := 1) (fun xs => ∃ n : M, TIsVNat n ∧ TTau n = xs 0) :=
    (IsFO.ex (M := M) (IsFO.and ⟨tsIsFinOrd 1, realize_tsIsFinOrd 1⟩
      (IsFO.tau_eq 1 0))).congr fun _ => by simp
  have hex := tnat_induction hM (k := 0) hEx default
    (fun z hz => by
      rcases ts_empty hM with ⟨e, he, hle⟩
      have hze : TIsZero (TTau e) := ⟨⟨e, rfl⟩, fun γ hγ h =>
        (ts_not_lt hM hγ ⟨e, rfl⟩).mpr (hle γ hγ) h⟩
      exact ⟨e, tvnat_empty he, ts_zero_unique hM hze hz⟩)
    (fun α β _ hαβ ⟨n, hn, hnt⟩ => by
      rcases ts_set_succ hM n with ⟨s, hs, hst⟩
      exact ⟨s, tvnat_succ hn hs, ts_succ_type_unique hM ((by simpa using hnt) ▸ hst) hαβ⟩)
  intro α hα
  rcases hex α hα with ⟨n, hn, hnt⟩
  exact ⟨n, hn, hnt, fun m hm hmt => huniq hm hn (hmt.trans hnt.symm)⟩

lemma tvnat_trichotomy {strict : Bool} (hM : TSBase strict M) {a b : M}
    (ha : TIsVNat a) (hb : TIsVNat b) :
    (TMem a b ↔ TLt (TTau a) (TTau b)) ∧ (a = b ↔ TTau a = TTau b) := by
  have heq : a = b ↔ TTau a = TTau b :=
    ⟨fun h => h ▸ rfl, fun h => by
      rcases tvnat_exists_unique hM (TTau a) (tvnat_tau_nat hM ha) with ⟨n, _, _, hu⟩
      exact (hu a ha rfl).trans (hu b hb h.symm).symm⟩
  refine ⟨⟨fun h => ts_tau_mem hM h, ?_⟩, heq⟩
  have hQ : IsFO (M := M) (k := 2)
      (fun xs => ∀ m : M, TIsVNat m → TTau m = xs 1 → TLt (TTau (xs 0)) (xs 1) → TMem (xs 0) m) :=
    (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
      (IsFO.imp (IsFO.tau_eq 2 1) (IsFO.imp
        ⟨fLt (fTau (bv 0)) (bv 1), realize_fLt (fTau (bv 0)) (bv 1)⟩
        (IsFO.mem 0 2))))).congr fun _ => by simp [realize_fTau, realize_bv]
  have hall := tnat_induction hM (k := 1) hQ (fun _ => a)
    (fun z hz _ _ _ hlt => False.elim (hz.2 (TTau a) ⟨a, rfl⟩ hlt))
    (fun α β _ hαβ ih m hm hmt hlt => by
      rcases tvnat_exists_unique hM α (by
        rcases ts_omega_type hM with ⟨om, hom, hiff, _⟩
        exact (hiff α).mpr ⟨hαβ.1, ts_trans hM hαβ.1 hαβ.2.1 hom.1
          hαβ.2.2.1 ((by simpa using hmt) ▸ ((hiff (TTau m)).mp (tvnat_tau_nat hM hm)).2)⟩)
        with ⟨u, hu, hut, _⟩
      rcases ts_set_succ hM u with ⟨su, hsu, hst⟩
      have hms : m = su := by
        rcases tvnat_exists_unique hM β ((by simpa using hmt) ▸ tvnat_tau_nat hM hm) with ⟨_, _, _, hun⟩
        exact (hun m hm hmt).trans
          (hun su (tvnat_succ hu hsu) (ts_succ_type_unique hM (hut ▸ hst) hαβ)).symm
      simp only [snoc_0_s]; rw [hms, hsu a]
      have hle : TLe (TTau a) α := (ts_not_lt hM hαβ.1 ⟨a, rfl⟩).mp fun h =>
        hαβ.2.2.2 (TTau a) ⟨a, rfl⟩ ⟨h, hlt⟩
      rcases hle with h1 | h1
      · exact Or.inl (ih u hu hut h1)
      · rcases tvnat_exists_unique hM α (hut ▸ tvnat_tau_nat hM hu) with ⟨_, _, _, hun⟩
        exact Or.inr ((hun a ha h1).trans (hun u hu hut).symm))
  exact fun hlt => hall (TTau b) (tvnat_tau_nat hM hb) b hb rfl hlt

/-- Addition and multiplication on finite von Neumann ordinals via finite recursion tables. -/
def TAddTable (f a b : M) : Prop :=
  (∀ k v₁ v₂ : M, TMemPair k v₁ f → TMemPair k v₂ f → v₁ = v₂) ∧
  (∀ e : M, (∀ z : M, ¬ TMem z e) → TMemPair e a f) ∧
  (∀ k sk v sv : M, TMem k b → TIsSetSucc sk k → TIsSetSucc sv v →
    TMemPair k v f → TMemPair sk sv f)

def TVAdd (a b c : M) : Prop :=
  TIsVNat a ∧ TIsVNat b ∧ TIsVNat c ∧ ∃ f : M, TIsVNat b ∧ TAddTable f a b ∧ TMemPair b c f

def TMulTable (g a b : M) : Prop :=
  (∀ k v₁ v₂ : M, TMemPair k v₁ g → TMemPair k v₂ g → v₁ = v₂) ∧
  (∀ e : M, (∀ z : M, ¬ TMem z e) → TMemPair e e g) ∧
  (∀ k sk v w : M, TMem k b → TIsSetSucc sk k → TVAdd v a w →
    TMemPair k v g → TMemPair sk w g)

def TVMul (a b c : M) : Prop :=
  TIsVNat a ∧ TIsVNat b ∧ TIsVNat c ∧ ∃ g : M, TMulTable g a b ∧ TMemPair b c g

/-- Explicit parameter-free formulas for `0`, `S`, `+`, `×` on `TIsVNat` in `tsLang`, with every
existential witness kept inside `{w : τ(w) < ω}` (and explicitly bounded when `bd` is given). -/
def fIsEmpty {k : ℕ} (ie : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.all (fMem (bv (Fin.last k)) (bv (Fin.castSucc ie))).not

def fIsSetSucc {k : ℕ} (is_ ix : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.all
    ((fMem (bv (Fin.last k)) (bv (Fin.castSucc is_))).iff
      (fMem (bv (Fin.last k)) (bv (Fin.castSucc ix)) ⊔
        vEq (Fin.last k) (Fin.castSucc ix)))

def fAddTable {k : ℕ} (if_ ia ib : Fin k) : tsLang.BoundedFormula Empty k :=
  let w3 : Fin k → Fin (k + 3) := fun j => Fin.castSucc (Fin.castSucc (Fin.castSucc j))
  let w4 : Fin k → Fin (k + 4) := fun j =>
    Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j)))
  let c1 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((tsMemPair (Fin.castSucc (Fin.castSucc (Fin.last k)))
          (Fin.castSucc (Fin.last (k + 1))) (w3 if_) ⊓
        tsMemPair (Fin.castSucc (Fin.castSucc (Fin.last k)))
          (Fin.last (k + 2)) (w3 if_)).imp
        (vEq (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2))))))
  let c2 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all ((fIsEmpty (Fin.last k)).imp
      (tsMemPair (Fin.last k) (Fin.castSucc ia) (Fin.castSucc if_)))
  let ik : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k)))
  let isk : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))
  let iv : Fin (k + 4) := Fin.castSucc (Fin.last (k + 2))
  let isv : Fin (k + 4) := Fin.last (k + 3)
  let c3 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fMem (bv ik) (bv (w4 ib)) ⊓
          (fIsSetSucc isk ik ⊓ (fIsSetSucc isv iv ⊓ tsMemPair ik iv (w4 if_)))).imp
        (tsMemPair isk isv (w4 if_))))))
  c1 ⊓ (c2 ⊓ c3)

def fVAdd {k : ℕ} (ia ib ic : Fin k) : tsLang.BoundedFormula Empty k :=
  tsIsFinOrd ia ⊓ (tsIsFinOrd ib ⊓ (tsIsFinOrd ic ⊓
    BoundedFormula.ex
      (fAddTable (Fin.last k) (Fin.castSucc ia) (Fin.castSucc ib) ⊓
        tsMemPair (Fin.castSucc ib) (Fin.castSucc ic) (Fin.last k))))

def fMulTable {k : ℕ} (ig ia ib : Fin k) : tsLang.BoundedFormula Empty k :=
  let w3 : Fin k → Fin (k + 3) := fun j => Fin.castSucc (Fin.castSucc (Fin.castSucc j))
  let w4 : Fin k → Fin (k + 4) := fun j =>
    Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j)))
  let c1 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((tsMemPair (Fin.castSucc (Fin.castSucc (Fin.last k)))
          (Fin.castSucc (Fin.last (k + 1))) (w3 ig) ⊓
        tsMemPair (Fin.castSucc (Fin.castSucc (Fin.last k)))
          (Fin.last (k + 2)) (w3 ig)).imp
        (vEq (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2))))))
  let c2 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all ((fIsEmpty (Fin.last k)).imp
      (tsMemPair (Fin.last k) (Fin.last k) (Fin.castSucc ig)))
  let ik : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k)))
  let isk : Fin (k + 4) := Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))
  let iv : Fin (k + 4) := Fin.castSucc (Fin.last (k + 2))
  let iw : Fin (k + 4) := Fin.last (k + 3)
  let c3 : tsLang.BoundedFormula Empty k :=
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fMem (bv ik) (bv (w4 ib)) ⊓
          (fIsSetSucc isk ik ⊓ (fVAdd iv (w4 ia) iw ⊓ tsMemPair ik iv (w4 ig)))).imp
        (tsMemPair isk iw (w4 ig))))))
  c1 ⊓ (c2 ⊓ c3)

def fVMul {k : ℕ} (ia ib ic : Fin k) : tsLang.BoundedFormula Empty k :=
  tsIsFinOrd ia ⊓ (tsIsFinOrd ib ⊓ (tsIsFinOrd ic ⊓
    BoundedFormula.ex
      (fMulTable (Fin.last k) (Fin.castSucc ia) (Fin.castSucc ib) ⊓
        tsMemPair (Fin.castSucc ib) (Fin.castSucc ic) (Fin.last k))))

lemma realize_fAddTable {k : ℕ} (if_ ia ib : Fin k) (xs : Fin k → M) :
    (fAddTable if_ ia ib).Realize Empty.elim xs ↔ TAddTable (xs if_) (xs ia) (xs ib) := by
  simp only [fAddTable, TAddTable, fIsEmpty, fIsSetSucc, TIsSetSucc,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    realize_tsMemPair, realize_fMem, vEq, BoundedFormula.realize_bdEqual, realize_bv,
    Fin.snoc_last, Fin.snoc_castSucc, and_imp]

lemma realize_fVAdd {k : ℕ} (ia ib ic : Fin k) (xs : Fin k → M) :
    (fVAdd ia ib ic).Realize Empty.elim xs ↔
      (TIsVNat (xs ia) ∧ TIsVNat (xs ib) ∧ TIsVNat (xs ic) ∧
        ∃ f : M, TAddTable f (xs ia) (xs ib) ∧ TMemPair (xs ib) (xs ic) f) := by
  simp only [fVAdd, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_tsIsFinOrd, realize_fAddTable, realize_tsMemPair, Fin.snoc_last, Fin.snoc_castSucc]

lemma realize_fMulTable {k : ℕ} (ig ia ib : Fin k) (xs : Fin k → M) :
    (fMulTable ig ia ib).Realize Empty.elim xs ↔
      ((∀ m v₁ v₂ : M, TMemPair m v₁ (xs ig) → TMemPair m v₂ (xs ig) → v₁ = v₂) ∧
        (∀ e : M, (∀ z : M, ¬ TMem z e) → TMemPair e e (xs ig)) ∧
        (∀ m sm v w : M, TMem m (xs ib) → TIsSetSucc sm m →
          (TIsVNat v ∧ TIsVNat (xs ia) ∧ TIsVNat w ∧
            ∃ f : M, TAddTable f v (xs ia) ∧ TMemPair (xs ia) w f) →
          TMemPair m v (xs ig) → TMemPair sm w (xs ig))) := by
  simp only [fMulTable, fIsEmpty, fIsSetSucc, TIsSetSucc,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    realize_tsMemPair, realize_fVAdd, realize_fMem, vEq, BoundedFormula.realize_bdEqual,
    realize_bv, Fin.snoc_last, Fin.snoc_castSucc, and_imp]

lemma realize_fVMul {k : ℕ} (ia ib ic : Fin k) (xs : Fin k → M) :
    (fVMul ia ib ic).Realize Empty.elim xs ↔
      (TIsVNat (xs ia) ∧ TIsVNat (xs ib) ∧ TIsVNat (xs ic) ∧
        ∃ g : M, (fMulTable 3 0 1).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (fun _ : Fin 1 => xs ia) (xs ib)) (xs ic)) g) ∧
          TMemPair (xs ib) (xs ic) g) := by
  simp only [fVMul, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_tsIsFinOrd, realize_fMulTable, realize_tsMemPair,
    Fin.snoc_last, Fin.snoc_castSucc,
    snoc_3_3, snoc_1_s, snoc_0_s, snoc_1_1]

/-- Clean strict monotonicity of Kuratowski pair types when `τ(u₁) < τ(u₂)` and `τ(v₁) ≤ τ(v₂)`:
note if `τ(v₁) = τ(v₂) ≥ τ(u₂)`, `τ(⟨u₁, v₁⟩) = τ(⟨u₂, v₂⟩)`, so `τ(f) ≤ S(τ(p_new))`!
Specifically, `ts_insert_kpair` handles `τ(u₁) < τ(u₂)` and `τ(v₁) ≤ τ(v₂)` with `τ(v₁) < τ(v₂)`
for addition, and for multiplication with `a = 0` (`v₁ = v₂ = 0`) `τ(u₂) > 0 = τ(v₂)` so
`max(τ(u₁), 0) = τ(u₁) < τ(u₂) = max(τ(u₂), 0)` STILL strictly increases! -/
lemma ts_kpair_strict {strict : Bool} (hM : TSBase strict M) (u v : M) :
    ∃ p : M, TIsKPair p u v ∧
      (TNatType (TTau u) → TNatType (TTau v) → TNatType (TTau p)) ∧
      ∀ u₀ v₀ p₀ : M, TIsKPair p₀ u₀ v₀ → TLt (TTau u₀) (TTau u) →
        (TLt (TTau v₀) (TTau v) ∨ (TIsZero (TTau v₀) ∧ TIsZero (TTau v))) →
        TLt (TTau p₀) (TTau p) := by
  rcases ts_pair hM u u with ⟨s, hs, _⟩
  rcases ts_pair hM u v with ⟨t, ht, _⟩
  rcases ts_pair hM s t with ⟨p, hp, _⟩
  have htau : ∀ {a b w : M}, TIsKPair w a b →
      ∃ μ s₁ s₂ : M, TLe (TTau a) μ ∧ TLe (TTau b) μ ∧ (μ = TTau a ∨ μ = TTau b) ∧
        TIsSucc μ s₁ ∧ TIsSucc s₁ s₂ ∧ TTau w = s₂ := by
    intro a b w ⟨sw, tw, hsw, htw, hpw⟩
    rcases ts_pair hM a a with ⟨sw', hsw', hswt⟩
    rcases ts_pair hM a b with ⟨tw', htw', htwt⟩
    rcases ts_pair hM sw' tw' with ⟨pw', hpw', hpwt⟩
    have es : sw = sw' := ts_ext hM fun z => (hsw z).trans (hsw' z).symm
    have et : tw = tw' := ts_ext hM fun z => (htw z).trans (htw' z).symm
    subst es; subst et
    have ep : w = pw' := ts_ext hM fun z => (hpw z).trans (hpw' z).symm
    subst ep
    rcases ts_trichotomy hM ⟨a, rfl⟩ ⟨b, rfl⟩ with h | heq | h
    · rcases ts_succ_type hM ⟨a, rfl⟩ with ⟨sa, hsa, _⟩
      rcases ts_succ_type hM ⟨b, rfl⟩ with ⟨s₁, hs₁, _⟩
      rcases ts_succ_type hM hs₁.2.1 with ⟨s₂, hs₂, _⟩
      have h1 := hswt (TTau a) sa (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hsa
      have h2 := htwt (TTau b) s₁ (Or.inl h) (Or.inr rfl) (Or.inr rfl) hs₁
      exact ⟨TTau b, s₁, s₂, Or.inl h, Or.inr rfl, Or.inr rfl, hs₁, hs₂,
        hpwt s₁ s₂ (h1 ▸ Or.inl (ts_succ_type_mono hM hsa hs₁ h))
          (h2 ▸ Or.inr rfl) (Or.inr h2.symm) hs₂⟩
    · rcases ts_succ_type hM ⟨a, rfl⟩ with ⟨s₁, hs₁, _⟩
      rcases ts_succ_type hM hs₁.2.1 with ⟨s₂, hs₂, _⟩
      have h1 := hswt (TTau a) s₁ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hs₁
      have h2 := htwt (TTau a) s₁ (Or.inr rfl) (heq ▸ Or.inr rfl) (Or.inl rfl) hs₁
      exact ⟨TTau a, s₁, s₂, Or.inr rfl, heq ▸ Or.inr rfl, Or.inl rfl, hs₁, hs₂,
        hpwt s₁ s₂ (h1 ▸ Or.inr rfl) (h2 ▸ Or.inr rfl) (Or.inl h1.symm) hs₂⟩
    · rcases ts_succ_type hM ⟨a, rfl⟩ with ⟨s₁, hs₁, _⟩
      rcases ts_succ_type hM hs₁.2.1 with ⟨s₂, hs₂, _⟩
      have h1 := hswt (TTau a) s₁ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hs₁
      have h2 := htwt (TTau a) s₁ (Or.inr rfl) (Or.inl h) (Or.inl rfl) hs₁
      exact ⟨TTau a, s₁, s₂, Or.inr rfl, Or.inl h, Or.inl rfl, hs₁, hs₂,
        hpwt s₁ s₂ (h1 ▸ Or.inr rfl) (h2 ▸ Or.inr rfl) (Or.inl h1.symm) hs₂⟩
  have hkp : TIsKPair p u v := ⟨s, t, hs, ht, hp⟩
  refine ⟨p, hkp, fun hu hv => ?_, fun u₀ v₀ p₀ hp₀ huu hvv => ?_⟩
  · rcases htau hkp with ⟨μ, s₁, s₂, _, _, hch, hs₁, hs₂, heq⟩
    have hμn : TNatType μ := by rcases hch with rfl | rfl; exact hu; exact hv
    exact heq ▸ tnat_succ hM (tnat_succ hM hμn hs₁) hs₂
  · rcases htau hp₀ with ⟨μ₀, r₁, r₂, _, _, hch₀, hr₁, hr₂, heq₀⟩
    rcases htau hkp with ⟨μ, s₁, s₂, huμ, hvμ, _, hs₁, hs₂, heq⟩
    have hlt : TLt μ₀ μ := by
      rcases hch₀ with rfl | rfl
      · exact ts_lt_of_lt_of_le hM ⟨u₀, rfl⟩ ⟨u, rfl⟩ hs₁.1 huu huμ
      · rcases hvv with hvv | ⟨hz₀, _⟩
        · exact ts_lt_of_lt_of_le hM ⟨v₀, rfl⟩ ⟨v, rfl⟩ hs₁.1 hvv hvμ
        · have hle : TLe (TTau v₀) (TTau u₀) :=
            (ts_not_lt hM ⟨u₀, rfl⟩ ⟨v₀, rfl⟩).mp (hz₀.2 (TTau u₀) ⟨u₀, rfl⟩)
          exact ts_lt_of_lt_of_le hM ⟨v₀, rfl⟩ ⟨u, rfl⟩ hs₁.1
            (ts_lt_of_le_of_lt hM ⟨v₀, rfl⟩ ⟨u₀, rfl⟩ ⟨u, rfl⟩ hle huu) huμ
    rw [heq₀, heq]
    exact ts_succ_type_mono hM hr₂ hs₂ (ts_succ_type_mono hM hr₁ hs₁ hlt)

/-- General finite recursion theorem on `TIsVNat` (producing tables of finite type `< ω`). -/
lemma tvnat_add_total {strict : Bool} (hM : TSBase strict M) {a b : M}
    (ha : TIsVNat a) (hb : TIsVNat b) :
    ∃ c f : M, TIsVNat c ∧ TNatType (TTau f) ∧ TAddTable f a b ∧ TMemPair b c f ∧
      TLe (TTau a) (TTau c) ∧
      ∀ c' f' : M, TAddTable f' a b → TMemPair b c' f' → c' = c := by
  let ExactAdd (b₀ c f : M) : Prop :=
    TIsVNat c ∧ TAddTable f a b₀ ∧ TMemPair b₀ c f ∧
    (∀ k : M, (TMem k b₀ ∨ k = b₀) → ∃ v : M, TIsVNat v ∧ TMemPair k v f) ∧
    (∀ y : M, TMem y f → ∃ k v : M, TIsVNat k ∧ TIsVNat v ∧
      (TMem k b₀ ∨ k = b₀) ∧ TLe (TTau v) (TTau c) ∧ TIsKPair y k v)
  have hEx : IsFO (M := M) (k := 2) (fun xs =>
      ∃ b₀ c f : M, TIsVNat b₀ ∧ TTau b₀ = xs 1 ∧ TIsVNat c ∧
        TAddTable f (xs 0) b₀ ∧ TMemPair b₀ c f ∧
        (∀ k : M, (TMem k b₀ ∨ k = b₀) → ∃ v : M, TIsVNat v ∧ TMemPair k v f) ∧
        (∀ y : M, TMem y f → ∃ k v : M, TIsVNat k ∧ TIsVNat v ∧
          (TMem k b₀ ∨ k = b₀) ∧ TLe (TTau v) (TTau c) ∧ TIsKPair y k v)) := by
    have htle : ∀ {l : ℕ} (i j : Fin l),
        IsFO (M := M) (fun ys : Fin l → M => TLe (TTau (ys i)) (TTau (ys j))) :=
      fun i j => ⟨fLe (fTau (bv i)) (fTau (bv j)), realize_fLe (fTau (bv i)) (fTau (bv j))⟩
    have hc4 : IsFO (M := M) (k := 5) (fun ys =>
        ∀ k : M, (TMem k (ys 2) ∨ k = ys 2) → ∃ v : M, TIsVNat v ∧ TMemPair k v (ys 4)) :=
      (IsFO.all (M := M) (IsFO.imp (IsFO.or (IsFO.mem 5 2) (IsFO.eq 5 2))
        (IsFO.ex (IsFO.and ⟨tsIsFinOrd 6, realize_tsIsFinOrd 6⟩
          ⟨tsMemPair 5 6 4, realize_tsMemPair 5 6 4⟩)))).congr fun _ => by simp
    have hc5 : IsFO (M := M) (k := 5) (fun ys =>
        ∀ y : M, TMem y (ys 4) → ∃ k v : M, TIsVNat k ∧ TIsVNat v ∧
          (TMem k (ys 2) ∨ k = ys 2) ∧ TLe (TTau v) (TTau (ys 3)) ∧ TIsKPair y k v) :=
      (IsFO.all (M := M) (IsFO.imp (IsFO.mem 5 4)
        (IsFO.ex (IsFO.ex (IsFO.and ⟨tsIsFinOrd 6, realize_tsIsFinOrd 6⟩
          (IsFO.and ⟨tsIsFinOrd 7, realize_tsIsFinOrd 7⟩
            (IsFO.and (IsFO.or (IsFO.mem 6 2) (IsFO.eq 6 2))
              (IsFO.and (htle 7 3) ⟨tsIsKPair 5 6 7, realize_tsIsKPair 5 6 7⟩)))))))).congr
        fun _ => by simp
    exact (IsFO.ex (M := M) (IsFO.ex (IsFO.ex
      (IsFO.and ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
        (IsFO.and (IsFO.tau_eq 2 1)
          (IsFO.and ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
            (IsFO.and ⟨fAddTable 4 0 2, realize_fAddTable 4 0 2⟩
              (IsFO.and ⟨tsMemPair 2 3 4, realize_tsMemPair 2 3 4⟩
                (IsFO.and hc4 hc5))))))))).congr fun _ => by simp
  have hex := tnat_induction hM (k := 1) hEx (fun _ => a)
    (fun z hz => by
      rcases tvnat_exists_unique hM z (tnat_zero hM hz) with ⟨e, he, het, _⟩
      have hemp : ∀ w : M, ¬ TMem w e := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ (het ▸ ts_tau_mem hM hw)
      rcases ts_kpair_strict hM e a with ⟨p₀, hp₀, _, _⟩
      rcases ts_pair hM p₀ p₀ with ⟨f₀, hf₀, _⟩
      have hmp : TMemPair e a f₀ := ⟨p₀, hp₀, (hf₀ p₀).mpr (Or.inl rfl)⟩
      refine ⟨e, a, f₀, he, het, ha, ?_, hmp, ?_, ?_⟩
      · refine ⟨fun k v₁ v₂ ⟨q₁, hq₁, hm₁⟩ ⟨q₂, hq₂, hm₂⟩ => ?_,
          fun e' he' => ?_, fun k _ _ _ hke => False.elim (hemp k hke)⟩
        · have e1 : q₁ = p₀ := ((hf₀ q₁).mp hm₁).elim id id
          have e2 : q₂ = p₀ := ((hf₀ q₂).mp hm₂).elim id id
          exact (tkpair_inj (e1 ▸ hq₁) hp₀).2.trans (tkpair_inj (e2 ▸ hq₂) hp₀).2.symm
        · have : e' = e := ts_ext hM fun w =>
            ⟨fun h => False.elim (he' w h), fun h => False.elim (hemp w h)⟩
          exact this ▸ hmp
      · rintro k (h | rfl); exact False.elim (hemp k h); exact ⟨a, ha, hmp⟩
      · intro y hy
        have : y = p₀ := ((hf₀ y).mp hy).elim id id
        exact ⟨e, a, he, ha, Or.inr rfl, Or.inr rfl, this ▸ hp₀⟩)
    (fun α β _ hαβ ⟨b₀, c₀, f₀, hb₀, hbt, hc₀, hf₀, hbc₀, hdom, hall⟩ => by
      rcases ts_set_succ hM b₀ with ⟨sb, hsb, hstb⟩
      rcases ts_set_succ hM c₀ with ⟨sc, hsc, hstc⟩
      rcases ts_kpair_strict hM sb sc with ⟨pn, hpn, _, hpn_gt⟩
      have hfle : TLe (TTau f₀) (TTau pn) := (ts_typing hM f₀ ⟨pn, rfl⟩).mp fun y hy => by
        rcases hall y hy with ⟨k, v, hk, _, hkb, hvc, hyk⟩
        have hksb : TLt (TTau k) (TTau sb) := by
          rcases hkb with h | rfl
          · exact ts_trans hM ⟨k, rfl⟩ ⟨b₀, rfl⟩ ⟨sb, rfl⟩ (ts_tau_mem hM h) hstb.2.2.1
          · exact hstb.2.2.1
        have hvsc : TLt (TTau v) (TTau sc) :=
          ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c₀, rfl⟩ ⟨sc, rfl⟩ hvc hstc.2.2.1
        exact hpn_gt k v y hyk hksb (Or.inl hvsc)
      rcases ts_insert hM f₀ pn hfle with ⟨f₁, hf₁, _⟩
      have hnot_sb : ∀ v : M, ¬ TMemPair sb v f₀ := fun v ⟨q, hq, hmq⟩ => by
        rcases hall q hmq with ⟨k, _, _, _, hkb, _, hqk⟩
        rcases tkpair_inj hq hqk with ⟨rfl, _⟩
        rcases hkb with h | h
        · exact ts_irrefl hM ⟨b₀, rfl⟩ (ts_trans hM ⟨b₀, rfl⟩ ⟨sb, rfl⟩ ⟨b₀, rfl⟩ hstb.2.2.1
            (ts_tau_mem hM h))
        · exact ts_mem_irrefl hM sb (h ▸ (hsb b₀).mpr (Or.inr rfl))
      have hmp_iff : ∀ k v : M, TMemPair k v f₁ ↔ (TMemPair k v f₀ ∨ (k = sb ∧ v = sc)) := by
        intro k v; constructor
        · rintro ⟨q, hq, hmq⟩
          rcases (hf₁ q).mp hmq with hq₀ | rfl
          · exact Or.inl ⟨q, hq, hq₀⟩
          · exact Or.inr (tkpair_inj hq hpn)
        · rintro (⟨q, hq, hq₀⟩ | ⟨rfl, rfl⟩)
          · exact ⟨q, hq, (hf₁ q).mpr (Or.inl hq₀)⟩
          · exact ⟨pn, hpn, (hf₁ pn).mpr (Or.inr rfl)⟩
      have hsb_v : TIsVNat sb := tvnat_succ hb₀ hsb
      have hsc_v : TIsVNat sc := tvnat_succ hc₀ hsc
      refine ⟨sb, sc, f₁, hsb_v, ts_succ_type_unique hM ((by simpa using hbt) ▸ hstb) hαβ, hsc_v, ?_,
        (hmp_iff sb sc).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
      · refine ⟨fun k v₁ v₂ h1 h2 => ?_,
          fun e he => (hmp_iff e a).mpr (Or.inl (hf₀.2.1 e he)),
          fun k sk v sv hksb hsk hsv hkv => ?_⟩
        · rcases (hmp_iff k v₁).mp h1 with h1 | ⟨hk1, hv1⟩ <;>
            rcases (hmp_iff k v₂).mp h2 with h2 | ⟨hk2, hv2⟩
          · exact hf₀.1 k v₁ v₂ h1 h2
          · exact False.elim (hnot_sb v₁ (hk2 ▸ h1))
          · exact False.elim (hnot_sb v₂ (hk1 ▸ h2))
          · exact hv1.trans hv2.symm
        · have hkv₀ : TMemPair k v f₀ := by
            rcases (hmp_iff k v).mp hkv with h | ⟨rfl, _⟩
            · exact h
            · exact False.elim (ts_mem_irrefl hM k hksb)
          rcases (hsb k).mp hksb with hkb | rfl
          · exact (hmp_iff sk sv).mpr (Or.inl (hf₀.2.2 k sk v sv hkb hsk hsv hkv₀))
          · have ek : sk = sb := ts_ext hM fun w => (hsk w).trans (hsb w).symm
            have ev : v = c₀ := hf₀.1 k v c₀ hkv₀ hbc₀
            subst ev
            have esv : sv = sc := ts_ext hM fun w => (hsv w).trans (hsc w).symm
            exact (hmp_iff sk sv).mpr (Or.inr ⟨ek, esv⟩)
      · rintro k (hksb | hkeq)
        · rcases hdom k ((hsb k).mp hksb) with ⟨v, hv, hkv⟩
          exact ⟨v, hv, (hmp_iff k v).mpr (Or.inl hkv)⟩
        · exact hkeq ▸ ⟨sc, hsc_v, (hmp_iff sb sc).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      · intro y hy
        rcases (hf₁ y).mp hy with hy₀ | rfl
        · rcases hall y hy₀ with ⟨k, v, hk, hv, hkb, hvc, hyk⟩
          exact ⟨k, v, hk, hv, Or.inl ((hsb k).mpr hkb),
            Or.inl (ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c₀, rfl⟩ ⟨sc, rfl⟩ hvc hstc.2.2.1), hyk⟩
        · exact ⟨sb, sc, hsb_v, hsc_v, Or.inr rfl, Or.inr rfl, hpn⟩)
  rcases hex (TTau b) (tvnat_tau_nat hM hb) with ⟨b', c, f, hb', hbt, hc, hf, hbc, hdom, hall⟩
  have hbb : b' = b := (tvnat_trichotomy hM hb' hb).2.mpr hbt
  subst hbb
  have hfnat : TNatType (TTau f) := by
    rcases ts_set_succ hM b' with ⟨sb, _, hstb⟩
    rcases ts_set_succ hM c with ⟨sc, _, hstc⟩
    rcases ts_kpair_strict hM sb sc with ⟨pt, _, hptn, hpt_gt⟩
    have hpn : TNatType (TTau pt) := hptn
      (tnat_succ hM (tvnat_tau_nat hM hb) hstb) (tnat_succ hM (tvnat_tau_nat hM hc) hstc)
    have hle : TLe (TTau f) (TTau pt) := (ts_typing hM f hpn.1).mp fun y hy => by
      rcases hall y hy with ⟨k, v, _, _, hkb, hvc, hyk⟩
      have h1 : TLt (TTau k) (TTau sb) := by
        rcases hkb with h | rfl
        · exact ts_trans hM ⟨k, rfl⟩ ⟨b', rfl⟩ ⟨sb, rfl⟩ (ts_tau_mem hM h) hstb.2.2.1
        · exact hstb.2.2.1
      exact hpt_gt k v y hyk h1
        (Or.inl (ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c, rfl⟩ ⟨sc, rfl⟩ hvc hstc.2.2.1))
    exact ⟨⟨f, rfl⟩, fun lam hlam =>
      ts_lt_of_le_of_lt hM ⟨f, rfl⟩ hpn.1 hlam.1 hle (hpn.2 lam hlam)⟩
  have hale : TLe (TTau a) (TTau c) := by
    rcases ts_empty hM with ⟨e, he, _⟩
    rcases hf.2.1 e he with ⟨pe, hpe, hmpe⟩
    rcases hall pe hmpe with ⟨_, v, _, _, _, hvc, hpe'⟩
    have hav : a = v := by simpa using (tkpair_inj hpe hpe').2
    exact hav ▸ hvc
  refine ⟨c, f, hc, hfnat, hf, hbc, hale, fun c' f' hf' hbc' => ?_⟩
  have hQ : IsFO (M := M) (k := 3) (fun xs =>
      ∀ k v : M, TIsVNat k → TTau k = xs 2 → TMemPair k v (xs 0) → TMemPair k v (xs 1)) :=
    (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
      (IsFO.imp (IsFO.tau_eq 3 2) (IsFO.imp ⟨tsMemPair 3 4 0, realize_tsMemPair 3 4 0⟩
        ⟨tsMemPair 3 4 1, realize_tsMemPair 3 4 1⟩))))).congr fun _ => by simp
  have hsub := tnat_induction hM (k := 2) hQ (pair2 f f')
    (fun z hz k v _ hkt hkv => by
      have he : ∀ w : M, ¬ TMem w k := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM hw)
      have : v = a := hf.1 k v a hkv (hf.2.1 k he)
      exact this ▸ hf'.2.1 k he)
    (fun α β hαn hαβ ih k v hk hkt hkv => by
      rcases hkv with ⟨q, hq, hmq⟩
      rcases hall q hmq with ⟨k', v', _, _, hkb, _, hq'⟩
      rcases tkpair_inj hq hq' with ⟨rfl, rfl⟩
      rcases tvnat_exists_unique hM α hαn with ⟨m, hm, hmt, _⟩
      rcases ts_set_succ hM m with ⟨sm, hsm, hst⟩
      have hkm : TIsSetSucc k m := by
        have : k = sm := (tvnat_trichotomy hM hk (tvnat_succ hm hsm)).2.mpr
          (hkt.trans (ts_succ_type_unique hM ((by simpa using hmt) ▸ hst) hαβ).symm)
        exact this ▸ hsm
      have hmb : TMem m b' := by
        rcases hkb with h | rfl
        · exact hb.1 k h m ((hkm m).mpr (Or.inr rfl))
        · exact (hkm m).mpr (Or.inr rfl)
      rcases hdom m (Or.inl hmb) with ⟨vm, _, hmv⟩
      rcases ts_set_succ hM vm with ⟨svm, hsvm, _⟩
      have hv_eq : v = svm := hf.1 k v svm ⟨q, hq, hmq⟩ (hf.2.2 m k vm svm hmb hkm hsvm hmv)
      exact hv_eq ▸ hf'.2.2 m k vm svm hmb hkm hsvm (ih m vm hm hmt hmv))
  exact hf'.1 b' c' c hbc' (hsub (TTau b') (tvnat_tau_nat hM hb) b' c hb rfl hbc)

def FAddRel (a b c : M) : Prop :=
  TIsVNat a ∧ TIsVNat b ∧ TIsVNat c ∧ ∃ f : M, TAddTable f a b ∧ TMemPair b c f

lemma fadd_zero {strict : Bool} (hM : TSBase strict M) {a e : M}
    (ha : TIsVNat a) (he : ∀ z : M, ¬ TMem z e) : FAddRel a e a := by
  rcases tvnat_add_total hM ha (tvnat_empty he) with ⟨c, f, _, _, hf, hbc, _, _⟩
  have : c = a := hf.1 e c a hbc (hf.2.1 e he)
  exact ⟨ha, tvnat_empty he, ha, f, hf, this ▸ hbc⟩

lemma fadd_succ {strict : Bool} (hM : TSBase strict M) {a b sb c sc : M}
    (hab : FAddRel a b c) (hsb : TIsSetSucc sb b) (hsc : TIsSetSucc sc c) :
    FAddRel a sb sc := by
  rcases hab with ⟨ha, hb, hc, f, hf, hbc⟩
  have hsbv : TIsVNat sb := tvnat_succ hb hsb
  rcases tvnat_add_total hM ha hsbv with ⟨d, g, _, _, hg, hsd, _, _⟩
  have hgb : TAddTable g a b :=
    ⟨hg.1, hg.2.1, fun k sk v sv hkb => hg.2.2 k sk v sv ((hsb k).mpr (Or.inl hkb))⟩
  rcases tvnat_add_total hM ha hb with ⟨c₀, _, _, _, _, _, _, hun⟩
  have hc₀ : c = c₀ := hun c f hf hbc
  rcases tvnat_add_total hM ha hsbv with ⟨_, _, _, _, _, _, _, _⟩
  have hgb_c : TMemPair b c g := by
    have hQ : IsFO (M := M) (k := 3) (fun xs =>
        ∀ k : M, TIsVNat k → TTau k = xs 2 → (TMem k (xs 0) ∨ k = xs 0) →
          ∃ v : M, TMemPair k v (xs 1)) :=
      (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
        (IsFO.imp (IsFO.tau_eq 3 2) (IsFO.imp (IsFO.or (IsFO.mem 3 0) (IsFO.eq 3 0))
          (IsFO.ex ⟨tsMemPair 3 4 1, realize_tsMemPair 3 4 1⟩))))).congr fun _ => by simp
    have hall := tnat_induction hM (k := 2) hQ (pair2 b g)
      (fun z hz k _ hkt _ => ⟨a, hg.2.1 k fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM hw)⟩)
      (fun α β hαn hαβ ih k hk hkt hkb => by
        rcases tvnat_exists_unique hM α hαn with ⟨m, hm, hmt, _⟩
        rcases ts_set_succ hM m with ⟨sm, hsm, hst⟩
        have hkm : TIsSetSucc k m := by
          have : k = sm := (tvnat_trichotomy hM hk (tvnat_succ hm hsm)).2.mpr
            (hkt.trans (ts_succ_type_unique hM ((by simpa using hmt) ▸ hst) hαβ).symm)
          exact this ▸ hsm
        have hmb : TMem m b := by
          rcases hkb with h | rfl
          · exact hb.1 k h m ((hkm m).mpr (Or.inr rfl))
          · exact (hkm m).mpr (Or.inr rfl)
        rcases ih m hm hmt (Or.inl hmb) with ⟨vm, hmv⟩
        rcases ts_set_succ hM vm with ⟨svm, hsvm, _⟩
        exact ⟨svm, hgb.2.2 m k vm svm hmb hkm hsvm hmv⟩)
    rcases hall (TTau b) (tvnat_tau_nat hM hb) b hb rfl (Or.inr rfl) with ⟨v, hbv⟩
    exact (hun v g hgb hbv).trans hc₀.symm ▸ hbv
  have hsc_g : TMemPair sb sc g := hg.2.2 b sb c sc ((hsb b).mpr (Or.inr rfl)) hsb hsc hgb_c
  have : d = sc := hg.1 sb d sc hsd hsc_g
  exact ⟨ha, hsbv, tvnat_succ hc hsc, g, hg, this ▸ hsd⟩

lemma fadd_unique {strict : Bool} (hM : TSBase strict M) {a b c₁ c₂ : M}
    (h₁ : FAddRel a b c₁) (h₂ : FAddRel a b c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨ha, hb, _, f₁, hf₁, hm₁⟩
  rcases h₂ with ⟨_, _, _, f₂, hf₂, hm₂⟩
  rcases tvnat_add_total hM ha hb with ⟨c, _, _, _, _, _, _, hun⟩
  exact (hun c₁ f₁ hf₁ hm₁).trans (hun c₂ f₂ hf₂ hm₂).symm

lemma fadd_lt_of_pos {strict : Bool} (hM : TSBase strict M) {v a w : M}
    (h : FAddRel v a w) (hapos : ¬ TIsZero (TTau a)) : TLt (TTau v) (TTau w) := by
  rcases h.2.1.2.2.1 with hea | ⟨u, hau⟩
  · exact False.elim (hapos ⟨⟨a, rfl⟩, fun γ hγ hlt =>
      (ts_not_lt hM hγ ⟨a, rfl⟩).mpr ((ts_typing hM a hγ).mp fun z hz => False.elim (hea z hz)) hlt⟩)
  · have hu : TIsVNat u := tvnat_of_mem h.2.1 ((hau u).mpr (Or.inr rfl))
    rcases tvnat_add_total hM h.1 hu with ⟨c, f, hc, _, hf, huc, hvc, _⟩
    rcases ts_set_succ hM c with ⟨sc, hsc, hstc⟩
    have hsc_rel : FAddRel v a sc := fadd_succ hM ⟨h.1, hu, hc, f, hf, huc⟩ hau hsc
    have : w = sc := fadd_unique hM h hsc_rel
    exact this ▸ ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c, rfl⟩ ⟨sc, rfl⟩ hvc hstc.2.2.1

def FMulTable (g a b : M) : Prop :=
  (∀ m v₁ v₂ : M, TMemPair m v₁ g → TMemPair m v₂ g → v₁ = v₂) ∧
  (∀ e : M, (∀ z : M, ¬ TMem z e) → TMemPair e e g) ∧
  (∀ m sm v w : M, TMem m b → TIsSetSucc sm m → FAddRel v a w →
    TMemPair m v g → TMemPair sm w g)

def FMulRel (a b c : M) : Prop :=
  TIsVNat a ∧ TIsVNat b ∧ TIsVNat c ∧ ∃ g : M, FMulTable g a b ∧ TMemPair b c g

lemma tvnat_mul_total {strict : Bool} (hM : TSBase strict M) {a b : M}
    (ha : TIsVNat a) (hb : TIsVNat b) :
    ∃ c g : M, TIsVNat c ∧ TNatType (TTau g) ∧ FMulTable g a b ∧ TMemPair b c g ∧
      ∀ c' g' : M, FMulTable g' a b → TMemPair b c' g' → c' = c := by
  have hEx : IsFO (M := M) (k := 2) (fun xs =>
      ∃ b₀ c g : M, TIsVNat b₀ ∧ TTau b₀ = xs 1 ∧ TIsVNat c ∧
        FMulTable g (xs 0) b₀ ∧ TMemPair b₀ c g ∧
        (∀ k : M, (TMem k b₀ ∨ k = b₀) → ∃ v : M, TIsVNat v ∧ TMemPair k v g) ∧
        (∀ y : M, TMem y g → ∃ k v : M, TIsVNat k ∧ TIsVNat v ∧
          (TMem k b₀ ∨ k = b₀) ∧ TLe (TTau v) (TTau c) ∧ TIsKPair y k v)) := by
    have htle : ∀ {l : ℕ} (i j : Fin l),
        IsFO (M := M) (fun ys : Fin l → M => TLe (TTau (ys i)) (TTau (ys j))) :=
      fun i j => ⟨fLe (fTau (bv i)) (fTau (bv j)), realize_fLe (fTau (bv i)) (fTau (bv j))⟩
    have hc4 : IsFO (M := M) (k := 5) (fun ys =>
        ∀ k : M, (TMem k (ys 2) ∨ k = ys 2) → ∃ v : M, TIsVNat v ∧ TMemPair k v (ys 4)) :=
      (IsFO.all (M := M) (IsFO.imp (IsFO.or (IsFO.mem 5 2) (IsFO.eq 5 2))
        (IsFO.ex (IsFO.and ⟨tsIsFinOrd 6, realize_tsIsFinOrd 6⟩
          ⟨tsMemPair 5 6 4, realize_tsMemPair 5 6 4⟩)))).congr fun _ => by simp
    have hc5 : IsFO (M := M) (k := 5) (fun ys =>
        ∀ y : M, TMem y (ys 4) → ∃ k v : M, TIsVNat k ∧ TIsVNat v ∧
          (TMem k (ys 2) ∨ k = ys 2) ∧ TLe (TTau v) (TTau (ys 3)) ∧ TIsKPair y k v) :=
      (IsFO.all (M := M) (IsFO.imp (IsFO.mem 5 4)
        (IsFO.ex (IsFO.ex (IsFO.and ⟨tsIsFinOrd 6, realize_tsIsFinOrd 6⟩
          (IsFO.and ⟨tsIsFinOrd 7, realize_tsIsFinOrd 7⟩
            (IsFO.and (IsFO.or (IsFO.mem 6 2) (IsFO.eq 6 2))
              (IsFO.and (htle 7 3) ⟨tsIsKPair 5 6 7, realize_tsIsKPair 5 6 7⟩)))))))).congr
        fun _ => by simp
    exact (IsFO.ex (M := M) (IsFO.ex (IsFO.ex
      (IsFO.and ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
        (IsFO.and (IsFO.tau_eq 2 1)
          (IsFO.and ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
            (IsFO.and ⟨fMulTable 4 0 2, realize_fMulTable 4 0 2⟩
              (IsFO.and ⟨tsMemPair 2 3 4, realize_tsMemPair 2 3 4⟩
                (IsFO.and hc4 hc5))))))))).congr fun _ => by simp [FMulTable, FAddRel]
  have hex := tnat_induction hM (k := 1) hEx (fun _ => a)
    (fun z hz => by
      rcases tvnat_exists_unique hM z (tnat_zero hM hz) with ⟨e, he, het, _⟩
      have hemp : ∀ w : M, ¬ TMem w e := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ (het ▸ ts_tau_mem hM hw)
      rcases ts_kpair_strict hM e e with ⟨p₀, hp₀, _, _⟩
      rcases ts_pair hM p₀ p₀ with ⟨g₀, hg₀, _⟩
      have hmp : TMemPair e e g₀ := ⟨p₀, hp₀, (hg₀ p₀).mpr (Or.inl rfl)⟩
      refine ⟨e, e, g₀, he, het, he, ?_, hmp, ?_, ?_⟩
      · refine ⟨fun k v₁ v₂ ⟨q₁, hq₁, hm₁⟩ ⟨q₂, hq₂, hm₂⟩ => ?_,
          fun e' he' => ?_, fun k _ _ _ hke => False.elim (hemp k hke)⟩
        · have e1 : q₁ = p₀ := ((hg₀ q₁).mp hm₁).elim id id
          have e2 : q₂ = p₀ := ((hg₀ q₂).mp hm₂).elim id id
          exact (tkpair_inj (e1 ▸ hq₁) hp₀).2.trans (tkpair_inj (e2 ▸ hq₂) hp₀).2.symm
        · have : e' = e := ts_ext hM fun w =>
            ⟨fun h => False.elim (he' w h), fun h => False.elim (hemp w h)⟩
          exact this ▸ hmp
      · rintro k (h | hk); exact False.elim (hemp k h); exact hk ▸ ⟨e, he, hmp⟩
      · intro y hy
        have : y = p₀ := ((hg₀ y).mp hy).elim id id
        exact ⟨e, e, he, he, Or.inr rfl, Or.inr rfl, this ▸ hp₀⟩)
    (fun α β _ hαβ ⟨b₀, c₀, g₀, hb₀, hbt, hc₀, hg₀, hbc₀, hdom, hall⟩ => by
      rcases ts_set_succ hM b₀ with ⟨sb, hsb, hstb⟩
      rcases tvnat_add_total hM hc₀ ha with ⟨wc, fa, hwc, _, hfa, hawc, _, _⟩
      have hadd_c : FAddRel c₀ a wc := ⟨hc₀, ha, hwc, fa, hfa, hawc⟩
      rcases ts_kpair_strict hM sb wc with ⟨pn, hpn, _, hpn_gt⟩
      have hgle : TLe (TTau g₀) (TTau pn) := (ts_typing hM g₀ ⟨pn, rfl⟩).mp fun y hy => by
        rcases hall y hy with ⟨k, v, _, _, hkb, hvc, hyk⟩
        have hksb : TLt (TTau k) (TTau sb) := by
          rcases hkb with h | rfl
          · exact ts_trans hM ⟨k, rfl⟩ ⟨b₀, rfl⟩ ⟨sb, rfl⟩ (ts_tau_mem hM h) hstb.2.2.1
          · exact hstb.2.2.1
        have hv_cond : TLt (TTau v) (TTau wc) ∨ (TIsZero (TTau v) ∧ TIsZero (TTau wc)) := by
          by_cases haz : TIsZero (TTau a)
          · have hea : ∀ z : M, ¬ TMem z a := fun z hz =>
              haz.2 (TTau z) ⟨z, rfl⟩ (ts_tau_mem hM hz)
            have hc₀_eq : c₀ = a := by
              have hZ : IsFO (M := M) (k := 2) (fun ys =>
                  ∀ m vm : M, TIsVNat m → TTau m = ys 1 → TMemPair m vm (ys 0) →
                    ∀ z : M, ¬ TMem z vm) :=
                (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
                  (IsFO.imp (IsFO.tau_eq 2 1) (IsFO.imp ⟨tsMemPair 2 3 0, realize_tsMemPair 2 3 0⟩
                    (⟨fIsEmpty (3 : Fin 4), fun zs => by
                      simp [fIsEmpty, realize_fMem, realize_bv]⟩ :
                      IsFO (M := M) (k := 4) (fun zs => ∀ w : M, ¬ TMem w (zs 3)))))))).congr
                  fun _ => by simp
              have hz_all := tnat_induction hM (k := 1) hZ (fun _ => g₀)
                (fun z hz m vm _ hmt hmv => by
                  have hem : ∀ w : M, ¬ TMem w m := fun w hw =>
                    hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hmt) ▸ ts_tau_mem hM hw)
                  exact (hg₀.1 m vm m hmv (hg₀.2.1 m hem)) ▸ hem)
                (fun γ δ hγn hγδ ih m vm hm hmt hmv => by
                  rcases hmv with ⟨q, hq, hmq⟩
                  rcases hall q hmq with ⟨_, _, _, _, hmb, _, hq'⟩
                  rcases tkpair_inj hq hq' with ⟨rfl, rfl⟩
                  rcases tvnat_exists_unique hM γ hγn with ⟨r, hr, hrt, _⟩
                  rcases ts_set_succ hM r with ⟨sr, hsr, hstr⟩
                  have hmr : TIsSetSucc m r := by
                    have : m = sr := (tvnat_trichotomy hM hm (tvnat_succ hr hsr)).2.mpr
                      (hmt.trans (ts_succ_type_unique hM (hrt ▸ hstr) hγδ).symm)
                    exact this ▸ hsr
                  have hrb : TMem r b₀ := by
                    rcases hmb with h | rfl
                    · exact hb₀.1 m h r ((hmr r).mpr (Or.inr rfl))
                    · exact (hmr r).mpr (Or.inr rfl)
                  rcases hdom r (Or.inl hrb) with ⟨vr, hvr, hrv⟩
                  have hmv' := hg₀.2.2 r m vr vr hrb hmr (fadd_zero hM hvr hea) hrv
                  exact (hg₀.1 m vm vr ⟨q, hq, hmq⟩ hmv') ▸ ih r vr hr hrt hrv)
              exact ts_ext hM fun z =>
                ⟨fun h => False.elim (hz_all (TTau b₀) (tvnat_tau_nat hM hb₀) b₀ c₀ hb₀ rfl hbc₀ z h),
                  fun h => False.elim (hea z h)⟩
            have hwc_eq : wc = a := (fadd_unique hM hadd_c (fadd_zero hM hc₀ hea)).trans hc₀_eq
            have hwc_z : TIsZero (TTau wc) := hwc_eq ▸ haz
            have hv_z : TIsZero (TTau v) := ⟨⟨v, rfl⟩, fun γ hγ hlt =>
              hwc_z.2 γ hγ (ts_lt_of_lt_of_le hM hγ ⟨v, rfl⟩ ⟨wc, rfl⟩ hlt
                (hwc_eq ▸ hc₀_eq ▸ hvc))⟩
            exact Or.inr ⟨hv_z, hwc_z⟩
          · exact Or.inl (ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c₀, rfl⟩ ⟨wc, rfl⟩ hvc
              (fadd_lt_of_pos hM hadd_c haz))
        exact hpn_gt k v y hyk hksb hv_cond
      rcases ts_insert hM g₀ pn hgle with ⟨g₁, hg₁, _⟩
      have hnot_sb : ∀ v : M, ¬ TMemPair sb v g₀ := fun v ⟨q, hq, hmq⟩ => by
        rcases hall q hmq with ⟨k, _, _, _, hkb, _, hqk⟩
        rcases tkpair_inj hq hqk with ⟨rfl, _⟩
        rcases hkb with h | h
        · exact ts_irrefl hM ⟨b₀, rfl⟩ (ts_trans hM ⟨b₀, rfl⟩ ⟨sb, rfl⟩ ⟨b₀, rfl⟩ hstb.2.2.1
            (ts_tau_mem hM h))
        · exact ts_mem_irrefl hM sb (h ▸ (hsb b₀).mpr (Or.inr rfl))
      have hmp_iff : ∀ k v : M, TMemPair k v g₁ ↔ (TMemPair k v g₀ ∨ (k = sb ∧ v = wc)) := by
        intro k v; constructor
        · rintro ⟨q, hq, hmq⟩
          rcases (hg₁ q).mp hmq with hq₀ | rfl
          · exact Or.inl ⟨q, hq, hq₀⟩
          · exact Or.inr (tkpair_inj hq hpn)
        · rintro (⟨q, hq, hq₀⟩ | ⟨rfl, rfl⟩)
          · exact ⟨q, hq, (hg₁ q).mpr (Or.inl hq₀)⟩
          · exact ⟨pn, hpn, (hg₁ pn).mpr (Or.inr rfl)⟩
      have hsb_v : TIsVNat sb := tvnat_succ hb₀ hsb
      have hc₀_le_wc : TLe (TTau c₀) (TTau wc) := by
        rcases tvnat_add_total hM hc₀ ha with ⟨wc', fa', hwc', _, hfa', hawc', hle, _⟩
        exact (fadd_unique hM hadd_c ⟨hc₀, ha, hwc', fa', hfa', hawc'⟩) ▸ hle
      refine ⟨sb, wc, g₁, hsb_v, ts_succ_type_unique hM ((by simpa using hbt) ▸ hstb) hαβ, hwc, ?_,
        (hmp_iff sb wc).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
      · refine ⟨fun k v₁ v₂ h1 h2 => ?_,
          fun e he => (hmp_iff e e).mpr (Or.inl (hg₀.2.1 e he)),
          fun k sk v w hksb hsk hvw hkv => ?_⟩
        · rcases (hmp_iff k v₁).mp h1 with h1 | ⟨hk1, hv1⟩ <;>
            rcases (hmp_iff k v₂).mp h2 with h2 | ⟨hk2, hv2⟩
          · exact hg₀.1 k v₁ v₂ h1 h2
          · exact False.elim (hnot_sb v₁ (hk2 ▸ h1))
          · exact False.elim (hnot_sb v₂ (hk1 ▸ h2))
          · exact hv1.trans hv2.symm
        · have hkv₀ : TMemPair k v g₀ := by
            rcases (hmp_iff k v).mp hkv with h | ⟨rfl, _⟩
            · exact h
            · exact False.elim (ts_mem_irrefl hM k hksb)
          rcases (hsb k).mp hksb with hkb | rfl
          · exact (hmp_iff sk w).mpr (Or.inl (hg₀.2.2 k sk v w hkb hsk hvw hkv₀))
          · have ek : sk = sb := ts_ext hM fun z => (hsk z).trans (hsb z).symm
            have ev : v = c₀ := hg₀.1 k v c₀ hkv₀ hbc₀
            subst ev
            have ew : w = wc := fadd_unique hM hvw hadd_c
            exact (hmp_iff sk w).mpr (Or.inr ⟨ek, ew⟩)
      · rintro k (hksb | hkeq)
        · rcases hdom k ((hsb k).mp hksb) with ⟨v, hv, hkv⟩
          exact ⟨v, hv, (hmp_iff k v).mpr (Or.inl hkv)⟩
        · exact hkeq ▸ ⟨wc, hwc, (hmp_iff sb wc).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      · intro y hy
        rcases (hg₁ y).mp hy with hy₀ | rfl
        · rcases hall y hy₀ with ⟨k, v, hk, hv, hkb, hvc, hyk⟩
          exact ⟨k, v, hk, hv, Or.inl ((hsb k).mpr hkb),
            ts_le_trans hM ⟨v, rfl⟩ ⟨c₀, rfl⟩ ⟨wc, rfl⟩ hvc hc₀_le_wc, hyk⟩
        · exact ⟨sb, wc, hsb_v, hwc, Or.inr rfl, Or.inr rfl, hpn⟩)
  have hex_b := hex (TTau b) (tvnat_tau_nat hM hb)
  simp only [snoc_0_s, snoc_1_1] at hex_b
  rcases hex_b with ⟨b', c, g, hb', hbt, hc, hg, hbc, hdom, hall⟩
  have hbb : b' = b := (tvnat_trichotomy hM hb' hb).2.mpr hbt
  subst hbb
  have hgnat : TNatType (TTau g) := by
    rcases ts_set_succ hM b' with ⟨sb, _, hstb⟩
    rcases ts_set_succ hM c with ⟨sc, _, hstc⟩
    rcases ts_kpair_strict hM sb sc with ⟨pt, _, hptn, hpt_gt⟩
    have hpn : TNatType (TTau pt) := hptn
      (tnat_succ hM (tvnat_tau_nat hM hb) hstb) (tnat_succ hM (tvnat_tau_nat hM hc) hstc)
    have hle : TLe (TTau g) (TTau pt) := (ts_typing hM g hpn.1).mp fun y hy => by
      rcases hall y hy with ⟨k, v, _, _, hkb, hvc, hyk⟩
      have h1 : TLt (TTau k) (TTau sb) := by
        rcases hkb with h | rfl
        · exact ts_trans hM ⟨k, rfl⟩ ⟨b', rfl⟩ ⟨sb, rfl⟩ (ts_tau_mem hM h) hstb.2.2.1
        · exact hstb.2.2.1
      exact hpt_gt k v y hyk h1
        (Or.inl (ts_lt_of_le_of_lt hM ⟨v, rfl⟩ ⟨c, rfl⟩ ⟨sc, rfl⟩ hvc hstc.2.2.1))
    exact ⟨⟨g, rfl⟩, fun lam hlam =>
      ts_lt_of_le_of_lt hM ⟨g, rfl⟩ hpn.1 hlam.1 hle (hpn.2 lam hlam)⟩
  refine ⟨c, g, hc, hgnat, hg, hbc, fun c' g' hg' hbc' => ?_⟩
  have hQ : IsFO (M := M) (k := 3) (fun xs =>
      ∀ k v : M, TIsVNat k → TTau k = xs 2 → TMemPair k v (xs 0) → TMemPair k v (xs 1)) :=
    (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
      (IsFO.imp (IsFO.tau_eq 3 2) (IsFO.imp ⟨tsMemPair 3 4 0, realize_tsMemPair 3 4 0⟩
        ⟨tsMemPair 3 4 1, realize_tsMemPair 3 4 1⟩))))).congr fun _ => by simp
  have hsub := tnat_induction hM (k := 2) hQ (pair2 g g')
    (fun z hz k v _ hkt hkv => by
      have he : ∀ w : M, ¬ TMem w k := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM hw)
      have : v = k := hg.1 k v k hkv (hg.2.1 k he)
      exact this ▸ hg'.2.1 k he)
    (fun α β hαn hαβ ih k v hk hkt hkv => by
      rcases hkv with ⟨q, hq, hmq⟩
      rcases hall q hmq with ⟨_, _, _, _, hkb, _, hq'⟩
      rcases tkpair_inj hq hq' with ⟨rfl, rfl⟩
      rcases tvnat_exists_unique hM α hαn with ⟨m, hm, hmt, _⟩
      rcases ts_set_succ hM m with ⟨sm, hsm, hst⟩
      have hkm : TIsSetSucc k m := by
        have : k = sm := (tvnat_trichotomy hM hk (tvnat_succ hm hsm)).2.mpr
          (hkt.trans (ts_succ_type_unique hM ((by simpa using hmt) ▸ hst) hαβ).symm)
        exact this ▸ hsm
      have hmb : TMem m b' := by
        rcases hkb with h | rfl
        · exact hb.1 k h m ((hkm m).mpr (Or.inr rfl))
        · exact (hkm m).mpr (Or.inr rfl)
      rcases hdom m (Or.inl hmb) with ⟨vm, hvm, hmv⟩
      rcases tvnat_add_total hM hvm ha with ⟨wm, fm, hwm, _, hfm, hmwm, _, _⟩
      have hadd : FAddRel vm a wm := ⟨hvm, ha, hwm, fm, hfm, hmwm⟩
      have hv_eq : v = wm := hg.1 k v wm ⟨q, hq, hmq⟩ (hg.2.2 m k vm wm hmb hkm hadd hmv)
      exact hv_eq ▸ hg'.2.2 m k vm wm hmb hkm hadd (ih m vm hm hmt hmv))
  exact hg'.1 b' c' c hbc' (hsub (TTau b') (tvnat_tau_nat hM hb) b' c hb rfl hbc)

lemma fmul_zero {strict : Bool} (hM : TSBase strict M) {a e : M}
    (ha : TIsVNat a) (he : ∀ z : M, ¬ TMem z e) : FMulRel a e e := by
  rcases tvnat_mul_total hM ha (tvnat_empty he) with ⟨c, g, _, _, hg, hbc, _⟩
  have : c = e := hg.1 e c e hbc (hg.2.1 e he)
  exact ⟨ha, tvnat_empty he, tvnat_empty he, g, hg, this ▸ hbc⟩

lemma fmul_unique {strict : Bool} (hM : TSBase strict M) {a b c₁ c₂ : M}
    (h₁ : FMulRel a b c₁) (h₂ : FMulRel a b c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨ha, hb, _, g₁, hg₁, hm₁⟩
  rcases h₂ with ⟨_, _, _, g₂, hg₂, hm₂⟩
  rcases tvnat_mul_total hM ha hb with ⟨_, _, _, _, _, _, hun⟩
  exact (hun c₁ g₁ hg₁ hm₁).trans (hun c₂ g₂ hg₂ hm₂).symm

lemma fmul_succ {strict : Bool} (hM : TSBase strict M) {a b sb c w : M}
    (hab : FMulRel a b c) (hsb : TIsSetSucc sb b) (hadd : FAddRel c a w) :
    FMulRel a sb w := by
  rcases hab with ⟨ha, hb, _, g₀, hg₀, hbc⟩
  have hsbv : TIsVNat sb := tvnat_succ hb hsb
  rcases tvnat_mul_total hM ha hsbv with ⟨d, g, _, _, hg, hsd, _⟩
  have hgb : FMulTable g a b :=
    ⟨hg.1, hg.2.1, fun k sk u v hkb => hg.2.2 k sk u v ((hsb k).mpr (Or.inl hkb))⟩
  rcases tvnat_mul_total hM ha hb with ⟨c₀, _, _, _, _, _, hun⟩
  have hc₀ : c = c₀ := hun c g₀ hg₀ hbc
  have hgb_c : TMemPair b c g := by
    have hQ : IsFO (M := M) (k := 4) (fun xs =>
        ∀ k : M, TIsVNat k → TTau k = xs 3 → (TMem k (xs 0) ∨ k = xs 0) →
          ∃ v : M, TIsVNat v ∧ TMemPair k v (xs 1) ∧ xs 2 = xs 2) :=
      (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 4, realize_tsIsFinOrd 4⟩
        (IsFO.imp (IsFO.tau_eq 4 3) (IsFO.imp (IsFO.or (IsFO.mem 4 0) (IsFO.eq 4 0))
          (IsFO.ex (IsFO.and ⟨tsIsFinOrd 5, realize_tsIsFinOrd 5⟩
            (IsFO.and ⟨tsMemPair 4 5 1, realize_tsMemPair 4 5 1⟩ (IsFO.eq 2 2)))))))).congr
        fun _ => by simp
    have hall := tnat_induction hM (k := 3) hQ (Fin.snoc (pair2 b g) a)
      (fun z hz k hk hkt _ => ⟨k, hk, hg.2.1 k fun t ht =>
        hz.2 (TTau t) ⟨t, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM ht), rfl⟩)
      (fun α β hαn hαβ ih k hk hkt hkb => by
        rcases tvnat_exists_unique hM α hαn with ⟨m, hm, hmt, _⟩
        rcases ts_set_succ hM m with ⟨sm, hsm, hst⟩
        have hkm : TIsSetSucc k m := by
          have : k = sm := (tvnat_trichotomy hM hk (tvnat_succ hm hsm)).2.mpr
            (hkt.trans (ts_succ_type_unique hM ((by simpa using hmt) ▸ hst) hαβ).symm)
          exact this ▸ hsm
        have hmb : TMem m b := by
          rcases hkb with h | rfl
          · exact hb.1 k h m ((hkm m).mpr (Or.inr rfl))
          · exact (hkm m).mpr (Or.inr rfl)
        rcases ih m hm hmt (Or.inl hmb) with ⟨vm, hvm, hmv, _⟩
        rcases tvnat_add_total hM hvm ha with ⟨wm, fm, hwm, _, hfm, hmwm, _, _⟩
        exact ⟨wm, hwm, hgb.2.2 m k vm wm hmb hkm ⟨hvm, ha, hwm, fm, hfm, hmwm⟩ hmv, rfl⟩)
    rcases hall (TTau b) (tvnat_tau_nat hM hb) b hb rfl (Or.inr rfl) with ⟨v, _, hbv, _⟩
    exact (hun v g hgb hbv).trans hc₀.symm ▸ hbv
  have hw_g : TMemPair sb w g := hg.2.2 b sb c w ((hsb b).mpr (Or.inr rfl)) hsb hadd hgb_c
  exact ⟨ha, hsbv, hadd.2.2.1, g, hg, (hg.1 sb d w hsd hw_g) ▸ hsd⟩

end TSCommon

/-! ### General translation packaging helper (when `eqRel` is `vEq 0 1`) -/

def carrierQuotEquiv {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (heq : τ.eqRel = vEq 0 1) :
    τ.Carrier M ≃ τ.QuotDom M where
  toFun a := Quot.mk (τ.Eqv M) a
  invFun := Quot.lift id fun a b h => Subtype.ext (by
    change τ.eqRel.Realize Empty.elim (pair2 a.1 b.1) at h; rw [heq] at h; exact h)
  left_inv _ := rfl
  right_inv := Quot.ind fun _ => rfl

lemma equiv_models {L : FirstOrder.Language} {A B : Type u} [L.Structure A] [L.Structure B]
    {T : L.Theory} (e : A ≃[L] B) (hA : A ⊨ T) : B ⊨ T := by
  rw [Theory.model_iff] at hA ⊢
  exact fun φ hφ => (StrongHomClass.realize_sentence e φ).mp (hA φ hφ)

lemma mk_interpretation {L₁ L₂ : FirstOrder.Language} {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (τ : Translation L₁ L₂) (heq : τ.eqRel = vEq 0 1)
    (hbuild : ∀ (M : Type u) [L₂.Structure M], M ⊨ T₂ →
      Nonempty (τ.Carrier M) ∧
      ∃ inst : L₁.Structure (τ.Carrier M),
        (∀ {k : ℕ} (R : L₁.Relations k) (xs : Fin k → τ.Carrier M),
          @Language.Structure.RelMap L₁ (τ.Carrier M) inst k R xs ↔
            (τ.rel R).Realize Empty.elim (fun i => (xs i).1)) ∧
        (∀ {k : ℕ} (f : L₁.Functions k) (xs : Fin k → τ.Carrier M) (a : τ.Carrier M),
          @Language.Structure.funMap L₁ (τ.Carrier M) inst k f xs = a ↔
            (τ.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)) ∧
        @Theory.Model L₁ (τ.Carrier M) inst T₁) :
    Interprets.{u} T₁ T₂ := by
  refine ⟨τ, fun M _ hM => ?_⟩
  rcases hbuild M hM with ⟨hne, instC, hrel, hfun, hmod⟩
  have heqv : ∀ a b : τ.Carrier M, τ.Eqv M a b ↔ a = b := fun a b => by
    change τ.eqRel.Realize Empty.elim (pair2 a.1 b.1) ↔ a = b
    rw [heq]; exact ⟨Subtype.ext, congrArg Subtype.val⟩
  have hadm : τ.Admissible M :=
    ⟨hne,
      ⟨fun a => (heqv a a).mpr rfl, fun h => (heqv _ _).mpr ((heqv _ _).mp h).symm,
        fun h1 h2 => (heqv _ _).mpr (((heqv _ _).mp h1).trans ((heqv _ _).mp h2))⟩,
      fun R xs ys hxy hr => by
        have : xs = ys := funext fun i => (heqv _ _).mp (hxy i); exact this ▸ hr,
      fun f xs ys a b hxy hab hf => by
        have hx : xs = ys := funext fun i => (heqv _ _).mp (hxy i)
        have ha : a = b := (heqv _ _).mp hab
        exact hx ▸ ha ▸ hf,
      fun f xs => ⟨@Language.Structure.funMap L₁ _ instC _ f xs, (hfun f xs _).mp rfl,
        fun b hb => (heqv _ _).mpr ((hfun f xs b).mpr hb)⟩⟩
  let eqv : τ.Carrier M ≃ τ.QuotDom M := carrierQuotEquiv τ M heq
  let instQ : L₁.Structure (τ.QuotDom M) :=
    { funMap := fun f xs =>
        eqv (@Language.Structure.funMap L₁ _ instC _ f (fun i => eqv.symm (xs i)))
      RelMap := fun R xs =>
        @Language.Structure.RelMap L₁ _ instC _ R (fun i => eqv.symm (xs i)) }
  have hind : τ.InducesStructure M instQ :=
    ⟨fun R xs => by exact hrel R xs,
      fun f xs a => by
        change eqv (@Language.Structure.funMap L₁ _ instC _ f xs) = eqv a ↔ _
        exact (Equiv.apply_eq_iff_eq eqv).trans (hfun f xs a)⟩
  have hiso : @Language.Equiv L₁ (τ.Carrier M) (τ.QuotDom M) instC instQ :=
    @Language.Equiv.mk L₁ (τ.Carrier M) (τ.QuotDom M) instC instQ eqv
      (fun _ _ => rfl) (fun _ _ => by exact Iff.rfl)
  exact ⟨hadm, instQ, hind, @equiv_models L₁ _ _ instC instQ T₁ hiso hmod⟩

/-! ### Part 1: `PTSTheory` interprets `PATheory` -/

def paInPTS : Translation paLang tsLang where
  dom := tsIsFinOrd 0
  eqRel := vEq 0 1
  rel {_} r := Empty.elim r
  funGraph {k} :=
    match k with
    | 0 => fun _ => fIsEmpty 0
    | 1 => fun _ => fIsSetSucc 1 0
    | 2 => fun op =>
        match op with
        | ArithBin.add => fVAdd 0 1 2
        | ArithBin.mul => fVMul 0 1 2
    | _ + 3 => Empty.elim

noncomputable abbrev paCarrierStruct {M : Type u} [tsLang.Structure M]
    (hM : TSBase true M) : paLang.Structure (paInPTS.Carrier M) where
  funMap {k} :=
    match k with
    | 0 => fun _ _ =>
        ⟨Classical.choose (ts_empty hM),
          (realize_tsIsFinOrd 0 _).mpr (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩
    | 1 => fun _ xs =>
        let hv : TIsVNat (xs 0).1 := (realize_tsIsFinOrd 0 _).mp (xs 0).2
        ⟨Classical.choose (ts_set_succ hM (xs 0).1),
          (realize_tsIsFinOrd 0 _).mpr
            (tvnat_succ hv (Classical.choose_spec (ts_set_succ hM (xs 0).1)).1)⟩
    | 2 => fun op xs =>
        let h0 : TIsVNat (xs 0).1 := (realize_tsIsFinOrd 0 _).mp (xs 0).2
        let h1 : TIsVNat (xs 1).1 := (realize_tsIsFinOrd 0 _).mp (xs 1).2
        match op with
        | ArithBin.add =>
            ⟨Classical.choose (tvnat_add_total hM h0 h1),
              (realize_tsIsFinOrd 0 _).mpr
                (Classical.choose_spec (Classical.choose_spec (tvnat_add_total hM h0 h1))).1⟩
        | ArithBin.mul =>
            ⟨Classical.choose (tvnat_mul_total hM h0 h1),
              (realize_tsIsFinOrd 0 _).mpr
                (Classical.choose_spec (Classical.choose_spec (tvnat_mul_total hM h0 h1))).1⟩
    | _ + 3 => Empty.elim
  RelMap {_} r := Empty.elim r

lemma paCarrier_funGraph {M : Type u} [tsLang.Structure M] (hM : TSBase true M)
    {k : ℕ} (f : paLang.Functions k) (xs : Fin k → paInPTS.Carrier M)
    (a : paInPTS.Carrier M) :
    @Language.Structure.funMap paLang _ (paCarrierStruct hM) k f xs = a ↔
      (paInPTS.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) := by
  have hva : TIsVNat a.1 := (realize_tsIsFinOrd 0 _).mp a.2
  match k, f with
  | 0, () =>
      have he := (Classical.choose_spec (ts_empty hM)).1
      change (⟨Classical.choose (ts_empty hM), _⟩ : paInPTS.Carrier M) = a ↔
        (fIsEmpty (0 : Fin 1)).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      simp only [fIsEmpty, BoundedFormula.realize_all, BoundedFormula.realize_not,
        realize_fMem, realize_bv]
      refine Subtype.ext_iff.trans ?_
      exact ⟨fun h => h ▸ he, fun ha' => ts_ext hM fun z =>
        ⟨fun h => False.elim (he z h), fun h => False.elim (ha' z h)⟩⟩
  | 1, () =>
      have hs := (Classical.choose_spec (ts_set_succ hM (xs 0).1)).1
      change (⟨Classical.choose (ts_set_succ hM (xs 0).1), _⟩ : paInPTS.Carrier M) = a ↔
        (fIsSetSucc 1 0).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      refine Subtype.ext_iff.trans ?_
      have hr : (fIsSetSucc 1 0).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ↔
          TIsSetSucc a.1 (xs 0).1 := by
        simp [fIsSetSucc, TIsSetSucc, realize_fMem, vEq, realize_bv]
      rw [hr]
      exact ⟨fun h => h ▸ hs, fun ha' => ts_ext hM fun z => (hs z).trans (ha' z).symm⟩
  | 2, ArithBin.add =>
      have h0 : TIsVNat (xs 0).1 := (realize_tsIsFinOrd 0 _).mp (xs 0).2
      have h1 : TIsVNat (xs 1).1 := (realize_tsIsFinOrd 0 _).mp (xs 1).2
      have hsp := Classical.choose_spec (Classical.choose_spec (tvnat_add_total hM h0 h1))
      have hrel : FAddRel (xs 0).1 (xs 1).1 (Classical.choose (tvnat_add_total hM h0 h1)) :=
        ⟨h0, h1, hsp.1, _, hsp.2.2.1, hsp.2.2.2.1⟩
      change (⟨Classical.choose (tvnat_add_total hM h0 h1), _⟩ : paInPTS.Carrier M) = a ↔
        (fVAdd 0 1 2).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      refine Subtype.ext_iff.trans ?_; rw [realize_fVAdd]
      change _ = a.1 ↔ FAddRel (xs 0).1 (xs 1).1 a.1
      exact ⟨fun h => h ▸ hrel, fun ha' => fadd_unique hM hrel ha'⟩
  | 2, ArithBin.mul =>
      have h0 : TIsVNat (xs 0).1 := (realize_tsIsFinOrd 0 _).mp (xs 0).2
      have h1 : TIsVNat (xs 1).1 := (realize_tsIsFinOrd 0 _).mp (xs 1).2
      have hsp := Classical.choose_spec (Classical.choose_spec (tvnat_mul_total hM h0 h1))
      have hrel : FMulRel (xs 0).1 (xs 1).1 (Classical.choose (tvnat_mul_total hM h0 h1)) :=
        ⟨h0, h1, hsp.1, _, hsp.2.2.1, hsp.2.2.2.1⟩
      change (⟨Classical.choose (tvnat_mul_total hM h0 h1), _⟩ : paInPTS.Carrier M) = a ↔
        (fVMul 0 1 2).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      refine Subtype.ext_iff.trans ?_; rw [realize_fVMul]
      have hiff : (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1 ∧ TIsVNat a.1 ∧
          ∃ g : M, (fMulTable 3 0 1).Realize Empty.elim
            (Fin.snoc (Fin.snoc (Fin.snoc (fun _ : Fin 1 => (xs 0).1) (xs 1).1) a.1) g) ∧
            TMemPair (xs 1).1 a.1 g) ↔ FMulRel (xs 0).1 (xs 1).1 a.1 := by
        simp only [realize_fMulTable, FMulTable, FMulRel, FAddRel,
          snoc_3_3, snoc_1_s, snoc_0_s, snoc_1_1]
      exact ⟨fun h => hiff.mpr (h ▸ hrel), fun ha' => fmul_unique hM hrel (hiff.mp ha')⟩

/-- First-order definability of realized `paLang`-formulas over `paCarrierStruct hM`. -/
lemma pa_term_fo {M : Type u} [tsLang.Structure M] (hM : TSBase true M) {k : ℕ}
    (t : paLang.Term (Empty ⊕ Fin k)) :
    ∃ θ : tsLang.BoundedFormula Empty (k + 1),
      ∀ (cs : Fin k → paInPTS.Carrier M) (y : M),
        θ.Realize Empty.elim (Fin.snoc (fun i => (cs i).1) y) ↔
          (@Term.realize paLang _ (paCarrierStruct hM) _ (Sum.elim Empty.elim cs) t).1 = y := by
  induction t with
  | var v =>
      cases v with
      | inl e => exact Empty.elim e
      | inr i =>
          exact ⟨vEq (Fin.castSucc i) (Fin.last k), fun cs y => by
            simp [vEq, realize_bv, Term.realize]⟩
  | func f ts ih =>
      rename_i l
      have hargs : ∀ (m : ℕ) (hm : m ≤ l),
          ∃ ψ : tsLang.BoundedFormula Empty (k + m),
            ∀ (cs : Fin k → paInPTS.Carrier M) (zs : Fin m → M),
              ψ.Realize Empty.elim (Fin.append (fun i => (cs i).1) zs) ↔
                ∀ j : Fin m,
                  (@Term.realize paLang _ (paCarrierStruct hM) _ (Sum.elim Empty.elim cs)
                    (ts (Fin.castLE hm j))).1 = zs j := by
        intro m hm
        induction m with
        | zero =>
            exact ⟨⊤, fun cs zs => by simp⟩
        | succ m ihm =>
            rcases ihm (Nat.le_of_succ_le hm) with ⟨ψ₀, hψ₀⟩
            rcases ih ⟨m, hm⟩ with ⟨θm, hθm⟩
            let σ₀ : Fin (k + m) → Fin (k + (m + 1)) := Fin.castSucc
            let σm : Fin (k + 1) → Fin (k + (m + 1)) :=
              Fin.lastCases (Fin.last (k + m)) (fun i => Fin.castAdd (m + 1) i)
            refine ⟨substVars σ₀ ψ₀ ⊓ substVars σm θm, fun cs zs => ?_⟩
            rw [BoundedFormula.realize_inf, realize_substVars, realize_substVars]
            have hc0 : Fin.append (fun i => (cs i).1) zs ∘ σ₀ =
                Fin.append (fun i => (cs i).1) (Fin.init zs) := by
              funext x
              refine Fin.addCases (fun i => ?_) (fun j => ?_) x
              · change Fin.append (fun i => (cs i).1) zs (Fin.castAdd (m + 1) i) = _
                simp [Fin.append_left]
              · change Fin.append (fun i => (cs i).1) zs (Fin.natAdd k (Fin.castSucc j)) = _
                simp [Fin.append_right, Fin.init]
            have hcm : Fin.append (fun i => (cs i).1) zs ∘ σm =
                Fin.snoc (fun i => (cs i).1) (zs (Fin.last m)) := by
              funext x
              refine Fin.lastCases ?_ (fun i => ?_) x
              · simp [σm, Fin.append, Fin.addCases]
                congr 1; ext; dsimp; omega
              · simp [σm, Fin.append_left]
            rw [hc0, hcm, hψ₀ cs (Fin.init zs), hθm cs (zs (Fin.last m))]
            exact ⟨fun ⟨h1, h2⟩ j => Fin.lastCases h2 (fun r => h1 r) j,
              fun h => ⟨fun r => h (Fin.castSucc r), h (Fin.last m)⟩⟩
      rcases hargs l le_rfl with ⟨ψ, hψ⟩
      let exN := fun m (φ : tsLang.BoundedFormula Empty (k + 1 + m)) => exBlock (k := k + 1) m φ
      let hexN := fun m (φ : tsLang.BoundedFormula Empty (k + 1 + m)) vs => realize_exBlock (M := M) (k := k + 1) m φ vs
      let σψ : Fin (k + l) → Fin (k + 1 + l) :=
        Fin.addCases (fun i => Fin.castAdd l (Fin.castSucc i)) (fun j => Fin.natAdd (k + 1) j)
      let σg : Fin (l + 1) → Fin (k + 1 + l) :=
        Fin.lastCases (Fin.castAdd l (Fin.last k)) (fun j => Fin.natAdd (k + 1) j)
      let body : tsLang.BoundedFormula Empty (k + 1 + l) :=
        substVars σψ ψ ⊓ (substVars σg (paInPTS.funGraph f) ⊓ tsIsFinOrd (Fin.castAdd l (Fin.last k)))
      refine ⟨exN l body, fun cs y => ?_⟩
      rw [hexN]
      have hbody : ∀ zs : Fin l → M,
          body.Realize Empty.elim (Fin.append (Fin.snoc (fun i => (cs i).1) y) zs) ↔
            ((∀ j : Fin l, (@Term.realize paLang _ (paCarrierStruct hM) _
                (Sum.elim Empty.elim cs) (ts j)).1 = zs j) ∧
              (paInPTS.funGraph f).Realize Empty.elim (Fin.snoc zs y) ∧ TIsVNat y) := by
        intro zs
        simp only [body, BoundedFormula.realize_inf, realize_substVars, realize_tsIsFinOrd]
        have h1 : Fin.append (Fin.snoc (fun i => (cs i).1) y) zs ∘ σψ =
            Fin.append (fun i => (cs i).1) zs := by
          funext x; refine Fin.addCases (fun i => by simp [σψ, Fin.append_left])
            (fun j => by simp [σψ, Fin.append_right]) x
        have h2 : Fin.append (Fin.snoc (fun i => (cs i).1) y) zs ∘ σg = Fin.snoc zs y := by
          funext x; refine Fin.lastCases (by simp [σg, Fin.append_left])
            (fun j => by simp [σg, Fin.append_right]) x
        have h3 : Fin.append (Fin.snoc (fun i => (cs i).1) y) zs (Fin.castAdd l (Fin.last k)) = y :=
          by simp [Fin.append_left]
        rw [h1, h2, h3, hψ cs zs]; rfl
      simp only [hbody]
      let args : Fin l → paInPTS.Carrier M := fun j =>
        @Term.realize paLang _ (paCarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts j)
      constructor
      · rintro ⟨zs, hzs, hfg, hy⟩
        have heq : zs = fun j => (args j).1 := funext fun j => (hzs j).symm
        rw [heq] at hfg
        let yc : paInPTS.Carrier M := ⟨y, (realize_tsIsFinOrd 0 _).mpr hy⟩
        exact congrArg Subtype.val ((paCarrier_funGraph hM f args yc).mpr hfg)
      · intro h
        let res : paInPTS.Carrier M :=
          @Language.Structure.funMap paLang _ (paCarrierStruct hM) l f args
        have hres : res.1 = y := h
        subst hres
        exact ⟨fun j => (args j).1, fun _ => rfl,
          (paCarrier_funGraph hM f args res).mp rfl, (realize_tsIsFinOrd 0 _).mp res.2⟩

lemma pa_formula_fo {M : Type u} [tsLang.Structure M] (hM : TSBase true M) :
    ∀ {k : ℕ} (φ : paLang.BoundedFormula Empty k),
      ∃ φ' : tsLang.BoundedFormula Empty k,
        ∀ cs : Fin k → paInPTS.Carrier M,
          φ'.Realize Empty.elim (fun i => (cs i).1) ↔
            @BoundedFormula.Realize paLang _ (paCarrierStruct hM) _ k φ Empty.elim cs
  | _, BoundedFormula.falsum => ⟨⊥, fun _ => Iff.rfl⟩
  | _, BoundedFormula.equal t₁ t₂ => by
      rcases pa_term_fo hM t₁ with ⟨θ₁, hθ₁⟩
      rcases pa_term_fo hM t₂ with ⟨θ₂, hθ₂⟩
      refine ⟨BoundedFormula.ex (θ₁ ⊓ θ₂), fun cs => ?_⟩
      simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, hθ₁ cs, hθ₂ cs]
      exact ⟨fun ⟨_, h1, h2⟩ => Subtype.ext (h1.trans h2.symm), fun h => ⟨_, rfl, congrArg Subtype.val h.symm⟩⟩
  | _, BoundedFormula.rel r _ => Empty.elim r
  | _, BoundedFormula.imp f₁ f₂ => by
      rcases pa_formula_fo hM f₁ with ⟨g₁, hg₁⟩
      rcases pa_formula_fo hM f₂ with ⟨g₂, hg₂⟩
      exact ⟨g₁.imp g₂, fun cs => imp_congr (hg₁ cs) (hg₂ cs)⟩
  | k, BoundedFormula.all f => by
      rcases pa_formula_fo hM f with ⟨g, hg⟩
      refine ⟨BoundedFormula.all ((tsIsFinOrd (Fin.last k)).imp g), fun cs => ?_⟩
      simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_tsIsFinOrd, Fin.snoc_last]
      constructor
      · intro h c
        have hc : (fun i => (Fin.snoc (α := fun _ => paInPTS.Carrier M) cs c i).1) = Fin.snoc (fun i => (cs i).1) c.1 := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        exact (hg (Fin.snoc cs c)).mp (hc.symm ▸ h c.1 ((realize_tsIsFinOrd 0 _).mp c.2))
      · intro h a ha
        let c : paInPTS.Carrier M := ⟨a, (realize_tsIsFinOrd 0 _).mpr ha⟩
        have hc : (fun i => (Fin.snoc (α := fun _ => paInPTS.Carrier M) cs c i).1) =
            Fin.snoc (fun i => (cs i).1) a := by
          funext i; refine Fin.lastCases (by rw [snoc_last_c, snoc_last_c])
            (fun j => by rw [snoc_cast_c, snoc_cast_c]) i
        exact hc ▸ (hg (Fin.snoc cs c)).mpr (h c)

lemma pts_interprets_pa : Interprets.{u} PATheory PTSTheory := by
  refine mk_interpretation paInPTS rfl fun M _ hMp => ?_
  have hM : TSBase true M := Or.inl ⟨rfl, hMp⟩
  let instC := paCarrierStruct hM
  let _ : paLang.Structure (paInPTS.Carrier M) := instC
  let zC : paInPTS.Carrier M := Language.Structure.funMap (L := paLang) (n := 0) () Fin.elim0
  let sC (a : paInPTS.Carrier M) : paInPTS.Carrier M :=
    Language.Structure.funMap (L := paLang) (n := 1) () (fun _ => a)
  let addC (a b : paInPTS.Carrier M) : paInPTS.Carrier M :=
    Language.Structure.funMap (L := paLang) (n := 2) ArithBin.add (pair2 a b)
  let mulC (a b : paInPTS.Carrier M) : paInPTS.Carrier M :=
    Language.Structure.funMap (L := paLang) (n := 2) ArithBin.mul (pair2 a b)
  have hzC : ∀ w : M, ¬ TMem w zC.1 := (Classical.choose_spec (ts_empty hM)).1
  have hsC : ∀ a : paInPTS.Carrier M, TIsSetSucc (sC a).1 a.1 := fun a =>
    (Classical.choose_spec (ts_set_succ hM a.1)).1
  have haddC : ∀ a b c : paInPTS.Carrier M, addC a b = c ↔ FAddRel a.1 b.1 c.1 := fun a b c =>
    (paCarrier_funGraph hM (k := 2) ArithBin.add (pair2 a b) c).trans (realize_fVAdd 0 1 2 _)
  have hmulC : ∀ a b c : paInPTS.Carrier M, mulC a b = c ↔ FMulRel a.1 b.1 c.1 := fun a b c =>
    (paCarrier_funGraph hM (k := 2) ArithBin.mul (pair2 a b) c).trans
      ((realize_fVMul 0 1 2 _).trans (by
        simp only [realize_fMulTable, FMulTable, FMulRel, FAddRel, snoc_2_2, snoc_1_s, snoc_0_s]; rfl))
  have hvC : ∀ a : paInPTS.Carrier M, TIsVNat a.1 := fun a => (realize_tsIsFinOrd 0 _).mp a.2
  refine ⟨⟨zC⟩, instC, fun r => Empty.elim r, paCarrier_funGraph hM, ?_⟩
  rw [Theory.model_iff]
  intro σ hσ
  have rZero : ∀ {k : ℕ} {v : Empty → paInPTS.Carrier M} (xs : Fin k → paInPTS.Carrier M),
      (paZero (k := k)).realize (Sum.elim v xs) = zC := fun _ =>
    congrArg (Language.Structure.funMap (L := paLang) (n := 0) ()) (Subsingleton.elim _ _)
  have rSucc : ∀ {k : ℕ} {v : Empty → paInPTS.Carrier M} (t : paLang.Term (Empty ⊕ Fin k)) xs,
      (paSucc t).realize (Sum.elim v xs) = sC (t.realize (Sum.elim v xs)) := fun _ _ => rfl
  have rAdd : ∀ {k : ℕ} {v : Empty → paInPTS.Carrier M} (t₁ t₂ : paLang.Term (Empty ⊕ Fin k)) xs,
      (paAdd t₁ t₂).realize (Sum.elim v xs) =
        addC (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := fun t₁ t₂ xs => by
    change Language.Structure.funMap (L := paLang) (n := 2) ArithBin.add
      (Term.realize (Sum.elim _ xs) ∘ pair2 t₁ t₂) = _; rw [pair2_comp]
  have rMul : ∀ {k : ℕ} {v : Empty → paInPTS.Carrier M} (t₁ t₂ : paLang.Term (Empty ⊕ Fin k)) xs,
      (paMul t₁ t₂).realize (Sum.elim v xs) =
        mulC (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := fun t₁ t₂ xs => by
    change Language.Structure.funMap (L := paLang) (n := 2) ArithBin.mul
      (Term.realize (Sum.elim _ xs) ∘ pair2 t₁ t₂) = _; rw [pair2_comp]
  rcases hσ with hbase | ⟨n, φ, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [paSuccNeZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, rSucc, rZero, realize_bv]
      intro a h
      exact hzC a.1 ((congrArg Subtype.val h) ▸ (hsC a a.1).mpr (Or.inr rfl))
    · simp only [paSuccInj, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, vEq, rSucc, realize_bv]
      intro a b h
      simp only [snoc_1_1, snoc_0_s, snoc_0_0] at h ⊢
      have heq : (sC a).1 = (sC b).1 := congrArg Subtype.val h
      refine Subtype.ext ?_
      have hab : TMem a.1 b.1 ∨ a.1 = b.1 := (hsC b a.1).mp (heq ▸ (hsC a a.1).mpr (Or.inr rfl))
      have hba : TMem b.1 a.1 ∨ b.1 = a.1 := (hsC a b.1).mp (heq.symm ▸ (hsC b b.1).mpr (Or.inr rfl))
      rcases hab with h1 | h1
      · rcases hba with h2 | h2
        · exact False.elim (ts_mem_irrefl hM a.1 ((hvC a).1 b.1 h2 a.1 h1))
        · exact h2.symm
      · exact h1
    · simp only [paAddZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual, rAdd, rZero, realize_bv]
      intro a; exact (haddC _ zC _).mpr (fadd_zero hM (hvC _) hzC)
    · simp only [paAddSucc, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual, rAdd, rSucc, realize_bv]
      intro a b
      simp only [snoc_1_1, snoc_0_s, snoc_0_0]
      exact (haddC a (sC b) (sC (addC a b))).mpr
        (fadd_succ hM ((haddC a b (addC a b)).mp rfl) (hsC b) (hsC (addC a b)))
    · simp only [paMulZero, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual, rMul, rZero, realize_bv]
      intro a; exact (hmulC _ zC zC).mpr (fmul_zero hM (hvC _) hzC)
    · simp only [paMulSucc, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual, rMul, rAdd, rSucc, realize_bv]
      intro a b
      simp only [snoc_1_1, snoc_0_s, snoc_0_0]
      exact (hmulC a (sC b) (addC (mulC a b) a)).mpr
        (fmul_succ hM ((hmulC a b (mulC a b)).mp rfl) (hsC b)
          ((haddC (mulC a b) a (addC (mulC a b) a)).mp rfl))
  ·
    simp only [paInduction, realize_closeAll, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
      realize_substVars, rZero, rSucc, realize_bv]
    rintro cs ⟨h0, hstep⟩ c
    rcases pa_formula_fo hM φ with ⟨φ', hφ'⟩
    let Q : (Fin (n + 1) → M) → Prop := fun xs =>
      ∀ m : M, TIsVNat m → TTau m = xs (Fin.last n) →
        φ'.Realize Empty.elim (Fin.snoc (fun i : Fin n => xs (Fin.castSucc i)) m)
    have hQ : IsFO (M := M) Q := by
      let σ : Fin (n + 1) → Fin (n + 2) :=
        Fin.lastCases (Fin.last (n + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
      refine (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd (Fin.last (n + 1)),
          realize_tsIsFinOrd (Fin.last (n + 1))⟩
        (IsFO.imp (IsFO.tau_eq (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)))
          (IsFO.comp σ ⟨φ', fun _ => Iff.rfl⟩)))).congr fun xs => forall_congr' fun m => by
        have hc : Fin.snoc xs m ∘ σ = Fin.snoc (fun i : Fin n => xs (Fin.castSucc i)) m := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ]
        simp [hc]
    have hsnoc_c : ∀ d : paInPTS.Carrier M,
        Fin.snoc (fun i => (cs i).1) d.1 = (fun i => (Fin.snoc (α := fun _ => paInPTS.Carrier M) cs d i).1) := fun d => by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hsnoc_u : ∀ α : M,
        (fun i : Fin n => Fin.snoc (α := fun _ => M) (fun j => (cs j).1) α (Fin.castSucc i)) =
          (fun j => (cs j).1) := fun _ => by funext i; simp
    have hall := tnat_induction hM (k := n) hQ (fun i => (cs i).1)
      (fun z hz m hm hmt => by
        simp only [hsnoc_u]
        have hm0 : (⟨m, (realize_tsIsFinOrd 0 _).mpr hm⟩ : paInPTS.Carrier M) = zC :=
          Subtype.ext (ts_ext hM fun w =>
            ⟨fun hw => False.elim (hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hmt) ▸ ts_tau_mem hM hw)),
              fun hw => False.elim (hzC w hw)⟩)
        rw [hsnoc_c ⟨m, (realize_tsIsFinOrd 0 _).mpr hm⟩, hφ', hm0]
        exact h0 zC (by simp))
      (fun α β hαn hαβ ih m hm hmt => by
        simp only [hsnoc_u] at ih ⊢
        rcases tvnat_exists_unique hM α hαn with ⟨r, hr, hrt, _⟩
        let rC : paInPTS.Carrier M := ⟨r, (realize_tsIsFinOrd 0 _).mpr hr⟩
        have hmr : (⟨m, (realize_tsIsFinOrd 0 _).mpr hm⟩ : paInPTS.Carrier M) = sC rC := by
          apply Subtype.ext
          have hmt' : TTau m = β := by simpa using hmt
          exact (tvnat_trichotomy hM hm (hvC (sC rC))).2.mpr
            (hmt'.trans (ts_succ_type_unique hM
              (hrt ▸ (Classical.choose_spec (ts_set_succ hM r)).2) hαβ).symm)
        have hih' : φ'.Realize Empty.elim (Fin.snoc (fun i => (cs i).1) r) := by
          simpa using ih r hr (by simpa using hrt)
        have hih : φ.Realize Empty.elim (Fin.snoc cs rC) :=
          (hφ' (Fin.snoc cs rC)).mp (hsnoc_c rC ▸ hih')
        have hst := hstep rC hih (sC rC) (by simp)
        have hc : (Fin.snoc (Fin.snoc cs rC) (sC rC) ∘
            Fin.lastCases (Fin.last (n + 1)) (fun i : Fin n => Fin.castSucc (Fin.castSucc i))) =
            Fin.snoc cs (sC rC) := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [hc] at hst
        rw [hsnoc_c ⟨m, (realize_tsIsFinOrd 0 _).mpr hm⟩, hφ', hmr]
        exact hst)
    have hres := hall (TTau c.1) (tvnat_tau_nat hM (hvC c)) c.1 (hvC c) (by simp)
    simp only [hsnoc_u] at hres
    exact (hφ' (Fin.snoc cs c)).mp (hsnoc_c c ▸ hres)

/-! ### Part 2: `ImpPTSTheory` interprets full second-order arithmetic `Z2Theory` -/

/-- Exact characterization of weak (`≤ α`) quantifier relativization. -/
lemma realize_boundQuant_false {M : Type u} [tsLang.Structure M] :
    ∀ {k : ℕ} (iα : Fin k) (φ : tsLang.BoundedFormula Empty k) (xs : Fin k → M),
      (boundQuant false iα φ).Realize Empty.elim xs ↔
        match φ with
        | BoundedFormula.falsum => False
        | BoundedFormula.equal t₁ t₂ =>
            t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs)
        | BoundedFormula.rel R ts =>
            Language.Structure.RelMap R (fun i => (ts i).realize (Sum.elim Empty.elim xs))
        | BoundedFormula.imp f₁ f₂ =>
            (boundQuant false iα f₁).Realize Empty.elim xs →
              (boundQuant false iα f₂).Realize Empty.elim xs
        | BoundedFormula.all f =>
            ∀ a : M, TLe (TTau a) (xs iα) →
              (boundQuant false (Fin.castSucc iα) f).Realize Empty.elim (Fin.snoc xs a)
  | _, _, BoundedFormula.falsum, _ => Iff.rfl
  | _, _, BoundedFormula.equal _ _, _ => Iff.rfl
  | _, _, BoundedFormula.rel _ _, _ => Iff.rfl
  | _, _, BoundedFormula.imp _ _, _ => Iff.rfl
  | _, iα, BoundedFormula.all f, xs => by
      simp [boundQuant, realize_fLe, realize_fTau, realize_bv]

lemma bq_false_not {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ : tsLang.BoundedFormula Empty k) (xs : Fin k → M) :
    (boundQuant false iα φ.not).Realize Empty.elim xs ↔
      ¬ (boundQuant false iα φ).Realize Empty.elim xs := Iff.rfl

lemma bq_false_inf {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ ψ : tsLang.BoundedFormula Empty k) (xs : Fin k → M) :
    (boundQuant false iα (φ ⊓ ψ)).Realize Empty.elim xs ↔
      ((boundQuant false iα φ).Realize Empty.elim xs ∧
        (boundQuant false iα ψ).Realize Empty.elim xs) := by
  change ¬ (_ → ¬ _) ↔ _; tauto

lemma bq_false_sup {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ ψ : tsLang.BoundedFormula Empty k) (xs : Fin k → M) :
    (boundQuant false iα (φ ⊔ ψ)).Realize Empty.elim xs ↔
      ((boundQuant false iα φ).Realize Empty.elim xs ∨
        (boundQuant false iα ψ).Realize Empty.elim xs) := by
  change (¬ _ → _) ↔ _; tauto

lemma bq_false_iff {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ ψ : tsLang.BoundedFormula Empty k) (xs : Fin k → M) :
    (boundQuant false iα (φ.iff ψ)).Realize Empty.elim xs ↔
      ((boundQuant false iα φ).Realize Empty.elim xs ↔
        (boundQuant false iα ψ).Realize Empty.elim xs) := by
  change ¬ ((_ → _) → ¬ (_ → _)) ↔ _; tauto

lemma bq_false_ex {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ : tsLang.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (boundQuant false iα φ.ex).Realize Empty.elim xs ↔
      ∃ a : M, TLe (TTau a) (xs iα) ∧
        (boundQuant false (Fin.castSucc iα) φ).Realize Empty.elim (Fin.snoc xs a) := by
  change ¬ (∀ a : M, _ → ¬ _) ↔ _
  simp [realize_fLe, realize_fTau, realize_bv]

lemma bq_false_all {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ : tsLang.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (boundQuant false iα φ.all).Realize Empty.elim xs ↔
      ∀ a : M, TLe (TTau a) (xs iα) →
        (boundQuant false (Fin.castSucc iα) φ).Realize Empty.elim (Fin.snoc xs a) := by
  simp [boundQuant, realize_fLe, realize_fTau, realize_bv]

lemma bq_substVars {k m : ℕ} (iα : Fin m) (σ : Fin k → Fin m)
    (φ : tsLang.BoundedFormula Empty k) :
    ∀ {M : Type u} [tsLang.Structure M] (xs : Fin m → M) (jα : Fin k),
      xs (σ jα) = xs iα →
      ((boundQuant false iα (substVars σ φ)).Realize Empty.elim xs ↔
        (boundQuant false jα φ).Realize Empty.elim (xs ∘ σ)) := by
  induction φ generalizing m with
  | falsum => intro _ _ _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
      intro M _ xs _ _
      exact realize_substVars σ (BoundedFormula.equal t₁ t₂) xs
  | rel R ts =>
      intro M _ xs _ _
      exact realize_substVars σ (BoundedFormula.rel R ts) xs
  | imp f₁ f₂ ih₁ ih₂ =>
      intro M _ xs jα hj
      exact imp_congr (ih₁ iα σ xs jα hj) (ih₂ iα σ xs jα hj)
  | all f ih =>
      intro M _ xs jα hj
      rw [substVars, bq_false_all, bq_false_all]
      refine forall_congr' fun a => ?_
      refine imp_congr (by simp [hj]) ?_
      have h1 := ih (Fin.castSucc iα) (shiftSubst σ) (Fin.snoc xs a) (Fin.castSucc jα)
        (by simpa [shiftSubst] using hj)
      have hsc : Fin.snoc xs a ∘ shiftSubst σ = Fin.snoc (xs ∘ σ) a := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shiftSubst]
      rwa [hsc] at h1

@[local simp] lemma relabel_bv {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (i : Fin m) : (bv (L := L) i).relabel (Sum.map id σ) = bv (σ i) := rfl

@[local simp] lemma relabel_fTau {m k : ℕ} (σ : Fin m → Fin k)
    (t : tsLang.Term (Empty ⊕ Fin m)) :
    (fTau t).relabel (Sum.map id σ) = fTau (t.relabel (Sum.map id σ)) := by
  simp only [fTau, Term.relabel]

@[local simp] lemma substVars_top {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k) :
    substVars (L := L) σ ⊤ = ⊤ := rfl

@[local simp] lemma substVars_bot {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k) :
    substVars (L := L) σ ⊥ = ⊥ := rfl

@[local simp] lemma substVars_imp {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ ψ : L.BoundedFormula Empty m) :
    substVars σ (φ.imp ψ) = (substVars σ φ).imp (substVars σ ψ) := rfl

@[local simp] lemma substVars_not {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ : L.BoundedFormula Empty m) :
    substVars σ φ.not = (substVars σ φ).not := rfl

@[local simp] lemma substVars_inf {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ ψ : L.BoundedFormula Empty m) :
    substVars σ (φ ⊓ ψ) = substVars σ φ ⊓ substVars σ ψ := rfl

@[local simp] lemma substVars_sup {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ ψ : L.BoundedFormula Empty m) :
    substVars σ (φ ⊔ ψ) = substVars σ φ ⊔ substVars σ ψ := rfl

@[local simp] lemma substVars_iff {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ ψ : L.BoundedFormula Empty m) :
    substVars σ (φ.iff ψ) = (substVars σ φ).iff (substVars σ ψ) := rfl

@[local simp] lemma substVars_all {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ : L.BoundedFormula Empty (m + 1)) :
    substVars σ (BoundedFormula.all φ) = BoundedFormula.all (substVars (shiftSubst σ) φ) := rfl

@[local simp] lemma substVars_ex {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (φ : L.BoundedFormula Empty (m + 1)) :
    substVars σ (BoundedFormula.ex φ) = BoundedFormula.ex (substVars (shiftSubst σ) φ) := rfl

@[local simp] lemma substVars_vEq {L : FirstOrder.Language} {m k : ℕ} (σ : Fin m → Fin k)
    (i j : Fin m) : substVars (L := L) σ (vEq i j) = vEq (σ i) (σ j) := rfl

@[local simp] lemma substVars_fMem {m k : ℕ} (σ : Fin m → Fin k)
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin m)) :
    substVars σ (fMem t₁ t₂) =
      fMem (t₁.relabel (Sum.map id σ)) (t₂.relabel (Sum.map id σ)) := by
  simp only [fMem, substVars]
  exact congrArg _ (funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)

@[local simp] lemma substVars_fLt {m k : ℕ} (σ : Fin m → Fin k)
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin m)) :
    substVars σ (fLt t₁ t₂) =
      fLt (t₁.relabel (Sum.map id σ)) (t₂.relabel (Sum.map id σ)) := by
  simp only [fLt, substVars]
  exact congrArg _ (funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)

@[local simp] lemma shiftSubst_succ_last {m k : ℕ} (σ : Fin (m + 1) → Fin (k + 1)) :
    shiftSubst σ (Fin.last m).succ = Fin.last (k + 1) := by simp [shiftSubst]

@[local simp] lemma shiftSubst_zero_s {m k : ℕ} (σ : Fin (m + 1) → Fin k) :
    shiftSubst σ 0 = (σ 0).castSucc := Fin.lastCases_castSucc (0 : Fin (m + 1))

@[local simp] lemma shiftSubst_one_2 {m k : ℕ} (σ : Fin (m + 2) → Fin k) :
    shiftSubst σ 1 = (σ 1).castSucc := Fin.lastCases_castSucc (1 : Fin (m + 2))

@[local simp] lemma shiftSubst_two_2 {k : ℕ} (σ : Fin 2 → Fin k) :
    shiftSubst σ 2 = Fin.last k := Fin.lastCases_last

@[local simp] lemma shiftSubst_two_s {m k : ℕ} (σ : Fin (m + 3) → Fin k) :
    shiftSubst σ 2 = (σ 2).castSucc := Fin.lastCases_castSucc (2 : Fin (m + 3))

@[local simp] lemma shiftSubst_three_3 {k : ℕ} (σ : Fin 3 → Fin k) :
    shiftSubst σ 3 = Fin.last k := Fin.lastCases_last

@[local simp] lemma fin_cases_succ {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (i : Fin n) :
    (Fin.cases (motive := fun _ => α) a f) i.succ = f i := rfl

@[local simp] lemma fin_cases_last {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cases (motive := fun _ => α) a f) (Fin.last (n + 1)) = f (Fin.last n) := rfl

@[local simp] lemma fin_cases_1 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cases (motive := fun _ => α) a f) 1 = f 0 := rfl

@[local simp] lemma fin_cases_2 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cases (motive := fun _ => α) a f) 2 = f 1 := rfl

@[local simp] lemma fin_lastCases_succ_last {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.lastCases (motive := fun _ => α) a f) (Fin.last n).succ = a := Fin.lastCases_last

@[local simp] lemma fin_lastCases_0_s {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.lastCases (motive := fun _ => α) a f) 0 = f 0 := Fin.lastCases_castSucc 0

@[local simp] lemma fin_lastCases_1_s {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    (Fin.lastCases (motive := fun _ => α) a f) 1 = f 1 := Fin.lastCases_castSucc 1

@[local simp] lemma shiftSubst_last {m k : ℕ} (σ : Fin m → Fin k) :
    shiftSubst σ (Fin.last m) = Fin.last k := by simp [shiftSubst]

@[local simp] lemma shiftSubst_castSucc {m k : ℕ} (σ : Fin m → Fin k) (i : Fin m) :
    shiftSubst σ i.castSucc = (σ i).castSucc := by simp [shiftSubst]

@[local simp] lemma substVars_fIsEmpty {m k : ℕ} (σ : Fin m → Fin k) (ie : Fin m) :
    substVars σ (fIsEmpty ie) = fIsEmpty (σ ie) := by simp [fIsEmpty]

@[local simp] lemma substVars_fIsSetSucc {m k : ℕ} (σ : Fin m → Fin k) (is_ ix : Fin m) :
    substVars σ (fIsSetSucc is_ ix) = fIsSetSucc (σ is_) (σ ix) := by simp [fIsSetSucc]

@[local simp] lemma substVars_tsIsFinOrd {m k : ℕ} (σ : Fin m → Fin k) (i : Fin m) :
    substVars σ (tsIsFinOrd i) = tsIsFinOrd (σ i) := by simp [tsIsFinOrd]

@[local simp] lemma substVars_tsIsPair {m k : ℕ} (σ : Fin m → Fin k) (ip ia ib : Fin m) :
    substVars σ (tsIsPair ip ia ib) = tsIsPair (σ ip) (σ ia) (σ ib) := by simp [tsIsPair]

@[local simp] lemma substVars_tsIsKPair {m k : ℕ} (σ : Fin m → Fin k) (ip ia ib : Fin m) :
    substVars σ (tsIsKPair ip ia ib) = tsIsKPair (σ ip) (σ ia) (σ ib) := by simp [tsIsKPair]

@[local simp] lemma substVars_tsMemPair {m k : ℕ} (σ : Fin m → Fin k) (ia ib ir : Fin m) :
    substVars σ (tsMemPair ia ib ir) = tsMemPair (σ ia) (σ ib) (σ ir) := by simp [tsMemPair]

@[local simp] lemma substVars_fAddTable {m k : ℕ} (σ : Fin m → Fin k) (jf ja jb : Fin m) :
    substVars σ (fAddTable jf ja jb) = fAddTable (σ jf) (σ ja) (σ jb) := by simp [fAddTable]

@[local simp] lemma substVars_fVAdd {m k : ℕ} (σ : Fin m → Fin k) (ia ib ic : Fin m) :
    substVars σ (fVAdd ia ib ic) = fVAdd (σ ia) (σ ib) (σ ic) := by simp [fVAdd]

@[local simp] lemma substVars_fMulTable {m k : ℕ} (σ : Fin m → Fin k) (jg ja jb : Fin m) :
    substVars σ (fMulTable jg ja jb) = fMulTable (σ jg) (σ ja) (σ jb) := by simp [fMulTable]

@[local simp] lemma substVars_fVMul {m k : ℕ} (σ : Fin m → Fin k) (ia ib ic : Fin m) :
    substVars σ (fVMul ia ib ic) = fVMul (σ ia) (σ ib) (σ ic) := by simp [fVMul]

lemma substVars_comp {L : FirstOrder.Language} {p q r : ℕ}
    (τ₁ : Fin p → Fin q) (τ₂ : Fin q → Fin r) (χ : L.BoundedFormula Empty p) :
    substVars τ₂ (substVars τ₁ χ) = substVars (τ₂ ∘ τ₁) χ := by
  induction χ generalizing q r with
  | falsum => rfl
  | equal u₁ u₂ =>
      simp only [substVars, Term.relabel_relabel]
      have h : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
          Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
      rw [h]
  | rel R us =>
      simp only [substVars, Term.relabel_relabel]
      have h : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
          Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
      simp only [h]
  | imp c₁ c₂ ic₁ ic₂ => simp [substVars, ic₁, ic₂]
  | all c ic =>
      simp only [substVars, ic]
      exact congrArg BoundedFormula.all (congrArg (substVars · c)
        (funext fun x => Fin.lastCases (by simp) (fun _ => by simp) x))

lemma bq_false_imp {M : Type u} [tsLang.Structure M] {k : ℕ} (iα : Fin k)
    (φ ψ : tsLang.BoundedFormula Empty k) (xs : Fin k → M) :
    (boundQuant false iα (φ.imp ψ)).Realize Empty.elim xs ↔
      ((boundQuant false iα φ).Realize Empty.elim xs →
        (boundQuant false iα ψ).Realize Empty.elim xs) := Iff.rfl

@[local simp] lemma bq_fMem {M : Type u} [tsLang.Structure M] (s : Bool) {k : ℕ} (iα : Fin k)
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (boundQuant s iα (fMem t₁ t₂)).Realize Empty.elim xs ↔
      TMem (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  simp only [fMem, boundQuant, BoundedFormula.Realize, TMem]
  exact Iff.of_eq (congrArg _ (pair2_comp _ _ _))

@[local simp] lemma bq_fLt {M : Type u} [tsLang.Structure M] (s : Bool) {k : ℕ} (iα : Fin k)
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (boundQuant s iα (fLt t₁ t₂)).Realize Empty.elim xs ↔
      TLt (t₁.realize (Sum.elim Empty.elim xs)) (t₂.realize (Sum.elim Empty.elim xs)) := by
  simp only [fLt, boundQuant, BoundedFormula.Realize, TLt]
  exact Iff.of_eq (congrArg _ (pair2_comp _ _ _))

@[local simp] lemma bq_vEq {M : Type u} [tsLang.Structure M] (s : Bool) {k : ℕ} (iα i j : Fin k)
    (xs : Fin k → M) :
    (boundQuant s iα (vEq i j)).Realize Empty.elim xs ↔ xs i = xs j := Iff.rfl

@[local simp] lemma bq_bdEqual {M : Type u} [tsLang.Structure M] (s : Bool) {k : ℕ} (iα : Fin k)
    (t₁ t₂ : tsLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (boundQuant s iα (t₁.bdEqual t₂)).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := Iff.rfl

/-! Absoluteness of bounded set-theoretic and arithmetic predicates under `boundQuant false iα`. -/
section BoundedAbsoluteness

variable {M : Type u} [tsLang.Structure M]

lemma bq_fIsEmpty (hM : TSBase false M) {k : ℕ} (iα ie : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (he : TLe (TTau (xs ie)) (xs iα)) :
    (boundQuant false iα (fIsEmpty ie)).Realize Empty.elim xs ↔
      (∀ z : M, ¬ TMem z (xs ie)) := by
  rw [fIsEmpty, bq_false_all]
  refine ⟨fun h z hz => h z (Or.inl (ts_lt_of_lt_of_le hM ⟨z, rfl⟩ ⟨xs ie, rfl⟩ hα
    (ts_tau_mem hM hz) he)) (by simpa [boundQuant, realize_fMem, realize_bv] using hz),
    fun h z _ hz => h z (by simpa [boundQuant, realize_fMem, realize_bv] using hz)⟩

lemma bq_fIsSetSucc (hM : TSBase false M) {k : ℕ} (iα is_ ix : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (hs : TLe (TTau (xs is_)) (xs iα)) (hx : TLe (TTau (xs ix)) (xs iα)) :
    (boundQuant false iα (fIsSetSucc is_ ix)).Realize Empty.elim xs ↔
      TIsSetSucc (xs is_) (xs ix) := by
  simp only [fIsSetSucc, TIsSetSucc, bq_false_all, bq_false_iff, bq_false_sup]
  constructor
  · intro h z
    constructor
    · intro hz
      have hle : TLe (TTau z) (xs iα) := Or.inl
        (ts_lt_of_lt_of_le hM ⟨z, rfl⟩ ⟨xs is_, rfl⟩ hα (ts_tau_mem hM hz) hs)
      simpa [boundQuant, realize_fMem, vEq, realize_bv] using (h z hle).mp
        (by simpa [boundQuant, realize_fMem, realize_bv] using hz)
    · intro hz
      have hle : TLe (TTau z) (xs iα) := by
        rcases hz with hz | rfl
        · exact Or.inl (ts_lt_of_lt_of_le hM ⟨z, rfl⟩ ⟨xs ix, rfl⟩ hα (ts_tau_mem hM hz) hx)
        · exact hx
      simpa [boundQuant, realize_fMem, realize_bv] using (h z hle).mpr
        (by simpa [boundQuant, realize_fMem, vEq, realize_bv] using hz)
  · intro h z _
    simpa [boundQuant, realize_fMem, vEq, realize_bv] using h z

lemma bq_tsIsFinOrd (hM : TSBase false M) {k : ℕ} (iα in_ : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (hn : TLe (TTau (xs in_)) (xs iα)) :
    (boundQuant false iα (tsIsFinOrd in_)).Realize Empty.elim xs ↔ TIsVNat (xs in_) := by
  have hle_mem : ∀ {a b : M}, TLe (TTau a) (xs iα) → TMem b a → TLe (TTau b) (xs iα) :=
    fun ha hba => Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ ⟨_, rfl⟩ hα (ts_tau_mem hM hba) ha)
  have htr : ∀ {m : ℕ} (jα jx : Fin m) (ys : Fin m → M),
      ys jα = xs iα → TLe (TTau (ys jx)) (xs iα) →
      ((boundQuant false jα
        (BoundedFormula.all ((fMem (bv (Fin.last m)) (bv (Fin.castSucc jx))).imp
          (BoundedFormula.all
            ((fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.last m)))).imp
              (fMem (bv (Fin.last (m + 1))) (bv (Fin.castSucc (Fin.castSucc jx))))))))).Realize
        Empty.elim ys ↔
        ∀ z : M, TMem z (ys jx) → ∀ w : M, TMem w z → TMem w (ys jx)) := by
    intro m jα jx ys hjα hjx
    rw [bq_false_all]; simp only [bq_false_imp, bq_fMem, bq_false_all, realize_bv,
      Fin.snoc_last, Fin.snoc_castSucc, hjα]
    exact ⟨fun h z hz w hw => h z (hle_mem hjx hz) hz w (hle_mem (hle_mem hjx hz) hw) hw,
      fun h z _ hz w _ hw => h z hz w hw⟩
  have hzs : ∀ {m : ℕ} (jα jx : Fin m) (ys : Fin m → M),
      ys jα = xs iα → TLe (TTau (ys jx)) (xs iα) →
      ((boundQuant false jα (fIsEmpty jx ⊔ BoundedFormula.ex
        (fIsSetSucc (Fin.castSucc jx) (Fin.last m)))).Realize Empty.elim ys ↔
        ((∀ z : M, ¬ TMem z (ys jx)) ∨ ∃ u : M, TIsSetSucc (ys jx) u)) := by
    intro m jα jx ys hjα hjx
    rw [bq_false_sup, bq_fIsEmpty hM jα jx ys (hjα ▸ hα) (hjα ▸ hjx), bq_false_ex]
    refine or_congr_right ⟨fun ⟨u, hu, hs⟩ => ⟨u, ?_⟩, fun ⟨u, hs⟩ => ?_⟩
    · simpa using (bq_fIsSetSucc hM (Fin.castSucc jα) (Fin.castSucc jx) (Fin.last m)
        (Fin.snoc ys u) (by simpa [hjα] using hα) (by simpa [hjα] using hjx)
        (by simpa using hu)).mp hs
    · have hu : TLe (TTau u) (ys jα) := hjα ▸ hle_mem hjx ((hs u).mpr (Or.inr rfl))
      exact ⟨u, hu, (bq_fIsSetSucc hM (Fin.castSucc jα) (Fin.castSucc jx) (Fin.last m)
        (Fin.snoc ys u) (by simpa [hjα] using hα) (by simpa [hjα] using hjx)
        (by simpa using hu)).mpr (by simpa using hs)⟩
  unfold tsIsFinOrd TIsVNat
  simp only [bq_false_inf]
  refine and_congr (htr iα in_ xs rfl hn) (and_congr ?_ (and_congr (hzs iα in_ xs rfl hn) ?_))
  · rw [bq_false_all]
    exact ⟨fun h z hz => by
        simpa using (htr _ _ _ (by simp) (by simpa using hle_mem hn hz)).mp
          (h z (hle_mem hn hz) (by simpa [realize_bv] using hz)),
      fun h z _ hz => by
        have hz' : TMem z (xs in_) := by simpa [realize_bv] using hz
        exact (htr _ _ _ (by simp) (by simpa using hle_mem hn hz')).mpr (by simpa using h z hz')⟩
  · rw [bq_false_all]
    exact ⟨fun h z hz => by
        simpa using (hzs _ _ _ (by simp) (by simpa using hle_mem hn hz)).mp
          (h z (hle_mem hn hz) (by simpa [realize_bv] using hz)),
      fun h z _ hz => by
        have hz' : TMem z (xs in_) := by simpa [realize_bv] using hz
        exact (hzs _ _ _ (by simp) (by simpa using hle_mem hn hz')).mpr (by simpa using h z hz')⟩

lemma bq_tsIsPair (hM : TSBase false M) {k : ℕ} (iα ip ia ib : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (hp : TLe (TTau (xs ip)) (xs iα))
    (ha : TLe (TTau (xs ia)) (xs iα)) (hb : TLe (TTau (xs ib)) (xs iα)) :
    (boundQuant false iα (tsIsPair ip ia ib)).Realize Empty.elim xs ↔
      TIsPair (xs ip) (xs ia) (xs ib) := by
  simp only [tsIsPair, TIsPair, bq_false_all, bq_false_iff, bq_false_sup]
  refine ⟨fun h z => ⟨fun hz => ?_, fun hz => ?_⟩, fun h z _ => by
    simpa [boundQuant, realize_fMem, vEq, realize_bv] using h z⟩
  · have hle : TLe (TTau z) (xs iα) :=
      Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ ⟨_, rfl⟩ hα (ts_tau_mem hM hz) hp)
    simpa [boundQuant, realize_fMem, vEq, realize_bv] using (h z hle).mp
      (by simpa [boundQuant, realize_fMem, realize_bv] using hz)
  · have hle : TLe (TTau z) (xs iα) := by rcases hz with rfl | rfl; exact ha; exact hb
    simpa [boundQuant, realize_fMem, realize_bv] using (h z hle).mpr
      (by simpa [boundQuant, realize_fMem, vEq, realize_bv] using hz)

lemma bq_tsMemPair' (hM : TSBase false M) {k : ℕ} (iα ia ib ir : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (ha : TLe (TTau (xs ia)) (xs iα))
    (hb : TLe (TTau (xs ib)) (xs iα)) (hr : TLe (TTau (xs ir)) (xs iα)) :
    (boundQuant false iα (tsMemPair ia ib ir)).Realize Empty.elim xs ↔
      TMemPair (xs ia) (xs ib) (xs ir) := by
  have hsub : ∀ {x y : M}, TLe (TTau y) (xs iα) → TMem x y → TLe (TTau x) (xs iα) :=
    fun hy hx => Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ ⟨_, rfl⟩ hα (ts_tau_mem hM hx) hy)
  simp only [tsMemPair, tsIsKPair, bq_false_ex, bq_false_inf, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p, hp, ⟨s, hs, t, ht, h1, h2, h3⟩, hpr⟩
    exact ⟨p, ⟨s, t,
      by simpa using (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using hs)
        (by simpa using ha) (by simpa using ha)).mp h1,
      by simpa using (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using ht)
        (by simpa using ha) (by simpa using hb)).mp h2,
      by simpa using (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using hp)
        (by simpa using hs) (by simpa using ht)).mp h3⟩,
      by simpa [boundQuant, realize_fMem, realize_bv] using hpr⟩
  · rintro ⟨p, ⟨s, t, h1, h2, h3⟩, hpr⟩
    have hp := hsub hr hpr
    have hs := hsub hp ((h3 s).mpr (Or.inl rfl))
    have ht := hsub hp ((h3 t).mpr (Or.inr rfl))
    exact ⟨p, hp, ⟨s, hs, t, ht,
      (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using hs)
        (by simpa using ha) (by simpa using ha)).mpr (by simpa using h1),
      (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using ht)
        (by simpa using ha) (by simpa using hb)).mpr (by simpa using h2),
      (bq_tsIsPair hM _ _ _ _ _ (by simpa using hα) (by simpa using hp)
        (by simpa using hs) (by simpa using ht)).mpr (by simpa using h3)⟩,
      by simpa [boundQuant, realize_fMem, realize_bv] using hpr⟩

lemma bq_fVAdd (hM : TSBase false M) {om : M} (hom : TIsLimit om)
    {k : ℕ} (iα ia ib ic : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (hom_le : TLe om (xs iα))
    (ha : TLe (TTau (xs ia)) (xs iα)) (hb : TLe (TTau (xs ib)) (xs iα))
    (hc : TLe (TTau (xs ic)) (xs iα)) :
    (boundQuant false iα (fVAdd ia ib ic)).Realize Empty.elim xs ↔
      FAddRel (xs ia) (xs ib) (xs ic) := by
  have hnat_le : ∀ {x : M}, TNatType (TTau x) → TLe (TTau x) (xs iα) := fun hx =>
    Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ hom.1 hα (hx.2 om hom) hom_le)
  have hsub : ∀ {x y : M}, TLe (TTau y) (xs iα) → TMem x y → TLe (TTau x) (xs iα) :=
    fun hy hx => Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ ⟨_, rfl⟩ hα (ts_tau_mem hM hx) hy)
  have haddtab_bq : ∀ (f a b : M) (ys : Fin (k + 1) → M)
      (jf ja jb : Fin (k + 1)),
      ys (Fin.castSucc iα) = xs iα → ys jf = f → ys ja = a → ys jb = b →
      TIsVNat a → TIsVNat b → TLe (TTau f) (xs iα) →
      ((boundQuant false (Fin.castSucc iα) (fAddTable jf ja jb)).Realize Empty.elim ys →
        ∀ c : M, TMemPair b c f → FAddRel a b c) ∧
      (TAddTable f a b →
        (boundQuant false (Fin.castSucc iα) (fAddTable jf ja jb)).Realize Empty.elim ys) := by
    intro f a b ys jf ja jb hysα hysf hysa hysb hva hvb hf
    have hα' : TType (ys (Fin.castSucc iα)) := hysα ▸ hα
    have hf' : TLe (TTau (ys jf)) (ys (Fin.castSucc iα)) := hysf ▸ hysα ▸ hf
    have ha' : TLe (TTau (ys ja)) (ys (Fin.castSucc iα)) := hysa ▸ hysα ▸ hnat_le (tvnat_tau_nat hM hva)
    have hb' : TLe (TTau (ys jb)) (ys (Fin.castSucc iα)) := hysb ▸ hysα ▸ hnat_le (tvnat_tau_nat hM hvb)
    constructor
    · intro hbt c hbc
      unfold fAddTable at hbt
      rw [bq_false_inf, bq_false_inf] at hbt
      rcases hbt with ⟨hc1, hc2, hc3⟩
      rcases tvnat_add_total hM hva hvb with ⟨c₀, f₀, hc₀, hf₀n, hf₀, hbc₀, _, _⟩
      have hQ : IsFO (M := M) (k := 4) (fun zs =>
          ∀ m v : M, TIsVNat m → TIsVNat v → TTau m = zs 3 →
            (TMem m (zs 2) ∨ m = zs 2) → TMemPair m v (zs 0) → TMemPair m v (zs 1)) :=
        (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 4, realize_tsIsFinOrd 4⟩
          (IsFO.imp ⟨tsIsFinOrd 5, realize_tsIsFinOrd 5⟩
            (IsFO.imp (IsFO.tau_eq 4 3) (IsFO.imp (IsFO.or (IsFO.mem 4 2) (IsFO.eq 4 2))
              (IsFO.imp ⟨tsMemPair 4 5 0, realize_tsMemPair 4 5 0⟩
                ⟨tsMemPair 4 5 1, realize_tsMemPair 4 5 1⟩))))))).congr fun _ => by simp
      have hfn : ∀ m v₁ v₂ : M, TLe (TTau m) (xs iα) → TLe (TTau v₁) (xs iα) →
          TLe (TTau v₂) (xs iα) → TMemPair m v₁ f → TMemPair m v₂ f → v₁ = v₂ := by
        intro m v₁ v₂ hm hv₁ hv₂ h1 h2
        simp only [bq_false_all] at hc1
        have h' := hc1 m (by simpa [hysα] using hm) v₁ (by simpa [hysα] using hv₁) v₂ (by simpa [hysα] using hv₂)
        rw [bq_false_imp, bq_false_inf,
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa [hysα] using hm)
            (by simpa [hysα] using hv₁) (by simpa using hf'),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa [hysα] using hm)
            (by simpa [hysα] using hv₂) (by simpa using hf')] at h'
        simpa [boundQuant, vEq, realize_bv] using h' ⟨by simpa [hysf] using h1, by simpa [hysf] using h2⟩
      have hsubf := tnat_induction hM (k := 3) hQ (Fin.snoc (pair2 f₀ f) b)
        (fun z hz m v hm _ hmt _ hmv => by
          have he : ∀ w : M, ¬ TMem w m := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hmt) ▸ ts_tau_mem hM hw)
          have hva_eq : v = a := hf₀.1 m v a hmv (hf₀.2.1 m he)
          subst hva_eq
          have hmle := hnat_le (tvnat_tau_nat hM hm)
          rw [bq_false_all] at hc2
          have h' := hc2 m (by simpa [hysα] using hmle)
          rw [bq_false_imp,
            bq_fIsEmpty hM _ _ _ (by simpa using hα') (by simpa [hysα] using hmle),
            bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa [hysα] using hmle)
              (by simpa using ha') (by simpa using hf')] at h'
          simpa [hysa, hysf] using h' (by simpa using he))
        (fun γ δ hγn hγδ ih m v hm hv hmt hmb hmv => by
          rcases tvnat_exists_unique hM γ hγn with ⟨r, hr, hrt, _⟩
          rcases ts_set_succ hM r with ⟨sr, hsr, hstr⟩
          have hmr : TIsSetSucc m r := by
            have : m = sr := (tvnat_trichotomy hM hm (tvnat_succ hr hsr)).2.mpr
              (hmt.trans (ts_succ_type_unique hM (hrt ▸ hstr) hγδ).symm)
            exact this ▸ hsr
          have hrb : TMem r b := by
            rcases hmb with h | rfl
            · exact hvb.1 m h r ((hmr r).mpr (Or.inr rfl))
            · exact (hmr r).mpr (Or.inr rfl)
          rcases tvnat_add_total hM hva hr with ⟨vr, fr, hvr, _, hfr, hrvr, _, hunr⟩
          have hrv₀ : TMemPair r vr f₀ := by
            have hf₀r : TAddTable f₀ a r := ⟨hf₀.1, hf₀.2.1, fun k sk u su hkr =>
              hf₀.2.2 k sk u su (hvb.1 r hrb k hkr)⟩
            rcases fadd_succ hM ⟨hva, hr, hvr, fr, hfr, hrvr⟩ hmr
              (Classical.choose_spec (ts_set_succ hM vr)).1 with ⟨_, _, _, _, _, _⟩
            have hE : IsFO (M := M) (k := 3) (fun ws =>
                ∀ k : M, TIsVNat k → TTau k = ws 2 → (TMem k (ws 0) ∨ k = ws 0) →
                  ∃ u : M, TMemPair k u (ws 1)) :=
              (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 3, realize_tsIsFinOrd 3⟩
                (IsFO.imp (IsFO.tau_eq 3 2) (IsFO.imp (IsFO.or (IsFO.mem 3 0) (IsFO.eq 3 0))
                  (IsFO.ex ⟨tsMemPair 3 4 1, realize_tsMemPair 3 4 1⟩))))).congr fun _ => by simp
            rcases tnat_induction hM (k := 2) hE (pair2 r f₀)
              (fun z hz k _ hkt _ => ⟨a, hf₀r.2.1 k fun w hw =>
                hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM hw)⟩)
              (fun γ' δ' hγ'n hγ'δ' ih' k hk hkt hkr => by
                rcases tvnat_exists_unique hM γ' hγ'n with ⟨q, hq, hqt, _⟩
                rcases ts_set_succ hM q with ⟨sq, hsq, hstq⟩
                have hkq : TIsSetSucc k q :=
                  ((tvnat_trichotomy hM hk (tvnat_succ hq hsq)).2.mpr
                    (hkt.trans (ts_succ_type_unique hM (hqt ▸ hstq) hγ'δ').symm)) ▸ hsq
                have hqr : TMem q r := by
                  rcases hkr with h | rfl; exact hr.1 k h q ((hkq q).mpr (Or.inr rfl))
                  exact (hkq q).mpr (Or.inr rfl)
                rcases ih' q hq hqt (Or.inl hqr) with ⟨uq, hqu⟩
                rcases ts_set_succ hM uq with ⟨suq, hsuq, _⟩
                exact ⟨suq, hf₀r.2.2 q k uq suq hqr hkq hsuq hqu⟩)
              γ hγn r hr hrt (Or.inr rfl) with ⟨u, hru⟩
            exact (hunr u f₀ hf₀r hru) ▸ hru
          have hrv_f : TMemPair r vr f := ih r vr hr hvr hrt (Or.inl hrb) hrv₀
          rcases ts_set_succ hM vr with ⟨svr, hsvr, _⟩
          have hv_eq : v = svr := hf₀.1 m v svr hmv (hf₀.2.2 r m vr svr hrb hmr hsvr hrv₀)
          subst hv_eq
          have hrle := hnat_le (tvnat_tau_nat hM hr)
          have hmle := hnat_le (tvnat_tau_nat hM hm)
          have hvrle := hnat_le (tvnat_tau_nat hM hvr)
          have hsvle := hnat_le (tvnat_tau_nat hM hv)
          simp only [bq_false_all] at hc3
          have h' := hc3 r (by simpa [hysα] using hrle) m (by simpa [hysα] using hmle) vr (by simpa [hysα] using hvrle) v (by simpa [hysα] using hsvle)
          rw [bq_false_imp, bq_false_inf, bq_false_inf, bq_false_inf,
            bq_fIsSetSucc hM _ _ _ _ (by simpa using hα') (by simpa [hysα] using hmle)
              (by simpa [hysα] using hrle),
            bq_fIsSetSucc hM _ _ _ _ (by simpa using hα') (by simpa [hysα] using hsvle)
              (by simpa [hysα] using hvrle),
            bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa [hysα] using hrle)
              (by simpa [hysα] using hvrle) (by simpa using hf'),
            bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa [hysα] using hmle)
              (by simpa [hysα] using hsvle) (by simpa using hf')] at h'
          simpa [hysf] using h' ⟨by simpa [boundQuant, realize_fMem, realize_bv, hysb] using hrb,
            (by simpa using hmr), (by simpa using hsvr), by simpa [hysf] using hrv_f⟩)
      have hbc₀_f : TMemPair b c₀ f :=
        hsubf (TTau b) (tvnat_tau_nat hM hvb) b c₀ hvb hc₀ rfl (Or.inr rfl) hbc₀
      have hcle : TLe (TTau c) (xs iα) := by
        rcases hbc with ⟨p, ⟨_, t, _, h2, h3⟩, hpf⟩
        exact hsub (hsub (hsub hf hpf) ((h3 t).mpr (Or.inr rfl))) ((h2 c).mpr (Or.inr rfl))
      have hcc : c = c₀ := hfn b c c₀ (hnat_le (tvnat_tau_nat hM hvb))
        hcle (hnat_le (tvnat_tau_nat hM hc₀)) hbc hbc₀_f
      exact hcc ▸ ⟨hva, hvb, hc₀, f₀, hf₀, hbc₀⟩
    · intro htab
      unfold fAddTable
      rw [bq_false_inf, bq_false_inf]
      refine ⟨?_, ?_, ?_⟩
      · simp only [bq_false_all]
        intro m hm v₁ hv₁ v₂ hv₂
        rw [bq_false_imp, bq_false_inf,
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa using hm)
            (by simpa using hv₁) (by simpa using hf'),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa using hm)
            (by simpa using hv₂) (by simpa using hf')]
        rintro ⟨h1, h2⟩
        simpa [boundQuant, vEq, realize_bv] using
          htab.1 m v₁ v₂ (by simpa [hysf] using h1) (by simpa [hysf] using h2)
      · rw [bq_false_all]
        intro e he
        rw [bq_false_imp,
          bq_fIsEmpty hM _ _ _ (by simpa using hα') (by simpa using he),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa using he)
            (by simpa using ha') (by simpa using hf')]
        intro he'; simpa [hysa, hysf] using htab.2.1 e (by simpa using he')
      · simp only [bq_false_all]
        intro m hm sm hsm v hv sv hsv
        rw [bq_false_imp, bq_false_inf, bq_false_inf, bq_false_inf,
          bq_fIsSetSucc hM _ _ _ _ (by simpa using hα') (by simpa using hsm) (by simpa using hm),
          bq_fIsSetSucc hM _ _ _ _ (by simpa using hα') (by simpa using hsv) (by simpa using hv),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa using hm)
            (by simpa using hv) (by simpa using hf'),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα') (by simpa using hsm)
            (by simpa using hsv) (by simpa using hf')]
        rintro ⟨hmb, h1, h2, h3⟩
        simpa [hysf] using htab.2.2 m sm v sv
          (by simpa [boundQuant, realize_fMem, realize_bv, hysb] using hmb) (by simpa using h1) (by simpa using h2)
          (by simpa [hysf] using h3)
  unfold fVAdd
  rw [bq_false_inf, bq_false_inf, bq_false_inf,
    bq_tsIsFinOrd hM iα ia xs hα ha, bq_tsIsFinOrd hM iα ib xs hα hb,
    bq_tsIsFinOrd hM iα ic xs hα hc, bq_false_ex]
  constructor
  · rintro ⟨hva, hvb, _, f, hf, hbf⟩
    rw [bq_false_inf, bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
      (by simpa using hc) (by simpa using hf)] at hbf
    exact (haddtab_bq f (xs ia) (xs ib) (Fin.snoc xs f) (Fin.last k)
      (Fin.castSucc ia) (Fin.castSucc ib) (by simp) (by simp) (by simp) (by simp)
      hva hvb hf).1 hbf.1 (xs ic) (by simpa using hbf.2)
  · rintro ⟨hva, hvb, hvc, f', hf', hbc'⟩
    rcases tvnat_add_total hM hva hvb with ⟨c₀, f, _, hfn, hf, hbc, _, hun⟩
    have hcc : xs ic = c₀ := hun (xs ic) f' hf' hbc'
    have hfle : TLe (TTau f) (xs iα) := hnat_le hfn
    refine ⟨hva, hvb, hvc, f, hfle, ?_⟩
    rw [bq_false_inf, bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
      (by simpa using hc) (by simpa using hfle)]
    exact ⟨(haddtab_bq f (xs ia) (xs ib) (Fin.snoc xs f) (Fin.last k)
        (Fin.castSucc ia) (Fin.castSucc ib) (by simp) (by simp) (by simp) (by simp)
        hva hvb hfle).2 hf, by simpa [hcc] using hbc⟩

lemma bq_fVMul (hM : TSBase false M) {om : M} (hom : TIsLimit om)
    {k : ℕ} (iα ia ib ic : Fin k) (xs : Fin k → M)
    (hα : TType (xs iα)) (hom_le : TLe om (xs iα))
    (ha : TLe (TTau (xs ia)) (xs iα)) (hb : TLe (TTau (xs ib)) (xs iα))
    (hc : TLe (TTau (xs ic)) (xs iα)) :
    (boundQuant false iα (fVMul ia ib ic)).Realize Empty.elim xs ↔
      FMulRel (xs ia) (xs ib) (xs ic) := by
  have hnat_le : ∀ {x : M}, TNatType (TTau x) → TLe (TTau x) (xs iα) := fun hx =>
    Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ hom.1 hα (hx.2 om hom) hom_le)
  have hsub : ∀ {x y : M}, TLe (TTau y) (xs iα) → TMem x y → TLe (TTau x) (xs iα) :=
    fun hy hx => Or.inl (ts_lt_of_lt_of_le hM ⟨_, rfl⟩ ⟨_, rfl⟩ hα (ts_tau_mem hM hx) hy)
  unfold fVMul
  rw [bq_false_inf, bq_false_inf, bq_false_inf,
    bq_tsIsFinOrd hM iα ia xs hα ha, bq_tsIsFinOrd hM iα ib xs hα hb,
    bq_tsIsFinOrd hM iα ic xs hα hc, bq_false_ex]
  constructor
  · rintro ⟨hva, hvb, _, g, hg, hbg⟩
    rw [bq_false_inf, bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
      (by simpa using hc) (by simpa using hg)] at hbg
    rcases hbg with ⟨hgt, hbc⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hbc
    unfold fMulTable at hgt
    rw [bq_false_inf, bq_false_inf] at hgt
    rcases hgt with ⟨hc1, hc2, hc3⟩
    rcases tvnat_mul_total hM hva hvb with ⟨c₀, g₀, hc₀, _, hg₀, hbc₀, _⟩
    have hQ : IsFO (M := M) (k := 4) (fun zs =>
        ∀ m v : M, TIsVNat m → TIsVNat v → TTau m = zs 3 →
          (TMem m (zs 2) ∨ m = zs 2) → TMemPair m v (zs 0) → TMemPair m v (zs 1)) :=
      (IsFO.all (M := M) (IsFO.all (IsFO.imp ⟨tsIsFinOrd 4, realize_tsIsFinOrd 4⟩
        (IsFO.imp ⟨tsIsFinOrd 5, realize_tsIsFinOrd 5⟩
          (IsFO.imp (IsFO.tau_eq 4 3) (IsFO.imp (IsFO.or (IsFO.mem 4 2) (IsFO.eq 4 2))
            (IsFO.imp ⟨tsMemPair 4 5 0, realize_tsMemPair 4 5 0⟩
              ⟨tsMemPair 4 5 1, realize_tsMemPair 4 5 1⟩))))))).congr fun _ => by simp
    have hsubg := tnat_induction hM (k := 3) hQ (Fin.snoc (pair2 g₀ g) (xs ib))
      (fun z hz m v hm _ hmt _ hmv => by
        have he : ∀ w : M, ¬ TMem w m := fun w hw => hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hmt) ▸ ts_tau_mem hM hw)
        have hvm : v = m := hg₀.1 m v m hmv (hg₀.2.1 m he)
        rw [hvm] at hmv ⊢
        have hmle := hnat_le (tvnat_tau_nat hM hm)
        rw [bq_false_all] at hc2
        have h' := hc2 m (by simpa using hmle)
        rw [bq_false_imp,
          bq_fIsEmpty hM _ _ _ (by simpa using hα) (by simpa using hmle),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hmle)
            (by simpa using hmle) (by simpa using hg)] at h'
        simpa using h' (by simpa using he))
      (fun γ δ hγn hγδ ih m v hm hv hmt hmb hmv => by
        rcases tvnat_exists_unique hM γ hγn with ⟨r, hr, hrt, _⟩
        rcases ts_set_succ hM r with ⟨sr, hsr, hstr⟩
        have hmr : TIsSetSucc m r :=
          ((tvnat_trichotomy hM hm (tvnat_succ hr hsr)).2.mpr
            (hmt.trans (ts_succ_type_unique hM (hrt ▸ hstr) hγδ).symm)) ▸ hsr
        have hrb : TMem r (xs ib) := by
          rcases hmb with h | rfl; exact hvb.1 m h r ((hmr r).mpr (Or.inr rfl))
          exact (hmr r).mpr (Or.inr rfl)
        rcases tvnat_mul_total hM hva hr with ⟨vr, _, hvr, _, _, _, hunr⟩
        have hrv₀ : TMemPair r vr g₀ := by
          have hg₀r : FMulTable g₀ (xs ia) r := ⟨hg₀.1, hg₀.2.1, fun k sk u w hkr =>
            hg₀.2.2 k sk u w (hvb.1 r hrb k hkr)⟩
          have hE : IsFO (M := M) (k := 4) (fun ws =>
              ∀ k : M, TIsVNat k → TTau k = ws 3 → (TMem k (ws 0) ∨ k = ws 0) →
                ∃ u : M, TIsVNat u ∧ TMemPair k u (ws 1) ∧ ws 2 = ws 2) :=
            (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 4, realize_tsIsFinOrd 4⟩
              (IsFO.imp (IsFO.tau_eq 4 3) (IsFO.imp (IsFO.or (IsFO.mem 4 0) (IsFO.eq 4 0))
                (IsFO.ex (IsFO.and ⟨tsIsFinOrd 5, realize_tsIsFinOrd 5⟩
                  (IsFO.and ⟨tsMemPair 4 5 1, realize_tsMemPair 4 5 1⟩ (IsFO.eq 2 2)))))))).congr
              fun _ => by simp
          rcases tnat_induction hM (k := 3) hE (Fin.snoc (pair2 r g₀) (xs ia))
            (fun z hz k hk hkt _ => ⟨k, hk, hg₀r.2.1 k fun w hw =>
              hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hkt) ▸ ts_tau_mem hM hw), rfl⟩)
            (fun γ' δ' hγ'n hγ'δ' ih' k hk hkt hkr => by
              rcases tvnat_exists_unique hM γ' hγ'n with ⟨q, hq, hqt, _⟩
              rcases ts_set_succ hM q with ⟨sq, hsq, hstq⟩
              have hkq : TIsSetSucc k q :=
                ((tvnat_trichotomy hM hk (tvnat_succ hq hsq)).2.mpr
                  (hkt.trans (ts_succ_type_unique hM (hqt ▸ hstq) hγ'δ').symm)) ▸ hsq
              have hqr : TMem q r := by
                rcases hkr with h | rfl; exact hr.1 k h q ((hkq q).mpr (Or.inr rfl))
                exact (hkq q).mpr (Or.inr rfl)
              rcases ih' q hq hqt (Or.inl hqr) with ⟨uq, huq, hqu, _⟩
              rcases tvnat_add_total hM huq hva with ⟨wq, fq, hwq, _, hfq, hqw, _, _⟩
              exact ⟨wq, hwq, hg₀r.2.2 q k uq wq hqr hkq ⟨huq, hva, hwq, fq, hfq, hqw⟩ hqu, rfl⟩)
            γ hγn r hr hrt (Or.inr rfl) with ⟨u, _, hru, _⟩
          exact (hunr u g₀ hg₀r hru) ▸ hru
        have hrv_g : TMemPair r vr g := ih r vr hr hvr hrt (Or.inl hrb) hrv₀
        rcases tvnat_add_total hM hvr hva with ⟨wr, fr, hwr, _, hfr, hvw, _, _⟩
        have hadd : FAddRel vr (xs ia) wr := ⟨hvr, hva, hwr, fr, hfr, hvw⟩
        have hv_eq : v = wr := hg₀.1 m v wr hmv (hg₀.2.2 r m vr wr hrb hmr hadd hrv₀)
        subst hv_eq
        have hrle := hnat_le (tvnat_tau_nat hM hr)
        have hmle := hnat_le (tvnat_tau_nat hM hm)
        have hvrle := hnat_le (tvnat_tau_nat hM hvr)
        have hwle := hnat_le (tvnat_tau_nat hM hv)
        simp only [bq_false_all] at hc3
        have h' := hc3 r (by simpa using hrle) m (by simpa using hmle)
          vr (by simpa using hvrle) v (by simpa using hwle)
        rw [bq_false_imp, bq_false_inf, bq_false_inf, bq_false_inf,
          bq_fIsSetSucc hM _ _ _ _ (by simpa using hα) (by simpa using hmle) (by simpa using hrle),
          bq_fVAdd hM hom _ _ _ _ _ (by simpa using hα) (by simpa using hom_le)
            (by simpa using hvrle) (by simpa using ha) (by simpa using hwle),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hrle)
            (by simpa using hvrle) (by simpa using hg),
          bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hmle)
            (by simpa using hwle) (by simpa using hg)] at h'
        simpa using h' ⟨by simpa [boundQuant, realize_fMem, realize_bv] using hrb,
          (by simpa using hmr), by simpa using hadd, by simpa using hrv_g⟩)
    have hbc₀_g : TMemPair (xs ib) c₀ g :=
      hsubg (TTau (xs ib)) (tvnat_tau_nat hM hvb) (xs ib) c₀ hvb hc₀ rfl (Or.inr rfl) hbc₀
    simp only [bq_false_all] at hc1
    have h' := hc1 (xs ib) (by simpa using hb) (xs ic) (by simpa using hc)
      c₀ (by simpa using hnat_le (tvnat_tau_nat hM hc₀))
    rw [bq_false_imp, bq_false_inf,
      bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
        (by simpa using hc) (by simpa using hg),
      bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
        (by simpa using hnat_le (tvnat_tau_nat hM hc₀)) (by simpa using hg)] at h'
    have hcc : xs ic = c₀ := by
      simpa [boundQuant, vEq, realize_bv] using h' ⟨by simpa using hbc, by simpa using hbc₀_g⟩
    exact hcc ▸ ⟨hva, hvb, hc₀, g₀, hg₀, hbc₀⟩
  · rintro ⟨hva, hvb, hvc, g', hg', hbc'⟩
    rcases tvnat_mul_total hM hva hvb with ⟨c₀, g, _, hgn, hg, hbc, hun⟩
    have hcc : xs ic = c₀ := hun (xs ic) g' hg' hbc'
    have hgle := hnat_le hgn
    refine ⟨hva, hvb, hvc, g, hgle, ?_⟩
    rw [bq_false_inf, bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hb)
      (by simpa using hc) (by simpa using hgle)]
    refine ⟨?_, by simpa [hcc] using hbc⟩
    unfold fMulTable
    rw [bq_false_inf, bq_false_inf]
    refine ⟨?_, ?_, ?_⟩
    · simp only [bq_false_all]; intro m hm v₁ hv₁ v₂ hv₂
      rw [bq_false_imp, bq_false_inf,
        bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hm)
          (by simpa using hv₁) (by simpa using hgle),
        bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hm)
          (by simpa using hv₂) (by simpa using hgle)]
      rintro ⟨h1, h2⟩
      simpa [boundQuant, vEq, realize_bv] using hg.1 m v₁ v₂ (by simpa using h1) (by simpa using h2)
    · rw [bq_false_all]; intro e he
      rw [bq_false_imp,
        bq_fIsEmpty hM _ _ _ (by simpa using hα) (by simpa using he),
        bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using he)
          (by simpa using he) (by simpa using hgle)]
      intro he'; simpa using hg.2.1 e (by simpa using he')
    · simp only [bq_false_all]; intro m hm sm hsm v hv w hw
      rw [bq_false_imp, bq_false_inf, bq_false_inf, bq_false_inf,
        bq_fIsSetSucc hM _ _ _ _ (by simpa using hα) (by simpa using hsm) (by simpa using hm),
        bq_fVAdd hM hom _ _ _ _ _ (by simpa using hα) (by simpa using hom_le)
          (by simpa using hv) (by simpa using ha) (by simpa using hw),
        bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hm)
          (by simpa using hv) (by simpa using hgle),
        bq_tsMemPair' hM _ _ _ _ _ (by simpa using hα) (by simpa using hsm)
          (by simpa using hw) (by simpa using hgle)]
      rintro ⟨hmb, h1, h2, h3⟩
      simpa using hg.2.2 m sm v w
        (by simpa [boundQuant, realize_fMem, realize_bv] using hmb) (by simpa using h1)
        (by simpa using h2) (by simpa using h3)

/-- Existence of the set `Ω = {y : TIsVNat y}` of all finite von Neumann ordinals in
`ImpPTSTheory`, with `τ(Ω) = om` (the least limit type). -/
lemma imp_omega_set (hM : TSBase false M) :
    ∃ (om Ω : M), TIsLimit om ∧ (∀ y : M, TMem y Ω ↔ TIsVNat y) ∧ TTau Ω = om := by
  rcases ts_omega_type hM with ⟨om, hom, hom_iff, _⟩
  let φ : tsLang.BoundedFormula Empty 1 :=
    BoundedFormula.ex (fLt (fTau (bv 0)) (fTau (bv 1))) ⊓ tsIsFinOrd 0
  have hφ : ∀ y : M,
      (boundQuant false 0 (substVars Fin.succ φ)).Realize Empty.elim
        (Fin.snoc (Fin.cons om Fin.elim0) y) ↔ TIsVNat y := by
    intro y
    have hbq := bq_false_inf (M := M) (0 : Fin 2)
      (substVars Fin.succ (BoundedFormula.ex (fLt (fTau (bv 0)) (fTau (bv 1)))))
      (substVars Fin.succ (tsIsFinOrd 0)) (Fin.snoc (Fin.cons om Fin.elim0) y)
    refine hbq.trans ?_
    have hlt_iff : (boundQuant false 0
        (substVars (Fin.succ : Fin 1 → Fin 2)
          (BoundedFormula.ex (fLt (fTau (bv 0)) (fTau (bv 1)))))).Realize
        Empty.elim (Fin.snoc (Fin.cons om Fin.elim0) y) ↔ TLt (TTau y) om := by
      have hex_eq : substVars (Fin.succ : Fin 1 → Fin 2)
          (BoundedFormula.ex (fLt (fTau (bv 0)) (fTau (bv 1)))) =
          BoundedFormula.ex (fLt (fTau (bv 1)) (fTau (bv 2))) := by
        simp only [substVars_ex, substVars_fLt, relabel_fTau, relabel_bv]; rfl
      rw [hex_eq]
      rw [bq_false_ex]
      constructor
      · rintro ⟨w, hw, hlt⟩
        have hw' : TLe (TTau w) om := hw
        have hlt' : TLt (TTau y) (TTau w) := by
          simpa [boundQuant, realize_fLt, realize_fTau, realize_bv] using hlt
        exact ts_lt_of_lt_of_le hM ⟨y, rfl⟩ ⟨w, rfl⟩ hom.1 hlt' hw'
      · intro hlt
        rcases hom.2.2 (TTau y) ⟨y, rfl⟩ hlt with ⟨β, ⟨w, rfl⟩, h1, h2⟩
        exact ⟨w, Or.inl h2, by simpa [boundQuant, realize_fLt, realize_fTau, realize_bv] using h1⟩
    have hsf : substVars (Fin.succ : Fin 1 → Fin 2) (tsIsFinOrd 0) = tsIsFinOrd 1 :=
      substVars_tsIsFinOrd Fin.succ 0
    rw [hlt_iff, hsf]
    exact ⟨fun ⟨hlt, hfin⟩ => (bq_tsIsFinOrd hM (0 : Fin 2) 1
        (Fin.snoc (Fin.cons om Fin.elim0) y) hom.1 (Or.inl hlt)).mp hfin,
      fun hvy =>
        have hlt : TLt (TTau y) om := ((hom_iff (TTau y)).mp (tvnat_tau_nat hM hvy)).2
        ⟨hlt, (bq_tsIsFinOrd hM (0 : Fin 2) 1
          (Fin.snoc (Fin.cons om Fin.elim0) y) hom.1 (Or.inl hlt)).mpr hvy⟩⟩
  rcases ts_comp hM 0 φ hom.1 Fin.elim0 (fun i => Fin.elim0 i) (fun ζ hζ => by
    simp only [hφ]
    constructor
    · intro h
      by_contra hlt
      have hζom : TLt ζ om := by
        rcases ts_trichotomy hM hζ hom.1 with h1 | rfl | h2
        · exact h1
        · exact False.elim (hlt (Or.inr rfl))
        · exact False.elim (hlt (Or.inl h2))
      rcases tvnat_exists_unique hM ζ ((hom_iff ζ).mpr ⟨hζ, hζom⟩) with ⟨n, hn, hnt, _⟩
      exact ts_irrefl hM hζ (hnt ▸ h n hn)
    · intro hle y hy
      exact ts_lt_of_lt_of_le hM ⟨y, rfl⟩ hom.1 hζ
        (((hom_iff (TTau y)).mp (tvnat_tau_nat hM hy)).2) hle) with ⟨Ω, hΩ⟩
  have hmem : ∀ y : M, TMem y Ω ↔ TIsVNat y := fun y => (hΩ y).trans (hφ y)
  have hle₁ : TLe (TTau Ω) om := (ts_typing hM Ω hom.1).mp fun y hy =>
    ((hom_iff (TTau y)).mp (tvnat_tau_nat hM ((hmem y).mp hy))).2
  have hle₂ : TLe om (TTau Ω) := by
    by_contra h
    have hlt : TLt (TTau Ω) om := by
      rcases ts_trichotomy hM ⟨Ω, rfl⟩ hom.1 with h1 | heq | h2
      · exact h1
      · exact False.elim (h (Or.inr heq.symm))
      · exact False.elim (h (Or.inl h2))
    rcases tvnat_exists_unique hM (TTau Ω) ((hom_iff (TTau Ω)).mpr ⟨⟨Ω, rfl⟩, hlt⟩)
      with ⟨n, hn, hnt, _⟩
    have hlt_n : TLt (TTau n) (TTau Ω) := ts_tau_mem hM ((hmem n).mpr hn)
    rw [hnt] at hlt_n; exact ts_irrefl hM ⟨Ω, rfl⟩ hlt_n
  exact ⟨om, Ω, hom, hmem, ts_le_antisymm hM ⟨Ω, rfl⟩ hom.1 hle₁ hle₂⟩

end BoundedAbsoluteness

/-- Formulas defining the parameter-free interpretation of `Z2Theory` in `ImpPTSTheory`:
- `Num(x)`: `TIsVNat(x)` (elements `n ∈ Ω`, with `τ(n) < om`),
- `Set(X)`: `∃ Ω, (∀ y, y ∈ Ω ↔ TIsVNat y) ∧ Ω ∈ X ∧ ∀ z ∈ X, (z ∈ Ω ∨ z = Ω)`
  (codes `A ∪ {Ω}` for arbitrary subsets `A ⊆ Ω`, with `τ(X) = S(om)` and disjoint from `Num`),
- `Mem(n, X)`: `Num(n) ∧ Set(X) ∧ n ∈ X`,
- `0, S, +, ×`: standard arithmetic on `Num`, defaulting to `∅` outside `Num`. -/
def fIsOmega {k : ℕ} (iw : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.all
    ((fMem (bv (Fin.last k)) (bv (Fin.castSucc iw))).iff (tsIsFinOrd (Fin.last k)))

def fZ2SetWith {k : ℕ} (iw iX : Fin k) : tsLang.BoundedFormula Empty k :=
  fMem (bv iw) (bv iX) ⊓
    BoundedFormula.all
      ((fMem (bv (Fin.last k)) (bv (Fin.castSucc iX))).imp
        (fMem (bv (Fin.last k)) (bv (Fin.castSucc iw)) ⊔
          vEq (Fin.last k) (Fin.castSucc iw)))

def fZ2Set {k : ℕ} (iX : Fin k) : tsLang.BoundedFormula Empty k :=
  BoundedFormula.ex (fIsOmega (Fin.last k) ⊓ fZ2SetWith (Fin.last k) (Fin.castSucc iX))

def fZ2Dom {k : ℕ} (ix : Fin k) : tsLang.BoundedFormula Empty k :=
  tsIsFinOrd ix ⊔ fZ2Set ix

def fZ2Succ : tsLang.BoundedFormula Empty 2 :=
  (tsIsFinOrd 0 ⊓ fIsSetSucc 1 0) ⊔ ((tsIsFinOrd 0).not ⊓ fIsEmpty 1)

def fZ2Add : tsLang.BoundedFormula Empty 3 :=
  (tsIsFinOrd 0 ⊓ (tsIsFinOrd 1 ⊓ fVAdd 0 1 2)) ⊔
    ((tsIsFinOrd 0 ⊓ tsIsFinOrd 1).not ⊓ fIsEmpty 2)

def fZ2Mul : tsLang.BoundedFormula Empty 3 :=
  (tsIsFinOrd 0 ⊓ (tsIsFinOrd 1 ⊓ fVMul 0 1 2)) ⊔
    ((tsIsFinOrd 0 ⊓ tsIsFinOrd 1).not ⊓ fIsEmpty 2)

def z2InImpPTS : Translation z2Lang tsLang where
  dom := fZ2Dom 0
  eqRel := vEq 0 1
  rel {k} :=
    match k with
    | 1 => fun s =>
        match s with
        | Z2Sort.num => tsIsFinOrd 0
        | Z2Sort.set => fZ2Set 0
    | 2 => fun _ => tsIsFinOrd 0 ⊓ (fZ2Set 1 ⊓ fMem (bv 0) (bv 1))
    | 0 => Empty.elim
    | _ + 3 => Empty.elim
  funGraph {k} :=
    match k with
    | 0 => fun _ => fIsEmpty 0
    | 1 => fun _ => fZ2Succ
    | 2 => fun op =>
        match op with
        | ArithBin.add => fZ2Add
        | ArithBin.mul => fZ2Mul
    | _ + 3 => Empty.elim

def TZ2Set {M : Type u} [tsLang.Structure M] (Ω X : M) : Prop :=
  TMem Ω X ∧ ∀ z : M, TMem z X → (TMem z Ω ∨ z = Ω)

lemma tz2set_iff {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {Ω : M} (hΩ : ∀ y : M, TMem y Ω ↔ TIsVNat y) {k : ℕ} (iX : Fin k) (xs : Fin k → M) :
    (fZ2Set iX).Realize Empty.elim xs ↔ TZ2Set Ω (xs iX) := by
  simp only [fZ2Set, fIsOmega, fZ2SetWith, TZ2Set, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_tsIsFinOrd,
    realize_fMem, vEq, BoundedFormula.realize_bdEqual, realize_bv, Fin.snoc_last,
    Fin.snoc_castSucc]
  exact ⟨fun ⟨w, hw, h⟩ => (ts_ext hM fun y => (hw y).trans (hΩ y).symm) ▸ h,
    fun h => ⟨Ω, hΩ, h⟩⟩

lemma tz2_disjoint {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om Ω x : M} (hom : TIsLimit om) (hΩt : TTau Ω = om)
    (hn : TIsVNat x) (hs : TZ2Set Ω x) : False := by
  have h1 : TLt (TTau x) om := (tvnat_tau_nat hM hn).2 om hom
  have h2 : TLt om (TTau x) := hΩt ▸ ts_tau_mem hM hs.1
  exact ts_irrefl hM hom.1 (ts_trans hM hom.1 ⟨x, rfl⟩ hom.1 h2 h1)

lemma tz2_dom_tau_le {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som Ω : M} (hom : TIsLimit om) (hsom : TIsSucc om som)
    (hΩ : ∀ y : M, TMem y Ω ↔ TIsVNat y) (hΩt : TTau Ω = om)
    {x : M} (hx : TIsVNat x ∨ TZ2Set Ω x) : TLe (TTau x) som := by
  rcases hx with hn | hs
  · exact Or.inl (ts_trans hM ⟨x, rfl⟩ hom.1 hsom.2.1 ((tvnat_tau_nat hM hn).2 om hom) hsom.2.2.1)
  · refine (ts_typing hM x hsom.2.1).mp fun z hz => ?_
    rcases hs.2 z hz with hzΩ | rfl
    · exact ts_trans hM ⟨z, rfl⟩ hom.1 hsom.2.1
        ((tvnat_tau_nat hM ((hΩ z).mp hzΩ)).2 om hom) hsom.2.2.1
    · exact hΩt ▸ hsom.2.2.1

lemma z2Dom_of_vnat {M : Type u} [tsLang.Structure M] {x : M} (hx : TIsVNat x) :
    z2InImpPTS.dom.Realize Empty.elim (fun _ => x) :=
  BoundedFormula.realize_sup.mpr (Or.inl ((realize_tsIsFinOrd 0 (fun _ => x)).mpr hx))

noncomputable abbrev z2CarrierStruct {M : Type u} [tsLang.Structure M]
    (hM : TSBase false M) : z2Lang.Structure (z2InImpPTS.Carrier M) where
  funMap {k} :=
    match k with
    | 0 => fun _ _ =>
        ⟨Classical.choose (ts_empty hM),
          z2Dom_of_vnat (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩
    | 1 => fun _ xs =>
        @dite _ (TIsVNat (xs 0).1) (Classical.propDecidable _) (fun hv =>
            ⟨Classical.choose (ts_set_succ hM (xs 0).1),
              z2Dom_of_vnat
                (tvnat_succ hv (Classical.choose_spec (ts_set_succ hM (xs 0).1)).1)⟩
          ) (fun _ =>
            ⟨Classical.choose (ts_empty hM),
              z2Dom_of_vnat
                (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩)
    | 2 => fun op xs =>
        @dite _ (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1) (Classical.propDecidable _) (fun hv =>
            match op with
            | ArithBin.add =>
                ⟨Classical.choose (tvnat_add_total hM hv.1 hv.2),
                  z2Dom_of_vnat
                  (Classical.choose_spec (Classical.choose_spec
                      (tvnat_add_total hM hv.1 hv.2))).1⟩
            | ArithBin.mul =>
                ⟨Classical.choose (tvnat_mul_total hM hv.1 hv.2),
                  z2Dom_of_vnat
                  (Classical.choose_spec (Classical.choose_spec
                      (tvnat_mul_total hM hv.1 hv.2))).1⟩
          ) (fun _ =>
            ⟨Classical.choose (ts_empty hM),
              z2Dom_of_vnat
                (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩)
    | _ + 3 => Empty.elim
  RelMap {k} :=
    match k with
    | 1 => fun s xs => (z2InImpPTS.rel s).Realize Empty.elim (fun i => (xs i).1)
    | 2 => fun r xs => (z2InImpPTS.rel r).Realize Empty.elim (fun i => (xs i).1)
    | 0 => Empty.elim
    | _ + 3 => Empty.elim

lemma z2Carrier_funGraph {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {k : ℕ} (f : z2Lang.Functions k) (xs : Fin k → z2InImpPTS.Carrier M)
    (a : z2InImpPTS.Carrier M) :
    @Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) k f xs = a ↔
      (z2InImpPTS.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) := by
  classical
  have he₀ := (Classical.choose_spec (ts_empty hM)).1
  have hemp_iff : ∀ y : M, Classical.choose (ts_empty hM) = y ↔ (∀ z : M, ¬ TMem z y) :=
    fun y => ⟨fun h => h ▸ he₀, fun hy => ts_ext hM fun z =>
      ⟨fun h => False.elim (he₀ z h), fun h => False.elim (hy z h)⟩⟩
  match k, f with
  | 0, () =>
      change (⟨Classical.choose (ts_empty hM), _⟩ : z2InImpPTS.Carrier M) = a ↔
        (fIsEmpty (0 : Fin 1)).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      simp only [fIsEmpty, BoundedFormula.realize_all, BoundedFormula.realize_not,
        realize_fMem, realize_bv]
      exact Subtype.ext_iff.trans (hemp_iff a.1)
  | 1, () =>
      change (@dite (z2InImpPTS.Carrier M) (TIsVNat (xs 0).1) (Classical.propDecidable _)
        (fun hv => ⟨Classical.choose (ts_set_succ hM (xs 0).1),
          z2Dom_of_vnat (tvnat_succ hv (Classical.choose_spec (ts_set_succ hM (xs 0).1)).1)⟩)
        (fun _ => ⟨Classical.choose (ts_empty hM),
          z2Dom_of_vnat (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩)) = a ↔
        fZ2Succ.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      have hr : fZ2Succ.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ↔
          ((TIsVNat (xs 0).1 ∧ TIsSetSucc a.1 (xs 0).1) ∨
            (¬ TIsVNat (xs 0).1 ∧ ∀ z : M, ¬ TMem z a.1)) := by
        simp [fZ2Succ, fIsSetSucc, TIsSetSucc, fIsEmpty, realize_tsIsFinOrd,
          realize_fMem, vEq, realize_bv]
      rw [hr]
      by_cases hv : TIsVNat (xs 0).1
      on_goal 1 => refine (Iff.of_eq (congrArg (· = a) (@dif_pos _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      on_goal 2 => refine (Iff.of_eq (congrArg (· = a) (@dif_neg _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      · have hs := (Classical.choose_spec (ts_set_succ hM (xs 0).1)).1
        refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inl ⟨hv, h ▸ hs⟩, fun h => by
          rcases h with ⟨_, ha'⟩ | ⟨hnv, _⟩
          · exact ts_ext hM fun z => (hs z).trans (ha' z).symm
          · exact False.elim (hnv hv)⟩
      · refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inr ⟨hv, (hemp_iff a.1).mp h⟩, fun h => by
          rcases h with ⟨hv', _⟩ | ⟨_, ha'⟩
          · exact False.elim (hv hv')
          · exact (hemp_iff a.1).mpr ha'⟩
  | _ + 3, f => exact Empty.elim f
  | 2, ArithBin.add =>
      change (@dite (z2InImpPTS.Carrier M) (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1)
        (Classical.propDecidable _)
        (fun hv => ⟨Classical.choose (tvnat_add_total hM hv.1 hv.2),
          z2Dom_of_vnat (Classical.choose_spec (Classical.choose_spec
            (tvnat_add_total hM hv.1 hv.2))).1⟩)
        (fun _ => ⟨Classical.choose (ts_empty hM),
          z2Dom_of_vnat (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩)) = a ↔
        fZ2Add.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      have hr : fZ2Add.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ↔
          ((TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1 ∧ FAddRel (xs 0).1 (xs 1).1 a.1) ∨
            (¬ (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1) ∧ ∀ z : M, ¬ TMem z a.1)) := by
        simp only [fZ2Add, fIsEmpty, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, BoundedFormula.realize_all, realize_tsIsFinOrd,
          realize_fVAdd, realize_fMem, realize_bv, FAddRel,
          Fin.snoc_last, Fin.snoc_castSucc, snoc_2_2, snoc_1_s, snoc_0_s]
      rw [hr]
      by_cases hv : TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1
      on_goal 1 => refine (Iff.of_eq (congrArg (· = a) (@dif_pos _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      on_goal 2 => refine (Iff.of_eq (congrArg (· = a) (@dif_neg _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      · have hsp := Classical.choose_spec (Classical.choose_spec (tvnat_add_total hM hv.1 hv.2))
        have hrel : FAddRel (xs 0).1 (xs 1).1 (Classical.choose (tvnat_add_total hM hv.1 hv.2)) :=
          ⟨hv.1, hv.2, hsp.1, _, hsp.2.2.1, hsp.2.2.2.1⟩
        refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inl ⟨hv.1, hv.2, h ▸ hrel⟩, fun h => by
          rcases h with ⟨_, _, ha'⟩ | ⟨hnv, _⟩
          · exact fadd_unique hM hrel ha'
          · exact False.elim (hnv hv)⟩
      · refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inr ⟨hv, (hemp_iff a.1).mp h⟩, fun h => by
          rcases h with ⟨h0, h1, _⟩ | ⟨_, ha'⟩
          · exact False.elim (hv ⟨h0, h1⟩)
          · exact (hemp_iff a.1).mpr ha'⟩
  | 2, ArithBin.mul =>
      change (@dite (z2InImpPTS.Carrier M) (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1)
        (Classical.propDecidable _)
        (fun hv => ⟨Classical.choose (tvnat_mul_total hM hv.1 hv.2),
          z2Dom_of_vnat (Classical.choose_spec (Classical.choose_spec
            (tvnat_mul_total hM hv.1 hv.2))).1⟩)
        (fun _ => ⟨Classical.choose (ts_empty hM),
          z2Dom_of_vnat (tvnat_empty (Classical.choose_spec (ts_empty hM)).1)⟩)) = a ↔
        fZ2Mul.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
      have hr : fZ2Mul.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1) ↔
          ((TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1 ∧ FMulRel (xs 0).1 (xs 1).1 a.1) ∨
            (¬ (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1) ∧ ∀ z : M, ¬ TMem z a.1)) := by
        simp only [fZ2Mul, fIsEmpty, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, BoundedFormula.realize_all, realize_tsIsFinOrd,
          realize_fVMul, realize_fMulTable, realize_fMem, realize_bv,
          FMulRel, FMulTable, FAddRel,
          Fin.snoc_last, Fin.snoc_castSucc, snoc_3_3, snoc_2_2, snoc_1_s, snoc_0_s, snoc_1_1]
      rw [hr]
      by_cases hv : TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1
      on_goal 1 => refine (Iff.of_eq (congrArg (· = a) (@dif_pos _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      on_goal 2 => refine (Iff.of_eq (congrArg (· = a) (@dif_neg _ (Classical.propDecidable _) hv _ _ _))).trans ?_
      · have hsp := Classical.choose_spec (Classical.choose_spec (tvnat_mul_total hM hv.1 hv.2))
        have hrel : FMulRel (xs 0).1 (xs 1).1 (Classical.choose (tvnat_mul_total hM hv.1 hv.2)) :=
          ⟨hv.1, hv.2, hsp.1, _, hsp.2.2.1, hsp.2.2.2.1⟩
        refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inl ⟨hv.1, hv.2, h ▸ hrel⟩, fun h => by
          rcases h with ⟨_, _, ha'⟩ | ⟨hnv, _⟩
          · exact fmul_unique hM hrel ha'
          · exact False.elim (hnv hv)⟩
      · refine Subtype.ext_iff.trans ?_
        exact ⟨fun h => Or.inr ⟨hv, (hemp_iff a.1).mp h⟩, fun h => by
          rcases h with ⟨h0, h1, _⟩ | ⟨_, ha'⟩
          · exact False.elim (hv ⟨h0, h1⟩)
          · exact (hemp_iff a.1).mpr ha'⟩

/-- `≤ S(om)`-bounded translation of arbitrary `z2Lang`-terms and formulas (with extra parameter
`Ω` at variable `0` so all quantifiers remain strictly/weakly bounded by `S(om)`). -/
lemma bq_z2_funGraph {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som : M} (hom : TIsLimit om) (hsom : TIsSucc om som)
    {k : ℕ} (f : z2Lang.Functions k) (xs : Fin k → z2InImpPTS.Carrier M) (y : M)
    (hxs : ∀ i, TLe (TTau (xs i).1) som) (hy : TLe (TTau y) som) :
    (boundQuant false 0 (substVars Fin.succ (z2InImpPTS.funGraph f))).Realize Empty.elim
        (Fin.cons som (Fin.snoc (fun i => (xs i).1) y)) ↔
      (z2InImpPTS.funGraph f).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) y) := by
  have hom_le : TLe om som := Or.inl hsom.2.2.1
  match k, f with
  | _ + 3, f => exact Empty.elim f
  | 0, () =>
      let vs : Fin 2 → M := Fin.cons som (Fin.snoc (fun i => (xs i).1) y)
      have hs : substVars (Fin.succ : Fin 1 → Fin 2) (z2InImpPTS.funGraph (k := 0) ()) =
          fIsEmpty 1 := substVars_fIsEmpty Fin.succ 0
      rw [hs]
      exact (bq_fIsEmpty hM 0 1 vs hsom.2.1 hy).trans (by
        change (∀ z : M, ¬ TMem z y) ↔ (fIsEmpty 0).Realize Empty.elim (Fin.snoc (fun i => (xs i).1) y)
        simp [fIsEmpty, realize_fMem, realize_bv])
  | 1, () =>
      let vs : Fin 3 → M := Fin.cons som (Fin.snoc (fun i => (xs i).1) y)
      have hs : substVars (Fin.succ : Fin 2 → Fin 3) (z2InImpPTS.funGraph (k := 1) ()) =
          ((tsIsFinOrd 1 ⊓ fIsSetSucc 2 1) ⊔ ((tsIsFinOrd 1).not ⊓ fIsEmpty 2)) := by
        simp [z2InImpPTS, fZ2Succ]
      rw [hs]
      change (boundQuant false (0 : Fin 3)
        ((tsIsFinOrd 1 ⊓ fIsSetSucc 2 1) ⊔ ((tsIsFinOrd 1).not ⊓ fIsEmpty 2))).Realize
          Empty.elim vs ↔ _
      rw [bq_false_sup, bq_false_inf, bq_false_inf, bq_false_not,
        bq_tsIsFinOrd hM 0 1 vs hsom.2.1 (hxs 0),
        bq_fIsSetSucc hM 0 2 1 vs hsom.2.1 hy (hxs 0),
        bq_fIsEmpty hM 0 2 vs hsom.2.1 hy]
      change ((TIsVNat (xs 0).1 ∧ TIsSetSucc y (xs 0).1) ∨
        (¬ TIsVNat (xs 0).1 ∧ ∀ z : M, ¬ TMem z y)) ↔
        fZ2Succ.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) y)
      simp [fZ2Succ, fIsSetSucc, TIsSetSucc, fIsEmpty, realize_tsIsFinOrd,
        realize_fMem, vEq, realize_bv]
  | 2, ArithBin.add =>
      let vs : Fin 4 → M := Fin.cons som (Fin.snoc (fun i => (xs i).1) y)
      have hs : substVars (Fin.succ : Fin 3 → Fin 4) (z2InImpPTS.funGraph (k := 2) ArithBin.add) =
          ((tsIsFinOrd 1 ⊓ (tsIsFinOrd 2 ⊓ fVAdd 1 2 3)) ⊔
            ((tsIsFinOrd 1 ⊓ tsIsFinOrd 2).not ⊓ fIsEmpty 3)) := by
        simp [z2InImpPTS, fZ2Add]
      rw [hs]
      change (boundQuant false (0 : Fin 4)
        ((tsIsFinOrd 1 ⊓ (tsIsFinOrd 2 ⊓ fVAdd 1 2 3)) ⊔
          ((tsIsFinOrd 1 ⊓ tsIsFinOrd 2).not ⊓ fIsEmpty 3))).Realize Empty.elim vs ↔ _
      rw [bq_false_sup, bq_false_inf, bq_false_inf, bq_false_inf, bq_false_not, bq_false_inf,
        bq_tsIsFinOrd hM 0 1 vs hsom.2.1 (hxs 0),
        bq_tsIsFinOrd hM 0 2 vs hsom.2.1 (hxs 1),
        bq_fVAdd hM hom 0 1 2 3 vs hsom.2.1 hom_le (hxs 0) (hxs 1) hy,
        bq_fIsEmpty hM 0 3 vs hsom.2.1 hy]
      change ((TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1 ∧ FAddRel (xs 0).1 (xs 1).1 y) ∨
        (¬ (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1) ∧ ∀ z : M, ¬ TMem z y)) ↔
        fZ2Add.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) y)
      simp only [fZ2Add, fIsEmpty, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_all, realize_tsIsFinOrd,
        realize_fVAdd, realize_fMem, realize_bv, FAddRel,
        Fin.snoc_last, Fin.snoc_castSucc, snoc_2_2, snoc_1_s, snoc_0_s]
  | 2, ArithBin.mul =>
      let vs : Fin 4 → M := Fin.cons som (Fin.snoc (fun i => (xs i).1) y)
      have hs : substVars (Fin.succ : Fin 3 → Fin 4) (z2InImpPTS.funGraph (k := 2) ArithBin.mul) =
          ((tsIsFinOrd 1 ⊓ (tsIsFinOrd 2 ⊓ fVMul 1 2 3)) ⊔
            ((tsIsFinOrd 1 ⊓ tsIsFinOrd 2).not ⊓ fIsEmpty 3)) := by
        simp [z2InImpPTS, fZ2Mul]
      rw [hs]
      change (boundQuant false (0 : Fin 4)
        ((tsIsFinOrd 1 ⊓ (tsIsFinOrd 2 ⊓ fVMul 1 2 3)) ⊔
          ((tsIsFinOrd 1 ⊓ tsIsFinOrd 2).not ⊓ fIsEmpty 3))).Realize Empty.elim vs ↔ _
      rw [bq_false_sup, bq_false_inf, bq_false_inf, bq_false_inf, bq_false_not, bq_false_inf,
        bq_tsIsFinOrd hM 0 1 vs hsom.2.1 (hxs 0),
        bq_tsIsFinOrd hM 0 2 vs hsom.2.1 (hxs 1),
        bq_fVMul hM hom 0 1 2 3 vs hsom.2.1 hom_le (hxs 0) (hxs 1) hy,
        bq_fIsEmpty hM 0 3 vs hsom.2.1 hy]
      change ((TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1 ∧ FMulRel (xs 0).1 (xs 1).1 y) ∨
        (¬ (TIsVNat (xs 0).1 ∧ TIsVNat (xs 1).1) ∧ ∀ z : M, ¬ TMem z y)) ↔
        fZ2Mul.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) y)
      simp only [fZ2Mul, fIsEmpty, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_all, realize_tsIsFinOrd,
        realize_fVMul, realize_fMulTable, realize_fMem, realize_bv,
        FMulRel, FMulTable, FAddRel,
        Fin.snoc_last, Fin.snoc_castSucc, snoc_3_3, snoc_2_2, snoc_1_s, snoc_0_s, snoc_1_1]

@[local simp] lemma substVars_fZ2Set {m k : ℕ} (σ : Fin m → Fin k) (iX : Fin m) :
    substVars σ (fZ2Set iX) = fZ2Set (σ iX) := by
  simp [fZ2Set, fZ2SetWith, fIsOmega, BoundedFormula.iff]

lemma bq_fZ2SetWith {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som Ω : M} (hsom : TIsSucc om som)
    {k : ℕ} (iα iw iX : Fin k) (xs : Fin k → M)
    (hα : xs iα = som) (hw : xs iw = Ω) (hX : TLe (TTau (xs iX)) som) :
    (boundQuant false iα (fZ2SetWith iw iX)).Realize Empty.elim xs ↔ TZ2Set Ω (xs iX) := by
  unfold fZ2SetWith TZ2Set
  rw [bq_false_inf, bq_false_all]
  have h1 : (boundQuant false iα (fMem (bv iw) (bv iX))).Realize Empty.elim xs ↔
      TMem Ω (xs iX) := by simp [realize_bv, hw]
  rw [h1]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z _ => ?_⟩
  · have hle : TLe (TTau z) (xs iα) := hα ▸ Or.inl
      (ts_lt_of_lt_of_le hM ⟨z, rfl⟩ ⟨xs iX, rfl⟩ hsom.2.1 (ts_tau_mem hM hz) hX)
    have h' := h z hle
    rw [bq_false_imp, bq_false_sup] at h'
    simpa [boundQuant, realize_fMem, vEq, realize_bv, hw] using
      h' (by simpa [boundQuant, realize_fMem, realize_bv] using hz)
  · rw [bq_false_imp, bq_false_sup]
    intro hz
    simpa [boundQuant, realize_fMem, vEq, realize_bv, hw] using
      h z (by simpa [boundQuant, realize_fMem, realize_bv] using hz)

lemma bq_fZ2Set {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som Ω : M} (hom : TIsLimit om) (hsom : TIsSucc om som)
    (hΩ : ∀ y : M, TMem y Ω ↔ TIsVNat y) (hΩt : TTau Ω = om)
    {k : ℕ} (iα iX : Fin k) (xs : Fin k → M)
    (hα : xs iα = som) (hX : TLe (TTau (xs iX)) som) :
    (boundQuant false iα (fZ2Set iX)).Realize Empty.elim xs ↔ TZ2Set Ω (xs iX) := by
  unfold fZ2Set
  rw [bq_false_ex]
  have hΩ_le : TLe (TTau Ω) som := hΩt ▸ Or.inl hsom.2.2.1
  have hisom : ∀ w : M, TLe (TTau w) som →
      ((boundQuant false (Fin.castSucc iα) (fIsOmega (Fin.last k))).Realize Empty.elim
        (Fin.snoc xs w) ↔ w = Ω) := by
    intro w hw
    unfold fIsOmega
    rw [bq_false_all]
    constructor
    · intro h
      refine ts_ext hM fun z => ?_
      rw [hΩ z]
      constructor
      · intro hzw
        have hz : TLe (TTau z) som := Or.inl
          (ts_lt_of_lt_of_le hM ⟨z, rfl⟩ ⟨w, rfl⟩ hsom.2.1 (ts_tau_mem hM hzw) hw)
        have h' := h z (by simpa [hα] using hz)
        rw [bq_false_iff, bq_tsIsFinOrd hM _ _ _ (by simpa [hα] using hsom.2.1)
          (by simpa [hα] using hz)] at h'
        simpa using h'.mp (by simpa [realize_bv] using hzw)
      · intro hzv
        have hz : TLe (TTau z) som := Or.inl
          (ts_trans hM ⟨z, rfl⟩ hom.1 hsom.2.1 ((tvnat_tau_nat hM hzv).2 om hom) hsom.2.2.1)
        have h' := h z (by simpa [hα] using hz)
        rw [bq_false_iff, bq_tsIsFinOrd hM _ _ _ (by simpa [hα] using hsom.2.1)
          (by simpa [hα] using hz)] at h'
        simpa [realize_bv] using h'.mpr (by simpa using hzv)
    · rintro rfl z hz
      rw [bq_false_iff, bq_tsIsFinOrd hM _ _ _ (by simpa [hα] using hsom.2.1) (by simpa using hz)]
      simpa [realize_bv] using hΩ z
  constructor
  · rintro ⟨w, hw, h⟩
    rw [bq_false_inf, hisom w (hα ▸ hw)] at h
    simpa using (bq_fZ2SetWith hM hsom _ _ _ _ (by simpa using hα) (by simpa using h.1)
      (by simpa using hX)).mp h.2
  · intro hs
    refine ⟨Ω, hα ▸ hΩ_le, ?_⟩
    rw [bq_false_inf, hisom Ω hΩ_le]
    exact ⟨rfl, (bq_fZ2SetWith hM hsom _ _ _ _ (by simpa using hα) (by rw [snoc_last_c])
      (by simpa using hX)).mpr (by simpa using hs)⟩

/-- Any `z2Lang`-term `t` translates to a `tsLang`-formula absolute under `boundQuant false` at
`som = S(om)`. -/
lemma z2_term_bq {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som Ω : M} (hom : TIsLimit om) (hsom : TIsSucc om som)
    (hΩ : ∀ y : M, TMem y Ω ↔ TIsVNat y) (hΩt : TTau Ω = om)
    {k : ℕ} (t : z2Lang.Term (Empty ⊕ Fin k)) :
    ∃ θ : tsLang.BoundedFormula Empty (k + 1),
      ∀ (cs : Fin k → z2InImpPTS.Carrier M) (y : M), TLe (TTau y) som →
        ((boundQuant false 0 (substVars Fin.succ θ)).Realize Empty.elim
            (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) ↔
          (@Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) t).1 = y) := by
  have hdom_le : ∀ c : z2InImpPTS.Carrier M, TLe (TTau c.1) som := fun c => by
    have hd : TIsVNat c.1 ∨ TZ2Set Ω c.1 := by
      have hc : (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) := c.2
      rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
      exact hc
    exact tz2_dom_tau_le hM hom hsom hΩ hΩt hd
  induction t with
  | var v =>
      cases v with
      | inl e => exact Empty.elim e
      | inr i =>
          exact ⟨vEq (Fin.castSucc i) (Fin.last k), fun cs y _ => by
            rw [substVars_vEq, bq_vEq]; simp⟩
  | func f ts ih =>
      rename_i l
      match l, f with
      | _ + 3, f => exact Empty.elim f
      | 0, () =>
          refine ⟨fIsEmpty (Fin.last k), fun cs y hy => ?_⟩
          have he₀ := (Classical.choose_spec (ts_empty hM)).1
          rw [substVars_fIsEmpty]
          have hsuc : (Fin.succ (Fin.last k) : Fin (k + 2)) = Fin.last (k + 1) := rfl
          rw [hsuc]
          change (boundQuant false (0 : Fin (k + 2)) (fIsEmpty (Fin.last (k + 1)))).Realize
            Empty.elim (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) ↔
            Classical.choose (ts_empty hM) = y
          have hlast : (Fin.cons (α := fun _ => M) som
              (Fin.snoc (fun i => (cs i).1) y)) (Fin.last (k + 1)) = y := by simp
          rw [bq_fIsEmpty hM 0 (Fin.last (k + 1)) _ hsom.2.1 (by simpa using hy), hlast]
          exact ⟨fun hy' => ts_ext hM fun z =>
            ⟨fun h => False.elim (he₀ z h), fun h => False.elim (hy' z h)⟩, fun h => h ▸ he₀⟩
      | 1, () =>
          rcases ih 0 with ⟨θ₀, hθ₀⟩
          let σ₀ : Fin (k + 1) → Fin (k + 2) :=
            Fin.lastCases (Fin.last (k + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
          let σg : Fin 2 → Fin (k + 2) :=
            pair2 (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))
          refine ⟨BoundedFormula.ex (substVars σ₀ θ₀ ⊓ substVars σg fZ2Succ), fun cs y hy => ?_⟩
          change (boundQuant false 0 (BoundedFormula.ex _)).Realize Empty.elim _ ↔ _
          rw [bq_false_ex]
          let a₀ : z2InImpPTS.Carrier M :=
            @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 0)
          have hstep : ∀ z : M, TLe (TTau z) som →
              ((boundQuant false (0 : Fin (k + 3))
                (substVars (shiftSubst Fin.succ)
                  (substVars σ₀ θ₀ ⊓ substVars σg fZ2Succ))).Realize Empty.elim
                (Fin.snoc (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) z) ↔
                (a₀.1 = z ∧ fZ2Succ.Realize Empty.elim (pair2 a₀.1 y))) := by
            intro z hz
            let ws : Fin (k + 3) → M := Fin.snoc (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) z
            change (boundQuant false 0 (substVars (shiftSubst Fin.succ) (substVars σ₀ θ₀) ⊓
              substVars (shiftSubst Fin.succ) (substVars σg fZ2Succ))).Realize Empty.elim ws ↔ _
            rw [bq_false_inf]
            have h1 : (boundQuant false 0 (substVars (shiftSubst Fin.succ)
                (substVars σ₀ θ₀))).Realize Empty.elim ws ↔ a₀.1 = z := by
              have hss : ∀ {p q r : ℕ} (τ₁ : Fin p → Fin q) (τ₂ : Fin q → Fin r)
                  (χ : tsLang.BoundedFormula Empty p),
                  substVars τ₂ (substVars τ₁ χ) = substVars (τ₂ ∘ τ₁) χ := by
                intro p q r τ₁ τ₂ χ
                induction χ generalizing q r with
                | falsum => rfl
                | equal u₁ u₂ =>
                    simp only [substVars, Term.relabel_relabel]
                    have : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
                        Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
                      funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
                    rw [this]
                | rel R us =>
                    simp only [substVars, Term.relabel_relabel]
                    have : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
                        Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
                      funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
                    simp only [this]
                | imp c₁ c₂ ic₁ ic₂ => simp [substVars, ic₁, ic₂]
                | all c ic =>
                    simp only [substVars, ic]
                    have : shiftSubst τ₂ ∘ shiftSubst τ₁ = shiftSubst (τ₂ ∘ τ₁) := by
                      funext x; refine Fin.lastCases ?_ (fun j => ?_) x <;> simp [shiftSubst]
                    rw [this]
              let ρ : Fin (k + 2) → Fin (k + 3) :=
                Fin.cases 0 (shiftSubst Fin.succ ∘ σ₀)
              have hfeq : substVars (shiftSubst Fin.succ) (substVars σ₀ θ₀) =
                  substVars ρ (substVars Fin.succ θ₀) := by
                rw [hss, hss]; rfl
              rw [hfeq, bq_substVars 0 ρ (substVars Fin.succ θ₀) ws 0 rfl]
              have hwρ : ws ∘ ρ = Fin.cons som (Fin.snoc (fun i => (cs i).1) z) := by
                funext x; refine Fin.cases rfl (fun j => ?_) x
                refine Fin.lastCases ?_ (fun i => ?_) j
                · have hi : ρ (Fin.succ (Fin.last k)) = Fin.last (k + 2) :=
                    by simp [ρ, σ₀]
                  change ws (ρ (Fin.succ (Fin.last k))) = _; rw [hi]; simp [ws]
                · have hi : ρ (Fin.succ i.castSucc) = Fin.castSucc (Fin.succ i.castSucc) :=
                    by simp [ρ, σ₀]
                  change ws (ρ (Fin.succ i.castSucc)) = _; rw [hi]; simp [ws]
              rw [hwρ]; exact hθ₀ cs z hz
            rw [h1]
            refine and_congr_right fun haz => ?_
            subst haz
            let ρg : Fin 3 → Fin (k + 3) :=
              Fin.cases 0 (shiftSubst Fin.succ ∘ σg)
            have hgeq : substVars (shiftSubst Fin.succ) (substVars σg fZ2Succ) =
                substVars ρg (substVars Fin.succ fZ2Succ) := by
              rw [substVars_comp, substVars_comp]; rfl
            rw [hgeq, bq_substVars 0 ρg (substVars Fin.succ fZ2Succ) ws 0 rfl]
            have hwρg : ws ∘ ρg = Fin.cons som (Fin.snoc (fun _ : Fin 1 => a₀.1) y) := by
              funext x; refine Fin.cases rfl (fun j => Fin.cases ?_ (fun r => ?_) j) x
              · have hi : ρg (Fin.succ 0) = Fin.last (k + 2) :=
                  by simp [ρg, σg]
                change ws (ρg (Fin.succ 0)) = _; rw [hi]; simp [ws]
              · rw [Subsingleton.elim r 0]
                have hi : ρg (Fin.succ (Fin.succ 0)) = Fin.castSucc (Fin.last (k + 1)) :=
                  by simp [ρg, σg]
                change ws (ρg (Fin.succ (Fin.succ 0))) = _; rw [hi]; simp [ws]
            rw [hwρg]
            exact (bq_z2_funGraph hM hom hsom (k := 1) () (fun _ => a₀) y
              (fun _ => hdom_le a₀) hy).trans (by
              have : Fin.snoc (α := fun _ => M) (fun _ : Fin 1 => a₀.1) y = pair2 a₀.1 y := by
                funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun r => Fin.elim0 r) j) i
              exact Iff.of_eq (congrArg _ this))
          constructor
          · rintro ⟨z, hz, h⟩
            rcases (hstep z hz).mp h with ⟨_, hfg⟩
            have hfn : Fin.snoc (fun _ : Fin 1 => a₀.1) y = pair2 a₀.1 y := by
              funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun r => Fin.elim0 r) j) i
            have hdom_y : (fZ2Dom (0 : Fin 1)).Realize Empty.elim (fun _ => y) := by
              have hr : fZ2Succ.Realize Empty.elim (pair2 a₀.1 y) ↔
                  ((TIsVNat a₀.1 ∧ TIsSetSucc y a₀.1) ∨ (¬ TIsVNat a₀.1 ∧ ∀ w, ¬ TMem w y)) := by
                simp [fZ2Succ, fIsSetSucc, TIsSetSucc, fIsEmpty, realize_tsIsFinOrd,
                  realize_fMem, vEq, realize_bv]
              rcases hr.mp hfg with ⟨hv, hs⟩ | ⟨_, he⟩
              · exact z2Dom_of_vnat (tvnat_succ hv hs)
              · exact z2Dom_of_vnat (tvnat_empty he)
            have hres := (z2Carrier_funGraph hM (k := 1) () (fun _ => a₀) ⟨y, hdom_y⟩).mpr
              (hfn.symm ▸ hfg)
            have harg : (fun j : Fin 1 => @Term.realize z2Lang _ (z2CarrierStruct hM) _
                (Sum.elim Empty.elim cs) (ts j)) = (fun _ => a₀) :=
              funext fun j => by rw [Subsingleton.elim j 0]
            exact congrArg Subtype.val ((congrArg
              (@Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 1 ()) harg).trans hres)
          · intro h
            let res : z2InImpPTS.Carrier M :=
              @Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 1 () (fun _ => a₀)
            have harg : (fun j : Fin 1 => @Term.realize z2Lang _ (z2CarrierStruct hM) _
                (Sum.elim Empty.elim cs) (ts j)) = (fun _ => a₀) :=
              funext fun j => by rw [Subsingleton.elim j 0]
            have hry : res.1 = y := (congrArg (fun t =>
              (@Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 1 () t).1) harg.symm).trans h
            have hfg := (z2Carrier_funGraph hM (k := 1) () (fun _ => a₀) res).mp rfl
            have hfn : Fin.snoc (fun _ : Fin 1 => a₀.1) y = pair2 a₀.1 y := by
              funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun r => Fin.elim0 r) j) i
            rw [hry, hfn] at hfg
            exact ⟨a₀.1, hdom_le a₀, (hstep a₀.1 (hdom_le a₀)).mpr ⟨rfl, hfg⟩⟩
      | 2, op =>
          rcases ih 0 with ⟨θ₀, hθ₀⟩
          rcases ih 1 with ⟨θ₁, hθ₁⟩
          have hss : ∀ {p q r : ℕ} (τ₁ : Fin p → Fin q) (τ₂ : Fin q → Fin r)
              (χ : tsLang.BoundedFormula Empty p),
              substVars τ₂ (substVars τ₁ χ) = substVars (τ₂ ∘ τ₁) χ := by
            intro p q r τ₁ τ₂ χ
            induction χ generalizing q r with
            | falsum => rfl
            | equal u₁ u₂ =>
                simp only [substVars, Term.relabel_relabel]
                have : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
                    Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
                  funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
                rw [this]
            | rel R us =>
                simp only [substVars, Term.relabel_relabel]
                have : (Sum.map (id : Empty → Empty) τ₂) ∘ (Sum.map (id : Empty → Empty) τ₁) =
                    Sum.map (id : Empty → Empty) (τ₂ ∘ τ₁) := by
                  funext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
                simp only [this]
            | imp c₁ c₂ ic₁ ic₂ => simp [substVars, ic₁, ic₂]
            | all c ic =>
                simp only [substVars, ic]
                have : shiftSubst τ₂ ∘ shiftSubst τ₁ = shiftSubst (τ₂ ∘ τ₁) := by
                  funext x; refine Fin.lastCases ?_ (fun j => ?_) x <;> simp [shiftSubst]
                rw [this]
          let σ₀ : Fin (k + 1) → Fin (k + 3) :=
            Fin.lastCases (Fin.castSucc (Fin.last (k + 1)))
              (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
          let σ₁ : Fin (k + 1) → Fin (k + 3) :=
            Fin.lastCases (Fin.last (k + 2))
              (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
          let σg : Fin 3 → Fin (k + 3) :=
            Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last k)))
              (pair2 (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2)))
          let fg : tsLang.BoundedFormula Empty 3 := z2InImpPTS.funGraph (k := 2) op
          refine ⟨BoundedFormula.ex (BoundedFormula.ex
            (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓ substVars σg fg))), fun cs y hy => ?_⟩
          change (boundQuant false 0 (BoundedFormula.ex (BoundedFormula.ex _))).Realize
            Empty.elim _ ↔ _
          rw [bq_false_ex]
          simp only [bq_false_ex]
          let a₀ : z2InImpPTS.Carrier M :=
            @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 0)
          let a₁ : z2InImpPTS.Carrier M :=
            @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 1)
          let sh2 : Fin (k + 3) → Fin (k + 4) := shiftSubst (shiftSubst Fin.succ)
          have hstep : ∀ z₀ z₁ : M, TLe (TTau z₀) som → TLe (TTau z₁) som →
              ((boundQuant false (0 : Fin (k + 4))
                (substVars sh2 (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓ substVars σg fg)))).Realize
                Empty.elim
                (Fin.snoc (Fin.snoc (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) z₀) z₁) ↔
                (a₀.1 = z₀ ∧ a₁.1 = z₁ ∧
                  fg.Realize Empty.elim (Fin.snoc (pair2 a₀.1 a₁.1) y))) := by
            intro z₀ z₁ hz₀ hz₁
            let ws : Fin (k + 4) → M := Fin.snoc (Fin.snoc (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) z₀) z₁
            change (boundQuant false 0 (substVars sh2 (substVars σ₀ θ₀) ⊓
              (substVars sh2 (substVars σ₁ θ₁) ⊓ substVars sh2 (substVars σg fg)))).Realize
              Empty.elim ws ↔ _
            rw [bq_false_inf, bq_false_inf]
            let ρ₀ : Fin (k + 2) → Fin (k + 4) := Fin.cases 0 (sh2 ∘ σ₀)
            let ρ₁ : Fin (k + 2) → Fin (k + 4) := Fin.cases 0 (sh2 ∘ σ₁)
            let ρg : Fin 4 → Fin (k + 4) := Fin.cases 0 (sh2 ∘ σg)
            have e0 : substVars sh2 (substVars σ₀ θ₀) = substVars ρ₀ (substVars Fin.succ θ₀) := by
              rw [hss, hss]; rfl
            have e1 : substVars sh2 (substVars σ₁ θ₁) = substVars ρ₁ (substVars Fin.succ θ₁) := by
              rw [hss, hss]; rfl
            have eg : substVars sh2 (substVars σg fg) = substVars ρg (substVars Fin.succ fg) := by
              rw [hss, hss]; rfl
            rw [e0, bq_substVars 0 ρ₀ _ ws 0 rfl, e1, bq_substVars 0 ρ₁ _ ws 0 rfl,
              eg, bq_substVars 0 ρg _ ws 0 rfl]
            have hw0 : ws ∘ ρ₀ = Fin.cons som (Fin.snoc (fun i => (cs i).1) z₀) := by
              funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
              · have hi : ρ₀ (Fin.succ (Fin.last k)) = Fin.castSucc (Fin.last (k + 2)) := (by simp [ρ₀, sh2, σ₀]); change ws (ρ₀ (Fin.succ (Fin.last k))) = _; rw [hi]; simp [ws]
              · have hi : ρ₀ (Fin.succ i.castSucc) = Fin.castSucc (Fin.castSucc (Fin.succ i.castSucc)) := (by simp [ρ₀, sh2, σ₀]); change ws (ρ₀ (Fin.succ i.castSucc)) = _; rw [hi]; simp [ws]
            have hw1 : ws ∘ ρ₁ = Fin.cons som (Fin.snoc (fun i => (cs i).1) z₁) := by
              funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
              · have hi : ρ₁ (Fin.succ (Fin.last k)) = Fin.last (k + 3) := (by simp [ρ₁, sh2, σ₁]); change ws (ρ₁ (Fin.succ (Fin.last k))) = _; rw [hi]; simp [ws]
              · have hi : ρ₁ (Fin.succ i.castSucc) = Fin.castSucc (Fin.castSucc (Fin.succ i.castSucc)) := (by simp [ρ₁, sh2, σ₁]); change ws (ρ₁ (Fin.succ i.castSucc)) = _; rw [hi]; simp [ws]
            rw [hw0, hθ₀ cs z₀ hz₀, hw1, hθ₁ cs z₁ hz₁]
            refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
            subst h0; subst h1
            have hwg : ws ∘ ρg = Fin.cons som (Fin.snoc (pair2 a₀.1 a₁.1) y) := by
              funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun r => ?_) j) x
              · have hi : ρg (Fin.succ (Fin.last 2)) = Fin.castSucc (Fin.castSucc (Fin.last (k + 1))) := by
                  have hσ : σg (Fin.last 2) = Fin.castSucc (Fin.castSucc (Fin.last k)) := Fin.lastCases_last
                  change sh2 (σg (Fin.last 2)) = _; rw [hσ]; simp [sh2]
                change ws (ρg (Fin.succ (Fin.last 2))) = y; rw [hi]; simp [ws]
              · refine Fin.cases ?_ (fun s => ?_) r
                · have hi : ρg (Fin.succ (Fin.castSucc 0)) = Fin.castSucc (Fin.last (k + 2)) := by
                    have hσ : σg (Fin.castSucc 0) = Fin.castSucc (Fin.last (k + 1)) := Fin.lastCases_castSucc 0
                    change sh2 (σg (Fin.castSucc 0)) = _; rw [hσ]; simp [sh2]
                  change ws (ρg (Fin.succ (Fin.castSucc 0))) = a₀.1; rw [hi]; simp [ws]; rfl
                · rw [Subsingleton.elim s 0]
                  have hi : ρg (Fin.succ (Fin.castSucc (Fin.succ 0))) = Fin.last (k + 3) := by
                    have hσ : σg (Fin.castSucc 1) = Fin.last (k + 2) := Fin.lastCases_castSucc 1
                    change sh2 (σg (Fin.castSucc 1)) = _; rw [hσ]; simp [sh2]
                  change ws (ρg (Fin.succ (Fin.castSucc (Fin.succ 0)))) = a₁.1; rw [hi]; simp [ws]; rfl
            rw [hwg]
            have hpv : (fun i : Fin 2 => (pair2 a₀ a₁ i).1) = pair2 a₀.1 a₁.1 := by
              funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun r => Fin.elim0 r) j) i
            rw [← hpv]
            exact bq_z2_funGraph hM hom hsom (k := 2) op (pair2 a₀ a₁) y
              (Fin.cases (hdom_le a₀) (fun _ => hdom_le a₁)) hy
          have harg : (fun j : Fin 2 => @Term.realize z2Lang _ (z2CarrierStruct hM) _
              (Sum.elim Empty.elim cs) (ts j)) = pair2 a₀ a₁ := by funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun r => Fin.elim0 r) j) i
          constructor
          · rintro ⟨z₀, hz₀, z₁, hz₁, h⟩
            rcases (hstep z₀ z₁ hz₀ hz₁).mp h with ⟨_, _, hfg⟩
            have hdom_y : (fZ2Dom (0 : Fin 1)).Realize Empty.elim (fun _ => y) := by
              cases op
              · simp only [fg, z2InImpPTS, fZ2Add, fIsEmpty, BoundedFormula.realize_sup,
                  BoundedFormula.realize_inf, BoundedFormula.realize_not,
                  BoundedFormula.realize_all, realize_tsIsFinOrd, realize_fVAdd,
                  realize_fMem, realize_bv] at hfg
                rcases hfg with ⟨_, _, _, _, hvy, _⟩ | ⟨_, he⟩
                · exact z2Dom_of_vnat hvy
                · exact z2Dom_of_vnat (tvnat_empty he)
              · simp only [fg, z2InImpPTS, fZ2Mul, fIsEmpty, BoundedFormula.realize_sup,
                  BoundedFormula.realize_inf, BoundedFormula.realize_not,
                  BoundedFormula.realize_all, realize_tsIsFinOrd, realize_fVMul,
                  realize_fMem, realize_bv] at hfg
                rcases hfg with ⟨_, _, _, _, hvy, _⟩ | ⟨_, he⟩
                · exact z2Dom_of_vnat hvy
                · exact z2Dom_of_vnat (tvnat_empty he)
            have hpair_val : (fun i => (pair2 a₀ a₁ i).1) = pair2 a₀.1 a₁.1 := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            have hres := (z2Carrier_funGraph hM (k := 2) op (pair2 a₀ a₁) ⟨y, hdom_y⟩).mpr
              (hpair_val.symm ▸ hfg)
            exact congrArg Subtype.val ((congrArg
              (@Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 2 op) harg).trans hres)
          · intro h
            let res := @Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 2 op (pair2 a₀ a₁)
            have hry : res.1 = y := (congrArg (fun t =>
              (@Language.Structure.funMap z2Lang _ (z2CarrierStruct hM) 2 op t).1)
              harg.symm).trans h
            have hfg := (z2Carrier_funGraph hM (k := 2) op (pair2 a₀ a₁) res).mp rfl
            have hpair_val : (fun i => (pair2 a₀ a₁ i).1) = pair2 a₀.1 a₁.1 := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hry, hpair_val] at hfg
            exact ⟨a₀.1, hdom_le a₀, a₁.1, hdom_le a₁,
              (hstep a₀.1 a₁.1 (hdom_le a₀) (hdom_le a₁)).mpr ⟨rfl, rfl, hfg⟩⟩


/-- Every `z2Lang`-formula translates to a `tsLang`-formula absolute under `≤ S(om)`-bounded
quantifiers, enabling full impredicative `Π¹_∞`-comprehension at type `α = S(om)`. -/
lemma z2_formula_bq {M : Type u} [tsLang.Structure M] (hM : TSBase false M)
    {om som Ω : M} (hom : TIsLimit om) (hsom : TIsSucc om som)
    (hΩ : ∀ y : M, TMem y Ω ↔ TIsVNat y) (hΩt : TTau Ω = om) :
    ∀ {k : ℕ} (φ : z2Lang.BoundedFormula Empty k),
      ∃ φ' : tsLang.BoundedFormula Empty k,
        ∀ cs : Fin k → z2InImpPTS.Carrier M,
          (boundQuant false 0 (substVars Fin.succ φ')).Realize Empty.elim
              (Fin.cons som (fun i => (cs i).1)) ↔
            @BoundedFormula.Realize z2Lang _ (z2CarrierStruct hM) _ k φ Empty.elim cs
  | _, BoundedFormula.falsum => ⟨⊥, fun _ => Iff.rfl⟩
  | k, BoundedFormula.equal t₁ t₂ => by
      rcases z2_term_bq hM hom hsom hΩ hΩt t₁ with ⟨θ₁, hθ₁⟩
      rcases z2_term_bq hM hom hsom hΩ hΩt t₂ with ⟨θ₂, hθ₂⟩
      have hdom_le : ∀ c : z2InImpPTS.Carrier M, TLe (TTau c.1) som := fun c => by
        have hc := c.2
        change (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) at hc
        rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
        exact tz2_dom_tau_le hM hom hsom hΩ hΩt hc
      refine ⟨BoundedFormula.ex (θ₁ ⊓ θ₂), fun cs => ?_⟩
      change (boundQuant false 0 (BoundedFormula.ex _)).Realize Empty.elim _ ↔ _
      rw [bq_false_ex]
      have hcons : ∀ y : M,
          Fin.snoc (α := fun _ => M) (Fin.cons som (fun i => (cs i).1)) y =
            Fin.cons som (Fin.snoc (fun i => (cs i).1) y) := fun y => by
        funext x; refine Fin.cases rfl (fun j => Fin.lastCases (by rw [snoc_succ_last, cons_succ_c, snoc_last_c])
          (fun r => by
            have h1 : (Fin.succ r.castSucc : Fin (k + 2)) = Fin.castSucc r.succ := rfl
            rw [h1, snoc_cast_c, cons_succ_c, ← h1, cons_succ_c, snoc_cast_c]) j) x
      have hsh : ∀ χ : tsLang.BoundedFormula Empty (k + 1),
          substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1))) χ = substVars Fin.succ χ := by
        intro χ; congr 1; funext x; refine Fin.lastCases (by simp) (fun _ => by simp) x
      constructor
      · rintro ⟨y, hy, h⟩
        change (boundQuant false 0 (substVars (shiftSubst Fin.succ) θ₁ ⊓
          substVars (shiftSubst Fin.succ) θ₂)).Realize Empty.elim _ at h
        rw [bq_false_inf, hsh, hsh, hcons, hθ₁ cs y hy, hθ₂ cs y hy] at h
        exact Subtype.ext (h.1.trans h.2.symm)
      · intro h
        let r₁ := @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) t₁
        refine ⟨r₁.1, hdom_le r₁, ?_⟩
        change (boundQuant false 0 (substVars (shiftSubst Fin.succ) θ₁ ⊓
          substVars (shiftSubst Fin.succ) θ₂)).Realize Empty.elim _
        rw [bq_false_inf, hsh, hsh, hcons, hθ₁ cs r₁.1 (hdom_le r₁), hθ₂ cs r₁.1 (hdom_le r₁)]
        exact ⟨rfl, congrArg Subtype.val h.symm⟩
  | k, @BoundedFormula.rel _ _ _ 1 s ts => by
      rcases z2_term_bq hM hom hsom hΩ hΩt (ts 0) with ⟨θ₀, hθ₀⟩
      have hdom_le : ∀ c : z2InImpPTS.Carrier M, TLe (TTau c.1) som := fun c => by
        have hc := c.2
        change (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) at hc
        rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
        exact tz2_dom_tau_le hM hom hsom hΩ hΩt hc
      let sp : tsLang.BoundedFormula Empty (k + 1) :=
        match s with
        | Z2Sort.num => tsIsFinOrd (Fin.last k)
        | Z2Sort.set => fZ2Set (Fin.last k)
      refine ⟨BoundedFormula.ex (θ₀ ⊓ sp), fun cs => ?_⟩
      change (boundQuant false 0 (BoundedFormula.ex _)).Realize Empty.elim _ ↔ _
      rw [bq_false_ex]
      have hcons : ∀ y : M, Fin.snoc (α := fun _ => M) (Fin.cons som (fun i => (cs i).1)) y =
          Fin.cons som (Fin.snoc (fun i => (cs i).1) y) := fun y => by
        funext x; refine Fin.cases rfl (fun j => Fin.lastCases
          (by rw [snoc_succ_last, cons_succ_c, snoc_last_c])
          (fun r => by
            have h1 : (Fin.succ r.castSucc : Fin (k + 2)) = Fin.castSucc r.succ := rfl
            rw [h1, snoc_cast_c, cons_succ_c, ← h1, cons_succ_c, snoc_cast_c]) j) x
      have hsh : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1))) θ₀ =
          substVars Fin.succ θ₀ := by
        congr 1; funext x; refine Fin.lastCases (by simp) (fun _ => by simp) x
      have hsp : ∀ y : M, TLe (TTau y) som →
          ((boundQuant false 0 (substVars (shiftSubst Fin.succ) sp)).Realize Empty.elim
            (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) ↔
            (z2InImpPTS.rel s).Realize Empty.elim (fun _ : Fin 1 => y)) := by
        intro y hy
        have hlast : (Fin.cons (α := fun _ => M) som
            (Fin.snoc (fun i => (cs i).1) y)) (Fin.last (k + 1)) = y := by simp
        cases s
        · have heq : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1)))
              (tsIsFinOrd (Fin.last k)) = tsIsFinOrd (Fin.last (k + 1)) := by simp
          change (boundQuant false (0 : Fin (k + 2)) (substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1))) (tsIsFinOrd (Fin.last k)))).Realize Empty.elim (Fin.cons som (Fin.snoc (fun i => (cs i).1) y)) ↔ _
          rw [heq]
          rw [bq_tsIsFinOrd hM 0 (Fin.last (k + 1)) _ hsom.2.1 (by simpa using hy), hlast]
          exact (realize_tsIsFinOrd (0 : Fin 1) (fun _ => y)).symm
        · have heq : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1)))
              (fZ2Set (Fin.last k)) = fZ2Set (Fin.last (k + 1)) := by simp
          change (boundQuant false 0 (substVars _ (fZ2Set (Fin.last k)))).Realize Empty.elim _ ↔ _
          rw [heq, bq_fZ2Set hM hom hsom hΩ hΩt 0 (Fin.last (k + 1)) _ rfl (by simpa using hy), hlast]
          exact (tz2set_iff hM hΩ 0 (fun _ => y)).symm
      let r₀ := @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 0)
      constructor
      · rintro ⟨y, hy, h⟩
        change (boundQuant false 0 (_ ⊓ _)).Realize Empty.elim _ at h
        rw [bq_false_inf, hsh, hcons, hθ₀ cs y hy, hsp y hy] at h
        rw [← h.1] at h
        have hf : (fun _ : Fin 1 => r₀.1) =
            (fun j : Fin 1 => (@Term.realize z2Lang _ (z2CarrierStruct hM) _
              (Sum.elim Empty.elim cs) (ts j)).1) := by
          funext j; rw [Subsingleton.elim j 0]
        change (z2InImpPTS.rel s).Realize Empty.elim _; exact hf ▸ h.2
      · intro h
        refine ⟨r₀.1, hdom_le r₀, ?_⟩
        change (boundQuant false 0 (_ ⊓ _)).Realize Empty.elim _
        rw [bq_false_inf, hsh, hcons, hθ₀ cs r₀.1 (hdom_le r₀), hsp r₀.1 (hdom_le r₀)]
        refine ⟨rfl, ?_⟩
        have hf : (fun j : Fin 1 => (@Term.realize z2Lang _ (z2CarrierStruct hM) _
              (Sum.elim Empty.elim cs) (ts j)).1) = (fun _ : Fin 1 => r₀.1) := by
          funext j; rw [Subsingleton.elim j 0]
        change (z2InImpPTS.rel s).Realize Empty.elim _ at h; exact hf ▸ h
  | k, @BoundedFormula.rel _ _ _ 2 () ts => by
      rcases z2_term_bq hM hom hsom hΩ hΩt (ts 0) with ⟨θ₀, hθ₀⟩
      rcases z2_term_bq hM hom hsom hΩ hΩt (ts 1) with ⟨θ₁, hθ₁⟩
      have hdom_le : ∀ c : z2InImpPTS.Carrier M, TLe (TTau c.1) som := fun c => by
        have hc := c.2
        change (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) at hc
        rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
        exact tz2_dom_tau_le hM hom hsom hΩ hΩt hc
      let σ₀ : Fin (k + 1) → Fin (k + 2) :=
        Fin.lastCases (Fin.castSucc (Fin.last k)) (fun i => Fin.castSucc (Fin.castSucc i))
      let σ₁ : Fin (k + 1) → Fin (k + 2) :=
        Fin.lastCases (Fin.last (k + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
      let i0 : Fin (k + 2) := Fin.castSucc (Fin.last k)
      let i1 : Fin (k + 2) := Fin.last (k + 1)
      let mp : tsLang.BoundedFormula Empty (k + 2) :=
        tsIsFinOrd i0 ⊓ (fZ2Set i1 ⊓ fMem (bv i0) (bv i1))
      refine ⟨BoundedFormula.ex (BoundedFormula.ex
        (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓ mp))), fun cs => ?_⟩
      change (boundQuant false 0 (BoundedFormula.ex (BoundedFormula.ex _))).Realize
        Empty.elim _ ↔ _
      rw [bq_false_ex]; simp only [bq_false_ex]
      let sh2 : Fin (k + 2) → Fin (k + 3) := shiftSubst (shiftSubst Fin.succ)
      let r₀ := @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 0)
      let r₁ := @Term.realize z2Lang _ (z2CarrierStruct hM) _ (Sum.elim Empty.elim cs) (ts 1)
      have hstep : ∀ y₀ y₁ : M, TLe (TTau y₀) som → TLe (TTau y₁) som →
          ((boundQuant false (0 : Fin (k + 3))
            (substVars sh2 (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓ mp)))).Realize Empty.elim
            (Fin.snoc (Fin.snoc (Fin.cons som (fun i => (cs i).1)) y₀) y₁) ↔
            (r₀.1 = y₀ ∧ r₁.1 = y₁ ∧ TIsVNat y₀ ∧ TZ2Set Ω y₁ ∧ TMem y₀ y₁)) := by
        intro y₀ y₁ hy₀ hy₁
        let ws : Fin (k + 3) → M := Fin.snoc (Fin.snoc (Fin.cons som (fun i => (cs i).1)) y₀) y₁
        change (boundQuant false 0 (substVars sh2 (substVars σ₀ θ₀) ⊓
          (substVars sh2 (substVars σ₁ θ₁) ⊓ substVars sh2 mp))).Realize Empty.elim ws ↔ _
        rw [bq_false_inf, bq_false_inf]
        let ρ₀ : Fin (k + 2) → Fin (k + 3) := Fin.cases 0 (sh2 ∘ σ₀)
        let ρ₁ : Fin (k + 2) → Fin (k + 3) := Fin.cases 0 (sh2 ∘ σ₁)
        have e0 : substVars sh2 (substVars σ₀ θ₀) = substVars ρ₀ (substVars Fin.succ θ₀) := by
          rw [substVars_comp, substVars_comp]; rfl
        have e1 : substVars sh2 (substVars σ₁ θ₁) = substVars ρ₁ (substVars Fin.succ θ₁) := by
          rw [substVars_comp, substVars_comp]; rfl
        rw [e0, bq_substVars 0 ρ₀ _ ws 0 rfl, e1, bq_substVars 0 ρ₁ _ ws 0 rfl]
        have hw0 : ws ∘ ρ₀ = Fin.cons som (Fin.snoc (fun i => (cs i).1) y₀) := by
          funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
          · have hi : ρ₀ (Fin.succ (Fin.last k)) = Fin.castSucc (Fin.last (k + 1)) :=
              by simp [ρ₀, sh2, σ₀]
            change ws (ρ₀ (Fin.succ (Fin.last k))) = _; rw [hi]; simp [ws]
          · have hi : ρ₀ (Fin.succ i.castSucc) = Fin.castSucc (Fin.castSucc i.succ) :=
              by simp [ρ₀, sh2, σ₀]
            change ws (ρ₀ (Fin.succ i.castSucc)) = _; rw [hi]; simp [ws]
        have hw1 : ws ∘ ρ₁ = Fin.cons som (Fin.snoc (fun i => (cs i).1) y₁) := by
          funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun i => ?_) j) x
          · have hi : ρ₁ (Fin.succ (Fin.last k)) = Fin.last (k + 2) :=
              by simp [ρ₁, sh2, σ₁]
            change ws (ρ₁ (Fin.succ (Fin.last k))) = _; rw [hi]; simp [ws]
          · have hi : ρ₁ (Fin.succ i.castSucc) = Fin.castSucc (Fin.castSucc i.succ) :=
              by simp [ρ₁, sh2, σ₁]
            change ws (ρ₁ (Fin.succ i.castSucc)) = _; rw [hi]; simp [ws]
        rw [hw0, hθ₀ cs y₀ hy₀, hw1, hθ₁ cs y₁ hy₁]
        have hmp : (boundQuant false 0 (substVars sh2 mp)).Realize Empty.elim ws ↔
            (TIsVNat y₀ ∧ TZ2Set Ω y₁ ∧ TMem y₀ y₁) := by
          have hsmp : substVars sh2 mp = (tsIsFinOrd (Fin.castSucc (Fin.last (k + 1))) ⊓
              (fZ2Set (Fin.last (k + 2)) ⊓
                fMem (bv (Fin.castSucc (Fin.last (k + 1)))) (bv (Fin.last (k + 2))))) := by
            simp only [mp, substVars_inf, substVars_tsIsFinOrd, substVars_fZ2Set, substVars_fMem, relabel_bv]
            have h0 : sh2 i0 = Fin.castSucc (Fin.last (k + 1)) := Fin.ext (by simp [sh2, i0])
            have h1 : sh2 i1 = Fin.last (k + 2) := Fin.ext (by simp [sh2, i1])
            rw [h0, h1]
          rw [hsmp]
          change (boundQuant false 0 (tsIsFinOrd (Fin.castSucc (Fin.last (k + 1))) ⊓
            (fZ2Set (Fin.last (k + 2)) ⊓
              fMem (bv (Fin.castSucc (Fin.last (k + 1)))) (bv (Fin.last (k + 2)))))).Realize
            Empty.elim ws ↔ _
          rw [bq_false_inf, bq_false_inf,
            bq_tsIsFinOrd hM 0 (Fin.castSucc (Fin.last (k + 1))) ws hsom.2.1 (by simpa [ws] using hy₀),
            bq_fZ2Set hM hom hsom hΩ hΩt 0 (Fin.last (k + 2)) ws rfl (by simpa [ws] using hy₁)]
          simp [ws, realize_bv]
        rw [hmp]
      have hrel : @BoundedFormula.Realize z2Lang _ (z2CarrierStruct hM) _ k
          (BoundedFormula.rel (L := z2Lang) (l := 2) () ts) Empty.elim cs ↔
          (TIsVNat r₀.1 ∧ TZ2Set Ω r₁.1 ∧ TMem r₀.1 r₁.1) := by
        change (tsIsFinOrd 0 ⊓ (fZ2Set 1 ⊓ fMem (bv 0) (bv 1))).Realize Empty.elim _ ↔ _
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf,
          realize_tsIsFinOrd, tz2set_iff hM hΩ, realize_fMem]; rfl
      rw [hrel]
      exact ⟨fun ⟨y₀, hy₀, y₁, hy₁, h⟩ => by
          rcases (hstep y₀ y₁ hy₀ hy₁).mp h with ⟨rfl, rfl, hm⟩; exact hm,
        fun hm => ⟨r₀.1, hdom_le r₀, r₁.1, hdom_le r₁,
          (hstep r₀.1 r₁.1 (hdom_le r₀) (hdom_le r₁)).mpr ⟨rfl, rfl, hm⟩⟩⟩
  | _, @BoundedFormula.rel _ _ _ 0 r _ => Empty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => Empty.elim r
  | _, BoundedFormula.imp f₁ f₂ => by
      rcases z2_formula_bq hM hom hsom hΩ hΩt f₁ with ⟨g₁, hg₁⟩
      rcases z2_formula_bq hM hom hsom hΩ hΩt f₂ with ⟨g₂, hg₂⟩
      exact ⟨g₁.imp g₂, fun cs => imp_congr (hg₁ cs) (hg₂ cs)⟩
  | k, BoundedFormula.all f => by
      rcases z2_formula_bq hM hom hsom hΩ hΩt f with ⟨g, hg⟩
      refine ⟨BoundedFormula.all ((fZ2Dom (Fin.last k)).imp g), fun cs => ?_⟩
      change (boundQuant false 0 (BoundedFormula.all _)).Realize Empty.elim _ ↔ _
      rw [bq_false_all]
      have hsh : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1))) g =
          substVars Fin.succ g := by
        congr 1; funext x; refine Fin.lastCases (by simp) (fun _ => by simp) x
      have hdom_bq : ∀ a : M, TLe (TTau a) som →
          ((boundQuant false (0 : Fin (k + 2)) (fZ2Dom (Fin.last (k + 1)))).Realize Empty.elim
            (Fin.snoc (Fin.cons som (fun i => (cs i).1)) a) ↔
            (fZ2Dom (0 : Fin 1)).Realize Empty.elim (fun _ => a)) := by
        intro a ha
        unfold fZ2Dom
        rw [bq_false_sup,
          bq_tsIsFinOrd hM 0 (Fin.last (k + 1)) _ hsom.2.1 (by simpa using ha),
          bq_fZ2Set hM hom hsom hΩ hΩt 0 (Fin.last (k + 1)) _ rfl (by simpa using ha),
          BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ]
        simp
      constructor
      · intro h c
        have hc_dom : TIsVNat c.1 ∨ TZ2Set Ω c.1 := by
          have hc : (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) := c.2
          rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
          exact hc
        have hcle := tz2_dom_tau_le hM hom hsom hΩ hΩt hc_dom
        have h' := h c.1 hcle
        have h'2 : (boundQuant false (0 : Fin (k + 2))
            ((fZ2Dom (Fin.last (k + 1))).imp
              (substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1))) g))).Realize
            Empty.elim (Fin.snoc (Fin.cons som (fun i => (cs i).1)) c.1) := by
          have hsd : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1)))
              (fZ2Dom (Fin.last k)) = fZ2Dom (Fin.last (k + 1)) := by simp [fZ2Dom]
          rw [substVars_imp, hsd] at h'; exact h'
        rw [bq_false_imp, hdom_bq c.1 hcle, hsh] at h'2
        have hcons : Fin.snoc (α := fun _ => M) (Fin.cons som (fun i => (cs i).1)) c.1 =
            Fin.cons som (fun i => (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c i).1) := by
          funext x; refine Fin.cases rfl (fun j => Fin.lastCases
            (by
              change Fin.snoc (α := fun _ => M) _ _ (Fin.succ (Fin.last k)) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c (Fin.last k)).1
              rw [snoc_succ_last, snoc_last_c])
            (fun r => by
              have h1 : (Fin.succ r.castSucc : Fin (k + 2)) = Fin.castSucc r.succ := rfl
              change Fin.snoc (α := fun _ => M) _ _ (Fin.succ r.castSucc) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c r.castSucc).1
              rw [h1, snoc_cast_c, cons_succ_c]
              exact (congrArg Subtype.val (snoc_cast_c cs c r)).symm) j) x
        exact (hg (Fin.snoc cs c)).mp (hcons ▸ h'2 c.2)
      · intro h a ha
        have hsd : substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1)))
            (fZ2Dom (Fin.last k)) = fZ2Dom (Fin.last (k + 1)) := by simp [fZ2Dom]
        change (boundQuant false (0 : Fin (k + 2))
          (substVars (shiftSubst (Fin.succ : Fin k → Fin (k + 1)))
            ((fZ2Dom (Fin.last k)).imp g))).Realize
          Empty.elim (Fin.snoc (Fin.cons som (fun i => (cs i).1)) a)
        rw [substVars_imp, hsd, bq_false_imp, hdom_bq a ha, hsh]
        intro hda
        let c : z2InImpPTS.Carrier M := ⟨a, hda⟩
        have hcons : Fin.snoc (α := fun _ => M) (Fin.cons som (fun i => (cs i).1)) a =
            Fin.cons som (fun i => (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c i).1) := by
          funext x; refine Fin.cases rfl (fun j => Fin.lastCases
            (by
              change Fin.snoc (α := fun _ => M) _ _ (Fin.succ (Fin.last k)) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c (Fin.last k)).1
              rw [snoc_succ_last, snoc_last_c])
            (fun r => by
              have h1 : (Fin.succ r.castSucc : Fin (k + 2)) = Fin.castSucc r.succ := rfl
              change Fin.snoc (α := fun _ => M) _ _ (Fin.succ r.castSucc) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs c r.castSucc).1
              rw [h1, snoc_cast_c, cons_succ_c]
              exact (congrArg Subtype.val (snoc_cast_c cs c r)).symm) j) x
        exact hcons.symm ▸ (hg (Fin.snoc cs c)).mpr (h c)

lemma impPTS_interprets_z2 : Interprets.{u} Z2Theory ImpPTSTheory := by
  refine mk_interpretation z2InImpPTS rfl fun M _ hMi => ?_
  have hM : TSBase false M := Or.inr ⟨rfl, hMi⟩
  rcases imp_omega_set hM with ⟨om, Ω, hom, hΩ, hΩt⟩
  rcases ts_succ_type hM hom.1 with ⟨som, hsom, hsom_le⟩
  let instC := z2CarrierStruct hM
  let _ : z2Lang.Structure (z2InImpPTS.Carrier M) := instC
  let zC : z2InImpPTS.Carrier M := Language.Structure.funMap (L := z2Lang) (n := 0) () Fin.elim0
  let sC (a : z2InImpPTS.Carrier M) : z2InImpPTS.Carrier M :=
    Language.Structure.funMap (L := z2Lang) (n := 1) () (fun _ => a)
  let addC (a b : z2InImpPTS.Carrier M) : z2InImpPTS.Carrier M :=
    Language.Structure.funMap (L := z2Lang) (n := 2) ArithBin.add (pair2 a b)
  let mulC (a b : z2InImpPTS.Carrier M) : z2InImpPTS.Carrier M :=
    Language.Structure.funMap (L := z2Lang) (n := 2) ArithBin.mul (pair2 a b)
  have hrel : ∀ {k : ℕ} (R : z2Lang.Relations k) (xs : Fin k → z2InImpPTS.Carrier M),
      Language.Structure.RelMap R xs ↔
        (z2InImpPTS.rel R).Realize Empty.elim (fun i => (xs i).1) := by
    intro k R xs
    match k, R with
    | 1, _ => exact Iff.rfl
    | 2, _ => exact Iff.rfl
  refine ⟨⟨zC⟩, instC, hrel, z2Carrier_funGraph hM, ?_⟩
  have rNum : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2IsNum t).Realize v xs ↔ TIsVNat (t.realize (Sum.elim v xs)).1 := fun _ _ =>
    realize_tsIsFinOrd 0 _
  have rSet : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2IsSet t).Realize v xs ↔ TZ2Set Ω (t.realize (Sum.elim v xs)).1 := fun _ _ =>
    tz2set_iff hM hΩ 0 _
  have rMem : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t₁ t₂ : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2Mem t₁ t₂).Realize v xs ↔
        (TIsVNat (t₁.realize (Sum.elim v xs)).1 ∧ TZ2Set Ω (t₂.realize (Sum.elim v xs)).1 ∧
          TMem (t₁.realize (Sum.elim v xs)).1 (t₂.realize (Sum.elim v xs)).1) := fun t₁ t₂ xs => by
    change (tsIsFinOrd 0 ⊓ (fZ2Set 1 ⊓ fMem (bv 0) (bv 1))).Realize Empty.elim _ ↔ _
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      realize_tsIsFinOrd, tz2set_iff hM hΩ, realize_fMem]; rfl
  have rAllN : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M}
      (φ : z2Lang.BoundedFormula Empty (k + 1)) xs,
      (forAllNum φ).Realize v xs ↔ ∀ a : z2InImpPTS.Carrier M, TIsVNat a.1 →
        φ.Realize v (Fin.snoc xs a) := fun φ xs => by simp [forAllNum, rNum, realize_bv]
  have rAllS : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M}
      (φ : z2Lang.BoundedFormula Empty (k + 1)) xs,
      (forAllSet φ).Realize v xs ↔ ∀ X : z2InImpPTS.Carrier M, TZ2Set Ω X.1 →
        φ.Realize v (Fin.snoc xs X) := fun φ xs => by simp [forAllSet, rSet, realize_bv]
  have rZero : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (xs : Fin k → z2InImpPTS.Carrier M),
      (z2Zero (k := k)).realize (Sum.elim v xs) = zC := fun _ =>
    congrArg (Language.Structure.funMap (L := z2Lang) (n := 0) ()) (Subsingleton.elim _ _)
  have rSucc : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2Succ t).realize (Sum.elim v xs) = sC (t.realize (Sum.elim v xs)) := fun _ _ => rfl
  have rAdd : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t₁ t₂ : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2Add t₁ t₂).realize (Sum.elim v xs) =
        addC (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := fun t₁ t₂ xs => by
    change Language.Structure.funMap (L := z2Lang) (n := 2) ArithBin.add
      (Term.realize (Sum.elim _ xs) ∘ pair2 t₁ t₂) = _; rw [pair2_comp]
  have rMul : ∀ {k : ℕ} {v : Empty → z2InImpPTS.Carrier M} (t₁ t₂ : z2Lang.Term (Empty ⊕ Fin k)) xs,
      (z2Mul t₁ t₂).realize (Sum.elim v xs) =
        mulC (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := fun t₁ t₂ xs => by
    change Language.Structure.funMap (L := z2Lang) (n := 2) ArithBin.mul
      (Term.realize (Sum.elim _ xs) ∘ pair2 t₁ t₂) = _; rw [pair2_comp]
  have hzC : ∀ w : M, ¬ TMem w zC.1 := (Classical.choose_spec (ts_empty hM)).1
  have hzCv : TIsVNat zC.1 := tvnat_empty hzC
  have hsC : ∀ {a : z2InImpPTS.Carrier M}, TIsVNat a.1 →
      TIsSetSucc (sC a).1 a.1 ∧ TIsVNat (sC a).1 := fun {a} ha => by
    have hsp := (Classical.choose_spec (ts_set_succ hM a.1)).1
    have heq : (sC a).1 = Classical.choose (ts_set_succ hM a.1) := by
      have hfg := (z2Carrier_funGraph hM (k := 1) () (fun _ => a) (sC a)).mp rfl
      simp only [z2InImpPTS, fZ2Succ, fIsSetSucc, fIsEmpty, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
        realize_tsIsFinOrd, realize_fMem, vEq, realize_bv,
        Fin.snoc_last, Fin.snoc_castSucc, snoc_0_s] at hfg
      rcases hfg with ⟨_, hs'⟩ | ⟨hnv, _⟩
      · exact ts_ext hM fun z => (show TMem z (sC a).1 ↔ TMem z a.1 ∨ z = a.1 from hs' z).trans (hsp z).symm
      · exact False.elim (hnv ha)
    exact ⟨heq ▸ hsp, heq ▸ tvnat_succ ha hsp⟩
  have haddC : ∀ {a b : z2InImpPTS.Carrier M}, TIsVNat a.1 → TIsVNat b.1 →
      FAddRel a.1 b.1 (addC a b).1 := fun {a b} ha hb => by
    have hfg := (z2Carrier_funGraph hM (k := 2) ArithBin.add (pair2 a b) (addC a b)).mp rfl
    simp only [z2InImpPTS, fZ2Add, fIsEmpty, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_tsIsFinOrd,
      realize_fVAdd, snoc_2_2, snoc_1_s, snoc_0_s] at hfg
    rcases hfg with ⟨_, _, hr⟩ | ⟨hn, _⟩
    · exact hr
    · exact False.elim (hn ⟨ha, hb⟩)
  have hmulC : ∀ {a b : z2InImpPTS.Carrier M}, TIsVNat a.1 → TIsVNat b.1 →
      FMulRel a.1 b.1 (mulC a b).1 := fun {a b} ha hb => by
    have hfg := (z2Carrier_funGraph hM (k := 2) ArithBin.mul (pair2 a b) (mulC a b)).mp rfl
    simp only [z2InImpPTS, fZ2Mul, fIsEmpty, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_tsIsFinOrd,
      realize_fVMul, realize_fMulTable,
      snoc_3_3, snoc_2_2, snoc_1_s, snoc_0_s, snoc_1_1] at hfg
    rcases hfg with ⟨_, _, hr⟩ | ⟨hn, _⟩
    · exact hr
    · exact False.elim (hn ⟨ha, hb⟩)
  have hdomC : ∀ c : z2InImpPTS.Carrier M, TIsVNat c.1 ∨ TZ2Set Ω c.1 := fun c => by
    have hc : (tsIsFinOrd 0 ⊔ fZ2Set 0).Realize Empty.elim (fun _ => c.1) := c.2
    rw [BoundedFormula.realize_sup, realize_tsIsFinOrd, tz2set_iff hM hΩ] at hc
    exact hc
  rw [Theory.model_iff]
  intro σ hσ
  rcases hσ with hbase | ⟨m, φ, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl
    ·
      simp only [z2Sorts, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_sup, BoundedFormula.realize_not,
        BoundedFormula.realize_imp, rAllN, rNum, rSet, rMem, rZero, rSucc, rAdd, rMul,
        realize_bv]
      exact ⟨fun c => ⟨hdomC c, fun ⟨h1, h2⟩ => tz2_disjoint hM hom hΩt h1 h2⟩,
        fun _ _ h => ⟨h.1, h.2.1⟩, hzCv, fun _ ha => (hsC ha).2,
        fun _ ha _ hb => ⟨(haddC ha hb).2.2.1, (hmulC ha hb).2.2.1⟩⟩
    ·
      simp only [z2BasicArith, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        vEq, rAllN, rZero, rSucc, rAdd, rMul, realize_bv]
      refine ⟨fun a ha h => hzC a.1 (congrArg Subtype.val h ▸ ((hsC ha).1 a.1).mpr (Or.inr rfl)),
        fun a ha b hb h => Subtype.ext ?_,
        fun a ha => Subtype.ext (fadd_unique hM (haddC ha hzCv) (fadd_zero hM ha hzC)),
        fun a ha b hb => Subtype.ext (fadd_unique hM (haddC ha (hsC hb).2)
          (fadd_succ hM (haddC ha hb) (hsC hb).1 (hsC (haddC ha hb).2.2.1).1)),
        fun a ha => Subtype.ext (fmul_unique hM (hmulC ha hzCv) (fmul_zero hM ha hzC)),
        fun a ha b hb => Subtype.ext (fmul_unique hM (hmulC ha (hsC hb).2)
          (fmul_succ hM (hmulC ha hb) (hsC hb).1 (haddC (hmulC ha hb).2.2.1 ha)))⟩
      have heq : (sC a).1 = (sC b).1 := congrArg Subtype.val h
      rcases ((hsC hb).1 a.1).mp (heq ▸ ((hsC ha).1 a.1).mpr (Or.inr rfl)) with h1 | h1
      · rcases ((hsC ha).1 b.1).mp (heq.symm ▸ ((hsC hb).1 b.1).mpr (Or.inr rfl)) with h2 | h2
        · exact False.elim (ts_mem_irrefl hM a.1 (ha.1 b.1 h2 a.1 h1))
        · exact h2.symm
      · exact h1
    ·
      simp only [z2SetExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, vEq, rAllS, rAllN, rMem,
        realize_bv]
      intro X hX Y hY h
      refine Subtype.ext (ts_ext hM fun z => ?_)
      constructor
      · intro hzX
        rcases hX.2 z hzX with hzΩ | rfl
        · have hzv : TIsVNat z := (hΩ z).mp hzΩ
          let zc : z2InImpPTS.Carrier M := ⟨z, z2Dom_of_vnat hzv⟩
          exact ((h zc hzv).mp ⟨hzv, hX, hzX⟩).2.2
        · exact hY.1
      · intro hzY
        rcases hY.2 z hzY with hzΩ | rfl
        · have hzv : TIsVNat z := (hΩ z).mp hzΩ
          let zc : z2InImpPTS.Carrier M := ⟨z, z2Dom_of_vnat hzv⟩
          exact ((h zc hzv).mpr ⟨hzv, hY, hzY⟩).2.2
        · exact hX.1
    ·
      simp only [z2Induction, Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
        BoundedFormula.realize_inf, rAllS, rAllN, rMem, rZero, rSucc, realize_bv]
      rintro X hX ⟨h0, hstep⟩ a ha
      have hQ : IsFO (M := M) (k := 2) (fun xs =>
          ∀ n : M, TIsVNat n → TTau n = xs 1 → TMem n (xs 0)) :=
        (IsFO.all (M := M) (IsFO.imp ⟨tsIsFinOrd 2, realize_tsIsFinOrd 2⟩
          (IsFO.imp (IsFO.tau_eq 2 1) (IsFO.mem 2 0)))).congr fun _ => by simp
      have hall := tnat_induction hM (k := 1) hQ (fun _ => X.1)
        (fun z hz n _ hnt => by
          have : n = zC.1 := ts_ext hM fun w =>
            ⟨fun hw => False.elim (hz.2 (TTau w) ⟨w, rfl⟩ ((by simpa using hnt) ▸ ts_tau_mem hM hw)),
              fun hw => False.elim (hzC w hw)⟩
          exact this ▸ h0.2.2)
        (fun α β hαn hαβ ih n hn hnt => by
          rcases tvnat_exists_unique hM α hαn with ⟨r, hr, hrt, _⟩
          let rC : z2InImpPTS.Carrier M := ⟨r, z2Dom_of_vnat hr⟩
          have hrX : TMem r X.1 := ih r hr hrt
          have hsrX : TMem (sC rC).1 X.1 := (hstep rC hr ⟨hr, hX, hrX⟩).2.2
          rcases ts_set_succ hM r with ⟨sr, hsr, hstr⟩
          have hsr_eq : (sC rC).1 = sr := ts_ext hM fun w => ((hsC hr).1 w).trans (hsr w).symm
          have hns : n = (sC rC).1 := (tvnat_trichotomy hM hn (hsC hr).2).2.mpr
            (hnt.trans (hsr_eq ▸ ts_succ_type_unique hM (hrt ▸ hstr) hαβ).symm)
          exact hns ▸ hsrX)
      exact ⟨ha, hX, hall (TTau a.1) (tvnat_tau_nat hM ha) a.1 ha rfl⟩
  ·
    simp only [z2Comprehension, realize_closeAll, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_iff, realize_substVars,
      rAllN, rSet, rMem, realize_bv]
    intro cs
    rcases z2_formula_bq hM hom hsom hΩ hΩt φ with ⟨φ', hφ'⟩
    let σφ : Fin (m + 1) → Fin ((m + 1) + 1) := Fin.succ
    let ψ : tsLang.BoundedFormula Empty ((m + 1) + 1) :=
      vEq (Fin.last (m + 1)) 0 ⊔
        (fMem (bv (Fin.last (m + 1))) (bv 0) ⊓ substVars σφ φ')
    let ps : Fin (m + 1) → M := Fin.cons Ω (fun i => (cs i).1)
    have hps_le : ∀ i : Fin (m + 1), TLe (TTau (ps i)) som :=
      Fin.cases (hΩt ▸ Or.inl hsom.2.2.1)
        (fun i => tz2_dom_tau_le hM hom hsom hΩ hΩt (hdomC (cs i)))
    have hψ_real : ∀ y : M,
        (boundQuant false 0 (substVars Fin.succ ψ)).Realize Empty.elim
          (Fin.snoc (Fin.cons som ps) y) ↔
        (y = Ω ∨ (∃ hy : TIsVNat y,
          φ.Realize Empty.elim (Fin.snoc cs ⟨y, z2Dom_of_vnat hy⟩))) := by
      intro y
      let vs : Fin (m + 3) → M := Fin.snoc (Fin.cons som ps) y
      have hψs : substVars (Fin.succ : Fin (m + 2) → Fin (m + 3)) ψ =
          (vEq (Fin.succ (Fin.last (m + 1))) 1 ⊔
            (fMem (bv (Fin.succ (Fin.last (m + 1)))) (bv 1) ⊓
              substVars Fin.succ (substVars σφ φ'))) := by
        simp only [ψ, substVars_sup, substVars_inf, substVars_vEq, substVars_fMem, relabel_bv]; rfl
      rw [hψs]
      change (boundQuant false 0 (vEq (Fin.succ (Fin.last (m + 1))) 1 ⊔
        (fMem (bv (Fin.succ (Fin.last (m + 1)))) (bv 1) ⊓
          substVars Fin.succ (substVars σφ φ')))).Realize Empty.elim vs ↔ _
      rw [bq_false_sup, bq_false_inf]
      have heq1 : (boundQuant false 0 (vEq (Fin.succ (Fin.last (m + 1))) 1)).Realize
          Empty.elim vs ↔ y = Ω := by
        change vs (Fin.succ (Fin.last (m + 1))) = vs 1 ↔ y = Ω
        have h1 : vs (Fin.succ (Fin.last (m + 1))) = y := Fin.snoc_last _ _
        have h2 : vs 1 = Ω := by
          change Fin.snoc (α := fun _ => M) (Fin.cons som ps) y (Fin.castSucc (Fin.succ 0)) = Ω; simp [ps]
        rw [h1, h2]
      have heq2 : (boundQuant false 0 (fMem (bv (Fin.succ (Fin.last (m + 1)))) (bv 1))).Realize
          Empty.elim vs ↔ TIsVNat y := by
        rw [bq_fMem]; simp only [realize_bv]
        have h1 : vs (Fin.succ (Fin.last (m + 1))) = y := Fin.snoc_last _ _
        have h2 : vs 1 = Ω := by
          change Fin.snoc (α := fun _ => M) (Fin.cons som ps) y (Fin.castSucc (Fin.succ 0)) = Ω; simp [ps]
        rw [h1, h2, hΩ]
      rw [heq1, heq2]
      refine or_congr_right ⟨fun ⟨hy, hr⟩ => ⟨hy, ?_⟩, fun ⟨hy, hr⟩ => ⟨hy, ?_⟩⟩
      all_goals
        let yc : z2InImpPTS.Carrier M := ⟨y, z2Dom_of_vnat hy⟩
        let ρ : Fin (m + 2) → Fin (m + 3) := Fin.cases 0 (Fin.succ ∘ σφ)
        have hfeq : substVars (Fin.succ : Fin (m + 2) → Fin (m + 3)) (substVars σφ φ') =
            substVars ρ (substVars Fin.succ φ') := by
          rw [substVars_comp, substVars_comp]; rfl
        let ρ : Fin (m + 2) → Fin (m + 3) := Fin.cases 0 (Fin.succ ∘ σφ)
        have hiff' : (boundQuant false 0 (substVars Fin.succ (substVars σφ φ'))).Realize
              Empty.elim vs ↔ φ.Realize Empty.elim (Fin.snoc cs yc) := by
          rw [hfeq, bq_substVars 0 ρ (substVars Fin.succ φ') vs 0 rfl]
          have hvρ : vs ∘ ρ = Fin.cons som
              (fun i => (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs yc i).1) := by
            funext x; refine Fin.cases rfl (fun j => Fin.lastCases ?_ (fun r => ?_) j) x
            · change vs (ρ (Fin.succ (Fin.last m))) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs yc (Fin.last m)).1
              have hi : ρ (Fin.succ (Fin.last m)) = Fin.last (m + 2) := by simp [ρ, σφ]
              rw [hi]
              exact (snoc_last_c (Fin.cons som ps) y).trans
                (congrArg Subtype.val (snoc_last_c cs yc)).symm
            · change vs (ρ (Fin.succ r.castSucc)) =
                (Fin.snoc (α := fun _ => z2InImpPTS.Carrier M) cs yc r.castSucc).1
              have hi : ρ (Fin.succ r.castSucc) = Fin.castSucc (Fin.succ (Fin.succ r)) :=
                by simp [ρ, σφ]
              rw [hi]
              exact (snoc_cast_c (Fin.cons som ps) y r.succ.succ).trans
                (congrArg Subtype.val (snoc_cast_c cs yc r)).symm
          rw [hvρ]; exact hφ' (Fin.snoc cs yc)
      · exact hiff'.mp hr
      · exact hiff'.mpr hr
    rcases ts_comp hM (m + 1) ψ hsom.2.1 ps hps_le (fun ζ hζ => by
      simp only [hψ_real, ← hsom_le ζ hζ]
      refine ⟨fun h => hΩt ▸ h Ω (Or.inl rfl), fun h y hy => ?_⟩
      rcases hy with rfl | ⟨hyv, _⟩
      · exact hΩt ▸ h
      · exact ts_trans hM ⟨y, rfl⟩ hom.1 hζ ((tvnat_tau_nat hM hyv).2 om hom) h) with ⟨X, hX⟩
    have hXmem : ∀ y : M, TMem y X ↔ (y = Ω ∨ ∃ hy : TIsVNat y,
        φ.Realize Empty.elim (Fin.snoc cs ⟨y, z2Dom_of_vnat hy⟩)) :=
      fun y => (hX y).trans (hψ_real y)
    have hXset : TZ2Set Ω X := ⟨(hXmem Ω).mpr (Or.inl rfl), fun z hz => by
      rcases (hXmem z).mp hz with rfl | ⟨hzv, _⟩
      · exact Or.inr rfl
      · exact Or.inl ((hΩ z).mpr hzv)⟩
    let XC : z2InImpPTS.Carrier M :=
      ⟨X, BoundedFormula.realize_sup.mpr (Or.inr ((tz2set_iff hM hΩ 0 (fun _ => X)).mpr hXset))⟩
    refine ⟨XC, (by simpa using (show TZ2Set Ω XC.1 from hXset)), fun nc hnc => ?_⟩
    have hcomp : (Fin.snoc (Fin.snoc cs XC) nc ∘
        Fin.lastCases (Fin.last (m + 1)) (fun i : Fin m => Fin.castSucc (Fin.castSucc i))) =
        Fin.snoc cs nc := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hcomp]
    have hne : nc.1 ≠ Ω := fun heq => by
      have hlt := (tvnat_tau_nat hM hnc).2 om hom
      rw [heq, hΩt] at hlt; exact ts_irrefl hM hom.1 hlt
    constructor
    · rintro ⟨_, _, hnX⟩
      rcases (hXmem nc.1).mp (by simpa using hnX) with heq | ⟨_, hr⟩
      · exact False.elim (hne heq)
      · exact hr
    · intro hr
      exact ⟨by simpa using hnc, by simpa using hXset, by simpa using (hXmem nc.1).mpr (Or.inr ⟨hnc, hr⟩)⟩

theorem main_proof :
    Interprets.{u} PATheory PTSTheory ∧ Interprets.{u} Z2Theory ImpPTSTheory :=
  ⟨pts_interprets_pa, impPTS_interprets_z2⟩

end OMA.P_mo_424708

theorem OMA.solution : type_of% @OMA.S_mo_424708.main := OMA.P_mo_424708.main_proof
