import OMAStatements.S_mo_503481
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Implicit definition over quantifier-free logic

The first stage supplies all finite pair tests through a universal
cylinder mode. At the second stage singleton marker queries encode
the least real witnessing disagreement with a prescribed family.
The last stage diagonalizes against all earlier quantifiers on one
fixed base by testing equality with individual families.
-/

namespace OMA.S_mo_503481

open Bool renaming false → fB, true → tB
open Option renaming none → oN, some → sO
open OMA.S_mo_503481 renaming Quant → Qt
open Function renaming Injective → injF
open Sum renaming inl → sL, inr → sR, elim → sE
open Subtype renaming ext → eqS
open Iff renaming rfl → ii
open Fin renaming cast → fC

section
abbrev Row (X : Type) := X → X → Prop
abbrev Tb (X : Type) := (Fin 5 → X) → Prop
abbrev Bits := Set ℕ
abbrev Fs := Set Bits

variable {X : Type}

def Sz (U : X → Prop) (n : ℕ) : Prop :=
  Nonempty ({x // U x} ≃ Fin n)

def PT (P : ℕ → ℕ → Prop) (U V : X → Prop) : Prop :=
  ∃ n m, Sz U n ∧ Sz V m ∧ P n m

def cl (a b c : Bool) (v : Fin 5 → X) : Prop :=
  (v 2 = v 0 ↔ a = tB) ∧ (v 3 = v 0 ↔ b = tB) ∧ (v 4 = v 0 ↔ c = tB)

def sl (a b c : Bool) (R : Tb X) (x y : X) : Prop :=
  ∃ v, v 0 = x ∧ v 1 = y ∧ cl a b c v ∧ R v

def pack (A B : Row X) (U : X → Prop) (v : Fin 5 → X) : Prop :=
  cl fB fB tB v ∨
  (cl fB tB fB v ∧ A (v 0) (v 1)) ∨
  (cl fB tB tB v ∧ B (v 0) (v 1)) ∨
  (cl tB fB fB v ∧ U (v 0))

def ls := @sl X fB tB fB
def rs := @sl X fB tB tB
def ss (R : Tb X) (x : X) := sl tB fB fB R x x

def mode (R : Tb X) : Prop :=
  (∀ x y, ¬sl fB fB fB R x y) ∧ (∀ x y, sl fB fB tB R x y)

def Rn (P : ℕ → ℕ → Prop) (X : Type) (R : Tb X) : Prop :=
  Nonempty X ∧ ((∀ v, R v) ∨ (mode R ∧
    PT P (λ x ↦ ls R x x) (λ x ↦ rs R x x)))
end

def Vd {X : Type} (A B : Row X) : Prop :=
  (∃ x, Sz (A x) 0) ∧
  (∀ x, ∃ y, PT (λ n m ↦ m = n+1) (A x) (A y)) ∧
  (∀ z x y, PT (λ n m ↦ n=m) (A x) (A y) → (B z x ↔ B z y))

def code {X : Type} (A : Row X) (U : X → Prop) : Bits :=
  {n | ∃ x, Sz (A x) n ∧ U x}

def fam {X : Type} (A B : Row X) : Fs :=
  Set.range (λ z ↦ code A (B z))

lemma su {X : Type} {U : X → Prop} {n m : ℕ}
    (h : Sz U n) (k : Sz U m) : n = m := by
  have ⟨e⟩ := h
  have ⟨f⟩ := k
  simpa using Fintype.card_congr (e.symm.trans f)

section
abbrev Old (A : Qt → Prop) := ℕ → Option {q // A q}
abbrev CS := (X : Type) → Tb X → Prop
abbrev Cn := (X : Type) → (Tb X → Prop) → Prop
abbrev Ts (I : Type) := (X : Type) → Val X → (Tb X → Prop) → (I → X) → Prop

def As5 (q : Qt) {X : Type} (D : Tb X → Prop) : Prop :=
  ∃ h : q.arity = 5, ∀ R : Tb X, q.run X (λ v ↦ R (v ∘ fC h.symm)) ↔ D R

def Cyl : Cn :=
  λ X D ↦ ∀ U : X → Prop, D (λ v ↦ U (v 0)) ↔ ∀ x, U x

def AQ : Cn := λ _ _ ↦ True

variable {A : Qt → Prop} {I J X : Type} {o : Old A} {H : Cn}
  {f g : Ts I}

/-- The semantic map of a finite formula, allowing any renaming of variables. -/
def Fm (o : Old A) (H : Cn) (f : Ts I) : Prop :=
  ∀ i : I → ℕ, ∃ p : Expr, ∀ (X : Type), Nonempty X → ∀ (M : Val X)
    (Q : Qt) (D : Tb X → Prop), As5 Q D → H X D → ∀ σ : ℕ → X,
    denote M Q o p σ ↔ f X M D (σ ∘ i)

lemma Fm.eq (x y : I) : Fm o H (λ _ _ _ σ ↦ σ x = σ y) :=
  λ i ↦ ⟨.eq (i x) (i y), λ _ _ _ _ _ _ _ _ ↦ ii⟩

lemma Fm.rel (k id : ℕ) (v : Fin k → I) :
    Fm o H (λ _ M _ σ ↦ M.rel k id (σ ∘ v)) :=
  λ i ↦ ⟨.rel k id (i ∘ v), λ _ _ _ _ _ _ _ _ ↦ ii⟩

lemma Fm.neg (hf : Fm o H f) :
    Fm o H (λ X M D σ ↦ ¬f X M D σ) := λ i ↦ by
  have ⟨p, hp⟩ := hf i
  exact ⟨.neg p, λ X h M Q D hq hh σ ↦ not_congr (hp X h M Q D hq hh σ)⟩

lemma Fm.conj (hf : Fm o H f) (hg : Fm o H g) :
    Fm o H (λ X M D σ ↦ f X M D σ ∧ g X M D σ) := λ i ↦ by
  have ⟨p, hp⟩ := hf i
  have ⟨q, hq⟩ := hg i
  exact ⟨.conj p q, λ X h M Q D ha hh σ ↦
    and_congr (hp X h M Q D ha hh σ) (hq X h M Q D ha hh σ)⟩

lemma Fm.congr (hf : Fm o H f)
    (he : ∀ X, Nonempty X → ∀ M D, H X D → ∀ σ, f X M D σ ↔ g X M D σ) :
    Fm o H g := λ i ↦ by
  have ⟨p, hp⟩ := hf i
  exact ⟨p, λ X h M Q D ha hh σ ↦ (hp X h M Q D ha hh σ).trans (he X h M D hh _)⟩

lemma Fm.disj (hf : Fm o H f) (hg : Fm o H g) :
    Fm o H (λ X M D σ ↦ f X M D σ ∨ g X M D σ) :=
  (hf.neg.conj hg.neg).neg.congr (λ _ _ _ _ _ _ ↦ by rw [← not_or, not_not])

lemma Fm.imp (hf : Fm o H f) (hg : Fm o H g) :
    Fm o H (λ X M D σ ↦ f X M D σ → g X M D σ) :=
  (hf.conj hg.neg).neg.congr (λ _ _ _ _ _ _ ↦ by simp)

lemma Fm.iff (hf : Fm o H f) (hg : Fm o H g) :
    Fm o H (λ X M D σ ↦ f X M D σ ↔ g X M D σ) :=
  ((hf.imp hg).conj (hg.imp hf)).congr (λ _ _ _ _ _ _ ↦ iff_iff_implies_and_implies.symm)

lemma Fm.sub (hf : Fm o H f) (v : I → J) :
    Fm o H (λ X M D σ ↦ f X M D (σ ∘ v)) := λ i ↦ hf (i ∘ v)

lemma Fm.truth : Fm o H (I := I) (λ _ _ _ _ ↦ True) :=
  λ i ↦ ⟨.eq 0 0, λ _ _ _ _ _ _ _ _ ↦ iff_true_intro rfl⟩

lemma Fm.finAll {n : ℕ} (f : Fin n → Ts I) (hf : ∀ i, Fm o H (f i)) :
    Fm o H (I := I) (λ X M D σ ↦ ∀ i, f i X M D σ) := by
  induction n with
  | zero => exact Fm.truth.congr (λ _ _ _ _ _ _ ↦ ⟨λ _ i ↦ Fin.elim0 i, λ _ ↦ trivial⟩)
  | succ n ih =>
    exact ((hf 0).conj (ih (λ i ↦ f i.succ) (λ i ↦ hf i.succ))).congr
      (λ _ _ _ _ _ _ ↦ by rw [Fin.forall_fin_succ])

def ext5 (σ : I → X) (v : Fin 5 → X) : Fin 5 ⊕ I → X := sE v σ

lemma bind5 (v : Fin 5 → X) (σ : ℕ → X) (i : I → ℕ) :
    bindEnv v σ ∘ (sE Fin.val (λ x ↦ i x + 5) : Fin 5 ⊕ I → ℕ) =
      ext5 (σ ∘ i) v := by
  funext x
  cases x with
  | inl k => exact dif_pos k.isLt
  | inr j =>
    change bindEnv v σ (i j + 5) = σ (i j)
    rw [bindEnv, dif_neg (Nat.not_lt.2 (Nat.le_add_left _ _)), Nat.add_sub_cancel]

lemma Fm.query {f : Ts (Fin 5 ⊕ I)} (hf : Fm o H f) :
    Fm o H (I := I) (λ X M D σ ↦ D (λ v ↦ f X M D (ext5 σ v))) := λ i ↦ by
  have ⟨p, hp⟩ := hf (sE Fin.val (λ x ↦ i x + 5))
  refine ⟨.new p, ?_⟩
  intro X h M Q D ha hh σ
  have ⟨e,he⟩ := ha
  simp only [denote]
  rw [← he]
  apply iff_of_eq
  congr 1
  funext v
  apply propext
  rw [hp X h M Q D ⟨e, he⟩ hh]
  cases Q with
  | mk n r u w =>
    change n = 5 at e
    subst n
    rw [bind5]
    rfl

def HO (o : Old A) (id : ℕ) (F : CS) : Prop :=
  ∃ q, o id = sO q ∧ ∀ X : Type, Nonempty X → As5 q.val (F X)

lemma Fm.oldQuery {f : Ts (Fin 5 ⊕ I)} {id : ℕ} {F : CS}
    (hf : Fm o H f) (ho : HO o id F) :
    Fm o H (I := I) (λ X M D σ ↦ F X (λ v ↦ f X M D (ext5 σ v))) := λ i ↦ by
  have ⟨p, hp⟩ := hf (sE Fin.val (λ x ↦ i x + 5))
  refine ⟨.old id p, ?_⟩
  intro X h M Q D ha hh σ
  have ⟨⟨q,hq⟩, eq, hval⟩ := ho
  have ⟨e, he⟩ := hval X h
  rw [denote, eq]
  simp only [← he]
  apply iff_of_eq
  congr 1
  funext v
  apply propext
  rw [hp X h M Q D ha hh]
  cases q with
  | mk n r u w =>
    change n = 5 at e
    subst n
    rw [bind5]
    rfl

def CA (o : Old A) (H : Cn) : Prop :=
  (∀ X D, H X D → Cyl X D) ∨ ∃ id, HO o id (λ _ R ↦ ∀ v, R v)

lemma canCyl (o : Old A) : CA o Cyl := Or.inl (λ _ _ h ↦ h)

def ext1 (σ : I → X) (x : X) : Option I → X
  | oN => x
  | sO i => σ i

lemma Fm.all {f : Ts (Option I)} (hf : Fm o H f) (hc : CA o H) :
    Fm o H (I := I) (λ X M D σ ↦ ∀ x, f X M D (ext1 σ x)) := by
  let v : Option I → Fin 5 ⊕ I := λ i ↦ match i with
    | oN => sL 0
    | sO j => sR j
  have he {X} (σ : I → X) (a : Fin 5 → X) : ext5 σ a ∘ v = ext1 σ (a 0) := by
    funext i
    cases i <;> rfl
  rcases hc with hc | ⟨id, ho⟩
  · apply ((hf.sub v).query).congr
    intro X h M D hd σ
    simp only [he]
    exact hc X D hd (λ x ↦ f X M D (ext1 σ x))
  · apply ((hf.sub v).oldQuery ho).congr
    intro X h M D hd σ
    simp only [he]
    exact ⟨λ hv x ↦ hv (λ _ ↦ x), λ hx a ↦ hx (a 0)⟩

lemma Fm.ex {f : Ts (Option I)} (hf : Fm o H f) (hc : CA o H) :
    Fm o H (I := I) (λ X M D σ ↦ ∃ x, f X M D (ext1 σ x)) :=
  (hf.neg.all hc).neg.congr (λ _ _ _ _ _ _ ↦ by simp)

lemma se (e : X ≃ X) (a b c : Bool) (R : Tb X) (x y : X) :
    sl a b c (λ v ↦ R (e ∘ v)) x y ↔ sl a b c R (e x) (e y) := by
  constructor
  · rintro ⟨v, rfl, rfl, hc, hr⟩
    exact ⟨e ∘ v, rfl, rfl, by simpa [cl] using hc, hr⟩
  · rintro ⟨v, hx, hy, hc, hr⟩
    refine ⟨e.symm ∘ v, ?_, ?_, ?_, ?_⟩
    · simp [hx]
    · simp [hy]
    · simpa [cl] using hc
    · simpa [Function.comp_def] using hr

lemma lpS (e : X ≃ X) (R : Tb X) : ls (λ v ↦ R (e ∘ v)) =
      λ x y ↦ ls R (e x) (e y) :=
    funext λ x ↦ funext λ y ↦ propext (se e _ _ _ R x y)

lemma rpS (e : X ≃ X) (R : Tb X) : rs (λ v ↦ R (e ∘ v)) =
      λ x y ↦ rs R (e x) (e y) :=
    funext λ x ↦ funext λ y ↦ propext (se e _ _ _ R x y)
end

section
variable {A : Qt → Prop} {I : Type} {o : Old A} {H : Cn}

lemma Fm.ex5 {f : Ts (Fin 5 ⊕ I)} (hf : Fm o H f) (hc : CA o H) :
    Fm o H (I := I) (λ X M D σ ↦ ∃ v, f X M D (ext5 σ v)) := by
  let g : Fin 5 ⊕ I → Option (Option (Option (Option (Option I)))) :=
    sE ![oN, sO oN, sO (sO oN), sO (sO (sO oN)),
      sO (sO (sO (sO oN)))] (λ i ↦ sO (sO (sO (sO (sO i)))))
  have e {X : Type} (σ : I → X) (a b c d e : X) :
      ext1 (ext1 (ext1 (ext1 (ext1 σ a) b) c) d) e ∘ g = ext5 σ ![e,d,c,b,a] := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => rfl
  apply ((((((hf.sub g).ex hc).ex hc).ex hc).ex hc).ex hc).congr
  intro X _ M D _ σ
  simp only [e]
  constructor
  · rintro ⟨a,b,c,d,x,h⟩
    exact ⟨_, h⟩
  · rintro ⟨v,h⟩
    refine ⟨v 4,v 3,v 2,v 1,v 0,?_⟩
    have eq : ![v 0,v 1,v 2,v 3,v 4] = v := by
      funext i
      fin_cases i <;> rfl
    rwa [eq]

lemma cf (a b c : Bool) (v : Fin 5 → I) :
    Fm o H (λ _ _ _ σ ↦ cl a b c (σ ∘ v)) := by
  have cst (t : Bool) : Fm o H (I := I) (λ _ _ _ _ ↦ t = tB) := by
    cases t
    · exact Fm.truth.neg.congr (λ _ _ _ _ _ _ ↦ by simp)
    · exact Fm.truth.congr (λ _ _ _ _ _ _ ↦ by simp)
  exact ((Fm.eq (v 2) (v 0)).iff (cst a)).conj
    (((Fm.eq (v 3) (v 0)).iff (cst b)).conj
      ((Fm.eq (v 4) (v 0)).iff (cst c)))

lemma sf (hc : CA o H) (a b c : Bool) (id : ℕ) (x y : I) :
    Fm o H (λ _ M _ σ ↦ sl a b c (M.rel 5 id) (σ x) (σ y)) := by
  let p : Fin 5 → Fin 5 ⊕ I := sL
  exact ((Fm.eq (p 0) (sR x)).conj
    ((Fm.eq (p 1) (sR y)).conj
      ((cf a b c p).conj (Fm.rel 5 id p)))).ex5 hc

/-- A single expression suffices for all candidates satisfying a prior condition. -/
lemma Fm.as_law {f : Ts ℕ} (hf : Fm o H f) :
    ∃ p : Law A, ∀ (Q : Qt) (D : CS),
      (∀ X, Nonempty X → As5 Q (D X)) → (∀ X, Nonempty X → H X (D X)) →
      (taut p Q ↔ ∀ X, Nonempty X → ∀ M σ, f X M (D X) σ) := by
  have ⟨p,hp⟩ := hf id
  refine ⟨(p,o), ?_⟩
  exact λ Q D hD hH ↦ forall_congr' λ X ↦ forall_congr' λ hx ↦
    forall_congr' λ M ↦ forall_congr' λ σ ↦ hp X hx M Q _ (hD X hx) (hH X hx) σ
end

abbrev Bk : Qt → Prop := λ _ ↦ False

/-- A set of axioms witnessing uniqueness is recovered up to its consequences
by asking which individual laws are tautologies. -/
lemma detected {A : Qt → Prop} {q q' : Qt} (h : Step A q)
    (arity : q'.arity = q.arity)
    (more : ∀ p : Law A, taut p q → taut p q') : q = q' := by
  have ⟨Φ,hΦ⟩ := h
  have sat := (hΦ q rfl).2 rfl
  exact ((hΦ q' arity).1 (λ p hp ↦ more p (sat p hp))).symm

lemma blank_count : Countable (Law Bk) := by
  have : IsEmpty {q // Bk q} := ⟨λ q ↦ q.property⟩
  unfold Law
  infer_instance

lemma one_bound : ∃ f : {q // One q} → Set ℕ, injF f := by
  have : Countable (Law Bk) := blank_count
  have ⟨index,hindex⟩ := Countable.exists_injective_nat (ℕ ⊕ Law Bk)
  let record : {q // One q} → Set (ℕ ⊕ Law Bk) := λ (q : {q // One q}) =>
    (sE (λ n ↦ q.val.arity = n) (λ p ↦ taut p q.val) : Set (ℕ ⊕ Law Bk))
  refine ⟨λ q ↦ index '' record q, ?_⟩
  intro q r he
  have ee := Set.image_injective.2 hindex he
  apply eqS
  apply detected q.property
  · change sL q.val.arity ∈ record r
    rw [← ee]
    exact rfl
  · intro p hp
    change sR p ∈ record r
    rw [← ee]
    exact hp

abbrev Tests := (ℕ ⊕ Law Bk) ⊕ Law One

def rb (q : Qt) : Set Tests :=
  sE (sE (λ n ↦ q.arity = n) (λ p ↦ taut p q)) (λ p ↦ taut p q)

lemma ri :
    injF (λ q : {q // One q ∨ Two q} => rb q.val) := λ q r eq ↦ by
  change rb q.val = rb r.val at eq
  have ar : r.val.arity = q.val.arity := by
    change sL (sL q.val.arity) ∈ rb r.val
    rw [← eq]
    exact rfl
  apply eqS
  rcases q.property with h | h
  · apply detected h ar
    intro p hp
    change sL (sR p) ∈ rb r.val
    rw [← eq]
    exact hp
  · apply detected h ar
    intro p hp
    change sR p ∈ rb r.val
    rw [← eq]
    exact hp

open Cardinal in
lemma upper : ∃ f : {q // One q ∨ Two q} → Set (Set ℕ), injF f := by
  have : Countable (Law Bk) := blank_count
  have ⟨f,hf⟩ := one_bound
  have hq : #{q // One q} ≤ 𝔠 := by
    simpa only [lift_uzero, mk_set_nat, lift_continuum] using lift_mk_le_lift_mk_of_injective hf
  have ho : #(Option {q // One q}) ≤ 𝔠 := by
    rw [mk_option]
    exact (add_le_add hq one_le_aleph0).trans continuum_add_aleph0.le
  have hl : #(Law One) ≤ 𝔠 := by
    unfold Law
    rw [mk_prod, lift_uzero, mk_arrow, lift_uzero, mk_nat, lift_aleph0]
    exact (mul_le_mul' (lift_le_aleph0.2 mk_le_aleph0) (power_le_power_right ho)).trans
      (by rw [continuum_power_aleph0, aleph0_mul_continuum])
  have ht : #Tests ≤ 𝔠 := by
    rw [Tests, mk_sum, lift_id, lift_id]
    exact (add_le_add mk_le_aleph0 hl).trans aleph0_add_continuum.le
  have ⟨i⟩ : Nonempty (Tests ↪ Set ℕ) :=
    lift_mk_le'.mp (by simpa only [lift_uzero, mk_set_nat, lift_continuum] using ht)
  exact ⟨_,(Set.image_injective.2 i.injective).comp ri⟩

abbrev Base := ℕ × Bits

def sizes : Row Base := λ x y ↦ y.1 < x.1 ∧ y.2 = ∅

lemma sc (x : Base) : Sz (sizes x) x.1 := by
  refine ⟨⟨λ y ↦ ⟨y.val.1,y.property.1⟩,
    λ n ↦ ⟨(n.val,∅),n.isLt,rfl⟩, ?_, ?_⟩⟩
  · exact λ y ↦ eqS (Prod.ext rfl y.property.2.symm)
  · intro n
    rfl

/-- In the second coordinate of a point write its real, redirecting
points outside the requested family to one fixed member. -/
lemma represent (S : Fs) (h : S.Nonempty) :
    ∃ B : Row Base, Vd sizes B ∧ fam sizes B = S := by
  classical
  have ⟨s,hs⟩ := h
  let value := λ z : Base => if z.2 ∈ S then z.2 else s
  let B : Row Base := λ z x ↦ x.1 ∈ value z
  have encoded (z : Base) : code sizes (B z) = value z := by
    ext n
    constructor
    · rintro ⟨x,hx,hb⟩
      rw [su hx (sc x)]
      exact hb
    · exact λ hn ↦ ⟨(n,∅),sc _,hn⟩
  refine ⟨B,⟨⟨(0,∅),sc _⟩,?_,?_⟩,?_⟩
  · exact λ x ↦ ⟨(x.1+1,∅),_,_,sc x,sc _,rfl⟩
  · rintro z x y ⟨n,m,hx,hy,eq⟩
    have e : x.1 = y.1 :=
      (su (sc x) hx).trans (eq.trans (su hy (sc y)))
    change x.1 ∈ value z ↔ y.1 ∈ value z
    rw [e]
  · ext t
    constructor
    · rintro ⟨z,rfl⟩
      change code sizes (B z) ∈ S
      rw [encoded]
      unfold value
      split
      · assumption
      · exact hs
    · exact λ ht ↦ ⟨(0,t), by change code sizes (B (0,t)) = t; rw [encoded];exact if_pos ht⟩

/-- Add a marker to every real, leaving the empty real available
to guarantee that every encoded family is nonempty. -/
def marked (s : Bits) : Bits :=
  {n | n = 0 ∨ ∃ i ∈ s, i+1 = n}

def expand (S : Fs) : Fs := insert ∅ (marked '' S)

lemma expand_inj : injF expand := by
  have mark_inj : injF marked := λ s t e ↦ by
    ext n
    have h : n+1 ∈ marked s ↔ n+1 ∈ marked t := by rw [e]
    simpa [marked] using h
  have occurs (s : Bits) (S : Fs) : marked s ∈ expand S ↔ s ∈ S := by
    constructor
    · rintro (e|⟨t,ht,eq⟩)
      · have h : 0 ∈ marked s := Or.inl rfl
        rw [e] at h
        exact False.elim h
      · exact mark_inj eq ▸ ht
    · exact λ hs ↦ Or.inr ⟨s,hs,rfl⟩
  intro S T e
  ext s
  rw [← occurs s S,← occurs s T,e]

lemma diagonal
    (h : ∀ F : Set Fs, ∃ q : Qt, Three q ∧ ∃ e : q.arity = 5,
      ∀ X (A B : Row X), Vd A B →
        (q.run X (λ v ↦ pack A B (λ _ ↦ False) (v ∘ fC e.symm)) ↔
          fam A B ∈ F)) :
    ∃ q : Qt, Three q ∧ ¬ (One q ∨ Two q) := by
  classical
  have ⟨f,hf⟩ := upper
  let W := {q // One q ∨ Two q}
  have re (w : W) := represent (expand (f w)) ⟨∅,Set.mem_insert _ _⟩
  choose B good matchB using re
  let ac := λ w : W => ∃ e : w.val.arity = 5, w.val.run Base
    (λ v ↦ pack sizes (B w) (λ _ ↦ False) (v ∘ fC e.symm))
  let F : Set Fs := {S | ∃ w : W, expand (f w) = S ∧ ¬ ac w}
  have ⟨q,hq,e,test⟩ := h F
  refine ⟨q,hq,λ early ↦ ?_⟩
  let w : W := ⟨q,early⟩
  have ans : ac w ↔ expand (f w) ∈ F := by
    rw [← matchB w]
    have t := test Base sizes (B w) (good w)
    exact ⟨λ ⟨_,hp⟩ ↦ t.1 hp, λ hp ↦ ⟨e,t.2 hp⟩⟩
  have neg : ¬ac w := λ yes ↦ by
    have ⟨u,eq,no⟩ := ans.1 yes
    exact no ((hf (expand_inj eq)).symm ▸ yes)
  exact neg (ans.2 ⟨w,rfl,neg⟩)

section
variable {X : Type}

lemma exC [Nontrivial X] (x y : X) (a b c : Bool) :
    ∃ v, v 0 = x ∧ v 1 = y ∧ cl a b c v := by
  have ⟨z,hz⟩ := exists_ne x
  let t : Bool → X := λ i ↦ if i then x else z
  have bit (i : Bool) : t i = x ↔ i = tB := by cases i <;> simp [t,hz]
  exact ⟨![x,y,t a,t b,t c],rfl,rfl,bit a,bit b,bit c⟩

lemma us [Nontrivial X] (A B : Row X) (U : X → Prop)
    (a b c : Bool) (x y : X) :
    sl a b c (pack A B U) x y ↔
      (a = fB ∧ b = fB ∧ c = tB) ∨
      ((a = fB ∧ b = tB ∧ c = fB) ∧ A x y) ∨
      ((a = fB ∧ b = tB ∧ c = tB) ∧ B x y) ∨
      ((a = tB ∧ b = fB ∧ c = fB) ∧ U x) := by
  have same (t u : Bool) : (t = tB ↔ u = tB) ↔ t = u := by
    cases t <;> cases u <;> simp
  constructor
  · rintro ⟨v,rfl,rfl,⟨h₁,h₂,h₃⟩,hp⟩
    simpa only [pack,cl,h₁,h₂,h₃,same,iff_true] using hp
  · intro h
    obtain ⟨v,rfl,rfl,hc⟩ := exC x y a b c
    exact ⟨v,rfl,rfl,hc,by simpa only [pack,cl,hc.1,hc.2.1,hc.2.2,same,iff_true] using h⟩

lemma pL [Nontrivial X] (A B : Row X) (U : X → Prop) :
    ls (pack A B U) = A := by
  funext x y
  simp [ls,us]

lemma pR [Nontrivial X] (A B : Row X) (U : X → Prop) :
    rs (pack A B U) = B := by
  funext x y
  simp [rs,us]

lemma pS [Nontrivial X] (A B : Row X) (U : X → Prop) :
    ss (pack A B U) = U := by
  funext x
  simp [ss,us]

lemma pM [Nontrivial X] (A B : Row X) (U : X → Prop) :
    mode (pack A B U) := by
  simp [mode,us]

lemma pP [Nontrivial X] (P : ℕ → ℕ → Prop) (U V : X → Prop) :
    Rn P X (pack (λ x _ ↦ U x) (λ x _ ↦ V x) (λ _ ↦ False)) ↔
      PT P U V := by
  let A : Row X := λ x _ ↦ U x
  let B : Row X := λ x _ ↦ V x
  have hm := pM A B (λ _ ↦ False)
  unfold Rn
  rw [pL,pR]
  constructor
  · rintro ⟨_,hall|⟨_,h⟩⟩
    · have ⟨x⟩ := ‹Nontrivial X›.to_nonempty
      have ⟨v,h₀,h₁,hc⟩ := exC x x fB fB fB
      exact (hm.1 x x ⟨v,h₀,h₁,hc,hall v⟩).elim
    · exact h
  · exact λ h ↦ ⟨inferInstance,Or.inr ⟨hm,h⟩⟩

lemma szP (e : X ≃ X) (U : X → Prop) (n : ℕ) :
    Sz (λ x ↦ U (e x)) n ↔ Sz U n := by
  let f : {x // U (e x)} ≃ {x // U x} := Equiv.subtypeEquiv e (λ _ ↦ ii)
  exact ⟨λ ⟨h⟩ ↦ ⟨f.symm.trans h⟩, λ ⟨h⟩ ↦ ⟨f.trans h⟩⟩

lemma pperm (e : X ≃ X) (P : ℕ → ℕ → Prop) (U V : X → Prop) :
    PT P (λ x ↦ U (e x)) (λ x ↦ V (e x)) ↔ PT P U V := by
  simp only [PT,szP]

lemma exP (e : X ≃ X) {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : (∃ x, P x) ↔ ∃ x, Q x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).1 hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,(h x).2 hy⟩

lemma allP (e : X ≃ X) {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : (∀ x, P x) ↔ ∀ x, Q x := by
  constructor
  · intro hp y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (h x).1 (hp x)
  · exact λ hq x ↦ (h x).2 (hq _)

lemma vdP (e : X ≃ X) (A B : Row X) :
    Vd (λ x y ↦ A (e x) (e y)) (λ x y ↦ B (e x) (e y)) ↔ Vd A B := by
  simp only [Vd,szP,pperm]
  exact and_congr (exP e λ _ ↦ ii)
    (and_congr (allP e λ _ ↦ exP e λ _ ↦ ii)
      (allP e λ _ ↦ allP e λ _ ↦ allP e λ _ ↦ ii))

lemma coP (e : X ≃ X) (A : Row X) (U : X → Prop) :
    code (λ x y ↦ A (e x) (e y)) (λ x ↦ U (e x)) = code A U := by
  ext n
  simp only [code,Set.mem_ofPred_eq,szP]
  exact exP e λ _ ↦ ii

lemma fmP (e : X ≃ X) (A B : Row X) :
    fam (λ x y ↦ A (e x) (e y)) (λ x y ↦ B (e x) (e y)) = fam A B := by
  ext s
  simp only [fam,Set.mem_range,coP]
  exact exP e λ _ ↦ ii
end

section
namespace PL

variable {X : Type}

/-- Exact cardinality, certified by finitely many arbitrary parameters. -/
def Em {n : ℕ} (s : Fin n → X) (U : X → Prop) :=
  (∀ i j, s i = s j → i = j) ∧ ∀ x, U x ↔ ∃ i, s i = x

lemma ei (U : X → Prop) (n : ℕ) :
    (∃ s : Fin n → X, Em s U) ↔ Sz U n := by
  constructor
  · rintro ⟨s,h,hs⟩
    let f (i : Fin n) : Subtype U := ⟨s i,(hs _).2 ⟨i,rfl⟩⟩
    have inj : injF f := λ i j e ↦ h i j (congrArg Subtype.val e)
    have sur : Function.Surjective f := λ x ↦ by
      have ⟨i,hi⟩ := (hs x.val).1 x.property
      exact ⟨i,eqS hi⟩
    exact ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm⟩
  · rintro ⟨e⟩
    refine ⟨λ i ↦ (e.symm i).val, λ _ _ he ↦ e.symm.injective (eqS he),
      λ x ↦ ⟨λ hx ↦ ?_,?_⟩⟩
    · exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property

lemma pu {n m : ℕ} {U : X → Prop} (h : Sz U n)
    (k : Sz U m) : n = m := by
  have ⟨e⟩ := h
  have ⟨f⟩ := k
  simpa only [Fintype.card_fin] using Fintype.card_congr (e.symm.trans f)

/-- A nonempty directed graph on a subset of U, with a source, no
dead ends and indegree at most one, certifies infinitude. -/
def Ed (r : Row X) (U : X → Prop) :=
  (∀ x y, r x y → U x ∧ ∃ z, r y z) ∧
  (∀ x y z, r x z → r y z → x = y) ∧ (∃ x y, r x y ∧ ∀ z, ¬ r z x)

lemma endless_iff (U : X → Prop) :
    (∃ r : Row X, Ed r U) ↔ ¬ ∃ n, Sz U n := by
  constructor
  · rintro ⟨r,h,h1,x,y,hxy,h2⟩ ⟨n,⟨e⟩⟩
    let D := {a : X // ∃ b, r a b}
    let g : D → Subtype U := λ a ↦
      ⟨a.val,by have ⟨b,hb⟩ := a.property; exact (h _ b hb).1⟩
    have gi : injF g := λ _ _ eq ↦ eqS (congrArg (λ v : Subtype U => v.val) eq)
    let _ : Finite (Subtype U) := Finite.of_equiv _ e.symm
    let _ : Finite D := Finite.of_injective g gi
    let f : D → D := λ a ↦ ⟨a.property.choose,(h _ _ a.property.choose_spec).2⟩
    have edge (a : D) : r a.val (f a).val := a.property.choose_spec
    have inj : injF f :=
      λ a b he ↦ eqS (h1 _ _ _ (edge a) (by rw [he]; exact edge b))
    have ⟨a,ha⟩ := Finite.surjective_of_injective inj ⟨x,y,hxy⟩
    have hr := edge a
    rw [ha] at hr
    exact h2 _ hr
  · intro h
    have : Infinite (Subtype U) := by
      constructor
      intro fin
      let _ := Fintype.ofFinite (Subtype U)
      exact h ⟨_,⟨Fintype.equivFin (Subtype U)⟩⟩
    let e := Infinite.natEmbedding (Subtype U)
    let a (n : ℕ) := (e n).val
    have inj : injF a := λ _ _ eq ↦ e.injective (eqS eq)
    refine ⟨λ x y ↦ ∃ n : ℕ, a n = x ∧ a (n+1) = y,?_,?_,?_⟩
    · rintro x y ⟨n,rfl,rfl⟩
      exact ⟨(e n).property,_,n+1,rfl,rfl⟩
    · rintro x y z ⟨n,rfl,rfl⟩ ⟨m,rfl,eq⟩
      exact congrArg a (Nat.succ.inj (inj eq)).symm
    · refine ⟨a 0,a 1,⟨0,rfl,rfl⟩,?_⟩
      rintro z ⟨n,_,eq⟩
      exact Nat.succ_ne_zero n (inj eq)

lemma nm [Nonempty X] (U : X → Prop) :
    ¬ mode (λ v ↦ U (v 0)) := λ h ↦ by
  have ⟨x⟩ := ‹Nonempty X›
  have ⟨v,_,_,col,yes⟩ := h.2 x x
  let w (i : Fin 5) := if i = 0 then v 0 else v 2
  have ne : v 2 ≠ v 0 := λ e ↦ Bool.false_ne_true (col.1.1 e)
  have c : cl fB fB fB w := by
    simp [cl,w,ne]
  exact h.1 (w 0) (w 1) ⟨w,rfl,rfl,c,yes⟩

lemma pc (P : ℕ → ℕ → Prop) [Nonempty X] (U : X → Prop) :
    Rn P X (λ v ↦ U (v 0)) ↔ ∀ x, U x := by
  constructor
  · rintro ⟨_,h | h⟩
    · exact λ x ↦ h (λ _ ↦ x)
    · exact (nm U h.1).elim
  · exact λ h ↦ ⟨inferInstance,Or.inl λ v ↦ h (v 0)⟩

lemma pfull [Nonempty X] (R : Tb X) (h : mode R) : ¬ ∀ v, R v := λ all ↦ by
  have ⟨x⟩ := ‹Nonempty X›
  have ⟨v,_,_,col,_⟩ := h.2 x x
  let w (i : Fin 5) := if i = 0 then v 0 else v 2
  have ne : v 2 ≠ v 0 := λ e ↦ Bool.false_ne_true (col.1.1 e)
  have c : cl fB fB fB w := by simp [cl,w,ne]
  exact h.1 (w 0) (w 1) ⟨w,rfl,rfl,c,all w⟩

def pl : Old (λ _ ↦ False) := λ _ ↦ oN

def TF (T : CS) (f : Ts ℕ) : Prop :=
  ∀ X, Nonempty X → ∀ M σ, f X M (T X) σ

def Tr (T D : CS) (H : Cn) : Prop :=
  ∀ {f : Ts ℕ}, Fm pl H f → TF T f → TF D f

def AllCyl (T : CS) : Prop := ∀ X, Nonempty X → Cyl X (T X)

lemma db (T : CS)
    (empty : ∀ X, IsEmpty X → ∀ R, ¬ T X R)
    (perm : ∀ X (e : X ≃ X) R, T X (λ a ↦ R (e ∘ a)) ↔ T X R)
    (hc : AllCyl T)
    (force : ∀ D : CS, Tr T D AQ →
      (AllCyl D → Tr T D Cyl) → ∀ X, Nonempty X → ∀ R, D X R ↔ T X R) :
    ∃ q : Qt, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Tb X), q.run X (λ v ↦ R (v ∘ fC h.symm)) ↔ T X R := by
  let Q : Qt := ⟨5,T,empty,perm⟩
  refine ⟨Q,?_,rfl,λ _ _ ↦ ii⟩
  refine ⟨{p | taut p Q},?_⟩
  rintro ⟨n,D,he,hp⟩ eq
  change n = 5 at eq
  subst n
  constructor
  · intro tr
    have pass (H : Cn) (ht : ∀ X, Nonempty X → H X (T X))
        (hd : ∀ X, Nonempty X → H X (D X)) : Tr T D H := λ {f} hf htau ↦ by
      have ⟨p,hs⟩ := hf.as_law
      have hq := (hs Q T (λ _ _ ↦ ⟨rfl,λ _ ↦ ii⟩) ht).2 htau
      exact (hs ⟨5,D,he,hp⟩ D (λ _ _ ↦ ⟨rfl,λ _ ↦ ii⟩) hd).1 (tr p hq)
    have dd : D = T := by
      funext X R
      apply propext
      cases isEmpty_or_nonempty X with
      | inl h => exact iff_of_false (he X h R) (empty X h R)
      | inr h =>
        exact force D (pass AQ (λ _ _ ↦ trivial) (λ _ _ ↦ trivial))
          (pass Cyl hc) X h R
    subst D
    rfl
  · intro e p ht
    rw [e]
    exact ht

def pairInput (R : Tb X) (U : X → Prop) (r : Row X) (x : X) : Val X where
  rel k _ v :=
    if h : k = 5 then R (v ∘ fC h.symm)
    else if h : k = 2 then r (v (fC h.symm 0)) (v (fC h.symm 1))
    else if h : k = 1 then U (v (fC h.symm 0)) else False
  fn _ _ _ := x

def edge (M : Val X) (x y : X) := M.rel 2 0 ![x,y]
def un (M : Val X) (x : X) := M.rel 1 0 (λ _ ↦ x)

lemma fcyl {T D : CS} (hc : AllCyl T)
    (pass : Tr T D AQ) : AllCyl D := by
  have top : Fm pl AQ (I := ℕ) (λ _ _ d _ ↦ d (λ _ ↦ True)) :=
    Fm.truth.query
  have test : Fm pl AQ (I := ℕ)
      (λ _ M d σ ↦ d (λ v ↦ un M (v 0)) → un M (σ 0)) :=
    (Fm.rel 1 0 (λ _ ↦ sL (0 : Fin 5))).query.imp
      (Fm.rel 1 0 (λ _ ↦ 0))
  intro X h U
  have ⟨x⟩ := h
  let M := pairInput (λ _ ↦ False) U (λ _ _ ↦ False) x
  constructor
  · exact λ hu y ↦ pass test (λ Y hy m _ ht ↦ (hc Y hy (un m)).1 ht _) X ⟨x⟩ M (λ _ ↦ y) hu
  · intro hall
    have e : (λ v : Fin 5 → X => U (v 0)) = (λ _ ↦ True) :=
      funext λ v ↦ propext (iff_true_intro (hall _))
    rw [e]
    exact pass top (λ Y hy _ _ ↦ (hc Y hy (λ _ ↦ True)).2 (λ _ ↦ trivial))
      X ⟨x⟩ M (λ _ ↦ x)

lemma query {I : Type} {H : Cn} :
    Fm pl H (I := I) (λ _ M d _ ↦ d (M.rel 5 0)) :=
  (Fm.rel 5 0 (λ i ↦ sL i)).query

lemma ff {I : Type} :
    Fm pl Cyl (I := I) (λ _ M _ _ ↦ ∀ v, M.rel 5 0 v) := by
  apply ((Fm.rel 5 0 (λ i ↦ sL i)).neg.ex5 (canCyl pl)).neg.congr
  exact λ X h M D hc σ ↦ not_exists_not

lemma mF {I : Type} :
    Fm pl Cyl (I := I) (λ _ M _ _ ↦ mode (M.rel 5 0)) := by
  let hc := canCyl pl
  let x : Option (Option I) := sO oN
  let y : Option (Option I) := oN
  exact (((sf hc fB fB fB 0 x y).neg.all hc).all hc).conj
    (((sf hc fB fB tB 0 x y).all hc).all hc)

lemma pp (P : ℕ → ℕ → Prop) (X : Type) (e : X ≃ X) (R : Tb X) :
    Rn P X (λ v ↦ R (e ∘ v)) ↔ Rn P X R := by
  have h (a b c : Bool) (n : ℕ) :
      Sz (λ x ↦ sl a b c (λ v ↦ R (e ∘ v)) x x) n ↔
      Sz (λ x ↦ sl a b c R x x) n := by
    let j : {x // sl a b c (λ v ↦ R (e ∘ v)) x x} ≃ {x // sl a b c R x x} :=
      Equiv.subtypeEquiv e (λ x ↦ se e a b c R x x)
    exact ⟨λ ⟨f⟩ ↦ ⟨j.symm.trans f⟩,λ ⟨f⟩ ↦ ⟨j.trans f⟩⟩
  have all : (∀ v, R (e ∘ v)) ↔ ∀ v, R v := by
    constructor
    · intro h v
      simpa [Function.comp_def] using h (e.symm ∘ v)
    · exact λ h v ↦ h _
  have sur (f : Row X) : (∀ x y, f (e x) (e y)) ↔ ∀ x y, f x y := by
    constructor
    · intro h x y
      simpa using h (e.symm x) (e.symm y)
    · exact λ h _ _ ↦ h _ _
  have md : mode (λ v ↦ R (e ∘ v)) ↔ mode R := by
    unfold mode
    simp only [se]
    exact and_congr (sur (λ x y ↦ ¬ sl fB fB fB R x y))
      (sur (sl fB fB tB R))
  simp only [Rn,PT,ls,rs,h,all,md]

lemma cF {I : Type} (p : Prop) :
    Fm pl Cyl (I := I) (λ _ _ _ _ ↦ p) := by
  by_cases hp : p
  · exact Fm.truth.congr (λ _ _ _ _ _ _ ↦ by simp [hp])
  · exact Fm.truth.neg.congr (λ _ _ _ _ _ _ ↦ by simp [hp])

lemma enF {n : ℕ} (s : Fin n → ℕ) (c : Bool) :
    Fm pl Cyl (I := ℕ) (λ _ M _ σ ↦
      Em (σ ∘ s) (λ x ↦ sl fB tB c (M.rel 5 0) x x)) := by
  have inj : Fm pl Cyl (I := ℕ)
      (λ _ _ _ σ ↦ ∀ i j, σ (s i) = σ (s j) → i = j) :=
    Fm.finAll (λ i _ _ _ σ ↦ ∀ j, σ (s i) = σ (s j) → i = j)
      (λ i ↦ Fm.finAll (λ j _ _ _ σ ↦ σ (s i) = σ (s j) → i = j)
        (λ j ↦ (Fm.eq (s i) (s j)).imp (cF (i = j))))
  let x : Option ℕ := oN
  have mem : Fm pl Cyl (I := Option ℕ)
      (λ _ _ _ σ ↦ ∃ i, σ (sO (s i)) = σ x) := by
    apply (Fm.finAll (λ i _ _ _ σ ↦ ¬ σ (sO (s i)) = σ x)
      (λ i ↦ (Fm.eq (sO (s i)) x).neg)).neg.congr
    intro X _ M D _ σ
    simp
  exact inj.conj (((sf (canCyl pl) fB tB c 0 x x).iff mem).all (canCyl pl))

lemma ef {I : Type} (x y : I) :
    Fm pl Cyl (λ _ M _ σ ↦ edge M (σ x) (σ y)) := by
  apply (Fm.rel 2 0 ![x,y]).congr
  intro X _ M D _ σ
  have e : σ ∘ ![x,y] = ![σ x,σ y] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  rfl

lemma endF (c : Bool) :
    Fm pl Cyl (I := ℕ) (λ _ M _ _ ↦
      Ed (edge M) (λ x ↦ sl fB tB c (M.rel 5 0) x x)) := by
  let x : Option (Option ℕ) := sO oN
  let y : Option (Option ℕ) := oN
  let z : Option (Option (Option ℕ)) := oN
  let hc := canCyl pl
  have first := (ef x y).imp
    ((sf hc fB tB c 0 x x).conj ((ef (sO y) z).ex hc))
  have second := (ef (sO x) z).imp
    ((ef (sO y) z).imp (Fm.eq (sO x) (sO y)))
  have third := (ef x y).conj ((ef z (sO x)).neg.all hc)
  exact ((first.all hc).all hc).conj
    ((((second.all hc).all hc).all hc).conj ((third.ex hc).ex hc))

lemma pt {P : ℕ → ℕ → Prop} [Nonempty X] {R : Tb X} (h : mode R) :
    Rn P X R ↔ PT P (λ x ↦ ls R x x) (λ x ↦ rs R x x) :=
  ⟨λ ht ↦ (ht.2.resolve_left (pfull R h)).2,
   λ ht ↦ ⟨inferInstance,Or.inr ⟨h,ht⟩⟩⟩

lemma pfin {P : ℕ → ℕ → Prop} [Nonempty X] {R : Tb X} (h : mode R)
    {n m : ℕ} (hs : Sz (λ x ↦ ls R x x) n)
    (ht : Sz (λ x ↦ rs R x x) m) : Rn P X R ↔ P n m := by
  rw [pt h]
  constructor
  · rintro ⟨i,j,hi,hj,hp⟩
    rwa [← pu hi hs,← pu hj ht]
  · exact λ hp ↦ ⟨n,m,hs,ht,hp⟩

lemma er {P : ℕ → ℕ → Prop} {D : CS}
    (pass : Tr (Rn P) D Cyl) [Nonempty X] (R : Tb X)
    (hm : mode R) (c : Bool)
    (bad : ¬ ∃ n, Sz (λ x ↦ sl fB tB c R x x) n) : ¬ D X R := by
  have ⟨r,hr⟩ := (endless_iff _).2 bad
  let x := Classical.choice ‹Nonempty X›
  refine pass (mF.imp ((endF c).imp query.neg)) ?_ X inferInstance
    (pairInput R (λ _ ↦ False) r x) (λ _ ↦ x) hm hr
  intro Y hy M σ md en t
  have ⟨n,m,hs,ht,_⟩ := (pt md).1 t
  have no := (endless_iff _).1 ⟨_,en⟩
  cases c
  · exact no ⟨n,hs⟩
  · exact no ⟨m,ht⟩

lemma fp {P : ℕ → ℕ → Prop} {D : CS}
    (pass : Tr (Rn P) D Cyl) [Nonempty X] (R : Tb X) :
    D X R ↔ Rn P X R := by
  let x := Classical.choice ‹Nonempty X›
  let M := pairInput R (λ _ ↦ False) (λ _ _ ↦ False) x
  by_cases hm : mode R
  case neg =>
    have out : D X R ↔ ∀ v, R v := by
      refine pass (mF.neg.imp (query.iff ff)) ?_ X inferInstance M (λ _ ↦ x) hm
      intro Y hy N σ hn
      simp [Rn,hn,hy]
    simpa [Rn,hm,‹Nonempty X›] using out
  have self : Tr (Rn P) (Rn P) Cyl := λ {_} _ h ↦ h
  by_cases a : ∃ n, Sz (λ z ↦ ls R z z) n
  case neg =>
    exact iff_of_false (er pass R hm fB a) (er self R hm fB a)
  by_cases b : ∃ m, Sz (λ z ↦ rs R z z) m
  case neg =>
    exact iff_of_false (er pass R hm tB b) (er self R hm tB b)
  have ⟨n,hn⟩ := a
  have ⟨m,hm'⟩ := b
  rw [pfin hm hn hm']
  have ⟨a,ha⟩ := (ei _ _).2 hn
  have ⟨b,hb⟩ := (ei _ _).2 hm'
  let s (i : Fin n) := i.val
  let t (j : Fin m) := n + j.val
  let σ (k : ℕ) :=
    if h : k < n then a ⟨k,h⟩ else if h : k - n < m then b ⟨k - n,h⟩ else x
  have hs : σ ∘ s = a := by
    funext i
    simp [σ,s,i.isLt]
  have ht : σ ∘ t = b := by
    funext j
    simp [σ,t,Nat.not_lt.2 (Nat.le_add_right n j.val),j.isLt]
  refine pass (mF.imp ((enF s fB).imp
    ((enF t tB).imp (query.iff (cF (P n m)))))) ?_ X inferInstance
      M σ hm ?_ ?_
  · exact λ Y hy N τ hn hu hv ↦ pfin hn ((ei _ _).1 ⟨_,hu⟩) ((ei _ _).1 ⟨_,hv⟩)
  · rw [hs]
    exact ha
  · rw [ht]
    exact hb

end PL
open PL

lemma pairs (P : ℕ → ℕ → Prop) :
    ∃ q : Qt, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Tb X), q.run X (λ v ↦ R (v ∘ fC h.symm)) ↔ Rn P X R := by
  have hc : AllCyl (Rn P) := λ _ _ U ↦ pc P U
  refine db (Rn P) (λ _ h _ t ↦ ?_) (pp P) hc ?_
  · have ⟨x⟩ := t.1
    exact h.false x
  · exact λ D base conditional X h R ↦ fp (conditional (fcyl hc base)) R

lemma univP :
    ∃ q : Qt, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Tb X), q.run X (λ v ↦ R (v ∘ fC h.symm)) ↔
        Nonempty X ∧ ∀ v, R v := by
  let T : CS := λ X R ↦ Nonempty X ∧ ∀ v, R v
  have hc : AllCyl T := λ _ h _ ↦
    ⟨λ ht x ↦ ht.2 (λ _ ↦ x),λ hall ↦ ⟨h,λ _ ↦ hall _⟩⟩
  refine db T ?_ ?_ hc ?_
  · intro X h R t
    have ⟨x⟩ := t.1
    exact h.false x
  · intro X e R
    refine and_congr ii ⟨?_,λ h _ ↦ h _⟩
    intro h v
    simpa [Function.comp_def] using h (e.symm ∘ v)
  · intro D base conditional X h R
    have pass : Tr T D Cyl := conditional (fcyl hc base)
    let x := Classical.choice h
    have eq : D X R ↔ ∀ v, R v := by
      refine pass (query.iff ff) ?_ X h
        (pairInput R (λ _ ↦ False) (λ _ _ ↦ False) x) (λ _ ↦ x)
      exact λ _ hy _ _ ↦ ⟨λ t ↦ t.2,λ t ↦ ⟨hy,t⟩⟩
    exact eq.trans ⟨λ ht ↦ ⟨h,ht⟩,λ ht ↦ ht.2⟩
end

section
variable {A : Qt → Prop} {I : Type} {o : Old A}

/-- Suffices to characterize an operator among all operators of the same
arity satisfying all its laws. -/
def En (A : Qt → Prop) (F G : CS) : Prop :=
  ∀ o : Old A, ∀ f : Ts ℕ, Fm o AQ f →
    (∀ X, Nonempty X → ∀ M σ, f X M (F X) σ) →
    ∀ X, Nonempty X → ∀ M σ, f X M (G X) σ

def ID (A : Qt → Prop) (F : CS) : Prop :=
  ∀ G, En A F G → ∀ X, Nonempty X → ∀ R, G X R ↔ F X R

lemma si {F : CS}
    (hempty : ∀ X : Type, IsEmpty X → ∀ R, ¬F X R)
    (hperm : ∀ X (e : X ≃ X) (R : Tb X), F X (λ v ↦ R (e ∘ v)) ↔ F X R)
    (hi : ID A F) :
    ∃ q : Qt, Step A q ∧ ∀ X, As5 q (F X) := by
  let q : Qt := ⟨5,F,hempty,hperm⟩
  have hq : ∀ X, As5 q (F X) := λ _ ↦ ⟨rfl, λ _ ↦ ii⟩
  refine ⟨q, ⟨{p | taut p q}, ?_⟩, hq⟩
  rintro ⟨n,G,hG,gp⟩ hn
  change n = 5 at hn
  subst n
  constructor
  · intro hh
    have ent : En A F G := λ o f hf h ↦ by
      have ⟨p,hp⟩ := hf.as_law
      have hpq : taut p q := (hp q F (λ X _ ↦ hq X) (λ _ _ ↦ trivial)).2 h
      exact (hp ⟨5,G,hG,gp⟩ G (λ _ _ ↦ ⟨rfl, λ _ ↦ ii⟩)
        (λ _ _ ↦ trivial)).1 (hh p hpq)
    have eg : G = F := by
      funext X R
      apply propext
      cases isEmpty_or_nonempty X with
      | inl he => exact iff_of_false (hG X he R) (hempty X he R)
      | inr ne => exact hi G ent X ne R
    subst G
    rfl
  · intro h p hp
    rw [h]
    exact hp

def input {X : Type} (M : Val X) : Tb X := M.rel 5 0

def fi {X : Type} (x : X) (R : Tb X) : Val X where
  rel := λ n _ v ↦ if h : n = 5 then R (v ∘ fC h.symm) else False
  fn := λ _ _ _ ↦ x

lemma En.onInput {F G : CS} (he : En A F G)
    {P : (X : Type) → Tb X → (Tb X → Prop) → Prop}
    (hf : Fm o AQ (I := ℕ) (λ X M D _ ↦ P X (input M) D))
    (h : ∀ X, Nonempty X → ∀ R, P X R (F X)) :
    ∀ X, Nonempty X → ∀ R, P X R (G X) := by
  rintro X ⟨x⟩ R
  exact he o _ hf (λ Y n M _ ↦ h Y n (input M)) X ⟨x⟩ (fi x R) (λ _ ↦ x)

abbrev L {X : Type} (M : Val X) := ls (input M)
abbrev Bv {X : Type} (M : Val X) := rs (input M)
abbrev Uv {X : Type} (M : Val X) := ss (input M)

lemma lForm (hc : CA o AQ) (x y : I) :
    Fm o AQ (λ _ M _ σ ↦ L M (σ x) (σ y)) :=
  sf hc fB tB fB 0 x y

lemma bForm (hc : CA o AQ) (x y : I) :
    Fm o AQ (λ _ M _ σ ↦ Bv M (σ x) (σ y)) :=
  sf hc fB tB tB 0 x y

lemma uForm (hc : CA o AQ) (x : I) :
    Fm o AQ (λ _ M _ σ ↦ Uv M (σ x)) :=
  sf hc tB fB fB 0 x x

lemma iq : Fm o AQ (I := I) (λ _ M D _ ↦ D (input M)) :=
  (Fm.rel 5 0 (sL : Fin 5 → Fin 5 ⊕ I)).query

lemma pF {a b : (X : Type) → Val X → (I → X) → Row X}
    {u : (X : Type) → Val X → (I → X) → X → Prop}
    (ha : Fm o AQ (I := Fin 5 ⊕ I) (λ X M _ σ ↦
      a X M (σ ∘ sR) (σ (.inl 0)) (σ (.inl 1))))
    (hb : Fm o AQ (I := Fin 5 ⊕ I) (λ X M _ σ ↦
      b X M (σ ∘ sR) (σ (.inl 0)) (σ (.inl 1))))
    (hu : Fm o AQ (I := Fin 5 ⊕ I) (λ X M _ σ ↦
      u X M (σ ∘ sR) (σ (.inl 0)))) :
    Fm o AQ (I := Fin 5 ⊕ I) (λ X M _ σ ↦
      pack (a X M (σ ∘ sR)) (b X M (σ ∘ sR))
        (u X M (σ ∘ sR)) (σ ∘ sL)) :=
  (cf fB fB tB sL).disj
    (((cf fB tB fB sL).conj ha).disj
    (((cf fB tB tB sL).conj hb).disj
      ((cf tB fB fB sL).conj hu)))

lemma fF : Fm o AQ (I := I) (λ _ _ _ _ ↦ False) :=
  Fm.truth.neg.congr (λ _ _ _ _ _ _ ↦ by simp)

lemma pA (hc : CA o AQ) {u : (X : Type) → (I → X) → X → Prop}
    (hu : Fm o AQ (I := Fin 5 ⊕ I) (λ X _ _ σ ↦ u X (σ ∘ sR) (σ (.inl 0)))) :
    Fm o AQ (I := Fin 5 ⊕ I) (λ X M _ σ ↦
      pack (L M) (Bv M) (u X (σ ∘ sR)) (σ ∘ sL)) :=
  pF (a := λ _ M _ ↦ L M) (b := λ _ M _ ↦ Bv M) (u := λ X _ ↦ u X)
    (lForm (I := Fin 5 ⊕ I) hc (.inl 0) (.inl 1)) (bForm (I := Fin 5 ⊕ I) hc (.inl 0) (.inl 1)) hu
end

section
variable {A : Qt → Prop} {o : Old A} {I X : Type}

def PP : Prop :=
  (∃ q : Qt, One q ∧ ∀ X, As5 q (X := X) (λ R ↦ Nonempty X ∧ ∀ v, R v)) ∧
  ∀ P, ∃ q : Qt, One q ∧ ∀ X, As5 q (Rn P X)

def Ry (o : Old A) : Prop :=
  CA o AQ ∧
  HO o 1 (Rn (λ n _ ↦ n = 0)) ∧
  HO o 2 (Rn (λ n m ↦ m = n + 1)) ∧
  HO o 3 (Rn (λ n m ↦ n = m))

def Kn (o : Old A) (s : Bits) : Prop :=
  ∃ i, HO o i (Rn (λ n _ ↦ n ∈ s))

lemma stock (base : PP) (hA : ∀ q, One q → A q)
    (s t : Bits) (extra : Option {q // A q}) :
    ∃ o : Old A, Ry o ∧ Kn o s ∧ Kn o t ∧ o 6 = extra := by
  have ⟨⟨u, hu, univ⟩, pairs⟩ := base
  have ⟨a, ha, ca⟩ := pairs (λ n _ ↦ n = 0)
  have ⟨b, hb, cb⟩ := pairs (λ n m ↦ m = n + 1)
  have ⟨c, hC, cc⟩ := pairs (λ n m ↦ n = m)
  have ⟨d, hd, cd⟩ := pairs (λ n _ ↦ n ∈ s)
  have ⟨e, he, ce⟩ := pairs (λ n _ ↦ n ∈ t)
  let o : Old A := λ i ↦ match i with
    | 0 => sO ⟨u,hA u hu⟩
    | 1 => sO ⟨a,hA a ha⟩
    | 2 => sO ⟨b,hA b hb⟩
    | 3 => sO ⟨c,hA c hC⟩
    | 4 => sO ⟨d,hA d hd⟩
    | 5 => sO ⟨e,hA e he⟩
    | _ => extra
  refine ⟨o, ⟨Or.inr ⟨0, ⟨u,hA u hu⟩, rfl, ?_⟩,
    ⟨⟨a,hA a ha⟩, rfl, λ X _ ↦ ca X⟩,
    ⟨⟨b,hA b hb⟩, rfl, λ X _ ↦ cb X⟩,
    ⟨⟨c,hA c hC⟩, rfl, λ X _ ↦ cc X⟩⟩,
    ⟨4, ⟨d,hA d hd⟩, rfl, λ X _ ↦ cd X⟩,
    ⟨5, ⟨e,hA e he⟩, rfl, λ X _ ↦ ce X⟩, rfl⟩
  intro X ne
  have ⟨h,hh⟩ := univ X
  exact ⟨h, λ R ↦ (hh R).trans (and_iff_right ne)⟩

lemma Vd.allSizes {A B : Row X} (h : Vd A B) (n : ℕ) :
    ∃ x, Sz (A x) n := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    have ⟨x,hx⟩ := ih
    obtain ⟨y,k,l,hk,hl,rfl⟩ := h.2.1 x
    rw [su hx hk]
    exact ⟨y,hl⟩

lemma Vd.sized {A B : Row X} (h : Vd A B) (x : X) :
    ∃ n, Sz (A x) n := by
  have ⟨_,k,_,hk,_⟩ := h.2.1 x
  exact ⟨k,hk⟩

lemma Vd.nt {A B : Row X} (h : Vd A B) : Nontrivial X := by
  have ⟨x,hx⟩ := h.allSizes 0
  have ⟨y,hy⟩ := h.allSizes 1
  exact ⟨x,y, λ eq ↦ Nat.zero_ne_one (su hx (eq.symm ▸ hy))⟩

def Rd (P : ℕ → ℕ → Prop) (U V : X → Prop) := Nontrivial X ∧ PT P U V
def SI (U : X → Prop) (s : Bits) := Rd (λ n _ ↦ n ∈ s) U U

def RL : Prop :=
  ∀ (X : Type) [Nontrivial X] (P : ℕ → ℕ → Prop) (U V : X → Prop),
    Rn P X (pack (λ x _ ↦ U x) (λ x _ ↦ V x) (λ _ ↦ False)) ↔
      PT P U V

lemma readPair {P : ℕ → ℕ → Prop} {id : ℕ} (pr : RL) (hc : CA o AQ)
    (known : HO o id (Rn P)) (x y : I) :
    Fm o AQ (λ _ M _ σ ↦ Rd P (L M (σ x)) (L M (σ y))) := by
  have hp := pF (I := I) (o := o)
    (a := λ _ M σ z _ ↦ L M (σ x) z) (b := λ _ M σ z _ ↦ L M (σ y) z)
    (u := λ _ _ _ _ ↦ False)
    (lForm (I := Fin 5 ⊕ I) hc (.inr x) (.inl 0))
    (lForm (I := Fin 5 ⊕ I) hc (.inr y) (.inl 0)) fF
  have big : Fm o AQ (I := I) (λ X _ _ _ ↦ Nontrivial X) := by
    apply (((Fm.eq (I := Option (Option I)) oN (sO oN)).neg.ex hc).ex hc).congr
    exact λ X _ _ _ _ _ ↦ ⟨λ ⟨x,y,e⟩ ↦ ⟨y,x,e⟩, λ ⟨y,x,e⟩ ↦ ⟨x,y,e⟩⟩
  apply (big.conj (hp.oldQuery known)).congr
  intro X h M D hd σ
  change (Nontrivial X ∧ _) ↔ (Nontrivial X ∧ _)
  apply and_congr_right
  exact λ nt ↦ pr X P (L M (σ x)) (L M (σ y))

lemma sk {s : Bits} (pr : RL) (hc : CA o AQ) (hk : Kn o s) (x : I) :
    Fm o AQ (λ _ M _ σ ↦ SI (L M (σ x)) s) := by
  have ⟨_,hk⟩ := hk
  exact readPair pr hc hk x x

lemma vf (pr : RL) (h : Ry o) :
    Fm o AQ (I := I) (λ _ M _ _ ↦ Vd (L M) (Bv M)) := by
  have ⟨hc, hz, hs, he⟩ := h
  have z := (readPair (I := Option I) pr hc hz oN oN).ex hc
  have s := ((readPair (I := Option (Option I)) pr hc hs (sO oN) oN).ex hc).all hc
  let j : Option (Option (Option I)) := sO (sO oN)
  have b := ((((readPair pr hc he (sO oN) oN).imp
    ((bForm hc j (sO oN)).iff (bForm hc j oN))).all hc).all hc).all hc
  apply (z.conj (s.conj b)).congr
  intro X _ M _ _ _
  constructor
  · rintro ⟨⟨x, nt, n, m, hn, _, rfl⟩,hs,hb⟩
    refine ⟨⟨x,hn⟩, ?_, λ z x y h ↦ hb z x y ⟨nt,h⟩⟩
    intro y
    have ⟨k,_,hk⟩ := hs y
    exact ⟨k,hk⟩
  · intro h
    have ⟨x,hx⟩ := h.1
    refine ⟨⟨x,h.nt,0,0,hx,hx,rfl⟩, ?_, λ z x y hxy ↦ h.2.2 z x y hxy.2⟩
    intro y
    have ⟨k,hk⟩ := h.2.1 y
    exact ⟨k,h.nt,hk⟩
end

section
namespace L2

variable {X : Type} {a b : Row X} {u : X → Prop} {S H : Fs} {s t : Bits}

def Ch (a : Row X) (u : X → Prop) : Prop :=
  ∀ x y, Rd (λ n m ↦ n = m) (a x) (a y) → (u x ↔ u y)

def Pt (a : Row X) (u : X → Prop) (s : Bits) : Prop :=
  ∀ x, u x ↔ SI (a x) s

lemma sb (h : Vd a b) {x : X} {n : ℕ} (hn : Sz (a x) n) :
    SI (a x) s ↔ n ∈ s := by
  constructor
  · rintro ⟨_,k,_,hk,_,hs⟩
    exact (su hk hn) ▸ hs
  · exact λ hs ↦ ⟨h.nt,n,n,hn,hn,hs⟩

lemma HP (h : Vd a b) (hu : Ch a u) : Pt a u (code a u) := λ x ↦ by
  have ⟨n,hn⟩ := h.sized x
  rw [sb h hn]
  constructor
  · exact λ hx ↦ ⟨x,hn,hx⟩
  · rintro ⟨y,hy,huy⟩
    exact (hu x y ⟨h.nt,n,n,hn,hy,rfl⟩).2 huy

lemma uP (h : Vd a b) (hs : Pt a u s) (ht : Pt a u t) : s = t := by
  ext n
  have ⟨x,hx⟩ := h.allSizes n
  rw [← sb h hx, ← hs x, ← sb h hx, ← ht x]

lemma found (h : Vd a b) :
    s ∈ fam a b ↔ ∃ z, Pt a (b z) s := by
  have row (z) : Pt a (b z) (code a (b z)) :=
    HP h (λ x y he ↦ h.2.2 z x y he.2)
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,row z⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,uP h (row z) hz⟩

def Ag (H S : Fs) (s : Bits) : Prop := s ∈ H ↔ s ∈ S
def Ft (H S : Fs) (s : Bits) : Prop :=
  ¬Ag H S s ∧ ∀ t, WellOrderingRel t s → Ag H S t

lemma neF (h : H ≠ S) : ∃ s, Ft H S s := by
  have ne : {s | ¬Ag H S s}.Nonempty := by
    by_contra no
    apply h
    exact Set.ext (λ s ↦ by_contra λ n ↦ no ⟨s,n⟩)
  have ⟨s,hs,he⟩ := (IsWellFounded.wf (α := Bits) (r := WellOrderingRel)).has_min _ ne
  exact ⟨s, hs, λ t lt ↦ by_contra (λ hn ↦ he t hn lt)⟩

lemma fu (hs : Ft H S s) (ht : Ft H S t) : s = t := by
  rcases trichotomous_of WellOrderingRel s t with lt|e|gt
  · exact (hs.1 (ht.2 s lt)).elim
  · exact e
  · exact (ht.1 (hs.2 t gt)).elim

def aux (S : Fs) (a b : Row X) (x : X) : Prop :=
  ∃ s, Ft (fam a b) S s ∧ SI (a x) s

lemma auxP (hs : Ft (fam a b) S s) :
    Pt a (aux S a b) s := λ x ↦ by
  constructor
  · rintro ⟨t,ht,hx⟩
    rwa [fu hs ht]
  · exact λ hx ↦ ⟨s,hs,hx⟩

/-- The marker slot requests either the verdict or one bit of the first discrepancy. -/
def Rp (u : X → Prop) (e : Prop) (w : X → Prop) : Prop :=
  ((∀ x, ¬u x) ∧ e) ∨ (∃ x, (∀ y, u y ↔ y = x) ∧ w x)

def run (S : Fs) (X : Type) (R : Tb X) : Prop :=
  Vd (ls R) (rs R) ∧
    Rp (ss R) (fam (ls R) (rs R) = S)
      (aux S (ls R) (rs R))

abbrev answer (D : Tb X → Prop) (a b : Row X) : Prop :=
  D (pack a b (λ _ ↦ False))

abbrev bit (D : Tb X → Prop) (a b : Row X) (x : X) : Prop :=
  D (pack a b (λ y ↦ y = x))

lemma ai (S) (h : Vd a b) :
    answer (run S X) a b ↔ fam a b = S := by
  let _ := h.nt
  unfold answer run
  rw [pL,pR,pS,and_iff_right h]
  exact ⟨λ e ↦ e.elim (λ t ↦ t.2) (λ ⟨x,hx,_⟩ ↦ False.elim ((hx x).2 rfl)),
    λ e ↦ Or.inl ⟨λ _ ↦ id,e⟩⟩

lemma be (S) (h : Vd a b) : bit (run S X) a b = aux S a b := by
  let _ := h.nt
  funext x
  apply propext
  unfold bit run
  rw [pL,pR,pS,and_iff_right h]
  constructor
  · rintro (⟨ne,_⟩|⟨y,hy,haux⟩)
    · exact (ne x rfl).elim
    · exact ((hy x).1 rfl).symm ▸ haux
  · exact λ hx ↦ Or.inr ⟨x,λ _ ↦ ii,hx⟩

structure Pc (S : Fs) (a b : Row X) (e : Prop) (w : X → Prop) : Prop where
  stable : Ch a w
  off : e → ∀ x, ¬w x
  positive : ∀ s, e → Ag (fam a b) S s
  negative : ∀ s, ¬e → Pt a w s → Ft (fam a b) S s

lemma pC (S) (h : Vd a b) :
    Pc S a b (answer (run S X) a b) (bit (run S X) a b) := by
  rw [be S h, propext (ai S h)]
  constructor
  · rintro x y ⟨_,n,m,hx,hy,rfl⟩
    exact exists_congr λ s ↦ and_congr_right λ _ ↦
      (sb h hx).trans (sb h hy).symm
  · rintro e x ⟨s,hs,_⟩
    apply hs.1
    rw [e]
    exact ii
  · intro s e
    rw [e]
    exact ii
  · intro s ne hs
    have ⟨t,ht⟩ := neF ne
    exact (uP h (auxP ht) hs) ▸ ht

lemma Pc.unique {e : Prop} {w : X → Prop} (h : Vd a b)
    (hp : Pc S a b e w) : e = (fam a b = S) ∧ w = aux S a b := by
  by_cases he : e
  · have eq : fam a b = S := Set.ext (λ s ↦ hp.positive s he)
    refine ⟨propext (iff_of_true he eq),?_⟩
    funext x
    apply propext
    apply iff_of_false (hp.off he x)
    rintro ⟨s,hs,_⟩
    apply hs.1
    rw [eq]
    exact ii
  · have hw := HP h hp.stable
    have hs := hp.negative _ he hw
    refine ⟨propext (iff_of_false he ?_), ?_⟩
    · intro eq
      apply hs.1
      rw [eq]
      exact ii
    · exact funext λ x ↦ propext ((hw x).trans (auxP hs x).symm)

end L2
end

section
def SK : Prop :=
  ∀ S : Fs, ∃ q : Qt, Two q ∧ ∃ h : q.arity = 5,
    ∀ X (A B : Row X), Vd A B →
      (q.run X (λ v ↦ pack A B (λ _ ↦ False) (v ∘ fC h.symm)) ↔
        fam A B = S)

namespace LS

def early (q : Qt) := One q ∨ Two q

def ac (F : Set Fs) : CS :=
  λ _ R ↦ Vd (ls R) (rs R) ∧ fam (ls R) (rs R) ∈ F

lemma empty (F : Set Fs) (X : Type) (he : IsEmpty X)
    (R : Tb X) : ¬ ac F X R := λ h ↦ by
  have ⟨x,_⟩ := h.1.1
  exact he.false x

lemma perm (F : Set Fs) (X : Type) (e : X ≃ X) (R : Tb X) :
    ac F X (λ v ↦ R (e ∘ v)) ↔ ac F X R := by
  unfold ac
  rw [lpS e R,rpS e R,vdP,fmP]

/-- Each comparison with one specified family is a single finite test.
Its true/false requirement is fixed when choosing the sentence. -/
def clause (F : Set Fs) (S : Fs) (X : Type)
    (R : Tb X) (D : Tb X → Prop) : Prop :=
  (D R → Vd (ls R) (rs R)) ∧
    (Vd (ls R) (rs R) ∧ fam (ls R) (rs R) = S →
      (D R ↔ S ∈ F))

lemma fc (base : PP) (hk : SK)
    (F : Set Fs) (S : Fs) :
    ∃ o : Old early, Fm o AQ (I := ℕ) (λ X M D _ ↦ clause F S X (input M) D) := by
  have ⟨q,hq,h,test⟩ := hk S
  have ⟨o,hr,_,_,ho⟩ := stock base (A := early) (λ _ t ↦ Or.inl t)
    ∅ ∅ (sO ⟨q,Or.inr hq⟩)
  have val := vf (I := ℕ) (λ _ _ ↦ pP) hr
  let check : CS := λ X R ↦ q.run X (λ v ↦ R (v ∘ fC h.symm))
  have known : HO o 6 check :=
    ⟨⟨q,Or.inr hq⟩,ho,λ X _ ↦ ⟨h,λ R ↦ ii⟩⟩
  have packed := pA (I := ℕ) hr.1 (u := λ _ _ _ ↦ False) fF
  have entry : Fm o AQ (I := ℕ) (λ _ M _ _ ↦
      Vd (L M) (Bv M) ∧ fam (L M) (Bv M) = S) := by
    apply (val.conj (packed.oldQuery known)).congr
    exact λ X _ M D _ σ ↦ and_congr_right (λ valid ↦ test X (L M) (Bv M) valid)
  have bit : Fm o AQ (I := ℕ) (λ _ _ _ _ ↦ S ∈ F) := by
    by_cases yes : S ∈ F
    · exact Fm.truth.congr (λ _ _ _ _ _ _ ↦ (iff_true_intro yes).symm)
    · exact fF.congr (λ _ _ _ _ _ _ ↦ (iff_false_intro yes).symm)
  exact ⟨o,(iq.imp val).conj (entry.imp (iq.iff bit))⟩

lemma identified (base : PP) (hk : SK)
    (F : Set Fs) : ID early (ac F) := λ G he X hx R ↦ by
  let S := fam (ls R) (rs R)
  have ⟨o,ho⟩ := fc base hk F S
  have ok (Y : Type) (_ : Nonempty Y) (T : Tb Y) : clause F S Y T (ac F Y) := by
    refine ⟨λ h ↦ h.1, ?_⟩
    rintro ⟨valid,eq⟩
    unfold ac
    rw [eq]
    exact and_iff_right valid
  have c := he.onInput (P := clause F S) ho ok X hx R
  exact ⟨λ h ↦ ⟨c.1 h,(c.2 ⟨c.1 h,rfl⟩).1 h⟩,
    λ h ↦ (c.2 ⟨h.1,rfl⟩).2 h.2⟩

lemma arbitrary (base : PP) (hk : SK) (F : Set Fs) :
    ∃ q : Qt, Three q ∧ ∃ e : q.arity = 5,
      ∀ X (A B : Row X), Vd A B →
        (q.run X (λ v ↦ pack A B (λ _ ↦ False) (v ∘ fC e.symm)) ↔
          fam A B ∈ F) := by
  have ⟨q,hq,h⟩ := si (empty F) (perm F) (identified base hk F)
  have ⟨e,_⟩ := h ℕ
  refine ⟨q,hq,e,λ X A B good ↦ ?_⟩
  have : Nontrivial X := good.nt
  have ⟨_,eval⟩ := h X
  apply (eval (pack A B (λ _ ↦ False))).trans
  unfold ac
  rw [pL,pR]
  exact and_iff_right good

end LS

lemma finish (base : PP) (hk : SK) :
    ∃ q : Qt, Three q ∧ ¬ (One q ∨ Two q) :=
  diagonal (LS.arbitrary base hk)
end

section
namespace L2

variable {X I : Type} {o : Old One} {s t : Bits}

lemma af (h : Ry o) :
    Fm o AQ (I := I) (λ _ M D _ ↦ answer D (L M) (Bv M)) :=
  (pA (I := I) h.1 (u := λ _ _ _ ↦ False) fF).query

lemma bf (h : Ry o) (i : I) :
    Fm o AQ (λ _ M D σ ↦ bit D (L M) (Bv M) (σ i)) :=
  (pA (I := I) h.1 (u := λ _ σ y ↦ y = σ i)
    (Fm.eq (sL (0 : Fin 5)) (sR i))).query

lemma rf (h : Ry o) :
    Fm o AQ (I := I) (λ _ M D _ ↦ Rp (Uv M)
      (answer D (L M) (Bv M)) (bit D (L M) (Bv M))) := by
  have noneF := (uForm (I := Option I) h.1 oN).neg.all h.1
  have sing := ((uForm (I := Option (Option I)) h.1 oN).iff
    (Fm.eq oN (sO oN))).all h.1
  exact (noneF.conj (af h)).disj ((sing.conj (bf h oN)).ex h.1)

def format (X : Type) (R : Tb X) (D : Tb X → Prop) : Prop :=
  D R ↔ Vd (ls R) (rs R) ∧ Rp (ss R)
    (answer D (ls R) (rs R)) (bit D (ls R) (rs R))

lemma fo (S) (X : Type) (_ : Nonempty X) (R : Tb X) : format X R (run S X) := by
  unfold format
  change (Vd _ _ ∧ _) ↔ _
  apply and_congr_right
  intro h
  rw [propext (ai S h),be S h]

lemma stF (h : Ry o) :
    Fm o AQ (I := I) (λ _ M D _ ↦ Ch (L M) (bit D (L M) (Bv M))) := by
  have pair := readPair (I := Option (Option I)) (λ _ _ ↦ pP)
    h.1 h.2.2.2 (sO oN) oN
  exact ((pair.imp ((bf h (sO oN)).iff (bf h oN))).all h.1).all h.1

lemma pf (h : Ry o) (hs : Kn o s) :
    Fm o AQ (I := I) (λ _ M D _ ↦ Pt (L M) (bit D (L M) (Bv M)) s) :=
  ((bf (I := Option I) h oN).iff
    (sk (λ _ _ ↦ pP) h.1 hs oN)).all h.1

lemma mf (h : Ry o) (hs : Kn o s) :
    Fm o AQ (I := I) (λ _ M _ _ ↦ ∃ z, Pt (L M) (Bv M z) s) :=
  (((bForm (I := Option (Option I)) h.1 (sO oN) oN).iff
    (sk (λ _ _ ↦ pP) h.1 hs oN)).all h.1).ex h.1

lemma kf (p : Prop) : Fm o AQ (I := I) (λ _ _ _ _ ↦ p) := by
  by_cases hp : p
  · exact Fm.truth.congr (λ _ _ _ _ _ _ ↦ (iff_true_intro hp).symm)
  · exact fF.congr (λ _ _ _ _ _ _ ↦ (iff_false_intro hp).symm)

/-- The indices s and t are parameters of the schema. Each use translates
into one finite expression containing only finitely many old symbols. -/
def clause (S : Fs) (s t : Bits) (X : Type) (R : Tb X)
    (D : Tb X → Prop) : Prop :=
  let a := ls R
  let b := rs R
  let e := answer D a b
  let w := bit D a b
  Vd a b → Ch a w ∧
    (e → ∀ x, ¬w x) ∧
    (e → Ag (fam a b) S s) ∧
    ((¬e ∧ Pt a w s) → ¬ Ag (fam a b) S s ∧
      (WellOrderingRel t s → Ag (fam a b) S t))

lemma clF (S) (h : Ry o) (hs : Kn o s) (ht : Kn o t) :
    Fm o AQ (I := ℕ) (λ X M D _ ↦ clause S s t X (input M) D) := by
  have hv := vf (I := ℕ) (λ _ _ ↦ pP) h
  have st := stF (I := ℕ) h
  have e := af (I := ℕ) h
  have off := (bf (I := Option ℕ) h oN).neg.all h.1
  have checkS := (mf (I := ℕ) h hs).iff (kf (s ∈ S))
  have checkT := (mf (I := ℕ) h ht).iff (kf (t ∈ S))
  have test := (e.neg.conj (pf h hs)).imp (checkS.neg.conj
      ((kf (WellOrderingRel t s)).imp checkT))
  apply (hv.imp (st.conj ((e.imp off).conj ((e.imp checkS).conj test)))).congr
  intro X _ M D _ σ
  simp only [clause, L, Bv, Ag, ext1]
  apply imp_congr_right
  intro good
  rw [found good,found good]

lemma cok (S : Fs) (s t : Bits) (X : Type) (_ : Nonempty X) (R : Tb X) :
    clause S s t X R (run S X) := λ hv ↦ by
  have h := pC S hv
  refine ⟨h.stable,h.off,h.positive s,?_⟩
  rintro ⟨ne,hs⟩
  exact ⟨(h.negative s ne hs).1, (h.negative s ne hs).2 t⟩

lemma identified (base : PP) (S : Fs) : ID One (run S) := λ G he X hx R ↦ by
  have ⟨o, ready, _⟩ := stock base (A := One) (λ _ h ↦ h) ∅ ∅ oN
  have law : Fm o AQ (I := ℕ) (λ X M D _ ↦ format X (input M) D) :=
    iq.iff ((vf (λ _ _ ↦ pP) ready).conj (rf ready))
  have ht (s t : Bits) : clause S s t X R (G X) := by
    have ⟨_,hr,hs,hk,_⟩ := stock base (A := One) (λ _ h ↦ h) s t oN
    exact he.onInput (P := clause S s t) (clF S hr hs hk)
      (cok S s t) X hx R
  rw [show G X R ↔ _ from he.onInput (P := format) law (fo S) X hx R]
  unfold run
  apply and_congr_right
  intro hv
  let a := ls R
  let b := rs R
  have hp : Pc S a b (answer (G X) a b) (bit (G X) a b) := by
    refine ⟨(ht ∅ ∅ hv).1,(ht ∅ ∅ hv).2.1,λ s ↦ (ht s ∅ hv).2.2.1,?_⟩
    exact λ s ne hs ↦ ⟨((ht s s hv).2.2.2 ⟨ne,hs⟩).1,
      λ t ↦ ((ht s t hv).2.2.2 ⟨ne,hs⟩).2⟩
  have ⟨he,hb⟩ := hp.unique hv
  rw [he,hb]

end L2
end

lemma bp : PP := by
  have ⟨u,h,e,hu⟩ := univP
  refine ⟨⟨u,h,λ X ↦ ⟨e,hu X⟩⟩, ?_⟩
  intro P
  have ⟨q,hq,eq,h⟩ := pairs P
  exact ⟨q,hq,λ X ↦ ⟨eq,h X⟩⟩

lemma run_perm (S : Fs) (X : Type) (e : X ≃ X) (R : Tb X) :
    L2.run S X (λ v ↦ R (e ∘ v)) ↔ L2.run S X R := by
  have u : ss (λ v ↦ R (e ∘ v)) = λ x ↦ ss R (e x) :=
    funext λ x ↦ propext (se e _ _ _ R x x)
  unfold L2.run
  rw [lpS e R,rpS e R,u,vdP,fmP]
  apply and_congr_right
  intro _
  simp only [L2.Rp,L2.aux,SI,Rd,pperm,fmP]
  apply or_congr
  · exact and_congr (e.forall_congr_right (q := λ x ↦ ¬ss R x)) ii
  · have sp (x : X) :
        (∀ y, ss R (e y) ↔ y = x) ↔ (∀ y, ss R y ↔ y = e x) := by
      conv_rhs => rw [← e.forall_congr_right]
      simp
    simp only [sp]
    conv_rhs => rw [← e.exists_congr_right]

lemma sK (base : PP) : SK := λ S ↦ by
  have hempty (X : Type) (he : IsEmpty X) (R : Tb X) : ¬L2.run S X R := λ h ↦ by
    have ⟨x,_⟩ := h.1.1
    exact he.false x
  have ⟨q,hq,h⟩ := si hempty (run_perm S) (L2.identified base S)
  have ⟨e,_⟩ := h ℕ
  refine ⟨q,hq,e,λ X A B good ↦ ?_⟩
  have ⟨_,eval⟩ := h X
  exact (eval _).trans (L2.ai S good)

end OMA.S_mo_503481

open OMA.S_mo_503481

theorem OMA.solution : type_of% @OMA.S_mo_503481.main :=
  finish bp (sK bp)
