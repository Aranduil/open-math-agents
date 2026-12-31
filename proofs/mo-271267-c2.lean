import OMAStatements.S_mo_271267_c2
import Mathlib

namespace OMA.P_mo_271267_c2

open OMA.S_mo_271267_c2
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- A stage and a word. At stage n, delete every letter whose computation
on input zero has already terminated by the bounded test at n. -/
instance : DecidableEq Code := fun x y =>
  decidable_of_iff (Encodable.encode x = Encodable.encode y) Encodable.encode_injective.eq_iff

abbrev Raw := ℕ × List Code

def keep (c : Code) (n : ℕ) : Prop := (evaln n c 0).isSome = false

instance (c : Code) (n : ℕ) : Decidable (keep c n) := by
  unfold keep
  infer_instance

def trim (n : ℕ) (w : List Code) : List Code := w.filter (fun c => keep c n)

def normal (a : Raw) := (a.1, trim a.1 a.2)
def good (a : Raw) : Prop := normal a = a
instance (a : Raw) : Decidable (good a) := by unfold good; infer_instance

abbrev M := {a : Raw // good a}

theorem keepDown {c : Code} {n m : ℕ} (h : n ≤ m) (e : keep c m) : keep c n := by
  unfold keep at e ⊢
  cases v : evaln n c 0 with
  | none => rfl
  | some x =>
    have e' : x ∈ evaln m c 0 := evaln_mono h v
    simp [Option.mem_def] at e'
    rw [e'] at e
    contradiction

theorem trimTrim (n m : ℕ) (h : n ≤ m) (w : List Code) :
    trim m (trim n w) = trim m w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : keep c m
    · have hn := keepDown h hc
      simp [trim,hc,hn] at ih ⊢
      exact ih
    · by_cases hn : keep c n <;> simp [trim,hc,hn] at ih ⊢ <;> exact ih

def mk (n : ℕ) (w : List Code) : M :=
  ⟨(n,trim n w),Prod.ext rfl (trimTrim n n le_rfl w)⟩

theorem mkSelf (a : M) : mk a.val.1 a.val.2 = a := Subtype.ext a.property

def product (a b : M) : M := mk (a.val.1 + b.val.1) (a.val.2 ++ b.val.2)

theorem mulMk (n m : ℕ) (u v : List Code) :
    product (mk n u) (mk m v) = mk (n+m) (u ++ v) := by
  apply Subtype.ext
  change (n+m, trim (n+m) (trim n u ++ trim m v)) = (n+m,trim (n+m) (u ++ v))
  have app (t : ℕ) (a b : List Code) : trim t (a ++ b) = trim t a ++ trim t b :=
    List.filter_append a b
  rw [app,app,trimTrim n _ (by omega),trimTrim m _ (by omega)]

instance : Monoid M where
  one := mk 0 []
  mul := product
  one_mul a := by
    rw [← mkSelf a]
    change product (mk 0 []) (mk _ _) = _
    rw [mulMk,zero_add,List.nil_append]
  mul_one a := by
    rw [← mkSelf a]
    change product (mk _ _) (mk 0 []) = _
    rw [mulMk,add_zero,List.append_nil]
  mul_assoc a b c := by
    rw [← mkSelf a,← mkSelf b,← mkSelf c]
    change product (product (mk _ _) (mk _ _)) (mk _ _) =
      product (mk _ _) (product (mk _ _) (mk _ _))
    rw [mulMk,mulMk,mulMk,mulMk,add_assoc,List.append_assoc]

theorem primKeep : PrimrecRel keep := by
  have h : Primrec fun z : Code × ℕ => (evaln z.2 z.1 0).isSome :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))
  exact Primrec.eq.comp h (Primrec.const false)

theorem primTrim : Primrec₂ trim := by
  exact primKeep.listFilter.comp Primrec.snd Primrec.fst

theorem primNormal : Primrec normal :=
  Primrec.fst.pair (primTrim.comp Primrec.fst Primrec.snd)

theorem primGood : PrimrecPred good :=
  Primrec.eq.comp primNormal Primrec.id

instance : Primcodable M := Primcodable.subtype primGood

theorem primMk : Primrec₂ mk :=
  Primrec.subtype_mk (hp := primGood) primNormal

theorem primMult : Primrec₂ (fun a b : M => a*b) := by
  have pv : Primrec (@Subtype.val Raw good) := Primrec.subtype_val (hp := primGood)
  have a : Primrec fun p : M × M => p.1.val := pv.comp Primrec.fst
  have b : Primrec fun p : M × M => p.2.val := pv.comp Primrec.snd
  exact primMk.comp (Primrec.nat_add.comp (Primrec.fst.comp a) (Primrec.fst.comp b))
    (Primrec.list_append.comp (Primrec.snd.comp a) (Primrec.snd.comp b))

def gen (c : Code) : M := mk 0 [c]

theorem primGen : Primrec gen :=
  primMk.comp (Primrec.const 0) (Primrec.list_cons.comp Primrec.id (Primrec.const []))

theorem survives (c : Code) (h : ¬ (eval c 0).Dom) (n : ℕ) : keep c n := by
  unfold keep
  cases e : evaln n c 0 with
  | none => rfl
  | some x => exact (h (evaln_sound (show x ∈ evaln n c 0 from e)).1).elim

theorem countTrim (c : Code) (h : ¬ (eval c 0).Dom) (n : ℕ) (w : List Code) :
    (trim n w).count c = w.count c := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    by_cases hd : keep d n
    · simp [trim,hd,List.count_cons] at ih ⊢
      exact ih
    · have hne : d ≠ c := by intro e; exact hd (e.symm ▸ survives c h n)
      simp [trim,hd,hne] at ih ⊢
      exact ih

def counter (c : Code) (h : ¬ (eval c 0).Dom) : M →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (a.val.2.count c)
  map_one' := rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (↑((trim (a.val.1+b.val.1) (a.val.2 ++ b.val.2)).count c) : ℤ) =
      Multiplicative.ofAdd (↑(a.val.2.count c) + ↑(b.val.2.count c) : ℤ)
    rw [countTrim c h,List.count_append,Nat.cast_add]

theorem collapse {G : Type} [Group G] (η : M →* G) (c : Code)
    (h : (eval c 0).Dom) : η (gen c) = η 1 := by
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
  obtain ⟨n,hn⟩ := evaln_complete.mp hv
  have hd : ¬keep c n := by
    simp only [Option.mem_def] at hn
    simp [keep,hn]
  have eq : gen c * mk n [] = 1 * mk n [] := by
    rw [one_mul]
    change product (mk 0 [c]) (mk n []) = _
    rw [mulMk,zero_add,List.append_nil]
    apply Subtype.ext
    simp [mk,trim,hd]
  apply mul_right_cancel (b := η (mk n []))
  rw [← map_mul,← map_mul,eq]

theorem detects {G : Type} [Group G] (η : M →* G) (hu : Universal η)
    (c : Code) : η (gen c) = η 1 ↔ (eval c 0).Dom := by
  refine ⟨fun he => ?_,collapse η c⟩
  by_contra hn
  obtain ⟨g,hg,_⟩ := hu _ (counter c hn)
  have eq : counter c hn (gen c) = counter c hn 1 := by
    rw [← hg]
    exact congrArg g he
  have h := congrArg Multiplicative.toAdd eq
  change (↑((trim 0 [c]).count c) : ℤ) = 0 at h
  rw [countTrim c hn] at h
  simp at h

theorem undecidableImage {G : Type} [Group G] (η : M →* G) (hu : Universal η) :
    ¬ComputablePred (fun p : M × M => η p.1 = η p.2) := by
  rintro ⟨dec,hd⟩
  have h : ComputablePred (fun c : Code => η (gen c) = η 1) :=
    ⟨fun c => dec (gen c,1),hd.comp (primGen.to_comp.pair (Computable.const 1))⟩
  exact ComputablePred.halting_problem 0 (h.of_eq (detects η hu))

/-- A presentation with one generator per monoid element and one relation
per multiplication. -/
def rels (D : Type) [Monoid D] : Set (FreeGroup D) :=
  {r | ∃ x y : D, r = FreeGroup.of (x*y) * (FreeGroup.of x * FreeGroup.of y)⁻¹}

def unitMap (D : Type) [Monoid D] : D →* PresentedGroup (rels D) :=
  let i := fun x : D => PresentedGroup.of (rels := rels D) x
  have mul : ∀ x y, i (x*y) = i x * i y := by
    intro x y
    change PresentedGroup.mk _ _ = PresentedGroup.mk _ _ * PresentedGroup.mk _ _
    rw [← map_mul]
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨x,y,rfl⟩
  { toFun := i
    map_one' := by
      have e := mul 1 1
      rw [one_mul] at e
      exact mul_left_cancel (e.symm.trans (mul_one _).symm)
    map_mul' := mul }

theorem univ (D : Type) [Monoid D] : Universal (unitMap D) := by
  intro H _ f
  have h : ∀ r ∈ rels D, FreeGroup.lift (fun x => f x) r = 1 := by
    rintro _ ⟨a,b,rfl⟩
    simp
  refine ⟨PresentedGroup.toGroup h,MonoidHom.ext fun x => PresentedGroup.toGroup.of h,?_⟩
  intro g hg
  exact PresentedGroup.ext fun x => (DFunLike.congr_fun hg x).trans
    (PresentedGroup.toGroup.of h).symm

end OMA.P_mo_271267_c2

open OMA.P_mo_271267_c2

theorem OMA.solution : type_of% @OMA.S_mo_271267_c2.main := by
  refine ⟨M,inferInstance,inferInstance,inferInstance,primMult.to_comp,?_,
    PresentedGroup (rels M),inferInstance,unitMap M,univ M,undecidableImage _ (univ M)⟩
  exact (Primrec.eq (α := M)).computablePred
