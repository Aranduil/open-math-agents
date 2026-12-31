import OMAReductions.R_mo_401207_R2
import Mathlib

open Equiv
open OMA.S_mo_401207
open OMA.R_mo_401207_R2

namespace OMA.P_mo_401207_R2

abbrev W := List (ℕ × Bool)

def inverseWord (w : W) : W :=
  (w.map fun p => (p.1, !p.2)).reverse

def imageWord (a : List W) (p : ℕ × Bool) : W :=
  bif p.2 then a.getD p.1 [] else inverseWord (a.getD p.1 [])

def substWord (a : List W) (w : W) : W :=
  (w.map (imageWord a)).flatten

lemma primInverse : Primrec inverseWord := by
  have hn : Primrec (fun b : Bool => !b) := by
    exact (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      (by intro b; cases b <;> rfl)
  exact Primrec.list_reverse.comp (Primrec.list_map
    (g := fun (_ : W) (p : ℕ × Bool) => (p.1, !p.2)) Primrec.id
    ((Primrec.fst.comp Primrec.snd).pair (hn.comp (Primrec.snd.comp Primrec.snd))))

lemma primImage : Primrec₂ imageWord := by
  have hg : Primrec (fun x : List W × (ℕ × Bool) => x.1.getD x.2.1 []) :=
    (Primrec.list_getD ([] : W)).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.cond (Primrec.snd.comp Primrec.snd) hg (primInverse.comp hg)

lemma primSubst : Primrec₂ substWord := by
  exact Primrec.list_flatten.comp (Primrec.list_map
    (g := fun (x : List W × W) p => imageWord x.1 p) Primrec.snd
    (primImage.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

lemma mkInverse (w : W) : FreeGroup.mk (inverseWord w) = (FreeGroup.mk w)⁻¹ := by
  change FreeGroup.mk (inverseWord w) = FreeGroup.mk (FreeGroup.invRev w)
  simp [inverseWord, FreeGroup.invRev]

lemma substWord_nil (a : List W) : substWord a [] = [] := rfl

lemma substWord_cons (a : List W) (p : ℕ × Bool) (w : W) :
    substWord a (p :: w) = imageWord a p ++ substWord a w := by
  simp [substWord]

lemma mkSubst (a : List W) (w : W) :
    FreeGroup.mk (substWord a w) =
      FreeGroup.lift (fun i : ℕ => FreeGroup.mk (a.getD i [])) (FreeGroup.mk w) := by
  induction w with
  | nil =>
    change (1 : FreeGroup ℕ) = FreeGroup.lift _ 1
    rw [map_one]
  | cons p w ih =>
    rw [substWord_cons, show FreeGroup.mk (imageWord a p ++ substWord a w) =
      FreeGroup.mk (imageWord a p) * FreeGroup.mk (substWord a w) from rfl, ih]
    rw [show FreeGroup.mk (p :: w) = FreeGroup.mk [p] * FreeGroup.mk w from rfl, map_mul]
    congr 1
    obtain ⟨i,b⟩ := p
    cases b
    · change FreeGroup.mk (inverseWord (a.getD i [])) =
        FreeGroup.lift _ ((FreeGroup.of i)⁻¹)
      rw [mkInverse, map_inv, FreeGroup.lift_apply_of]
    · change FreeGroup.mk (a.getD i []) = FreeGroup.lift _ (FreeGroup.of i)
      rw [FreeGroup.lift_apply_of]

lemma reduceEq (u v : W) : FreeGroup.reduce u = FreeGroup.reduce v ↔
    FreeGroup.mk u = FreeGroup.mk v := by
  rw [← FreeGroup.toWord_mk, ← FreeGroup.toWord_mk]
  constructor
  · intro h
    simpa only [FreeGroup.mk_toWord] using congrArg FreeGroup.mk h
  · exact congrArg FreeGroup.toWord

def reduceStep (x : ℕ × Bool) (w : W) : W :=
  List.casesOn w [x] fun y ys =>
    if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys

lemma reduceFold (w : W) : w.foldr reduceStep [] = FreeGroup.reduce w := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, FreeGroup.reduce.cons]; rfl

lemma primReduceStep : Primrec₂ reduceStep := by
  have hn : Primrec (fun b : Bool => !b) := by
    exact (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq
      (by intro b; cases b <;> rfl)
  let h := fun (z : (ℕ × Bool) × W) (p : (ℕ × Bool) × W) =>
    if z.1 = (p.1.1, !p.1.2) then p.2 else z.1 :: p.1 :: p.2
  have ph : Primrec₂ h := by
    apply Primrec.ite
    · exact Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          (hn.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    · exact Primrec.snd.comp Primrec.snd
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_casesOn (h := h) Primrec.snd
    (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) ph).of_eq ?_
  rintro ⟨x,w⟩
  cases w with
  | nil => rfl
  | cons y ys => simp [h, reduceStep, Prod.ext_iff]

lemma primReduce : Primrec (fun w : W => FreeGroup.reduce w) := by
  exact (Primrec.list_foldr (h := fun (_ : W) (p : (ℕ × Bool) × W) => reduceStep p.1 p.2)
    Primrec.id (Primrec.const [])
    (primReduceStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
      reduceFold

abbrev Factor := W × ℕ × Bool
abbrev Cert := List Factor

def factorWord (S : List W) (p : Factor) : W :=
  p.1 ++ imageWord S p.2 ++ inverseWord p.1

def certWord (S : List W) (c : Cert) : W :=
  (c.map (factorWord S)).flatten

lemma primFactor : Primrec₂ factorWord := by
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (primImage.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    (primInverse.comp (Primrec.fst.comp Primrec.snd))

lemma primCert : Primrec₂ certWord := by
  exact Primrec.list_flatten.comp (Primrec.list_map
    (g := fun (x : List W × Cert) p => factorWord x.1 p) Primrec.snd
    (primFactor.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

lemma mkAppend (u v : W) : FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v := rfl

lemma mkFactor (S : List W) (p : Factor) :
    FreeGroup.mk (factorWord S p) =
      FreeGroup.mk p.1 * FreeGroup.mk (imageWord S p.2) * (FreeGroup.mk p.1)⁻¹ := by
  rw [factorWord, mkAppend, mkAppend, mkInverse]

lemma certAppend (S : List W) (c d : Cert) :
    FreeGroup.mk (certWord S (c ++ d)) =
      FreeGroup.mk (certWord S c) * FreeGroup.mk (certWord S d) := by
  simp only [certWord, List.map_append, List.flatten_append, mkAppend]

lemma certCons (S : List W) (p : Factor) (c : Cert) :
    FreeGroup.mk (certWord S (p :: c)) =
      FreeGroup.mk (factorWord S p) * FreeGroup.mk (certWord S c) := by
  simp only [certWord, List.map_cons, List.flatten_cons, mkAppend]

lemma factorInv (S : List W) (p : Factor) :
    FreeGroup.mk (factorWord S (p.1,p.2.1,!p.2.2)) =
      (FreeGroup.mk (factorWord S p))⁻¹ := by
  obtain ⟨u,i,b⟩ := p
  cases b <;> simp [mkFactor, imageWord, mkInverse, mul_assoc]

lemma certInv (S : List W) (c : Cert) :
    ∃ d : Cert, FreeGroup.mk (certWord S d) = (FreeGroup.mk (certWord S c))⁻¹ := by
  induction c with
  | nil =>
    refine ⟨[], ?_⟩
    change (1 : FreeGroup ℕ) = 1⁻¹
    rw [inv_one]
  | cons p c ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d ++ [(p.1,p.2.1,!p.2.2)], ?_⟩
    rw [certAppend, hd, certCons, certCons, factorInv, mul_inv_rev]
    change _ * (_ * (1 : FreeGroup ℕ)) = _
    rw [mul_one]

lemma certComplete {A : Type} (R : Set (FreeGroup A)) (S : List W)
    (F : FreeGroup A →* FreeGroup ℕ)
    (hF : ∀ r ∈ R, ∃ i : ℕ, F r = FreeGroup.mk (S.getD i []))
    (x : FreeGroup A) (hx : PresentedGroup.mk R x = 1) :
    ∃ c : Cert, FreeGroup.mk (certWord S c) = F x := by
  rw [PresentedGroup.mk_eq_one_iff] at hx
  change x ∈ Subgroup.closure (Group.conjugatesOfSet R) at hx
  induction hx using Subgroup.closure_induction with
  | one =>
    refine ⟨[], ?_⟩
    rw [map_one]
    rfl
  | mul x y _ _ ix iy =>
    obtain ⟨c,hc⟩ := ix
    obtain ⟨d,hd⟩ := iy
    exact ⟨c ++ d, by rw [certAppend, hc, hd, map_mul]⟩
  | inv x _ ix =>
    obtain ⟨c,hc⟩ := ix
    obtain ⟨d,hd⟩ := certInv S c
    exact ⟨d, by rw [hd, hc, map_inv]⟩
  | mem x hx =>
    obtain ⟨r,hr,hxr⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨g,hg⟩ := hxr
    obtain ⟨i,hi⟩ := hF r hr
    refine ⟨[((F g).toWord,i,true)], ?_⟩
    rw [certCons, mkFactor]
    change FreeGroup.mk (F g).toWord * FreeGroup.mk (S.getD i []) *
      (FreeGroup.mk (F g).toWord)⁻¹ * 1 = F x
    rw [FreeGroup.mk_toWord, mul_one, ← hi]
    simp only [← map_inv, ← map_mul]
    congr 1
    exact mul_inv_eq_iff_eq_mul.mpr hg.eq

lemma certSound {G : Type} [Group G] (S : List W) (F : FreeGroup ℕ →* G)
    (hF : ∀ r ∈ S, F (FreeGroup.mk r) = 1) (c : Cert) :
    F (FreeGroup.mk (certWord S c)) = 1 := by
  induction c with
  | nil => exact map_one F
  | cons p c ih =>
    obtain ⟨u,i,b⟩ := p
    have hi : F (FreeGroup.mk (S.getD i [])) = 1 := by
      by_cases h : i < S.length
      · simpa [List.getD, List.getElem?_eq_getElem h] using hF S[i] (List.getElem_mem h)
      · rw [List.getD, List.getElem?_eq_none (by omega)]
        exact map_one F
    rw [certCons, map_mul, ih, mul_one, mkFactor]
    have hb : F (FreeGroup.mk (imageWord S (i,b))) = 1 := by
      cases b
      · change F (FreeGroup.mk (inverseWord (S.getD i []))) = 1
        rw [mkInverse, map_inv, hi, inv_one]
      · exact hi
    change F (FreeGroup.mk u * FreeGroup.mk (imageWord S (i,b)) * (FreeGroup.mk u)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hb, mul_one, mul_inv_cancel]

lemma relatorMem {n : ℕ} (R : List (Word n)) (x : FreeGroup (Fin n)) :
    x ∈ relatorSet R ↔ ∃ w ∈ R, FreeGroup.mk w = x := by
  simp [relatorSet]

lemma encodeEq {n : ℕ} (w : Word n) :
    encodeWord w = w.map (fun p => (p.1.val,p.2)) := by
  rfl

lemma mkEncode {n : ℕ} (w : Word n) :
    FreeGroup.mk (encodeWord w) = FreeGroup.map (fun i : Fin n => i.val) (FreeGroup.mk w) := by
  rfl

lemma getWitness {α : Type} (l : List α) (d : α) (x : α) (hx : x ∈ l) :
    ∃ i : ℕ, l.getD i d = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, by simp [List.getD, List.getElem?_eq_getElem hi, he]⟩

lemma encodedCert {m : ℕ} (S : List (Word m)) (x : FreeGroup (Fin m))
    (hx : PresentedGroup.mk (relatorSet S) x = 1) :
    ∃ c : Cert, FreeGroup.mk (certWord (S.map encodeWord) c) =
      FreeGroup.map (fun i : Fin m => i.val) x := by
  apply certComplete (relatorSet S) _ _ _ x hx
  intro r hr
  obtain ⟨w,hw,rfl⟩ := (relatorMem S r).mp hr
  obtain ⟨i,hi⟩ := getWitness (S.map encodeWord) [] (encodeWord w) (List.mem_map_of_mem hw)
  exact ⟨i, by rw [hi, mkEncode]⟩

abbrev Query := (ℕ × List W × W) × (ℕ × List W × W) × W
abbrev Witness := List W × List Cert

def equations (q : Query) (a : List W) : List W :=
  let v := substWord a q.1.2.2
  (v ++ q.2.1.2.2 ++ inverseWord (q.2.2 ++ v)) ::
    q.1.2.1.map (substWord a)

def verified (q : Query) (z : Witness) : Prop :=
  (equations q z.1).map FreeGroup.reduce =
    z.2.map (fun c => FreeGroup.reduce (certWord q.2.1.2.1 c))

lemma primEquations : Primrec₂ equations := by
  have hv : Primrec (fun x : Query × List W => substWord x.2 x.1.1.2.2) :=
    primSubst.comp Primrec.snd
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.list_cons.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp hv
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
      (primInverse.comp (Primrec.list_append.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hv)))
    (Primrec.list_map (g := fun (x : Query × List W) w => substWord x.2 w)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (primSubst.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primVerified : PrimrecRel verified := by
  exact Primrec.eq.comp
    (Primrec.list_map (g := fun (_ : Query × Witness) (w : W) => FreeGroup.reduce w)
      (primEquations.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primReduce.comp Primrec.snd))
    (Primrec.list_map (g := fun (x : Query × Witness) c =>
      FreeGroup.reduce (certWord x.1.2.1.2.1 c))
      (Primrec.snd.comp Primrec.snd)
      (primReduce.comp (primCert.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))) Primrec.snd)))

lemma listCertificates (S L : List W) :
    (∃ cs : List Cert, L.map FreeGroup.reduce =
      cs.map (fun c => FreeGroup.reduce (certWord S c))) ↔
    ∀ w ∈ L, ∃ c : Cert, FreeGroup.mk (certWord S c) = FreeGroup.mk w := by
  constructor
  · rintro ⟨cs,hcs⟩ w hw
    have h : FreeGroup.reduce w ∈ L.map FreeGroup.reduce := List.mem_map_of_mem hw
    rw [hcs] at h
    obtain ⟨c,_,hc⟩ := List.mem_map.mp h
    exact ⟨c, (reduceEq _ _).mp hc⟩
  · induction L with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons w ws ih =>
      intro h
      obtain ⟨c,hc⟩ := h w (by simp)
      obtain ⟨cs,hcs⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      exact ⟨c :: cs, by rw [List.map_cons, List.map_cons, hcs, (reduceEq _ _).mpr hc]⟩

lemma verifiedIff (q : Query) :
    (∃ z, verified q z) ↔
      ∃ a : List W, ∀ w ∈ equations q a, ∃ c : Cert,
        FreeGroup.mk (certWord q.2.1.2.1 c) = FreeGroup.mk w := by
  rw [Prod.exists]
  exact exists_congr fun a => listCertificates q.2.1.2.1 (equations q a)

def readWitness (i : ℕ) : Witness :=
  (Encodable.decode i : Option Witness).getD ([],[])

lemma primReadWitness : Primrec readWitness := by
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const (([],[]) : Witness))

lemma enumTest : ∃ test : Query → ℕ → Bool, Computable₂ test ∧
    ∀ q, (∃ i, test q i = true) ↔ ∃ z, verified q z := by
  classical
  refine ⟨fun q i => decide (verified q (readWitness i)), ?_, ?_⟩
  · have hp : PrimrecPred (fun x : Query × ℕ => verified x.1 (readWitness x.2)) :=
      primVerified.comp Primrec.fst (primReadWitness.comp Primrec.snd)
    exact hp.decide.to_comp
  · intro q
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨readWitness i,hi⟩
    · rintro ⟨z,hz⟩
      exact ⟨Encodable.encode z, by simpa [readWitness] using hz⟩

lemma descend {n : ℕ} {G : Type} [Group G] (R : List (Word n))
    (F : FreeGroup (Fin n) →* G) (hF : ∀ w ∈ R, F (FreeGroup.mk w) = 1) :
    ∃ f : PresentedGroup (relatorSet R) →* G,
      ∀ x, f (PresentedGroup.mk (relatorSet R) x) = F x := by
  have hk : Subgroup.normalClosure (relatorSet R) ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨w,hw,rfl⟩ := (relatorMem R x).mp hx
    exact hF w hw
  exact ⟨QuotientGroup.lift _ F hk, fun _ => rfl⟩

lemma relatorKilled {m : ℕ} (S : List (Word m)) (w : Word m) (hw : w ∈ S) :
    PresentedGroup.mk (relatorSet S) (FreeGroup.mk w) = 1 := by
  rw [PresentedGroup.mk_eq_one_iff]
  exact Subgroup.subset_normalClosure ((relatorMem S _).mpr ⟨w,hw,rfl⟩)

lemma retractEncode (m : ℕ) :
    ∃ D : FreeGroup ℕ →* FreeGroup (Fin m),
      ∀ x, D (FreeGroup.map (fun i : Fin m => i.val) x) = x := by
  let D := FreeGroup.lift (fun i : ℕ => if h : i < m then FreeGroup.of (⟨i,h⟩ : Fin m) else 1)
  have he : D.comp (FreeGroup.map (fun i : Fin m => i.val)) = MonoidHom.id _ := by
    ext i
    simp [D, i.isLt]
  exact ⟨D, fun x => DFunLike.congr_fun he x⟩

lemma substEncode {n : ℕ} (a : List W) (w : Word n) :
    FreeGroup.mk (substWord a (encodeWord w)) =
      FreeGroup.lift (fun i : Fin n => FreeGroup.mk (a.getD i.val [])) (FreeGroup.mk w) := by
  rw [mkSubst, mkEncode]
  have he : (FreeGroup.lift (fun i : ℕ => FreeGroup.mk (a.getD i []))).comp
      (FreeGroup.map (fun i : Fin n => i.val)) =
      FreeGroup.lift (fun i : Fin n => FreeGroup.mk (a.getD i.val [])) := by
    ext i
    simp
  exact DFunLike.congr_fun he (FreeGroup.mk w)

lemma tupleGet {n : ℕ} (a : Fin n → W) (i : Fin n) :
    (List.ofFn a).getD i.val [] = a i := by
  have h : i.val < (List.ofFn a).length := by simp
  simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]

end OMA.P_mo_401207_R2

open OMA.P_mo_401207_R2 in
theorem OMA.solution : OMA.R_mo_401207_R2.H2 := by
  unfold OMA.R_mo_401207_R2.H2
  obtain ⟨test, htest, hspec⟩ := enumTest
  refine ⟨test, htest, ?_⟩
  intro n R w m S t s
  rw [hspec, verifiedIff]
  simp only [equations, List.forall_mem_cons, List.forall_mem_map]
  constructor
  · rintro ⟨a, heq, hrel⟩
    obtain ⟨D, hD⟩ := retractEncode m
    let E : FreeGroup ℕ →* PresentedGroup (relatorSet S) := (PresentedGroup.mk (relatorSet S)).comp D
    have hE : ∀ x : FreeGroup (Fin m), E (FreeGroup.map (fun i : Fin m => i.val) x) = PresentedGroup.mk (relatorSet S) x := by
      intro x
      change PresentedGroup.mk (relatorSet S) (D (FreeGroup.map (fun i : Fin m => i.val) x)) = _
      rw [hD]
    have hS : ∀ r ∈ S.map encodeWord, E (FreeGroup.mk r) = 1 := by
      intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      rw [mkEncode, hE]
      exact relatorKilled S u hu
    let F : FreeGroup (Fin n) →* PresentedGroup (relatorSet S) :=
      E.comp (FreeGroup.lift (fun i : Fin n => FreeGroup.mk (a.getD i.val [])))
    have hF : ∀ x : Word n, E (FreeGroup.mk (substWord a (encodeWord x))) = F (FreeGroup.mk x) := by
      intro x
      rw [substEncode]
      rfl
    have hR : ∀ r ∈ R, F (FreeGroup.mk r) = 1 := by
      intro r hr
      obtain ⟨c, hc⟩ := hrel r hr
      rw [← hF, ← hc]
      exact certSound _ E hS c
    obtain ⟨f, hf⟩ := descend R F hR
    refine ⟨f, ?_⟩
    obtain ⟨c, hc⟩ := heq
    have h1 := certSound _ E hS c
    rw [hc, mkAppend, mkAppend, mkInverse, mkAppend, map_mul, map_mul, map_inv, map_mul, hF, mkEncode, mkEncode, hE, hE] at h1
    rw [hf]
    exact mul_inv_eq_one.mp h1
  · rintro ⟨f, hf⟩
    have hg : ∀ i : Fin n, ∃ g : FreeGroup (Fin m), PresentedGroup.mk (relatorSet S) g =
        f (PresentedGroup.mk (relatorSet R) (FreeGroup.of i)) :=
      fun i => PresentedGroup.mk_surjective (relatorSet S) _
    choose g hg using hg
    let φ : FreeGroup (Fin n) →* FreeGroup (Fin m) := FreeGroup.lift g
    have hφ : (PresentedGroup.mk (relatorSet S)).comp φ = f.comp (PresentedGroup.mk (relatorSet R)) := by
      ext i
      change PresentedGroup.mk (relatorSet S) (φ (FreeGroup.of i)) =
        f (PresentedGroup.mk (relatorSet R) (FreeGroup.of i))
      simp only [φ, FreeGroup.lift_apply_of]
      exact hg i
    have hφ' : ∀ x, PresentedGroup.mk (relatorSet S) (φ x) = f (PresentedGroup.mk (relatorSet R) x) :=
      fun x => DFunLike.congr_fun hφ x
    let a : List W := List.ofFn (fun i : Fin n => (FreeGroup.map (fun j : Fin m => j.val) (g i)).toWord)
    have ha : ∀ x : Word n, FreeGroup.mk (substWord a (encodeWord x)) =
        FreeGroup.map (fun j : Fin m => j.val) (φ (FreeGroup.mk x)) := by
      intro x
      rw [substEncode]
      have he : FreeGroup.lift (fun i : Fin n => FreeGroup.mk (a.getD i.val [])) =
          (FreeGroup.map (fun j : Fin m => j.val)).comp φ := by
        ext i
        simp only [a, φ, tupleGet, FreeGroup.mk_toWord, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact DFunLike.congr_fun he (FreeGroup.mk x)
    refine ⟨a, ?_, ?_⟩
    · have h1 : PresentedGroup.mk (relatorSet S) (φ (FreeGroup.mk w) * FreeGroup.mk t *
          (FreeGroup.mk s * φ (FreeGroup.mk w))⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, map_mul, hφ']
        exact mul_inv_eq_one.mpr hf
      obtain ⟨c, hc⟩ := encodedCert S _ h1
      refine ⟨c, ?_⟩
      rw [hc, mkAppend, mkAppend, mkInverse, mkAppend, ha, mkEncode, mkEncode]
      simp only [map_mul, map_inv]
    · intro r hr
      have h1 : PresentedGroup.mk (relatorSet S) (φ (FreeGroup.mk r)) = 1 := by
        rw [hφ', relatorKilled R r hr, map_one]
      obtain ⟨c, hc⟩ := encodedCert S _ h1
      exact ⟨c, by rw [hc, ha]⟩