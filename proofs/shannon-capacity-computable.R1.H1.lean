import OMAReductions.R_shannon_capacity_computable_R1
import Mathlib

namespace OMA.P_shannon_capacity_computable_R1_H1

open OMA.S_shannon_capacity_computable
open OMA.R_shannon_capacity_computable_R1

def tupleStep (m : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (List.range m).foldr (fun a r => acc.map (a :: ·) ++ r) []

def allTuples (m n : ℕ) : List (List ℕ) :=
  (tupleStep m)^[n] [[]]

def powerset (l : List (List ℕ)) : List (List (List ℕ)) :=
  l.foldr (fun a acc => acc ++ acc.map (a :: ·)) [[]]

def edgeOrEq (M : List (List Bool)) (a b : ℕ) : Bool :=
  decide (a = b) || (M.getD a []).getD b false || (M.getD b []).getD a false

def confusable (M : List (List Bool)) (n : ℕ) (x y : List ℕ) : Bool :=
  !decide (x = y) &&
    (List.range n).foldr (fun i acc => edgeOrEq M (x.getD i 0) (y.getD i 0) && acc) true

def isIndep (M : List (List Bool)) (n : ℕ) (S : List (List ℕ)) : Bool :=
  S.foldr (fun x acc1 =>
    S.foldr (fun y acc2 => !(confusable M n x y) && acc2) true && acc1) true

def indepPowAlgo (M : List (List Bool)) (n : ℕ) : ℕ :=
  (powerset (allTuples M.length n)).foldr
    (fun S best => cond (isIndep M n S) (best + (S.length - best)) best) 0

lemma primrec_tupleStep : Primrec₂ tupleStep := by
  unfold tupleStep
  refine Primrec.list_foldr
    (h := fun (p : ℕ × List (List ℕ)) (q : ℕ × List (List ℕ)) => p.2.map (q.1 :: ·) ++ q.2)
    (Primrec.list_range.comp Primrec.fst) (Primrec.const ([] : List (List ℕ))) ?_
  have hmap : Primrec fun p : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) =>
      p.1.2.map (p.2.1 :: ·) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_append.comp hmap (Primrec.snd.comp Primrec.snd)

lemma primrec_allTuples : Primrec₂ allTuples := by
  unfold allTuples
  exact Primrec.nat_iterate Primrec.snd (Primrec.const ([[]] : List (List ℕ)))
    (primrec_tupleStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

lemma primrec_powerset : Primrec powerset := by
  unfold powerset
  refine Primrec.list_foldr
    (h := fun (_ : List (List ℕ)) (q : List ℕ × List (List (List ℕ))) => q.2 ++ q.2.map (q.1 :: ·))
    Primrec.id (Primrec.const ([[]] : List (List (List ℕ)))) ?_
  have hmap : Primrec fun p : List (List ℕ) × List ℕ × List (List (List ℕ)) =>
      p.2.2.map (p.2.1 :: ·) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hmap

lemma primrec_edgeOrEq : Primrec fun p : List (List Bool) × ℕ × ℕ => edgeOrEq p.1 p.2.1 p.2.2 := by
  unfold edgeOrEq
  have heq : Primrec fun p : List (List Bool) × ℕ × ℕ => decide (p.2.1 = p.2.2) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).decide
  have h1 : Primrec fun p : List (List Bool) × ℕ × ℕ => (p.1.getD p.2.1 []).getD p.2.2 false :=
    (Primrec.list_getD false).comp
      ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec fun p : List (List Bool) × ℕ × ℕ => (p.1.getD p.2.2 []).getD p.2.1 false :=
    (Primrec.list_getD false).comp
      ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.or.comp (Primrec.or.comp heq h1) h2

lemma primrec_confusable :
    Primrec fun p : (List (List Bool) × ℕ) × List ℕ × List ℕ =>
      confusable p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold confusable
  have hneq : Primrec fun p : (List (List Bool) × ℕ) × List ℕ × List ℕ => !decide (p.2.1 = p.2.2) :=
    Primrec.not.comp
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).decide
  have hfold : Primrec fun p : (List (List Bool) × ℕ) × List ℕ × List ℕ =>
      (List.range p.1.2).foldr
        (fun i acc => edgeOrEq p.1.1 (p.2.1.getD i 0) (p.2.2.getD i 0) && acc) true := by
    refine Primrec.list_foldr
      (h := fun (p : (List (List Bool) × ℕ) × List ℕ × List ℕ) (q : ℕ × Bool) =>
        edgeOrEq p.1.1 (p.2.1.getD q.1 0) (p.2.2.getD q.1 0) && q.2)
      (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const true) ?_
    have hM : Primrec fun q : ((List (List Bool) × ℕ) × List ℕ × List ℕ) × ℕ × Bool =>
        q.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hx : Primrec fun q : ((List (List Bool) × ℕ) × List ℕ × List ℕ) × ℕ × Bool =>
        q.1.2.1.getD q.2.1 0 :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)
    have hy : Primrec fun q : ((List (List Bool) × ℕ) × List ℕ × List ℕ) × ℕ × Bool =>
        q.1.2.2.getD q.2.1 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)
    exact Primrec.and.comp (primrec_edgeOrEq.comp (hM.pair (hx.pair hy)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp hneq hfold

lemma primrec_isIndep :
    Primrec fun p : (List (List Bool) × ℕ) × List (List ℕ) => isIndep p.1.1 p.1.2 p.2 := by
  unfold isIndep
  refine Primrec.list_foldr
    (h := fun (p : (List (List Bool) × ℕ) × List (List ℕ)) (q : List ℕ × Bool) =>
      p.2.foldr (fun y acc2 => !(confusable p.1.1 p.1.2 q.1 y) && acc2) true && q.2)
    Primrec.snd (Primrec.const true) ?_
  have hinner :
      Primrec fun q : ((List (List Bool) × ℕ) × List (List ℕ)) × List ℕ × Bool =>
        q.1.2.foldr (fun y acc2 => !(confusable q.1.1.1 q.1.1.2 q.2.1 y) && acc2) true := by
    refine Primrec.list_foldr
      (h := fun (q : ((List (List Bool) × ℕ) × List (List ℕ)) × List ℕ × Bool) (r : List ℕ × Bool) =>
        !(confusable q.1.1.1 q.1.1.2 q.2.1 r.1) && r.2)
      (Primrec.snd.comp Primrec.fst) (Primrec.const true) ?_
    have hconf :
        Primrec fun r : (((List (List Bool) × ℕ) × List (List ℕ)) × List ℕ × Bool) × List ℕ × Bool =>
          confusable r.1.1.1.1 r.1.1.1.2 r.1.2.1 r.2.1 :=
      primrec_confusable.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            (Primrec.fst.comp Primrec.snd)))
    exact Primrec.and.comp (Primrec.not.comp hconf) (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp hinner (Primrec.snd.comp Primrec.snd)

lemma primrec_cond_max {α : Type*} [Primcodable α] {c : α → Bool} {f g : α → ℕ}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cond (c a) (g a + (f a - g a)) (g a) :=
  Primrec.cond hc (Primrec.nat_add.comp hg (Primrec.nat_sub.comp hf hg)) hg

lemma primrec_indepPowStep :
    Primrec₂ fun (p : List (List Bool) × ℕ) (q : List (List ℕ) × ℕ) =>
      cond (isIndep p.1 p.2 q.1) (q.2 + (q.1.length - q.2)) q.2 := by
  have harg : Primrec fun q : (List (List Bool) × ℕ) × List (List ℕ) × ℕ => (q.1, q.2.1) :=
    Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
  have hcond : Primrec fun q : (List (List Bool) × ℕ) × List (List ℕ) × ℕ =>
      isIndep q.1.1 q.1.2 q.2.1 :=
    Primrec.comp (f := fun p : (List (List Bool) × ℕ) × List (List ℕ) => isIndep p.1.1 p.1.2 p.2)
      (g := fun q : (List (List Bool) × ℕ) × List (List ℕ) × ℕ => (q.1, q.2.1))
      primrec_isIndep harg
  have hlen : Primrec fun q : (List (List Bool) × ℕ) × List (List ℕ) × ℕ => q.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec fun q : (List (List Bool) × ℕ) × List (List ℕ) × ℕ => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  exact primrec_cond_max hcond hlen hacc

lemma primrec_indepPowAlgo : Primrec₂ indepPowAlgo := by
  unfold indepPowAlgo
  have hpow : Primrec fun p : List (List Bool) × ℕ => powerset (allTuples p.1.length p.2) :=
    primrec_powerset.comp
      (primrec_allTuples.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_foldr hpow (Primrec.const 0) primrec_indepPowStep

lemma mem_tupleStep {m : ℕ} {acc : List (List ℕ)} {l : List ℕ} :
    l ∈ tupleStep m acc ↔ ∃ a < m, ∃ t ∈ acc, a :: t = l := by
  unfold tupleStep
  have aux : ∀ L : List ℕ,
      l ∈ L.foldr (fun a r => acc.map (a :: ·) ++ r) [] ↔ ∃ a ∈ L, ∃ t ∈ acc, a :: t = l := by
    intro L
    induction L with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_map, ih, List.mem_cons]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨a, ha, t, ht, rfl⟩)
        · exact ⟨b, Or.inl rfl, t, ht, rfl⟩
        · exact ⟨a, Or.inr ha, t, ht, rfl⟩
      · rintro ⟨a, rfl | ha, t, ht, rfl⟩
        · exact Or.inl ⟨t, ht, rfl⟩
        · exact Or.inr ⟨a, ha, t, ht, rfl⟩
  rw [aux]
  simp [List.mem_range]

lemma nodup_tupleStep {m : ℕ} {acc : List (List ℕ)} (h : acc.Nodup) :
    (tupleStep m acc).Nodup := by
  unfold tupleStep
  have aux : ∀ L : List ℕ, L.Nodup →
      (L.foldr (fun a r => acc.map (a :: ·) ++ r) []).Nodup := by
    intro L hL
    induction L with
    | nil => simp
    | cons b bs ih =>
      rw [List.nodup_cons] at hL
      simp only [List.foldr_cons, List.nodup_append]
      refine ⟨h.map (fun _ _ e => (List.cons.inj e).2), ih hL.2, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      obtain ⟨t, _, rfl⟩ := hx
      have aux_mem : ∀ K : List ℕ,
          b :: t ∈ K.foldr (fun a r => acc.map (a :: ·) ++ r) [] → b ∈ K := by
        intro K
        induction K with
        | nil => simp
        | cons c cs ihK =>
          simp only [List.foldr_cons, List.mem_append, List.mem_map, List.mem_cons]
          rintro (⟨u, _, e⟩ | hmem)
          · exact Or.inl (List.cons.inj e).1.symm
          · exact Or.inr (ihK hmem)
      exact hL.1 (aux_mem bs hy)
  exact aux (List.range m) List.nodup_range

lemma mem_allTuples {m n : ℕ} {l : List ℕ} :
    l ∈ allTuples m n ↔ l.length = n ∧ ∀ a ∈ l, a < m := by
  induction n generalizing l with
  | zero =>
    simp only [allTuples, Function.iterate_zero, id_eq, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ n ih =>
    rw [allTuples, Function.iterate_succ_apply']
    change l ∈ tupleStep m (allTuples m n) ↔ _
    rw [mem_tupleStep]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨hlen, hlt⟩ := ih.mp ht
      refine ⟨by simp [hlen], ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ha
      · exact hlt b hb
    · rintro ⟨hlen, hlt⟩
      cases l with
      | nil => simp at hlen
      | cons a t =>
        refine ⟨a, hlt a (by simp), t, ih.mpr ⟨by simpa using hlen, fun b hb => hlt b (by simp [hb])⟩, rfl⟩

lemma nodup_allTuples (m n : ℕ) : (allTuples m n).Nodup := by
  induction n with
  | zero => simp [allTuples]
  | succ n ih =>
    rw [allTuples, Function.iterate_succ_apply']
    exact nodup_tupleStep ih

lemma mem_powerset_iff {L : List (List ℕ)} {S : List (List ℕ)} :
    S ∈ powerset L ↔ S.Sublist L := by
  induction L generalizing S with
  | nil =>
    simp [powerset]
  | cons a L ih =>
    simp only [powerset, List.foldr_cons, List.mem_append, List.mem_map]
    change S ∈ powerset L ∨ (∃ x ∈ powerset L, a :: x = S) ↔ S.Sublist (a :: L)
    simp only [ih]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact h.cons a
      · exact hx.cons_cons a
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_, h, rfl⟩

def toList {m n : ℕ} (x : Fin n → Fin m) : List ℕ :=
  List.ofFn (fun i => (x i).val)

lemma toList_injective {m n : ℕ} : Function.Injective (@toList m n) := by
  intro x y h
  funext i
  apply Fin.ext
  have h' := congrArg (fun l => l.getD i.val 0) h
  simpa [toList, List.getD_eq_getElem?_getD, i.isLt] using h'

lemma toList_mem_allTuples {m n : ℕ} (x : Fin n → Fin m) :
    toList x ∈ allTuples m n := by
  rw [mem_allTuples]
  refine ⟨by simp [toList], ?_⟩
  intro a ha
  simp only [toList, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact (x i).isLt

lemma exists_toList_of_mem_allTuples {m n : ℕ} {l : List ℕ} (hl : l ∈ allTuples m n) :
    ∃ x : Fin n → Fin m, toList x = l := by
  rw [mem_allTuples] at hl
  obtain ⟨hlen, hlt⟩ := hl
  refine ⟨fun i => ⟨l.getD i.val 0, ?_⟩, ?_⟩
  · have hi : i.val < l.length := hlen ▸ i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hlt _ (List.getElem_mem hi)
  · apply List.ext_getElem (by simp [toList, hlen])
    intro i hi1 hi2
    simp [toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

lemma confusable_toList_iff (M : List (List Bool)) (n : ℕ) (x y : Fin n → Fin M.length) :
    confusable M n (toList x) (toList y) = true ↔ StrongAdj (graphOf M) n x y := by
  unfold confusable StrongAdj
  have fold_iff : ∀ L : List ℕ,
      L.foldr (fun i acc => edgeOrEq M ((toList x).getD i 0) ((toList y).getD i 0) && acc) true = true ↔
        ∀ i ∈ L, edgeOrEq M ((toList x).getD i 0) ((toList y).getD i 0) = true := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq,
    toList_injective.eq_iff, fold_iff, List.mem_range]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i
    have hi := h i.val i.isLt
    simp only [toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, edgeOrEq, Bool.or_eq_true, decide_eq_true_eq] at hi
    by_cases heq : x i = y i
    · exact Or.inl heq
    · refine Or.inr ⟨heq, ?_⟩
      rcases hi with (hval | h1) | h2
      · exact absurd (Fin.ext hval) heq
      · exact Or.inl h1
      · exact Or.inr h2
  · intro h i hi
    have h' := h ⟨i, hi⟩
    simp only [toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some, edgeOrEq, Bool.or_eq_true, decide_eq_true_eq]
    rcases h' with heq | ⟨_, h1 | h2⟩
    · exact Or.inl (Or.inl (congrArg Fin.val heq))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2

lemma isIndep_iff (M : List (List Bool)) (n : ℕ) (S : List (List ℕ)) :
    isIndep M n S = true ↔ ∀ x ∈ S, ∀ y ∈ S, confusable M n x y = false := by
  unfold isIndep
  have aux1 : ∀ A B : List (List ℕ),
      A.foldr (fun x acc1 =>
        B.foldr (fun y acc2 => !(confusable M n x y) && acc2) true && acc1) true = true ↔
        ∀ x ∈ A, ∀ y ∈ B, confusable M n x y = false := by
    intro A B
    induction A with
    | nil => simp
    | cons a as ihA =>
      have aux2 : ∀ C : List (List ℕ),
          C.foldr (fun y acc2 => !(confusable M n a y) && acc2) true = true ↔
            ∀ y ∈ C, confusable M n a y = false := by
        intro C
        induction C with
        | nil => simp
        | cons c cs ihC =>
          simp only [List.foldr_cons, Bool.and_eq_true, ihC, List.mem_cons, forall_eq_or_imp,
            Bool.not_eq_true']
      simp only [List.foldr_cons, Bool.and_eq_true, ihA, aux2, List.mem_cons, forall_eq_or_imp]
  exact aux1 S S

lemma foldr_max_le {L : List (List (List ℕ))} {p : List (List ℕ) → Bool} {b : ℕ}
    (hb : ∀ S ∈ L, p S = true → S.length ≤ b) :
    L.foldr (fun S best => cond (p S) (best + (S.length - best)) best) 0 ≤ b := by
  induction L with
  | nil => simp
  | cons S Ls ih =>
    simp only [List.foldr_cons]
    have ih' := ih (fun T hT => hb T (List.mem_cons_of_mem S hT))
    cases hp : p S
    · simpa using ih'
    · simp only [cond_true]
      have hS := hb S (List.mem_cons_self ..) hp
      omega

lemma le_foldr_max {L : List (List (List ℕ))} {p : List (List ℕ) → Bool} {S : List (List ℕ)}
    (hS : S ∈ L) (hp : p S = true) :
    S.length ≤ L.foldr (fun T best => cond (p T) (best + (T.length - best)) best) 0 := by
  induction L with
  | nil => simp at hS
  | cons T Ts ih =>
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at hS
    rcases hS with rfl | hmem
    · simp only [hp, cond_true]; omega
    · have ih' := ih hmem
      cases p T <;> simp <;> omega

lemma indepPowAlgo_eq (M : List (List Bool)) (n : ℕ) :
    indepPowAlgo M n = indepPow (graphOf M) n := by
  classical
  apply le_antisymm
  · unfold indepPowAlgo
    refine foldr_max_le ?_
    intro S hS hind
    rw [mem_powerset_iff] at hS
    rw [isIndep_iff] at hind
    have hnodup : S.Nodup := (nodup_allTuples M.length n).sublist hS
    let T : Finset (Fin n → Fin M.length) :=
      Finset.univ.filter (fun x => toList x ∈ S)
    have hcard : S.length = T.card := by
      have hsub : ∀ l ∈ S, l ∈ (T.image toList) := by
        intro l hl
        obtain ⟨x, rfl⟩ := exists_toList_of_mem_allTuples (hS.subset hl)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
      have hsup : ∀ l ∈ (T.image toList), l ∈ S := by
        intro l hl
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
        exact (Finset.mem_filter.mp hx).2
      have hfin : S.toFinset = T.image toList := by
        ext l
        simp only [List.mem_toFinset]
        exact ⟨hsub l, hsup l⟩
      rw [← List.toFinset_card_of_nodup hnodup, hfin,
        Finset.card_image_of_injective T toList_injective]
    rw [hcard]
    apply code_bound
    intro x hx y hy hbad
    have hxS : toList x ∈ S := (Finset.mem_filter.mp hx).2
    have hyS : toList y ∈ S := (Finset.mem_filter.mp hy).2
    have h1 := (confusable_toList_iff M n x y).mpr hbad
    have h2 := hind _ hxS _ hyS
    rw [h1] at h2
    exact Bool.noConfusion h2
  · obtain ⟨T, hTcard, hTgood⟩ := max_code (graphOf M) n
    rw [← hTcard]
    let S : List (List ℕ) := (allTuples M.length n).filter (fun l => decide (l ∈ T.image toList))
    have hsub : S.Sublist (allTuples M.length n) := List.filter_sublist
    have hSmem : S ∈ powerset (allTuples M.length n) := mem_powerset_iff.mpr hsub
    have hSnodup : S.Nodup := (nodup_allTuples M.length n).sublist hsub
    have hSlen : S.length = T.card := by
      have hfin : S.toFinset = T.image toList := by
        ext l
        simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        intro hl
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl
        exact toList_mem_allTuples x
      rw [← List.toFinset_card_of_nodup hSnodup, hfin,
        Finset.card_image_of_injective T toList_injective]
    have hSindep : isIndep M n S = true := by
      rw [isIndep_iff]
      intro u hu v hv
      simp only [S, List.mem_filter, decide_eq_true_eq] at hu hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu.2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv.2
      cases h : confusable M n (toList x) (toList y)
      · rfl
      · exact absurd ((confusable_toList_iff M n x y).mp h) (hTgood x hx y hy)
    rw [← hSlen]
    exact le_foldr_max hSmem hSindep

end OMA.P_shannon_capacity_computable_R1_H1

open OMA.P_shannon_capacity_computable_R1_H1 in
theorem OMA.solution : OMA.R_shannon_capacity_computable_R1.H1 := by
  unfold OMA.R_shannon_capacity_computable_R1.H1
  have hprim : Primrec₂ fun M k => indepPowAlgo M (k + 1) :=
    primrec_indepPowAlgo.comp Primrec.fst (Primrec.succ.comp Primrec.snd)
  have hEq : (fun (p : List (List Bool) × ℕ) =>
      OMA.S_shannon_capacity_computable.indepPow
        (OMA.S_shannon_capacity_computable.graphOf p.1) (p.2 + 1)) =
      (fun (p : List (List Bool) × ℕ) => indepPowAlgo p.1 (p.2 + 1)) := by
    funext p
    exact (indepPowAlgo_eq p.1 (p.2 + 1)).symm
  change Computable (fun (p : List (List Bool) × ℕ) =>
    OMA.S_shannon_capacity_computable.indepPow
      (OMA.S_shannon_capacity_computable.graphOf p.1) (p.2 + 1))
  rw [hEq]
  exact hprim.to_comp
