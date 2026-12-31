import OMAStatements.S_one_rule_srs_termination_decidable
import Mathlib

/-!
# Reduction to two semidecision problems on binary rules

Source: RTA problem 21, remark on monadic rules,
https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html.
Encode each letter n by 00, then n+1 ones, then 01. The decoder
synchronizes on 00 from every state. In particular, arbitrary strings
on either side of a redex need not be valid code.
-/

namespace OMA.R_one_rule_srs_termination_decidable_R1

open OMA.S_one_rule_srs_termination_decidable

/-- Uniform binary recoding, with unrestricted host words on both sides. -/
def H1 : Prop := ∃ E : List ℕ → List ℕ, Computable E ∧
    (∀ w, ∀ i ∈ E w, i ≤ 1) ∧
    ∀ l r, Terminates l r ↔ Terminates (E l) (E r)

/-- A recognizer for termination, required to be correct only on binary rules. -/
def H2 : Prop := ∃ P : List ℕ × List ℕ → Prop, REPred P ∧
    ∀ l r, (∀ i ∈ l ++ r, i ≤ 1) → (P (l, r) ↔ Terminates l r)

/-- Independently, a recognizer for nontermination on the same inputs. -/
def H3 : Prop := ∃ P : List ℕ × List ℕ → Prop, REPred P ∧
    ∀ l r, (∀ i ∈ l ++ r, i ≤ 1) → (P (l, r) ↔ ¬ Terminates l r)

lemma encode_computable :
    Computable (fun w : List ℕ =>
      w.flatMap (fun n => [0, 0, (1 : ℕ)] ++ List.replicate n 1 ++ [0, 1])) := by
  have hr : Primrec (fun n : ℕ => List.replicate n (1 : ℕ)) := by
    have h := Primrec.nat_rec₁ (f := fun _ : ℕ => fun w : List ℕ => 1 :: w) []
      (Primrec.list_cons.comp (Primrec.const 1) Primrec.snd)
    apply h.of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, ← ih]
  have hf : Primrec (fun n : ℕ => [0, 0, (1 : ℕ)] ++ List.replicate n 1 ++ [0, 1]) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) hr) (Primrec.const _)
  exact (Primrec.list_flatMap (g := fun _ n => [0, 0, (1 : ℕ)] ++ List.replicate n 1 ++ [0, 1])
    (Primrec.id (α := List ℕ)) (hf.comp Primrec.snd)).to_comp

/-- A decoder with the same decoded contexts for every nonempty replacement.
The five phases are idle, one zero, at least two zeros, the body of a frame,
and the zero immediately after its body. Only the final one emits a letter. -/
lemma context_decoder :
    ∃ D : List ℕ → List ℕ, ∀ x y : List ℕ, ∃ a b : List ℕ, ∀ w : List ℕ, w ≠ [] →
      D (x ++ w.flatMap (fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]) ++ y) =
        a ++ w ++ b := by
  let next : Fin 5 × ℕ → ℕ → Fin 5 × ℕ := fun s i =>
    if i = 0 then
      if s.1 = 0 then (1, 0) else if s.1 = 3 then (4, s.2) else (2, 0)
    else if i = 1 then
      if s.1 = 2 then (3, 0) else if s.1 = 3 then (3, s.2 + 1) else (0, 0)
    else (0, 0)
  let emit : Fin 5 × ℕ → ℕ → List ℕ := fun s i =>
    if s.1 = 4 ∧ i = 1 then [s.2] else []
  let read : List ℕ → Fin 5 × ℕ → List ℕ := fun w =>
    w.foldr (fun i f s => emit s i ++ f (next s i)) (fun _ => [])
  have cons (i w s) : read (i :: w) s = emit s i ++ read w (next s i) := by rfl
  have pre (x : List ℕ) (s : Fin 5 × ℕ) :
      ∃ a t, ∀ w, read (x ++ w) s = a ++ read w t := by
    induction x generalizing s with
    | nil => exact ⟨[], s, fun _ => rfl⟩
    | cons i x ih =>
      obtain ⟨a, t, ht⟩ := ih (next s i)
      refine ⟨emit s i ++ a, t, fun w => ?_⟩
      rw [List.cons_append, cons, ht, List.append_assoc]
  have reset (s : Fin 5 × ℕ) : next (next s 0) 0 = (2, 0) := by
    obtain ⟨i, n⟩ := s
    fin_cases i <;> rfl
  have body (n k : ℕ) (y : List ℕ) :
      read (List.replicate n 1 ++ 0 :: 1 :: y) (3, k) =
        (k + n) :: read y (0, 0) := by
    induction n generalizing k with
    | zero => rw [Nat.add_zero]; rfl
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, cons]
      change read (List.replicate n 1 ++ 0 :: 1 :: y) (3, k + 1) = _
      rw [ih, show k + 1 + n = k + n.succ by omega]
  let frame : ℕ → List ℕ := fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]
  have single (n : ℕ) (s : Fin 5 × ℕ) (y : List ℕ) :
      read (frame n ++ y) s = n :: read y (0, 0) := by
    simp only [frame, List.append_assoc, List.cons_append, List.nil_append]
    have silent (u) : emit u 0 = [] := by simp [emit]
    rw [cons, cons, reset, silent, silent, List.nil_append, List.nil_append]
    change read (List.replicate n 1 ++ 0 :: 1 :: y) (3, 0) = _
    rw [body, Nat.zero_add]
  have many (w y : List ℕ) :
      read (w.flatMap frame ++ y) (0, 0) = w ++ read y (0, 0) := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.flatMap_cons, List.append_assoc, single, ih, List.cons_append]
  refine ⟨fun w => read w (0, 0), fun x y => ?_⟩
  obtain ⟨a, t, ht⟩ := pre x (0, 0)
  refine ⟨a, read y (0, 0), fun w hw => ?_⟩
  cases w with
  | nil => contradiction
  | cons i w =>
    change read (x ++ (i :: w).flatMap frame ++ y) (0, 0) = _
    rw [List.append_assoc, ht, List.flatMap_cons, List.append_assoc, single, many,
      List.append_assoc, List.cons_append]

lemma empty_left (r : List ℕ) : ¬ Terminates [] r := by
  intro ht
  let f : ℕ → List ℕ := fun n => Nat.rec [] (fun _ w => w ++ r) n
  apply ht
  refine ⟨f, fun n => ⟨f n, [], ?_, ?_⟩⟩
  · simp
  · rw [List.append_nil]

lemma empty_right (l : List ℕ) (hl : l ≠ []) : Terminates l [] := by
  rintro ⟨f, hf⟩
  apply not_strictAnti_of_wellFoundedLT (fun n => (f n).length)
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨x, y, hx, hy⟩ := hf n
  rw [hx, hy]
  simp only [List.length_append, List.length_nil]
  have := List.length_pos_of_ne_nil hl
  omega

/-- Each infinite run can be transported step by step. The reverse transport
uses a single decoder for the entire run, even for words with malformed frames. -/
theorem H1_holds : H1 := by
  let frame : ℕ → List ℕ := fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]
  let E : List ℕ → List ℕ := fun w => w.flatMap frame
  refine ⟨E, encode_computable, ?_, ?_⟩
  · intro w i hi
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp hi
    simp [frame, List.mem_replicate] at hn
    omega
  intro l r
  have hom (x y : List ℕ) : E (x ++ y) = E x ++ E y := List.flatMap_append
  constructor
  · intro ht
    have hl : l ≠ [] := by
      rintro rfl
      exact empty_left r ht
    by_cases hr : r = []
    · subst r
      apply empty_right (E l)
      cases l with
      | nil => contradiction
      | cons i l => simp [E, frame]
    obtain ⟨D, hd⟩ := context_decoder
    rintro ⟨f, hf⟩
    apply ht
    refine ⟨fun n => D (f n), fun n => ?_⟩
    obtain ⟨x, y, hx, hy⟩ := hf n
    obtain ⟨a, b, hab⟩ := hd x y
    exact ⟨a, b, (congrArg D hx).trans (hab l hl), (congrArg D hy).trans (hab r hr)⟩
  · rintro ht ⟨f, hf⟩
    apply ht
    refine ⟨fun n => E (f n), fun n => ?_⟩
    obtain ⟨x, y, hx, hy⟩ := hf n
    exact ⟨E x, E y, by dsimp only; rw [hx, hom, hom], by dsimp only; rw [hy, hom, hom]⟩

/-- For the residual problems one can search just binary hosts. Projecting every
other symbol to 1 fixes the rule and carries any infinite run to a binary one. -/
lemma binary_hosts (l r : List ℕ) (hb : ∀ i ∈ l ++ r, i ≤ 1) :
    ¬ Terminates l r ↔ ∃ f : ℕ → List ℕ, (∀ n, ∀ i ∈ f n, i ≤ 1) ∧
      ∀ n, Step l r (f n) (f (n + 1)) := by
  classical
  unfold Terminates
  rw [not_not]
  constructor
  · rintro ⟨f, hf⟩
    let g := fun i : ℕ => min i 1
    have fix (w : List ℕ) (hw : ∀ i ∈ w, i ≤ 1) : w.map g = w := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [List.map_cons, ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)),
          show g i = i from min_eq_left (hw i (List.mem_cons_self))]
    have hl := fix l (fun i hi => hb i (List.mem_append_left _ hi))
    have hr := fix r (fun i hi => hb i (List.mem_append_right _ hi))
    refine ⟨fun n => (f n).map g, ?_, ?_⟩
    · intro n i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact min_le_right _ _
    · intro n
      obtain ⟨x, y, hx, hy⟩ := hf n
      refine ⟨x.map g, y.map g, ?_, ?_⟩
      · simp only [hx, List.map_append, hl]
      · simp only [hy, List.map_append, hr]
  · rintro ⟨f, _, hf⟩
    exact ⟨f, hf⟩

/-- Each of the two remaining conditions is necessary as well. -/
lemma necessary (h : ComputablePred fun p : List ℕ × List ℕ => Terminates p.1 p.2) :
    H2 ∧ H3 := by
  exact ⟨⟨_, h.to_re, fun _ _ _ => Iff.rfl⟩, ⟨_, h.not.to_re, fun _ _ _ => Iff.rfl⟩⟩

lemma re_preimage {P : List ℕ × List ℕ → Prop} (h : REPred P)
    {E : List ℕ → List ℕ} (he : Computable E) :
    REPred (fun p : List ℕ × List ℕ => P (E p.1, E p.2)) := by
  unfold REPred at *
  exact h.comp ((he.comp Computable.fst).pair (he.comp Computable.snd))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_one_rule_srs_termination_decidable.main := by
  classical
  rintro ⟨E, he, hb, ht⟩ ⟨P, hp, hp'⟩ ⟨Q, hq, hq'⟩
  have hbin (l r : List ℕ) : ∀ i ∈ E l ++ E r, i ≤ 1 := by
    intro i hi
    exact (List.mem_append.mp hi).elim (hb l i) (hb r i)
  apply ComputablePred.computable_iff_re_compl_re.mpr
  constructor
  · exact (re_preimage hp he).of_eq fun p =>
      (hp' _ _ (hbin p.1 p.2)).trans (ht _ _).symm
  · exact (re_preimage hq he).of_eq fun p =>
      (hq' _ _ (hbin p.1 p.2)).trans (not_congr (ht _ _).symm)

end OMA.R_one_rule_srs_termination_decidable_R1
