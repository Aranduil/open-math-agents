import OMAStatements.S_two_rule_termination
import Mathlib

/-!
# Two-rule termination with binary, nonempty sides

Source: https://arxiv.org/abs/2608.19397, §5.2, Open Problem 13 (two-rule termination).
Credit: @kumagi. The frame reader is adapted from #420015, the one-rule case.
Here a trailing 00 is shared with the next frame. This allows an erasing
rule to be simulated alongside other rules, with one step for each step.
-/

namespace OMA.R_two_rule_termination_R1

open OMA.S_two_rule_termination

/-- A single computable recoding for arbitrary finite lists of rules.
The two copies of 00 may overlap, as they do for an empty source word. -/
def H1 : Prop := ∃ E : List ℕ → List ℕ, Computable E ∧
    (∀ w, (∀ i ∈ E w, i ≤ 1) ∧ (∃ a, E w = [0, 0] ++ a) ∧ (∃ b, E w = b ++ [0, 0])) ∧
    ∀ rs : List (List ℕ × List ℕ),
      Terminates rs ↔ Terminates (rs.map fun p => (E p.1, E p.2))

/-- Recognize termination when all four words are binary and start and end in 00. -/
def H2 : Prop := ∃ P : (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop, REPred P ∧
    ∀ l r u v : List ℕ,
      (∀ w ∈ [l, r, u, v], (∀ i ∈ w, i ≤ 1) ∧ (∃ a, w = [0, 0] ++ a) ∧
        (∃ b, w = b ++ [0, 0])) →
      (P ((l, r), (u, v)) ↔ Terminates [(l, r), (u, v)])

/-- Recognize nontermination on the same domain. -/
def H3 : Prop := ∃ P : (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop, REPred P ∧
    ∀ l r u v : List ℕ,
      (∀ w ∈ [l, r, u, v], (∀ i ∈ w, i ≤ 1) ∧ (∃ a, w = [0, 0] ++ a) ∧
        (∃ b, w = b ++ [0, 0])) →
      (P ((l, r), (u, v)) ↔ ¬ Terminates [(l, r), (u, v)])

lemma frames_computable :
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

/-- A decoder with the same decoded contexts for all replacements,
including the empty one.
The five phases are idle, one zero, at least two zeros, the body of a frame,
and the zero immediately after its body. Only the final one emits a letter. -/
lemma context_decoder :
    ∃ D : List ℕ → List ℕ,
      (∀ w : List ℕ, D (w.flatMap (fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]) ++
        [0, 0]) = w) ∧
      ∀ x y : List ℕ, ∃ a b : List ℕ, ∀ w : List ℕ,
      D (x ++ (w.flatMap (fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]) ++ [0, 0]) ++ y) =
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
  have many (w y : List ℕ) (s : Fin 5 × ℕ) :
      read (w.flatMap frame ++ 0 :: 0 :: y) s = w ++ read y (2, 0) := by
    induction w generalizing s with
    | nil =>
      change read (0 :: 0 :: y) s = read y (2, 0)
      have silent (u) : emit u 0 = [] := by simp [emit]
      rw [cons, cons, reset, silent, silent, List.nil_append, List.nil_append]
    | cons i w ih => rw [List.flatMap_cons, List.append_assoc, single, ih, List.cons_append]
  refine ⟨fun w => read w (0, 0), ?_, fun x y => ?_⟩
  · intro w
    exact (many w [] (0, 0)).trans (List.append_nil w)
  obtain ⟨a, t, ht⟩ := pre x (0, 0)
  refine ⟨a, read y (2, 0), fun w => ?_⟩
  change read (x ++ (w.flatMap frame ++ [0, 0]) ++ y) (0, 0) = _
  rw [List.append_assoc, ht, List.append_assoc, List.append_assoc]
  exact congrArg (a ++ ·) (many w y t)

/-- Simultaneous graph retraction for every list of rules. Even a
replacement by the empty word leaves the shared boundary in place. -/
lemma step_retraction :
    ∃ E D : List ℕ → List ℕ, Computable E ∧ Function.LeftInverse D E ∧
      (∀ w, (∀ i ∈ E w, i ≤ 1) ∧ (∃ a, E w = [0, 0] ++ a) ∧ (∃ b, E w = b ++ [0, 0])) ∧
      ∀ rs : List (List ℕ × List ℕ),
        let cs := rs.map fun p => (E p.1, E p.2)
        (∀ s t, Step rs s t → Step cs (E s) (E t)) ∧
        (∀ s t, Step cs s t → Step rs (D s) (D t)) := by
  let frame : ℕ → List ℕ := fun n => [0, 0, 1] ++ List.replicate n 1 ++ [0, 1]
  let F := fun w : List ℕ => w.flatMap frame
  let E := fun w => F w ++ [0, 0]
  have startsWithZeros (y) : ∃ b, E y = [0, 0] ++ b := by
    cases y with
    | nil => exact ⟨[], rfl⟩
    | cons i y =>
      exact ⟨1 :: ((List.replicate i 1 ++ [0, 1]) ++ F y) ++ [0, 0], rfl⟩
  have binary (w) : ∀ i ∈ E w, i ≤ 1 := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp h
      simp [frame, List.mem_replicate] at hn
      omega
    · simp at h
      omega
  have decomp (x y : List ℕ) : ∃ a b, ∀ w : List ℕ, E (x ++ w ++ y) = a ++ E w ++ b := by
    obtain ⟨b, hb⟩ := startsWithZeros y
    refine ⟨F x, b, fun w => ?_⟩
    have hF (s t) : F (s ++ t) = F s ++ F t := List.flatMap_append
    unfold E at hb ⊢
    rw [hF, hF]
    simp only [List.append_assoc, hb]
  obtain ⟨D, hd, hc⟩ := context_decoder
  refine ⟨E, D, Computable.list_append.comp frames_computable (Computable.const [0, 0]), hd,
    fun w => ⟨binary w, startsWithZeros w, F w, rfl⟩, ?_⟩
  intro rs cs
  constructor
  · rintro s t ⟨x, y, p, hp, rfl, rfl⟩
    obtain ⟨a, b, hab⟩ := decomp x y
    refine ⟨a, b, (E p.1, E p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hab p.1, hab p.2⟩
  · rintro s t ⟨x, y, p, hp, rfl, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, b, hab⟩ := hc x y
    exact ⟨a, b, q, hq, hab q.1, hab q.2⟩

/-- The same maps preserve and reflect infinite runs from each specified
input. Decoding a run from an encoded input starts at exactly that input. -/
lemma runs_from_iff {rs cs : List (List ℕ × List ℕ)} {E D : List ℕ → List ℕ}
    (inv : Function.LeftInverse D E) (forward : ∀ s t, Step rs s t → Step cs (E s) (E t))
    (backward : ∀ s t, Step cs s t → Step rs (D s) (D t)) (w : List ℕ) :
    (∃ f : ℕ → List ℕ, f 0 = w ∧ ∀ n, Step rs (f n) (f (n + 1))) ↔
    (∃ f : ℕ → List ℕ, f 0 = E w ∧ ∀ n, Step cs (f n) (f (n + 1))) := by
  constructor
  · rintro ⟨f, h, hf⟩
    exact ⟨fun n => E (f n), congrArg E h, fun n => forward _ _ (hf n)⟩
  · rintro ⟨f, h, hf⟩
    exact ⟨fun n => D (f n), (congrArg D h).trans (inv w), fun n => backward _ _ (hf n)⟩

lemma termination_transfer (rs cs : List (List ℕ × List ℕ)) (f : List ℕ → List ℕ)
    (hf : ∀ s t, Step rs s t → Step cs (f s) (f t)) (h : Terminates cs) : Terminates rs := by
  rintro ⟨w, hw⟩
  exact h ⟨fun n => f (w n), fun n => hf _ _ (hw n)⟩

theorem H1_holds : H1 := by
  obtain ⟨E, D, he, _, hb, h⟩ := step_retraction
  exact ⟨E, he, hb, fun rs =>
    ⟨termination_transfer _ _ D (h rs).2, termination_transfer _ _ E (h rs).1⟩⟩

/-- The recognizers are necessary too, by running the global decider. -/
lemma necessary (h : ComputablePred fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
    Terminates [p.1, p.2]) : H2 ∧ H3 := by
  exact ⟨⟨_, h.to_re, fun _ _ _ _ _ => Iff.rfl⟩,
    ⟨_, h.not.to_re, fun _ _ _ _ _ => Iff.rfl⟩⟩

lemma re_preimage {P : (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop} (h : REPred P)
    {E : List ℕ → List ℕ} (he : Computable E) :
    REPred (fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
      P ((E p.1.1, E p.1.2), (E p.2.1, E p.2.2))) := by
  have hr : Computable (fun r : List ℕ × List ℕ => (E r.1, E r.2)) :=
    (he.comp Computable.fst).pair (he.comp Computable.snd)
  unfold REPred at *
  exact h.comp ((hr.comp Computable.fst).pair (hr.comp Computable.snd))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_two_rule_termination.main := by
  classical
  rintro ⟨E, he, hb, ht⟩ ⟨P, hp, hp'⟩ ⟨Q, hq, hq'⟩
  have hbin (l r u v : List ℕ) : ∀ w ∈ [E l, E r, E u, E v],
      (∀ i ∈ w, i ≤ 1) ∧ (∃ a, w = [0, 0] ++ a) ∧ (∃ b, w = b ++ [0, 0]) := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl | rfl | rfl <;> apply hb
  apply ComputablePred.computable_iff_re_compl_re.mpr
  constructor
  · apply (re_preimage hp he).of_eq
    rintro ⟨⟨l, r⟩, u, v⟩
    exact (hp' _ _ _ _ (hbin l r u v)).trans (ht [(l, r), (u, v)]).symm
  · apply (re_preimage hq he).of_eq
    rintro ⟨⟨l, r⟩, u, v⟩
    exact (hq' _ _ _ _ (hbin l r u v)).trans (not_congr (ht [(l, r), (u, v)]).symm)

end OMA.R_two_rule_termination_R1
