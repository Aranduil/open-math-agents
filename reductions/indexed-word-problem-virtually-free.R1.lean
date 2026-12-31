import OMAStatements.S_indexed_word_problem_virtually_free
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Tactic.Choose
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.List.Basic

-- Reduction indexed-word-problem-virtually-free.R1
-- Credit: @winsid96
-- Source: https://arxiv.org/pdf/2609.13871#page=25, §5.1
-- Context-free classification: https://arxiv.org/abs/1202.3276

/-!
# Replacement words in indexed derivations

H1 asks for K alternative terminal words per successful run, with K
uniform but the words arbitrary. It suffices to find one such run for
each word in the word problem. There is no bound on stack height.

The main point of the reduction is that even these varying lists imply
a single finite context-free grammar. Each replacement has a group value.
There is a stage of closure under short products at which none of the
K values first appears. Cancellation then keeps every symbol of the
run within that finite stage. The converse uses only expand rules.

The existence of the bound for indexed word problems remains open.
H2 isolates the known context-free classification.
-/

namespace OMA.R_indexed_word_problem_virtually_free_R1

open OMA.S_indexed_word_problem_virtually_free Relation

variable {T N F : Type} {G : Type*} [Group G]

/-- A bound on the number of replacement words, with no length bound.
Use one grammar. For each accepted word we may choose a fresh list of
K words and a derivation. Every symbol occurring before a step must
be able to derive at least one listed word on its own, with its stack. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (gen : Fin n → G),
    Subgroup.closure (Set.range gen) = ⊤ → IsIndexedLanguage (wordProblem gen) →
    ∃ (N F : Type) (_ : Fintype N) (_ : Fintype F) (S : N)
      (E : Set (N × List ((Fin n ⊕ Fin n) ⊕ N))) (P : Set (N × N × F))
      (Q : Set (N × F × List ((Fin n ⊕ Fin n) ⊕ N))) (K : ℕ),
      E.Finite ∧ P.Finite ∧ Q.Finite ∧
      (∀ w, ReflTransGen (IndexedStep E P Q) [Sum.inr (S, [])] (w.map Sum.inl) →
        w ∈ wordProblem gen) ∧
      ∀ w ∈ wordProblem gen, ∃ d : Fin K → List (Fin n ⊕ Fin n),
        ReflTransGen (fun a b => IndexedStep E P Q a b ∧
          ∀ x ∈ a, ∃ i, ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl))
          [Sum.inr (S, [])] (w.map Sum.inl)

/-- The context-free case of the classification (Muller–Schupp,
Dunwoody), for a grammar with finitely many nonterminals. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (gen : Fin n → G),
    Subgroup.closure (Set.range gen) = ⊤ →
    (∃ g : ContextFreeGrammar (Fin n ⊕ Fin n), Finite g.NT ∧
      ∀ w, w ∈ g.language ↔ w ∈ wordProblem gen) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

/-- One finite set works for every choice of K group elements. For each
choice there is a smaller set closed under all short products which
land in that choice. -/
lemma product_gap [Fintype T] (f : T → G) (B K : ℕ) :
    ∃ S : Set G, S.Finite ∧ 1 ∈ S ∧ ∀ d : Fin K → G,
      ∃ U : Set G, U ⊆ S ∧ (∀ t, f t ∈ U) ∧
        ∀ l : List G, l.length ≤ B → (∀ x ∈ l, x ∈ U) →
          l.prod ∈ Set.range d → l.prod ∈ U := by
  classical
  let grow (A : Set G) : Set G :=
    A ∪ (fun l : List A => (l.map Subtype.val).prod) '' {l | l.length ≤ B}
  let s : ℕ → Set G := Nat.rec (insert 1 (Set.range f)) (fun _ A => grow A)
  have mono : Monotone s := monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  have small (n) : (s n).Finite := by
    induction n with
    | zero => exact (Set.finite_range f).insert 1
    | succ n ih =>
      exact ih.union ((@List.finite_length_le ↥(s n) ih B).image
        (fun l : List ↥(s n) => (l.map Subtype.val).prod))
  refine ⟨s K, small K, mono (Nat.zero_le K) (Set.mem_insert _ _), fun d => ?_⟩
  have gap : ∃ n ≤ K, ∀ j, d j ∈ s (n + 1) → d j ∈ s n := by
    apply Classical.byContradiction
    intro h
    push Not at h
    choose pick new old using fun i : Fin (K + 1) => h i.val (by omega)
    have ordered {i j : Fin (K + 1)} (lt : i < j) : pick i ≠ pick j := by
      intro eq
      apply old j
      rw [← eq]
      exact mono (show i.val + 1 ≤ j.val from lt) (new i)
    have inj : Function.Injective pick := by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun gt => ordered gt eq.symm)
        (le_of_not_gt fun gt => ordered gt eq)
    simpa using Fintype.card_le_of_injective pick inj
  obtain ⟨n, hn, closed⟩ := gap
  refine ⟨s n, mono hn, fun t => mono (Nat.zero_le n) (Or.inr ⟨t, rfl⟩), ?_⟩
  rintro l len inside ⟨j, eq⟩
  rw [← eq]
  apply closed
  rw [eq]
  refine Or.inr ⟨l.attachWith (· ∈ s n) inside, ?_, ?_⟩
  · change (l.attachWith (· ∈ s n) inside).length ≤ B
    simpa using len
  · exact congrArg List.prod (List.attachWith_map_subtype_val inside)

/-- The rules are all equations with at most B factors in a finite
dictionary. Including more equations than a given run used is safe
because every rule preserves the ordered group product. -/
lemma dictionary [Fintype T] (f : T → G) (B : ℕ)
    (S : Set G) (hs : S.Finite) (one : 1 ∈ S) :
    ∃ g : ContextFreeGrammar T, Finite g.NT ∧
      (∀ w ∈ g.language, (w.map f).prod = 1) ∧
      ∃ (tag : G → g.NT) (val : Symbol T g.NT → G),
        g.initial = tag 1 ∧ (∀ t, val (.terminal t) = f t) ∧
        (∀ x ∈ S, val (.nonterminal (tag x)) = x) ∧
        ∀ (x : G) (l : List (Symbol T g.NT)), x ∈ S → l.length ≤ B →
          (l.map val).prod = x → (⟨tag x, l⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
  classical
  let _ : Fintype S := hs.fintype
  let I := Fin (Fintype.card S)
  let e : S ≃ I := Fintype.equivFin S
  let tag (x : G) := if h : x ∈ S then e ⟨x, h⟩ else e ⟨1, one⟩
  let val : Symbol T I → G := fun
    | .terminal t => f t
    | .nonterminal a => (e.symm a).val
  have named (x) (hx : x ∈ S) : val (.nonterminal (tag x)) = x := by
    simp [tag, hx, val]
  let R : Set (ContextFreeRule T I) :=
    {r | r.output.length ≤ B ∧ (r.output.map val).prod = val (.nonterminal r.input)}
  have fin : R.Finite := by
    have h := (Set.finite_univ (α := I)).prod (List.finite_length_le (Symbol T I) B)
    apply (h.image (fun p => (⟨p.1, p.2⟩ : ContextFreeRule T I))).subset
    exact fun r hr => ⟨(r.input, r.output), ⟨Set.mem_univ _, hr.1⟩, rfl⟩
  let g : ContextFreeGrammar T := ⟨I, tag 1, fin.toFinset⟩
  refine ⟨g, inferInstanceAs (Finite I), ?_, tag, val, rfl, fun _ => rfl, named, ?_⟩
  · intro w hw
    have invariant {u v} (step : g.Produces u v) :
        (v.map val).prod = (u.map val).prod := by
      obtain ⟨r, hr, rule⟩ := step
      have eq := (show r ∈ R from fin.mem_toFinset.mp hr).2
      obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp rule
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, eq]
    have keep {v} (h : g.Generates v) : (v.map val).prod = 1 := by
      change ReflTransGen g.Produces [Symbol.nonterminal (tag 1)] v at h
      induction h with
      | refl => simpa only [List.map_singleton, List.prod_singleton] using named 1 one
      | tail _ step ih => exact (invariant step).trans ih
    have h := keep (v := w.map Symbol.terminal) hw
    rw [List.map_map] at h
    exact h
  · intro x l hx len eq
    exact fin.mem_toFinset.mpr ⟨len, eq.trans (named x hx).symm⟩

variable {E : Set (N × List (T ⊕ N))} {P : Set (N × N × F)}
  {Q : Set (N × F × List (T ⊕ N))}

/-- Each rule replaces a single stacked nonterminal. The length bound
is independent of the stack and both surrounding strings. -/
lemma width (he : E.Finite) (hq : Q.Finite) :
    ∃ B : ℕ, ∀ a b, IndexedStep E P Q a b →
      ∃ p q x r, a = p ++ [Sum.inr x] ++ q ∧ b = p ++ r ++ q ∧ r.length ≤ B := by
  obtain ⟨u, hu⟩ := (he.image fun z => z.2.length).bddAbove
  obtain ⟨v, hv⟩ := (hq.image fun z => z.2.2.length).bddAbove
  refine ⟨u + v + 1, ?_⟩
  rintro a b ⟨p, q, A, σ, ha, rule⟩
  refine ⟨p, q, (A, σ), ?_⟩
  rcases rule with ⟨α, h, rfl⟩ | ⟨D, f, _, rfl⟩ | ⟨f, τ, α, _, h, rfl⟩
  · have le : α.length ≤ u := hu ⟨(A, α), h, rfl⟩
    exact ⟨attach σ α, by simpa using ha, rfl, by simp only [attach, List.length_map]; omega⟩
  · exact ⟨[Sum.inr (D, f :: σ)], by simpa using ha, by simp, by simp⟩
  · have le : α.length ≤ v := hv ⟨(A, f, α), h, rfl⟩
    exact ⟨attach τ α, by simpa using ha, rfl, by simp only [attach, List.length_map]; omega⟩

lemma surround {a b} (h : ReflTransGen (IndexedStep E P Q) a b) (l r) :
    ReflTransGen (IndexedStep E P Q) (l ++ a ++ r) (l ++ b ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    apply ih.tail
    obtain ⟨p, q, A, σ, ha, rule⟩ := step
    refine ⟨l ++ p, q ++ r, A, σ, by simp [ha], ?_⟩
    rcases rule with ⟨α, h, rfl⟩ | ⟨D, f, h, rfl⟩ | ⟨f, τ, α, eq, h, rfl⟩
    · exact Or.inl ⟨α, h, by simp⟩
    · exact Or.inr (Or.inl ⟨D, f, h, by simp⟩)
    · exact Or.inr (Or.inr ⟨f, τ, α, eq, h, by simp⟩)

/-- If each symbol can derive its assigned word, we may do all the
replacements in sequence, without changing any neighboring stack. -/
lemma finish_form (v : T ⊕ (N × List F) → List T) (a)
    (ok : ∀ x ∈ a, ReflTransGen (IndexedStep E P Q) [x] ((v x).map Sum.inl)) :
    ReflTransGen (IndexedStep E P Q) a ((a.flatMap v).map Sum.inl) := by
  induction a with
  | nil => exact .refl
  | cons x a ih =>
    have first := surround (ok x (by simp)) [] a
    have rest := surround (ih fun y hy => ok y (by simp [hy])) ((v x).map Sum.inl) []
    simp only [List.nil_append, List.append_nil] at first rest
    simpa only [List.flatMap_cons, List.map_append, List.singleton_append] using first.trans rest

lemma value_of_form (f : T → G) (v : T ⊕ (N × List F) → List T)
    (a : List (T ⊕ (N × List F))) :
    (a.map fun x => ((v x).map f).prod).prod = ((a.flatMap v).map f).prod := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.map_cons, List.prod_cons, List.flatMap_cons,
      List.map_append, List.prod_append, ih]

/-- Assign one terminal yield to each symbol used in the run. Every
intermediate form then has product one. Alternative completions need
only be valid in the original grammar, outside the selected run. -/
lemma balance {S : N} {K : ℕ} (d : Fin K → List T) (f : T → G)
    (sound : ∀ w : List T, ReflTransGen (IndexedStep E P Q) [Sum.inr (S, [])] (w.map Sum.inl) →
      (w.map f).prod = 1) :
    let R := fun a b => IndexedStep E P Q a b ∧
      ∀ x ∈ a, ∃ i, ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl)
    ∃ V : T ⊕ (N × List F) → G, (∀ t, V (.inl t) = f t) ∧
      ∀ a, ReflTransGen R [Sum.inr (S, [])] a →
        (∃ w : List T, ReflTransGen R a (w.map Sum.inl)) →
        (a.map V).prod = 1 ∧
          ∀ x, Sum.inr x ∈ a → V (.inr x) ∈ Set.range (fun i => ((d i).map f).prod) := by
  classical
  intro R
  let good (x : T ⊕ (N × List F)) (i : Fin K) :=
    ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl)
  let v : T ⊕ (N × List F) → List T := fun
    | .inl t => [t]
    | .inr y => if h : ∃ i, good (.inr y) i then d h.choose else []
  refine ⟨fun x => ((v x).map f).prod, fun t => by simp [v], ?_⟩
  rintro a reach ⟨w, suffix⟩
  have used (x) (hx : Sum.inr x ∈ a) : ∃ i, good (.inr x) i := by
    rcases ReflTransGen.cases_head suffix with eq | ⟨b, step, _⟩
    · simp [eq] at hx
    exact step.2 _ hx
  constructor
  · have complete : ∀ x ∈ a, ReflTransGen (IndexedStep E P Q) [x] ((v x).map Sum.inl) := by
      rintro (t | x) hx
      · exact .refl
      · simp only [v, dif_pos (used x hx)]
        exact (used x hx).choose_spec
    rw [value_of_form]
    exact sound _ ((ReflTransGen.mono (show R ≤ IndexedStep E P Q from
      fun _ _ h => h.1) _ _ reach).trans (finish_form v a complete))
  · intro x hx
    exact ⟨(used x hx).choose, by simp only [v, dif_pos (used x hx)]⟩

/-- Read an accepting run backwards. Once every child lies in U,
cancellation identifies the parent's value with their product.
The choice of U prevents this product from escaping U. -/
lemma transfer {X : Type} (R : List (T ⊕ X) → List (T ⊕ X) → Prop)
    (B : ℕ) (shape : ∀ a b, R a b →
      ∃ p q x r, a = p ++ [Sum.inr x] ++ q ∧ b = p ++ r ++ q ∧ r.length ≤ B)
    (V : T ⊕ X → G) (D U : Set G)
    (base : ∀ t, V (.inl t) ∈ U)
    (closed : ∀ l : List G, l.length ≤ B → (∀ x ∈ l, x ∈ U) → l.prod ∈ D → l.prod ∈ U)
    (g : ContextFreeGrammar T) (tag : G → g.NT) (val : Symbol T g.NT → G)
    (init : g.initial = tag 1)
    (letter : ∀ t, val (.terminal t) = V (.inl t))
    (named : ∀ x ∈ U, val (.nonterminal (tag x)) = x)
    (rules : ∀ x (l : List (Symbol T g.NT)), x ∈ U → l.length ≤ B →
      (l.map val).prod = x → (⟨tag x, l⟩ : ContextFreeRule T g.NT) ∈ g.rules)
    (s : X) (w : List T)
    (values : ∀ a, ReflTransGen R [Sum.inr s] a → (∃ z : List T, ReflTransGen R a (z.map Sum.inl)) →
      (a.map V).prod = 1 ∧ ∀ x, Sum.inr x ∈ a → V (.inr x) ∈ D)
    (run : ReflTransGen R [Sum.inr s] (w.map Sum.inl)) : w ∈ g.language := by
  let code : T ⊕ X → Symbol T g.NT := fun
    | .inl t => .terminal t
    | .inr x => .nonterminal (tag (V (.inr x)))
  have back {a} (suffix : ReflTransGen R a (w.map Sum.inl))
      (reach : ReflTransGen R [Sum.inr s] a) :
      (∀ x ∈ a, V x ∈ U) ∧ g.Derives (a.map code) (w.map Symbol.terminal) := by
    induction suffix using ReflTransGen.head_induction_on with
    | refl =>
      constructor
      · intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact base t
      · rw [List.map_map]
        exact ReflTransGen.refl
    | @head a b step tail ih =>
      have rb := reach.tail step
      obtain ⟨inside, rest⟩ := ih rb
      obtain ⟨ha, allowed⟩ := values a reach ⟨w, tail.head step⟩
      have hb := (values b rb ⟨w, tail⟩).1
      obtain ⟨p, q, x, r, rfl, rfl, len⟩ := shape a b step
      have prod : (r.map V).prod = V (.inr x) := by
        have eq := hb.trans ha.symm
        simp only [List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, mul_left_inj, mul_right_inj] at eq
        exact eq
      have child (y) (hy : y ∈ r) : V y ∈ U := inside y (by simp [hy])
      have parent : V (.inr x) ∈ U := by
        rw [← prod]
        apply closed _ (by simpa using len)
        · intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact child y hy
        · rw [prod]
          exact allowed x (by simp)
      constructor
      · intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with (h | rfl) | h
        · exact inside _ (by simp [h])
        · exact parent
        · exact inside _ (by simp [h])
      · have matchVal : (r.map code).map val = r.map V := by
          rw [List.map_map]
          apply List.map_congr_left
          rintro (t | y) hy
          · exact letter t
          · exact named _ (child _ hy)
        have mem := rules _ (r.map code) parent (by simpa using len) (by rw [matchVal, prod])
        apply ReflTransGen.head _ rest
        rw [List.map_append, List.map_append, List.map_singleton]
        exact ⟨_, mem, ContextFreeRule.rewrites_iff.mpr
          ⟨p.map code, q.map code, rfl, by simp only [List.map_append]⟩⟩
  have unit : V (.inr s) = 1 := by
    simpa only [List.map_singleton, List.prod_singleton] using
      (values _ .refl ⟨w, run⟩).1
  have h := (back run .refl).2
  change g.Derives [.nonterminal (tag (V (.inr s)))] _ at h
  rw [unit, ← init] at h
  exact h

/-- Replacements may depend on the word. The grammar constructed
here depends only on the original width, K and the terminal values. -/
lemma collapse [Fintype T] (f : T → G) (S : N)
    (he : E.Finite) (hq : Q.Finite) (K : ℕ)
    (sound : ∀ w : List T, ReflTransGen (IndexedStep E P Q) [Sum.inr (S, [])]
      (w.map Sum.inl) → (w.map f).prod = 1)
    (cover : ∀ w : List T, (w.map f).prod = 1 → ∃ d : Fin K → List T,
      ReflTransGen (fun a b => IndexedStep E P Q a b ∧
        ∀ x ∈ a, ∃ i, ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl))
        [Sum.inr (S, [])] (w.map Sum.inl)) :
    ∃ g : ContextFreeGrammar T, Finite g.NT ∧
      ∀ w, w ∈ g.language ↔ (w.map f).prod = 1 := by
  obtain ⟨B, shape⟩ := width (P := P) he hq
  obtain ⟨A, fin, one, gap⟩ := product_gap f B K
  obtain ⟨g, small, safe, tag, val, init, letter, named, rules⟩ :=
    dictionary f B A fin one
  refine ⟨g, small, fun w => ⟨safe w, ?_⟩⟩
  intro hw
  obtain ⟨d, run⟩ := cover w hw
  let D (i) := ((d i).map f).prod
  obtain ⟨U, sub, base, closed⟩ := gap D
  obtain ⟨V, vt, values⟩ := balance d f sound
  let R := fun a b => IndexedStep E P Q a b ∧
    ∀ x ∈ a, ∃ i, ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl)
  exact transfer R B (fun a b h => shape a b h.1) V (Set.range D) U
    (fun t => (vt t).symm ▸ base t) closed g tag val init
    (fun t => (letter t).trans (vt t).symm) (fun x hx => named x (sub hx))
    (fun x l hx => rules x l (sub hx)) (S, []) w values run

/-- Terminalize a list of productive symbols in the ordinary grammar. -/
lemma finish_cfg (g : ContextFreeGrammar T) (a : List (Symbol T g.NT))
    (h : ∀ x ∈ a, ∃ z : List T, g.Derives [x] (z.map Symbol.terminal)) :
    ∃ w : List T, g.Derives a (w.map Symbol.terminal) := by
  induction a with
  | nil => exact ⟨[], ReflTransGen.refl⟩
  | cons x a ih =>
    obtain ⟨u, hu⟩ := h x (by simp)
    obtain ⟨v, hv⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨u ++ v, ?_⟩
    rw [List.map_append]
    exact (hu.append_right a).trans (hv.append_left _)

/-- Every symbol along a successful context-free derivation is productive.
No assumption that the grammar was reduced is necessary. -/
lemma useful (g : ContextFreeGrammar T) {a} {w : List T}
    (h : g.Derives a (w.map Symbol.terminal)) :
    ∀ x ∈ a, ∃ z : List T, g.Derives [x] (z.map Symbol.terminal) := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨[t], ReflTransGen.refl⟩
  | head step _ ih =>
    obtain ⟨r, hr, hrw⟩ := step
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrw
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hp | rfl) | hq
    · exact ih _ (by simp [hp])
    · obtain ⟨z, hz⟩ := finish_cfg g r.output (fun y hy => ih y (by simp [hy]))
      exact ⟨z, ReflTransGen.head ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hz⟩
    · exact ih _ (by simp [hq])

/-- Conversely, any ordinary finite grammar has a single list of
replacement words working for all runs that end in terminals.
Use expand rules only, and read back by forgetting the stacks. -/
lemma ordinary [Fintype T] (g : ContextFreeGrammar T) [Finite g.NT] :
    ∃ (N F : Type) (_ : Fintype N) (_ : Fintype F) (S : N)
      (E : Set (N × List (T ⊕ N))) (P : Set (N × N × F))
      (Q : Set (N × F × List (T ⊕ N))) (K : ℕ),
      E.Finite ∧ P.Finite ∧ Q.Finite ∧
      (∀ w : List T, ReflTransGen (IndexedStep E P Q) [Sum.inr (S, [])] (w.map Sum.inl) →
        w ∈ g.language) ∧
      ∀ w ∈ g.language, ∃ d : Fin K → List T,
        ReflTransGen (fun a b => IndexedStep E P Q a b ∧
          ∀ x ∈ a, ∃ i, ReflTransGen (IndexedStep E P Q) [x] ((d i).map Sum.inl))
          [Sum.inr (S, [])] (w.map Sum.inl) := by
  classical
  let _ := Fintype.ofFinite g.NT
  let plain : Symbol T g.NT → T ⊕ g.NT := fun
    | .terminal t => .inl t
    | .nonterminal x => .inr x
  let put : Symbol T g.NT → T ⊕ (g.NT × List Unit) := fun
    | .terminal t => .inl t
    | .nonterminal x => .inr (x, [])
  let read : T ⊕ (g.NT × List Unit) → Symbol T g.NT := fun
    | .inl t => .terminal t
    | .inr y => .nonterminal y.1
  let rule (r : ContextFreeRule T g.NT) := (r.input, r.output.map plain)
  let E := rule '' (g.rules : Set (ContextFreeRule T g.NT))
  let I := IndexedStep E (∅ : Set (g.NT × g.NT × Unit)) ∅
  have forget {a b} (step : I a b) : g.Produces (a.map read) (b.map read) := by
    obtain ⟨p, q, x, σ, rfl, step⟩ := step
    rcases step with ⟨l, ⟨r, hr, eq⟩, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
    · change (r.input, r.output.map plain) = (x, l) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have strip : (attach σ (r.output.map plain)).map read = r.output := by
        unfold attach
        rw [List.map_map, List.map_map]
        refine Eq.trans ?_ (List.map_id r.output)
        apply List.map_congr_left
        intro z _
        cases z <;> rfl
      refine ⟨r, hr, ContextFreeRule.rewrites_iff.mpr ⟨p.map read, q.map read, ?_, ?_⟩⟩
      · simp [read]
      · simp only [List.map_append, strip]
    · exact False.elim h
    · exact False.elim h
  have lift {a b} (step : g.Produces a b) : I (a.map put) (b.map put) := by
    obtain ⟨r, hr, rw⟩ := step
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp rw
    have label : attach ([] : List Unit) (r.output.map plain) = r.output.map put := by
      unfold attach
      rw [List.map_map]
      apply List.map_congr_left
      intro z _
      cases z <;> rfl
    refine ⟨p.map put, q.map put, r.input, [], by simp [put], Or.inl ?_⟩
    exact ⟨r.output.map plain, ⟨r, hr, rfl⟩, by simp only [List.map_append, label]⟩
  let yields (x : Symbol T g.NT) (w : List T) := g.Derives [x] (w.map Symbol.terminal)
  let pick (x) := if h : ∃ z, yields x z then h.choose else []
  let e := Fintype.equivFin (Symbol T g.NT)
  let d := pick ∘ e.symm
  refine ⟨g.NT, Unit, inferInstance, inferInstance, g.initial, E, ∅, ∅,
    Fintype.card (Symbol T g.NT), g.rules.finite_toSet.image rule,
    Set.finite_empty, Set.finite_empty, ?_, ?_⟩
  · intro w h
    have mapped : g.Derives ([Sum.inr (g.initial, [])].map read) ((w.map Sum.inl).map read) :=
      ReflTransGen.lift (List.map read) (show I ≤ Function.onFun g.Produces (List.map read)
        from fun _ _ step => forget step) _ _ h
    rw [List.map_map] at mapped
    exact mapped
  intro w h
  refine ⟨d, ?_⟩
  let R := fun a b => I a b ∧
    ∀ x ∈ a, ∃ i, ReflTransGen I [x] ((d i).map Sum.inl)
  have go {a} (path : g.Derives a (w.map Symbol.terminal)) :
      ReflTransGen R (a.map put) ((w.map Symbol.terminal).map put) := by
    induction path using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head step tail ih =>
      apply ReflTransGen.head _ ih
      refine ⟨lift step, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have ok : ∃ z, yields x z := useful g (tail.head step) x hx
      have finish : g.Derives [x] ((d (e x)).map Symbol.terminal) := by
        change yields x (d (e x))
        simpa only [d, Function.comp_apply, Equiv.symm_apply_apply, pick, dif_pos ok] using
          ok.choose_spec
      have path' : ReflTransGen I ([x].map put) (((d (e x)).map Symbol.terminal).map put) :=
        ReflTransGen.lift (List.map put) (show g.Produces ≤ Function.onFun I (List.map put)
          from fun _ _ st => lift st) _ _ finish
      rw [List.map_map] at path'
      exact ⟨e x, path'⟩
  have result := go (a := [Symbol.nonterminal g.initial]) h
  rw [List.map_map] at result
  exact result

/-- This identifies the exact language-theoretic question left by H1.
In the reverse direction even the same list of representatives can be
used for all words of a given group and generating family. -/
lemma criterion : H1 ↔
    ∀ (G : Type) [Group G] (n : ℕ) (gen : Fin n → G),
      Subgroup.closure (Set.range gen) = ⊤ → IsIndexedLanguage (wordProblem gen) →
      ∃ g : ContextFreeGrammar (Fin n ⊕ Fin n), Finite g.NT ∧
        ∀ w, w ∈ g.language ↔ w ∈ wordProblem gen := by
  constructor
  · intro bounded G inst n gen hg lang
    obtain ⟨N, F, _, _, S, E, P, Q, K, he, _, hq, sound, cover⟩ :=
      bounded G n gen hg lang
    exact collapse (P := P) (Sum.elim gen (fun i => (gen i)⁻¹)) S he hq K sound cover
  · intro cf G inst n gen hg lang
    obtain ⟨g, fin, same⟩ := cf G n gen hg lang
    obtain ⟨N, F, hn, hf, S, E, P, Q, K, he, hp, hq, sound, cover⟩ := ordinary g
    exact ⟨N, F, hn, hf, S, E, P, Q, K, he, hp, hq,
      fun w h => (same w).mp (sound w h), fun w h => cover w ((same w).mpr h)⟩

lemma small_case : H1 → H2 → ∀ (G : Type) [Group G] (n : ℕ) (gen : Fin n → G),
    Subgroup.closure (Set.range gen) = ⊤ → IsIndexedLanguage (wordProblem gen) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  intro bounded classify G inst n gen hg lang
  exact classify G n gen hg (criterion.mp bounded G n gen hg lang)

/-- The group can live in any universe. Its finite generating family
gives a surjection from a small free group. Transport also preserves
the exact language over the original alphabet, including inverses. -/
theorem main : H1 → H2 → type_of% @OMA.S_indexed_word_problem_virtually_free.main := by
  intro bounded classify G inst n gen hg lang
  have onto := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hg
  let _ : Small.{0} G := small_of_surjective onto
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let gen' := e.symm.toMonoidHom ∘ gen
  have top : Subgroup.closure (Set.range gen') = ⊤ := by
    rw [show Set.range gen' = e.symm.toMonoidHom '' Set.range gen from Set.range_comp _ _,
      ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective _ e.symm.surjective]
  have same : wordProblem gen' = wordProblem gen := by
    let read := Sum.elim gen (fun i => (gen i)⁻¹)
    have map : Sum.elim gen' (fun i => (gen' i)⁻¹) = e.symm ∘ read := by
      funext a
      cases a with
      | inl i => rfl
      | inr i => exact (map_inv e.symm (gen i)).symm
    ext w
    change (w.map (Sum.elim gen' (fun i => (gen' i)⁻¹))).prod = 1 ↔ (w.map read).prod = 1
    rw [map, ← List.map_map, ← map_list_prod, map_eq_one_iff _ e.symm.injective]
  obtain ⟨H, index, free⟩ := small_case bounded classify _ n gen' top (same.symm ▸ lang)
  refine ⟨H.map e.toMonoidHom, ?_, ?_⟩
  · apply Subgroup.finiteIndex_iff.mpr
    intro zero
    exact Subgroup.finiteIndex_iff.mp index ((H.index_map_equiv e).symm.trans zero)
  · exact ((IsFreeGroup.basis H).map (H.equivMapOfInjective e.toMonoidHom e.injective)).isFreeGroup

end OMA.R_indexed_word_problem_virtually_free_R1
