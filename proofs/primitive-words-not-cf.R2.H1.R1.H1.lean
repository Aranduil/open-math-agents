import OMAReductions.R_primitive_words_not_cf_R2_H1_R1
import Mathlib

namespace PrimWordsH1

open ContextFreeGrammar Classical

/-! ### Section 0: General ContextFreeGrammar helpers -/

private lemma derives_of_rule {g : ContextFreeGrammar Bool} {r : ContextFreeRule Bool g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma derives_append {g : ContextFreeGrammar Bool} {u₁ v₁ u₂ v₂ : List (Symbol Bool g.NT)}
    (h₁ : g.Derives u₁ v₁) (h₂ : g.Derives u₂ v₂) : g.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

private lemma not_produces_nil {g : ContextFreeGrammar Bool} (v : List (Symbol Bool g.NT)) :
    ¬ g.Produces [] v := by
  rintro ⟨r, _, hrew⟩
  simpa using hrew.nonterminal_input_mem

private lemma derives_nil_iff {g : ContextFreeGrammar Bool} {v : List (Symbol Bool g.NT)} :
    g.Derives [] v ↔ v = [] :=
  ⟨fun h => by
      rcases h.eq_or_head with rfl | ⟨u, hp, _⟩
      · rfl
      · exact (not_produces_nil u hp).elim,
    fun h => by subst h; exact Derives.refl []⟩

private lemma not_produces_terminal {g : ContextFreeGrammar Bool} (a : Bool)
    (v : List (Symbol Bool g.NT)) : ¬ g.Produces [.terminal a] v := by
  rintro ⟨r, _, hrew⟩
  have := hrew.nonterminal_input_mem
  simp at this

private lemma derives_terminal_iff {g : ContextFreeGrammar Bool} {a : Bool}
    {v : List (Symbol Bool g.NT)} : g.Derives [.terminal a] v ↔ v = [.terminal a] :=
  ⟨fun h => by
      rcases h.eq_or_head with rfl | ⟨u, hp, _⟩
      · rfl
      · exact (not_produces_terminal a u hp).elim,
    fun h => by subst h; exact Derives.refl _⟩

private lemma produces_singleton_nonterminal_iff {g : ContextFreeGrammar Bool} {A : g.NT}
    {v : List (Symbol Bool g.NT)} :
    g.Produces [.nonterminal A] v ↔ ⟨A, v⟩ ∈ g.rules := by
  constructor
  · rintro ⟨r, hr, hrew⟩
    obtain ⟨p, q, hpq, rfl⟩ := hrew.exists_parts
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq
      rcases hpq with ⟨hA, hq⟩
      subst hq
      cases r
      simp only [Symbol.nonterminal.injEq] at hA
      subst hA
      simpa using hr
    | cons x p' =>
      simp only [List.cons_append, List.cons.injEq] at hpq
      have := hpq.2
      simp at this
  · intro hr
    exact ⟨⟨A, v⟩, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma produces_append_iff {g : ContextFreeGrammar Bool}
    {s₁ s₂ w : List (Symbol Bool g.NT)} :
    g.Produces (s₁ ++ s₂) w ↔
      (∃ s₁', w = s₁' ++ s₂ ∧ g.Produces s₁ s₁') ∨
      (∃ s₂', w = s₁ ++ s₂' ∧ g.Produces s₂ s₂') := by
  constructor
  · rintro ⟨r, hr, hrew⟩
    obtain ⟨p, q, hpq, hw⟩ := hrew.exists_parts
    rw [List.append_assoc] at hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨a, rfl, h2⟩ | ⟨a, rfl, h2⟩
    · refine Or.inr ⟨a ++ r.output ++ q, by simpa [List.append_assoc] using hw, ⟨r, hr, ?_⟩⟩
      rw [h2]
      simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r a q
    · cases a with
      | nil =>
        refine Or.inr ⟨r.output ++ q, by simpa [List.append_assoc] using hw, ⟨r, hr, ?_⟩⟩
        rw [List.nil_append] at h2
        rw [← h2]
        simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
      | cons x a' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, h2⟩
        refine Or.inl ⟨p ++ r.output ++ a', ?_, ⟨r, hr, ?_⟩⟩
        · rw [List.nil_append] at h2
          rw [h2] at hw
          simpa [List.append_assoc] using hw
        · simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p a'
  · rintro (⟨_, rfl, h⟩ | ⟨_, rfl, h⟩)
    · exact h.append_right s₂
    · exact h.append_left s₁

private inductive DerivesN (g : ContextFreeGrammar Bool) :
    ℕ → List (Symbol Bool g.NT) → List (Symbol Bool g.NT) → Prop
  | refl (u) : DerivesN g 0 u u
  | head {n u v w} : g.Produces u v → DerivesN g n v w → DerivesN g (n + 1) u w

private lemma DerivesN.toDerives {g : ContextFreeGrammar Bool} {n u v}
    (h : DerivesN g n u v) : g.Derives u v := by
  induction h with
  | refl u => exact Derives.refl u
  | head hp _ ih => exact hp.trans_derives ih

private lemma derives_iff_exists_derivesN {g : ContextFreeGrammar Bool}
    {u v : List (Symbol Bool g.NT)} :
    g.Derives u v ↔ ∃ n, DerivesN g n u v := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, DerivesN.refl _⟩
    | head hp _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, DerivesN.head hp hn⟩
  · rintro ⟨n, hn⟩
    exact hn.toDerives

private lemma DerivesN.append_left {g : ContextFreeGrammar Bool} {n u v}
    (h : DerivesN g n u v) (p : List (Symbol Bool g.NT)) :
    DerivesN g n (p ++ u) (p ++ v) := by
  induction h with
  | refl u => exact DerivesN.refl _
  | head hp _ ih => exact DerivesN.head (hp.append_left p) ih

private lemma DerivesN.append_right {g : ContextFreeGrammar Bool} {n u v}
    (h : DerivesN g n u v) (p : List (Symbol Bool g.NT)) :
    DerivesN g n (u ++ p) (v ++ p) := by
  induction h with
  | refl u => exact DerivesN.refl _
  | head hp _ ih => exact DerivesN.head (hp.append_right p) ih

private lemma DerivesN.trans {g : ContextFreeGrammar Bool} {n m u v w}
    (h₁ : DerivesN g n u v) (h₂ : DerivesN g m v w) : DerivesN g (n + m) u w := by
  induction h₁ with
  | refl u => simpa using h₂
  | head hp _ ih =>
    rw [Nat.succ_add]
    exact DerivesN.head hp (ih h₂)

private lemma derivesN_append_iff {g : ContextFreeGrammar Bool} {n : ℕ}
    {s₁ s₂ t : List (Symbol Bool g.NT)} :
    DerivesN g n (s₁ ++ s₂) t ↔
      ∃ n₁ n₂ t₁ t₂, n₁ + n₂ = n ∧ t = t₁ ++ t₂ ∧ DerivesN g n₁ s₁ t₁ ∧ DerivesN g n₂ s₂ t₂ := by
  constructor
  · intro h
    generalize hu : s₁ ++ s₂ = u at h
    induction h generalizing s₁ s₂ with
    | refl u =>
      exact ⟨0, 0, s₁, s₂, rfl, hu.symm, DerivesN.refl _, DerivesN.refl _⟩
    | head hp _ ih =>
      subst hu
      rcases produces_append_iff.mp hp with ⟨s₁', rfl, hp₁⟩ | ⟨s₂', rfl, hp₂⟩
      · rcases ih rfl with ⟨n₁, n₂, t₁, t₂, hsum, rfl, h₁, h₂⟩
        exact ⟨n₁ + 1, n₂, t₁, t₂, by omega, rfl, DerivesN.head hp₁ h₁, h₂⟩
      · rcases ih rfl with ⟨n₁, n₂, t₁, t₂, hsum, rfl, h₁, h₂⟩
        exact ⟨n₁, n₂ + 1, t₁, t₂, by omega, rfl, h₁, DerivesN.head hp₂ h₂⟩
  · rintro ⟨n₁, n₂, t₁, t₂, rfl, rfl, h₁, h₂⟩
    exact (h₁.append_right s₂).trans (h₂.append_left t₁)

private lemma derives_append_iff {g : ContextFreeGrammar Bool}
    {s₁ s₂ t : List (Symbol Bool g.NT)} :
    g.Derives (s₁ ++ s₂) t ↔
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ g.Derives s₁ t₁ ∧ g.Derives s₂ t₂ := by
  rw [derives_iff_exists_derivesN]
  constructor
  · rintro ⟨n, hn⟩
    rcases derivesN_append_iff.mp hn with ⟨n₁, n₂, t₁, t₂, _, rfl, h₁, h₂⟩
    exact ⟨t₁, t₂, rfl, h₁.toDerives, h₂.toDerives⟩
  · rintro ⟨t₁, t₂, rfl, h₁, h₂⟩
    exact derives_iff_exists_derivesN.mp (derives_append h₁ h₂)

private lemma derivesN_nil_iff {g : ContextFreeGrammar Bool} {n : ℕ}
    {v : List (Symbol Bool g.NT)} :
    DerivesN g n [] v ↔ n = 0 ∧ v = [] := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨rfl, rfl⟩
    | head hp _ => exact (not_produces_nil _ hp).elim
  · rintro ⟨rfl, rfl⟩
    exact DerivesN.refl []

private lemma derivesN_terminal_iff {g : ContextFreeGrammar Bool} {n : ℕ} {a : Bool}
    {v : List (Symbol Bool g.NT)} :
    DerivesN g n [.terminal a] v ↔ n = 0 ∧ v = [.terminal a] := by
  constructor
  · intro h
    cases h with
    | refl => exact ⟨rfl, rfl⟩
    | head hp _ => exact (not_produces_terminal a _ hp).elim
  · rintro ⟨rfl, rfl⟩
    exact DerivesN.refl _

private lemma list_eq_map_terminal_append {N : Type*} {w : List Bool}
    {t₁ t₂ : List (Symbol Bool N)} (h : w.map Symbol.terminal = t₁ ++ t₂) :
    ∃ w₁ w₂ : List Bool, w = w₁ ++ w₂ ∧ t₁ = w₁.map Symbol.terminal ∧ t₂ = w₂.map Symbol.terminal := by
  refine ⟨w.take t₁.length, w.drop t₁.length, (List.take_append_drop t₁.length w).symm, ?_, ?_⟩
  · have ht := congrArg (List.take t₁.length) h
    rw [List.take_left, ← List.map_take] at ht
    exact ht.symm
  · have hd := congrArg (List.drop t₁.length) h
    rw [List.drop_left, ← List.map_drop] at hd
    exact hd.symm

private lemma list_exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ l' x, l = l' ++ [x] := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      obtain ⟨l', x, h⟩ := ih (by simp)
      exact ⟨a :: l', x, by simp [h]⟩

private lemma map_terminal_eq_singleton {N : Type*} {w : List Bool} {a : Bool}
    (h : w.map (Symbol.terminal : Bool → Symbol Bool N) = [.terminal a]) : w = [a] := by
  cases w with
  | nil => simp at h
  | cons b l =>
    simp at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private lemma derives_terminal_cons_iff {g : ContextFreeGrammar Bool} {a : Bool}
    {s : List (Symbol Bool g.NT)} {w : List Bool} :
    g.Derives (.terminal a :: s) (w.map Symbol.terminal) ↔
      ∃ w', w = a :: w' ∧ g.Derives s (w'.map Symbol.terminal) := by
  change g.Derives ([.terminal a] ++ s) (w.map Symbol.terminal) ↔ _
  rw [derives_append_iff]
  constructor
  · rintro ⟨t₁, t₂, hw, h₁, h₂⟩
    rw [derives_terminal_iff] at h₁
    subst h₁
    cases w with
    | nil => simp at hw
    | cons b w' =>
      simp only [List.map_cons, List.singleton_append, List.cons.injEq, Symbol.terminal.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ⟨w', rfl, h₂⟩
  · rintro ⟨w', rfl, h⟩
    exact ⟨[.terminal a], w'.map Symbol.terminal, by simp, Derives.refl _, h⟩

private lemma derivesN_terminal_cons_iff {g : ContextFreeGrammar Bool} {n : ℕ} {a : Bool}
    {s : List (Symbol Bool g.NT)} {w : List Bool} :
    DerivesN g n (.terminal a :: s) (w.map Symbol.terminal) ↔
      ∃ w', w = a :: w' ∧ DerivesN g n s (w'.map Symbol.terminal) := by
  change DerivesN g n ([.terminal a] ++ s) (w.map Symbol.terminal) ↔ _
  rw [derivesN_append_iff]
  constructor
  · rintro ⟨n₁, n₂, t₁, t₂, hsum, hw, h₁, h₂⟩
    rcases derivesN_terminal_iff.mp h₁ with ⟨rfl, rfl⟩
    cases w with
    | nil => simp at hw
    | cons b w' =>
      simp only [List.map_cons, List.singleton_append, List.cons.injEq, Symbol.terminal.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      have hn : n₂ = n := by omega
      subst hn
      exact ⟨w', rfl, h₂⟩
  · rintro ⟨w', rfl, h⟩
    exact ⟨0, n, [.terminal a], w'.map Symbol.terminal, Nat.zero_add n, by simp, DerivesN.refl _, h⟩

private lemma derives_pair_terminals_iff {g : ContextFreeGrammar Bool} {A B : g.NT}
    {w : List Bool} :
    g.Derives [.nonterminal A, .nonterminal B] (w.map Symbol.terminal) ↔
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧
        g.Derives [.nonterminal A] (w₁.map Symbol.terminal) ∧
        g.Derives [.nonterminal B] (w₂.map Symbol.terminal) := by
  change g.Derives ([.nonterminal A] ++ [.nonterminal B]) (w.map Symbol.terminal) ↔ _
  rw [derives_append_iff]
  constructor
  · rintro ⟨t₁, t₂, hw, h₁, h₂⟩
    obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := list_eq_map_terminal_append hw
    exact ⟨w₁, w₂, rfl, h₁, h₂⟩
  · rintro ⟨w₁, w₂, rfl, h₁, h₂⟩
    exact ⟨w₁.map Symbol.terminal, w₂.map Symbol.terminal, by simp, h₁, h₂⟩

private lemma derivesN_pair_terminals_iff {g : ContextFreeGrammar Bool} {n : ℕ} {A B : g.NT}
    {w : List Bool} :
    DerivesN g n [.nonterminal A, .nonterminal B] (w.map Symbol.terminal) ↔
      ∃ n₁ n₂ w₁ w₂, n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        DerivesN g n₁ [.nonterminal A] (w₁.map Symbol.terminal) ∧
        DerivesN g n₂ [.nonterminal B] (w₂.map Symbol.terminal) := by
  change DerivesN g n ([.nonterminal A] ++ [.nonterminal B]) (w.map Symbol.terminal) ↔ _
  rw [derivesN_append_iff]
  constructor
  · rintro ⟨n₁, n₂, t₁, t₂, hsum, hw, h₁, h₂⟩
    obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := list_eq_map_terminal_append hw
    exact ⟨n₁, n₂, w₁, w₂, hsum, rfl, h₁, h₂⟩
  · rintro ⟨n₁, n₂, w₁, w₂, hsum, rfl, h₁, h₂⟩
    exact ⟨n₁, n₂, w₁.map Symbol.terminal, w₂.map Symbol.terminal, hsum, by simp, h₁, h₂⟩

/-! ### Strict CNF & DAG-rank criterion for no unilateral return -/

private def IsStrictCNF (g : ContextFreeGrammar Bool) : Prop :=
  ∀ r ∈ g.rules, (∃ e, r.output = [.terminal e]) ∨ ∃ A B, r.output = [.nonterminal A, .nonterminal B]

private lemma IsStrictCNF.produces_length_le {g : ContextFreeGrammar Bool} (hg : IsStrictCNF g)
    {u v : List (Symbol Bool g.NT)} (h : g.Produces u v) : u.length ≤ v.length := by
  rcases h with ⟨r, hr, hrew⟩
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  rcases hg r hr with ⟨e, he⟩ | ⟨A, B, hAB⟩
  · simp [he]
  · simp [hAB]

private lemma IsStrictCNF.derives_length_le {g : ContextFreeGrammar Bool} (hg : IsStrictCNF g)
    {u v : List (Symbol Bool g.NT)} (h : g.Derives u v) : u.length ≤ v.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans (hg.produces_length_le hp)

private lemma IsStrictCNF.derives_ne_nil {g : ContextFreeGrammar Bool} (hg : IsStrictCNF g)
    {u v : List (Symbol Bool g.NT)} (h : g.Derives u v) (hu : u ≠ []) : v ≠ [] := by
  intro hv
  have hle := hg.derives_length_le h
  rw [hv, List.length_nil] at hle
  exact hu (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))

private lemma IsStrictCNF.derives_terminal_ne_nil {g : ContextFreeGrammar Bool} (hg : IsStrictCNF g)
    {A : g.NT} {w : List Bool} (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) :
    w ≠ [] := by
  intro hw
  have := hg.derives_ne_nil h (by simp)
  simp [hw] at this

private lemma IsStrictCNF.no_left_empty_return_aux {g : ContextFreeGrammar Bool}
    (hg : IsStrictCNF g) (rankL : g.NT → ℕ)
    (hrank : ∀ A B C, ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules → rankL B < rankL A) :
    ∀ n (A B : g.NT) (y : List Bool),
      DerivesN g n [.nonterminal A] (.nonterminal B :: y.map Symbol.terminal) →
      (A = B ∧ y = []) ∨ rankL B < rankL A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B y hder
    generalize hdst : (.nonterminal B :: y.map Symbol.terminal : List (Symbol Bool g.NT)) = dst at hder
    cases hder with
    | refl =>
      left
      simp only [List.cons.injEq, Symbol.nonterminal.injEq] at hdst
      rcases hdst with ⟨rfl, hy⟩
      exact ⟨rfl, by simpa using hy⟩
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      rcases hg ⟨A, v⟩ hp with ⟨e, he⟩ | ⟨X, Y, hXY⟩
      · simp only at he
        subst he
        have := (derivesN_terminal_iff.mp hrest).2
        simp at this
      · simp only at hXY
        subst hXY
        change DerivesN g m ([.nonterminal X] ++ [.nonterminal Y])
          (.nonterminal B :: y.map Symbol.terminal) at hrest
        rw [derivesN_append_iff] at hrest
        rcases hrest with ⟨n₁, n₂, t₁, t₂, hsum, heq, h₁, h₂⟩
        have ht₁_ne : t₁ ≠ [] := hg.derives_ne_nil h₁.toDerives (by simp)
        cases t₁ with
        | nil => exact (ht₁_ne rfl).elim
        | cons s t₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          obtain ⟨y₁, y₂, _, hy₁, _⟩ := list_eq_map_terminal_append htail
          subst hy₁
          have hlt : rankL X < rankL A := hrank A X Y hp
          have hrec := ih n₁ (by omega) X B y₁ h₁
          right
          rcases hrec with ⟨rfl, _⟩ | hlt'
          · exact hlt
          · exact lt_trans hlt' hlt

private lemma IsStrictCNF.no_left_empty_return {g : ContextFreeGrammar Bool}
    (hg : IsStrictCNF g) (rankL : g.NT → ℕ)
    (hrank : ∀ A B C, ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules → rankL B < rankL A)
    {A : g.NT} {y : List Bool}
    (h : g.Derives [.nonterminal A] ([.nonterminal A] ++ y.map Symbol.terminal)) : y = [] := by
  obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
  rcases hg.no_left_empty_return_aux rankL hrank n A A y hn with ⟨_, hy⟩ | hlt
  · exact hy
  · exact (lt_irrefl _ hlt).elim

private lemma IsStrictCNF.no_right_empty_return_aux {g : ContextFreeGrammar Bool}
    (hg : IsStrictCNF g) (rankR : g.NT → ℕ)
    (hrank : ∀ A B C, ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules → rankR C < rankR A) :
    ∀ n (A B : g.NT) (x : List Bool),
      DerivesN g n [.nonterminal A] (x.map Symbol.terminal ++ [.nonterminal B]) →
      (A = B ∧ x = []) ∨ rankR B < rankR A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B x hder
    generalize hdst : (x.map Symbol.terminal ++ [.nonterminal B] : List (Symbol Bool g.NT)) = dst at hder
    cases hder with
    | refl =>
      left
      cases x with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.cons.injEq, Symbol.nonterminal.injEq] at hdst
        exact ⟨hdst.1.symm, rfl⟩
      | cons a x' =>
        simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      rcases hg ⟨A, v⟩ hp with ⟨e, he⟩ | ⟨X, Y, hXY⟩
      · simp only at he
        subst he
        have heq := (derivesN_terminal_iff.mp hrest).2
        have hmem : Symbol.nonterminal B ∈ ([Symbol.terminal e] : List (Symbol Bool g.NT)) := by
          rw [← heq]; simp
        simp at hmem
      · simp only at hXY
        subst hXY
        change DerivesN g m ([.nonterminal X] ++ [.nonterminal Y])
          (x.map Symbol.terminal ++ [.nonterminal B]) at hrest
        rw [derivesN_append_iff] at hrest
        rcases hrest with ⟨n₁, n₂, t₁, t₂, hsum, heq, h₁, h₂⟩
        have ht₂_ne : t₂ ≠ [] := hg.derives_ne_nil h₂.toDerives (by simp)
        obtain ⟨t₂', s, rfl⟩ := list_exists_append_singleton ht₂_ne
        rw [← List.append_assoc] at heq
        have hpre := List.append_inj_left' heq (by simp)
        have hs := List.append_inj_right' heq (by simp)
        simp only [List.cons.injEq] at hs
        rcases hs with ⟨rfl, _⟩
        obtain ⟨x₁, x₂, _, _, hx₂⟩ := list_eq_map_terminal_append hpre
        subst hx₂
        have hlt : rankR Y < rankR A := hrank A X Y hp
        have hrec := ih n₂ (by omega) Y B x₂ h₂
        right
        rcases hrec with ⟨rfl, _⟩ | hlt'
        · exact hlt
        · exact lt_trans hlt' hlt

private lemma IsStrictCNF.no_unilateral_return_of_ranks {g : ContextFreeGrammar Bool}
    (hg : IsStrictCNF g) (rankL rankR : g.NT → ℕ)
    (hL : ∀ A B C, ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules → rankL B < rankL A)
    (hR : ∀ A B C, ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules → rankR C < rankR A) :
    ∀ (A : g.NT) (x y : List Bool),
      g.Derives [.nonterminal A] (x.map Symbol.terminal ++ [.nonterminal A] ++ y.map Symbol.terminal) →
      (x = [] ↔ y = []) := by
  intro A x y h
  constructor
  · rintro rfl
    simp only [List.map_nil, List.nil_append] at h
    exact hg.no_left_empty_return rankL hL h
  · rintro rfl
    simp only [List.map_nil, List.append_nil] at h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    rcases hg.no_right_empty_return_aux rankR hR n A A x hn with ⟨_, hx⟩ | hlt
    · exact hx
    · exact (lt_irrefl _ hlt).elim

/-! ### Section 1: Stage 1 (Finite-NT restriction + suffix binarization) -/

private def IsBinaryForm (g : ContextFreeGrammar Bool) : Prop :=
  ∀ r ∈ g.rules,
    r.output = [] ∨
    (∃ a, r.output = [.terminal a]) ∨
    (∃ B, r.output = [.nonterminal B]) ∨
    (∃ B C, r.output = [.nonterminal B, .nonterminal C])

section Stage1

private def sufList {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: sufList xs

private lemma mem_sufList_self {α : Type*} (l : List α) : l ∈ sufList l := by
  cases l <;> simp [sufList]

private lemma mem_sufList_tail {α : Type*} {l : List α} {x : α} {xs : List α}
    (h : x :: xs ∈ sufList l) : xs ∈ sufList l := by
  induction l with
  | nil => simp [sufList] at h
  | cons y ys ih =>
    simp only [sufList, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · injection heq with _ hxs
      rw [hxs]
      exact Or.inr (mem_sufList_self ys)
    · exact Or.inr (ih hmem)

private lemma mem_of_cons_mem_sufList {α : Type*} {l : List α} {x : α} {xs : List α}
    (h : x :: xs ∈ sufList l) : x ∈ l := by
  induction l with
  | nil => simp [sufList] at h
  | cons y ys ih =>
    simp only [sufList, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · injection heq with hxy _
      exact Or.inl hxy
    · exact Or.inr (ih hmem)

private noncomputable def ntSet (g : ContextFreeGrammar Bool) : Finset g.NT :=
  insert g.initial
    (g.rules.image ContextFreeRule.input ∪
      g.rules.biUnion (fun r => (r.output.filterMap (fun s =>
        match s with
        | .nonterminal A => some A
        | .terminal _ => none)).toFinset))

private noncomputable def sufSet (g : ContextFreeGrammar Bool) :
    Finset (List (Symbol Bool g.NT)) :=
  g.rules.biUnion (fun r => (sufList r.output).toFinset)

private lemma initial_mem_ntSet (g : ContextFreeGrammar Bool) : g.initial ∈ ntSet g := by
  simp [ntSet]

private lemma input_mem_ntSet {g : ContextFreeGrammar Bool} {r : ContextFreeRule Bool g.NT}
    (hr : r ∈ g.rules) : r.input ∈ ntSet g := by
  simp only [ntSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨r, hr, rfl⟩)

private lemma output_mem_sufSet {g : ContextFreeGrammar Bool} {r : ContextFreeRule Bool g.NT}
    (hr : r ∈ g.rules) : r.output ∈ sufSet g := by
  simp only [sufSet, Finset.mem_biUnion, List.mem_toFinset]
  exact ⟨r, hr, mem_sufList_self r.output⟩

private lemma tail_mem_sufSet {g : ContextFreeGrammar Bool} {x : Symbol Bool g.NT}
    {rest : List (Symbol Bool g.NT)} (h : x :: rest ∈ sufSet g) : rest ∈ sufSet g := by
  simp only [sufSet, Finset.mem_biUnion, List.mem_toFinset] at h ⊢
  rcases h with ⟨r, hr, hsuf⟩
  exact ⟨r, hr, mem_sufList_tail hsuf⟩

private lemma head_nt_mem_ntSet {g : ContextFreeGrammar Bool} {A : g.NT}
    {rest : List (Symbol Bool g.NT)} (h : .nonterminal A :: rest ∈ sufSet g) : A ∈ ntSet g := by
  simp only [sufSet, Finset.mem_biUnion, List.mem_toFinset] at h
  rcases h with ⟨r, hr, hsuf⟩
  have hmem : .nonterminal A ∈ r.output := mem_of_cons_mem_sufList hsuf
  simp only [ntSet, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    List.mem_toFinset, List.mem_filterMap]
  exact Or.inr (Or.inr ⟨r, hr, .nonterminal A, hmem, rfl⟩)

private abbrev BinNT (g : ContextFreeGrammar Bool) : Type :=
  {A : g.NT // A ∈ ntSet g} ⊕ Bool ⊕ {s : List (Symbol Bool g.NT) // s ∈ sufSet g}

private def binOrig {g : ContextFreeGrammar Bool} (A : g.NT) (hA : A ∈ ntSet g) : BinNT g :=
  .inl ⟨A, hA⟩

private def binTerm {g : ContextFreeGrammar Bool} (a : Bool) : BinNT g :=
  .inr (.inl a)

private def binSuf {g : ContextFreeGrammar Bool} (s : List (Symbol Bool g.NT))
    (hs : s ∈ sufSet g) : BinNT g :=
  .inr (.inr ⟨s, hs⟩)

private def binSym {g : ContextFreeGrammar Bool} :
    (x : Symbol Bool g.NT) → (∀ A, x = .nonterminal A → A ∈ ntSet g) → BinNT g
  | .terminal a, _ => binTerm a
  | .nonterminal A, h => binOrig A (h A rfl)

private noncomputable def binSufRule (g : ContextFreeGrammar Bool)
    (s : {s : List (Symbol Bool g.NT) // s ∈ sufSet g}) : ContextFreeRule Bool (BinNT g) :=
  match h : s.val with
  | [] => ⟨binSuf s.val s.property, []⟩
  | x :: rest =>
    ⟨binSuf s.val s.property,
      [.nonterminal (binSym x (fun A hA => head_nt_mem_ntSet (by rw [← hA, ← h]; exact s.property))),
       .nonterminal (binSuf rest (tail_mem_sufSet (by rw [← h]; exact s.property)))]⟩

private noncomputable def binRules (g : ContextFreeGrammar Bool) :
    Finset (ContextFreeRule Bool (BinNT g)) :=
  (Finset.univ.image fun a : Bool =>
      ⟨binTerm a, [.terminal a]⟩) ∪
  (g.rules.attach.image fun ⟨r, hr⟩ =>
      ⟨binOrig r.input (input_mem_ntSet hr), [.nonterminal (binSuf r.output (output_mem_sufSet hr))]⟩) ∪
  ((Finset.univ : Finset {s : List (Symbol Bool g.NT) // s ∈ sufSet g}).image (binSufRule g))

private noncomputable abbrev binGrammar (g : ContextFreeGrammar Bool) : ContextFreeGrammar Bool where
  NT := BinNT g
  initial := binOrig g.initial (initial_mem_ntSet g)
  rules := binRules g

private lemma binGrammar_isBinaryForm (g : ContextFreeGrammar Bool) :
    IsBinaryForm (binGrammar g) := by
  intro r hr
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    Finset.mem_univ, true_and] at hr
  rcases hr with (⟨a, rfl⟩ | ⟨⟨r₀, hr₀⟩, rfl⟩) | ⟨⟨sv, hsv⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · cases sv with
    | nil => exact Or.inl rfl
    | cons x rest => exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))

private def binInterp {g : ContextFreeGrammar Bool} : BinNT g → List (Symbol Bool g.NT)
  | .inl ⟨A, _⟩ => [.nonterminal A]
  | .inr (.inl a) => [.terminal a]
  | .inr (.inr ⟨s, _⟩) => s

private def binInterpStr {g : ContextFreeGrammar Bool} (u : List (Symbol Bool (BinNT g))) :
    List (Symbol Bool g.NT) :=
  u.flatMap fun
    | .terminal a => [.terminal a]
    | .nonterminal X => binInterp X

private lemma binInterpStr_append {g : ContextFreeGrammar Bool}
    (u v : List (Symbol Bool (BinNT g))) :
    binInterpStr (u ++ v) = binInterpStr u ++ binInterpStr v :=
  List.flatMap_append

private lemma binInterpStr_map_terminal {g : ContextFreeGrammar Bool} (w : List Bool) :
    binInterpStr (g := g) (w.map Symbol.terminal) = w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [binInterpStr] at ih ⊢; exact ih

private lemma binGrammar_rule_sound {g : ContextFreeGrammar Bool}
    {r : ContextFreeRule Bool (BinNT g)} (hr : r ∈ (binGrammar g).rules) :
    g.Derives (binInterp r.input) (binInterpStr r.output) := by
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    Finset.mem_univ, true_and] at hr
  rcases hr with (⟨a, rfl⟩ | ⟨⟨r₀, hr₀⟩, rfl⟩) | ⟨⟨sv, hsv⟩, rfl⟩
  · simp [binTerm, binInterp, binInterpStr]; exact Derives.refl _
  · simpa [binOrig, binSuf, binInterp, binInterpStr] using derives_of_rule hr₀
  · cases sv with
    | nil => simp [binSufRule, binSuf, binInterp, binInterpStr]; exact Derives.refl _
    | cons x rest =>
      cases x with
      | terminal a =>
        simp [binSufRule, binSuf, binSym, binTerm, binInterp, binInterpStr]
        exact Derives.refl _
      | nonterminal A =>
        simp [binSufRule, binSuf, binSym, binOrig, binInterp, binInterpStr]
        exact Derives.refl _

private lemma binGrammar_sound {g : ContextFreeGrammar Bool} {u v : List (Symbol Bool (BinNT g))}
    (h : (binGrammar g).Derives u v) : g.Derives (binInterpStr u) (binInterpStr v) := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hp ih =>
    rcases hp with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    have hstep : g.Derives (binInterpStr (p ++ [.nonterminal r.input] ++ q))
        (binInterpStr (p ++ r.output ++ q)) := by
      simp only [binInterpStr_append]
      have h1 : binInterpStr [.nonterminal r.input] = binInterp r.input := by
        simp [binInterpStr]
      rw [h1]
      exact ((binGrammar_rule_sound hr).append_left _).append_right _
    exact ih.trans hstep

private lemma binRule_term_mem {g : ContextFreeGrammar Bool} (a : Bool) :
    ⟨binTerm a, [.terminal a]⟩ ∈ (binGrammar g).rules := by
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨a, rfl⟩)

private lemma binRule_orig_mem {g : ContextFreeGrammar Bool} {r : ContextFreeRule Bool g.NT}
    (hr : r ∈ g.rules) :
    ⟨binOrig r.input (input_mem_ntSet hr),
      [.nonterminal (binSuf r.output (output_mem_sufSet hr))]⟩ ∈ (binGrammar g).rules := by
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
  exact Or.inl (Or.inr ⟨⟨r, hr⟩, rfl⟩)

private lemma binRule_suf_nil_mem {g : ContextFreeGrammar Bool} (hs : [] ∈ sufSet g) :
    ⟨binSuf [] hs, []⟩ ∈ (binGrammar g).rules := by
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨⟨[], hs⟩, rfl⟩

private lemma binRule_suf_cons_mem {g : ContextFreeGrammar Bool} {x : Symbol Bool g.NT}
    {rest : List (Symbol Bool g.NT)} (hs : x :: rest ∈ sufSet g) :
    ⟨binSuf (x :: rest) hs,
      [.nonterminal (binSym x (fun A hA => head_nt_mem_ntSet (by rw [← hA]; exact hs))),
       .nonterminal (binSuf rest (tail_mem_sufSet hs))]⟩ ∈ (binGrammar g).rules := by
  simp only [binGrammar, binRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨⟨x :: rest, hs⟩, rfl⟩

private lemma binGrammar_complete_suf {g : ContextFreeGrammar Bool} {n : ℕ}
    (ih : ∀ m ≤ n, ∀ (A : g.NT) (hA : A ∈ ntSet g) (w : List Bool),
      DerivesN g m [.nonterminal A] (w.map Symbol.terminal) →
      (binGrammar g).Derives [.nonterminal (binOrig A hA)] (w.map Symbol.terminal)) :
    ∀ (s : List (Symbol Bool g.NT)) (hs : s ∈ sufSet g) (m : ℕ), m ≤ n →
      ∀ (w : List Bool), DerivesN g m s (w.map Symbol.terminal) →
      (binGrammar g).Derives [.nonterminal (binSuf s hs)] (w.map Symbol.terminal) := by
  intro s
  induction s with
  | nil =>
    intro hs m _ w hder
    have hw : w.map Symbol.terminal = [] := (derivesN_nil_iff.mp hder).2
    have hw' : w = [] := by simpa using hw
    subst hw'
    exact derives_of_rule (binRule_suf_nil_mem hs)
  | cons x rest ihs =>
    intro hs m hm w hder
    change DerivesN g m ([x] ++ rest) (w.map Symbol.terminal) at hder
    rw [derivesN_append_iff] at hder
    rcases hder with ⟨n₁, n₂, t₁, t₂, hsum, hw, h₁, h₂⟩
    obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := list_eq_map_terminal_append hw
    have hfirst : (binGrammar g).Derives
        [.nonterminal (binSym x (fun A hA => head_nt_mem_ntSet (by rw [← hA]; exact hs)))]
        (w₁.map Symbol.terminal) := by
      cases x with
      | terminal a =>
        have hw₁ : w₁ = [a] := map_terminal_eq_singleton (derivesN_terminal_iff.mp h₁).2
        subst hw₁
        exact derives_of_rule (binRule_term_mem a)
      | nonterminal A =>
        exact ih n₁ (by omega) A (head_nt_mem_ntSet hs) w₁ h₁
    have hrest : (binGrammar g).Derives
        [.nonterminal (binSuf rest (tail_mem_sufSet hs))] (w₂.map Symbol.terminal) :=
      ihs (tail_mem_sufSet hs) n₂ (by omega) w₂ h₂
    have hrule := derives_of_rule (binRule_suf_cons_mem hs)
    rw [List.map_append]
    exact hrule.trans (derives_append hfirst hrest)

private lemma binGrammar_complete_aux {g : ContextFreeGrammar Bool} :
    ∀ n (A : g.NT) (hA : A ∈ ntSet g) (w : List Bool),
      DerivesN g n [.nonterminal A] (w.map Symbol.terminal) →
      (binGrammar g).Derives [.nonterminal (binOrig A hA)] (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA w hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      cases w <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      have hih : ∀ k ≤ m, ∀ (B : g.NT) (hB : B ∈ ntSet g) (u : List Bool),
          DerivesN g k [.nonterminal B] (u.map Symbol.terminal) →
          (binGrammar g).Derives [.nonterminal (binOrig B hB)] (u.map Symbol.terminal) :=
        fun k hk => ih k (by omega)
      have hsuf := binGrammar_complete_suf hih v (output_mem_sufSet hp) m le_rfl w hrest
      have hrule := derives_of_rule (binRule_orig_mem hp)
      exact hrule.trans hsuf

private lemma binGrammar_language (g : ContextFreeGrammar Bool) :
    (binGrammar g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    have hs := binGrammar_sound h
    rw [binInterpStr_map_terminal] at hs
    have hinit : binInterpStr (g := g) [.nonterminal (binGrammar g).initial] =
        [.nonterminal g.initial] := rfl
    rw [hinit] at hs
    exact hs
  · intro h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact binGrammar_complete_aux n g.initial (initial_mem_ntSet g) w hn

end Stage1

/-! ### Section 2: Stage 2 (One-shot epsilon + unit elimination to strict CNF) -/

section Stage2

private noncomputable def cnfRules (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool g.NT) :=
  (((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun p => g.Derives [.nonterminal p.1] [.terminal p.2])).image
      (fun p => ⟨p.1, [.terminal p.2]⟩) ∪
  (((Finset.univ : Finset g.NT) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT))).filter
    (fun p => ∃ D, g.Derives [.nonterminal p.1] [.nonterminal D] ∧
      ⟨D, [.nonterminal p.2.1, .nonterminal p.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨p.1, [.nonterminal p.2.1, .nonterminal p.2.2]⟩)

private noncomputable abbrev cnfGrammar (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    ContextFreeGrammar Bool where
  NT := g.NT
  initial := g.initial
  rules := cnfRules g

private lemma cnfGrammar_isStrictCNF (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    IsStrictCNF (cnfGrammar g) := by
  intro r hr
  simp only [cnfGrammar, cnfRules, Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact Or.inl ⟨p.2, rfl⟩
  · exact Or.inr ⟨p.2.1, p.2.2, rfl⟩

private lemma cnfRule_terminal_iff {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {A : g.NT} {a : Bool} :
    ⟨A, [.terminal a]⟩ ∈ (cnfGrammar g).rules ↔
      g.Derives [.nonterminal A] [.terminal a] := by
  simp only [cnfGrammar, cnfRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨A', a'⟩, h, heq⟩ | ⟨⟨A', B', C'⟩, _, heq⟩)
    · cases heq; exact h
    · cases heq
  · intro h
    exact Or.inl ⟨(A, a), h, rfl⟩

private lemma cnfRule_binary_iff {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {A B C : g.NT} :
    ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ (cnfGrammar g).rules ↔
      ∃ D, g.Derives [.nonterminal A] [.nonterminal D] ∧
        ⟨D, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules := by
  simp only [cnfGrammar, cnfRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨A', a'⟩, _, heq⟩ | ⟨⟨A', B', C'⟩, h, heq⟩)
    · cases heq
    · cases heq; exact h
  · intro h
    exact Or.inr ⟨(A, B, C), h, rfl⟩

private lemma cnfGrammar_sound {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {u v : List (Symbol Bool g.NT)} (h : (cnfGrammar g).Derives u v) : g.Derives u v := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hp ih =>
    rcases hp with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    have hrule : g.Derives [.nonterminal r.input] r.output := by
      rcases cnfGrammar_isStrictCNF g r hr with ⟨a, ha⟩ | ⟨B, C, hBC⟩
      · cases r
        simp only at ha
        subst ha
        exact cnfRule_terminal_iff.mp hr
      · cases r
        simp only at hBC
        subst hBC
        obtain ⟨D, hAD, hDBC⟩ := cnfRule_binary_iff.mp hr
        exact hAD.trans (derives_of_rule hDBC)
    exact ih.trans ((hrule.append_left p).append_right q)

private lemma cnfGrammar_unit_lift {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {A B : g.NT} {w : List Bool}
    (hAB : g.Derives [.nonterminal A] [.nonterminal B])
    (hBw : (cnfGrammar g).Derives [.nonterminal B] (w.map Symbol.terminal)) :
    (cnfGrammar g).Derives [.nonterminal A] (w.map Symbol.terminal) := by
  rcases hBw.eq_or_head with heq | ⟨v, hp, hrest⟩
  · exfalso
    cases w <;> simp at heq
  · rw [produces_singleton_nonterminal_iff] at hp
    rcases cnfGrammar_isStrictCNF g ⟨B, v⟩ hp with ⟨a, ha⟩ | ⟨X, Y, hXY⟩
    · simp only at ha
      subst ha
      have hBa : g.Derives [.nonterminal B] [.terminal a] := cnfRule_terminal_iff.mp hp
      have hAa : ⟨A, [.terminal a]⟩ ∈ (cnfGrammar g).rules :=
        cnfRule_terminal_iff.mpr (hAB.trans hBa)
      exact (derives_of_rule hAa).trans hrest
    · simp only at hXY
      subst hXY
      obtain ⟨D, hBD, hDXY⟩ := cnfRule_binary_iff.mp hp
      have hAXY : ⟨A, [.nonterminal X, .nonterminal Y]⟩ ∈ (cnfGrammar g).rules :=
        cnfRule_binary_iff.mpr ⟨D, hAB.trans hBD, hDXY⟩
      exact (derives_of_rule hAXY).trans hrest

private lemma cnfGrammar_complete_aux {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hbin : IsBinaryForm g) :
    ∀ n (A : g.NT) (w : List Bool),
      w ≠ [] → DerivesN g n [.nonterminal A] (w.map Symbol.terminal) →
      (cnfGrammar g).Derives [.nonterminal A] (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A w hw hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      cases w <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      rcases hbin ⟨A, v⟩ hp with hv | ⟨a, ha⟩ | ⟨B, hB⟩ | ⟨B, C, hBC⟩
      · simp only at hv
        subst hv
        have := (derivesN_nil_iff.mp hrest).2
        simp [hw] at this
      · simp only at ha
        subst ha
        have hwa : w.map Symbol.terminal = [.terminal a] := (derivesN_terminal_iff.mp hrest).2
        have hrule : ⟨A, [.terminal a]⟩ ∈ (cnfGrammar g).rules :=
          cnfRule_terminal_iff.mpr (derives_of_rule hp)
        rw [hwa]
        exact derives_of_rule hrule
      · simp only at hB
        subst hB
        have hBw := ih m (by omega) B w hw hrest
        exact cnfGrammar_unit_lift (derives_of_rule hp) hBw
      · simp only at hBC
        subst hBC
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, h₁, h₂⟩
        by_cases hw₁ : w₁ = []
        · subst hw₁
          have hBnil : g.Derives [.nonterminal B] [] := by simpa using h₁.toDerives
          have hAC : g.Derives [.nonterminal A] [.nonterminal C] := by
            have h1 := derives_of_rule hp
            have h2 := hBnil.append_right [.nonterminal C]
            simpa using h1.trans h2
          have hw₂ : w₂ ≠ [] := by simpa using hw
          exact cnfGrammar_unit_lift hAC (ih n₂ (by omega) C w₂ hw₂ h₂)
        · by_cases hw₂ : w₂ = []
          · subst hw₂
            have hCnil : g.Derives [.nonterminal C] [] := by simpa using h₂.toDerives
            have hAB : g.Derives [.nonterminal A] [.nonterminal B] := by
              have h1 := derives_of_rule hp
              have h2 := hCnil.append_left [.nonterminal B]
              simpa using h1.trans h2
            simpa using cnfGrammar_unit_lift hAB (ih n₁ (by omega) B w₁ hw₁ h₁)
          · have hB := ih n₁ (by omega) B w₁ hw₁ h₁
            have hC := ih n₂ (by omega) C w₂ hw₂ h₂
            have hrule : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ (cnfGrammar g).rules :=
              cnfRule_binary_iff.mpr ⟨A, Derives.refl _, hp⟩
            rw [List.map_append]
            exact (derives_of_rule hrule).trans (derives_append hB hC)

private lemma cnfGrammar_language {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hbin : IsBinaryForm g) (w : List Bool) :
    w ∈ (cnfGrammar g).language ↔ w ∈ g.language ∧ w ≠ [] := by
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    exact ⟨cnfGrammar_sound h, (cnfGrammar_isStrictCNF g).derives_terminal_ne_nil h⟩
  · rintro ⟨h, hw⟩
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact cnfGrammar_complete_aux hbin n g.initial w hw hn

end Stage2

/-! ### Section 3: Stage 3 (One-shot Left-Corner Transform to Left Greibach 2-form) -/

private def IsLeftGreibach2 (g : ContextFreeGrammar Bool) : Prop :=
  ∀ r ∈ g.rules,
    (∃ a, r.output = [.terminal a]) ∨
    (∃ a V, r.output = [.terminal a, .nonterminal V]) ∨
    (∃ a Q V, r.output = [.terminal a, .nonterminal Q, .nonterminal V])

section Stage3

private abbrev LNT (N : Type) : Type := N ⊕ (N × N)

private def lOrig {N : Type} (A : N) : LNT N := .inl A
private def lDiff {N : Type} (A X : N) : LNT N := .inr (A, X)

private noncomputable def lgR1 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun p => ⟨p.1, [.terminal p.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lOrig p.1, [.terminal p.2]⟩)

private noncomputable def lgR2 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => ⟨p.2.1, [.terminal p.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lOrig p.1, [.terminal p.2.2, .nonterminal (lDiff p.1 p.2.1)]⟩)

private noncomputable def lgR3 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => ∃ B, ⟨p.1, [.nonterminal p.2.1, .nonterminal B]⟩ ∈ g.rules ∧
      ⟨B, [.terminal p.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lDiff p.1 p.2.1, [.terminal p.2.2]⟩)

private noncomputable def lgR4 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  ((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool)))).filter
    (fun p => ⟨p.1.1, [.nonterminal p.1.2, .nonterminal p.2.1]⟩ ∈ g.rules ∧
      ⟨p.2.2.1, [.terminal p.2.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lDiff p.1.1 p.1.2, [.terminal p.2.2.2, .nonterminal (lDiff p.2.1 p.2.2.1)]⟩)

private noncomputable def lgR5 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  ((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => ∃ B, ⟨p.2.1, [.nonterminal p.1.2, .nonterminal B]⟩ ∈ g.rules ∧
      ⟨B, [.terminal p.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lDiff p.1.1 p.1.2, [.terminal p.2.2, .nonterminal (lDiff p.1.1 p.2.1)]⟩)

private noncomputable def lgR6 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  (((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool)))).filter
    (fun p => ⟨p.1.2, [.nonterminal p.1.1.2, .nonterminal p.2.1]⟩ ∈ g.rules ∧
      ⟨p.2.2.1, [.terminal p.2.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨lDiff p.1.1.1 p.1.1.2,
        [.terminal p.2.2.2, .nonterminal (lDiff p.2.1 p.2.2.1), .nonterminal (lDiff p.1.1.1 p.1.2)]⟩)

private noncomputable def lgRules (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (LNT g.NT)) :=
  lgR1 g ∪ lgR2 g ∪ lgR3 g ∪ lgR4 g ∪ lgR5 g ∪ lgR6 g

private noncomputable abbrev lgGrammar (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    ContextFreeGrammar Bool where
  NT := LNT g.NT
  initial := lOrig g.initial
  rules := lgRules g

private lemma lgGrammar_isLeftGreibach2 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    IsLeftGreibach2 (lgGrammar g) := by
  intro r hr
  simp only [lgGrammar, lgRules, lgR1, lgR2, lgR3, lgR4, lgR5, lgR6,
    Finset.mem_union, Finset.mem_image] at hr
  rcases hr with (((((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩)
  · exact Or.inl ⟨p.2, rfl⟩
  · exact Or.inr (Or.inl ⟨p.2.2, _, rfl⟩)
  · exact Or.inl ⟨p.2.2, rfl⟩
  · exact Or.inr (Or.inl ⟨p.2.2.2, _, rfl⟩)
  · exact Or.inr (Or.inl ⟨p.2.2, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨p.2.2.2, _, _, rfl⟩)

private lemma lgRule1_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A : g.NT} {a : Bool}
    (h : ⟨A, [.terminal a]⟩ ∈ g.rules) :
    ⟨lOrig A, [.terminal a]⟩ ∈ (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(A, a), h, rfl⟩))))

private lemma lgRule2_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A X : g.NT} {a : Bool}
    (h : ⟨X, [.terminal a]⟩ ∈ g.rules) :
    ⟨lOrig A, [.terminal a, .nonterminal (lDiff A X)]⟩ ∈ (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(A, X, a), h, rfl⟩))))

private lemma lgRule3_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A X B : g.NT} {b : Bool}
    (h₁ : ⟨A, [.nonterminal X, .nonterminal B]⟩ ∈ g.rules)
    (h₂ : ⟨B, [.terminal b]⟩ ∈ g.rules) :
    ⟨lDiff A X, [.terminal b]⟩ ∈ (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(A, X, b), ⟨B, h₁, h₂⟩, rfl⟩)))

private lemma lgRule4_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A X B Z : g.NT} {b : Bool}
    (h₁ : ⟨A, [.nonterminal X, .nonterminal B]⟩ ∈ g.rules)
    (h₂ : ⟨Z, [.terminal b]⟩ ∈ g.rules) :
    ⟨lDiff A X, [.terminal b, .nonterminal (lDiff B Z)]⟩ ∈ (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR4, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨((A, X), (B, Z, b)), ⟨h₁, h₂⟩, rfl⟩))

private lemma lgRule5_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A X Y B : g.NT} {b : Bool}
    (h₁ : ⟨Y, [.nonterminal X, .nonterminal B]⟩ ∈ g.rules)
    (h₂ : ⟨B, [.terminal b]⟩ ∈ g.rules) :
    ⟨lDiff A X, [.terminal b, .nonterminal (lDiff A Y)]⟩ ∈ (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR5, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨((A, X), (Y, b)), ⟨B, h₁, h₂⟩, rfl⟩)

private lemma lgRule6_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {A X Y B Z : g.NT} {b : Bool}
    (h₁ : ⟨Y, [.nonterminal X, .nonterminal B]⟩ ∈ g.rules)
    (h₂ : ⟨Z, [.terminal b]⟩ ∈ g.rules) :
    ⟨lDiff A X, [.terminal b, .nonterminal (lDiff B Z), .nonterminal (lDiff A Y)]⟩ ∈
      (lgGrammar g).rules := by
  simp only [lgGrammar, lgRules, lgR6, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inr ⟨(((A, X), Y), (B, Z, b)), ⟨h₁, h₂⟩, rfl⟩

private def lgSpec (g : ContextFreeGrammar Bool) : LNT g.NT → List Bool → Prop
  | .inl A, w => g.Derives [.nonterminal A] (w.map Symbol.terminal)
  | .inr (A, X), w => g.Derives [.nonterminal A] (.nonterminal X :: w.map Symbol.terminal)

private lemma lgGrammar_sound_aux {g : ContextFreeGrammar Bool} [Fintype g.NT] :
    ∀ n (P : LNT g.NT) (w : List Bool),
      DerivesN (lgGrammar g) n [.nonterminal P] (w.map Symbol.terminal) →
      lgSpec g P w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P w hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      cases w <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      simp only [lgGrammar, lgRules, lgR1, lgR2, lgR3, lgR4, lgR5, lgR6,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with (((((⟨⟨A, a⟩, hAa, heq⟩ | ⟨⟨A, X, a⟩, hXa, heq⟩) |
        ⟨⟨A, X, b⟩, ⟨B, hAXB, hBb⟩, heq⟩) |
        ⟨⟨⟨A, X⟩, ⟨B, Z, b⟩⟩, ⟨hAXB, hZb⟩, heq⟩) |
        ⟨⟨⟨A, X⟩, ⟨Y, b⟩⟩, ⟨B, hYXB, hBb⟩, heq⟩) |
        ⟨⟨⟨⟨A, X⟩, Y⟩, ⟨B, Z, b⟩⟩, ⟨hYXB, hZb⟩, heq⟩)
      · cases heq
        have hw := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw
        exact derives_of_rule hAa
      · cases heq
        obtain ⟨w', rfl, hw'⟩ := derivesN_terminal_cons_iff.mp hrest
        have hspec : g.Derives [.nonterminal A] (.nonterminal X :: w'.map Symbol.terminal) :=
          ih m (by omega) (lDiff A X) w' hw'
        have hstep : g.Derives (.nonterminal X :: w'.map Symbol.terminal)
            (.terminal a :: w'.map Symbol.terminal) :=
          (derives_of_rule hXa).append_right (w'.map Symbol.terminal)
        simpa [lgSpec, lOrig] using hspec.trans hstep
      · cases heq
        have hw := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw
        have h1 := derives_of_rule hAXB
        have h2 := (derives_of_rule hBb).append_left [.nonterminal X]
        simpa [lgSpec, lDiff] using h1.trans h2
      · cases heq
        obtain ⟨w', rfl, hw'⟩ := derivesN_terminal_cons_iff.mp hrest
        have hspec : g.Derives [.nonterminal B] (.nonterminal Z :: w'.map Symbol.terminal) :=
          ih m (by omega) (lDiff B Z) w' hw'
        have hB : g.Derives [.nonterminal B] ((b :: w').map Symbol.terminal) := by
          have hstep := (derives_of_rule hZb).append_right (w'.map Symbol.terminal)
          simpa using hspec.trans hstep
        have h1 := derives_of_rule hAXB
        have h2 := hB.append_left [.nonterminal X]
        simpa [lgSpec, lDiff] using h1.trans h2
      · cases heq
        obtain ⟨w', rfl, hw'⟩ := derivesN_terminal_cons_iff.mp hrest
        have hspec : g.Derives [.nonterminal A] (.nonterminal Y :: w'.map Symbol.terminal) :=
          ih m (by omega) (lDiff A Y) w' hw'
        have hY : g.Derives [.nonterminal Y] [.nonterminal X, .terminal b] :=
          (derives_of_rule hYXB).trans ((derives_of_rule hBb).append_left [.nonterminal X])
        have hstep := hY.append_right (w'.map Symbol.terminal)
        simpa [lgSpec, lDiff] using hspec.trans hstep
      · cases heq
        obtain ⟨w', rfl, hw'⟩ := derivesN_terminal_cons_iff.mp hrest
        rcases derivesN_pair_terminals_iff.mp hw' with ⟨n₁, n₂, w₁, w₂, hsum, rfl, h₁, h₂⟩
        have hspec₁ : g.Derives [.nonterminal B] (.nonterminal Z :: w₁.map Symbol.terminal) :=
          ih n₁ (by omega) (lDiff B Z) w₁ h₁
        have hB : g.Derives [.nonterminal B] ((b :: w₁).map Symbol.terminal) := by
          have hstep := (derives_of_rule hZb).append_right (w₁.map Symbol.terminal)
          simpa using hspec₁.trans hstep
        have hspec₂ : g.Derives [.nonterminal A] (.nonterminal Y :: w₂.map Symbol.terminal) :=
          ih n₂ (by omega) (lDiff A Y) w₂ h₂
        have hY : g.Derives [.nonterminal Y] (.nonterminal X :: (b :: w₁).map Symbol.terminal) := by
          have h1 := derives_of_rule hYXB
          have h2 := hB.append_left [.nonterminal X]
          simpa using h1.trans h2
        have hstep := hY.append_right (w₂.map Symbol.terminal)
        simpa [lgSpec, lDiff, List.append_assoc] using hspec₂.trans hstep

private lemma lg_orig_cases {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {B : g.NT} {w : List Bool}
    (h : (lgGrammar g).Derives [.nonterminal (lOrig B)] (w.map Symbol.terminal)) :
    (∃ b, w = [b] ∧ ⟨B, [.terminal b]⟩ ∈ g.rules) ∨
    (∃ b Z w', w = b :: w' ∧ ⟨Z, [.terminal b]⟩ ∈ g.rules ∧
      (lgGrammar g).Derives [.nonterminal (lDiff B Z)] (w'.map Symbol.terminal)) := by
  rcases h.eq_or_head with heq | ⟨v, hp, hrest⟩
  · exfalso
    cases w <;> simp at heq
  · rw [produces_singleton_nonterminal_iff] at hp
    simp only [lgGrammar, lgRules, lgR1, lgR2, lgR3, lgR4, lgR5, lgR6,
      Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and] at hp
    rcases hp with (((((⟨⟨A, a⟩, hAa, heq⟩ | ⟨⟨A, X, a⟩, hXa, heq⟩) |
      ⟨⟨A, X, b⟩, _, heq⟩) | ⟨⟨⟨A, X⟩, ⟨B', Z, b⟩⟩, _, heq⟩) |
      ⟨⟨⟨A, X⟩, ⟨Y, b⟩⟩, _, heq⟩) | ⟨⟨⟨⟨A, X⟩, Y⟩, ⟨B', Z, b⟩⟩, _, heq⟩)
    · cases heq
      have hw := map_terminal_eq_singleton (derives_terminal_iff.mp hrest)
      exact Or.inl ⟨a, hw, hAa⟩
    · cases heq
      obtain ⟨w', rfl, hw'⟩ := derives_terminal_cons_iff.mp hrest
      exact Or.inr ⟨a, X, w', rfl, hXa, hw'⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq

private lemma lg_diff_of_binary_orig {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {A X B : g.NT} {w : List Bool}
    (hAXB : ⟨A, [.nonterminal X, .nonterminal B]⟩ ∈ g.rules)
    (hB : (lgGrammar g).Derives [.nonterminal (lOrig B)] (w.map Symbol.terminal)) :
    (lgGrammar g).Derives [.nonterminal (lDiff A X)] (w.map Symbol.terminal) := by
  rcases lg_orig_cases hB with ⟨b, rfl, hBb⟩ | ⟨b, Z, w', rfl, hZb, hBZ⟩
  · exact derives_of_rule (lgRule3_mem hAXB hBb)
  · have h1 := derives_of_rule (lgRule4_mem hAXB hZb)
    have h2 := hBZ.append_left [.terminal b]
    simpa using h1.trans h2

private lemma lg_diff_trans {g : ContextFreeGrammar Bool} [Fintype g.NT] :
    ∀ n (A Y X : g.NT) (w₁ w₂ : List Bool),
      DerivesN (lgGrammar g) n [.nonterminal (lDiff Y X)] (w₁.map Symbol.terminal) →
      (lgGrammar g).Derives [.nonterminal (lDiff A Y)] (w₂.map Symbol.terminal) →
      (lgGrammar g).Derives [.nonterminal (lDiff A X)] ((w₁ ++ w₂).map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A Y X w₁ w₂ h₁ h₂
    generalize hdst : w₁.map Symbol.terminal = dst at h₁
    cases h₁ with
    | refl =>
      exfalso
      cases w₁ <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      simp only [lgGrammar, lgRules, lgR1, lgR2, lgR3, lgR4, lgR5, lgR6,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with (((((⟨⟨A', a⟩, _, heq⟩ | ⟨⟨A', X', a⟩, _, heq⟩) |
        ⟨⟨Y', X', b⟩, ⟨B, hYXB, hBb⟩, heq⟩) |
        ⟨⟨⟨Y', X'⟩, ⟨B, Z, b⟩⟩, ⟨hYXB, hZb⟩, heq⟩) |
        ⟨⟨⟨Y', X'⟩, ⟨Y'', b⟩⟩, ⟨B, hY''XB, hBb⟩, heq⟩) |
        ⟨⟨⟨⟨Y', X'⟩, Y''⟩, ⟨B, Z, b⟩⟩, ⟨hY''XB, hZb⟩, heq⟩)
      · cases heq
      · cases heq
      · cases heq
        have hw₁ := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw₁
        have hr := derives_of_rule (lgRule5_mem (A := A) hYXB hBb)
        simpa using hr.trans (h₂.append_left [.terminal b])
      · cases heq
        obtain ⟨w₁', rfl, hw₁'⟩ := derivesN_terminal_cons_iff.mp hrest
        have hr := derives_of_rule (lgRule6_mem (A := A) hYXB hZb)
        have hstep := (derives_append hw₁'.toDerives h₂).append_left [.terminal b]
        simpa [List.append_assoc] using hr.trans hstep
      · cases heq
        obtain ⟨w₁', rfl, hw₁'⟩ := derivesN_terminal_cons_iff.mp hrest
        have hmid := ih m (by omega) A Y' Y'' w₁' w₂ hw₁' h₂
        have hr := derives_of_rule (lgRule5_mem (A := A) hY''XB hBb)
        simpa [List.append_assoc] using hr.trans (hmid.append_left [.terminal b])
      · cases heq
        obtain ⟨w₁', rfl, hw₁'⟩ := derivesN_terminal_cons_iff.mp hrest
        rcases derivesN_pair_terminals_iff.mp hw₁' with ⟨n₁, n₂, u₁, u₂, hsum, rfl, hu₁, hu₂⟩
        have hmid := ih n₂ (by omega) A Y' Y'' u₂ w₂ hu₂ h₂
        have hr := derives_of_rule (lgRule6_mem (A := A) hY''XB hZb)
        have hstep := (derives_append hu₁.toDerives hmid).append_left [.terminal b]
        simpa [List.append_assoc] using hr.trans hstep

private lemma lgGrammar_complete_aux {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hcnf : IsStrictCNF g) :
    ∀ n (A : g.NT) (w : List Bool),
      DerivesN g n [.nonterminal A] (w.map Symbol.terminal) →
      (lgGrammar g).Derives [.nonterminal (lOrig A)] (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A w hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      cases w <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      rcases hcnf ⟨A, v⟩ hp with ⟨a, ha⟩ | ⟨Y, B, hYB⟩
      · simp only at ha
        subst ha
        have hw := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw
        exact derives_of_rule (lgRule1_mem hp)
      · simp only at hYB
        subst hYB
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, h₁, h₂⟩
        have hY := ih n₁ (by omega) Y w₁ h₁
        have hB := ih n₂ (by omega) B w₂ h₂
        have hdiffAY : (lgGrammar g).Derives [.nonterminal (lDiff A Y)] (w₂.map Symbol.terminal) :=
          lg_diff_of_binary_orig hp hB
        rcases lg_orig_cases hY with ⟨a, rfl, hYa⟩ | ⟨a, Z, w₁', rfl, hZa, hYZ⟩
        · have hr := derives_of_rule (lgRule2_mem (A := A) hYa)
          simpa using hr.trans (hdiffAY.append_left [.terminal a])
        · obtain ⟨k, hk⟩ := derives_iff_exists_derivesN.mp hYZ
          have hdiffAZ := lg_diff_trans k A Y Z w₁' w₂ hk hdiffAY
          have hr := derives_of_rule (lgRule2_mem (A := A) hZa)
          simpa [List.append_assoc] using hr.trans (hdiffAZ.append_left [.terminal a])

private lemma lgGrammar_language {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hcnf : IsStrictCNF g) :
    (lgGrammar g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact lgGrammar_sound_aux n (lOrig g.initial) w hn
  · intro h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact lgGrammar_complete_aux hcnf n g.initial w hn

end Stage3

/-! ### Section 4: Stage 4 (Two-Sided Right-Spine Transform to strict CNF with DAG ranks) -/

section Stage4

private abbrev EdgeLabel (N : Type) : Type := Bool ⊕ (Bool × N)

private abbrev BiNT (N : Type) : Type :=
  Bool ⊕ N ⊕ (Bool × N) ⊕ (N × N) ⊕ (N × N × EdgeLabel N)

private def biTerm {N : Type} (a : Bool) : BiNT N := .inl a
private def biOrig {N : Type} (U : N) : BiNT N := .inr (.inl U)
private def biStep1 {N : Type} (a : Bool) (Q : N) : BiNT N := .inr (.inr (.inl (a, Q)))
private def biPath {N : Type} (U V : N) : BiNT N := .inr (.inr (.inr (.inl (U, V))))
private def biMid {N : Type} (W₁ W₂ : N) (e : EdgeLabel N) : BiNT N :=
  .inr (.inr (.inr (.inr (W₁, W₂, e))))

private def edgeToNT {N : Type} : EdgeLabel N → BiNT N
  | .inl a => biTerm a
  | .inr (a, Q) => biStep1 a Q

private def HasEdge (g : ContextFreeGrammar Bool) (U : g.NT) (e : EdgeLabel g.NT) (V : g.NT) : Prop :=
  match e with
  | .inl a => ⟨U, [.terminal a, .nonterminal V]⟩ ∈ g.rules
  | .inr (a, Q) => ⟨U, [.terminal a, .nonterminal Q, .nonterminal V]⟩ ∈ g.rules

private noncomputable def biR_term (g : ContextFreeGrammar Bool) :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (Finset.univ : Finset Bool).image (fun a => ⟨biTerm a, [.terminal a]⟩)

private noncomputable def biR_orig1 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun p => ⟨p.1, [.terminal p.2]⟩ ∈ g.rules)).image
      (fun p => ⟨biOrig p.1, [.terminal p.2]⟩)

private noncomputable def biR_orig2 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => ⟨p.2.1, [.terminal p.2.2]⟩ ∈ g.rules)).image
      (fun p => ⟨biOrig p.1, [.nonterminal (biPath p.1 p.2.1), .nonterminal (biTerm p.2.2)]⟩)

private noncomputable def biR_step1 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset g.NT)).image
    (fun p => ⟨biStep1 p.1 p.2, [.nonterminal (biTerm p.1), .nonterminal (biOrig p.2)]⟩)

private noncomputable def biR_path1a (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset Bool))).filter
    (fun p => HasEdge g p.1 (.inl p.2.2) p.2.1)).image
      (fun p => ⟨biPath p.1 p.2.1, [.terminal p.2.2]⟩)

private noncomputable def biR_path1b (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  ((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset g.NT))).filter
    (fun p => HasEdge g p.1.1 (.inr (p.2.1, p.2.2)) p.1.2)).image
      (fun p => ⟨biPath p.1.1 p.1.2, [.nonterminal (biTerm p.2.1), .nonterminal (biOrig p.2.2)]⟩)

private noncomputable def biR_path2 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  ((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset (EdgeLabel g.NT)) ×ˢ (Finset.univ : Finset (EdgeLabel g.NT)))).filter
    (fun p => ∃ W, HasEdge g p.1.1 p.2.1 W ∧ HasEdge g W p.2.2 p.1.2)).image
      (fun p => ⟨biPath p.1.1 p.1.2,
        [.nonterminal (edgeToNT p.2.1), .nonterminal (edgeToNT p.2.2)]⟩)

private noncomputable def biR_path3 (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (((((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    ((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT))) ×ˢ
    ((Finset.univ : Finset (EdgeLabel g.NT)) ×ˢ (Finset.univ : Finset (EdgeLabel g.NT)))).filter
    (fun p => HasEdge g p.1.1.1 p.2.1 p.1.2.1 ∧ HasEdge g p.1.2.2 p.2.2 p.1.1.2)).image
      (fun p => ⟨biPath p.1.1.1 p.1.1.2,
        [.nonterminal (edgeToNT p.2.1), .nonterminal (biMid p.1.2.1 p.1.2.2 p.2.2)]⟩)

private noncomputable def biR_mid (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  (((Finset.univ : Finset g.NT) ×ˢ (Finset.univ : Finset g.NT)) ×ˢ
    (Finset.univ : Finset (EdgeLabel g.NT))).image
      (fun p => ⟨biMid p.1.1 p.1.2 p.2,
        [.nonterminal (biPath p.1.1 p.1.2), .nonterminal (edgeToNT p.2)]⟩)

private noncomputable def biRules (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    Finset (ContextFreeRule Bool (BiNT g.NT)) :=
  biR_term g ∪ biR_orig1 g ∪ biR_orig2 g ∪ biR_step1 g ∪
  biR_path1a g ∪ biR_path1b g ∪ biR_path2 g ∪ biR_path3 g ∪ biR_mid g

private noncomputable abbrev biGrammar (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    ContextFreeGrammar Bool where
  NT := BiNT g.NT
  initial := biOrig g.initial
  rules := biRules g

private lemma biGrammar_isStrictCNF (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    IsStrictCNF (biGrammar g) := by
  intro r hr
  simp only [biGrammar, biRules, biR_term, biR_orig1, biR_orig2, biR_step1,
    biR_path1a, biR_path1b, biR_path2, biR_path3, biR_mid,
    Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ((((((((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) |
    ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩)
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inl ⟨p.2, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl ⟨p.2.2, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

private def biRankL {N : Type} : BiNT N → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 3
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr _))) => 3

private def biRankR {N : Type} : BiNT N → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 4
  | .inr (.inr (.inr (.inr _))) => 3

private lemma biRankL_edgeToNT_lt_two {N : Type} (e : EdgeLabel N) :
    biRankL (edgeToNT e) < 2 := by
  cases e with
  | inl _ => simp [edgeToNT, biTerm, biRankL]
  | inr p => simp [edgeToNT, biStep1, biRankL]

private lemma biRankR_edgeToNT_lt_three {N : Type} (e : EdgeLabel N) :
    biRankR (edgeToNT e) < 3 := by
  cases e with
  | inl _ => simp [edgeToNT, biTerm, biRankR]
  | inr p => simp [edgeToNT, biStep1, biRankR]

private lemma biGrammar_rankL_lt {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (A B C : BiNT g.NT)
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ (biGrammar g).rules) :
    biRankL B < biRankL A := by
  simp only [biGrammar, biRules, biR_term, biR_orig1, biR_orig2, biR_step1,
    biR_path1a, biR_path1b, biR_path2, biR_path3, biR_mid,
    Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ((((((((⟨p, _, heq⟩ | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) |
    ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩)
  · cases heq
  · cases heq
  · cases heq; simp [biOrig, biPath, biRankL]
  · cases heq; simp [biStep1, biTerm, biRankL]
  · cases heq
  · cases heq; simp [biPath, biTerm, biRankL]
  · cases heq; simpa [biPath, biRankL] using biRankL_edgeToNT_lt_two p.2.1
  · cases heq; simpa [biPath, biRankL] using biRankL_edgeToNT_lt_two p.2.1
  · cases heq; simp [biMid, biPath, biRankL]

private lemma biGrammar_rankR_lt {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (A B C : BiNT g.NT)
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ (biGrammar g).rules) :
    biRankR C < biRankR A := by
  simp only [biGrammar, biRules, biR_term, biR_orig1, biR_orig2, biR_step1,
    biR_path1a, biR_path1b, biR_path2, biR_path3, biR_mid,
    Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ((((((((⟨p, _, heq⟩ | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) |
    ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩) | ⟨p, _, heq⟩)
  · cases heq
  · cases heq
  · cases heq; simp [biOrig, biTerm, biRankR]
  · cases heq; simp [biStep1, biOrig, biRankR]
  · cases heq
  · cases heq; simp [biPath, biOrig, biRankR]
  · cases heq
    have hlt := biRankR_edgeToNT_lt_three p.2.2
    change biRankR (edgeToNT p.2.2) < 4
    omega
  · cases heq; simp [biPath, biMid, biRankR]
  · cases heq; simpa [biMid, biRankR] using biRankR_edgeToNT_lt_three p.2

private lemma biGrammar_no_unilateral_return (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    ∀ (A : (biGrammar g).NT) (x y : List Bool),
      (biGrammar g).Derives [.nonterminal A]
        (x.map Symbol.terminal ++ [.nonterminal A] ++ y.map Symbol.terminal) →
      (x = [] ↔ y = []) :=
  (biGrammar_isStrictCNF g).no_unilateral_return_of_ranks
    biRankL biRankR biGrammar_rankL_lt biGrammar_rankR_lt

private lemma biRule_term_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] (a : Bool) :
    ⟨biTerm a, [.terminal a]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_term, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))))))

private lemma biRule_orig1_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {U : g.NT} {b : Bool}
    (h : ⟨U, [.terminal b]⟩ ∈ g.rules) :
    ⟨biOrig U, [.terminal b]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_orig1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(U, b), h, rfl⟩)))))))

private lemma biRule_orig2_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] {U X : g.NT} {b : Bool}
    (h : ⟨X, [.terminal b]⟩ ∈ g.rules) :
    ⟨biOrig U, [.nonterminal (biPath U X), .nonterminal (biTerm b)]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_orig2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(U, X, b), h, rfl⟩))))))

private lemma biRule_step1_mem {g : ContextFreeGrammar Bool} [Fintype g.NT] (a : Bool) (Q : g.NT) :
    ⟨biStep1 a Q, [.nonterminal (biTerm a), .nonterminal (biOrig Q)]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_step1, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, Q), rfl⟩)))))

private lemma biRule_path1a_mem {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {U V : g.NT} {a : Bool} (h : HasEdge g U (.inl a) V) :
    ⟨biPath U V, [.terminal a]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_path1a, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(U, V, a), h, rfl⟩))))

private lemma biRule_path1b_mem {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {U V Q : g.NT} {a : Bool} (h : HasEdge g U (.inr (a, Q)) V) :
    ⟨biPath U V, [.nonterminal (biTerm a), .nonterminal (biOrig Q)]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_path1b, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨((U, V), (a, Q)), h, rfl⟩)))

private lemma biRule_path2_mem {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {U W V : g.NT} {e₁ e₂ : EdgeLabel g.NT}
    (h₁ : HasEdge g U e₁ W) (h₂ : HasEdge g W e₂ V) :
    ⟨biPath U V, [.nonterminal (edgeToNT e₁), .nonterminal (edgeToNT e₂)]⟩ ∈ (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_path2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨((U, V), (e₁, e₂)), ⟨W, h₁, h₂⟩, rfl⟩))

private lemma biRule_path3_mem {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {U W₁ W₂ V : g.NT} {e₁ e₂ : EdgeLabel g.NT}
    (h₁ : HasEdge g U e₁ W₁) (h₂ : HasEdge g W₂ e₂ V) :
    ⟨biPath U V, [.nonterminal (edgeToNT e₁), .nonterminal (biMid W₁ W₂ e₂)]⟩ ∈
      (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_path3, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨(((U, V), (W₁, W₂)), (e₁, e₂)), ⟨h₁, h₂⟩, rfl⟩)

private lemma biRule_mid_mem {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (W₁ W₂ : g.NT) (e₂ : EdgeLabel g.NT) :
    ⟨biMid W₁ W₂ e₂, [.nonterminal (biPath W₁ W₂), .nonterminal (edgeToNT e₂)]⟩ ∈
      (biGrammar g).rules := by
  simp only [biGrammar, biRules, biR_mid, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and]
  exact Or.inr ⟨((W₁, W₂), e₂), rfl⟩

private def edgeSpec (g : ContextFreeGrammar Bool) : EdgeLabel g.NT → List Bool → Prop
  | .inl a, w => w = [a]
  | .inr (a, Q), w => ∃ u, w = a :: u ∧ g.Derives [.nonterminal Q] (u.map Symbol.terminal)

private def biSpec (g : ContextFreeGrammar Bool) : BiNT g.NT → List Bool → Prop
  | .inl a, w => w = [a]
  | .inr (.inl U), w => g.Derives [.nonterminal U] (w.map Symbol.terminal)
  | .inr (.inr (.inl (a, Q))), w =>
      ∃ u, w = a :: u ∧ g.Derives [.nonterminal Q] (u.map Symbol.terminal)
  | .inr (.inr (.inr (.inl (U, V)))), w =>
      g.Derives [.nonterminal U] (w.map Symbol.terminal ++ [.nonterminal V])
  | .inr (.inr (.inr (.inr (W₁, W₂, e₂)))), w =>
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧
        g.Derives [.nonterminal W₁] (w₁.map Symbol.terminal ++ [.nonterminal W₂]) ∧
        edgeSpec g e₂ w₂

private lemma biSpec_edgeToNT {g : ContextFreeGrammar Bool} (e : EdgeLabel g.NT) (w : List Bool) :
    biSpec g (edgeToNT e) w ↔ edgeSpec g e w := by
  cases e with
  | inl a => rfl
  | inr p => rfl

private lemma hasEdge_derives {g : ContextFreeGrammar Bool} {U V : g.NT} {e : EdgeLabel g.NT}
    {w : List Bool} (he : HasEdge g U e V) (hw : edgeSpec g e w) :
    g.Derives [.nonterminal U] (w.map Symbol.terminal ++ [.nonterminal V]) := by
  cases e with
  | inl a =>
    rw [edgeSpec] at hw
    subst hw
    simpa [HasEdge] using derives_of_rule he
  | inr p =>
    rcases p with ⟨a, Q⟩
    rcases hw with ⟨u, rfl, hQ⟩
    have h1 : g.Derives [.nonterminal U] [.terminal a, .nonterminal Q, .nonterminal V] :=
      derives_of_rule he
    have h2 : g.Derives ([.terminal a] ++ [.nonterminal Q] ++ [.nonterminal V])
        ([.terminal a] ++ u.map Symbol.terminal ++ [.nonterminal V]) :=
      ((hQ.append_left [.terminal a]).append_right [.nonterminal V])
    simpa [List.append_assoc] using h1.trans h2

private lemma biGrammar_sound_aux {g : ContextFreeGrammar Bool} [Fintype g.NT] :
    ∀ n (P : BiNT g.NT) (w : List Bool),
      DerivesN (biGrammar g) n [.nonterminal P] (w.map Symbol.terminal) →
      biSpec g P w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P w hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      cases w <;> simp at hdst
    | @head m _ v _ hp hrest =>
      subst hdst
      rw [produces_singleton_nonterminal_iff] at hp
      simp only [biGrammar, biRules, biR_term, biR_orig1, biR_orig2, biR_step1,
        biR_path1a, biR_path1b, biR_path2, biR_path3, biR_mid,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with ((((((((⟨a, heq⟩ | ⟨⟨U, b⟩, hUb, heq⟩) |
        ⟨⟨U, X, b⟩, hXb, heq⟩) | ⟨⟨a, Q⟩, heq⟩) |
        ⟨⟨U, V, a⟩, hUVa, heq⟩) | ⟨⟨⟨U, V⟩, ⟨a, Q⟩⟩, hUVaQ, heq⟩) |
        ⟨⟨⟨U, V⟩, ⟨e₁, e₂⟩⟩, ⟨W, h₁, h₂⟩, heq⟩) |
        ⟨⟨⟨⟨U, V⟩, ⟨W₁, W₂⟩⟩, ⟨e₁, e₂⟩⟩, ⟨h₁, h₂⟩, heq⟩) |
        ⟨⟨⟨W₁, W₂⟩, e₂⟩, heq⟩)
      · cases heq
        exact map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
      · cases heq
        have hw := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw
        exact derives_of_rule hUb
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have hs₁ : g.Derives [.nonterminal U] (w₁.map Symbol.terminal ++ [.nonterminal X]) :=
          ih n₁ (by omega) (biPath U X) w₁ hd₁
        have hs₂ : w₂ = [b] := ih n₂ (by omega) (biTerm b) w₂ hd₂
        subst hs₂
        have hstep := (derives_of_rule hXb).append_left (w₁.map Symbol.terminal)
        simpa [biSpec, biOrig] using hs₁.trans hstep
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have hs₁ : w₁ = [a] := ih n₁ (by omega) (biTerm a) w₁ hd₁
        have hs₂ : g.Derives [.nonterminal Q] (w₂.map Symbol.terminal) :=
          ih n₂ (by omega) (biOrig Q) w₂ hd₂
        subst hs₁
        exact ⟨w₂, rfl, hs₂⟩
      · cases heq
        have hw := map_terminal_eq_singleton (derivesN_terminal_iff.mp hrest).2
        subst hw
        exact hasEdge_derives hUVa rfl
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have hs₁ : w₁ = [a] := ih n₁ (by omega) (biTerm a) w₁ hd₁
        have hs₂ : g.Derives [.nonterminal Q] (w₂.map Symbol.terminal) :=
          ih n₂ (by omega) (biOrig Q) w₂ hd₂
        subst hs₁
        exact hasEdge_derives hUVaQ ⟨w₂, rfl, hs₂⟩
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have he₁ : edgeSpec g e₁ w₁ := (biSpec_edgeToNT e₁ w₁).mp (ih n₁ (by omega) _ w₁ hd₁)
        have he₂ : edgeSpec g e₂ w₂ := (biSpec_edgeToNT e₂ w₂).mp (ih n₂ (by omega) _ w₂ hd₂)
        have d₁ := hasEdge_derives h₁ he₁
        have d₂ := hasEdge_derives h₂ he₂
        simpa [biSpec, biPath, List.append_assoc] using
          d₁.trans (d₂.append_left (w₁.map Symbol.terminal))
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have he₁ : edgeSpec g e₁ w₁ := (biSpec_edgeToNT e₁ w₁).mp (ih n₁ (by omega) _ w₁ hd₁)
        obtain ⟨u₁, u₂, rfl, hmid, he₂⟩ := ih n₂ (by omega) (biMid W₁ W₂ e₂) w₂ hd₂
        have d₁ := hasEdge_derives h₁ he₁
        have d₃ := hasEdge_derives h₂ he₂
        have d₁₂ : g.Derives [.nonterminal U]
            ((w₁ ++ u₁).map Symbol.terminal ++ [.nonterminal W₂]) := by
          simpa [List.append_assoc] using d₁.trans (hmid.append_left (w₁.map Symbol.terminal))
        simpa [biSpec, biPath, List.append_assoc] using
          d₁₂.trans (d₃.append_left ((w₁ ++ u₁).map Symbol.terminal))
      · cases heq
        rcases derivesN_pair_terminals_iff.mp hrest with ⟨n₁, n₂, w₁, w₂, hsum, rfl, hd₁, hd₂⟩
        have hs₁ : g.Derives [.nonterminal W₁] (w₁.map Symbol.terminal ++ [.nonterminal W₂]) :=
          ih n₁ (by omega) (biPath W₁ W₂) w₁ hd₁
        have hs₂ : edgeSpec g e₂ w₂ := (biSpec_edgeToNT e₂ w₂).mp (ih n₂ (by omega) _ w₂ hd₂)
        exact ⟨w₁, w₂, rfl, hs₁, hs₂⟩

private lemma biGrammar_term_derives_iff {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {a : Bool} {w : List Bool} :
    (biGrammar g).Derives [.nonterminal (biTerm a)] (w.map Symbol.terminal) ↔ w = [a] := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact biGrammar_sound_aux n (biTerm a) w hn
  · rintro rfl
    exact derives_of_rule (biRule_term_mem a)

private lemma biGrammar_step1_derives_iff {g : ContextFreeGrammar Bool} [Fintype g.NT]
    {a : Bool} {Q : g.NT} {w : List Bool} :
    (biGrammar g).Derives [.nonterminal (biStep1 a Q)] (w.map Symbol.terminal) ↔
      ∃ u, w = a :: u ∧ (biGrammar g).Derives [.nonterminal (biOrig Q)] (u.map Symbol.terminal) := by
  constructor
  · intro h
    rcases h.eq_or_head with heq | ⟨v, hp, hrest⟩
    · exfalso; cases w <;> simp at heq
    · rw [produces_singleton_nonterminal_iff] at hp
      simp only [biGrammar, biRules, biR_term, biR_orig1, biR_orig2, biR_step1,
        biR_path1a, biR_path1b, biR_path2, biR_path3, biR_mid,
        Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ((((((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', Q'⟩, _, heq⟩) |
        ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩)
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        rcases derives_pair_terminals_iff.mp hrest with ⟨w₁, w₂, rfl, h₁, h₂⟩
        have hw₁ : w₁ = [a'] := biGrammar_term_derives_iff.mp h₁
        subst hw₁
        exact ⟨w₂, rfl, h₂⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
  · rintro ⟨u, rfl, hQ⟩
    have hr := derives_of_rule (biRule_step1_mem a Q)
    have h1 : (biGrammar g).Derives [.nonterminal (biTerm a)] ([a].map Symbol.terminal) :=
      derives_of_rule (biRule_term_mem a)
    simpa using hr.trans (derives_append h1 hQ)

private inductive EdgeChain (g : ContextFreeGrammar Bool) [Fintype g.NT] :
    ℕ → g.NT → g.NT → List Bool → Prop
  | single {U V : g.NT} {e : EdgeLabel g.NT} {w : List Bool}
      (he : HasEdge g U e V)
      (hd : (biGrammar g).Derives [.nonterminal (edgeToNT e)] (w.map Symbol.terminal)) :
      EdgeChain g 1 U V w
  | cons {k : ℕ} {U W V : g.NT} {e : EdgeLabel g.NT} {w₁ w₂ : List Bool}
      (he : HasEdge g U e W)
      (hd : (biGrammar g).Derives [.nonterminal (edgeToNT e)] (w₁.map Symbol.terminal))
      (rest : EdgeChain g k W V w₂) :
      EdgeChain g (k + 1) U V (w₁ ++ w₂)

private lemma EdgeChain.split_last {g : ContextFreeGrammar Bool} [Fintype g.NT] :
    ∀ k (U V : g.NT) (w : List Bool),
      EdgeChain g (k + 2) U V w →
      ∃ (W : g.NT) (e : EdgeLabel g.NT) (w₁ w₂ : List Bool),
        w = w₁ ++ w₂ ∧ EdgeChain g (k + 1) U W w₁ ∧ HasEdge g W e V ∧
        (biGrammar g).Derives [.nonterminal (edgeToNT e)] (w₂.map Symbol.terminal) := by
  intro k
  induction k with
  | zero =>
    intro U V w hc
    cases hc with
    | cons he₁ hd₁ rest =>
      cases rest with
      | single he₂ hd₂ =>
        exact ⟨_, _, _, _, rfl, EdgeChain.single he₁ hd₁, he₂, hd₂⟩
      | cons _ _ r => cases r
  | succ k ih =>
    intro U V w hc
    cases hc with
    | cons he₁ hd₁ rest =>
      obtain ⟨W, e, u₁, u₂, rfl, hpre, he_last, hd_last⟩ := ih _ _ _ rest
      exact ⟨W, e, _ ++ u₁, u₂, by simp [List.append_assoc],
        EdgeChain.cons he₁ hd₁ hpre, he_last, hd_last⟩

private lemma biGrammar_path_of_chain {g : ContextFreeGrammar Bool} [Fintype g.NT] :
    ∀ k (U V : g.NT) (w : List Bool),
      EdgeChain g k U V w →
      (biGrammar g).Derives [.nonterminal (biPath U V)] (w.map Symbol.terminal) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U V w hc
    match k with
    | 0 => cases hc
    | 1 =>
      cases hc with
      | @single _ _ e _ he hd =>
        cases e with
        | inl a =>
          have hw : w = [a] := biGrammar_term_derives_iff.mp hd
          subst hw
          exact derives_of_rule (biRule_path1a_mem he)
        | inr p =>
          rcases p with ⟨a, Q⟩
          obtain ⟨u, rfl, hQ⟩ := biGrammar_step1_derives_iff.mp hd
          have hr := derives_of_rule (biRule_path1b_mem he)
          have ht := derives_of_rule (biRule_term_mem (g := g) a)
          simpa using hr.trans (derives_append ht hQ)
      | cons _ _ rest => cases rest
    | 2 =>
      cases hc with
      | cons he₁ hd₁ rest =>
        cases rest with
        | single he₂ hd₂ =>
          have hr := derives_of_rule (biRule_path2_mem he₁ he₂)
          rw [List.map_append]
          exact hr.trans (derives_append hd₁ hd₂)
        | cons _ _ r => cases r
    | m + 3 =>
      cases hc with
      | @cons _ _ W₁ _ _ _ _ he₁ hd₁ rest =>
        obtain ⟨W₂, e₂, u₁, u₂, rfl, hmid, he₂, hd₂⟩ := EdgeChain.split_last m W₁ V _ rest
        have hpath := ih (m + 1) (by omega) W₁ W₂ u₁ hmid
        have hr₁ := derives_of_rule (biRule_path3_mem he₁ he₂)
        have hr₂ := derives_of_rule (biRule_mid_mem W₁ W₂ e₂)
        have hmid_der : (biGrammar g).Derives [.nonterminal (biMid W₁ W₂ e₂)]
            ((u₁ ++ u₂).map Symbol.terminal) := by
          rw [List.map_append]
          exact hr₂.trans (derives_append hpath hd₂)
        rw [List.map_append]
        exact hr₁.trans (derives_append hd₁ hmid_der)

private lemma biGrammar_complete_aux {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hlg : IsLeftGreibach2 g) :
    ∀ n (U : g.NT) (w : List Bool),
      w.length ≤ n →
      g.Derives [.nonterminal U] (w.map Symbol.terminal) →
      ∃ (b : Bool) (X : g.NT), ⟨X, [.terminal b]⟩ ∈ g.rules ∧
        ((X = U ∧ w = [b]) ∨ ∃ k w', w = w' ++ [b] ∧ EdgeChain g k U X w') := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U w hlen hder
    have horig_of : ∀ (Q : g.NT) (u : List Bool), u.length < w.length →
        g.Derives [.nonterminal Q] (u.map Symbol.terminal) →
        (biGrammar g).Derives [.nonterminal (biOrig Q)] (u.map Symbol.terminal) := by
      intro Q u hlt hQu
      obtain ⟨b, X, hXb, hcase⟩ := ih u.length (by omega) Q u le_rfl hQu
      rcases hcase with ⟨rfl, rfl⟩ | ⟨k, u', rfl, hchain⟩
      · exact derives_of_rule (biRule_orig1_mem hXb)
      · have hpath := biGrammar_path_of_chain k Q X u' hchain
        have hr := derives_of_rule (biRule_orig2_mem (U := Q) hXb)
        have ht := derives_of_rule (biRule_term_mem (g := g) b)
        rw [List.map_append]
        exact hr.trans (derives_append hpath ht)
    rcases hder.eq_or_head with heq | ⟨v, hp, hrest⟩
    · exfalso; cases w <;> simp at heq
    · rw [produces_singleton_nonterminal_iff] at hp
      rcases hlg ⟨U, v⟩ hp with ⟨b, hb⟩ | ⟨a, V, hV⟩ | ⟨a, Q, V, hQV⟩
      · simp only at hb
        subst hb
        have hw := map_terminal_eq_singleton (derives_terminal_iff.mp hrest)
        exact ⟨b, U, hp, Or.inl ⟨rfl, hw⟩⟩
      · simp only at hV
        subst hV
        obtain ⟨w', rfl, hw'⟩ := derives_terminal_cons_iff.mp hrest
        obtain ⟨b, X, hXb, hcase⟩ := ih w'.length (by simp at hlen; omega) V w' le_rfl hw'
        have he : HasEdge g U (.inl a) V := hp
        have hd : (biGrammar g).Derives [.nonterminal (edgeToNT (.inl a))] ([a].map Symbol.terminal) :=
          derives_of_rule (biRule_term_mem a)
        rcases hcase with ⟨rfl, rfl⟩ | ⟨k, u, rfl, hchain⟩
        · exact ⟨b, X, hXb, Or.inr ⟨1, [a], rfl, EdgeChain.single he hd⟩⟩
        · exact ⟨b, X, hXb, Or.inr ⟨k + 1, a :: u, rfl, EdgeChain.cons he hd hchain⟩⟩
      · simp only at hQV
        subst hQV
        obtain ⟨w', rfl, hw'⟩ := derives_terminal_cons_iff.mp hrest
        rcases derives_pair_terminals_iff.mp hw' with ⟨w₁, w₂, rfl, hQ, hV⟩
        have hQ_bi : (biGrammar g).Derives [.nonterminal (biOrig Q)] (w₁.map Symbol.terminal) :=
          horig_of Q w₁ (by simp) hQ
        have he : HasEdge g U (.inr (a, Q)) V := hp
        have hd : (biGrammar g).Derives [.nonterminal (edgeToNT (.inr (a, Q)))]
            ((a :: w₁).map Symbol.terminal) :=
          biGrammar_step1_derives_iff.mpr ⟨w₁, rfl, hQ_bi⟩
        obtain ⟨b, X, hXb, hcase⟩ := ih w₂.length (by simp at hlen; omega) V w₂ le_rfl hV
        rcases hcase with ⟨rfl, rfl⟩ | ⟨k, u, rfl, hchain⟩
        · exact ⟨b, X, hXb, Or.inr ⟨1, a :: w₁, by simp, EdgeChain.single he hd⟩⟩
        · exact ⟨b, X, hXb,
            Or.inr ⟨k + 1, (a :: w₁) ++ u, by simp [List.append_assoc], EdgeChain.cons he hd hchain⟩⟩

private lemma biGrammar_language {g : ContextFreeGrammar Bool} [Fintype g.NT]
    (hlg : IsLeftGreibach2 g) :
    (biGrammar g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp h
    exact biGrammar_sound_aux n (biOrig g.initial) w hn
  · intro h
    obtain ⟨b, X, hXb, hcase⟩ := biGrammar_complete_aux hlg w.length g.initial w le_rfl h
    rcases hcase with ⟨rfl, rfl⟩ | ⟨k, w', rfl, hchain⟩
    · exact derives_of_rule (biRule_orig1_mem hXb)
    · have hpath := biGrammar_path_of_chain k g.initial X w' hchain
      have hr := derives_of_rule (biRule_orig2_mem (U := g.initial) hXb)
      have ht := derives_of_rule (biRule_term_mem (g := g) b)
      rw [List.map_append]
      exact hr.trans (derives_append hpath ht)

end Stage4

end PrimWordsH1

theorem OMA.solution : OMA.R_primitive_words_not_cf_R2_H1_R1.H1 := by
  intro Y hY
  rcases hY with ⟨G₀, rfl⟩
  let G₁ := PrimWordsH1.binGrammar G₀
  let G₂ := PrimWordsH1.cnfGrammar G₁
  let G₃ := PrimWordsH1.lgGrammar G₂
  let G₄ := PrimWordsH1.biGrammar G₃
  refine ⟨G₄, PrimWordsH1.biGrammar_isStrictCNF G₃,
    PrimWordsH1.biGrammar_no_unilateral_return G₃, ?_⟩
  intro w
  have h₄ := PrimWordsH1.biGrammar_language (g := G₃) (PrimWordsH1.lgGrammar_isLeftGreibach2 G₂)
  have h₃ := PrimWordsH1.lgGrammar_language (g := G₂) (PrimWordsH1.cnfGrammar_isStrictCNF G₁)
  have h₂ := PrimWordsH1.cnfGrammar_language (g := G₁) (PrimWordsH1.binGrammar_isBinaryForm G₀) w
  have h₁ := PrimWordsH1.binGrammar_language G₀
  rw [show G₄ = PrimWordsH1.biGrammar G₃ from rfl, h₄, h₃]
  rw [h₂, h₁]
