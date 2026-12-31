import OMAReductions.R_co_context_free_period_growth_R1
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @mikkolaaks0
-- Source: https://arxiv.org/abs/2601.13058
-- Unary single-cycle-cut hypothesis by @thatoneguy006. Related ideas from
-- @Harry-Jing and @SirMacke on the cover and shared chains respectively.

-- Decompose the length of a unary yield among the current symbols.
-- A local invariant propagates backwards over arbitrary rewrites,
-- irrespective of which nonterminal is rewritten first.
private def partitionLen {α : Type} (P : α → ℕ → Prop) : List α → ℕ → Prop
  | [], n => n = 0
  | x :: u, n => ∃ i j, n = i + j ∧ P x i ∧ partitionLen P u j

private lemma splitLen {α : Type} {P : α → ℕ → Prop}
    (u v : List α) (n : ℕ) (h : partitionLen P (u ++ v) n) :
    ∃ i j, n = i + j ∧ partitionLen P u i ∧ partitionLen P v j := by
  induction u generalizing n with
  | nil => exact ⟨0, n, by simp, rfl, h⟩
  | cons a u ih =>
    obtain ⟨i, k, rfl, hi, hk⟩ := h
    obtain ⟨j, l, rfl, hj, hl⟩ := ih k hk
    exact ⟨i+j, l, (Nat.add_assoc i j l).symm, ⟨i, j, rfl, hi, hj⟩, hl⟩

private lemma liftUnary (F : ContextFreeGrammar Unit)
    (P : Symbol Unit F.NT → ℕ → Prop) (one : P (.terminal ()) 1)
    (step : ∀ r ∈ F.rules, ∀ n, partitionLen P r.output n → P (.nonterminal r.input) n)
    (n : ℕ) (hn : List.replicate n () ∈ F.language) : P (.nonterminal F.initial) n := by
  have localStep (r : ContextFreeRule Unit F.NT) (hr : r ∈ F.rules)
      {u v} (e : r.Rewrites u v) : ∀ m, partitionLen P v m → partitionLen P u m := by
    induction e with
    | head s =>
      intro m h
      obtain ⟨i, j, eq, a, b⟩ := splitLen r.output s m h
      exact ⟨i, j, eq, step r hr i a, b⟩
    | cons x _ ih =>
      intro m h
      obtain ⟨i, j, eq, a, b⟩ := h
      exact ⟨i, j, eq, a, ih j b⟩
  have seed (m : ℕ) : partitionLen P ((List.replicate m ()).map Symbol.terminal) m := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.map_cons]
      exact ⟨1, k, by omega, one, ih⟩
  have back (u : List (Symbol Unit F.NT))
      (h : F.Derives u ((List.replicate n ()).map Symbol.terminal)) : partitionLen P u n := by
    refine Relation.ReflTransGen.head_induction_on h (seed n) ?_
    intro a b e _ ih
    obtain ⟨r, hr, hrew⟩ := e
    exact localStep r hr hrew n ih
  obtain ⟨i, j, eq, h, hj⟩ := back [.nonterminal F.initial] hn
  change j = 0 at hj
  rwa [show n = i by omega]

private def yieldsLen (F : ContextFreeGrammar Unit) (u : List (Symbol Unit F.NT)) (n : ℕ) :=
  F.Derives u ((List.replicate n ()).map Symbol.terminal)

private lemma yieldsSum {F : ContextFreeGrammar Unit} {u v : List (Symbol Unit F.NT)}
    {i j : ℕ} (a : yieldsLen F u i) (b : yieldsLen F v j) : yieldsLen F (u ++ v) (i+j) := by
  unfold yieldsLen at *
  rw [List.replicate_add, List.map_append]
  exact (ContextFreeGrammar.Derives.append_right a v).trans
    (ContextFreeGrammar.Derives.append_left b _)

-- A word of capacity k always yields at most k*M letters under the
-- no-shift hypothesis. Beyond k letters it contains one substitutable
-- occurrence of the start symbol whose old yield accounts for at most M.
private def tracked (F : ContextFreeGrammar Unit) (M k : ℕ)
    (u : List (Symbol Unit F.NT)) (n : ℕ) : Prop :=
  yieldsLen F u n ∧ n ≤ k*M ∧ (k < n →
    ∃ p : ℕ, p ≤ n ∧ n ≤ p+M ∧
      ∀ t : ℕ, List.replicate t () ∈ F.language → yieldsLen F u (t+p))

private lemma trackedSum {F : ContextFreeGrammar Unit} {M k l i j : ℕ}
    {u v : List (Symbol Unit F.NT)} (a : tracked F M k u i) (b : tracked F M l v j) :
    tracked F M (k+l) (u++v) (i+j) := by
  refine ⟨yieldsSum a.1 b.1, ?_, ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add a.2.1 b.2.1
  intro h
  by_cases left : k < i
  · obtain ⟨p, hp, hi, sub⟩ := a.2.2 left
    refine ⟨p+j, by omega, by omega, ?_⟩
    intro t ht
    rw [← Nat.add_assoc]
    exact yieldsSum (sub t ht) b.1
  · obtain ⟨p, hp, hj, sub⟩ := b.2.2 (by omega)
    refine ⟨i+p, by omega, by omega, ?_⟩
    intro t ht
    rw [show t + (i+p) = i + (t+p) by omega]
    exact yieldsSum a.1 (sub t ht)

private lemma trackedList {F : ContextFreeGrammar Unit} {M : ℕ}
    (c : Symbol Unit F.NT → ℕ) {u : List (Symbol Unit F.NT)} {n : ℕ}
    (h : partitionLen (fun x => tracked F M (c x) [x]) u n) :
    tracked F M (u.map c).sum u n := by
  induction u generalizing n with
  | nil =>
    change n = 0 at h
    subst n
    exact ⟨Relation.ReflTransGen.refl, Nat.zero_le _, fun bad => (Nat.not_lt_zero _ bad).elim⟩
  | cons x u ih =>
    obtain ⟨i, j, rfl, a, b⟩ := h
    simpa only [List.map_cons, List.sum_cons, List.singleton_append] using trackedSum a (ih b)

private lemma binaryCap {α : Type} (c : α → ℕ) (u : List α) (k : ℕ)
    (len : u.length ≤ 2) (small : ∀ x ∈ u, 2*c x ≤ k) : (u.map c).sum ≤ k := by
  cases u with
  | nil => simp
  | cons x u =>
    have a := small x (by simp)
    cases u with
    | nil => simp; omega
    | cons y u =>
      have b := small y (by simp)
      simp only [List.length_cons] at len
      have eq : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst u
      simp
      omega

private theorem grammarShift (F : ContextFreeGrammar Unit) (M : ℕ) (hM : 1 ≤ M)
    (C : F.NT → ℕ) (bounds : ∀ v, 2 ≤ C v ∧ C v ≤ M)
    (hr : ∀ r ∈ F.rules, r.output.length ≤ 2 ∧ ∀ v : F.NT,
      Symbol.nonterminal v ∈ r.output → v = F.initial ∨ 2*C v ≤ C r.input) :
    (∀ n > M, List.replicate n () ∉ F.language) ∨
      ∃ p : ℕ, 0 < p ∧ p ≤ M*M ∧ ∀ n : ℕ, List.replicate n () ∈ F.language →
        List.replicate (n+p) () ∈ F.language := by
  classical
  apply or_iff_not_imp_right.mpr
  intro noShift
  let c : Symbol Unit F.NT → ℕ
    | .terminal _ => 1
    | .nonterminal v => if v = F.initial then 1 else C v
  let P := fun x => tracked F M (c x) [x]
  have one : P (.terminal ()) 1 := by
    change tracked F M 1 [.terminal ()] 1
    exact ⟨Relation.ReflTransGen.refl, by simpa using hM, fun h => (Nat.lt_irrefl _ h).elim⟩
  have step (r : ContextFreeRule Unit F.NT) (mem : r ∈ F.rules) (n : ℕ)
      (h : partitionLen P r.output n) : P (.nonterminal r.input) n := by
    obtain ⟨len, small⟩ := hr r mem
    have cap : (r.output.map c).sum ≤ C r.input := by
      apply binaryCap c r.output _ len
      intro x hx
      have low := (bounds r.input).1
      cases x with
      | terminal t => simpa [c] using low
      | nonterminal v =>
        by_cases e : v = F.initial
        · simpa [c, e] using low
        · simpa [c, e] using (small v hx).resolve_left e
    have data : tracked F M (r.output.map c).sum r.output n := trackedList c h
    have rule : F.Produces [.nonterminal r.input] r.output :=
      ⟨r, mem, ContextFreeRule.Rewrites.input_output⟩
    have bound := data.2.1.trans (Nat.mul_le_mul_right M cap)
    have deriv : yieldsLen F [.nonterminal r.input] n :=
      ContextFreeGrammar.Produces.trans_derives rule data.1
    change tracked F M (c (.nonterminal r.input)) [.nonterminal r.input] n
    by_cases start : r.input = F.initial
    · -- A long yield at the root would force a positive shift for every accepted length.
      have hn : n ≤ M := by
        by_contra! long
        have top := (bounds r.input).2
        obtain ⟨p, hp, close, sub⟩ := data.2.2 (by omega)
        refine noShift ⟨p, by omega, hp.trans (bound.trans (Nat.mul_le_mul_right M top)), ?_⟩
        intro t ht
        have out : yieldsLen F [.nonterminal r.input] (t+p) :=
          ContextFreeGrammar.Produces.trans_derives rule (sub t ht)
        rw [start] at out
        exact out
      rw [start, show c (.nonterminal F.initial) = 1 by simp [c]]
      rw [start] at deriv
      refine ⟨deriv, by simpa using hn, ?_⟩
      intro _
      refine ⟨0, Nat.zero_le _, by omega, ?_⟩
      intro t ht
      rw [Nat.add_zero]
      exact ht
    · rw [show c (.nonterminal r.input) = C r.input by simp [c, start]]
      refine ⟨deriv, bound, ?_⟩
      intro large
      obtain ⟨p, hp, close, sub⟩ := data.2.2 (lt_of_le_of_lt cap large)
      exact ⟨p, hp, close, fun t ht =>
        ContextFreeGrammar.Produces.trans_derives rule (sub t ht)⟩
  intro n hn mem
  have out : tracked F M (c (.nonterminal F.initial)) [.nonterminal F.initial] n :=
    liftUnary F P one step n mem
  have small : n ≤ M := by simpa [c] using out.2.1
  exact (Nat.not_le_of_lt hn) small

-- Compress an arbitrary ranking to at most one level per nonterminal.
-- Each level doubles capacity, and substitution thus costs at most 4^|NT|.
private theorem smallShift (F : ContextFreeGrammar Unit) [Finite F.NT] (rank : F.NT → ℕ)
    (hr : ∀ r ∈ F.rules, r.output.length ≤ 2 ∧ ∀ v : F.NT,
      Symbol.nonterminal v ∈ r.output → v = F.initial ∨ rank v < rank r.input) :
    (∀ n > 2 ^ Nat.card F.NT, List.replicate n () ∉ F.language) ∨
      ∃ p : ℕ, 0 < p ∧ p ≤ 4 ^ Nat.card F.NT ∧ ∀ n : ℕ, List.replicate n () ∈ F.language →
        List.replicate (n+p) () ∈ F.language := by
  classical
  let _ := Fintype.ofFinite F.NT
  let low := fun v : F.NT => Finset.univ.filter fun w => rank w < rank v
  let C := fun v => 2 ^ ((low v).card + 1)
  have size (v : F.NT) : (low v).card < Nat.card F.NT := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _, fun e => lt_irrefl _ (Finset.mem_filter.mp (e (Finset.mem_univ v))).2⟩
  have bound (v : F.NT) : 2 ≤ C v ∧ C v ≤ 2 ^ Nat.card F.NT := by
    constructor
    · exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
    · exact Nat.pow_le_pow_right (by decide) (size v)
  have compat : ∀ r ∈ F.rules, r.output.length ≤ 2 ∧ ∀ v : F.NT,
      Symbol.nonterminal v ∈ r.output → v = F.initial ∨ 2*C v ≤ C r.input := by
    intro r mem
    refine ⟨(hr r mem).1, ?_⟩
    intro v hv
    rcases (hr r mem).2 v hv with e | lt
    · exact .inl e
    right
    have more : (low v).card < (low r.input).card := by
      apply Finset.card_lt_card
      constructor
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hw).2 lt⟩
      · intro e
        have h : v ∈ low r.input := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (e h)).2
    dsimp only [C]
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (4 : ℕ) = 2*2 by decide, mul_pow]
  exact grammarShift F _ (Nat.pow_pos (by decide : 0 < 2)) C bound compat

theorem OMA.solution : OMA.R_co_context_free_period_growth_R1.H2 := by
  refine ⟨Real.log 4, Real.log_nonneg (by norm_num), ?_⟩
  rintro F fin ⟨rank,hr⟩
  let _ : Finite F.NT := fin
  rw [mul_comm (Real.log 4), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  rcases smallShift F rank hr with short | ⟨p,hp,le,shift⟩
  · refine ⟨1,2^Nat.card F.NT+1,by decide,?_,?_⟩
    · push_cast
      exact one_le_pow₀ (by norm_num)
    · intro j hj mem
      exact (short j hj mem).elim
  · exact ⟨p,0,hp,by exact_mod_cast le,fun j _ => shift j⟩
