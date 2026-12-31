import OMAReductions.R_one_rule_srs_termination_decidable_R1_H3_R1

-- Step one-rule-srs-termination-decidable.R1.H3.R1.H1
-- Credit: @charlesbreeze, Gemini Neon (proof draft), OpenAI GPT-6 (review and simplification).
-- Credit: @winsid96 for the bounded-retreat reduction, @kumagi for the binary reduction.
-- Credit: @vmancier for the Lean statement of RTA problem 21b.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421584
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/one-rule-srs-termination-decidable.R1.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b04fef20a59a83183c41bc6e53b7181822eea762/reductions/one-rule-srs-termination-decidable.R1.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420015
-- Source: https://lefttosolve.com/r/129969
-- Source: https://wiki.lefttosolve.com/api/problem/one-rule-srs-termination-decidable
-- Source: https://dl.acm.org/doi/10.5555/647201.760101
-- Source: https://www.cs.tau.ac.il/~nachum/rtaloop/problems/21.html
-- Source: https://arxiv.org/abs/2608.19397 (sections 5.1 and 5.5, cited in the reduction)

/- At each word, choose the leftmost rewrite that still admits an infinite continuation.
If the next rewrite lies entirely in the untouched prefix, it can be performed first
and followed by the original rewrite. The resulting word has the same infinite tail,
so minimality rules out a jump to the left by more than the length of the left side.
The construction works over any alphabet encoded by natural numbers. -/

open OMA.S_one_rule_srs_termination_decidable

private def NonTerm (l r u : List ℕ) : Prop :=
  ∃ f : ℕ → List ℕ, f 0 = u ∧ ∀ n, Step l r (f n) (f (n + 1))

private lemma nonTerm_step {l r u : List ℕ} (h : NonTerm l r u) :
    ∃ x y : List ℕ, u = x ++ l ++ y ∧ NonTerm l r (x ++ r ++ y) := by
  rcases h with ⟨f, hf0, hstep⟩
  have h0 : Step l r u (f 1) := by
    rw [← hf0]
    exact hstep 0
  rcases h0 with ⟨x, y, hu, hf1⟩
  exact ⟨x, y, hu, fun n => f (n + 1), hf1, fun n => hstep (n + 1)⟩

private lemma nonTerm_prepend {l r u v : List ℕ} (huv : Step l r u v) (hv : NonTerm l r v) :
    NonTerm l r u := by
  rcases hv with ⟨f, hf0, hstep⟩
  refine ⟨fun n => match n with | 0 => u | k + 1 => f k, rfl, fun n => ?_⟩
  cases n with
  | zero =>
    dsimp only
    rw [hf0]
    exact huv
  | succ k =>
    exact hstep k

private lemma exists_min_step {l r u : List ℕ} (h : NonTerm l r u) :
    ∃ x y : List ℕ, u = x ++ l ++ y ∧ NonTerm l r (x ++ r ++ y) ∧
      ∀ x' y' : List ℕ, u = x' ++ l ++ y' → NonTerm l r (x' ++ r ++ y') → x.length ≤ x'.length := by
  have hex : ∃ m : ℕ, ∃ x y : List ℕ, x.length = m ∧ u = x ++ l ++ y ∧ NonTerm l r (x ++ r ++ y) := by
    rcases nonTerm_step h with ⟨x, y, hu, hnt⟩
    exact ⟨x.length, x, y, rfl, hu, hnt⟩
  classical
  obtain ⟨x, y, hlen, hu, hnt⟩ := Nat.find_spec hex
  refine ⟨x, y, hu, hnt, fun x' y' hu' hnt' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨x', y', rfl, hu', hnt'⟩

private structure StepState (l r : List ℕ) where
  u : List ℕ
  x : List ℕ
  y : List ℕ
  eq_u : u = x ++ l ++ y
  nt_next : NonTerm l r (x ++ r ++ y)
  minimal : ∀ x' y' : List ℕ, u = x' ++ l ++ y' → NonTerm l r (x' ++ r ++ y') → x.length ≤ x'.length

private noncomputable def mkStepState (l r u : List ℕ) (h : NonTerm l r u) : StepState l r :=
  let h1 := exists_min_step h
  let x := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let y := Classical.choose h2
  let h3 := Classical.choose_spec h2
  { u := u
    x := x
    y := y
    eq_u := h3.1
    nt_next := h3.2.1
    minimal := h3.2.2 }

private noncomputable def minRun (l r u₀ : List ℕ) (hu₀ : NonTerm l r u₀) : ℕ → StepState l r
  | 0 => mkStepState l r u₀ hu₀
  | n + 1 =>
    let s := minRun l r u₀ hu₀ n
    mkStepState l r (s.x ++ r ++ s.y) s.nt_next

theorem OMA.solution : OMA.R_one_rule_srs_termination_decidable_R1_H3_R1.H1 := by
  intro l r _ hnt
  have hex : ∃ f : ℕ → List ℕ, ∀ n, Step l r (f n) (f (n + 1)) :=
    Classical.byContradiction hnt
  rcases hex with ⟨f, hf⟩
  have hu₀ : NonTerm l r (f 0) := ⟨f, rfl, hf⟩
  let run := minRun l r (f 0) hu₀
  refine ⟨fun n => (run n).x, fun n => (run n).y, l.length,
    fun n => (run (n + 1)).eq_u, fun n => ?_⟩
  -- When the left side of the next rewrite extends past the current
  -- position the length bound holds immediately. Otherwise swap the steps.
  have heq : (run n).x ++ (r ++ (run n).y) = ((run (n + 1)).x ++ l) ++ (run (n + 1)).y := by
    rw [← List.append_assoc (run n).x r (run n).y]
    exact (run (n + 1)).eq_u
  rcases List.append_eq_append_iff.mp heq with ⟨z, hx, _⟩ | ⟨z, hx, hy⟩
  · change (run n).x.length ≤ (run (n + 1)).x.length + l.length
    rw [← List.length_append, hx, List.length_append]
    exact Nat.le_add_right _ _
  · have hu : (run n).u = (run (n + 1)).x ++ l ++ (z ++ l ++ (run n).y) := by
      rw [(run n).eq_u, hx]
      simp only [List.append_assoc]
    have hcomm :
        Step l r ((run (n + 1)).x ++ r ++ (z ++ l ++ (run n).y))
          ((run (n + 1)).x ++ r ++ (run (n + 1)).y) := by
      refine ⟨(run (n + 1)).x ++ r ++ z, (run n).y, ?_, ?_⟩
      · simp only [List.append_assoc]
      · rw [hy]
        simp only [List.append_assoc]
    have hnt' : NonTerm l r ((run (n + 1)).x ++ r ++ (z ++ l ++ (run n).y)) :=
      nonTerm_prepend hcomm (run (n + 1)).nt_next
    have hmin : ((run n).x).length ≤ ((run (n + 1)).x).length :=
      (run n).minimal (run (n + 1)).x (z ++ l ++ (run n).y) hu hnt'
    exact hmin.trans (Nat.le_add_right _ _)
