import OMAReductions.R_ufa_complement_exponential_R1

-- Step ufa-complement-exponential.R1.H2
-- Credit: @charlesbreeze
-- Credit: @sbkoth for the statement.
-- Credit: @winsid96 for the reduction, the unary counter encoding and the
-- equal-counter certificate. GPT-6 formalized the binary construction below.
-- Credit: M. Göös, S. Kiefer and W. Yuan for the ICALP 2022 reference in the statement.
-- Source: https://arxiv.org/abs/2612.32138
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420595
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2caf6fee1ffa939211e174edc5bd2e4e29bc6f36/reductions/ufa-complement-exponential.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5ddafec782e9e6d699ae9772d885e1d493c06aec/statements/ufa-complement-exponential.lean

theorem OMA.solution : OMA.R_ufa_complement_exponential_R1.H2 := by
  intro k n hk A cert
  obtain ⟨R, starts, follows, finals⟩ := cert
  let z : Fin k := ⟨0, hk⟩
  let pack : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
  let e := fun i : Fin n => pack (z, i)
  let count := fun p => (pack.symm p).1
  let state := fun p => (pack.symm p).2
  have count_pack (a : Fin k) (i : Fin n) : count (pack (a, i)) = a := by
    simp [count]
  have state_pack (a : Fin k) (i : Fin n) : state (pack (a, i)) = i := by
    simp [state]
  -- Overflow may reset the counter. A well-formed block never overflows.
  let next := fun a : Fin k => if h : a.val + 1 < k then (⟨a.val + 1, h⟩ : Fin k) else z
  let tick := fun p => pack (next (count p), state p)
  let B : NFA Bool (Fin (k * n)) :=
    { start := e '' A.start
      accept := e '' A.accept
      step := fun p b => if b then {tick p} else e '' A.step (state p) (count p) }
  let Q := fun p q => count p = count q ∧ R (state p) (state q)
  have liftPair (i j : Fin n) (h : R i j) : Q (e i) (e j) := by
    unfold Q e
    rw [count_pack, count_pack, state_pack, state_pack]
    exact ⟨rfl, h⟩
  refine ⟨B, e, ⟨Q, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    exact liftPair i j (starts i hi j hj (fun h => hne (congrArg e h)))
  · intro p q b s t hs ht h
    cases b with
    | false =>
      change s ∈ e '' A.step (state p) (count p) at hs
      change t ∈ e '' A.step (state q) (count q) at ht
      obtain ⟨i, hi, rfl⟩ := hs
      obtain ⟨j, hj, rfl⟩ := ht
      have ce : count p = count q := h.elim (fun u => u.1) (fun u => congrArg count u.1)
      rw [← ce] at hj
      apply liftPair
      apply follows _ _ _ _ _ hi hj
      exact h.imp (fun u => u.2)
        (fun u => ⟨congrArg state u.1, fun h' => u.2 (congrArg e h')⟩)
    | true =>
      change s = tick p at hs
      change t = tick q at ht
      subst s t
      rcases h with h | ⟨hpq, hne⟩
      · change count p = count q ∧ R (state p) (state q) at h
        unfold Q tick
        rw [count_pack, count_pack, state_pack, state_pack]
        exact ⟨congrArg next h.1, h.2⟩
      · exact (hne (congrArg tick hpq)).elim
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
    have hij : R i j := by simpa only [e, state_pack] using h.2
    exact finals i hi j hj hij
  · intro i
    change e i ∈ e '' A.accept ↔ i ∈ A.accept
    constructor
    · rintro ⟨j, hj, he⟩
      have hji : j = i := congrArg (fun p : Fin k × Fin n => p.2) (pack.injective he)
      exact hji ▸ hj
    · exact fun hi => ⟨i, hi, rfl⟩
  · intro i a
    have run (m : ℕ) (hm : m < k) :
        B.evalFrom {e i} (List.replicate m true) = {pack (⟨m, hm⟩, i)} := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ', NFA.evalFrom_append, ih (by omega),
          NFA.evalFrom_singleton, NFA.stepSet_singleton]
        change ({tick (pack (⟨m, by omega⟩, i))} : Set (Fin (k * n))) = _
        simp only [tick, count_pack, state_pack, next, dif_pos hm]
    rw [NFA.evalFrom_append, run a.val a.isLt, NFA.evalFrom_singleton,
      NFA.stepSet_singleton]
    change e '' A.step (state (pack (a, i))) (count (pack (a, i))) = _
    rw [state_pack, count_pack]
