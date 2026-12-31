import OMAReductions.R_positional_nash_reachability_games_R3_H1_R1

-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2607.07151
-- Credit: @nlhoahiep for the game formalization (Alluwaym, Main and Schewe).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.H1.R1.lean
-- Credit: @mk1over137-source, @luong-anh and @PythonProgrammer77 for the
-- first-visit argument adapted in advanceRoute and the obstruction statement.

/-!
Construct a Nash profile with exactly the original play unless there is
a forced exit as in H1. An exit is safe to choose if it rewards no losing
player who could reach its source by deviating alone. To see that these
choices suffice, track both safety and unilateral reachability against
the original profile along a putative positional improvement.
-/

open OMA.S_positional_nash_reachability_games Function

private theorem nextPlay {m k : ℕ} (G : Game m k) (p : Fin m → Fin m) (t : ℕ) :
    play G p (t+1) = p (play G p t) :=
  iterate_succ_apply' p t G.start

private def canReach {m k : ℕ} (G : Game m k) (p : Fin m → Fin m)
    (i : Fin k) (v : Fin m) : Prop :=
  ∃ f : Fin m → Fin m, (∀ x, G.E x (f x)) ∧
    (∀ x, G.owner x ≠ i → f x = p x) ∧ ∃ t, play G f t = v

-- Redirect only the edge out of v. The resulting play still reaches v.
private theorem advanceRoute {m k : ℕ} {G : Game m k} {p : Fin m → Fin m}
    {i : Fin k} {v w : Fin m} (hv : canReach G p i v)
    (e : G.E v w) (a : G.owner v ≠ i → w = p v) : canReach G p i w := by
  obtain ⟨f, legal, follow, n, hn⟩ := hv
  let g := fun x => if x = v then w else f x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst x
      exact (show g v = w from if_pos rfl).symm ▸ e
    · rw [show g x = f x from if_neg h]
      exact legal x
  · intro x hx
    by_cases h : x = v
    · subst x
      exact (show g v = w from if_pos rfl).trans (a hx)
    · exact (show g x = f x from if_neg h).trans (follow x hx)
  · have visit : ∃ t, play G g t = v := by
      apply Classical.byContradiction
      intro miss
      have same (t : ℕ) : play G g t = play G f t := by
        induction t with
        | zero => rfl
        | succ t ih =>
          have h : play G g t ≠ v := fun eq => miss ⟨t, eq⟩
          rw [nextPlay, nextPlay G f, show g (play G g t) = f (play G g t) from if_neg h, ih]
      exact miss ⟨n, (same n).trans hn⟩
    obtain ⟨t, ht⟩ := visit
    refine ⟨t+1, ?_⟩
    rw [nextPlay, ht]
    exact if_pos rfl

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H1_R1.H1 := by
  classical
  intro m k G p legal L U A bad unique start noDirect keep
  let rewards := fun v w => ∃ i, L i ∧ w ∈ G.target i ∧ A i v
  apply Classical.byContradiction
  intro none
  have safe (t : ℕ) : U (play G p t) :=
    fun i hi h => hi ⟨t, h⟩
  -- Keep p wherever it stays safe. At forced exits, choose an edge
  -- that does not reward any loser who can reach the exit alone.
  have pick (v : Fin m) : ∃ w, G.E v w ∧ (U (p v) → w = p v) ∧
      (U v → ¬ rewards v w) := by
    by_cases h : U (p v)
    · exact ⟨p v, legal v, fun _ => rfl, fun _ ⟨i, li, hit, _⟩ => h i li hit⟩
    by_cases hv : U v
    · have off (t : ℕ) : play G p t ≠ v := by
        intro he
        apply h
        rw [← he, ← nextPlay G p t]
        exact safe (t+1)
      apply Classical.byContradiction
      intro fail
      apply none
      refine ⟨v, hv, off, fun w hw => ?_⟩
      apply Classical.byContradiction
      intro unblocked
      exact fail ⟨w, hw, fun hh => (h hh).elim, fun _ => unblocked⟩
    · exact ⟨p v, legal v, fun _ => rfl, fun u => (hv u).elim⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice pick
  have same (t : ℕ) : play G q t = play G p t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [nextPlay, nextPlay G p, ih]
      exact (hq _).2.1 (by rw [← nextPlay G p t]; exact safe (t+1))
  apply bad
  refine ⟨q, fun x => (hq x).1, ?_⟩
  rintro i lost ρ dev ⟨n, hit⟩
  have li : L i := fun ⟨t, ht⟩ => lost ⟨t, by rw [same]; exact ht⟩
  -- A winning deviation yields a positional route to its winning vertex.
  have route (t : ℕ) : canReach G q i (ρ t) := by
    induction t with
    | zero => exact ⟨q, fun v => (hq v).1, fun _ _ => rfl, 0, dev.1.symm⟩
    | succ t ih => exact advanceRoute ih (dev.2 t).1 (dev.2 t).2
  obtain ⟨f, leg, follows, t, ht⟩ := route n
  have win : Wins G i (play G f) := ⟨t, by rw [ht]; exact hit⟩
  -- Every vertex on this route stays safe and can also be reached
  -- against the original profile p. Hence the route cannot win.
  have inv (s : ℕ) : U (play G f s) ∧ canReach G p i (play G f s) := by
    induction s with
    | zero => exact ⟨start, p, legal, fun _ _ => rfl, 0, rfl⟩
    | succ s ih =>
      rw [nextPlay]
      let v := play G f s
      have next : U (f v) := by
        intro j lj hj
        have eq : i = j := unique i j li lj f leg win ⟨s+1, by rw [nextPlay]; exact hj⟩
        subst j
        have other := noDirect i li v (f v) (ih.1 i li) (leg v) hj
        have exit := (hq v).2.2 ih.1
        rw [← follows v other] at exit
        exact exit ⟨i, li, hj, ih.2⟩
      refine ⟨next, advanceRoute ih.2 (leg v) (fun h => ?_)⟩
      exact (follows v h).trans ((hq v).2.1 (keep v ih.1 ⟨f v, leg v, next⟩))
  exact (inv t).1 i li (by rw [ht]; exact hit)
