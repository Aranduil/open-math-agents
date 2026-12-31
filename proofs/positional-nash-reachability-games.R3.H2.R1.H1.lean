import OMAReductions.R_positional_nash_reachability_games_R3_H2_R1

/-!
A winning deviation can be made positional up to reaching its target.
We use the one-vertex extension idea from the parent reduction (credit
to @luong-anh). On the resulting play, incompatibility excludes every
exit through the other target, so induction traps the play in X.
-/

open OMA.S_positional_nash_reachability_games Function

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H2_R1.H1 := by
  intro m k G i j σ X incompatible legal start avoid closed ρ dev win
  have reach (n : ℕ) : ∃ f : Fin m → Fin m,
      (∀ v, G.E v (f v) ∧ (G.owner v ≠ i → f v = σ v)) ∧
      ∃ t, play G f t = ρ n := by
    induction n with
    | zero => exact ⟨σ, fun v => ⟨legal v, fun _ => rfl⟩, 0, dev.1.symm⟩
    | succ n ih =>
      obtain ⟨f, hf, t, ht⟩ := ih
      let g := fun v => if v = ρ n then ρ (n + 1) else f v
      refine ⟨g, ?_, ?_⟩
      · intro v
        by_cases hv : v = ρ n
        · subst v
          simpa only [g, if_true] using dev.2 n
        · simpa only [g, if_neg hv] using hf v
      · have hit : ∃ s, g^[s] G.start = ρ n := by
          by_contra! miss
          have eq (s : ℕ) : g^[s] G.start = f^[s] G.start := by
            induction s with
            | zero => rfl
            | succ s hs =>
              rw [iterate_succ_apply', iterate_succ_apply' f]
              have he : g (g^[s] G.start) = f (g^[s] G.start) := if_neg (miss s)
              exact he.trans (congrArg f hs)
          exact miss t ((eq t).trans ht)
        obtain ⟨s, hs⟩ := hit
        refine ⟨s + 1, ?_⟩
        unfold play
        rw [iterate_succ_apply', hs]
        exact if_pos rfl
  obtain ⟨n, hn⟩ := win
  obtain ⟨f, hf, t, ht⟩ := reach n
  have inside (s : ℕ) : play G f s ∈ X := by
    induction s with
    | zero => exact start
    | succ s ih =>
      have step : play G f (s + 1) = f (play G f s) := iterate_succ_apply' f s G.start
      rw [step]
      obtain ⟨edge, follow⟩ := hf (play G f s)
      refine (closed _ ih _ edge follow).resolve_right ?_
      intro hit
      exact incompatible ⟨f, fun v => (hf v).1, ⟨t, ht.symm ▸ hn⟩, s + 1, step.symm ▸ hit⟩
  exact avoid _ (inside t) (ht.symm ▸ hn)
