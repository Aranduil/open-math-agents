import OMAReductions.R_positional_nash_reachability_games_R3_H4_R1

-- Credit: @GusEllerm

namespace OMA.P_positional_nash_reachability_games_R3_H4_R1_H1

open OMA.S_positional_nash_reachability_games

private lemma shortest_deviation_positional {m k : ℕ} (G : Game m k) (f : Fin m → Fin m)
    (i : Fin k) (hf : ∀ v, G.E v (f v)) (hex : ∃ ρ, IsDeviation G f i ρ ∧ Wins G i ρ) :
    ∃ (g : Fin m → Fin m) (d : Fin m), (∀ v, G.E v (g v)) ∧
      (∀ v, G.owner v ≠ i → g v = f v) ∧ play G g d.val ∈ G.target i ∧
      (∀ t < d.val, play G g t ∉ G.target i) ∧
      ∀ r s, r < s → s ≤ d.val → play G g r ≠ play G g s := by
  classical
  have hhit : ∃ d : ℕ, ∃ ρ, IsDeviation G f i ρ ∧ ρ d ∈ G.target i := by
    obtain ⟨ρ, hdev, t, ht⟩ := hex
    exact ⟨t, ρ, hdev, ht⟩
  let d : ℕ := Nat.find hhit
  obtain ⟨ρ, hdev, hρd⟩ := Nat.find_spec hhit
  have hfirst : ∀ t < d, ρ t ∉ G.target i := by
    intro t ht hmem
    exact Nat.find_min hhit ht ⟨ρ, hdev, hmem⟩
  have hnodup : ∀ r s, r < s → s ≤ d → ρ r ≠ ρ s := by
    intro r s hrs hsd heq
    let ρ' : ℕ → Fin m := fun t => if t < r then ρ t else ρ (t + (s - r))
    have hdev' : IsDeviation G f i ρ' := by
      refine ⟨?_, ?_⟩
      · simp only [ρ']
        split_ifs with h0
        · exact hdev.1
        · have hr0 : r = 0 := by omega
          subst hr0
          simpa [Nat.sub_zero, ← heq] using hdev.1
      · intro t
        simp only [ρ']
        by_cases ht1 : t + 1 < r
        · have ht : t < r := by omega
          simp only [ht, ht1, ↓reduceIte]
          exact hdev.2 t
        · by_cases ht : t < r
          · have htr : t + 1 = r := by omega
            simp only [ht, ht1, ↓reduceIte]
            have hstep : t + 1 + (s - r) = s := by omega
            rw [hstep, ← heq, ← htr]
            exact hdev.2 t
          · simp only [ht, ht1, ↓reduceIte]
            have hstep : t + 1 + (s - r) = (t + (s - r)) + 1 := by omega
            rw [hstep]
            exact hdev.2 (t + (s - r))
    have hmem' : ρ' (d - (s - r)) ∈ G.target i := by
      have hge : ¬ (d - (s - r) < r) := by omega
      simp only [ρ', hge, ↓reduceIte]
      have hadd : d - (s - r) + (s - r) = d := by omega
      rw [hadd]
      exact hρd
    exact Nat.find_min hhit (show d - (s - r) < d by omega) ⟨ρ', hdev', hmem'⟩
  have hdm : d < m := by
    have hinj : Function.Injective (fun t : Fin (d + 1) => ρ t.val) := by
      intro a b hab
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact (hnodup a.val b.val h (by omega) hab).elim
      · exact Fin.ext h
      · exact (hnodup b.val a.val h (by omega) hab.symm).elim
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  let g : Fin m → Fin m := fun v =>
    if h : ∃ t < d, ρ t = v then ρ (Classical.choose h + 1) else f v
  have hgE : ∀ v, G.E v (g v) := by
    intro v
    simp only [g]
    split_ifs with h
    · obtain ⟨_, htv⟩ := Classical.choose_spec h
      have he := (hdev.2 (Classical.choose h)).1
      rwa [htv] at he
    · exact hf v
  have hgO : ∀ v, G.owner v ≠ i → g v = f v := by
    intro v hown
    simp only [g]
    split_ifs with h
    · obtain ⟨_, htv⟩ := Classical.choose_spec h
      have hown' : G.owner (ρ (Classical.choose h)) ≠ i := by rwa [htv]
      have ho := (hdev.2 (Classical.choose h)).2 hown'
      rwa [htv] at ho
    · rfl
  have hplay : ∀ t ≤ d, play G g t = ρ t := by
    intro t ht
    induction t with
    | zero => exact hdev.1.symm
    | succ t ih =>
      have htd : t < d := by omega
      change g^[t + 1] G.start = ρ (t + 1)
      rw [Function.iterate_succ_apply']
      change g (play G g t) = ρ (t + 1)
      rw [ih (by omega)]
      have hex' : ∃ s < d, ρ s = ρ t := ⟨t, htd, rfl⟩
      simp only [g, dif_pos hex']
      obtain ⟨hsd, hseq⟩ := Classical.choose_spec hex'
      have hteq : Classical.choose hex' = t := by
        rcases lt_trichotomy (Classical.choose hex') t with h | h | h
        · exact (hnodup _ _ h (by omega) hseq).elim
        · exact h
        · exact (hnodup _ _ h (by omega) hseq.symm).elim
      rw [hteq]
  refine ⟨g, ⟨d, hdm⟩, hgE, hgO, ?_, ?_, ?_⟩
  · rw [hplay d (le_refl d)]
    exact hρd
  · intro t ht
    rw [hplay t (le_of_lt ht)]
    exact hfirst t ht
  · intro r s hrs hsd
    rw [hplay r (le_trans (le_of_lt hrs) hsd), hplay s hsd]
    exact hnodup r s hrs hsd

end OMA.P_positional_nash_reachability_games_R3_H4_R1_H1

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H4_R1.H1 := by
  intro m k G f i hf hex
  exact OMA.P_positional_nash_reachability_games_R3_H4_R1_H1.shortest_deviation_positional G f i hf hex
