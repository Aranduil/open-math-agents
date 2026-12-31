import OMAReductions.R_e_det_exact_matching_R1

/-!
# Opposite Corner of an Interval of Perfect Matchings

Proves that for any three fixed-point-free involutions `a, b, c : Fin n → Fin n` on `adj`
with `∀ i, b i = a i ∨ b i = c i`, the complementary map
`d i := if b i = a i then c i else a i`
is again a fixed-point-free involution on `adj` satisfying
`∀ i, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i)` and `w a + w c = w b + w d`.
-/

theorem OMA.solution : OMA.R_e_det_exact_matching_R1.H1 := by
  intro n adj test P w a b c ha hb hc hmid
  let d : Fin n → Fin n := fun i => if b i = a i then c i else a i
  have hsplit : ∀ i : Fin n, (b i = a i ∧ d i = c i) ∨ (b i = c i ∧ d i = a i) := by
    intro i
    by_cases h : b i = a i
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨(hmid i).resolve_left h, if_neg h⟩
  have hd_inv : ∀ i : Fin n, d (d i) = i := by
    intro i
    by_cases h : b i = a i
    · have hdi : d i = c i := if_pos h
      rw [hdi]
      dsimp only [d]
      by_cases h2 : b (c i) = a (c i)
      · rw [if_pos h2, hc.1 i]
      · rw [if_neg h2]
        have hbc : b (c i) = c (c i) := (hmid (c i)).resolve_left h2
        rw [hc.1 i] at hbc
        have hca : c i = a i := by
          have := congrArg b hbc
          rw [hb.1 (c i), h] at this
          exact this
        rw [hca, ha.1 i]
    · have hbi : b i = c i := (hmid i).resolve_left h
      have hdi : d i = a i := if_neg h
      rw [hdi]
      dsimp only [d]
      by_cases h2 : b (a i) = a (a i)
      · rw [if_pos h2]
        rw [ha.1 i] at h2
        have hac : a i = c i := by
          have := congrArg b h2
          rw [hb.1 (a i), hbi] at this
          exact this
        rw [hac, hc.1 i]
      · rw [if_neg h2, ha.1 i]
  have hd_ne : ∀ i : Fin n, d i ≠ i := by
    intro i
    rcases hsplit i with ⟨_, hdi⟩ | ⟨_, hdi⟩
    · rw [hdi]; exact hc.2.1 i
    · rw [hdi]; exact ha.2.1 i
  have hd_adj : ∀ i : Fin n, adj i (d i) = true := by
    intro i
    rcases hsplit i with ⟨_, hdi⟩ | ⟨_, hdi⟩
    · rw [hdi]; exact hc.2.2 i
    · rw [hdi]; exact ha.2.2 i
  have hw_eq : w a + w c = w b + w d := by
    have hcard (m : Fin n → Fin n) :
        w m = ∑ i : Fin n, if test i (m i) = true then 1 else 0 := by
      dsimp only [w]
      rw [Finset.sum_boole]
      simp
    rw [hcard a, hcard c, hcard b, hcard d, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hsplit i with ⟨hba, hdc⟩ | ⟨hbc, hda⟩
    · rw [hba, hdc]
    · rw [hbc, hda, add_comm]
  exact ⟨d, ⟨hd_inv, hd_ne, hd_adj⟩, hsplit, hw_eq⟩
