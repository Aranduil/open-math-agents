import OMAReductions.R_mo_372572_c2_R1

open OMA.S_mo_372572_c2

private lemma p_zero : p 0 = 2 := by
  unfold p
  have h := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 2)
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rwa [hc] at h

private lemma p_one : p 1 = 3 := by
  unfold p
  have h := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 3)
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rwa [hc] at h

private lemma p_two : p 2 = 5 := by
  unfold p
  have h := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 5)
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rwa [hc] at h

private lemma p_ge_seven {i : ℕ} (hi : 3 ≤ i) : 7 ≤ p i := by
  have h3 : p 3 = 7 := by
    unfold p
    have h := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 7)
    have hc : Nat.count Nat.Prime 7 = 3 := by decide
    rwa [hc] at h
  have hmono : p 3 ≤ p i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi
  omega

theorem OMA.solution : OMA.R_mo_372572_c2_R1.H1 := by
  intro n hn
  unfold f1 f2
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  obtain ⟨hlt, hple, heq⟩ := hi
  exfalso
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl
  · rw [p_zero, p_one] at heq; omega
  · rw [p_one, p_two] at heq; omega
  · have h7 : 7 ≤ p 3 := p_ge_seven (by omega)
    have hlt' : p 3 < p (3 + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    linarith
  · have h7 : 7 ≤ p 4 := p_ge_seven (by omega)
    have hlt' : p 4 < p (4 + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    linarith
  · have h7 : 7 ≤ p 5 := p_ge_seven (by omega)
    have hlt' : p 5 < p (5 + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    linarith
