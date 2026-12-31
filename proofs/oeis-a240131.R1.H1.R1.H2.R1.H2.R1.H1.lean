import OMAReductions.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A240131

private theorem primeCert (p : ℕ) (ok : 600 < p ∧ p < 601^2 ∧ p.Coprime (Nat.factorial 600)) :
    Nat.Prime p := by
  obtain ⟨lo,hi,g⟩ := ok
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hu hd
  have hs : p.sqrt < 601 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
  have h := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 600))
  rw [show p.gcd (Nat.factorial 600) = 1 from g] at h
  have := Nat.eq_one_of_dvd_one h
  omega

private theorem converseCert (p : ℕ) (hp : Nat.Prime p) (lo : 600 < p) :
    p.Coprime (Nat.factorial 600) := hp.coprime_iff_not_dvd.mpr
      fun h => (Nat.not_le_of_gt lo) ((hp.dvd_factorial).mp h)

set_option maxRecDepth 12000 in
/-- Optimal uniform upper bound for the original positive offset on this step. -/
theorem OMA.offset22 (p : ℕ) (hp : p.Prime) (h : 541 < p) (u : p ≤ 600)
    (m : p % 4 = 3) : ∃ k : ℕ, 0 < k ∧ k ≤ 22 ∧ (p^2+k^2).Prime := by
  have cases : p = 547 ∨ p = 563 ∨ p = 571 ∨ p = 587 ∨ p = 599 := by
    have test : ∀ n : Fin 601, 541 < n.val → n.val % 4 = 3 → n.val.Prime →
        n.val = 547 ∨ n.val = 563 ∨ n.val = 571 ∨ n.val = 587 ∨ n.val = 599 := by
      decide +kernel
    exact test ⟨p, by omega⟩ h m hp
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ⟨2, by decide, by decide, primeCert _ (by decide +kernel)⟩
  · exact ⟨22, by decide, by decide, primeCert _ (by decide +kernel)⟩
  · exact ⟨4, by decide, by decide, primeCert _ (by decide +kernel)⟩
  · exact ⟨18, by decide, by decide, primeCert _ (by decide +kernel)⟩
  · exact ⟨10, by decide, by decide, primeCert _ (by decide +kernel)⟩

set_option maxRecDepth 12000 in
theorem OMA.offset22_sharp : Nat.Prime 563 ∧ 563 % 4 = 3 ∧
    ∀ k : Fin 22, ¬ Nat.Prime (563^2+k.val^2) := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  have bad : ∀ k : Fin 22, ¬ Nat.Coprime (563^2+k.val^2) (Nat.factorial 600) := by
    decide +kernel
  intro k hp
  exact bad k (converseCert _ hp (by norm_num; omega))

theorem OMA.solution : OMA.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p _ u hp h m
  obtain ⟨k,hk,_,pr⟩ := OMA.offset22 p hp h u m
  refine ⟨p,k,0,hk,pr,.inl rfl,?_⟩
  simp
