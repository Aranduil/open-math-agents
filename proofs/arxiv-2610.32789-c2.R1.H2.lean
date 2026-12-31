import OMAReductions.R_arxiv_2610_32789_c2_R1

open OMA.S_arxiv_2610_32789_c2

theorem OMA.solution : OMA.R_arxiv_2610_32789_c2_R1.H2 := by
  intro n hn
  unfold T
  have hub : ∀ k ∈ {k | ∃ A : Finset (Fin n → Fin 3), A.card = k ∧
      ((hammingGraph 3 n 3).induce (A : Set (Fin n → Fin 3))).CliqueFree 3}, k ≤ 3 ^ n := by
    rintro k ⟨A, rfl, _⟩
    calc A.card ≤ Fintype.card (Fin n → Fin 3) := Finset.card_le_univ A
      _ = 3 ^ n := by simp
  have hmem : 3 ^ n ∈ {k | ∃ A : Finset (Fin n → Fin 3), A.card = k ∧
      ((hammingGraph 3 n 3).induce (A : Set (Fin n → Fin 3))).CliqueFree 3} := by
    refine ⟨Finset.univ, by simp, ?_⟩
    intro s hs
    have hcard : s.card = 3 := hs.card_eq
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hadj : (hammingGraph 3 n 3).Adj a.val b.val := hs.1 ha hb hab
    have hdist : hammingDist a.val b.val = 3 := hadj.2.elim id (by rw [hammingDist_comm]; exact id)
    have hle : hammingDist a.val b.val ≤ n := by
      simpa using hammingDist_le_card_fintype (x := a.val) (y := b.val)
    omega
  exact le_antisymm (csSup_le ⟨3 ^ n, hmem⟩ hub) (le_csSup ⟨3 ^ n, hub⟩ hmem)
