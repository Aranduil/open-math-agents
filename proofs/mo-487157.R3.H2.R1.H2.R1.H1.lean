import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1

open OMA.S_mo_487157 Finset

lemma OMA.box (piece : Finset Cell) (hconn : SideConnected piece) (a : Cell) (ha : a ∈ piece) :
    ∀ k : ℕ, k + 1 ≤ piece.card → ∃ T : Finset Cell, T ⊆ piece ∧ a ∈ T ∧ T.card = k + 1 ∧
      ∃ x0 x1 y0 y1 : ℤ, (∀ z ∈ T, x0 ≤ z.1 ∧ z.1 ≤ x1 ∧ y0 ≤ z.2 ∧ z.2 ≤ y1) ∧
        (x1 - x0) + (y1 - y0) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{a}, by simpa using ha, by simp, by simp, a.1, a.1, a.2, a.2, ?_, by simp⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨T, hT, haT, hcard, x0, x1, y0, y1, hbox, hper⟩ := ih (by omega)
    obtain ⟨w, hw, hwT⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := piece) (by omega)
    have e : w ∉ T → ∃ y ∈ T, ∃ z, z ∉ T ∧ z ∈ piece ∧ |y.1 - z.1| + |y.2 - z.2| = 1 := by
      have e := hconn.2 a ha w hw
      clear hw hwT
      induction e with
      | refl => exact λ h ↦ (h haT).elim
      | @tail b c _ h ih =>
        intro hc
        by_cases hb : b ∈ T
        · exact ⟨b, hb, c, hc, h.2⟩
        · exact ih hb
    obtain ⟨y, hy, z, hz, hzp, hadj⟩ := e hwT
    have := hbox y hy
    refine ⟨insert z T, insert_subset hzp hT, by simp [haT], by rw [card_insert_of_notMem hz, hcard], ?_⟩
    refine ⟨min x0 z.1, max x1 z.1, min y0 z.2, max y1 z.2, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · simp
      have := hbox u h
      omega
    · push_cast
      simp only [abs_eq_max_neg] at hadj
      omega

theorem OMA.solution : OMA.R_mo_487157_R3_H2_R1_H2_R1.H1 := by
  intro piece vertical hcard hconn a ha b hb
  obtain ⟨T, hT, haT, hTc, x0, x1, y0, y1, hbox, hper⟩ := OMA.box piece hconn a ha 12 (by omega)
  obtain rfl := eq_of_subset_of_card_le hT (by omega)
  cases vertical
  all_goals
    intro q r hw hin c hc e he
    simp only [q, r, Bool.false_eq_true, if_false, if_true] at hw hin ⊢
    have A := hbox a ha
    have B := hbox b hb
    have C := hbox c hc
    have E := hbox e he
    rw [abs_le]
    constructor <;> omega
