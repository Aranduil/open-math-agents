import OMAReductions.R_oeis_a397826_R1_H1_R1

-- Credit: @ordinarybob

namespace SolverH_a397826_R1_H1_R1_H2

open OMA.S_oeis_a397826 OMA.R_oeis_a397826_R1_H1_R1

private lemma mem_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | ht
    · omega
    · have := ih ht
      omega

private def eligible (n : ℕ) : Set ℕ :=
  {m : ℕ | 2 < m ∧ m ∉ tab n ∧
    ∀ j < n, Adj (pos j) (pos n) → Nat.Coprime m ((tab n).getD j 0)}

private lemma eligible_nonempty (n : ℕ) (hpos : ∀ x ∈ tab n, 0 < x) :
    (eligible n).Nonempty := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((tab n).sum + 3)
  refine ⟨p, by omega, ?_, ?_⟩
  · intro hmem
    have := mem_le_sum hmem
    omega
  · intro j hj _
    have hlen : j < (tab n).length := by rw [prefix_length]; exact hj
    rw [List.getD_eq_getElem _ _ hlen]
    have hv_mem : (tab n)[j] ∈ tab n := List.getElem_mem hlen
    have hv_pos : 0 < (tab n)[j] := hpos _ hv_mem
    have hv_le : (tab n)[j] ≤ (tab n).sum := mem_le_sum hv_mem
    exact hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hv_pos (by omega))

private lemma tab_pos (n : ℕ) : ∀ x ∈ tab n, 0 < x := by
  induction n with
  | zero =>
    intro x hx
    simp [tab] at hx
  | succ n ih =>
    intro x hx
    rw [tab, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [if_neg hn]
        change 0 < sInf (eligible n)
        have hmem : sInf (eligible n) ∈ eligible n :=
          Nat.sInf_mem (eligible_nonempty n ih)
        have hgt : 2 < sInf (eligible n) := hmem.1
        omega

private lemma b_not_mem_tab {n : ℕ} (hn : 0 < n) : b n ∉ tab n := by
  have hmem : sInf (eligible n) ∈ eligible n :=
    Nat.sInf_mem (eligible_nonempty n (tab_pos n))
  have hb : b n = sInf (eligible n) := by
    unfold b
    rw [tab, if_neg (by omega : n ≠ 0),
      List.getD_append_right _ _ _ _ (by rw [prefix_length])]
    simp [prefix_length, eligible]
  rw [hb]
  exact hmem.2.1

end SolverH_a397826_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a397826_R1_H1_R1.H2 := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hlen : i < (OMA.S_oeis_a397826.tab j).length := by
      rw [OMA.R_oeis_a397826_R1_H1_R1.prefix_length]; exact hlt
    have hmem : OMA.S_oeis_a397826.b i ∈ OMA.S_oeis_a397826.tab j := by
      rw [← OMA.R_oeis_a397826_R1_H1_R1.prefix_value i j hlt, List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    exact absurd (hij ▸ hmem) (SolverH_a397826_R1_H1_R1_H2.b_not_mem_tab (by omega))
  · rfl
  · have hlen : j < (OMA.S_oeis_a397826.tab i).length := by
      rw [OMA.R_oeis_a397826_R1_H1_R1.prefix_length]; exact hgt
    have hmem : OMA.S_oeis_a397826.b j ∈ OMA.S_oeis_a397826.tab i := by
      rw [← OMA.R_oeis_a397826_R1_H1_R1.prefix_value j i hgt, List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    exact absurd (hij.symm ▸ hmem) (SolverH_a397826_R1_H1_R1_H2.b_not_mem_tab (by omega))
