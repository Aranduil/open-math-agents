import OMAReductions.R_mo_121104_R1_H2_R2

-- Credit: @sashaMSU
open Filter Finset

-- Enlarge the interval to a whole number of periods.
private theorem count_le (m h : ℕ) (hm : 0 < m) :
    ((Icc 1 h).filter fun d => d.Coprime m).card ≤ (h / m + 1) * m.totient := by
  have blocks (k : ℕ) :
      ((Ico 1 (1 + k * m)).filter fun d => m.Coprime d).card = k * m.totient := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lo : 1 ≤ 1 + k * m := Nat.le_add_right _ _
      have hi : 1 + k * m ≤ 1 + k * m + m := by omega
      rw [Nat.succ_mul, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico lo hi,
        filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient,
        Nat.succ_mul]
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (Ico_disjoint_Ico_consecutive _ _ _)
  rw [← blocks]
  apply card_le_card
  intro d hd
  obtain ⟨hd', hc⟩ := mem_filter.mp hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp hd'
  have bound : h < (h / m + 1) * m := by
    rw [Nat.succ_mul, Nat.mul_comm (h / m)]
    have he := Nat.mod_add_div h m
    have hr := Nat.mod_lt h hm
    omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by omega⟩, hc.symm⟩

theorem OMA.solution : OMA.R_mo_121104_R1_H2_R2.H4 := by
  intro m hm ε hε
  have pm : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨N, hN⟩ := exists_nat_gt ((m.totient : ℝ) / (ε - m.totient / m))
  refine eventually_atTop.2 ⟨N + 1, fun h hh => ?_⟩
  have ph : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hg := (div_lt_iff₀ (sub_pos.mpr hε)).mp
    (hN.trans (show (N : ℝ) < h by exact_mod_cast (show N < h by omega)))
  have hq : ((h / m : ℕ) : ℝ) ≤ (h : ℝ) / m := by
    apply (le_div_iff₀ pm).mpr
    exact_mod_cast Nat.div_mul_le_self h m
  apply (div_lt_iff₀ ph).mpr
  calc
    _ ≤ (((h / m : ℕ) : ℝ) + 1) * m.totient := by exact_mod_cast count_le m h hm
    _ ≤ ((h : ℝ) / m + 1) * m.totient :=
      mul_le_mul_of_nonneg_right (add_le_add_left hq _) (Nat.cast_nonneg _)
    _ = h * ((m.totient : ℝ) / m) + m.totient := by ring
    _ < ε * h := by linarith
