import OMAStatements.S_oeis_a209236

-- Reduction oeis-a209236.R1 of A209236.
-- Credit: @Dugongue
-- The mod-12 restriction is observed in the OEIS entry by Sun, Du, and Switkay.

namespace OMA.R_oeis_a209236_R1

open OMA.S_oeis_a209236 (IsPractical)

private theorem practical_sum_bound {n k : ℕ} (h : IsPractical n) (hk : k ≤ n)
    (allowed : Finset ℕ) (ha : ∀ d : ℕ, 0 < d → d ≤ k → d ∣ n → d ∈ allowed) :
    k ≤ ∑ d ∈ allowed, d := by
  obtain ⟨s, hs, hsum⟩ := h.2 k hk
  rw [← hsum]
  apply Finset.sum_le_sum_of_subset
  intro d hd
  have hdvd := (Nat.mem_divisors.mp (hs hd)).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd h.1
  have hdk : d ≤ k := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
  exact ha d hd0 hdk hdvd

private theorem not_practical_of_two_mod_four {n : ℕ} (hn : 4 ≤ n) (h4 : ¬ 4 ∣ n)
    (h3 : ¬ 3 ∣ n) : ¬ IsPractical n := by
  intro h
  have hb := practical_sum_bound h hn {1, 2} (by
    intro d hd0 hdk hd
    interval_cases d <;> simp_all)
  norm_num at hb

/-- A practical number with exactly two factors of 2 and no factor 3 must have a factor 5 or 7. -/
theorem small_odd_divisor {n : ℕ} (hn : 8 ≤ n) (h8 : ¬ 8 ∣ n) (h3 : ¬ 3 ∣ n)
    (h : IsPractical n) : 5 ∣ n ∨ 7 ∣ n := by
  by_contra! h57
  have h6 : ¬ 6 ∣ n := fun h6 => h3 (dvd_trans (by decide : 3 ∣ 6) h6)
  have hb := practical_sum_bound h hn {1, 2, 4} (by
    intro d hd0 hdk hd
    interval_cases d <;> simp_all)
  norm_num at hb

/-- Every center above the initial exceptions passes one of two explicit residue sieves. -/
theorem center_residues {m : ℕ} (hm : 10 ≤ m) (hl : (m - 1).Prime) (hr : (m + 1).Prime)
    (hleft : IsPractical (m - 2)) (hright : IsPractical (m + 2)) :
    (m % 24 = 6 ∧ (5 ∣ m - 2 ∨ 7 ∣ m - 2)) ∨
      (m % 24 = 18 ∧ (5 ∣ m + 2 ∨ 7 ∣ m + 2)) := by
  have he : (m + 1) % 2 = 1 := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hmod {q : ℕ} (hq : q.Prime) (hgt : 3 < q) : q % 3 ≠ 0 := by
    intro hz
    have heq := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by decide)
    omega
  have hl3 := hmod hl (by omega)
  have hr3 := hmod hr (by omega)
  have hm3 : m % 3 = 0 := by
    by_contra hn
    have hc : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hc with h | h
    · exact hl3 (by omega)
    · exact hr3 (by omega)
  have hl3' : ¬ 3 ∣ m - 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hr3' : ¬ 3 ∣ m + 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hm4 : m % 4 = 2 := by
    by_contra! hf
    have hl4 : ¬ 4 ∣ m - 2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact not_practical_of_two_mod_four (by omega) hl4 hl3' hleft
  by_cases hs : m % 24 = 6
  · have hl8 : ¬ 8 ∣ m - 2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact Or.inl ⟨hs, small_odd_divisor (by omega) hl8 hl3' hleft⟩
  · have ht : m % 24 = 18 := by omega
    have hr8 : ¬ 8 ∣ m + 2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact Or.inr ⟨ht, small_odd_divisor (by omega) hr8 hr3' hright⟩

/-- Infinitely many practical twin-prime centers in the class whose left wing is 4 modulo 8. -/
def H1 : Prop := Set.Infinite {m : ℕ | 10 ≤ m ∧ m % 24 = 6 ∧
  (5 ∣ m - 2 ∨ 7 ∣ m - 2) ∧ (m - 1).Prime ∧ (m + 1).Prime ∧
    IsPractical (m - 2) ∧ IsPractical m ∧ IsPractical (m + 2)}

/-- Infinitely many practical twin-prime centers in the class whose right wing is 4 modulo 8. -/
def H2 : Prop := Set.Infinite {m : ℕ | 10 ≤ m ∧ m % 24 = 18 ∧
  (5 ∣ m + 2 ∨ 7 ∣ m + 2) ∧ (m - 1).Prime ∧ (m + 1).Prime ∧
    IsPractical (m - 2) ∧ IsPractical m ∧ IsPractical (m + 2)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209236.main := by
  intro h₁ _
  unfold H1 at h₁
  exact h₁.mono (fun _ hm => hm.2.2.2)

/-- The original conjecture is equivalent to infinitude in at least one of the two classes. -/
theorem target_iff_either : (type_of% @OMA.S_oeis_a209236.main) ↔ H1 ∨ H2 := by
  unfold H1 H2
  rw [← Set.infinite_union]
  constructor
  · intro h
    apply (h.sdiff (Set.finite_Iio 10)).mono
    intro m hm
    have hm10 : 10 ≤ m := le_of_not_gt hm.2
    obtain ⟨hl, hr, hleft, hc, hright⟩ := hm.1
    rcases center_residues hm10 hl hr hleft hright with hs | hs
    · exact Or.inl ⟨hm10, hs.1, hs.2, hl, hr, hleft, hc, hright⟩
    · exact Or.inr ⟨hm10, hs.1, hs.2, hl, hr, hleft, hc, hright⟩
  · intro h
    exact h.mono (Set.union_subset (fun _ hm => hm.2.2.2) (fun _ hm => hm.2.2.2))

end OMA.R_oeis_a209236_R1
