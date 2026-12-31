import OMAReductions.R_oeis_a399492_R1

-- Reduction oeis-a399492.R1.H1.R1 of step oeis-a399492.R1.H1
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a399492_R1_H1_R1

open Finset OMA.S_oeis_a399492

/-- If a gap length recurs, its successor gap strictly increases. -/
def H1 : Prop :=
  ∀ i j : ℕ, i < j → a (i + 1) - a i = a (j + 1) - a j →
    a (i + 2) - a (i + 1) < a (j + 2) - a (j + 1)

/-- At the first occurrence of any gap length, the gap is linearly bounded by its successor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    (∀ m : ℕ, m < n → a (m + 1) - a m ≠ a (n + 1) - a n) →
      a (n + 1) - a n ≤ C * (a (n + 2) - a (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a399492_R1.H1 := by
  classical
  rintro hH1 ⟨C, hH2⟩
  have hbound : ∀ n : ℕ, a (n + 1) - a n ≤ C * (a (n + 2) - a (n + 1)) := by
    intro n
    have hex : ∃ m : ℕ, a (m + 1) - a m = a (n + 1) - a n := ⟨n, rfl⟩
    let m0 : ℕ := Nat.find hex
    have hm0_eq : a (m0 + 1) - a m0 = a (n + 1) - a n := Nat.find_spec hex
    have hm0_min : ∀ m : ℕ, m < m0 → a (m + 1) - a m ≠ a (m0 + 1) - a m0 := by
      intro m hm hcontra
      exact Nat.find_min hex hm (hcontra.trans hm0_eq)
    have hm0_bound : a (m0 + 1) - a m0 ≤ C * (a (m0 + 2) - a (m0 + 1)) := hH2 m0 hm0_min
    have hm0_le : m0 ≤ n := Nat.find_le rfl
    rcases eq_or_lt_of_le hm0_le with heq | hlt
    · simpa only [heq] using hm0_bound
    · have hsucc : a (m0 + 2) - a (m0 + 1) < a (n + 2) - a (n + 1) := hH1 m0 n hlt hm0_eq
      exact hm0_eq.symm.trans_le (hm0_bound.trans (Nat.mul_le_mul_left C hsucc.le))
  have hinj_pair : ∀ i j : ℕ,
      a (i + 1) - a i = a (j + 1) - a j →
      a (i + 2) - a (i + 1) = a (j + 2) - a (j + 1) → i = j := by
    intro i j h1 h2
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((hH1 i j hij h1).ne h2)
    · rfl
    · exact False.elim ((hH1 j i hji h1.symm).ne h2.symm)
  refine ⟨C + 2, ?_⟩
  intro L hL D hDL
  let S : Finset ℕ := (Finset.range (L ^ 2)).filter fun i => a (i + 1) - a i = D
  let S1 : Finset ℕ := S.filter fun i => 0 < i
  have hsub : S ⊆ insert 0 S1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Finset.mem_insert_self 0 S1
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, hpos⟩)
  have hcard_le : S.card ≤ 1 + S1.card := by
    calc
      S.card ≤ (insert 0 S1).card := Finset.card_le_card hsub
      _ ≤ S1.card + 1 := Finset.card_insert_le 0 S1
      _ = 1 + S1.card := Nat.add_comm _ _
  have hS1_le : S1.card ≤ (Finset.range (C * L + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => a i - a (i - 1)) ?_ ?_
    · intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hpos : 0 < i := (Finset.mem_filter.mp hi).2
      have hD : a (i + 1) - a i = D := (Finset.mem_filter.mp hiS).2
      have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hpos
      have hi2_eq : (i - 1) + 2 = i + 1 := by omega
      have hb := hbound (i - 1)
      rw [hi_eq, hi2_eq, hD] at hb
      have hle : a i - a (i - 1) ≤ C * L := hb.trans (Nat.mul_le_mul_left C hDL)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · intro i hi j hj heq
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have hipos : 0 < i := (Finset.mem_filter.mp hi).2
      have hjpos : 0 < j := (Finset.mem_filter.mp hj).2
      have hiD : a (i + 1) - a i = D := (Finset.mem_filter.mp hiS).2
      have hjD : a (j + 1) - a j = D := (Finset.mem_filter.mp hjS).2
      have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hipos
      have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hjpos
      have hi2_eq : (i - 1) + 2 = i + 1 := by omega
      have hj2_eq : (j - 1) + 2 = j + 1 := by omega
      have h1' : a ((i - 1) + 1) - a (i - 1) = a ((j - 1) + 1) - a (j - 1) := by
        simpa only [hi_eq, hj_eq] using heq
      have h2' : a ((i - 1) + 2) - a ((i - 1) + 1) = a ((j - 1) + 2) - a ((j - 1) + 1) := by
        simpa only [hi_eq, hj_eq, hi2_eq, hj2_eq] using hiD.trans hjD.symm
      have hpred : i - 1 = j - 1 := hinj_pair (i - 1) (j - 1) h1' h2'
      omega
  rw [Finset.card_range] at hS1_le
  have h2L : 2 ≤ 2 * L := by omega
  calc
    S.card ≤ 1 + S1.card := hcard_le
    _ ≤ 1 + (C * L + 1) := Nat.add_le_add_left hS1_le 1
    _ = C * L + 2 := by ring
    _ ≤ C * L + 2 * L := Nat.add_le_add_left h2L (C * L)
    _ = (C + 2) * L := by ring

end OMA.R_oeis_a399492_R1_H1_R1
