import OMAReductions.R_oeis_a215174_R2_H4_R1_H2_R1

namespace NineSplitFactors
open Finset

/-- Compare products after cancelling the common factors. -/
lemma compareProducts (s t : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (h : s.card ≤ t.card) (hs : ∀ p ∈ s, p ≤ a)
    (ht : ∀ p ∈ t, p < a → p ∈ s) :
    (∏ p ∈ s, p) ≤ ∏ p ∈ t, p := by
  let u := s ∩ t
  have hus : u ⊆ s := inter_subset_left
  have hut : u ⊆ t := inter_subset_right
  have hc : (s \ u).card ≤ (t \ u).card := by
    have := card_sdiff_add_card_eq_card hus
    have := card_sdiff_add_card_eq_card hut
    omega
  have bound : (∏ p ∈ s \ u, p) ≤ ∏ p ∈ t \ u, p := calc
    _ ≤ ∏ _p ∈ s \ u, a :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hs p (mem_sdiff.mp hp).1)
    _ = a ^ (s \ u).card := prod_const _
    _ ≤ a ^ (t \ u).card := Nat.pow_le_pow_right ha hc
    _ = ∏ _p ∈ t \ u, a := (prod_const _).symm
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨hp,hpu⟩ := mem_sdiff.mp hp
      exact Nat.le_of_not_gt fun hl => hpu (mem_inter.mpr ⟨ht p hp hl, hp⟩)
  rw [← prod_sdiff hus, ← prod_sdiff hut]
  exact Nat.mul_le_mul_right _ bound

def base : Finset ℕ := {13,17,29,37,41,53,61,73}

/-- A lower bound on every non-multiple of ten in the parent comparison.
Only one of 2 and 5 can occur. The eight remaining primes start at 13. -/
theorem lower (m : ℕ) (hm : 0 < m) (hc : 9 ≤ m.primeFactors.card)
    (hs : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) (h10 : m % 10 ≠ 0) :
    4589172820154 ≤ m := by
  have hx : ∃ x ∈ m.primeFactors, ∀ p ∈ m.primeFactors, p ≠ x → p ≠ 2 ∧ p ≠ 5 := by
    by_cases h2 : 2 ∈ m.primeFactors
    · refine ⟨2,h2,fun p hp hne => ⟨hne,?_⟩⟩
      rintro rfl
      have hd := (Nat.mem_primeFactors.mp h2).2.1
      have he := (Nat.mem_primeFactors.mp hp).2.1
      omega
    by_cases h5 : 5 ∈ m.primeFactors
    · exact ⟨5,h5,fun p hp hne => ⟨by rintro rfl; contradiction,hne⟩⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < m.primeFactors.card by omega)
    exact ⟨x,hx,fun p hp _ => ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩⟩
  obtain ⟨x,hx,hex⟩ := hx
  have hb : ∀ p < 73, Nat.Prime p → p % 4 = 1 → p ≠ 5 → p ∈ base := by decide +kernel
  have hcomp : (∏ p ∈ base, p) ≤ ∏ p ∈ m.primeFactors.erase x, p := by
    refine compareProducts _ _ 73 (by decide) ?_ (by decide +kernel) ?_
    · rw [card_erase_of_mem hx, show base.card = 8 by decide +kernel]; omega
    intro p hp hlt
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hn2,hn5⟩ := hex p hp hne
    exact hb p hlt (Nat.mem_primeFactors.mp hp).1 ((hs p hp).resolve_left hn2) hn5
  calc
    4589172820154 = 2 * ∏ p ∈ base, p := by decide +kernel
    _ ≤ x * ∏ p ∈ m.primeFactors.erase x, p :=
      Nat.mul_le_mul (Nat.mem_primeFactors.mp hx).1.two_le hcomp
    _ = ∏ p ∈ m.primeFactors, p := mul_prod_erase _ (fun p => p) hx
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

end NineSplitFactors

theorem OMA.solution : OMA.R_oeis_a215174_R2_H4_R1_H2_R1.H1 := by
  intro m hlo hhi hc _ hs _ h10
  have := NineSplitFactors.lower m (by omega) hc hs h10
  omega
