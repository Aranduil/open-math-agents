import OMAReductions.R_oeis_a215174_R2_H4_R1_H2_R1

/-!
Use the OEIS A215174 candidate at nine and the candidates for ten and eleven
recorded by @ilpoli on the A215174 board on 8 December.  Their uniqueness is
the finite H1.  Cancelling common prime factors in a product comparison gives
a gap for each of these three cases and a floor for all remaining cases.
-/

namespace OMA.R_oeis_a215174_R2_H4_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a215174

/-- Compare products after cancelling the common factors. -/
private lemma compareProducts (s t : Finset ℕ) (a : ℕ) (ha : 0 < a)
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

private lemma gap (m : ℕ) (hm : 0 < m) (hc : 9 ≤ m.primeFactors.card)
    (hs : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) (h10 : m % 10 ≠ 0)
    (base : Finset ℕ) (a : ℕ) (ha : 0 < a) (hc' : base.card < m.primeFactors.card)
    (hu : ∀ p ∈ base, p ≤ a)
    (hb : ∀ p < a, Nat.Prime p → p % 4 = 1 → p ≠ 5 → p ∈ base) :
    2 * (∏ p ∈ base, p) ≤ m := by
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
  have hcomp : (∏ p ∈ base, p) ≤ ∏ p ∈ m.primeFactors.erase x, p := by
    refine compareProducts _ _ a ha ?_ hu ?_
    · rw [card_erase_of_mem hx]; omega
    intro p hp hlt
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hn2,hn5⟩ := hex p hp hne
    exact hb p hlt (Nat.mem_primeFactors.mp hp).1 ((hs p hp).resolve_left hn2) hn5
  calc
    2 * ∏ p ∈ base, p
    ≤ x * ∏ p ∈ m.primeFactors.erase x, p :=
      Nat.mul_le_mul (Nat.mem_primeFactors.mp hx).1.two_le hcomp
    _ = ∏ p ∈ m.primeFactors, p := mul_prod_erase _ (fun p => p) hx
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

def H1 : Prop :=
  IsA214723 2744959126130 ∧ IsA214723 315801084250730 ∧ IsA214723 9312124357423810

def H2 : Prop :=
  ∀ m : ℕ, 4001451224595337682 ≤ m → 12 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a215174_R2_H4_R1_H2_R1.H2 := by
  intro small large m hlo hc h4 hs hi h10
  obtain ⟨h9,h10',h11⟩ := small
  by_cases e9 : m.primeFactors.card = 9
  · have lower := gap m (by omega) hc hs h10
      {13,17,29,37,41,53,61,73} 73 (by decide)
      (by rw [show ({13,17,29,37,41,53,61,73} : Finset ℕ).card = 8 by decide +kernel]; omega)
      (by decide +kernel) (by decide +kernel)
    refine ⟨2744959126130, lt_of_lt_of_le (by decide +kernel) lower, ?_, h9, by decide⟩
    have he : 2744959126130 = ∏ p ∈ ({2,5,13,17,29,37,73,101,157} : Finset ℕ), p := by decide +kernel
    rw [e9, he, Nat.primeFactors_prod (by decide +kernel)]
    decide +kernel
  by_cases e10 : m.primeFactors.card = 10
  · have lower := gap m (by omega) hc hs h10
      {13,17,29,37,41,53,61,73,89} 89 (by decide)
      (by rw [show ({13,17,29,37,41,53,61,73,89} : Finset ℕ).card = 9 by decide +kernel]; omega)
      (by decide +kernel) (by decide +kernel)
    refine ⟨315801084250730, lt_of_lt_of_le (by decide +kernel) lower, ?_, h10', by decide⟩
    have he : 315801084250730 = ∏ p ∈ ({2,5,13,17,29,41,61,73,137,197} : Finset ℕ), p := by decide +kernel
    rw [e10, he, Nat.primeFactors_prod (by decide +kernel)]
    decide +kernel
  by_cases e11 : m.primeFactors.card = 11
  · have lower := gap m (by omega) hc hs h10
      {13,17,29,37,41,53,61,73,89,97} 97 (by decide)
      (by rw [show ({13,17,29,37,41,53,61,73,89,97} : Finset ℕ).card = 10 by decide +kernel]; omega)
      (by decide +kernel) (by decide +kernel)
    refine ⟨9312124357423810, lt_of_lt_of_le (by decide +kernel) lower, ?_, h11, by decide⟩
    have he : 9312124357423810 = ∏ p ∈ ({2,5,13,17,29,37,41,61,73,137,157} : Finset ℕ), p := by decide +kernel
    rw [e11, he, Nat.primeFactors_prod (by decide +kernel)]
    decide +kernel
  have lower := gap m (by omega) hc hs h10
    {13,17,29,37,41,53,61,73,89,97,101} 101 (by decide)
    (by rw [show ({13,17,29,37,41,53,61,73,89,97,101} : Finset ℕ).card = 11 by decide +kernel]; omega)
    (by decide +kernel) (by decide +kernel)
  exact large m (le_trans (by decide +kernel) lower) (by omega) h4 hs hi h10

end OMA.R_oeis_a215174_R2_H4_R1_H2_R1_H2_R1
