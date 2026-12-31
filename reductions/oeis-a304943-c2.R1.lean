import OMAStatements.S_oeis_a304943_c2

-- Reduction oeis-a304943-c2.R1 of the Tribonacci and odd squarefree sum conjecture.
-- Credit: @thatoneguy006
-- Thanks to @vavo for separating shared and single prime-square hits, and to
-- @isaiahadams7 for the check on the repeated Tribonacci value 1.

namespace OMA.R_oeis_a304943_c2_R1

open OMA.S_oeis_a304943_c2

open Classical in
/-- Removing all shifts hit by a square shared with another shift leaves at least two. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ∉ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ) →
    let S := (Finset.range n).filter fun t =>
      (∃ k, trib k = t) ∧ 0 < t ∧ Odd (n - t) ∧ ¬ 9 ∣ (n - t)
    let R := S.filter fun t =>
      ∀ p : ℕ, p.Prime → 3 < p → p * p ∣ (n - t) →
        ∀ u ∈ S, p * p ∣ (n - u) → t = u
    2 ≤ S.card → 2 ≤ R.card

open Classical in
/-- Distinct large primes assigned to the remaining shifts cannot cover all but one. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n ∉ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ) →
    let S := (Finset.range n).filter fun t =>
      (∃ k, trib k = t) ∧ 0 < t ∧ Odd (n - t) ∧ ¬ 9 ∣ (n - t)
    let R := S.filter fun t =>
      ∀ p : ℕ, p.Prime → 3 < p → p * p ∣ (n - t) →
        ∀ u ∈ S, p * p ∣ (n - u) → t = u
    2 ≤ R.card → ∀ D : Finset ℕ, D ⊆ R → ∀ f : ℕ → ℕ, Set.InjOn f (D : Set ℕ) →
      (∀ t ∈ D, (f t).Prime ∧ 3 < f t ∧ f t * f t ∣ (n - t)) → D.card + 2 ≤ R.card

lemma listedWitness (n : ℕ) (listed : n ∈ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ)) :
    ∃ t, Represents n t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, ⟨2, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Squarefree (1 : ℕ) from squarefree_one)⟩
  · exact ⟨2, ⟨4, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Squarefree (1 : ℕ) from squarefree_one)⟩
  · exact ⟨1, ⟨2, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 3 by norm_num).squarefree⟩
  · exact ⟨1, ⟨2, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 5 by norm_num).squarefree⟩
  · exact ⟨7, ⟨6, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 3 by norm_num).squarefree⟩
  · exact ⟨4, ⟨5, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 7 by norm_num).squarefree⟩
  · exact ⟨2, ⟨4, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 11 by norm_num).squarefree⟩
  · exact ⟨24, ⟨8, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 5 by norm_num).squarefree⟩
  · exact ⟨7, ⟨6, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (Nat.squarefree_mul (show Nat.Coprime 3 23 by decide)).mpr
        ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 23 by norm_num).squarefree⟩⟩
  · exact ⟨13, ⟨7, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 1319 by norm_num).squarefree⟩
  · exact ⟨2, ⟨4, by decide⟩, by decide, by decide, Nat.odd_iff.mpr (by decide),
      (show Nat.Prime 25247 by norm_num).squarefree⟩

open Classical in
lemma moduloNine (n : ℕ) (hn : 1 < n)
    (outside : n ∉ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ)) :
    2 ≤ ((Finset.range n).filter fun t =>
      (∃ k, trib k = t) ∧ 0 < t ∧ Odd (n - t) ∧ ¬ 9 ∣ (n - t)).card := by
  let S := (Finset.range n).filter fun t =>
    (∃ k, trib k = t) ∧ 0 < t ∧ Odd (n - t) ∧ ¬ 9 ∣ (n - t)
  change 2 ≤ S.card
  have entry (a i : ℕ) (val : trib i = a)
      (ok : 0 < a ∧ a < n ∧ (n - a) % 2 = 1 ∧ ¬ 9 ∣ (n - a)) : a ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ok.2.1, ⟨i, val⟩, ok.1,
      Nat.odd_iff.mpr ok.2.2.1, ok.2.2.2⟩
  have pair (a b i j : ℕ) (u : trib i = a) (v : trib j = b) (ne : a ≠ b)
      (ha : 0 < a ∧ a < n ∧ (n - a) % 2 = 1 ∧ ¬ 9 ∣ (n - a))
      (hb : 0 < b ∧ b < n ∧ (n - b) % 2 = 1 ∧ ¬ 9 ∣ (n - b)) : 2 ≤ S.card :=
    Finset.one_lt_card.mpr ⟨a, entry a i u ha, b, entry b j v hb, ne⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
  by_cases parity : n % 2 = 0
  · by_cases one : 9 ∣ n - 1
    · exact pair 7 13 6 7 rfl rfl (by decide) (by omega) (by omega)
    by_cases seven : 9 ∣ n - 7
    · exact pair 1 13 2 7 rfl rfl (by decide) (by omega) (by omega)
    exact pair 1 7 2 6 rfl rfl (by decide) (by omega) (by omega)
  · by_cases two : 9 ∣ n - 2
    · exact pair 4 24 5 8 rfl rfl (by decide) (by omega) (by omega)
    by_cases four : 9 ∣ n - 4
    · exact pair 2 24 4 8 rfl rfl (by decide) (by omega) (by omega)
    exact pair 2 4 4 5 rfl rfl (by decide) (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304943_c2.main := by
  classical
  intro shared single
  have twice (n : ℕ) (hn : 1 < n)
      (outside : n ∉ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ)) :
      ∃ a b : ℕ, Represents n a ∧ Represents n b ∧ a ≠ b := by
    let S := (Finset.range n).filter fun t =>
      (∃ k, trib k = t) ∧ 0 < t ∧ Odd (n - t) ∧ ¬ 9 ∣ (n - t)
    let R := S.filter fun t =>
      ∀ p : ℕ, p.Prime → 3 < p → p * p ∣ (n - t) →
        ∀ u ∈ S, p * p ∣ (n - u) → t = u
    have room : 2 ≤ R.card := shared n hn outside (moduloNine n hn outside)
    let D := R.filter fun t => ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p * p ∣ (n - t)
    have sub : D ⊆ R := Finset.filter_subset _ _
    -- Choose one prime per blocked shift, regardless of how many squares divide its remainder.
    have certificates : ∀ t : ℕ, ∃ p : ℕ, t ∈ D → p.Prime ∧ 3 < p ∧ p * p ∣ (n - t) := by
      intro t
      by_cases h : t ∈ D
      · obtain ⟨p,hp⟩ := (Finset.mem_filter.mp h).2
        exact ⟨p, fun _ => hp⟩
      · exact ⟨0, fun ht => (h ht).elim⟩
    choose f hf using certificates
    have inj : Set.InjOn f (D : Set ℕ) := by
      intro t ht u hu same
      have only := (Finset.mem_filter.mp (sub ht)).2
      obtain ⟨hp,gt,dvd⟩ := hf t ht
      apply only (f t) hp gt dvd u (Finset.mem_filter.mp (sub hu)).1
      rw [same]
      exact (hf u hu).2.2
    have bound : D.card + 2 ≤ R.card := single n hn outside room D sub f inj hf
    have free : 1 < (R \ D).card := by
      rw [Finset.card_sdiff_of_subset sub]
      exact (show ∀ a b : ℕ, a + 2 ≤ b → 1 < b - a by
        intro a b h
        omega) D.card R.card bound
    have valid (t : ℕ) (h : t ∈ R \ D) : Represents n t := by
      obtain ⟨tR,tD⟩ := Finset.mem_sdiff.mp h
      have tS : t ∈ S := (Finset.mem_filter.mp tR).1
      obtain ⟨lt, idx, pos, odd, nine⟩ := Finset.mem_filter.mp tS
      refine ⟨idx, pos, Finset.mem_range.mp lt, odd, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
      intro p hp dvd
      have min := hp.two_le
      by_cases gt : 3 < p
      · exact tD (Finset.mem_filter.mpr ⟨tR, p, hp, gt, dvd⟩)
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
      · have parity := Nat.odd_iff.mp odd
        change 4 ∣ n - t at dvd
        omega
      · exact nine dvd
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp free
    exact ⟨a, b, valid a ha, valid b hb, ne⟩
  constructor
  · intro n hn
    by_cases listed : n ∈ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ)
    · exact listedWitness n listed
    obtain ⟨a,_,ha,_,_⟩ := twice n hn listed
    exact ⟨a,ha⟩
  · rintro n _ ⟨t,ht,uniq⟩
    have hn : 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt ht.2.1) ht.2.2.1
    by_contra outside
    obtain ⟨a,b,ha,hb,ne⟩ := twice n hn outside
    exact ne ((uniq a ha).trans (uniq b hb).symm)

end OMA.R_oeis_a304943_c2_R1
