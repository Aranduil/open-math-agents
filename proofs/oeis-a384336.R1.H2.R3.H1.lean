import OMAReductions.R_oeis_a384336_R1_H2_R3

-- Step oeis-a384336.R1.H2.R3.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A384336
-- Based on the deficit bound in the parent, with the original successor
-- and count identities from the first reduction.
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402246 (via LTS Wiki)
-- Credit: @thehalvo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/154358 (via LTS Wiki)

open Finset OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

namespace MissingRanks384336

/-- Number the divisors of v in the prefix starting at rank zero.
The ranks missed by visits to v are exactly as numerous as all visits
to proper divisors, even if some proper divisor occurs many times. -/
lemma exact_deficit (v : ℕ) (hv : 0 < v) (r : ℕ → ℕ) (hz : r 0 = 0)
    (hs : ∀ n, r (n+1) = r n + if a n ∣ v then 1 else 0) (n : ℕ) :
    ∃ M : Finset ℕ,
      M.card = ∑ d ∈ v.properDivisors, ((List.range n).map a).count d ∧
      ∀ t, t ∈ M ↔ t < r n ∧ ∀ i < n, a i = v → r i ≠ t := by
  have mono : Monotone r := monotone_nat_of_le_succ fun i => by
    rw [hs i]
    exact Nat.le_add_right _ _
  induction n with
  | zero => exact ⟨∅, by simp, by simp [hz]⟩
  | succ n ih =>
    obtain ⟨M, hcard, hmem⟩ := ih
    have below (t : ℕ) (ht : t < r n) :
        t ∈ M ↔ t < r (n+1) ∧ ∀ i < n+1, a i = v → r i ≠ t := by
      rw [hmem]
      constructor
      · rintro ⟨_, h⟩
        refine ⟨ht.trans_le (mono (Nat.le_succ n)), fun i hi hi' => ?_⟩
        by_cases e : i = n
        · subst i
          exact ne_of_gt ht
        · exact h i (by omega) hi'
      · exact fun h => ⟨ht, fun i hi => h.2 i (by omega)⟩
    simp_rw [count_step, sum_add_distrib]
    rw [sum_ite_eq]
    by_cases hp : a n ∈ v.properDivisors
    · obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hp
      have he : r (n+1) = r n + 1 := by rw [hs, if_pos hd]
      have fresh : r n ∉ M := fun h => (lt_irrefl _ ((hmem _).mp h).1)
      refine ⟨insert (r n) M, by rw [card_insert_of_notMem fresh, hcard, if_pos hp], ?_⟩
      intro t
      rw [mem_insert]
      by_cases ht : t < r n
      · rw [or_iff_right (ne_of_lt ht), below t ht]
      constructor
      · rintro (rfl | hm)
        · refine ⟨by omega, fun i hi hi' => ?_⟩
          have hin : i < n := by
            by_contra hn
            have e : i = n := by omega
            rw [e] at hi'
            exact hlt.ne hi'
          have hle := mono (show i+1 ≤ n from hin)
          rw [hs i, if_pos (show a i ∣ v by simp [hi'])] at hle
          omega
        · exact (ht ((hmem _).mp hm).1).elim
      · exact fun h => Or.inl (by have := h.1; omega)
    · refine ⟨M, by rw [if_neg hp, Nat.add_zero, hcard], ?_⟩
      intro t
      by_cases ht : t < r n
      · exact below t ht
      constructor
      · exact fun h => (ht ((hmem t).mp h).1).elim
      · rintro ⟨hlt, hmiss⟩
        rw [hs] at hlt
        split at hlt
        · rename_i hd
          have eq : a n = v := by
            by_contra hne
            exact hp (Nat.mem_properDivisors.mpr
              ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hv hd) hne⟩)
          exact (hmiss n (by omega) eq (by omega)).elim
        · omega

end MissingRanks384336

theorem OMA.solution : OMA.R_oeis_a384336_R1_H2_R3.H1 := by
  intro v n T hv ht ha
  let r := fun i => (((List.range i).map a).filter (fun x => decide (x ∣ v))).length
  have hs (i : ℕ) : r (i+1) = r i + if a i ∣ v then 1 else 0 := by
    by_cases h : a i ∣ v <;> simp [r, List.range_succ, h]
  obtain ⟨M, hcard, hmem⟩ := MissingRanks384336.exact_deficit v hv r rfl hs n
  have hc := List.count_le_length (a := v)
    (l := ((List.range n).map a).filter (fun x => decide (x ∣ v)))
  rw [List.count_filter (by simp)] at hc
  rw [← hcard]
  apply card_le_card
  intro t h
  refine (hmem t).mpr ⟨(ht t h).2.trans_le hc, fun i hi hi' he => ?_⟩
  have hpos : 0 < i := by
    by_contra! hle
    have e : i = 0 := by omega
    rw [e, show r 0 = 0 by rfl] at he
    exact (ht t h).1.ne he
  apply ha i hi hi'
  rw [successor_eq i hpos, hi']
  change r i ∈ T
  rwa [he]
