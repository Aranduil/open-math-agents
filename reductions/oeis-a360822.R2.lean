import OMAStatements.S_oeis_a360822

/-!
The 72 positive roots below one billion can be certified by extending decimal suffixes.
This single table gives both the conjectured count and largest term after the tail
exclusion. H2 reproduces the open large-root condition from @trevthom's R1.H2.R1.
-/

namespace OMA.R_oeis_a360822_R2
open OMA.S_oeis_a360822


/-- All qualifying roots in the finite search interval belong to the explicit table. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000000000 → IsTerm n → n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33, 43, 53, 63, 67, 77, 83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293, 297, 298, 303, 313, 314, 316, 447, 583, 707, 767, 833, 836, 917, 943, 947, 1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367, 94863, 141067, 298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327, 940206833] : List ℕ)

/-- The outstanding tail is exactly the corresponding hypothesis of R1.H2.R1. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → ¬ IsTerm n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360822.main := by
  intro small tail
  let listed : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 22, 23, 27, 28, 29, 30, 31, 33, 43, 53, 63, 67, 77, 83, 91, 93, 94, 97, 99, 141, 167, 173, 197, 283, 293, 297, 298, 303, 313, 314, 316, 447, 583, 707, 767, 833, 836, 917, 943, 947, 1378, 2917, 2983, 3033, 5467, 9417, 9433, 29983, 31367, 94863, 141067, 298327, 299833, 314641, 316053, 3160583, 3162083, 9427083, 29983327, 940206833]
  have all_valid : listed.all (fun k => decide (0 < k ∧
      ((Nat.digits 10 (k ^ 2)).filter (fun d => d < 8)).length ≤ 2 ∧ k ≤ 940206833)) := by
    dsimp only [listed]
    decide +kernel
  have listed_valid (n : ℕ) (hn : n ∈ listed) : IsTerm n ∧ n ≤ 940206833 := by
    have v := of_decide_eq_true (List.all_eq_true.mp all_valid n hn)
    exact ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  have eqset : {n : ℕ | IsTerm n} = ↑listed.toFinset := by
    ext n
    change IsTerm n ↔ n ∈ listed.toFinset
    rw [List.mem_toFinset]
    constructor
    · intro hn
      by_cases h : n ≤ 1000000000
      · exact small n h hn
      · exact (tail n (by omega) hn).elim
    · exact fun h => (listed_valid n h).1
  change Set.ncard {n : ℕ | IsTerm n} = 72 ∧ IsGreatest {n : ℕ | IsTerm n} 940206833
  rw [eqset]
  constructor
  · rw [Set.ncard_coe_finset]
    dsimp only [listed]
    decide +kernel
  · constructor
    · change 940206833 ∈ listed.toFinset
      dsimp only [listed]
      decide +kernel
    · intro n hn
      exact (listed_valid n (List.mem_toFinset.mp hn)).2

end OMA.R_oeis_a360822_R2
