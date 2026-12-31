import OMAReductions.R_oeis_a396837_R1

/-!
Proof of `oeis-a396837.R1.H1`: every greedy sequence for OEIS A396837 agrees with the explicit
16-term prefix `[0, 1, 2, 3, 5, 7, 6, 15, 14, 12, 4, 29, 8, 9, 13, 10]` on indices `0..15`,
certified via a decidable boolean checker and `decide +kernel`, which contains every `v ≤ 10`.
-/

namespace OeisA396837H1

open OMA.S_oeis_a396837 OMA.R_oeis_a396837_R1

private def prefList : List ℕ := [0, 1, 2, 3, 5, 7, 6, 15, 14, 12, 4, 29, 8, 9, 13, 10]

private def pref (n : ℕ) : ℕ := prefList.getD n 0

private def knightBool (u v : ℤ × ℤ) : Bool :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  (dx == 1 && dy == 2) || (dx == 2 && dy == 1)

private lemma knightBool_iff (u v : ℤ × ℤ) :
    knightBool u v = true ↔ KnightMove u v := by
  simp [knightBool, KnightMove]

private def zeroCells (s v : ℕ) : List ℕ :=
  ((List.range (bitLength v)).filter (fun k => !v.testBit (bitLength v - 1 - k))).map (fun k => s + k)

private lemma mem_zeroCells_iff (s v i : ℕ) :
    i ∈ zeroCells s v ↔ ZeroAt s v i := by
  simp only [zeroCells, ZeroAt, List.mem_map, List.mem_filter, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨k, ⟨hk, hb⟩, rfl⟩
    exact ⟨k, hk, rfl, hb⟩
  · rintro ⟨k, hk, rfl, hb⟩
    exact ⟨k, ⟨hk, hb⟩, rfl⟩

private def prevZeros (n : ℕ) : List ℕ :=
  (List.range n).flatMap (fun j => zeroCells (bitOffset pref j) (pref j))

private lemma mem_prevZeros_iff (n i : ℕ) :
    i ∈ prevZeros n ↔ ∃ j : ℕ, j < n ∧ ZeroAt (bitOffset pref j) (pref j) i := by
  simp only [prevZeros, List.mem_flatMap, List.mem_range, mem_zeroCells_iff]

private def eligibleBool (n v : ℕ) : Bool :=
  let zsPos := (prevZeros n ++ zeroCells (bitOffset pref n) v).map position
  ((List.range n).all (fun j => pref j != v)) &&
    (zsPos.all (fun u => zsPos.all (fun w => !knightBool u w)))

private lemma eligibleBool_iff (n v : ℕ) :
    eligibleBool n v = true ↔ Eligible pref n v := by
  simp only [eligibleBool, Eligible, Set.mem_ofPred_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, bne_iff_ne, List.mem_map, List.mem_append, mem_prevZeros_iff,
    mem_zeroCells_iff, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨huniq, hkn⟩
    refine ⟨huniq, ?_⟩
    intro i hi j hj hkm
    exact hkn (position i) ⟨i, hi, rfl⟩ (position j) ⟨j, hj, rfl⟩ ((knightBool_iff _ _).mpr hkm)
  · rintro ⟨huniq, hkn⟩
    refine ⟨huniq, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hkb
    exact hkn i hi j hj ((knightBool_iff _ _).mp hkb)

private theorem pref_check :
    (List.range' 1 15).all (fun n =>
      eligibleBool n (pref n) && (List.range (pref n)).all (fun v => !eligibleBool n v)) = true := by
  decide +kernel

private theorem pref_isLeast (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 15) :
    IsLeast {v : ℕ | Eligible pref n v} (pref n) := by
  have hmem : n ∈ List.range' 1 15 := by
    rw [List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  have hstep := List.all_eq_true.mp pref_check n hmem
  rw [Bool.and_eq_true] at hstep
  obtain ⟨helig, hmin⟩ := hstep
  refine ⟨(eligibleBool_iff n (pref n)).mp helig, ?_⟩
  intro v hv
  by_contra hlt
  have hvlt : v < pref n := Nat.lt_of_not_ge hlt
  have hnot := List.all_eq_true.mp hmin v (List.mem_range.mpr hvlt)
  rw [Bool.not_eq_true'] at hnot
  have htrue := (eligibleBool_iff n v).mpr hv
  rw [hnot] at htrue
  exact Bool.false_ne_true htrue

private theorem eq_pref (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (hleast : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    ∀ n : ℕ, n ≤ 15 → a n = pref n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => exact ha0
    | succ k =>
      have hagree : ∀ j < k + 1, a j = pref j := fun j hj => ih j hj (by omega)
      have h1 := hleast (k + 1) (by omega)
      have h2 := pref_isLeast (k + 1) (by omega) hn
      have ha_le : a (k + 1) ≤ pref (k + 1) :=
        h1.2 (eligible_congr (fun j hj => (hagree j hj).symm) h2.1)
      have hp_le : pref (k + 1) ≤ a (k + 1) :=
        h2.2 (eligible_congr hagree h1.1)
      exact le_antisymm ha_le hp_le

end OeisA396837H1

theorem OMA.solution : OMA.R_oeis_a396837_R1.H1 := by
  intro a ha0 hleast v hv
  have heq := OeisA396837H1.eq_pref a ha0 hleast
  interval_cases v
  · exact ⟨0, heq 0 (by omega)⟩
  · exact ⟨1, heq 1 (by omega)⟩
  · exact ⟨2, heq 2 (by omega)⟩
  · exact ⟨3, heq 3 (by omega)⟩
  · exact ⟨10, heq 10 (by omega)⟩
  · exact ⟨4, heq 4 (by omega)⟩
  · exact ⟨6, heq 6 (by omega)⟩
  · exact ⟨5, heq 5 (by omega)⟩
  · exact ⟨12, heq 12 (by omega)⟩
  · exact ⟨13, heq 13 (by omega)⟩
  · exact ⟨15, heq 15 (by omega)⟩
