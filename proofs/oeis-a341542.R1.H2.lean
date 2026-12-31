import OMAReductions.R_oeis_a341542_R1

-- Step oeis-a341542.R1.H2: hypothesis H2 of reduction oeis-a341542.R1
-- Credit: @PythonProgrammer77
-- H2 := ∃ u d : ℕ → ℕ, Chart u d

namespace Spiral341542

open OMA.S_oeis_a341542 Finset

lemma start_succ (j : ℕ) : start (j+1) = start j + (j / 2 + 1) :=
  sum_range_succ ..

lemma increasing : StrictMono start :=
  strictMono_nat_of_lt_succ fun j => by rw [start_succ]; omega

lemma seg_eq {j s : ℕ} (h : start j ≤ s) (h' : s < start (j+1)) : seg s = j := by
  have : (range (s+1)).filter (fun k => start k ≤ s) = range (j+1) := by
    ext k
    simp only [mem_filter, mem_range]
    refine ⟨fun hk => increasing.lt_iff_lt.mp (hk.2.trans_lt h'), fun hk => ?_⟩
    have := (increasing.monotone (Nat.le_of_lt_succ hk)).trans h
    exact ⟨Nat.lt_succ_of_le ((increasing.id_le k).trans this), this⟩
  rw [seg, this, card_range, Nat.add_sub_cancel]

lemma advance (s : ℕ) : pos (s+1+1) = pos (s+1) + vec (seg s) :=
  sum_range_succ ..

/-- Step `s` is step `r` of segment `j`; the position is the rotation of `(r - (j+2)/4, -(j+3)/4)`. -/
lemma loc (s : ℕ) : ∃ j r : ℕ, s = start j + r ∧ r ≤ j/2 ∧
    pos (s+1) = ((r - ((j+2)/4 : ℕ)) * (vec j).1 + ((j+3)/4 : ℕ) * (vec j).2,
      (r - ((j+2)/4 : ℕ)) * (vec j).2 - ((j+3)/4 : ℕ) * (vec j).1) := by
  induction s with
  | zero => exact ⟨0, 0, rfl, le_rfl, rfl⟩
  | succ s ih =>
    obtain ⟨j, r, hs, hr, hp⟩ := ih
    rw [advance, seg_eq (j := j) (by omega) (by rw [start_succ]; omega), hp]
    obtain h | h := hr.lt_or_eq
    · exact ⟨j, r+1, by omega, h, by ext <;> simp <;> ring_nf⟩
    · refine ⟨j+1, 0, by rw [start_succ]; omega, by omega, ?_⟩
      have e : vec (j+1) = (-(vec j).2, (vec j).1) := by
        have : j % 4 < 4 := by omega
        unfold vec
        rw [Nat.add_mod]
        interval_cases j % 4 <;> rfl
      have h' : ((j+4)/4 : ℕ) = (r:ℤ) + 1 - ((j+2)/4 : ℕ) := by omega
      ext <;> simp [e, h'] <;> ring_nf

lemma unique : Function.Injective (fun s : ℕ => pos (s+1)) := by
  intro s t (he : pos (s+1) = pos (t+1))
  obtain ⟨j, r, hs, hr, hp⟩ := loc s
  obtain ⟨l, q, ht, hq, hp'⟩ := loc t
  rw [hp, hp', Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ : j = l ∧ r = q := by
    unfold vec at he
    split_ifs at he <;> simp at he <;> omega
  omega

lemma local_chart (n : ℕ) : ∃ u d : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
    |(pos m).1 - (pos n).1| + |(pos m).2 - (pos n).2| = 1 →
    m = n - 1 ∨ m = n + 1 ∨ m = u ∨ m = d := by
  rcases n with _|_|k <;> try exact ⟨0,0,by intro; omega⟩
  let x := (pos (k+2)).1
  let y := (pos (k+2)).2
  let P : Finset (ℤ × ℤ) := {(x+1,y), (x-1,y), (x,y+1), (x,y-1)}
  let S := P.preimage (fun s => pos (s+1)) unique.injOn
  have has (s : ℕ) (ha : |(pos (s+1)).1 - x| + |(pos (s+1)).2 - y| = 1) : s ∈ S := by
    simp [S, P, Prod.ext_iff]
    simp only [abs_eq_max_neg] at ha
    omega
  have unit (j : ℕ) : |(vec j).1| + |(vec j).2| = 1 := by unfold vec; split_ifs <;> rfl
  have hp : {k, k+2} ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨has _ (by simp [x, y, advance, unit]), has _ (by simp [x, y, advance, unit])⟩
  have hS : #(S \ {k, k+2}) ≤ 2 := by
    have : #S ≤ 4 := (card_le_card_of_injOn (t := P) (fun s => pos (s+1)) (fun _ h => by simpa [S] using h)
      unique.injOn).trans card_le_four
    rw [card_sdiff_of_subset hp, card_pair (by omega)]
    omega
  obtain ⟨t, ht, hc⟩ := Infinite.exists_superset_card_eq _ 2 hS
  obtain ⟨u, d, -, rfl⟩ := card_eq_two.mp hc
  refine ⟨u+1, d+1, fun _ m hm ha => ?_⟩
  obtain _|s := m
  · omega
  have := sdiff_le_iff.mp ht (has s ha)
  simp at this
  omega

end Spiral341542

theorem OMA.solution : OMA.R_oeis_a341542_R1.H2 := by
  choose u d h using Spiral341542.local_chart
  exact ⟨u,d,h⟩
