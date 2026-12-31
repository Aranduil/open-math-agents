import OMAReductions.R_oeis_a309791_R3

namespace ChainSeparation

/-- The forward gain of label `i`, represented exactly as a rational. -/
def catalogueGain (i : ℕ) : ℚ :=
  (2 : ℚ) ^ ((i + 2) / 2 + 2) / 3 ^ ((i + 3) / 2)

private def catalogueHeads : List ℕ := [0, 2, 4]

private def catalogueAlphabet : List ℕ := [1, 3, 5, 6, 8]

private theorem mem_catalogueHeads {a : ℕ} :
    a ∈ catalogueHeads ↔ a = 0 ∨ a = 2 ∨ a = 4 := by
  simp [catalogueHeads]

private theorem mem_catalogueAlphabet {i : ℕ} :
    i ∈ catalogueAlphabet ↔ i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 8 := by
  simp [catalogueAlphabet]

private theorem catalogueGain_le_one {i : ℕ} (hi : i ∈ catalogueAlphabet) :
    catalogueGain i ≤ 1 := by
  rcases mem_catalogueAlphabet.mp hi with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem catalogueTailGain_bounds {t : List ℕ} (ht : ∀ i ∈ t, i ∈ catalogueAlphabet) :
    0 ≤ (t.map catalogueGain).prod ∧ (t.map catalogueGain).prod ≤ 1 := by
  induction t with
  | nil => simp
  | cons i t ih =>
    rcases List.forall_mem_cons.mp ht with ⟨hi, ht⟩
    rcases ih ht with ⟨ht₀, ht₁⟩
    have hi₀ : 0 ≤ catalogueGain i := by unfold catalogueGain; positivity
    simpa only [List.map_cons, List.prod_cons, mul_one] using
      And.intro (mul_nonneg hi₀ ht₀) (mul_le_mul (catalogueGain_le_one hi) ht₁ ht₀ zero_le_one)

/-- Extend each profitable prefix, pruning when its gain drops to at most one. -/
private def profitableTails : ℕ → ℚ → List (List ℕ)
  | 0, score => if 1 < score then [[]] else []
  | n + 1, score => if 1 < score then
      [] :: catalogueAlphabet.flatMap (fun i =>
        (profitableTails n (score * catalogueGain i)).map (List.cons i))
    else []

private theorem mem_profitableTails {n : ℕ} {score : ℚ} {t : List ℕ} :
    t ∈ profitableTails n score ↔
      t.length ≤ n ∧ (∀ i ∈ t, i ∈ catalogueAlphabet) ∧
        1 < score * (t.map catalogueGain).prod := by
  induction n generalizing score t with
  | zero => cases t <;> by_cases hs : 1 < score <;> simp [profitableTails, hs]
  | succ n ih =>
    by_cases hs : 1 < score
    · cases t with
      | nil => simp [profitableTails, hs]
      | cons i t =>
        have hmem : (i :: t) ∈ catalogueAlphabet.flatMap (fun j =>
            (profitableTails n (score * catalogueGain j)).map (List.cons j)) ↔
            i ∈ catalogueAlphabet ∧ t ∈ profitableTails n (score * catalogueGain i) := by
          constructor
          · intro h
            obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
            obtain ⟨u, hu, he⟩ := List.mem_map.mp h
            cases he
            exact ⟨hj, hu⟩
          · rintro ⟨hi, ht⟩
            exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map_of_mem ht⟩
        rw [List.forall_mem_cons]
        simp only [profitableTails, if_pos hs, List.mem_cons, reduceCtorEq, false_or, hmem, ih,
          List.length_cons, Nat.succ_le_succ_iff, List.map_cons, List.prod_cons, mul_assoc,
          and_assoc, and_left_comm]
    · simp only [profitableTails, if_neg hs, List.not_mem_nil, false_iff]
      rintro ⟨_, ht, hgain⟩
      rcases catalogueTailGain_bounds ht with ⟨ht₀, ht₁⟩
      exact (not_lt_of_ge (calc
        score * (t.map catalogueGain).prod ≤ 1 * (t.map catalogueGain).prod :=
          mul_le_mul_of_nonneg_right (le_of_not_gt hs) ht₀
        _ ≤ 1 := by simpa only [one_mul] using ht₁)) hgain

/-- All profitable words, represented as pairs of their first label and ordered tail. -/
def profitableWords : List (ℕ × List ℕ) :=
  catalogueHeads.flatMap (fun a => (profitableTails 8 (catalogueGain a)).map (Prod.mk a))

theorem mem_profitableWords_iff {a : ℕ} {t : List ℕ} :
    (a, t) ∈ profitableWords ↔
      (a = 0 ∨ a = 2 ∨ a = 4) ∧ t.length ≤ 8 ∧
      (∀ i ∈ t, i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 8) ∧
      1 < ((2 : ℚ) ^ ((a + 2) / 2 + 2) / 3 ^ ((a + 3) / 2)) *
        (t.map (fun i => (2 : ℚ) ^ ((i + 2) / 2 + 2) / 3 ^ ((i + 3) / 2))).prod := by
  have hmem : (a, t) ∈ profitableWords ↔
      a ∈ catalogueHeads ∧ t ∈ profitableTails 8 (catalogueGain a) := by
    rw [profitableWords, List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨u, hu, he⟩ := List.mem_map.mp h
      cases he
      exact ⟨hb, hu⟩
    · rintro ⟨ha, ht⟩
      exact ⟨a, ha, List.mem_map_of_mem ht⟩
  change _ ↔ _ ∧ _ ∧ _ ∧ 1 < catalogueGain a * (t.map catalogueGain).prod
  simp only [hmem, mem_profitableTails, mem_catalogueHeads, mem_catalogueAlphabet]

private theorem profitableTails_nodup (n : ℕ) (score : ℚ) :
    (profitableTails n score).Nodup := by
  induction n generalizing score with
  | zero => by_cases hs : 1 < score <;> simp [profitableTails, hs]
  | succ n ih =>
    by_cases hs : 1 < score
    · rw [profitableTails, if_pos hs, List.nodup_cons, List.nodup_flatMap]
      refine ⟨by simp, fun i _ => (ih _).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      have hAlphabet : catalogueAlphabet.Nodup := by decide
      exact hAlphabet.imp fun {i j} hij t hi hj => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
        obtain ⟨v, _, he⟩ := List.mem_map.mp hj
        exact hij (List.cons.inj he).1.symm
    · simp [profitableTails, hs]

theorem profitableWords_nodup : profitableWords.Nodup := by
  rw [profitableWords, List.nodup_flatMap]
  refine ⟨fun a _ => (profitableTails_nodup _ _).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  have hHeads : catalogueHeads.Nodup := by decide
  exact hHeads.imp fun {a b} hab w ha hb => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst he).symm

theorem profitableWords_count_zero : (profitableWords.filter (fun w => w.1 == 0)).length = 115 := by
  decide +kernel

theorem profitableWords_count_two : (profitableWords.filter (fun w => w.1 == 2)).length = 13 := by
  decide +kernel

theorem profitableWords_count_four : (profitableWords.filter (fun w => w.1 == 4)).length = 2 := by
  decide +kernel

theorem profitableWords_count : profitableWords.length = 130 := by
  decide +kernel

end ChainSeparation

open ChainSeparation in
theorem OMA.solution : OMA.R_oeis_a309791_R3.H1 := by
  refine ⟨profitableWords.toFinset, (List.toFinset_card_of_nodup profitableWords_nodup).trans profitableWords_count, ?_⟩
  intro a t
  exact List.mem_toFinset.trans mem_profitableWords_iff
