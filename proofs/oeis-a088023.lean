import OMAStatements.S_oeis_a088023

open OMA.S_oeis_a088023

lemma step_length (L : List ℕ) : (step L).length = 2 * L.length := by
  simp [step]
  omega

lemma block_length (k : ℕ) : (block k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [block, step_length, ih, Nat.pow_succ]
    omega

lemma step_getElem_left (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (step L)[i]'(by rw [step_length]; omega) = L[i] := by
  simp [step, List.getElem_append_left hi]

lemma step_getElem_right (L : List ℕ) (j : ℕ) (hj : j < L.length) :
    (step L)[L.length + j]'(by rw [step_length]; omega) =
      L[L.length - 1 - j]'(by omega) + (j + 1) := by
  simp only [step]
  rw [List.getElem_append_right (by omega)]
  have hsub : L.length + j - L.length = j := by omega
  simp only [hsub, List.getElem_map, List.getElem_zipIdx, List.getElem_reverse]
  omega

lemma block_getElem_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : ℕ) (hi : i < (block k₁).length) :
    (block k₂)[i]'(by
      rw [block_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hk)) =
      (block k₁)[i] := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    exact step_getElem_left (block m) i (by
      rw [block_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hm))

lemma step_bound (L : List ℕ) (hL : 0 < L.length)
    (ih : ∀ i (hi : i + 1 < L.length), L[i] ≤ L[i + 1] ∧ L[i + 1] ≤ L[i] + 1) :
    ∀ i (hi : i + 1 < (step L).length),
      (step L)[i] ≤ (step L)[i + 1] ∧ (step L)[i + 1] ≤ (step L)[i] + 1 := by
  intro i hi
  rw [step_length] at hi
  by_cases h1 : i + 1 < L.length
  · rw [step_getElem_left L i (by omega), step_getElem_left L (i + 1) h1]
    exact ih i h1
  · by_cases h2 : i + 1 = L.length
    · have edge := step_getElem_right L 0 hL
      simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add] at edge
      rw [step_getElem_left L i (by omega)]
      simp only [← h2, Nat.add_sub_cancel] at edge
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : L.length ≤ i)
      have right := step_getElem_right L (j + 1) (by omega)
      simp only [← Nat.add_assoc] at right
      rw [step_getElem_right L j (by omega), right]
      have adj := ih (L.length - 1 - (j + 1)) (by omega)
      simp only [show L.length - 1 - (j + 1) + 1 = L.length - 1 - j by omega] at adj
      omega

lemma block_bound (k : ℕ) :
    ∀ i (hi : i + 1 < (block k).length),
      (block k)[i] ≤ (block k)[i + 1] ∧ (block k)[i + 1] ≤ (block k)[i] + 1 := by
  induction k with
  | zero =>
    intro i hi
    simp [block] at hi
  | succ k ih =>
    apply step_bound (block k)
    · rw [block_length]; exact Nat.two_pow_pos k
    · exact ih

lemma term_in_block (n k : ℕ) (hk : Nat.log2 (n + 1) + 1 ≤ k)
    (hi : n < (block k).length) : a (n + 1) = (block k)[n] := by
  have hs : n < (block (Nat.log2 (n + 1) + 1)).length := by
    rw [block_length]; have := Nat.lt_log2_self (n := n + 1); omega
  rw [block_getElem_le hk n hs]
  simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]

theorem OMA.solution : type_of% @OMA.S_oeis_a088023.main := by
  rintro (_ | n) hn
  · omega
  let k := max (Nat.log2 (n + 1) + 1) (Nat.log2 (n + 2) + 1)
  have hk : Nat.log2 (n + 2) + 1 ≤ k := Nat.le_max_right _ _
  have hi : n + 1 < (block k).length := by
    rw [block_length]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have := Nat.lt_log2_self (n := n + 2)
    omega
  rw [term_in_block n k (Nat.le_max_left _ _) (by omega), term_in_block (n + 1) k hk hi]
  exact (block_bound k n hi).1
