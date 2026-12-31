import OMAReductions.R_oeis_a364198_R2

-- Credit: @Aranduil
-- Sources: https://oeis.org/A364198 and https://oeis.org/A364197
-- Related table lemmas for the Nat.dist formalization by @Qwert-ly:
-- https://github.com/lefttosolve2/open-math-agents/blob/bcda9d4393c860fe3d39593c61ea135b0d8a4b8d/reductions/oeis-a364197.R1.lean
open OMA.S_oeis_a364198

namespace FirstHeights

lemma tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma tab_value (i n : ℕ) (h : i ≤ n) : (tab n).getD i 0 = b i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [tab, List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    exact ih

-- An out-of-range lookup gives zero, the value at position zero.
def back (n : ℕ) : ℕ :=
  if b n ^ 2 ≤ n then n - b n ^ 2 else
    if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0

lemma back_bounds (n : ℕ) : back n ≤ n ∧ n ≤ back n + b n ^ 2 := by
  unfold back
  split_ifs <;> omega

lemma step (n : ℕ) : b (n+1) = b (back n) + 1 := by
  change (tab (n+1)).getD (n+1) 0 = _
  rw [tab, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length, Nat.sub_self]
  change (tab n).getD ((n : ℤ) - (b n : ℤ) ^ 2).natAbs 0 + 1 = b (back n) + 1
  rw [← Nat.cast_pow]
  by_cases h : b n ^ 2 ≤ 2*n
  · have eq : ((n : ℤ) - (↑(b n ^ 2) : ℤ)).natAbs = back n := by
      unfold back
      split_ifs <;> omega
    rw [eq, tab_value _ _ (back_bounds n).1]
  · have large : (tab n).length ≤ ((n : ℤ) - (↑(b n ^ 2) : ℤ)).natAbs := by
      rw [tab_length]
      omega
    rw [List.getD_eq_default _ _ large, show back n = 0 by unfold back; split_ifs <;> omega]
    rfl

-- Following a parent edge loses one unit of height. On a prefix with
-- heights at most h, each edge travels between 1 and h²+1 positions.
lemma bounds (n : ℕ) : b n ≤ n ∧
    ∀ h : ℕ, (∀ i ≤ n, b i ≤ h) → n ≤ b n * (h^2 + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨le_rfl, fun _ _ => Nat.zero_le _⟩
    | succ n =>
      obtain ⟨hle, hdist⟩ := back_bounds n
      obtain ⟨height, length⟩ := ih (back n) (Nat.lt_succ_of_le hle)
      rw [step]
      refine ⟨Nat.succ_le_succ (height.trans hle), ?_⟩
      intro h bounded
      have hs := Nat.pow_le_pow_left (bounded n (by omega)) 2
      have hp := length h (fun i hi => bounded i (by omega))
      rw [Nat.succ_mul]
      omega

lemma reaches (h : ℕ) : {i | h ≤ b i}.Nonempty := by
  by_contra hn
  have cap (i : ℕ) : b i ≤ h :=
    le_of_lt (lt_of_not_ge (fun hi => hn ⟨i, hi⟩))
  let n := h * (h^2 + 1) + 1
  have hn' := (bounds n).2 h (fun i _ => cap i)
  exact (Nat.not_succ_le_self _) (hn'.trans (Nat.mul_le_mul_right _ (cap n)))

lemma record (h : ℕ) : h ≤ a h ∧ b (a h) = h ∧ ∀ i < a h, b i < h := by
  let j := sInf {i | h ≤ b i}
  have lower : h ≤ b j := Nat.sInf_mem (reaches h)
  have first (i : ℕ) (hi : i < j) : b i < h := by
    exact lt_of_not_ge (fun he => hi.not_ge (Nat.sInf_le (s := {i | h ≤ b i}) he))
  have upper (m : ℕ) (hm : ∀ i < m, b i < h) : b m ≤ h := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [step]
      exact hm _ (Nat.lt_succ_of_le (back_bounds n).1)
  have hit := le_antisymm (upper j first) lower
  have aha : b (a h) = h := Nat.sInf_mem (s := {i | b i = h}) ⟨j, hit⟩
  have aj : a h ≤ j := Nat.sInf_le (s := {i | b i = h}) hit
  exact ⟨aha.ge.trans (bounds (a h)).1, aha, fun i hi => first i (hi.trans_le aj)⟩

end FirstHeights

theorem OMA.solution : OMA.R_oeis_a364198_R2.H1 := by
  exact ⟨rfl, FirstHeights.step, FirstHeights.record⟩
