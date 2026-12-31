import OMAStatements.S_oeis_a284934

-- Adapted from @ceejcake's proof of A284934 and the discrepancy
-- argument used for A286489. A replacement preserves its first letter.

open OMA.S_oeis_a284934 Filter Real

theorem T m : tm (2 * m) = tm m ∧ tm (2 * m + 1) = 1 - tm m ∧ tm m < 2 := by
  cases m <;> simp [tm, mul_add] <;> grind

def d : ℕ → ℤ
  | 0 => 0
  | n + 1 => d n + if tm n = tm (n + 1) then 2 else -1

theorem E : ∀ m, d (2 * m) = -d m ∧ d (2 * m + 1) = -1 - d m
  | 0 => by simp [d, tm]
  | m + 1 => by grind [d, T m, T (m + 1), E m]

theorem B n : d n ^ 2 ≤ 2 * n := by
  induction n using Nat.evenOddRec <;> simp [d.eq_1, E] <;> nlinarith

abbrev C := Nat.count (w · = 1)

private lemma letter k : w k = tm (pos k) := by unfold w; split <;> grind

-- Track the discrepancy at the input cursor. Two consecutive zeroes
-- cannot begin at the cursor because the preceding 1001 would be skipped.
set_option maxHeartbeats 800000 in
private theorem K : ∀ k, 6 * C k - 4 * k = d (pos k) - 3*tm (pos k) ∧ pos k ≤ 4*k ∧
    (tm (pos k) = 0 → tm (pos k+1) = 1)
  | 0 => by simp [pos,d,tm]
  | k+1 => by
    rw [C,Nat.count_succ,letter,pos]
    have := K k
    generalize pos k = p at *
    obtain ⟨m,rfl|rfl⟩ := Nat.even_or_odd' p <;>
      split_ifs <;> grind [d,T m,T (m+1),T (m+2)]

private theorem H (k) : w k = 1 ∨ w (k+1) = 1 := by
  rw [letter,letter,pos]
  grind [K k,T (pos k)]

theorem OMA.solution : type_of% @OMA.S_oeis_a284934.main := by
  have h k : (3 * C k - 2 * k : ℤ) ^ 2 ≤ 16 * k + 72 := by
    have hz := (T (pos k)).2.2
    have he := (K k).1
    have hb := (K k).2.1
    have hu : (3*(tm (pos k):ℤ))^2 ≤ 9 := by nlinarith
    nlinarith [B (pos k),sq_nonneg (d (pos k) + 3*(tm (pos k):ℤ)),
      congrArg (fun z : ℤ => z^2) he]
  have I : (setOf (w · = 1)).Infinite := fun f => by
    obtain ⟨b, l⟩ : ∃ b, ∀ m, C m ≤ b := ⟨_, Nat.count_le_card f⟩
    have := h (9 * b + 99)
    have := l (9 * b + 99)
    zify at *
    nlinarith
  have c n : C (a (n + 1)) = n + 1 := Nat.count_nth_succ_of_infinite I n
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := Nat.nth_strictMono I n.lt_succ_self
    have := @Nat.le_nth_of_lt_nth_succ (w · = 1) n
    have := H (Nat.nth (w · = 1) n + 1)
    simp only [a, Nat.add_sub_cancel]
    grind
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => abs_le_sqrt ?_⟩) (sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat 999).sqrt))
  have := h (a (n + 1))
  rify [c] at this
  have : (a (n + 1) : ℝ) ≤ 99 * (n + 1) := by nlinarith
  field_simp
  push_cast
  nlinarith
