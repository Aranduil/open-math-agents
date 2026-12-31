import OMAReductions.R_oeis_a284672_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: The decimal suffix argument follows @kimihiro64's reduction #325998.

namespace SevenSuffix

-- Record each digit in a ten-bit set. Stop at the end of the actual numeral,
-- so padding a short remainder cannot supply a missing zero.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, seen => seen == 1023
  | fuel + 1, n, seen =>
    if seen = 1023 then true
    else if n = 0 then false
    else scan fuel (n / 10) (seen ||| 2 ^ (n % 10))

private lemma full {d : ℕ} (hd : d < 10) : Nat.testBit 1023 d = true := by
  rw [show 1023 = 2 ^ 10 - 1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true hd]

private lemma sound {d : ℕ} (hd : d < 10) (fuel n seen : ℕ)
    (ok : scan fuel n seen = true) :
    seen.testBit d = true ∨ d ∈ Nat.digits 10 n := by
  induction fuel generalizing n seen with
  | zero =>
    simp only [scan, beq_iff_eq] at ok
    exact .inl (ok.symm ▸ full hd)
  | succ f ih =>
    rw [scan] at ok
    split at ok
    · rename_i h
      exact .inl (h.symm ▸ full hd)
    split at ok
    · contradiction
    rename_i hn
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.mem_cons]
    have step := ih _ _ ok
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at step
    exact step.elim (fun h => h.elim Or.inl (fun e => .inr (.inl e.symm))) (fun h => .inr (.inr h))

private lemma suffix (n w d : ℕ) (h : d ∈ Nat.digits 10 (n % 10 ^ w)) :
    d ∈ Nat.digits 10 n := by
  induction w generalizing n with
  | zero => simp [Nat.mod_one] at h
  | succ w ih =>
    by_cases he : n % 10 ^ (w + 1) = 0
    · simp [he] at h
    have hn : n ≠ 0 := fun hz => he (by simp [hz])
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) he, List.mem_cons] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.mem_cons]
    rcases h with h | h
    · exact .inl (h.trans (Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))))
    · rw [pow_succ', Nat.mod_mul_right_div_self] at h
      exact .inr (ih _ h)

private def good (k : ℕ) := scan 100 (7 ^ k % 10 ^ 100) 0

private lemma covers {k : ℕ} (h : good k = true) : OMA.S_oeis_a284672.Pan k := by
  intro d hd
  apply suffix _ 100
  exact (sound hd 100 _ 0 h).resolve_left (by simp)

-- Each batch covers fifty odd exponents.
private theorem batch (j : Fin 110) :
    ∀ i : Fin 50, good (11001 + 2 * (50 * j.val + i.val)) = true := by
  fin_cases j <;> decide +kernel

end SevenSuffix

theorem OMA.solution : OMA.R_oeis_a284672_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi ho _
  obtain ⟨m, hm⟩ := ho
  let j : Fin 110 := ⟨(m - 5500) / 50, by omega⟩
  let i : Fin 50 := ⟨(m - 5500) % 50, by omega⟩
  have hk : 11001 + 2 * (50 * j.val + i.val) = k := by dsimp [i, j]; omega
  have h := SevenSuffix.batch j i
  rw [hk] at h
  exact SevenSuffix.covers h
