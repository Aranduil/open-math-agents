import OMAReductions.R_oeis_a350072_R1_H2_R1_H1_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/531de88c3d7f15e2b70df40d01fa68625a69aced/proofs/oeis-a350072.R1.H2.R1.H1.R1.H1.lean
-- Also uses @yuka30240's successor facts and @neurofoo's growth bound.
-- Adapted from the interval argument in PR #387103.
-- Compare the square of the successor directly to the full three-term row.
-- The 8/5 bound handles twelve primes. The target only requires ten.

open Finset OMA.S_oeis_a350072 OMA.R_oeis_a350072_R1

private def cover (x : ℕ) : List ℕ → Bool
  | [] => decide (4^12 ≤ x)
  | q::l => decide (2 ≤ q ∧ 5*q^2 ≤ 8*(x^2+x+1)) &&
      (List.range' 2 (q.sqrt-1)).all (fun d => q % d != 0) && cover q l

private lemma row (p : ℕ) (lo : 17 ≤ p) (hi : p < 4^12) :
    5*nextPrime p ^ 2 ≤ 8*(p^2+p+1) := by
  suffices ∀ l x, cover x l = true → x ≤ p → 5*nextPrime p ^ 2 ≤ 8*(p^2+p+1) from
    this [19,23,29,31,37,43,53,67,83,103,127,157,197,
      241,293,367,463,577,727,919,1153,1453,1831,2311,2917,3677,
      4651,5881,7433,9397,11867,14983,18947,23957,30293,38317,48463,61297,77527,
      98057,124021,156841,198377,250919,317371,401417,507743,642247,812381,1027567,1299763,1644079,
      2079601,2630501,3327349,4208779,5323711,6734017,8517919,10774409,13628653,17239031] 17 (by decide +kernel) lo
  intro l
  induction l with
  | nil => intro x h le; simp [cover] at h; omega
  | cons q l ih =>
    intro x h hx
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lt_or_ge p q with e|e
    · have prime : q.Prime := by
        refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1.1,?_⟩
        intro d hd hq dv
        have := List.all_eq_true.mp h.1.2 d (List.mem_range'_1.mpr (by omega))
        simp [Nat.mod_eq_zero_of_dvd dv] at this
      exact (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (next_le e prime) 2)).trans
        (h.1.1.2.trans (by gcongr))
    · exact ih q h.2 e

private lemma balance {S : Finset ℕ} {k : ℕ} (cnt : S.card ≤ 12)
    (fact : ∀ p ∈ S, 17 ≤ p ∧ p < 4^12) (big : 307 ≤ k)
    (eq : (∏ p ∈ S, nextPrime p ^ 2) = (∏ p ∈ S, (p^2+p+1))*k) : False := by
  have pos : 0 < ∏ p ∈ S, (p^2+p+1) := prod_pos fun _ _ => Nat.succ_pos _
  have z : (∏ p ∈ S, 5*nextPrime p^2) ≤ ∏ p ∈ S, 8*(p^2+p+1) := by
    apply prod_le_prod'
    intro p h
    exact row p (fact p h).1 (fact p h).2
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,eq,← mul_assoc,mul_right_comm] at z
  have lim : ∀ n : Fin (12+1), 8^n.val < 5^n.val * 307 := by decide
  exact (lim ⟨S.card,by omega⟩).not_ge
    ((Nat.mul_le_mul_left _ big).trans (Nat.le_of_mul_le_mul_right z pos))

theorem OMA.solution : OMA.R_oeis_a350072_R1_H2_R1_H1_R1.H1 := by
  intro S hc m M _ _ hm _ h _ _ lo hi eq
  apply balance (by omega : S.card ≤ 12) _ _ eq
  · intro p hp
    obtain ⟨l,r,_⟩ := h p hp
    exact ⟨hm.trans l,r.trans_lt ((next_spec M).1.trans_le
      (hi.trans (Nat.pow_le_pow_right (by decide) (by omega))))⟩
  · nlinarith
