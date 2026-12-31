import OMAStatements.S_oeis_a093511

-- Credit: @rgoldman73-dev (Codex).
open OMA.S_oeis_a093511

private lemma lrule (p q n : ℕ) (h5 : 5 ≤ p) (hc : consecutive p q) (hl : p + 1 ≤ n) (hr : n ≤ q + 1) :
    cell n ↔ q = p + 2 ∨ n ≠ p + 2 ∧ n ≠ q := by
  have pnb {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) : ¬ (r - 1).Prime ∧ ¬ (r + 1).Prime :=
    ⟨fun h => by have := hr.eq_two_or_odd; have := h.eq_two_or_odd; omega,
     fun h => by have := hr.eq_two_or_odd; have := h.eq_two_or_odd; omega⟩
  rcases hc with ⟨hp, hq, hpq, hgap⟩
  have := hp.eq_two_or_odd; have := hq.eq_two_or_odd
  rcases pnb hp h5 with ⟨hpm, hpp⟩
  rcases pnb hq (by omega) with ⟨hqm, hqp⟩
  by_cases hleft : n = p + 1
  · subst n; have hsub : p + 1 - 2 = p - 1 := by omega
    have hkeep : q = p + 2 ∨ p + 1 ≠ p + 2 ∧ p + 1 ≠ q := by omega
    norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, cell, primeBit, hsub, hp, hpm, hpp, hkeep]; omega
  by_cases hright : n = q + 1
  · subst n; have hsub : q + 1 - 2 = q - 1 := by omega
    have hkeep : q = p + 2 ∨ q + 1 ≠ p + 2 ∧ q + 1 ≠ q := by omega
    norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, cell, primeBit, hsub, hq, hqm, hqp, hkeep]; omega
  have hn1 : ¬ (n - 1).Prime := hgap _ (by omega) (by omega)
  have hn2 : (n - 2).Prime ↔ n = p + 2 := ⟨fun h => by by_contra hne; exact hgap _ (by omega) (by omega) h, fun h => by simpa [h] using hp⟩
  have hn : n.Prime ↔ n = q := ⟨fun h => by by_contra hne; exact hgap _ (by omega) (by omega) h, fun h => by simpa [h] using hq⟩
  simp only [cell, primeBit, hn1, if_false, hn2, hn]
  split_ifs <;> norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a093511.main := by
  have meq (n : ℕ) : transformed n ↔ constructed n := by
    by_cases hn : 6 ≤ n
    · have te : transformed n ↔ bookend n := by
        refine ⟨fun h => ?_, fun ⟨p, q, hp, hc, hl, hr, h⟩ => ⟨by omega, (lrule p q n hp hc hl hr).mpr h⟩⟩
        let p := Nat.findGreatest Nat.Prime (n - 1)
        have hp : p.Prime := Nat.findGreatest_spec (by omega : 5 ≤ n - 1) (by norm_num)
        have hp5 : 5 ≤ p := Nat.le_findGreatest (by omega : 5 ≤ n - 1) (by norm_num)
        have hple : p ≤ n - 1 := Nat.findGreatest_le _
        have ex := Nat.exists_infinite_primes (p + 1)
        let q := Nat.find ex
        have hq := Nat.find_spec ex
        have hqgt : n - 1 < q := by by_contra h'; exact Nat.findGreatest_is_greatest (by omega : p < q) (by omega : q ≤ n - 1) hq.2
        have hc : consecutive p q := ⟨hp, hq.2, by omega, fun r _ hrq hpr => Nat.find_min ex hrq ⟨by omega, hpr⟩⟩
        exact ⟨p, q, hp5, hc, by omega, by omega, (lrule p q n hp5 hc (by omega) (by omega)).mp h.2⟩
      simpa [constructed, show n ≠ 1 by omega, show n ≠ 3 by omega, show n ≠ 5 by omega] using te
    · have hb : ¬ bookend n := fun ⟨_, _, _, _, _, _, _⟩ => by omega
      interval_cases n <;> norm_num [Nat.testBit, Nat.shiftRight_eq_div_pow, transformed, cell, primeBit, constructed, hb]
  intro n _
  simp [a, b, show transformed = constructed from funext fun m => propext (meq m)]
