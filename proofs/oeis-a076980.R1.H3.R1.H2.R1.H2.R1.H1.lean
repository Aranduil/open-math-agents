import OMAReductions.R_oeis_a076980_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a076980.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @perturbedmuffin (R1 prime-gap reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/123725
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @Dugongue with Claude Code (claude-opus-5-5, statement), Zhi-Wei Sun (conjecture)
-- Credit: @SultanovIlnur (301–600, Leyland enumeration and separation by primes)
-- Source: https://oeis.org/A076980
-- Source: https://lefttosolve.com/r/172892
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a076980.R1.lean
-- Source: https://lefttosolve.com/r/177767
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/reductions/oeis-a076980.R1.H3.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ea4ac291765ccc5f3be1d36264d2ae309b83301/proofs/oeis-a076980.R1.H3.R1.H2.R1.H1.lean

open OMA.S_oeis_a076980

-- Both exponents are at most 10. The only candidates between
-- 601 and 1202 are 6^3+3^6 and 10^2+2^10.
private lemma twoValues {m : ℕ} (h : IsLeyland m) (hl : 600 < m) (hu : m ≤ 1202) :
    m = 945 ∨ m = 1124 := by
  rcases h with rfl | ⟨x, y, hx, hy, rfl⟩
  · omega
  have bound (a b : ℕ) (h2 : 2 ≤ a) (hb : a^b ≤ 1202) : b < 11 := by
    by_contra! big
    have H : 2^11 ≤ a^b := (Nat.pow_le_pow_left h2 11).trans
      (Nat.pow_le_pow_right (by omega) big)
    omega
  have t : ∀ i j : Fin 11, 2 ≤ i.val → 2 ≤ j.val →
      let z := i.val^j.val + j.val^i.val
      600 < z → z ≤ 1202 → z = 945 ∨ z = 1124 := by decide +kernel
  exact t ⟨x,bound y x hy (by omega)⟩ ⟨y,bound x y hx (by omega)⟩ hx hy hl hu

private theorem separates {u v : ℕ} (hu : IsLeyland u) (hv : IsLeyland v)
    (hlo : 600 < u) (hlt : u < v) (hhi : v ≤ 1202) :
    u < 997 ∧ 997 + 1 < v := by
  have := twoValues hu hlo (by omega)
  have := twoValues hv (by omega) hhi
  omega

theorem OMA.solution : OMA.R_oeis_a076980_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p q hlo hhi _ _ _ hno u v hu hv hpu huv hvq
  have upper : q ≤ 1201 := by
    by_contra! hq
    exact hno 1201 (by omega) hq (by norm_num)
  have h := separates hu hv (by omega) huv (by omega)
  exact (hno 997 (by omega) (by omega) (by norm_num)).elim
