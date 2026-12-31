import OMAReductions.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a245688.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @trador01 (statement with Claude Code, claude-opus-5-5)
-- Source: https://oeis.org/A245688 (OEIS Foundation, CC BY-SA 4.0)
-- Credit: @hafidh561 (R2 finite Fibonacci index argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/161847
-- Credit: @benfavre (preceding interval ending at 600)
-- Source: https://lefttosolve.com/r/175929
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/oeis-a245688.R2.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/oeis-a245688.R2.H1.R1.H2.R1.H1.lean

/-!
For 1001 ≤ n ≤ 1200 we have 6 Fₖ ≤ n²+1, hence k < 28.
For any product in range, subtracting one gives a quadratic nonresidue
modulo at least one of 5, 9, 11. This also handles i = 5.
-/

private def qr (d x : ℕ) : Bool :=
  (List.range d).any fun a => a^2 % d == x % d

private lemma qr_sq {d : ℕ} (hd : 0 < d) (n : ℕ) : qr d (n^2) = true := by
  apply List.any_eq_true.mpr
  refine ⟨n % d, List.mem_range.mpr (Nat.mod_lt n hd), beq_iff_eq.mpr ?_⟩
  rw [← Nat.pow_mod]

set_option maxHeartbeats 3000000 in
private lemma residue_check : ∀ i j k : Fin 28,
    2 < i.val → i.val < j.val → j.val < k.val →
    let p := Nat.fib i * Nat.fib j * Nat.fib k
    1001^2 + 1 ≤ p → p ≤ 1200^2 + 1 →
    qr 5 (p-1) = true → qr 9 (p-1) = true → qr 11 (p-1) = false := by
  decide +kernel

private lemma exclude (n i j k : ℕ) (lo : 1000 < n) (hi : n ≤ 1200)
    (hi' : 1 < Nat.fib i) (hij : Nat.fib i < Nat.fib j) (hjk : Nat.fib j < Nat.fib k)
    (eq : n^2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k) : False := by
  have i3 : 2 < i := lt_of_not_ge fun h =>
    hi'.not_ge (by simpa using Nat.fib_mono h)
  have ij : i < j := lt_of_not_ge fun h => hij.not_ge (Nat.fib_mono h)
  have jk : j < k := lt_of_not_ge fun h => hjk.not_ge (Nat.fib_mono h)
  have hb : 6 * Nat.fib k ≤ n^2 + 1 := by
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ Nat.fib i by omega)
      (show 3 ≤ Nat.fib j by omega))
  have hmax := Nat.pow_le_pow_left hi 2
  have hmin := Nat.pow_le_pow_left (show 1001 ≤ n by omega) 2
  have hk : k < 28 := by
    by_contra! h
    have ht := Nat.fib_mono h
    rw [show Nat.fib 28 = 317811 by decide] at ht
    omega
  have bad := residue_check ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,hk⟩ i3 ij jk
  dsimp only at bad
  rw [← eq, Nat.add_sub_cancel] at bad
  have := bad (by omega) (by omega) (qr_sq (by decide) n) (qr_sq (by decide) n)
  rw [qr_sq (by decide)] at this
  contradiction

theorem OMA.solution : OMA.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n i j k _ hi lo hi' hij hjk eq _ _ _
  exact (exclude n i j k lo hi hi' hij hjk eq).elim
