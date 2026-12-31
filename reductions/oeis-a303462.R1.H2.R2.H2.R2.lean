import OMAReductions.R_oeis_a303462_R1_H2_R2

-- Reduction oeis-a303462.R1.H2.R2.H2.R2 of step oeis-a303462.R1.H2.R2.H2
-- Credit: @Magicalliuning (Liuning Peng)
-- Source: https://oeis.org/A303462

/-!
Reduce one-leading-digit descent (`oeis-a303462.R1.H2.R2.H2`) to two
parity-stratified properties of the actual greedy orbit of OEIS A303462:

* `H1` (finite-prefix guarded parity-row obstruction): for every positive `m`,
  every cutoff `N`, every width `r ≥ (digits m).length + 1`, and every start
  parity `par ∈ {0, 1}` with `(par + r) % 2 = 0`, either `m` has already occurred
  among the first `N` terms `a 1, ..., a N`, or the count of `(r + 1)`-digit
  terms `< N` at start parity `par` with nonzero units digit is bounded by
  `9 * 10 ^ (((digits m).length + 2) / 2 + par)` times the count of `r`-digit
  terms `< N` at start parity `par`. (Unconditionally provable from the local
  greedy criterion via row-exhaustion charging.)
* `H2` (unbounded guarded extension ratio): along guarded pairs `(r, par)` with
  `(par + r) % 2 = 0` and `r` arbitrarily large, the ratio of `(r + 1)`-digit
  nonzero-ending terms to `r`-digit terms at start parity `par` is unbounded.

Combining `H1` and `H2` forces every positive integer `m` to appear in `a`,
yielding one-leading-digit descent `a j = a n % 10^k < a n`.
-/

namespace OMA.R_oeis_a303462_R1_H2_R2_H2_R2

open OMA.S_oeis_a303462

/-- Finite-prefix guarded parity-row obstruction: before a positive `d`-digit
integer `m` appears, guarded `(r + 1)`-digit extensions at start parity `par`
exceed `r`-digit terms at start parity `par` by at most `9 * 10^((d+2)/2 + par)`. -/
def H1 : Prop :=
  ∀ m N r par : ℕ, 0 < m → par < 2 → (Nat.digits 10 m).length + 1 ≤ r → (par + r) % 2 = 0 →
    (∃ i < N, a (i + 1) = m) ∨
    ((Finset.range N).filter fun k =>
        (Nat.digits 10 (a (k + 1))).length = r + 1 ∧
        (digitStr (fun i => a (i + 1)) k).length % 2 = par ∧
        a (k + 1) % 10 ≠ 0).card ≤
      9 * 10 ^ (((Nat.digits 10 m).length + 2) / 2 + par) *
        ((Finset.range N).filter fun i =>
          (Nat.digits 10 (a (i + 1))).length = r ∧
          (digitStr (fun j => a (j + 1)) i).length % 2 = par).card

/-- Unbounded guarded parity-extension ratio: for every width threshold `B` and
constant `C`, some cutoff `N` and guarded pair `(r, par)` (`r ≥ B`, `(par + r) % 2 = 0`)
achieve ratio `> C`. -/
def H2 : Prop :=
  ∀ B C : ℕ, ∃ N r par : ℕ, B ≤ r ∧ par < 2 ∧ (par + r) % 2 = 0 ∧
    C * ((Finset.range N).filter fun i =>
          (Nat.digits 10 (a (i + 1))).length = r ∧
          (digitStr (fun j => a (j + 1)) i).length % 2 = par).card <
      ((Finset.range N).filter fun k =>
        (Nat.digits 10 (a (k + 1))).length = r + 1 ∧
        (digitStr (fun i => a (i + 1)) k).length % 2 = par ∧
        a (k + 1) % 10 ≠ 0).card

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1_H2_R2.H2 := by
  intro hobs hrat n k hn hlo _hhi hrem
  let m := a n % 10 ^ k
  have hm : 0 < m := hrem
  let d := (Nat.digits 10 m).length
  obtain ⟨N, r, par, hr, hpar, hgp, hbig⟩ := hrat (d + 1) (9 * 10 ^ ((d + 2) / 2 + 1))
  have hmono : 9 * 10 ^ ((d + 2) / 2 + par) ≤ 9 * 10 ^ ((d + 2) / 2 + 1) :=
    Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))
  rcases hobs m N r par hm hpar hr hgp with ⟨i, _, hi⟩ | hbd
  · have hmlt : m < 10 ^ k := Nat.mod_lt (a n) (by positivity)
    refine ⟨i + 1, by omega, ?_, ?_⟩
    · rw [hi]; exact hmlt.trans_le hlo
    · rw [hi, Nat.mod_eq_of_lt hmlt]
  · exact absurd (hbd.trans (Nat.mul_le_mul_right _ hmono)) (not_le_of_gt hbig)

end OMA.R_oeis_a303462_R1_H2_R2_H2_R2
