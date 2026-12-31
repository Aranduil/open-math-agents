import OMAReductions.R_oeis_a064114_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a064114.R2.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: @sueun-dev (301-600 partial sum lemmas)
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/807bce18e8b6dce5ff4c1379007d26ad79ff74c9
-- Credit: @gblacher2 (statement)
-- Source: https://oeis.org/A064114
-- Credit: @yantisj2 (R2)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/118068
-- Credit: Amiram Eldar (conjecture)
-- Credit: previous interval proof (partial sums and quotient bounds)
-- Source: https://lefttosolve.com/r/175911
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/reductions/oeis-a064114.R2.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b613b148c2f29d82ee715f206f7585c78567b852/proofs/oeis-a064114.R2.H1.R1.H2.R1.H1.lean

open OMA.S_oeis_a064114 Finset

private def partialSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSum m k +
      (if m % k = 0 then (if Nat.gcd k (m/k) = 1 then k else 0) else 0)

private lemma partialSum_eq (m k : ℕ) :
    partialSum m k =
      ∑ d ∈ range k, if d ∣ m then (if d.Coprime (m/d) then d else 0) else 0 := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partialSum, ih, sum_range_succ]
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.coprime_iff_gcd_eq_one]

private lemma total (m : ℕ) (hm : 0 < m) : partialSum m (m+1) = usigma m := by
  unfold usigma unitaryDivisors
  rw [← Nat.filter_dvd_eq_divisors hm.ne', sum_filter, sum_filter, partialSum_eq]

-- Four m survive the quotient test. Only 1155 has admissible q.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem screen (j : Fin 6) : ∀ i : Fin 100,
    let m := 601 + 100*j.val + i.val
    let s := partialSum m (m+1)
    let d := 2*m - s
    m % 10 = 0 ∨ d = 0 ∨ (s-1)/d ≤ s/(d+1) ∨
      (m = 658 ∧ s = 1152) ∨ (m = 806 ∧ s = 1344) ∨
      (m = 1166 ∧ s = 1944) ∨ (m = 1155 ∧ s = 2304) := by
  fin_cases j <;> decide +kernel

-- For every odd q from 331 through 383 we give the subset explicitly.
private def choices : List (List ℕ) :=
  [[21, 55, 77, 165],
   [15, 21, 105, 165],
   [3, 21, 105, 165],
   [7, 33, 77, 165],
   [105, 165],
   [21, 55, 77, 105],
   [15, 231],
   [3, 231],
   [7, 33, 77, 105],
   [15, 35, 55, 105],
   [33, 165],
   [21, 165],
   [7, 35, 55, 77],
   [3, 21, 33, 105],
   [5, 33, 35, 77],
   [33, 105],
   [21, 105],
   [11, 15, 33, 55],
   [11, 15, 21, 55],
   [35, 55],
   [1, 77],
   [11, 55],
   [21, 33],
   [7, 35],
   [3, 5, 7, 15],
   [7, 11],
   [1, 5]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ j : Fin 27,
    let s := (choices.getD j.val []).toFinset
    s ⊆ unitaryDivisors 1155 ∧ (∑ d ∈ s, d) + 6*(331 + 2*j.val) = 2304 := by
  decide +kernel

set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_oeis_a064114_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m p a q D e lo hi hm hp ha hqa hpm hten hd hs he hq hlt
  have lower : q ≤ (usigma m - 1) / D :=
    (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have upper : usigma m / (D+1) < q := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < D+1)).mpr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let j : Fin 6 := ⟨(m-601)/100, by omega⟩
  let i : Fin 100 := ⟨(m-601)%100, by omega⟩
  have ht := screen j i
  dsimp only at ht
  rw [show 601 + 100*j.val + i.val = m by dsimp [j,i]; omega,
      total m hm, show 2*m-usigma m = D by omega] at ht
  rcases ht with bad | bad | bad | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · exact (hten (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero bad) q)).elim
  · omega
  · omega
  · have hD : D = 164 := by omega
    rw [hv, hD] at lower upper
    have hex : q = 7 := by omega
    have hdq : p ∣ q := by rw [hqa]; exact dvd_pow_self _ ha.ne'
    exact (hpm (hdq.trans (by rw [hex]; decide))).elim
  · have hD : D = 268 := by omega
    rw [hv, hD] at lower upper
    rw [show q = 5 by omega] at hten
    exact (hten (by decide)).elim
  · have hD : D = 388 := by omega
    rw [hv, hD] at lower upper
    rw [show q = 5 by omega] at hten
    exact (hten (by decide)).elim
  · have hD : D = 6 := by omega
    rw [hv, hD] at lower upper hq
    have oddq : q % 2 = 1 := by omega
    let j : Fin 27 := ⟨(q-331)/2, by omega⟩
    have t := table j
    dsimp only at t
    rw [show 331+2*j.val=q by dsimp [j]; omega] at t
    rw [Nat.mul_comm q 6, Nat.add_comm] at hq
    exact ⟨_, t.1, Nat.add_right_cancel (t.2.trans hq)⟩
