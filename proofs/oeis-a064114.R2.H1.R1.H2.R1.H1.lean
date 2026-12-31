import OMAReductions.R_oeis_a064114_R2_H1_R1_H2_R1
import Mathlib

/- OEIS A064114. Write S for the sum of the unitary divisors of m.
   If S = qD + e with 0 < e < q, then S/(D+1) < q ≤ (S-1)/D
   in natural-number division. In this range that gap is empty
   whenever D = 2m-S is positive and 10 does not divide m. -/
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma gaps : ∀ i : Fin 300,
    let m := i.val + 301
    let s := partialSum m (m+1)
    let d := 2*m - s
    m % 10 = 0 ∨ d = 0 ∨ (s-1)/d ≤ s/(d+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a064114_R2_H1_R1_H2_R1.H1 := by
  intro m p a q D e hlo hhi hm _ _ _ _ hten hd hs he hq hlt
  have h := gaps ⟨m-301, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (show 301 ≤ m by omega), total m hm,
    show 2*m-usigma m = D by omega] at h
  rcases h with bad | bad | gap
  · exact (hten (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero bad) q)).elim
  · omega
  · have lower : q ≤ (usigma m - 1) / D :=
      (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have upper : usigma m / (D+1) < q := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < D+1)).mpr
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
