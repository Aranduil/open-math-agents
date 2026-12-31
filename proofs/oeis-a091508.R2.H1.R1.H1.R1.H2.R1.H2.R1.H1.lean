import OMAReductions.R_oeis_a091508_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Search for the first one using the current index and value.
   After that hit, every second term is again one. -/

open OMA.S_oeis_a091508

private def reachesOne : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, j, v =>
    if v = 1 then true
    else
      let g := Nat.gcd (j + 2) v
      reachesOne fuel (j + 1) (if g = 1 then v + (j + 2) else v / g)

private lemma soundHit (n fuel j : ℕ) (h : reachesOne fuel j (b n j) = true) :
    ∃ i, b n i = 1 := by
  induction fuel generalizing j with
  | zero => simp [reachesOne] at h
  | succ f ih =>
    by_cases he : b n j = 1
    · exact ⟨j, he⟩
    rw [reachesOne, if_neg he] at h
    apply ih (j + 1)
    rw [b]
    exact h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private lemma hitInRange (n : ℕ) (lo : 600 < n) (hi : n ≤ 1200) :
    ∃ j, b n j = 1 := by
  have check : (List.range 600).all (fun i => reachesOne 136 0 (i + 601)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check (n - 601) (List.mem_range.mpr (by omega))
  apply soundHit n 136 0
  rw [b]
  simpa only [show n - 601 + 601 = n by omega] using h

private lemma returns (n j : ℕ) (hj : b n j = 1) : b n (j + 2) = 1 := by
  have next : b n (j + 1) = j + 3 := by
    rw [b, hj, if_pos (by rw [Nat.gcd_one_right])]
    omega
  have ne : Nat.gcd (j + 3) (j + 3) ≠ 1 := by
    rw [Nat.gcd_self]
    omega
  rw [b, next, show j + 1 + 2 = j + 3 by omega, if_neg ne, Nat.gcd_self,
      Nat.div_self (by omega)]

theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨j, hj⟩ := hitInRange n lo hi
  refine ⟨1, by decide, ?_⟩
  intro N
  have all (k : ℕ) : b n (j + 2*k) = 1 := by
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact returns n _ ih
  exact ⟨j + 2*N, by omega, all N⟩
