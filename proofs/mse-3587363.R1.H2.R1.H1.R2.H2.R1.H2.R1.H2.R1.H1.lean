import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Credit: @s618392
-- Source: https://math.stackexchange.com/questions/3587363
-- Same idea as the merged proof of the band 300 < p ≤ 600 (by @Rahpaka): on this interval
-- the cube alone suffices, p ^ 3 never divides (p + j)! + p for 0 < j < p.
-- Here the factorials are scanned once per p, keeping only the residue mod p ^ 3.
-- The scan is run for every n from 601 to 1200, prime or not, so no primality test is needed.

namespace OMA.MSE3587363Band

/-- `scan m p k n acc` with `acc = n ! % m` checks `(t ! + p) % m ≠ 0` for `n < t ≤ n + k`, `p < t`. -/
def scan (m p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, acc =>
    (!(decide (p < n + 1)) || (((n + 1) * acc % m + p) % m != 0)) &&
      scan m p k (n + 1) ((n + 1) * acc % m)

theorem scan_sound (m p : ℕ) : ∀ k n, scan m p k n (n.factorial % m) = true →
    ∀ t, n < t → t ≤ n + k → p < t → (t.factorial + p) % m ≠ 0 := by
  intro k
  induction k with
  | zero => intro n _ t h1 h2 _; omega
  | succ k ih =>
    intro n h t h1 h2 h3
    have key : (n + 1) * (n.factorial % m) % m = (n + 1).factorial % m := by
      rw [Nat.factorial_succ, Nat.mul_mod_mod]
    simp only [scan, key, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    by_cases ht : t = n + 1
    · subst ht
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne,
        ne_eq] at h0
      rw [← Nat.mod_add_mod]
      rcases h0 with h0 | h0
      · exact absurd h3 h0
      · exact h0
    · exact ih (n + 1) hrest t (by omega) (by omega) h3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen0 : ∀ i : Fin 50,
    scan ((i.val + 601) ^ 3) (i.val + 601) (2 * (i.val + 601)) 0
      ((0 : ℕ).factorial % (i.val + 601) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen1 : ∀ i : Fin 50,
    scan ((i.val + 651) ^ 3) (i.val + 651) (2 * (i.val + 651)) 0
      ((0 : ℕ).factorial % (i.val + 651) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen2 : ∀ i : Fin 50,
    scan ((i.val + 701) ^ 3) (i.val + 701) (2 * (i.val + 701)) 0
      ((0 : ℕ).factorial % (i.val + 701) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen3 : ∀ i : Fin 50,
    scan ((i.val + 751) ^ 3) (i.val + 751) (2 * (i.val + 751)) 0
      ((0 : ℕ).factorial % (i.val + 751) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen4 : ∀ i : Fin 50,
    scan ((i.val + 801) ^ 3) (i.val + 801) (2 * (i.val + 801)) 0
      ((0 : ℕ).factorial % (i.val + 801) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen5 : ∀ i : Fin 50,
    scan ((i.val + 851) ^ 3) (i.val + 851) (2 * (i.val + 851)) 0
      ((0 : ℕ).factorial % (i.val + 851) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen6 : ∀ i : Fin 50,
    scan ((i.val + 901) ^ 3) (i.val + 901) (2 * (i.val + 901)) 0
      ((0 : ℕ).factorial % (i.val + 901) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen7 : ∀ i : Fin 50,
    scan ((i.val + 951) ^ 3) (i.val + 951) (2 * (i.val + 951)) 0
      ((0 : ℕ).factorial % (i.val + 951) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen8 : ∀ i : Fin 50,
    scan ((i.val + 1001) ^ 3) (i.val + 1001) (2 * (i.val + 1001)) 0
      ((0 : ℕ).factorial % (i.val + 1001) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen9 : ∀ i : Fin 50,
    scan ((i.val + 1051) ^ 3) (i.val + 1051) (2 * (i.val + 1051)) 0
      ((0 : ℕ).factorial % (i.val + 1051) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen10 : ∀ i : Fin 50,
    scan ((i.val + 1101) ^ 3) (i.val + 1101) (2 * (i.val + 1101)) 0
      ((0 : ℕ).factorial % (i.val + 1101) ^ 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem screen11 : ∀ i : Fin 50,
    scan ((i.val + 1151) ^ 3) (i.val + 1151) (2 * (i.val + 1151)) 0
      ((0 : ℕ).factorial % (i.val + 1151) ^ 3) = true := by
  decide +kernel

theorem screen (i : ℕ) (hi : i < 600) :
    scan ((i + 601) ^ 3) (i + 601) (2 * (i + 601)) 0 ((0 : ℕ).factorial % (i + 601) ^ 3) = true := by
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 50 ∧ i = 50 * c + r := ⟨i / 50, i % 50, Nat.mod_lt _ (by decide), (Nat.div_add_mod i 50).symm⟩
  have hc : c < 12 := by omega
  interval_cases c
  · have h := screen0 ⟨r, hr⟩
    rw [show 50 * 0 + r + 601 = r + 601 by omega]
    exact h
  · have h := screen1 ⟨r, hr⟩
    rw [show 50 * 1 + r + 601 = r + 651 by omega]
    exact h
  · have h := screen2 ⟨r, hr⟩
    rw [show 50 * 2 + r + 601 = r + 701 by omega]
    exact h
  · have h := screen3 ⟨r, hr⟩
    rw [show 50 * 3 + r + 601 = r + 751 by omega]
    exact h
  · have h := screen4 ⟨r, hr⟩
    rw [show 50 * 4 + r + 601 = r + 801 by omega]
    exact h
  · have h := screen5 ⟨r, hr⟩
    rw [show 50 * 5 + r + 601 = r + 851 by omega]
    exact h
  · have h := screen6 ⟨r, hr⟩
    rw [show 50 * 6 + r + 601 = r + 901 by omega]
    exact h
  · have h := screen7 ⟨r, hr⟩
    rw [show 50 * 7 + r + 601 = r + 951 by omega]
    exact h
  · have h := screen8 ⟨r, hr⟩
    rw [show 50 * 8 + r + 601 = r + 1001 by omega]
    exact h
  · have h := screen9 ⟨r, hr⟩
    rw [show 50 * 9 + r + 601 = r + 1051 by omega]
    exact h
  · have h := screen10 ⟨r, hr⟩
    rw [show 50 * 10 + r + 601 = r + 1101 by omega]
    exact h
  · have h := screen11 ⟨r, hr⟩
    rw [show 50 * 11 + r + 601 = r + 1151 by omega]
    exact h

end OMA.MSE3587363Band

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p j a q lo hi hp _ hj hjp _ _ hq hd _
  obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, i < 600 ∧ p = i + 601 := ⟨p - 601, by omega, by omega⟩
  have h3 : (i + 601) ^ 3 ∣ (i + 601 + j).factorial + (i + 601) :=
    (pow_dvd_pow (i + 601) (show 3 ≤ q by omega)).trans hd
  exact False.elim (OMA.MSE3587363Band.scan_sound _ _ _ 0 (OMA.MSE3587363Band.screen i hi')
    (i + 601 + j) (by omega) (by omega) (by omega) (Nat.mod_eq_zero_of_dvd h3))
