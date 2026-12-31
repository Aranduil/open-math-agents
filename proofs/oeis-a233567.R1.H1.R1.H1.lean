import OMAReductions.R_oeis_a233567_R1_H1_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && if x < 3025 then
    (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
  else Nat.blt x 9006001 && Nat.beq (x.gcd (Nat.factorial 3000)) 1
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq] at h
  split_ifs at h
  · simp only [List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
    exact Nat.prime_def_le_sqrt.2
      ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega) hn
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x)
      (Nat.dvd_factorial (Nat.minFac_pos x) (by nlinarith : x.minFac ≤ 3000))
    rw [Nat.eq_of_beq_eq_true h.2.2] at hd
    exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.1 hd)


theorem OMA.solution : OMA.R_oeis_a233567_R1_H1_R1.H1 := fun n _ h1 h2 h3 => by
  obtain ⟨⟨p, -, a, b, c⟩, r, -, d, e, f⟩ := (((by decide +kernel : ∀ n ≤ 43, n ≤ 2 ∨ n = 5 ∨
    (∃ p < 24, p < n ∧ pr p = true ∧ pr (p ^ 4 + Nat.totient (n - p) ^ 4) = true) ∧
      ∃ r < 18, pr r = true ∧ r < n ∧
        pr (r ^ 2 + Nat.totient (n - r) ^ 2) = true) n h3).resolve_left (by omega)).resolve_left h2
  exact ⟨⟨p, n - p, by omega, pr_prime _ b, by omega, pr_prime _ c⟩, r, pr_prime _ d, e, pr_prime _ f⟩
