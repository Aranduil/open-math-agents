import OMAReductions.R_oeis_a375345_R3_H2_R1_H2_R1_H2_R1

/-!
At time i, add the remaining clock k - i to the current entry. This
total increases by gcd(total, clock) - 1. Once the clock is below the
least prime factor of the total, every remaining increment is zero.

For the starts in this interval, the total is already prime at time 117.
The certificate checks just that prefix and never evaluates the long tail.
-/

private def total (k z : ℕ) : ℕ → ℕ
  | 0 => z + k
  | i + 1 =>
    let t := total k z i
    t + Nat.gcd t (k - i) - 1

private theorem total_eq (k z i : ℕ) (hi : i ≤ k) :
    total k z i =
      (List.range i).foldl (fun x j => x + Nat.gcd x (k - j)) z + (k - i) := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    rw [total, ih (by omega), List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.gcd_add_self_left]
    omega

private theorem stable (k z i : ℕ) (hi : i ≤ k)
    (h : k - i < (total k z i).minFac) :
    (List.range k).foldl (fun x j => x + Nat.gcd x (k - j)) z = total k z i := by
  have fixed (j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : total k z j = total k z i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      have hg : Nat.gcd (total k z i) (k - j) = 1 :=
        Nat.gcd_eq_one_of_lt_minFac (by omega) (by omega)
      rw [total, ih (by omega)]
      simp only [hg, Nat.add_sub_cancel]
  simpa only [total_eq k z k (le_refl k), Nat.sub_self, Nat.add_zero] using fixed k hi le_rfl

private theorem prime_of_sieve {t b : ℕ} (lo : 1 < t) (hi : t < (b + 1) ^ 2)
    (cop : Nat.gcd t b.factorial = 1) : t.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm hmt hd
  have hmb : m ≤ b := by
    by_contra! h
    have hsq := Nat.mul_le_mul (show b + 1 ≤ m by omega) (show b + 1 ≤ m by omega)
    have hsm := Nat.mul_le_mul hmt hmt
    have hs := Nat.sqrt_le t
    rw [sq] at hi
    omega
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hmb)
  rw [cop, Nat.dvd_one] at hdiv
  omega

private def passes (k : ℕ) : Bool :=
  let t := total k (2 * k + (1 + k % 2)) 117
  decide (k - 117 < t) && decide (1 < t) && decide (t < (62 + 1)^2) &&
    (Nat.gcd t (Nat.factorial 62) == 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ j : Fin 600, passes (601 + j.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375345_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro k c hlo hhi _ hc hodd
  have he : c = 1 + k % 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  subst c
  have h := checked ⟨k - 601, by omega⟩
  change passes (601 + (k - 601)) = true at h
  rw [show 601 + (k - 601) = k by omega] at h
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hclock, lo⟩, hi⟩, cop⟩ := h
  have hp := prime_of_sieve lo hi cop
  rw [stable k _ 117 (by omega) (by rw [hp.minFac_eq]; exact hclock)]
  exact hp
