import OMAReductions.R_mse_3587363_R3_H2_R1_H2_R1

/-!
We check a two-sided interval around each factorial. For large exponents,
a shift of size at most n must itself be a prime above n/2. This follows
from counting multiples of its least prime factor in the factorial.
For small exponents it suffices to bracket the interval by consecutive
powers for each possible prime divisor of the exponent.
-/

private def everyIndex (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f i && everyIndex f i

-- Integer Newton iteration supplies a candidate only. Both endpoint
-- inequalities are checked, so no convergence assumption is needed.
private def approxRoot (N d : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (N.log2 / d + 1)
  | j + 1 =>
    let x := approxRoot N d j
    min x (((d - 1) * x + N / x ^ (d - 1)) / d)

private def gap (N n d : ℕ) : Bool :=
  let x := approxRoot N d 24
  decide (x ^ d + n < N) && decide (N + n < (x + 1) ^ d)

private def clear (N k : ℕ) : Bool :=
  let m := k ^ 10
  let r := N % m
  (r != k) && (r + k != m)

private def passes (n : ℕ) : Bool :=
  let N := n.factorial
  gap N n 2 && gap N n 3 && gap N n 5 && gap N n 7 &&
    everyIndex (fun j => clear N (n / 2 + 1 + j)) (n - n / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem verified : ∀ i : Fin 300, passes (301 + i.val) = true := by
  decide +kernel

private theorem many_multiples {p : ℕ} (hp : 0 < p) (e : ℕ) :
    p ^ e ∣ (e * p).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hn : (e + 1) * p ≠ 0 := by positivity
    have hl : e * p ≤ (e + 1) * p - 1 := by rw [Nat.succ_mul]; omega
    rw [pow_succ', ← Nat.mul_factorial_pred hn]
    exact mul_dvd_mul (dvd_mul_left p (e + 1)) (ih.trans (Nat.factorial_dvd_factorial hl))

/-- In either direction, a large exponent forces a prime shift in the top half.
The index n and the threshold e are arbitrary. -/
private theorem large_shift {n k a b e : ℕ} (hk : 1 < k) (hkn : k ≤ n)
    (hen : e ^ 2 ≤ n) (hke : k < 2 ^ e) (hb : 2 ≤ b) (heb : e ≤ b)
    (heq : n.factorial + k = a ^ b ∨ a ^ b + k = n.factorial) :
    k.Prime ∧ n < 2 * k ∧ k ^ e ∣ a ^ b := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hpf := Nat.dvd_factorial hp.pos ((Nat.le_of_dvd (by omega) hpk).trans hkn)
  have hpa : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n := b)
    rcases heq with h | h
    · rw [← h]
      exact Nat.dvd_add hpf hpk
    · exact (Nat.dvd_add_left hpk).mp (h.symm ▸ hpf)
  have obstruct (t : ℕ) (ht : t ≤ b) (hs : t * p ≤ n) : p ^ t ≤ k := by
    have hf := (many_multiples hp.pos t).trans (Nat.factorial_dvd_factorial hs)
    have ha := pow_dvd_pow_of_dvd_of_le hpa ht
    apply Nat.le_of_dvd (by omega)
    rcases heq with h | h
    · exact (Nat.dvd_add_right hf).mp (h.symm ▸ ha)
    · exact (Nat.dvd_add_right ha).mp (h.symm ▸ hf)
  have htop : n < 2 * p := by
    by_contra! h
    have hl := (obstruct 2 hb h).trans hkn
    have hprod : e * p ≤ n := by
      rcases le_total e p with he | he
      · exact (Nat.mul_le_mul_right p he).trans (by simpa only [sq] using hl)
      · exact (Nat.mul_le_mul_left e he).trans (by simpa only [sq] using hen)
    exact hke.not_ge ((Nat.pow_le_pow_left hp.two_le e).trans (obstruct e heb hprod))
  have he : k = p := by
    obtain ⟨q, hq⟩ := hpk
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · simp [hq0] at hq; omega
      by_contra hn
      have := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
      omega
    simpa [hq1] using hq
  rw [he]
  exact ⟨hp, htop, pow_dvd_pow_of_dvd_of_le hpa heb⟩

private theorem everyIndex_spec {f : ℕ → Bool} {r j : ℕ}
    (h : everyIndex f r = true) (hj : j < r) : f j = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [everyIndex, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e | e
    · exact e.symm ▸ h.1
    · exact ih h.2 e

private theorem gap_spec {N n d a b k : ℕ} (h : gap N n d = true) (hd : d ∣ b)
    (hk : k ≤ n) (heq : N + k = a ^ b ∨ a ^ b + k = N) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, rfl⟩ := hd
  rw [Nat.mul_comm d u, Nat.pow_mul] at heq
  rcases le_or_gt (a ^ u) (approxRoot N d 24) with le | gt
  · have := Nat.pow_le_pow_left le d
    omega
  · have : (approxRoot N d 24 + 1) ^ d ≤ (a ^ u) ^ d := Nat.pow_le_pow_left gt d
    omega

private theorem clear_spec {N k z : ℕ} (hk : 1 < k) (h : clear N k = true)
    (hz : k ^ 10 ∣ z) (heq : N + k = z ∨ z + k = N) : False := by
  have hkm : k < k ^ 10 := by
    calc
      k = k ^ 1 := (pow_one k).symm
      _ < k ^ 10 := pow_lt_pow_right₀ hk (by decide)
  have hm := Nat.mod_lt N (show 0 < k ^ 10 by omega)
  have hzero := Nat.mod_eq_zero_of_dvd hz
  simp only [clear, Bool.and_eq_true, bne_iff_ne] at h
  rcases heq with e | e
  · rw [← e, Nat.add_mod, Nat.mod_eq_of_lt hkm] at hzero
    have lo : k ^ 10 ≤ N % k ^ 10 + k := by
      by_contra! lt
      rw [Nat.mod_eq_of_lt lt] at hzero
      exact (lt_of_lt_of_le (show 0 < k by omega) (Nat.le_add_left k _)).ne' hzero
    have he := Nat.mod_eq_sub_mod lo
    rw [he, Nat.mod_eq_of_lt (by omega)] at hzero
    omega
  · rw [← e, Nat.add_mod, hzero, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hkm] at h
    exact h.1 rfl

private theorem separation {n k a b : ℕ} (hn : 300 < n) (hn' : n ≤ 600)
    (hk : 1 < k) (hkn : k ≤ n) (hb : 2 ≤ b)
    (heq : n.factorial + k = a ^ b ∨ a ^ b + k = n.factorial) : False := by
  have v := verified ⟨n - 301, by omega⟩
  change passes (301 + (n - 301)) = true at v
  rw [show 301 + (n - 301) = n by omega] at v
  simp only [passes, Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, hall⟩ := v
  by_cases h : 10 ≤ b
  · obtain ⟨_, high, div⟩ := large_shift hk hkn (by norm_num; omega)
      (by norm_num; omega) hb h heq
    have htest := everyIndex_spec hall (j := k - (n / 2 + 1)) (by omega)
    rw [show n / 2 + 1 + (k - (n / 2 + 1)) = k by omega] at htest
    exact clear_spec hk htest div heq
  · have he : 2 ∣ b ∨ 3 ∣ b ∨ 5 ∣ b ∨ 7 ∣ b := by
      have : b ≤ 9 := by omega
      interval_cases b <;> decide
    rcases he with h | h | h | h
    · exact gap_spec h2 h hkn heq
    · exact gap_spec h3 h hkn heq
    · exact gap_spec h5 h hkn heq
    · exact gap_spec h7 h hkn heq

theorem OMA.solution : OMA.R_mse_3587363_R3_H2_R1_H2_R1.H1 := by
  intro n k a b hn hn' hk hb eq _
  by_contra! lt
  exact separation hn hn' (by omega : 1 < k) lt.le hb (Or.inl eq)
