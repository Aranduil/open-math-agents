import OMAStatements.S_oeis_a135920

open OMA.S_oeis_a135920 Finset

private def T (n k : ℕ) := S (n + 1) (k + 1)
private def W (n : ℕ) (f : ℕ → ℕ) := ∑ m ∈ range (n + 1), T n m * f m

private lemma t_out (n k : ℕ) (h : n < k) : T n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [T, S]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := ih k (by omega); have := ih (k + 1) (by omega)
    simp_all [T, S]

private lemma step (n : ℕ) (f : ℕ → ℕ) :
    W (n + 1) f = W n fun m => (m + 1) ^ 2 * f m + f (m + 1) := by
  unfold W
  rw [sum_range_succ' (fun m => T (n + 1) m * f m)]
  have r (m : ℕ) : (m + 2) ^ 2 * T n (m + 1) * f (m + 1) = T n (m + 1) * ((m + 2) ^ 2 * f (m + 1)) := by ring
  simp only [show T (n + 1) 0 = T n 0 by simp [T, S],
    show ∀ k, T (n + 1) (k + 1) = T n k + (k + 2) ^ 2 * T n (k + 1) by intro; simp [T, S],
    add_mul, mul_add, r, sum_add_distrib]
  rw [sum_range_succ (fun m => T n (m + 1) * ((m + 2) ^ 2 * f (m + 1))) n,
    sum_range_succ' (fun m => T n m * ((m + 1) ^ 2 * f m)) n, t_out n (n + 1) (by omega)]
  simp [add_comm, add_left_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a135920.main := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hA : ∀ n k, W n (A369527 k) = A369527 (n + k) 0 := by
    intro n; induction n with
    | zero => intro k; simp [W, T, S]
    | succ n ih => intro k; rw [step]; simpa [A369527, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (k + 1)
  have hB : ∀ n k, A369595 n k = W n fun m => (m + 1) ^ k := by
    intro n; induction n with
    | zero => intro k; simp [A369595, W, T, S]
    | succ n ih =>
      intro k; rw [A369595, ih (k + 2), step]; simp_rw [ih, W, mul_sum]; rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      have b : (m + 2) ^ k = ∑ j ∈ range (k + 1), k.choose j * (m + 1) ^ j := by
        rw [show m + 2 = (m + 1) + 1 by omega, add_pow]; simp [mul_comm]
      rw [b, mul_add, mul_sum]
      exact congrArg₂ _ (by rw [pow_add]; ring) (sum_congr rfl fun _ _ => by ring)
  have ha : a (n + 1) = W n fun _ => 1 := by rw [a, W, sum_range_succ']; simp [S, T]
  exact ⟨ha.trans (by simpa [A369527] using hA n 0), ha.trans (by simpa using (hB n 0).symm)⟩
