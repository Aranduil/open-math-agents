import OMAStatements.S_oeis_a238475

open OMA.S_oeis_a238475

private lemma eb (l v : ℕ) : collatz^[l] (2 ^ l * v) = v := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply, pow_succ, show 2 ^ l * 2 * v = 2 * (2 ^ l * v) by ring, collatz]; simp [ih]

private lemma pm3 (n : ℕ) : 2 ^ (2 * n) % 3 = 1 := by
  rw [pow_mul]; change (4 ^ n : ℕ) % 3 = 1
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma lr (n k : ℕ) : 3 * Me n k + 1 = (2 ^ (2 * n) : ℤ) * (6 * k - 5) := by
  have hp : (2 ^ (2 * n) : ℤ) % 3 = 1 := by exact_mod_cast pm3 n
  have hd : 3 * ((5 * (2 ^ (2 * n) : ℤ) + 1) / 3) = 5 * 2 ^ (2 * n) + 1 := by omega
  unfold Me; rw [pow_succ]; linear_combination -hd

private lemma it {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : (m : ℤ) = Me n k) :
    Follows n m ∧ (collatz^[2 * n + 1] m : ℤ) = 6 * k - 5 := by
  let v := 6 * k - 5
  have hv : (v : ℤ) = 6 * k - 5 := by unfold v; rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have he : 3 * m + 1 = 2 ^ (2 * n) * v := by
    exact_mod_cast (show (3 * (m : ℤ) + 1 : ℤ) = 2 ^ (2 * n) * v by rw [h, lr, hv])
  have hm : m % 2 = 1 := by
    have : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by conv_lhs => rw [show 2 * n = 2 * n - 1 + 1 by omega, pow_succ, mul_comm]
    rw [this, mul_assoc] at he; omega
  have hf : ∀ j, collatz^[j + 1] m = collatz^[j] (3 * m + 1) := fun j => by
    rw [Function.iterate_succ_apply, collatz, if_neg (by omega)]
  have hend : collatz^[2 * n + 1] m = v := by rw [hf, he, eb]
  refine ⟨⟨hm, fun j hj => ?_, by rw [hend]; dsimp [v]; omega⟩, by rw [hend, hv]⟩
  have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  have hh : 3 * m + 1 = 2 ^ (j - 1) * (2 ^ (2 * n - (j - 1)) * v) := by
    rw [he, ← mul_assoc, ← pow_add, show j - 1 + (2 * n - (j - 1)) = 2 * n by omega]
  rw [show j = j - 1 + 1 by omega, hf, hh, eb,
    show 2 ^ (2 * n - (j - 1)) = 2 * 2 ^ (2 * n - j) by rw [show 2 * n - (j - 1) = 2 * n - j + 1 by omega, pow_succ, mul_comm],
    mul_assoc]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a238475.main := fun n hn => by
  have tf : ∀ m l, m % 2 = 1 → (∀ j ∈ Finset.Icc 1 l, collatz^[j] m % 2 = 0) →
      3 * m + 1 = 2 ^ l * collatz^[l + 1] m := fun m l hm h => by
    induction l with
    | zero => simp [collatz, show m % 2 ≠ 0 by omega]
    | succ l ih =>
      have he := h (l + 1) (Finset.mem_Icc.mpr (by omega))
      have hp := ih fun j hj => h j (Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      rw [Function.iterate_succ_apply', collatz, if_pos he, pow_succ, mul_assoc,
        show 2 * (collatz^[l + 1] m / 2) = collatz^[l + 1] m by omega]
      exact hp
  refine ⟨fun m _ => ⟨fun ⟨hodd, hpre, hend⟩ => ?_, fun ⟨k, hk, h⟩ => (it hn hk h).1⟩,
    fun k hk m hm => (it hn hk hm).2⟩
  let v := collatz^[2 * n + 1] m
  have he : 3 * m + 1 = 2 ^ (2 * n) * v := tf m (2 * n) hodd hpre
  have hmod := congrArg (· % 3) he
  rw [show (3 * m + 1) % 3 = 1 by omega, Nat.mul_mod, pm3, one_mul, Nat.mod_mod] at hmod
  let k := v / 6 + 1
  have hz : 3 * (m : ℤ) + 1 = (2 ^ (2 * n) : ℤ) * (6 * k - 5) := by
    rw [show (6 * (k : ℤ) - 5) = v by dsimp [k]; push_cast; omega]; exact_mod_cast he
  rw [← lr n k] at hz
  exact ⟨k, by omega, by omega⟩
