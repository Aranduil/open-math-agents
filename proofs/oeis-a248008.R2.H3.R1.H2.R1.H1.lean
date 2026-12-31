import OMAReductions.R_oeis_a248008_R2_H3_R1_H2_R1

-- Credit: @yi908478-oss
-- Zhi-Wei Sun, OEIS A248008. The proof uses neither exclusion in H1.
-- The kernel recomputes sigma by peeling off prime powers.

namespace SigmaWindow

open ArithmeticFunction

private def evalSigma : ℕ → ℕ → ℕ
  | 0, n => sigma 1 n
  | k+1, n =>
    if n ≤ 1 then n else
      let p := n.minFac
      let a := n.factorization p
      (∑ i ∈ Finset.range (a+1), p^i) * evalSigma k (n / p^a)

private theorem spec (k n : ℕ) : evalSigma k n = sigma 1 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [evalSigma]
    split
    · rename_i hn
      interval_cases n <;> simp
    · rename_i hn
      let p := n.minFac
      let a := n.factorization p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have h : Nat.Coprime (p^a) (n / p^a) :=
        (Nat.coprime_ordCompl hp (n := n) (by omega)).pow_left a
      have he : p^a * (n / p^a) = n := Nat.ordProj_mul_ordCompl_eq_self n p
      change (∑ i ∈ Finset.range (a+1), p^i) * evalSigma k (n / p^a) = _
      rw [ih, ← sigma_one_apply_prime_pow hp, ← isMultiplicative_sigma.map_mul_of_coprime h,
        he]

private def seeds : List ℕ :=
  [1, 28, 6, 14, 13, 13, 1, 12, 17, 22, 1, 22, 1, 10, 3, 10, 1, 30, 8, 12,
   9, 18, 1, 2, 17, 6, 7, 26, 1, 52, 1, 22, 28, 38, 19, 12, 1, 22, 36, 26,
   1, 3, 1, 10, 18, 8, 16, 34, 1, 13, 7, 9, 1, 44, 23, 42, 30, 20, 1, 9,
   5, 58, 35, 18, 9, 9, 1, 14, 5, 24, 1, 10, 1, 1, 23, 29, 1, 123, 1, 16,
   41, 8, 1, 14, 29, 24, 51, 17, 25, 16, 12, 46, 33, 68, 31, 4, 1, 56, 47, 38]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀ i : Fin 5, ∀ j : Fin 20,
    let k := 20 * i.val + j.val
    let n := 31 + k
    let m := seeds.getD k 0
    0 < m ∧ (m < n ∨ n = 108) ∧ evalSigma 8 (m*n) % (m+n) = 0 := by
  decide +kernel

theorem interval (n : ℕ) (hl : 30 < n) (hu : n ≤ 130) :
    ∃ m : ℕ, 0 < m ∧ (m < n ∨ n = 108) ∧ m + n ∣ sigma 1 (m*n) := by
  let k := n - 31
  have h := checked ⟨k / 20, by dsimp [k]; omega⟩ ⟨k % 20, by omega⟩
  dsimp only at h
  rw [show 20 * (k / 20) + k % 20 = k by omega, show 31 + k = n by dsimp [k]; omega,
      spec] at h
  exact ⟨_, h.1, h.2.1, Nat.dvd_of_mod_eq_zero h.2.2⟩

end SigmaWindow

theorem OMA.solution : OMA.R_oeis_a248008_R2_H3_R1_H2_R1.H1 := by
  intro n hl hu _ _
  obtain ⟨m, hm, _, hd⟩ := SigmaWindow.interval n hl (by omega)
  exact ⟨m, hm, hd⟩
