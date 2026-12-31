import OMAReductions.R_oeis_a079629_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a079629.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a079629.R2.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 4046 < p → p ≤ 8092 → p.Prime → (p + 2).Prime → p % 4 = 3 →     ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

-- Source: https://lefttosolve.com/r/194210#proofs/oeis-a285797.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- The factorial test and the finite enumeration follow @huurou, after @vavo.

-- 8092!と互いに素な合成数の最小の素因数は8093以上になる。
private theorem prime_of_gcd {n : ℕ} (lo : 2 < n) (hi : n < 8093 ^ 2)
    (hc : n.gcd (Nat.factorial 8092) = 1) : n.Prime := by
  by_contra h
  have hm : 8093 ≤ n.minFac :=
    (Nat.coprime_factorial_iff (m := n) (n := 8092) (by omega)).mp hc
  exact hi.not_ge ((Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) h))

private def witness (p : ℕ) : ℕ :=
  if p = 4091 then 16736297 else
  if p = 4127 then 17032157 else
  if p = 4259 then 18139271 else
  if p = 4271 then 18241511 else
  if p = 4547 then 20675507 else
  if p = 4787 then 22915619 else
  if p = 4799 then 23030507 else
  if p = 4931 then 24314831 else
  if p = 4967 then 24671321 else
  if p = 5099 then 25999889 else
  if p = 5231 then 27363599 else
  if p = 5279 then 27867899 else
  if p = 5519 then 30459419 else
  if p = 5639 then 31798451 else
  if p = 5651 then 31934129 else
  if p = 5867 then 34421897 else
  if p = 5879 then 34562789 else
  if p = 6131 then 37589399 else
  if p = 6299 then 39677501 else
  if p = 6359 then 40436969 else
  if p = 6551 then 42915617 else
  if p = 6659 then 44342297 else
  if p = 6779 then 45954947 else
  if p = 6791 then 46118129 else
  if p = 6827 then 46608299 else
  if p = 6947 then 48261047 else
  if p = 6959 then 48427697 else
  if p = 7127 then 50795027 else
  if p = 7211 then 51999089 else
  if p = 7307 then 53392301 else
  if p = 7331 then 53743979 else
  if p = 7487 then 56055191 else
  if p = 7547 then 56957237 else
  if p = 7559 then 57138689 else
  if p = 8087 then 65400551 else
  0

-- 入力の2数がともに90!と互いに素ならば、表から得た2数について上下限と素数判定を確認する。
private def good (p : ℕ) : Prop :=
  let r := witness p
  p.gcd (Nat.factorial 90) = 1 → (p + 2).gcd (Nat.factorial 90) = 1 →
    (2 < r ∧ r < 8093 ^ 2 ∧ r.gcd (Nat.factorial 8092) = 1) ∧
    (2 < r + 2 ∧ r + 2 < 8093 ^ 2 ∧ (r + 2).gcd (Nat.factorial 8092) = 1) ∧
    p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ i : Fin 1012, good (4047 + 4 * i.val) := by
  unfold good
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a079629_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp hq hm
  let i : Fin 1012 := ⟨(p - 4047) / 4, by omega⟩
  have eq : 4047 + 4 * i.val = p := by dsimp [i]; omega
  have h := table i
  rw [eq] at h
  unfold good at h
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, l, u⟩ :=
    h (hp.coprime_factorial_of_lt (n := 90) (by omega))
      (hq.coprime_factorial_of_lt (n := 90) (by omega))
  exact ⟨witness p, prime_of_gcd a b c, prime_of_gcd d e f, l, u⟩
