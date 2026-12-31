import OMAReductions.R_oeis_a162657_R3_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
In (300,600] only twelve integers have no prime occurring exactly once.
For each of those twelve we give a multiplier directly, without assuming
anything about collisions in the prime-power extension argument.
-/

namespace DenominatorBand

open ArithmeticFunction

private def rest : List ℕ := [324,343,361,392,400,432,441,484,500,512,529,576]

private def probes : List ℕ := [2,3,1,5,7,4,11,8,13,9,17,19,16,23]

private abbrev single (n q : ℕ) : Prop := q.Prime ∧ q ∣ n ∧ ¬ q ∣ n / q

-- Try both a small factor and its complementary factor.
private theorem classify : ∀ i : Fin 300,
    let n := 301 + i.val
    n ∈ rest ∨ probes.any (fun d => decide (single n d ∨ single n (n/d))) = true := by
  decide +kernel

private def mult (n : ℕ) :=
  if n = 432 then 132 else if n = 441 then 3 else if n = 500 then 4 else 1

private def divisorSum (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), p ^ (i * 1)

private theorem checked : ∀ n ∈ rest,
    let k := mult n
    let s := divisorSum (n*k)
    0 < k ∧ k ∣ s ∧ Nat.Coprime (s/k) n := by
  decide +kernel

theorem construct (n : ℕ) (lo : 300 < n) (hi : n ≤ 600)
    (h : ¬ ∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q) :
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n := by
  have none (q : ℕ) : ¬ single n q := by
    rintro ⟨hp, hd, he⟩
    exact h ⟨n/q, q, hp, he, (Nat.div_mul_cancel hd).symm⟩
  have ht := classify ⟨n - 301, by omega⟩
  dsimp only at ht
  rw [show 301 + (n-301) = n by omega] at ht
  rcases ht with listed | found
  · obtain ⟨hk, hd, hc⟩ := checked n listed
    refine ⟨mult n, divisorSum (n * mult n) / mult n, hk, ?_, hc⟩
    have hn : n * mult n ≠ 0 := (Nat.mul_pos (by omega) hk).ne'
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    exact (Nat.mul_div_cancel' hd).symm
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp found
    exact ((of_decide_eq_true hd).elim (none d) (none (n/d))).elim

end DenominatorBand

theorem OMA.solution : OMA.R_oeis_a162657_R3_H1_R1_H2_R1.H1 := by
  intro n lo hi _ h _
  exact DenominatorBand.construct n lo hi h
