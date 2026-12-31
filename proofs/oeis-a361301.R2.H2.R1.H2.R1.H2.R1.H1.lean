import OMAReductions.R_oeis_a361301_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a361301.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a361301.R2.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 604 < n → n ≤ 1208 → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧     (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧     (∀ q : ℕ, q.Prime → q ∣ r →       q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧     2 * n + 1 = 2 ^ a * r + p

-- Source: proofs/oeis-a361301.R2.H2.R1.H2.R1.H1.lean (Antigravity, Gemini)
-- 隣接区間の証明を参考に、11組の条件と各奇数の分解を別々に確認する。

private def choices : List (ℕ × ℕ) :=
  [(2, 301), (1, 561), (5, 43), (2, 185), (2, 7), (1, 345),
   (5, 37), (2, 205), (1, 741), (4, 17), (1, 1)]

private theorem checked_pairs : ∀ t ∈ choices,
    1 ≤ t.1 ∧ t.2 % 2 = 1 ∧ Squarefree t.2 ∧
    (2 ≤ t.1 → 1 < t.2 ∧ ∀ q ∈ t.2.primeFactors, 2 ^ t.1 < q) ∧
    (∀ q ∈ t.2.primeFactors,
      q ≤ (∑ d ∈ (2 ^ t.1 * ∏ s ∈ t.2.primeFactors.filter (· < q), s).divisors, d) + 1) := by
  decide +kernel

-- 2417以下の合成数には50未満の素因数がある。
private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 50).all fun d => decide (2 ≤ d → d * d ≤ p → p % d ≠ 0)

private theorem test_sound {p : ℕ} (hle : p ≤ 2417) (h : primeTest p = true) :
    p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hp, htest⟩ := h
  by_contra hnp
  have hd := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  have hs : p.minFac * p.minFac ≤ p := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 50 := by nlinarith
  exact htest p.minFac (List.mem_range.mpr hlt) hd hs (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

set_option maxHeartbeats 4000000 in
private theorem covered : ∀ i : Fin 604,
    (choices.any fun t => primeTest (2 * (605 + i.val) + 1 - 2 ^ t.1 * t.2)) = true := by
  decide +kernel


theorem OMA.solution : OMA.R_oeis_a361301_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hc := covered ⟨n - 605, by omega⟩
  change (choices.any fun t => primeTest (2 * (605 + (n - 605)) + 1 - 2 ^ t.1 * t.2)) = true at hc
  rw [show 605 + (n - 605) = n by omega] at hc
  obtain ⟨⟨a, r⟩, ht, hp⟩ := List.any_eq_true.mp hc
  have hprime : (2 * n + 1 - 2 ^ a * r).Prime := test_sound (by omega) hp
  obtain ⟨ha, ho, hs, hlarge, hsum⟩ := checked_pairs (a, r) ht
  have hmem (q : ℕ) (hq : q.Prime) (hd : q ∣ r) : q ∈ r.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hd, hs.ne_zero⟩
  refine ⟨_, a, r, hprime, ha, Nat.odd_iff.mpr ho, hs, ?_, ?_, ?_⟩
  · intro ha2
    exact ⟨(hlarge ha2).1, fun q hq hd => (hlarge ha2).2 q (hmem q hq hd)⟩
  · exact fun q hq hd => hsum q (hmem q hq hd)
  · have := hprime.pos
    omega
