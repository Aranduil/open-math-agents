import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a005809.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a005809.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ n : ℕ, 402 < n → n ≤ 804 → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →     (∀ p : ℕ, p.Prime → p ∣ n →       ((Ico 1 (Nat.log p (3*n) + 1)).filter (fun i =>         p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →     (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e+1) →       Nat.choose (3*r) r ≡ 3 [MOD p^3]) →     (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, 2 ≤ r → n = r * p ^ (e+1) →       p^3 ≤ Nat.choose (3*r) r - 3) →     (¬ ∃ a p e : ℕ, p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)) →     ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

open Finset

private theorem carry_contradiction {n p i : ℕ}
    (hzero : ∀ q : ℕ, q.Prime → q ∣ n →
      ((Ico 1 (Nat.log q (3*n) + 1)).filter (fun j =>
        q ^ j ≤ n % q ^ j + (2*n) % q ^ j)).card = 0)
    (hp : p.Prime) (hd : p ∣ n) (hi : 1 ≤ i) (hb : p ^ i ≤ 3*n)
    (hc : p ^ i ≤ n % p ^ i + (2*n) % p ^ i) : False := by
  have hlog := Nat.le_log_of_pow_le hp.one_lt hb
  have hi' : i ∈ Ico 1 (Nat.log p (3*n) + 1) :=
    mem_Ico.mpr ⟨hi, Nat.lt_succ_of_le hlog⟩
  apply (Nat.ne_of_gt _) (hzero p hp hd)
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi', hc⟩⟩

-- Each pair specifies a base and exponent for a possible carry.
private def carryTests : List (ℕ × ℕ) :=
  [(2,10), (2,8), (2,6), (2,4), (5,4), (7,2), (7,3), (13,2), (5,3), (31,2)]

-- Each triple specifies a, p, e for the excluded form 2^a * p^(e+1).
private def factorTests : List (ℕ × ℕ × ℕ) :=
  [(1,257,0), (5,17,0), (2,137,0), (1,277,0), (1,17,1), (3,73,0),
   (1,293,0), (4,37,0), (2,149,0), (7,5,0), (4,41,0), (1,337,0), (2,13,1)]

private def testCarry (n : ℕ) (w : ℕ × ℕ) : Bool :=
  let p := w.1
  let i := w.2
  decide (p.Prime ∧ p ∣ n ∧ 1 ≤ i ∧ p ^ i ≤ 3*n ∧
    p ^ i ≤ n % p ^ i + (2*n) % p ^ i)

private def testFactor (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let a := w.1
  let p := w.2.1
  let e := w.2.2
  decide (p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1))

private def excluded (n : ℕ) : Bool :=
  decide (3 ∣ n ∨ n = 2^9) ||
    (carryTests.any (testCarry n) || factorTests.any (testFactor n))

private theorem coverage :
    (List.range 201).all (fun k => excluded (404 + 2*k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven hthree htwo hzero _ _ hform
  have hn : excluded n = true := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 201 ∧ n = 404 + 2*k :=
      ⟨n / 2 - 202, by omega, by omega⟩
    exact List.all_eq_true.mp coverage k (List.mem_range.mpr hk)
  simp only [excluded, Bool.or_eq_true, List.any_eq_true, testCarry, testFactor,
    decide_eq_true_eq] at hn
  exfalso
  rcases hn with (h | h) | ⟨w, _, hp, hd, hi, hb, hc⟩ | ⟨w, _, hf⟩
  · exact hthree h
  · exact htwo ⟨9, h⟩
  · exact carry_contradiction hzero hp hd hi hb hc
  · exact hform ⟨w.1, w.2.1, w.2.2, hf⟩
