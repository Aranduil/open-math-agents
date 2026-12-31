import OMAReductions.R_oeis_a291615_R1_H1_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A291615 (Zhi-Wei Sun)
-- We give explicit witnesses for the primes in (300, 600] congruent to 1 modulo 4.

namespace Sun291615
open OMA.S_oeis_a291615

/-- Each row gives the witness q and the q-th prime. -/
private def row (p : ℕ) : ℕ × ℕ :=
  match p with
  | 313 => (41, 179)
  | 337 => (71, 353)
  | 409 => (107, 587)
  | 457 => (13, 41)
  | 397 | 433 | 577 => (7, 17)
  | 353 | 401 | 449 | 521 | 569 | 593 => (3, 5)
  | _ => (2, 3)

/-- Test order p−1 by ruling out its maximal proper divisors. -/
private def test (q p : ℕ) : Bool :=
  decide (1 < p) && decide (q ^ (p - 1) % p = 1 % p) &&
    (List.range p).all (fun d =>
      decide (d ∣ p - 1 → d.Prime → q ^ ((p - 1) / d) % p ≠ 1 % p))

private theorem test_sound {q p : ℕ} (ht : test q p = true) : IsPrimitiveRootMod q p := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  have pow_iff (e : ℕ) : (q : ZMod p) ^ e = 1 ↔ q ^ e % p = 1 % p := by
    simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (q ^ e) 1 p
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt ht.1.1
  refine orderOf_eq_of_pow_and_pow_div_prime hpos ((pow_iff _).mpr ht.1.2) ?_
  intro d hd hdvd h
  have hle := Nat.le_of_dvd hpos hdvd
  exact ht.2 d (by omega) hdvd hd ((pow_iff _).mp h)

/-- The check covers all p up to 600. Only the indicated rows require witnesses. -/
private def checkRow (p : ℕ) : Bool :=
  let (q, r) := row p
  decide (300 < p → p % 4 = 1 → p.Prime →
    q.Prime ∧ q < p ∧ r.Prime ∧ Nat.count Nat.Prime r = q - 1 ∧
    test q p = true ∧ test q r = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
private theorem table : (List.range 601).all checkRow = true := by
  decide +kernel

theorem finite_case (p : ℕ) (lo : 300 < p) (hi : p ≤ 600)
    (hp : p.Prime) (h4 : p % 4 = 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod q (nthPrime q) := by
  have h := List.all_eq_true.mp table p (List.mem_range.mpr (by omega))
  unfold checkRow at h
  cases hr : row p with
  | mk q r =>
    rw [hr] at h
    obtain ⟨hq, hlt, hrp, hc, hqp, hqr⟩ := of_decide_eq_true h lo h4 hp
    refine ⟨q, hq, hlt, test_sound hqp, ?_⟩
    rw [nthPrime, ← hc, Nat.nth_count hrp]
    exact test_sound hqr

end Sun291615

theorem OMA.solution : OMA.R_oeis_a291615_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi hp _ h4 _
  exact Sun291615.finite_case p lo hi hp h4
