import OMAReductions.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a233654.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a233654.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 1224 < n → n ≤ 2448 → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →     ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →     ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

-- 素数条件で除かれた4通りも約数和の候補に含めて区間全体を検証する。
private def inputs : List ℕ :=
  [1, 2, 4, 9, 648, 2401, 450, 324, 1058, 2209, 578, 529, 8, 1681, 128, 32, 64, 100, 18]

private def totals : List ℕ :=
  [1, 3, 7, 13, 1815, 2801, 1209, 847, 1659, 2257, 921, 553, 15, 1723, 255, 63, 127, 217, 39]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem totals_eq : inputs.map (fun k => ∑ d ∈ k.divisors, d) = totals := by
  decide +kernel

-- 2n は70の平方より小さいので、70!との最大公約数で素数性を判定できる。
private def good (n s : ℕ) : Bool :=
  decide (0 < s ∧ 2 ≤ 2 * n - s ∧ Nat.gcd (2 * n - s) (Nat.factorial 70) = 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range' 1225 1224).all (fun n => totals.any (good n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _ _ _
  have hn : n ∈ List.range' 1225 1224 := by rw [List.mem_range'_1]; omega
  obtain ⟨s, hs, hg⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked n hn)
  unfold good at hg
  obtain ⟨hspos, hp, hc⟩ := of_decide_eq_true hg
  have hprime : (2 * n - s).Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
    intro m hm hub hd
    have hroot : Nat.sqrt (2 * n - s) < 70 := Nat.sqrt_lt.mpr (by omega)
    have hfac : m ∣ Nat.factorial 70 := Nat.dvd_factorial (by omega) (by omega)
    have hone : m = 1 := Nat.eq_one_of_dvd_coprimes (a := 2 * n - s)
      (b := Nat.factorial 70) hc hd hfac
    omega
  rw [← totals_eq] at hs
  obtain ⟨k, hk, hsum⟩ := List.mem_map.mp hs
  have hpos : inputs.all (fun t => decide (0 < t)) = true := by decide
  refine ⟨2 * n - s, hprime, by omega, k,
    of_decide_eq_true (List.all_eq_true.mp hpos k hk), ?_⟩
  rw [hsum]
  omega
