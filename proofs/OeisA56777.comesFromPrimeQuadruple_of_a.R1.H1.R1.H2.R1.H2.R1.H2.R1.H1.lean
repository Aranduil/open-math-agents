import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ u : ℕ, 600 < u → u ≤ 1200 → Odd u → 1 < u →     (u + 6).totient = u.totient + 12 →     σ 1 (u + 6) = σ 1 u + 4 →     2 ≤ u.primeFactorsList.length →     2 ≤ (u + 6).primeFactorsList.length →     (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →     1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →     (u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 →     1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →     (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →     False

-- Source: https://lefttosolve.com/r/193694#proofs/oeis-a161460.R2.H3.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou (約数を対に分ける補題を約数和に変更)
-- Source: proofs/oeis-a161460.R2.H3.R1.H2.R1.H1.lean
-- Credit: @vavo (先行する約数の個数の有限検証)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- n ≤ 1206では、約数の対の小さい方は34以下に限られる
private def side (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) : ℕ :=
  (((List.range 35).filter (fun d => d ∣ n ∧ p d)).map f).sum

private theorem side_eq (n : ℕ) (hn : 0 < n) (hi : n ≤ 1206)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ d, p d → d ≤ n / d) (f : ℕ → ℕ) :
    side n p f = ∑ d ∈ n.divisors.filter p, f d := by
  have h : ((List.range 35).filter (fun d => d ∣ n ∧ p d)).Perm
      (n.divisors.filter p).toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (n.divisors.filter p).nodup_toList]
    intro d
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_toList,
      Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd, hd'⟩
      exact ⟨⟨hd, hn.ne'⟩, hd'⟩
    · rintro ⟨⟨hd, _⟩, hd'⟩
      refine ⟨?_, hd, hd'⟩
      have hsq : d * d ≤ n := calc
        d * d ≤ d * (n / d) := Nat.mul_le_mul_left _ (hp d hd')
        _ = n := Nat.mul_div_cancel' hd
      by_contra! hge
      have hlarge : 35 * 35 ≤ d * d := Nat.mul_le_mul hge hge
      omega
  exact (h.map f).sum_eq.trans (Finset.sum_map_toList _ f)

-- d = n / dとなる平方根は前半だけに加える
private def sumDiv (n : ℕ) : ℕ :=
  side n (fun d => d ≤ n / d) (fun d => d) + side n (fun d => d < n / d) (fun d => n / d)

private theorem sumDiv_eq (n : ℕ) (hn : 0 < n) (hi : n ≤ 1206) :
    sumDiv n = σ 1 n := by
  have swap : (∑ d ∈ n.divisors.filter (fun d => d < n / d), n / d) =
      ∑ d ∈ n.divisors.filter (fun d => ¬ d ≤ n / d), d := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Nat.sum_div_divisors n (fun d => if d < n / d then n / d else 0)]
    refine Finset.sum_congr rfl ?_
    intro d hd
    simp only [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne', not_le]
  unfold sumDiv
  rw [side_eq n hn hi (fun d => d ≤ n / d) (fun _ h => h),
    side_eq n hn hi (fun d => d < n / d) (fun _ h => h.le), swap, sigma_one_apply]
  exact Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ n / d) (fun d => d)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem only_candidate : (List.range 300).all (fun i =>
    decide (sumDiv (601 + 2*i + 6) = sumDiv (601 + 2*i) + 4 → 601 + 2*i = 697)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem exclude : (697 + 6 : ℕ).totient ≠ (697 : ℕ).totient + 12 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u lo hi odd _ hφ hs
  obtain ⟨j, hj⟩ := odd
  have h := List.all_eq_true.mp only_candidate (j-300) (List.mem_range.mpr (by omega))
  have hu : 601 + 2*(j-300) = u := by omega
  change decide (sumDiv (601 + 2*(j-300) + 6) = sumDiv (601 + 2*(j-300)) + 4 →
    601 + 2*(j-300) = 697) = true at h
  rw [hu, sumDiv_eq (u+6) (by omega) (by omega), sumDiv_eq u (by omega) (by omega),
    decide_eq_true_eq] at h
  rw [h hs] at hφ
  exact (exclude hφ).elim
