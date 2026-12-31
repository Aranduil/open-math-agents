import OMAReductions.R_oeis_a161460_R2_H3_R1_H2_R1_H2_R1

-- Step oeis-a161460.R2.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a161460.R2.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 600 < k → k ≤ 1200 → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →     ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧       (Nat.divisors m).card = (Nat.divisors k).card
-- Source: proofs/oeis-a161460.R2.H3.R1.H2.R1.H1.lean
-- Credit: @vavo (divisor count and finite verification for the preceding interval)

-- 約数を d と n / d の組にすると、組の小さい方は34以下である
private def side (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  ((List.range 35).filter (fun d => d ∣ n ∧ p d)).length

private theorem side_eq (n : ℕ) (hn : 0 < n) (hi : n ≤ 1200)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ d, p d → d ≤ n / d) :
    side n p = (n.divisors.filter p).card := by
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
  simpa only [side, Finset.length_toList] using h.length_eq

-- 等しい組は1回、異なる組は2回数える
private def tau (n : ℕ) : ℕ :=
  side n (fun d => d ≤ n / d) + side n (fun d => d < n / d)

private theorem count_eq (n : ℕ) (hn : 0 < n) (hi : n ≤ 1200) :
    tau n = n.divisors.card := by
  have swap : (n.divisors.filter (fun d => d < n / d)).card =
      (n.divisors.filter (fun d => ¬ d ≤ n / d)).card := by
    rw [Finset.card_filter, Finset.card_filter,
      ← Nat.sum_div_divisors n (fun d => if d < n / d then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl ?_
    intro d hd
    simp only [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne', not_le]
  unfold tau
  rw [side_eq n hn hi (fun d => d ≤ n / d) (fun _ h => h),
    side_eq n hn hi (fun d => d < n / d) (fun _ h => h.le), swap]
  exact Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d ≤ n / d)

-- 約数が30個のときは、1008と1200のうち元の数と異なる方を使う
private def witness (k : ℕ) : ℕ :=
  match tau k with
  | 10 => 112
  | 12 => 60
  | 16 => 210
  | 18 => 180
  | 20 => 240
  | 24 => 420
  | _ => if k = 1008 then 1200 else 1008

-- Source: https://lefttosolve.com/r/193131#proofs/mo-441440.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou
private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 35).all fun d => decide (2 ≤ d → d < n → ¬d ∣ n)

private theorem trialPrime_iff (n : ℕ) (hn : n ≤ 1202) :
    trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h, test⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
    intro d hd hds
    have hs : Nat.sqrt n < 35 := Nat.sqrt_lt.mpr (by omega)
    exact test d (lt_of_le_of_lt hds hs) hd (lt_of_le_of_lt hds (Nat.sqrt_lt_self h))
  · intro hp
    obtain ⟨h, test⟩ := Nat.prime_def_lt'.mp hp
    exact ⟨h, fun d _ => test d⟩

-- 676 = 26² の場合を除けば、平方根を計算せずに判定できる
private def valid (k : ℕ) : Bool :=
  decide (trialPrime (k+1) = true → 8 < tau k → k ≠ 676 →
    0 < witness k ∧ witness k ≤ 1200 ∧ witness k ≠ k ∧
    trialPrime (witness k + 1) = true ∧ tau (witness k) = tau k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem cert : (List.range 600).all (fun i => valid (601+i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a161460_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi ns hp many
  have h := List.all_eq_true.mp cert (k-601) (List.mem_range.mpr (by omega))
  change valid (601 + (k-601)) = true at h
  rw [show 601 + (k-601) = k by omega, valid, decide_eq_true_eq] at h
  rw [← count_eq k (by omega) hi] at many ⊢
  obtain ⟨pos, bound, ne, prime, same⟩ :=
    h ((trialPrime_iff (k+1) (by omega)).mpr hp) many (fun he => ns ⟨26, he⟩)
  exact ⟨_, pos, ne, (trialPrime_iff (witness k + 1) (by omega)).mp prime, (count_eq _ pos bound).symm.trans same⟩
