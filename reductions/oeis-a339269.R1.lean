import OMAStatements.S_oeis_a339269
import Mathlib

/-!
# Reduction oeis-a339269.R1

Split at `n = 12`. `H1` is the claim for `3 ≤ n ≤ 12` and is proved below as `H1_holds`: for each
such `n` a table gives `n` consecutive primes (trial division in the kernel, with a small divisor
for every number in each gap) and a list of primes whose product is their sum and whose length is
`n`. With `i = count p₀`, the run is `nth (i + j)` by `Nat.nth_count`, and the factor list is a
permutation of `primeFactorsList` by `Nat.primeFactorsList_unique`. `H2` is the open claim for
`n > 12`.
-/

namespace OMA.R_oeis_a339269_R1

/-- The claim for `3 ≤ n ≤ 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 12 → ∃ i : ℕ,
      (∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i + j)).primeFactorsList.length = n

/-- The claim for `n > 12`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ∃ i : ℕ,
      (∑ j ∈ Finset.range n, Nat.nth Nat.Prime (i + j)).primeFactorsList.length = n

/-- A bounded trial-division certificate gives primality. -/
theorem pt {x : ℕ} (h : (decide (x < 408321) && decide (2 ≤ x) && (List.range 639).all fun d => decide (d ≤ 1) || decide (x < d * d) || decide (x % d ≠ 0)) = true) : Nat.Prime x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨hx, h2⟩, h⟩ := h
  by_contra hp
  have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hlt : x.minFac < 639 := by nlinarith
  rcases h x.minFac hlt with (e | e) | e
  · omega
  · nlinarith
  · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

/-- A proper divisor rules out primality. -/
theorem npt {k : ℕ} (h : ((List.range 639).any fun d => decide (2 ≤ d) && decide (d < k) && decide (k % d = 0)) = true) : ¬ k.Prime := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, -, ⟨h2, hlt⟩, hd⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

/-- No primes strictly between consecutive primes `p < q`. -/
theorem count_gap {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (h : ∀ m < q - p - 1, ¬ (p + 1 + m).Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have key : ∀ m, p + 1 + m ≤ q → Nat.count Nat.Prime (p + 1 + m) = Nat.count Nat.Prime p + 1 := by
    intro m
    induction m with
    | zero => intro _; simp [Nat.count_succ, hp]
    | succ m ih =>
      intro hm
      rw [show p + 1 + (m + 1) = p + 1 + m + 1 by omega, Nat.count_succ, ih (by omega),
        if_neg (h m (by omega))]
  have := key (q - p - 1) (by omega)
  rwa [show p + 1 + (q - p - 1) = q by omega] at this

/-- A certified run of consecutive primes is a run of `Nat.nth Nat.Prime`. -/
theorem chain (L : List ℕ) (n : ℕ) (hp : ∀ j < n, (L.getD j 0).Prime)
    (hg : ∀ j < n - 1, L.getD j 0 < L.getD (j + 1) 0 ∧
      ∀ m < L.getD (j + 1) 0 - L.getD j 0 - 1, ¬ (L.getD j 0 + 1 + m).Prime) :
    ∀ j < n, Nat.nth Nat.Prime (Nat.count Nat.Prime (L.getD 0 0) + j) = L.getD j 0 := by
  have hc : ∀ j < n, Nat.count Nat.Prime (L.getD j 0) = Nat.count Nat.Prime (L.getD 0 0) + j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      obtain ⟨hlt, hno⟩ := hg j (by omega)
      rw [count_gap (hp j (by omega)) hlt hno, ih (by omega)]
      ring
  intro j hj
  rw [← hc j hj]
  exact Nat.nth_count (hp j hj)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000000 in
/-- Runs and factor lists for `3 ≤ n ≤ 12`. -/
theorem table : ∀ n : ℕ, n < 13 → 2 < n → ∃ L F : List ℕ, ((∀ j < n, (decide (L.getD (j) 0 < 408321) && decide (2 ≤ L.getD (j) 0) && (List.range 639).all fun d => decide (d ≤ 1) || decide (L.getD (j) 0 < d * d) || decide (L.getD (j) 0 % d ≠ 0)) = true) ∧
      (∀ j < n - 1, L.getD (j) 0 < L.getD (j + 1) 0 ∧ ∀ m < L.getD (j + 1) 0 - L.getD (j) 0 - 1,
        ((List.range 639).any fun d => decide (2 ≤ d) && decide (d < (L.getD (j) 0 + 1 + m)) && decide ((L.getD (j) 0 + 1 + m) % d = 0)) = true) ∧
      ∑ j ∈ Finset.range n, L.getD (j) 0 = F.prod ∧ (∀ x ∈ F, (decide (x < 408321) && decide (2 ≤ x) && (List.range 639).all fun d => decide (d ≤ 1) || decide (x < d * d) || decide (x % d ≠ 0)) = true) ∧ F.length = n) := by
  intro n hn h
  exact ⟨_, _, (by decide +kernel : ∀ n : ℕ, n < 13 → 2 < n →
    (fun (L F : List ℕ) => ((∀ j < n, (decide (L.getD (j) 0 < 408321) && decide (2 ≤ L.getD (j) 0) && (List.range 639).all fun d => decide (d ≤ 1) || decide (L.getD (j) 0 < d * d) || decide (L.getD (j) 0 % d ≠ 0)) = true) ∧
      (∀ j < n - 1, L.getD (j) 0 < L.getD (j + 1) 0 ∧ ∀ m < L.getD (j + 1) 0 - L.getD (j) 0 - 1,
        ((List.range 639).any fun d => decide (2 ≤ d) && decide (d < (L.getD (j) 0 + 1 + m)) && decide ((L.getD (j) 0 + 1 + m) % d = 0)) = true) ∧
      ∑ j ∈ Finset.range n, L.getD (j) 0 = F.prod ∧ (∀ x ∈ F, (decide (x < 408321) && decide (2 ≤ x) && (List.range 639).all fun d => decide (d ≤ 1) || decide (x < d * d) || decide (x % d ≠ 0)) = true) ∧ F.length = n))
      (([[137,139,149],[5,7,11,13],[41,43,47,53,59],[109,113,127,131,137,139],[4253,4259,4261,4271,4273,4283,4289],[569,571,577,587,593,599,601,607],[23057,23059,23063,23071,23081,23087,23099,23117,23131],[821,823,827,829,839,853,857,859,863,877],[405863,405869,405871,405893,405901,405917,405947,405949,405959,405967,405989],[9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133]] : List (List ℕ)).getD (n - 3) [])
      (([[5,5,17],[2,2,3,3],[3,3,3,3,3],[2,2,3,3,3,7],[3,3,3,3,3,3,41],[2,2,2,2,2,3,7,7],[3,3,3,3,3,3,3,5,19],[2,2,2,2,2,2,2,2,3,11],[3,3,3,3,3,3,5,5,5,7,7],[2,2,2,2,2,2,3,3,3,3,3,7]] : List (List ℕ)).getD (n - 3) [])) n hn h⟩

set_option maxRecDepth 100000 in
theorem H1_holds : H1 := by
  intro n hn hN
  obtain ⟨L, F, hp, hg, hsum, hF, hlen⟩ := table n (by omega) hn
  have hch := chain L n (fun j hj => pt (hp j hj))
    (fun j hj => ⟨(hg j hj).1, fun m hm => npt ((hg j hj).2 m hm)⟩)
  refine ⟨Nat.count Nat.Prime (L.getD 0 0), ?_⟩
  rw [Finset.sum_congr rfl (fun j hj => hch j (Finset.mem_range.mp hj)), hsum,
    ← (Nat.primeFactorsList_unique rfl (fun x hx => pt (hF x hx))).length_eq]
  exact hlen

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339269.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 12
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a339269_R1
