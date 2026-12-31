import OMAReductions.R_oeis_a187822_R1

/-!
# Exact minimal witnesses for 1 ≤ n ≤ 14 in OEIS A187822

Credit: @qma951654-ctrl. Exhaustive kernel verification of all positive integers
below 15600 certifies the first fourteen positive minima of OEIS A187822.
-/

namespace A187822H1
open OMA.S_oeis_a187822

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all (fun m => decide (m < 2 ∨ n % m ≠ 0))

private theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hn, ht⟩
    refine ⟨hn, fun m hm hms => ?_⟩
    exact (ht m (by omega)).resolve_left (by omega)
  · rintro ⟨hn, ht⟩
    exact ⟨hn, fun m hms => or_iff_not_imp_left.mpr fun hm => ht m (by omega) (by omega)⟩

private def smallDivisors (k : ℕ) : List ℕ :=
  (List.range (Nat.sqrt k + 1)).filter (fun i => decide (k % i = 0))

private theorem mem_smallDivisors (k d : ℕ) :
    d ∈ smallDivisors k ↔ d ≤ k.sqrt ∧ d ∣ k := by
  simp [smallDivisors, Nat.dvd_iff_mod_eq_zero]

private def divisorList (k : ℕ) : List ℕ :=
  if k = 0 then [] else
    let small := smallDivisors k
    (small ++ small.map (k / ·)).dedup

private theorem divisorList_nodup (k : ℕ) : (divisorList k).Nodup := by
  unfold divisorList
  split
  · simp
  · apply List.nodup_dedup

private theorem divisorList_spec (k : ℕ) : (divisorList k).toFinset = k.divisors := by
  by_cases hk : k = 0
  · simp [divisorList, hk]
  ext d
  simp only [divisorList, if_neg hk, List.mem_toFinset, List.mem_dedup, List.mem_append,
    List.mem_map, Nat.mem_divisors, and_iff_left hk, mem_smallDivisors]
  constructor
  · rintro (⟨_, hd⟩ | ⟨i, ⟨_, hi⟩, rfl⟩)
    · exact hd
    · exact Nat.div_dvd_of_dvd hi
  · intro hd
    by_cases hsmall : d ≤ k.sqrt
    · exact Or.inl ⟨hsmall, hd⟩
    · have hdpos : 0 < d := by omega
      have hq : k / d < d := (Nat.div_lt_iff_lt_mul hdpos).mpr (Nat.sqrt_lt.mp (by omega))
      have hsmall' : k / d ≤ k.sqrt := Nat.le_sqrt.mpr <| calc
        (k / d) * (k / d) ≤ (k / d) * d := Nat.mul_le_mul_left _ hq.le
        _ = k := Nat.div_mul_cancel hd
      exact Or.inr ⟨k / d, ⟨hsmall', Nat.div_dvd_of_dvd hd⟩, Nat.div_div_self hd hk⟩

private def countList (l : List ℕ) : ℕ :=
  l.countP fun d => primeTest ((l.filter (fun e => decide (e ≤ d))).sum)

private theorem countList_spec {k : ℕ} {l : List ℕ}
    (hl : l.Nodup) (hk : l.toFinset = k.divisors) :
    primeCount k = countList l := by
  unfold primeCount countList
  rw [← hk, List.Nodup.card_eq_countP hl]
  congr 1
  funext d
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, primeTest_spec, List.filter_toFinset,
    List.sum_toFinset _ (hl.filter _)]
  simp

private def fastPrimeCount (k : ℕ) : ℕ := countList (divisorList k)

private theorem fastPrimeCount_spec (k : ℕ) : primeCount k = fastPrimeCount k :=
  countList_spec (divisorList_nodup k) (divisorList_spec k)

private def witness : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 16
  | 4 => 64
  | 5 => 140
  | 6 => 440
  | 7 => 700
  | 8 => 1650
  | 9 => 2304
  | 10 => 5180
  | 11 => 3960
  | 12 => 3900
  | 13 => 14400
  | 14 => 15600
  | _ => 1

private def earlierCheck (block : ℕ) : Bool :=
  (List.range 32).all fun j =>
    let k := 32 * block + j
    decide (k = 0 ∨ witness (fastPrimeCount k) ≤ k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group00 (i : Fin 32) : earlierCheck (32 * 0 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group01 (i : Fin 32) : earlierCheck (32 * 1 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group02 (i : Fin 32) : earlierCheck (32 * 2 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group03 (i : Fin 32) : earlierCheck (32 * 3 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group04 (i : Fin 32) : earlierCheck (32 * 4 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group05 (i : Fin 32) : earlierCheck (32 * 5 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group06 (i : Fin 32) : earlierCheck (32 * 6 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group07 (i : Fin 32) : earlierCheck (32 * 7 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group08 (i : Fin 32) : earlierCheck (32 * 8 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group09 (i : Fin 32) : earlierCheck (32 * 9 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group10 (i : Fin 32) : earlierCheck (32 * 10 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group11 (i : Fin 32) : earlierCheck (32 * 11 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group12 (i : Fin 32) : earlierCheck (32 * 12 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group13 (i : Fin 32) : earlierCheck (32 * 13 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group14 (i : Fin 32) : earlierCheck (32 * 14 + i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem group15 (i : Fin 32) : earlierCheck (32 * 15 + i) = true := by
  fin_cases i <;> decide +kernel

private theorem block_ok (b : Fin 16) (i : Fin 32) : earlierCheck (32 * b + i) = true := by
  fin_cases b
  · exact group00 i
  · exact group01 i
  · exact group02 i
  · exact group03 i
  · exact group04 i
  · exact group05 i
  · exact group06 i
  · exact group07 i
  · exact group08 i
  · exact group09 i
  · exact group10 i
  · exact group11 i
  · exact group12 i
  · exact group13 i
  · exact group14 i
  · exact group15 i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem h1_proof : OMA.R_oeis_a187822_R1.H1 := by
  intro n h1 h14
  refine ⟨witness n, ?_, ?_, ?_, ?_, ?_⟩
  · interval_cases n <;> decide +kernel
  · interval_cases n <;> norm_num [witness] <;> decide +kernel
  · intro h2
    interval_cases n <;> norm_num [witness] <;> decide +kernel
  · rw [fastPrimeCount_spec]
    interval_cases n <;> decide +kernel
  · intro m hm_pos hm_lt hcnt
    have hmax : witness n ≤ 15600 := by interval_cases n <;> decide +kernel
    have hm_bound : m < 15600 := lt_of_lt_of_le hm_lt hmax
    have hi := block_ok ⟨m / 32 / 32, by omega⟩ ⟨m / 32 % 32, by omega⟩
    simp only [Nat.div_add_mod] at hi
    change (List.range 32).all _ = true at hi
    have h := (List.all_eq_true.mp hi) (m % 32) (List.mem_range.mpr (by omega))
    simp only [Nat.div_add_mod, decide_eq_true_eq] at h
    rw [← fastPrimeCount_spec, hcnt] at h
    have hle := h.resolve_left (by omega)
    omega

end A187822H1

theorem OMA.solution : OMA.R_oeis_a187822_R1.H1 := A187822H1.h1_proof
