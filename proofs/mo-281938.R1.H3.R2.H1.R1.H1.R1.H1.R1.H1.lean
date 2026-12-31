import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H1_R1

private def witness0 : ℕ → ℕ → ℕ × ℕ
  | 23, 5 => (1, 4)
  | 23, 6 => (2, 9)
  | 29, 5 => (1, 4)
  | 29, 6 => (2, 9)
  | 31, 5 => (1, 4)
  | 31, 6 => (2, 9)
  | 37, 6 => (1, 5)
  | 37, 7 => (5, 26)
  | 41, 6 => (1, 5)
  | 41, 7 => (3, 16)
  | 43, 6 => (1, 5)
  | 43, 7 => (3, 16)
  | 47, 6 => (1, 5)
  | 47, 7 => (2, 11)
  | 53, 6 => (1, 5)
  | 53, 7 => (2, 11)
  | 53, 8 => (4, 23)
  | 59, 6 => (1, 5)
  | 59, 7 => (2, 11)
  | 59, 8 => (26, 153)
  | _, _ => (0, 0)

private def witness1 : ℕ → ℕ → ℕ × ℕ
  | 61, 6 => (1, 5)
  | 61, 7 => (2, 11)
  | 61, 8 => (9, 53)
  | 67, 7 => (1, 6)
  | 67, 8 => (1, 6)
  | 71, 7 => (1, 6)
  | 71, 8 => (1, 6)
  | 73, 7 => (1, 6)
  | 73, 8 => (1, 6)
  | 79, 7 => (1, 6)
  | 79, 8 => (1, 6)
  | 83, 7 => (1, 6)
  | 83, 8 => (1, 6)
  | 83, 9 => (2, 13)
  | 89, 7 => (1, 6)
  | 89, 8 => (1, 6)
  | 89, 9 => (2, 13)
  | 97, 7 => (1, 6)
  | 97, 8 => (1, 6)
  | 97, 9 => (12, 79)
  | 101, 7 => (1, 6)
  | 101, 8 => (1, 6)
  | 101, 9 => (5, 33)
  | _, _ => (0, 0)

private def witness2 : ℕ → ℕ → ℕ × ℕ
  | 103, 7 => (1, 6)
  | 103, 8 => (1, 6)
  | 103, 9 => (3, 20)
  | 107, 7 => (1, 6)
  | 107, 8 => (1, 6)
  | 107, 9 => (3, 20)
  | 109, 7 => (1, 6)
  | 109, 8 => (1, 6)
  | 109, 9 => (3, 20)
  | 113, 7 => (1, 6)
  | 113, 8 => (1, 6)
  | 113, 9 => (3, 20)
  | 127, 7 => (1, 6)
  | 127, 8 => (1, 6)
  | 127, 9 => (3, 20)
  | 131, 8 => (1, 6)
  | 131, 9 => (1, 7)
  | 131, 10 => (4, 29)
  | 137, 8 => (1, 6)
  | 137, 9 => (1, 7)
  | 137, 10 => (4, 29)
  | 139, 8 => (1, 6)
  | 139, 9 => (1, 7)
  | 139, 10 => (4, 29)
  | 149, 8 => (1, 6)
  | 149, 9 => (1, 7)
  | 149, 10 => (4, 29)
  | _, _ => (0, 0)

private def witness (q a : ℕ) : ℕ × ℕ :=
  if q ≤ 59 then witness0 q a else if q ≤ 101 then witness1 q a else witness2 q a

private def ps0 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59]
private def ps1 : List ℕ := [61, 67, 71, 73, 79, 83, 89, 97, 101]
private def ps2 : List ℕ := [103, 107, 109, 113, 127, 131, 137, 139, 149]
private def allPrimes : List ℕ := ps0 ++ ps1 ++ ps2

private def okPair (q a : ℕ) : Bool :=
  let uv := witness q a
  let u := uv.1
  let v := uv.2
  0 < v && ((2 ^ u * a ^ v < (a + 1) ^ v && 2 ^ v < q ^ u) ||
    ((a + 1) ^ v < 2 ^ u * a ^ v && q ^ u < 2 ^ v))

private def checkPrimes (ps : List ℕ) : Bool :=
  ps.all fun q =>
    (List.range 9).all fun j =>
      let a := j + 2
      if q < 2 ^ a && 2 ^ (2 * a + 1) < q ^ 3 then okPair q a else true

private lemma check0 : checkPrimes ps0 = true := by decide
private lemma check1 : checkPrimes ps1 = true := by decide
private lemma check2 : checkPrimes ps2 = true := by decide

private def checkBlock (lo : ℕ) : Bool :=
  (List.range 16).all fun i =>
    let q := lo + i
    q ∈ allPrimes || [2, 3, 5, 7, 11, 13, 17].any (fun d => q % d == 0)

private lemma mem_primes_of_block (lo q : ℕ)
    (hblk : checkBlock lo = true) (hlo : lo ≤ q) (hhi : q < lo + 16)
    (hq : q.Prime) (hq17 : 17 < q) : q ∈ allPrimes := by
  have hmem : q - lo ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hblk (q - lo) hmem
  have hqeq : lo + (q - lo) = q := by omega
  simp only [hqeq, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h | h
  · exact h
  · rw [List.any_eq_true] at h
    obtain ⟨d, hdmem, hdmod⟩ := h
    simp only [beq_iff_eq] at hdmod
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

private lemma prime_in_allPrimes {q : ℕ} (hlo : 20 ≤ q) (hhi : q ≤ 150) (hq : q.Prime) : q ∈ allPrimes := by
  by_cases h0 : q < 36
  · exact mem_primes_of_block 20 q (by decide) (by omega) h0 hq (by omega)
  by_cases h1 : q < 52
  · exact mem_primes_of_block 36 q (by decide) (by omega) h1 hq (by omega)
  by_cases h2 : q < 68
  · exact mem_primes_of_block 52 q (by decide) (by omega) h2 hq (by omega)
  by_cases h3 : q < 84
  · exact mem_primes_of_block 68 q (by decide) (by omega) h3 hq (by omega)
  by_cases h4 : q < 100
  · exact mem_primes_of_block 84 q (by decide) (by omega) h4 hq (by omega)
  by_cases h5 : q < 116
  · exact mem_primes_of_block 100 q (by decide) (by omega) h5 hq (by omega)
  by_cases h6 : q < 132
  · exact mem_primes_of_block 116 q (by decide) (by omega) h6 hq (by omega)
  by_cases h7 : q < 148
  · exact mem_primes_of_block 132 q (by decide) (by omega) h7 hq (by omega)
  exact mem_primes_of_block 135 q (by decide) (by omega) (by omega) hq (by omega)

private lemma okPair_of_check (ps : List ℕ) (hchk : checkPrimes ps = true)
    (q a : ℕ) (hq : q ∈ ps) (ha_lo : 2 ≤ a) (ha_hi : a ≤ 10)
    (hq_lt : q < 2 ^ a) (hpow : 2 ^ (2 * a + 1) < q ^ 3) : okPair q a = true := by
  have h1 := List.all_eq_true.mp hchk q hq
  have hmem_a : a - 2 ∈ List.range 9 := List.mem_range.mpr (by omega)
  have h2 := List.all_eq_true.mp h1 (a - 2) hmem_a
  have ha_eq : a - 2 + 2 = a := by omega
  simpa only [ha_eq, hq_lt, hpow, decide_true, Bool.and_self, ite_true] using h2

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro q a hq_le hq _ ha1 hq_lt hpow h19 _ _
  have ha_max : a ≤ 10 := by
    by_contra h
    have h1 : 2 ^ 23 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : q ^ 3 ≤ 150 ^ 3 := Nat.pow_le_pow_left hq_le 3
    omega
  have hq_lo : 20 ≤ q := by
    rcases h19 with h19 | h16 <;> omega
  have hmem : q ∈ allPrimes := prime_in_allPrimes hq_lo hq_le hq
  simp only [allPrimes, List.mem_append] at hmem
  have hok : okPair q a = true := by
    rcases hmem with (hm | hm) | hm
    · exact okPair_of_check ps0 check0 q a hm (by omega) ha_max hq_lt hpow
    · exact okPair_of_check ps1 check1 q a hm (by omega) ha_max hq_lt hpow
    · exact okPair_of_check ps2 check2 q a hm (by omega) ha_max hq_lt hpow
  refine ⟨(witness q a).1, (witness q a).2, ?_⟩
  simpa only [okPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hok
