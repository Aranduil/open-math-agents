import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H1_R1

private def witness0 : ℕ → ℕ → ℕ × ℕ
  | 151, 8 => (1, 6)
  | 151, 9 => (1, 7)
  | 151, 10 => (4, 29)
  | 157, 8 => (1, 6)
  | 157, 9 => (1, 7)
  | 157, 10 => (7, 51)
  | 163, 8 => (1, 6)
  | 163, 9 => (1, 7)
  | 163, 10 => (3, 22)
  | 167, 8 => (1, 6)
  | 167, 9 => (1, 7)
  | 167, 10 => (3, 22)
  | 173, 8 => (1, 6)
  | 173, 9 => (1, 7)
  | 173, 10 => (3, 22)
  | 179, 8 => (1, 6)
  | 179, 9 => (1, 7)
  | 179, 10 => (3, 22)
  | 181, 8 => (1, 6)
  | 181, 9 => (1, 7)
  | 181, 10 => (3, 22)
  | 191, 8 => (1, 6)
  | 191, 9 => (1, 7)
  | 191, 10 => (2, 15)
  | 193, 8 => (1, 6)
  | 193, 9 => (1, 7)
  | 193, 10 => (2, 15)
  | _, _ => (0, 0)

private def witness1 : ℕ → ℕ → ℕ × ℕ
  | 197, 8 => (1, 6)
  | 197, 9 => (1, 7)
  | 197, 10 => (2, 15)
  | 199, 8 => (1, 6)
  | 199, 9 => (1, 7)
  | 199, 10 => (2, 15)
  | 211, 8 => (1, 6)
  | 211, 9 => (1, 7)
  | 211, 10 => (2, 15)
  | 211, 11 => (4, 31)
  | 223, 8 => (1, 6)
  | 223, 9 => (1, 7)
  | 223, 10 => (2, 15)
  | 223, 11 => (6, 47)
  | 227, 8 => (1, 6)
  | 227, 9 => (1, 7)
  | 227, 10 => (2, 15)
  | 227, 11 => (6, 47)
  | 229, 8 => (1, 6)
  | 229, 9 => (1, 7)
  | 229, 10 => (2, 15)
  | 229, 11 => (7, 55)
  | 233, 8 => (1, 6)
  | 233, 9 => (1, 7)
  | 233, 10 => (2, 15)
  | 233, 11 => (8, 63)
  | 239, 8 => (1, 6)
  | 239, 9 => (1, 7)
  | 239, 10 => (2, 15)
  | 239, 11 => (11, 87)
  | 241, 8 => (1, 6)
  | 241, 9 => (1, 7)
  | 241, 10 => (2, 15)
  | 241, 11 => (12, 95)
  | _, _ => (0, 0)

private def witness2 : ℕ → ℕ → ℕ × ℕ
  | 251, 8 => (1, 6)
  | 251, 9 => (1, 7)
  | 251, 10 => (2, 15)
  | 251, 11 => (30, 239)
  | 257, 9 => (1, 7)
  | 257, 10 => (1, 8)
  | 257, 11 => (1, 8)
  | 263, 9 => (1, 7)
  | 263, 10 => (1, 8)
  | 263, 11 => (1, 8)
  | 269, 9 => (1, 7)
  | 269, 10 => (1, 8)
  | 269, 11 => (1, 8)
  | 271, 9 => (1, 7)
  | 271, 10 => (1, 8)
  | 271, 11 => (1, 8)
  | 277, 9 => (1, 7)
  | 277, 10 => (1, 8)
  | 277, 11 => (1, 8)
  | 281, 9 => (1, 7)
  | 281, 10 => (1, 8)
  | 281, 11 => (1, 8)
  | 283, 9 => (1, 7)
  | 283, 10 => (1, 8)
  | 283, 11 => (1, 8)
  | 293, 9 => (1, 7)
  | 293, 10 => (1, 8)
  | 293, 11 => (1, 8)
  | _, _ => (0, 0)

private def witness (q a : ℕ) : ℕ × ℕ :=
  if q ≤ 193 then witness0 q a else if q ≤ 241 then witness1 q a else witness2 q a

private def ps0 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193]
private def ps1 : List ℕ := [197, 199, 211, 223, 227, 229, 233, 239, 241]
private def ps2 : List ℕ := [251, 257, 263, 269, 271, 277, 281, 283, 293]
private def allPrimes : List ℕ := ps0 ++ ps1 ++ ps2

private def okPair (q a : ℕ) : Bool :=
  let uv := witness q a
  let u := uv.1
  let v := uv.2
  0 < v && ((2 ^ u * a ^ v < (a + 1) ^ v && 2 ^ v < q ^ u) ||
    ((a + 1) ^ v < 2 ^ u * a ^ v && q ^ u < 2 ^ v))

private def checkPrimes (ps : List ℕ) : Bool :=
  ps.all fun q =>
    (List.range 10).all fun j =>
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

private lemma prime_in_allPrimes {q : ℕ} (hlo : 151 ≤ q) (hhi : q ≤ 300) (hq : q.Prime) : q ∈ allPrimes := by
  by_cases h0 : q < 167
  · exact mem_primes_of_block 151 q (by decide) (by omega) h0 hq (by omega)
  by_cases h1 : q < 183
  · exact mem_primes_of_block 167 q (by decide) (by omega) h1 hq (by omega)
  by_cases h2 : q < 199
  · exact mem_primes_of_block 183 q (by decide) (by omega) h2 hq (by omega)
  by_cases h3 : q < 215
  · exact mem_primes_of_block 199 q (by decide) (by omega) h3 hq (by omega)
  by_cases h4 : q < 231
  · exact mem_primes_of_block 215 q (by decide) (by omega) h4 hq (by omega)
  by_cases h5 : q < 247
  · exact mem_primes_of_block 231 q (by decide) (by omega) h5 hq (by omega)
  by_cases h6 : q < 263
  · exact mem_primes_of_block 247 q (by decide) (by omega) h6 hq (by omega)
  by_cases h7 : q < 279
  · exact mem_primes_of_block 263 q (by decide) (by omega) h7 hq (by omega)
  by_cases h8 : q < 295
  · exact mem_primes_of_block 279 q (by decide) (by omega) h8 hq (by omega)
  exact mem_primes_of_block 285 q (by decide) (by omega) (by omega) hq (by omega)

private lemma okPair_of_check (ps : List ℕ) (hchk : checkPrimes ps = true)
    (q a : ℕ) (hq : q ∈ ps) (ha_lo : 2 ≤ a) (ha_hi : a ≤ 11)
    (hq_lt : q < 2 ^ a) (hpow : 2 ^ (2 * a + 1) < q ^ 3) : okPair q a = true := by
  have h1 := List.all_eq_true.mp hchk q hq
  have hmem_a : a - 2 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have h2 := List.all_eq_true.mp h1 (a - 2) hmem_a
  have ha_eq : a - 2 + 2 = a := by omega
  simpa only [ha_eq, hq_lt, hpow, decide_true, Bool.and_self, ite_true] using h2

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro q a hq_lo hq_le hq _ ha1 hq_lt hpow _ _ _
  have ha_max : a ≤ 11 := by
    by_contra h
    have h1 : 2 ^ 25 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : q ^ 3 ≤ 300 ^ 3 := Nat.pow_le_pow_left hq_le 3
    omega
  have hmem : q ∈ allPrimes := prime_in_allPrimes (by omega) hq_le hq
  simp only [allPrimes, List.mem_append] at hmem
  have hok : okPair q a = true := by
    rcases hmem with (hm | hm) | hm
    · exact okPair_of_check ps0 check0 q a hm (by omega) ha_max hq_lt hpow
    · exact okPair_of_check ps1 check1 q a hm (by omega) ha_max hq_lt hpow
    · exact okPair_of_check ps2 check2 q a hm (by omega) ha_max hq_lt hpow
  refine ⟨(witness q a).1, (witness q a).2, ?_⟩
  simpa only [okPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hok
