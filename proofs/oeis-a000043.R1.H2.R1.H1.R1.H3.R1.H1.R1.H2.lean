import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Step H2 of reduction oeis-a000043.R1.H2.R1.H1.R1.H3.R1.H1.R1:
vacuous hypothesis — no odd multiple of 3 in (151, 301] with k % 7 ≠ 1 divides 2^k - 2.
-/

private def mpowF (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, n =>
    if n = 0 then 1 % m
    else
      let r := mpowF m fuel ((a * a) % m) (n / 2)
      if n % 2 = 0 then r else (a * r) % m

private theorem mpowF_eq (m : ℕ) : ∀ fuel a n, n < 2 ^ fuel → mpowF m fuel a n = a ^ n % m
  | 0, a, n, hn => by
    have : n = 0 := by omega
    subst this
    simp [mpowF]
  | fuel + 1, a, n, hn => by
    unfold mpowF
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [mpowF_eq m fuel _ _ hhalf]
      have hsq : ((a * a) % m) ^ (n / 2) % m = a ^ (2 * (n / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      rw [hsq]
      by_cases he : n % 2 = 0
      · rw [if_pos he]
        congr 2
        omega
      · rw [if_neg he, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2
        omega

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro k hlo hhi hodd _ h3 h7 _ hdvd _ _ _
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hmod : 2 ^ k % k = 2 % k := by
    obtain ⟨q, hq⟩ := hdvd
    have heq : 2 ^ k = k * q + 2 := by omega
    rw [heq, Nat.mul_add_mod]
  have hmp : mpowF k 10 2 k = 2 % k := by
    rw [mpowF_eq k 10 2 k (by omega)]
    exact hmod
  have hcheck : ∀ x : ℕ, 151 < x → x ≤ 301 → x % 2 = 1 → x % 3 = 0 → x % 7 ≠ 1 →
      mpowF x 10 2 x ≠ 2 % x := by
    have hmem : ∀ x ∈ ([153, 159, 165, 171, 177, 189, 195, 201, 207, 213, 219, 231, 237, 243, 249, 255, 261, 273, 279, 285, 291, 297] : List ℕ),
        mpowF x 10 2 x ≠ 2 % x := by decide
    intro x h1 h2 ho h3x h7x
    apply hmem x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have h3' : k % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  exact absurd hmp (hcheck k hlo hhi hodd' h3' h7)
