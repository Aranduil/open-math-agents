import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1

private lemma prime_pow_dvd_lcm_iff {p e a b : ℕ} (hp : p.Prime)
    (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  by_cases ha : a = 0
  · left; simp [ha]
  by_cases hb : b = 0
  · right; simp [hb]
  have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hl, Nat.factorization_lcm ha hb,
    Finsupp.sup_apply, le_sup_iff,
    ← hp.pow_dvd_iff_le_factorization ha,
    ← hp.pow_dvd_iff_le_factorization hb] at h
  exact h

private lemma prime_pow_dvd_finset_lcm {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (s : Finset ℕ) (h : p ^ e ∣ s.lcm id) : ∃ x ∈ s, p ^ e ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have h1 : p ^ e ≤ 1 := Nat.le_of_dvd one_pos h
    have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  | insert a s has ih =>
    rw [Finset.lcm_insert] at h
    rcases prime_pow_dvd_lcm_iff hp h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨x, hx, hpx⟩ := ih hs
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private lemma ne_of_prime_pow_between {m n k p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlo : m < p ^ e) (hhi : p ^ e ≤ m + k) (hmn : m ≥ n + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hdvd : p ^ e ∣ Finset.lcmInterval m k :=
    Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨hlo, hhi⟩)
  rw [heq] at hdvd
  obtain ⟨x, hx, hpx⟩ := prime_pow_dvd_finset_lcm hp he _ hdvd
  rw [Finset.mem_Ioc] at hx
  have hle : p ^ e ≤ x := Nat.le_of_dvd (by omega) hpx
  omega

private lemma ne_of_two_primes_sep {m n k p₁ p₂ x₁ x₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hx₁ : m < x₁ ∧ x₁ ≤ m + k) (hd₁ : p₁ ∣ x₁)
    (hx₂ : m < x₂ ∧ x₂ ≤ m + k) (hd₂ : p₂ ∣ x₂)
    (hmn : m ≥ n + k)
    (hsep : ∀ x y : ℕ, 0 < x → x ≤ m → 0 < y → y ≤ m → p₁ ∣ x → p₂ ∣ y →
      x + k ≤ y ∨ y + k ≤ x) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have h1 : p₁ ^ 1 ∣ Finset.lcmInterval n k := by
    rw [pow_one, ← heq]
    exact hd₁.trans (Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr hx₁))
  have h2 : p₂ ^ 1 ∣ Finset.lcmInterval n k := by
    rw [pow_one, ← heq]
    exact hd₂.trans (Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr hx₂))
  obtain ⟨x, hx, hpx⟩ := prime_pow_dvd_finset_lcm hp₁ le_rfl _ h1
  obtain ⟨y, hy, hpy⟩ := prime_pow_dvd_finset_lcm hp₂ le_rfl _ h2
  rw [pow_one] at hpx hpy
  rw [Finset.mem_Ioc] at hx hy
  have := hsep x y (by omega) (by omega) (by omega) (by omega) hpx hpy
  omega

private def ppList : List (ℕ × ℕ) :=
  [(157, 1), (163, 1), (13, 2), (173, 1), (181, 1), (191, 1), (199, 1), (211, 1),
   (223, 1), (229, 1), (233, 1), (241, 1), (3, 5), (251, 1), (257, 1), (263, 1),
   (271, 1), (277, 1), (283, 1), (17, 2), (293, 1), (307, 1)]

private def isGap (m : ℕ) : Bool :=
  decide (m = 181 ∨ (199 ≤ m ∧ m ≤ 201) ∨ (211 ≤ m ∧ m ≤ 213) ∨ (293 ≤ m ∧ m ≤ 297))

private def checkM (m : ℕ) : Bool :=
  isGap m || ppList.any (fun pe => decide (m < pe.1 ^ pe.2 ∧ pe.1 ^ pe.2 ≤ m + 9))

private def allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

private lemma allPow2_spec (P : ℕ → Bool) : ∀ d lo x,
    allPow2 P d lo = true → lo ≤ x → x < lo + 2 ^ d → P x = true
  | 0, lo, x, h, hlo, hhi => by
    have : x = lo := by omega
    subst this; exact h
  | d + 1, lo, x, h, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact allPow2_spec P d lo x h.1 hlo hx
    · exact allPow2_spec P d (lo + 2 ^ d) x h.2 (by omega) (by rw [pow_succ] at hhi; omega)

private lemma ppList_valid : ∀ pe ∈ ppList, pe.1.Prime ∧ 1 ≤ pe.2 := by
  intro pe h
  simp only [ppList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ok_lo : allPow2 checkM 7 151 = true := by decide
private lemma ok_hi : allPow2 checkM 5 269 = true := by decide

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro m n k hlo hhi hk _ _ hmn
  by_cases hg : isGap m = true
  · simp only [isGap, decide_eq_true_eq] at hg
    rcases hg with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hk10 : 10 ≤ k
      · exact ne_of_prime_pow_between (p := 191) (e := 1) (by norm_num) le_rfl
          (by norm_num) (by omega) hmn
      · exact ne_of_two_primes_sep (p₁ := 37) (p₂ := 61) (x₁ := 185) (x₂ := 183)
          (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
          (by
            rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
            have : b = 1 ∨ b = 2 := by omega
            rcases this with rfl | rfl <;> omega)
    · by_cases hbig : 211 ≤ m + k
      · exact ne_of_prime_pow_between (p := 211) (e := 1) (by norm_num) le_rfl
          (by omega) (by omega) hmn
      · by_cases hm201 : m = 201
        · subst hm201
          exact ne_of_two_primes_sep (p₁ := 23) (p₂ := 101) (x₁ := 207) (x₂ := 202)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
            (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
        · exact ne_of_two_primes_sep (p₁ := 23) (p₂ := 103) (x₁ := 207) (x₂ := 206)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
            (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
    · by_cases hbig : 223 ≤ m + k
      · exact ne_of_prime_pow_between (p := 223) (e := 1) (by norm_num) le_rfl
          (by omega) (by omega) hmn
      · by_cases hm213 : m = 213
        · subst hm213
          exact ne_of_two_primes_sep (p₁ := 31) (p₂ := 73) (x₁ := 217) (x₂ := 219)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
            (by
              rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
              have : b = 1 ∨ b = 2 := by omega
              rcases this with rfl | rfl <;> omega)
        · exact ne_of_two_primes_sep (p₁ := 31) (p₂ := 107) (x₁ := 217) (x₂ := 214)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
            (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
    · by_cases hbig : 307 ≤ m + k
      · exact ne_of_prime_pow_between (p := 307) (e := 1) (by norm_num) le_rfl
          (by omega) (by omega) hmn
      · by_cases hm293 : m = 293
        · subst hm293
          exact ne_of_two_primes_sep (p₁ := 43) (p₂ := 149) (x₁ := 301) (x₂ := 298)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
            (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
        · by_cases hm294 : m = 294
          · subst hm294
            exact ne_of_two_primes_sep (p₁ := 43) (p₂ := 101) (x₁ := 301) (x₂ := 303)
              (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
              (by
                rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
                have : b = 1 ∨ b = 2 := by omega
                rcases this with rfl | rfl <;> omega)
          · exact ne_of_two_primes_sep (p₁ := 23) (p₂ := 149) (x₁ := 299) (x₂ := 298)
              (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
              (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
  · have hcov : checkM m = true := by
      by_cases h : m < 279
      · exact allPow2_spec checkM 7 151 m ok_lo (by omega) h
      · exact allPow2_spec checkM 5 269 m ok_hi (by omega) (by omega)
    simp only [checkM, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with hgap | ⟨⟨p, e⟩, hmem, hlo', hhi'⟩
    · exact absurd hgap hg
    · dsimp only at hlo' hhi'
      have hval := ppList_valid (p, e) hmem
      dsimp only at hval
      exact ne_of_prime_pow_between (p := p) (e := e) hval.1 hval.2 hlo' (by omega) hmn
