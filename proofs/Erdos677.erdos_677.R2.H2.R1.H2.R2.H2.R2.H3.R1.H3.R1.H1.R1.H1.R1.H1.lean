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
  [(17, 1), (5, 2), (2, 5), (41, 1), (7, 2), (53, 1), (61, 1), (67, 1), (73, 1),
   (3, 4), (89, 1), (97, 1), (103, 1), (109, 1), (113, 1), (11, 2), (2, 7),
   (137, 1), (139, 1), (149, 1), (157, 1)]

private def checkM (m : ℕ) : Bool :=
  decide (m < 9 ∨ m = 139) ||
    ppList.any (fun pe => decide (m < pe.1 ^ pe.2 ∧ pe.1 ^ pe.2 ≤ m + 9))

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ok_lo : allPow2 checkM 7 0 = true := by decide
private lemma ok_hi : allPow2 checkM 5 119 = true := by decide

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro m n k hm hk _ _ hmn
  by_cases h139 : m = 139
  · subst h139
    by_cases hk10 : 10 ≤ k
    · exact ne_of_prime_pow_between (p := 149) (e := 1) (by norm_num) le_rfl
        (by norm_num) (by omega) hmn
    · have hk9 : k = 9 := by omega
      subst hk9
      exact ne_of_two_primes_sep (p₁ := 29) (p₂ := 71) (x₁ := 145) (x₂ := 142)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num) hmn
        (by rintro x y _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; omega)
  · have hcov : checkM m = true := by
      by_cases h : m < 128
      · exact allPow2_spec checkM 7 0 m ok_lo (Nat.zero_le _) h
      · exact allPow2_spec checkM 5 119 m ok_hi (by omega) (by omega)
    simp only [checkM, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov
    rcases hcov with hskip | ⟨⟨p, e⟩, hmem, hlo, hhi⟩
    · omega
    · dsimp only at hlo hhi
      have hval := ppList_valid (p, e) hmem
      dsimp only at hval
      exact ne_of_prime_pow_between (p := p) (e := e) hval.1 hval.2 hlo (by omega) hmn
