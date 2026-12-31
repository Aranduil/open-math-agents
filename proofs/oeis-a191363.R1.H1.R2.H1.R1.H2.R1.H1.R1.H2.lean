import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H2_R1_H1_R1

open ArithmeticFunction

private def sumDivTree (m : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if m % lo = 0 then lo else 0
  | depth + 1, lo => sumDivTree m depth lo + sumDivTree m depth (lo + 2 ^ depth)

private lemma sumDivTree_eq (m : ℕ) :
    ∀ depth lo, sumDivTree m depth lo =
      ∑ d ∈ Finset.Ico lo (lo + 2 ^ depth), (if m % d = 0 then d else 0)
  | 0, lo => by simp [sumDivTree]
  | depth + 1, lo => by
    rw [sumDivTree, sumDivTree_eq m depth lo, sumDivTree_eq m depth (lo + 2 ^ depth)]
    have hpow : lo + 2 ^ (depth + 1) = lo + 2 ^ depth + 2 ^ depth := by ring
    rw [hpow]
    exact Finset.sum_Ico_consecutive (fun d => if m % d = 0 then d else 0)
      (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)

private lemma sigma_one_eq_sumDivTree {m : ℕ} (hm0 : 0 < m) (hmhi : m ≤ 512) :
    sigma 1 m = sumDivTree m 9 1 := by
  rw [ArithmeticFunction.sigma_apply, sumDivTree_eq]
  rw [← Finset.sum_filter]
  have hdiv : m.divisors = (Finset.Ico 1 (1 + 2 ^ 9)).filter (fun d => m % d = 0) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hd, _⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hm0
      have hle : d ≤ m := Nat.le_of_dvd hm0 hd
      exact ⟨⟨hpos, by omega⟩, Nat.mod_eq_zero_of_dvd hd⟩
    · rintro ⟨_, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  rw [hdiv]
  simp

private def checkM (m : ℕ) : Bool :=
  let s := sumDivTree m 9 1
  if s < 2 * m then
    let d := 2 * m - s
    if (s + 2) % d == 0 then
      let p := (s + 2) / d
      (p % 2 == 0) || (Nat.gcd p m != 1)
    else true
  else false

private def checkOddTree : ℕ → ℕ → Bool
  | 0, m => checkM m
  | depth + 1, lo => checkOddTree depth lo && checkOddTree depth (lo + 2 * 2 ^ depth)

private lemma checkOddTree_mem : ∀ depth lo k,
    checkOddTree depth lo = true → k < 2 ^ depth → checkM (lo + 2 * k) = true
  | 0, lo, k, h, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [checkOddTree] using h
  | depth + 1, lo, k, h, hk => by
    simp only [checkOddTree, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ depth
    · exact checkOddTree_mem depth lo k h.1 hlt
    · have h2 : k - 2 ^ depth < 2 ^ depth := by
        have : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
        omega
      have ih := checkOddTree_mem depth (lo + 2 * 2 ^ depth) (k - 2 ^ depth) h.2 h2
      have heq : lo + 2 * 2 ^ depth + 2 * (k - 2 ^ depth) = lo + 2 * k := by omega
      rwa [heq] at ih

private lemma check_a : checkOddTree 6 151 = true := by decide
private lemma check_b : checkOddTree 6 173 = true := by decide

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro m p hlo150 hhi hlo hm_odd _ hp_odd hcop _ _ _ _ heq
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hcm : checkM m = true := by
    by_cases h277 : m ≤ 277
    · have h := checkOddTree_mem 6 151 ((m - 151) / 2) check_a (by omega)
      have heqm : 151 + 2 * ((m - 151) / 2) = m := by omega
      rwa [heqm] at h
    · have h := checkOddTree_mem 6 173 ((m - 173) / 2) check_b (by omega)
      have heqm : 173 + 2 * ((m - 173) / 2) = m := by omega
      rwa [heqm] at h
  rw [sigma_one_eq_sumDivTree (by omega) (by omega)] at heq
  dsimp only [checkM] at hcm
  generalize sumDivTree m 9 1 = s at heq hcm
  by_cases hs : s < 2 * m
  · simp only [hs, ↓reduceIte] at hcm
    have hpd : p * (2 * m - s) = s + 2 := by
      have hsub : p * (2 * m - s) = p * (2 * m) - p * s := Nat.mul_sub_left_distrib p (2 * m) s
      have hmul : p * (2 * m) = p * s + s + 2 := by linarith
      omega
    have hmod0 : (s + 2) % (2 * m - s) = 0 := by rw [← hpd, Nat.mul_mod_left]
    have hdiv_eq : (s + 2) / (2 * m - s) = p := by
      rw [← hpd, Nat.mul_div_cancel p (by omega)]
    simp only [hmod0, beq_self_eq_true, ↓reduceIte, hdiv_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at hcm
    rcases hcm with hpe | hne
    · omega
    · exact hne hcop.gcd_eq_one
  · simp only [hs, ↓reduceIte] at hcm
    cases hcm
