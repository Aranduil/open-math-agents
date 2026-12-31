import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H1_R1

namespace OMA_OeisA135508_H2

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => allPow2 k lo f && allPow2 k (lo + 2 ^ k) f

private lemma allPow2_spec (k lo : ℕ) (f : ℕ → Bool) (h : allPow2 k lo f = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true := by
  induction k generalizing lo with
  | zero =>
    intro n h1 h2
    have : n = lo := by omega
    subst this; exact h
  | succ k ih =>
    unfold allPow2 at h
    rw [Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : n < lo + 2 ^ k
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ k) h.2 n (by omega) (by omega)

private lemma allPow2_of_forall (k lo : ℕ) (f : ℕ → Bool)
    (h : ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true) : allPow2 k lo f = true := by
  induction k generalizing lo with
  | zero => exact h lo le_rfl (by omega)
  | succ k ih =>
    unfold allPow2
    rw [Bool.and_eq_true]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    exact ⟨ih lo (fun n h1 h2 => h n h1 (by omega)),
           ih (lo + 2 ^ k) (fun n h1 h2 => h n (by omega) (by omega))⟩

private def anyPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => anyPow2 k lo f || anyPow2 k (lo + 2 ^ k) f

private lemma anyPow2_of_exists (k lo : ℕ) (f : ℕ → Bool)
    {n : ℕ} (h1 : lo ≤ n) (h2 : n < lo + 2 ^ k) (hf : f n = true) : anyPow2 k lo f = true := by
  induction k generalizing lo with
  | zero =>
    have : n = lo := by omega
    subst this; exact hf
  | succ k ih =>
    unfold anyPow2
    rw [Bool.or_eq_true]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : n < lo + 2 ^ k
    · exact Or.inl (ih lo h1 hlt)
    · exact Or.inr (ih (lo + 2 ^ k) (by omega) (by omega))

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && allPow2 5 2 fun d => decide (n < d * d) || n % d != 0

private lemma isPrimeB_iff {n : ℕ} (hn : n < 1156) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeB at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_le : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmf_lt : n.minFac < 2 + 2 ^ 5 := by
      by_contra hge
      have h1 : 34 ≤ n.minFac := by omega
      have h2 : 34 * 34 ≤ n.minFac * n.minFac := Nat.mul_le_mul h1 h1
      omega
    have hchk := allPow2_spec 5 2 _ h.2 n.minFac hmf_p.two_le hmf_lt
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    unfold isPrimeB
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, allPow2_of_forall 5 2 _ fun d hd1 _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private lemma div_minFac_prime {m : ℕ} (hm1 : 1 < m) (hnp : ¬ m.Prime)
    (hlen : m.primeFactorsList.length ≤ 2) : (m / m.minFac).Prime := by
  set p := m.minFac
  set k := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hmul : p * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; omega
  have hk1 : k ≠ 1 := by
    intro h1; rw [h1, mul_one] at hmul; exact hnp (hmul ▸ hp)
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hk0
  have hlen_eq : m.primeFactorsList.length = p.primeFactorsList.length + k.primeFactorsList.length := by
    rw [← hmul, hperm.length_eq, List.length_append]
  have hplen : p.primeFactorsList.length = 1 := by
    cases hpl : p.primeFactorsList with
    | nil =>
      have hprod := Nat.prod_primeFactorsList hp.ne_zero
      rw [hpl] at hprod
      exact absurd hprod.symm hp.ne_one
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b tl2 =>
        have hprod := Nat.prod_primeFactorsList hp.ne_zero
        rw [hpl] at hprod
        simp only [List.prod_cons] at hprod
        have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := p) (by rw [hpl]; simp)
        have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := p) (by rw [hpl]; simp)
        have htl : 1 ≤ tl2.prod := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro h0
          rw [h0, mul_zero, mul_zero] at hprod
          exact hp.ne_zero hprod.symm
        have ha2 := ha.two_le
        have hb2 := hb.two_le
        have hdvd : a ∣ p := ⟨b * tl2.prod, hprod.symm⟩
        rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hself
        · omega
        · have hbt : 2 ≤ b * tl2.prod := by nlinarith
          nlinarith
  have hklen : k.primeFactorsList.length ≤ 1 := by omega
  cases hlist : k.primeFactorsList with
  | nil =>
    have hprod := Nat.prod_primeFactorsList hk0
    rw [hlist] at hprod
    exact absurd hprod.symm hk1
  | cons r tl =>
    cases tl with
    | nil =>
      have hprod := Nat.prod_primeFactorsList hk0
      rw [hlist] at hprod
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      rw [← hprod]
      exact Nat.prime_of_mem_primeFactorsList (n := k) (by rw [hlist]; simp)
    | cons _ _ =>
      rw [hlist] at hklen
      simp at hklen

private def checkM (m : ℕ) : Bool :=
  decide (305 < m) || isPrimeB m || !isPrimeB (m + 2) || m % 2 == 0 || m % 3 == 0 ||
  !(anyPow2 4 5 fun p => isPrimeB p && m % p == 0 && isPrimeB (m / p)) ||
  m == 161 || m == 209 || m == 221 || m == 305

private lemma checkAllM : allPow2 8 156 checkM = true := by decide

end OMA_OeisA135508_H2

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H2_R1_H1_R1.H2 := by
  intro m hlo hhi hnp hp2 hlen hlt
  have hdiv : (m / m.minFac).Prime := OMA_OeisA135508_H2.div_minFac_prime (by omega) hnp hlen
  have hmf_p : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_ge5 : 5 ≤ m.minFac := by
    by_contra hlt5
    have hle4 : m.minFac ≤ 4 := by omega
    have hne4 : m.minFac ≠ 4 := by intro h4; rw [h4] at hmf_p; norm_num at hmf_p
    have hle3 : m.minFac ≤ 3 := by omega
    have hpow : m.minFac ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left hle3 4
    omega
  have hmf_le17 : m.minFac ≤ 17 := by
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    by_contra hgt17
    have h18 : 18 ≤ m.minFac := by omega
    have : 18 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h18 2
    omega
  have hm2 : m % 2 ≠ 0 := by
    intro h0
    have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
    have := Nat.minFac_le_of_dvd (by norm_num) h2dvd
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ m := Nat.dvd_of_mod_eq_zero h0
    have := Nat.minFac_le_of_dvd (by norm_num) h3dvd
    omega
  have hany : OMA_OeisA135508_H2.anyPow2 4 5 (fun p => OMA_OeisA135508_H2.isPrimeB p && m % p == 0 && OMA_OeisA135508_H2.isPrimeB (m / p)) = true := by
    apply OMA_OeisA135508_H2.anyPow2_of_exists 4 5 _ (n := m.minFac) (by omega) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨(OMA_OeisA135508_H2.isPrimeB_iff (by omega)).mpr hmf_p, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)⟩,
           (OMA_OeisA135508_H2.isPrimeB_iff (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mpr hdiv⟩
  have hm := OMA_OeisA135508_H2.allPow2_spec 8 156 OMA_OeisA135508_H2.checkM OMA_OeisA135508_H2.checkAllM m (by omega) (by omega)
  unfold OMA_OeisA135508_H2.checkM at hm
  have hnpb : OMA_OeisA135508_H2.isPrimeB m = false := by
    cases h : OMA_OeisA135508_H2.isPrimeB m
    · rfl
    · exact absurd ((OMA_OeisA135508_H2.isPrimeB_iff (by omega)).mp h) hnp
  have hp2b : OMA_OeisA135508_H2.isPrimeB (m + 2) = true := (OMA_OeisA135508_H2.isPrimeB_iff (by omega)).mpr hp2
  simp only [decide_eq_false (by omega : ¬ 305 < m), hnpb, hp2b, hany,
    beq_eq_false_iff_ne.mpr hm2, beq_eq_false_iff_ne.mpr hm3,
    Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with ((rfl | rfl) | rfl) | rfl
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
  · exact ⟨11, 53, by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
  · exact ⟨13, 11, by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
  · exact ⟨5, 3, by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num⟩
