import OMAReductions.R_oeis_a394416_R1_H1_R1_H1_R1

-- Step oeis-a394416.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a394416.R1.H1.R1.H1.R1
-- Credit: @SultanovIlnur

open OMA.S_oeis_a394416

private lemma rad_pos {k : ℕ} (hk : 0 < k) : 0 < rad k :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma prime_dvd_rad_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ∣ rad k ↔ p ∣ k := by
  unfold rad
  rw [hp.prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rcases (Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd p hqp with h1 | rfl
    · exact absurd h1 hp.ne_one
    · exact Nat.dvd_of_mem_primeFactors hq
  · intro hpk
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩, dvd_refl p⟩

private lemma rad_squarefree (k : ℕ) : Squarefree (rad k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  unfold rad at hsq
  by_cases hmem : p ∈ k.primeFactors
  · rw [← Finset.mul_prod_erase k.primeFactors (fun x => x) hmem] at hsq
    have hdvd : p ∣ ∏ q ∈ k.primeFactors.erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
    rw [hp.prime.dvd_finset_prod_iff] at hdvd
    rcases hdvd with ⟨q, hq, hqp⟩
    rcases (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).eq_one_or_self_of_dvd p hqp with h1 | rfl
    · exact hp.ne_one h1
    · exact Finset.ne_of_mem_erase hq rfl
  · have hdvd : p ∣ ∏ q ∈ k.primeFactors, q := dvd_trans (dvd_mul_right p p) hsq
    rw [hp.prime.dvd_finset_prod_iff] at hdvd
    rcases hdvd with ⟨q, hq, hqp⟩
    rcases (Nat.prime_of_mem_primeFactors hq).eq_one_or_self_of_dvd p hqp with h1 | rfl
    · exact hp.ne_one h1
    · exact hmem hq

private lemma lcm_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hab0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have h2 : 2 ≤ (Nat.lcm a b).factorization p := by
    have hpow : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hsq
    exact (hp.pow_dvd_iff_le_factorization hab0).mp hpow
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at h2
  rcases le_max_iff.mp h2 with h2a | h2b
  · have hpa : p * p ∣ a := by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr h2a
    exact Nat.squarefree_iff_prime_squarefree.mp ha p hp hpa
  · have hpb : p * p ∣ b := by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr h2b
    exact Nat.squarefree_iff_prime_squarefree.mp hb p hp hpb

private lemma eq_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : ∀ p, p.Prime → (p ∣ a ↔ p ∣ b)) : a = b := by
  apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
  intro p
  by_cases hp : p.Prime
  · have ha1 : a.factorization p ≤ 1 := by
      by_contra hgt
      have hpa : p * p ∣ a := by
        simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr (show 2 ≤ a.factorization p by omega)
      exact Nat.squarefree_iff_prime_squarefree.mp ha p hp hpa
    have hb1 : b.factorization p ≤ 1 := by
      by_contra hgt
      have hpb : p * p ∣ b := by
        simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr (show 2 ≤ b.factorization p by omega)
      exact Nat.squarefree_iff_prime_squarefree.mp hb p hp hpb
    have hiff : 1 ≤ a.factorization p ↔ 1 ≤ b.factorization p := by
      rw [← hp.dvd_iff_one_le_factorization ha.ne_zero, ← hp.dvd_iff_one_le_factorization hb.ne_zero]
      exact h p hp
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  rw [hp.dvd_iff_one_le_factorization (Nat.lcm_ne_zero ha hb),
      Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_max_iff,
      ← hp.dvd_iff_one_le_factorization ha, ← hp.dvd_iff_one_le_factorization hb]

private lemma rad_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rad (a * b) = Nat.lcm (rad a) (rad b) := by
  apply eq_of_squarefree (rad_squarefree _) (lcm_squarefree (rad_squarefree _) (rad_squarefree _))
  intro p hp
  rw [prime_dvd_rad_iff hp (Nat.mul_pos ha hb), hp.dvd_mul,
      prime_dvd_lcm_iff hp (rad_pos ha).ne' (rad_pos hb).ne',
      prime_dvd_rad_iff hp ha, prime_dvd_rad_iff hp hb]

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if k % p == 0 then stripP p f (k / p) else k

private lemma stripP_spec {p : ℕ} (hp : p.Prime) : ∀ f k : ℕ, 0 < k → k < 2 ^ f →
    0 < stripP p f k ∧ stripP p f k ≤ k ∧ ¬ p ∣ stripP p f k ∧
      ∀ q, q.Prime → q ≠ p → (q ∣ stripP p f k ↔ q ∣ k)
  | 0, k, hk, hlt => by omega
  | f + 1, k, hk, hlt => by
    simp only [stripP]
    by_cases hdiv : k % p = 0
    · have hdb : (k % p == 0) = true := beq_iff_eq.mpr hdiv
      simp only [hdb, ↓reduceIte]
      have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hdiv
      have hp2 : 2 ≤ p := hp.two_le
      have hk'pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk hdvd) hp.pos
      have hk'lt : k / p < 2 ^ f := by
        have hmul : p * (k / p) = k := Nat.mul_div_cancel' hdvd
        have : 2 * (k / p) ≤ k := by nlinarith
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have ⟨h1, h2, h3, h4⟩ := stripP_spec hp f (k / p) hk'pos hk'lt
      refine ⟨h1, le_trans h2 (Nat.div_le_self k p), h3, fun q hq hqp => ?_⟩
      rw [h4 q hq hqp]
      have hmul : p * (k / p) = k := Nat.mul_div_cancel' hdvd
      constructor
      · intro hqd; rw [← hmul]; exact dvd_mul_of_dvd_right hqd p
      · intro hqk
        rw [← hmul, hq.dvd_mul] at hqk
        rcases hqk with hqp' | hqd
        · rcases hp.eq_one_or_self_of_dvd q hqp' with h1' | rfl
          · exact absurd h1' hq.ne_one
          · exact absurd rfl hqp
        · exact hqd
    · have hdb : (k % p == 0) = false := beq_false_of_ne hdiv
      simp only [hdb, ↓reduceIte]
      exact ⟨hk, le_refl k, fun h => hdiv (Nat.mod_eq_zero_of_dvd h), fun _ _ _ => Iff.rfl⟩

private def radGo : List ℕ → ℕ → ℕ → ℕ
  | [], acc, k => acc * k
  | p :: ps, acc, k =>
    if k % p == 0 then radGo ps (acc * p) (stripP p 12 k)
    else radGo ps acc k

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def radF (k : ℕ) : ℕ := radGo smallPrimes 1 k

private lemma radGo_inv : ∀ (ps : List ℕ) (acc k k0 : ℕ) (seen : List ℕ),
    (∀ p ∈ ps, p.Prime) → ps.Nodup → (∀ p ∈ ps, p ∉ seen) →
    0 < acc → 0 < k → k < 3721 → 0 < k0 → Squarefree acc →
    (∀ q, q.Prime → q ∣ acc → q ∈ seen) →
    (∀ q, q.Prime → (q ∣ acc * k ↔ q ∣ k0)) →
    (∀ p ∈ seen, ¬ p ∣ k) →
    (∀ q < 61, q.Prime → q ∈ seen ∨ q ∈ ps) →
    radGo ps acc k = rad k0
  | [], acc, k, k0, seen, _, _, _, hacc, hk, hklt, hk0, hsf, hacc_seen, hiff, hseen, hcov => by
    simp only [radGo]
    have hno61 : ∀ q, q.Prime → q ∣ k → 61 ≤ q := by
      intro q hq hqk
      by_contra hlt
      rcases hcov q (by omega) hq with hs | hp
      · exact hseen q hs hqk
      · simp at hp
    have hksf : Squarefree k := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqq
      have h61 := hno61 q hq (dvd_trans (dvd_mul_right q q) hqq)
      have hle : q * q ≤ k := Nat.le_of_dvd hk hqq
      nlinarith
    have hcop : Nat.Coprime acc k := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hdvd := Nat.minFac_dvd (Nat.gcd acc k)
      have ha : (Nat.gcd acc k).minFac ∣ acc := dvd_trans hdvd (Nat.gcd_dvd_left acc k)
      have hb : (Nat.gcd acc k).minFac ∣ k := dvd_trans hdvd (Nat.gcd_dvd_right acc k)
      exact hseen _ (hacc_seen _ hmin ha) hb
    have hsf_mul : Squarefree (acc * k) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsf, hksf⟩
    apply eq_of_squarefree hsf_mul (rad_squarefree k0)
    intro q hq
    rw [hiff q hq, prime_dvd_rad_iff hq hk0]
  | p :: ps, acc, k, k0, seen, hps, hnd, hdisj, hacc, hk, hklt, hk0, hsf, hacc_seen, hiff, hseen, hcov => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
    have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hp_not_seen : p ∉ seen := hdisj p (by simp)
    have hdisj' : ∀ q ∈ ps, q ∉ p :: seen := by
      intro q hq hmem
      rcases List.mem_cons.mp hmem with rfl | hs
      · exact hp_not_ps hq
      · exact hdisj q (by simp [hq]) hs
    have hcov' : ∀ q < 61, q.Prime → q ∈ p :: seen ∨ q ∈ ps := by
      intro q hqlt hq
      rcases hcov q hqlt hq with hs | hm
      · exact Or.inl (List.mem_cons_of_mem p hs)
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hm'
    simp only [radGo]
    by_cases hdiv : k % p = 0
    · have hdb : (k % p == 0) = true := beq_iff_eq.mpr hdiv
      simp only [hdb, ↓reduceIte]
      have ⟨hs1, hs2, hs3, hs4⟩ := stripP_spec hp 12 k hk (by omega)
      have hcop_ap : Nat.Coprime acc p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr fun hpa => hp_not_seen (hacc_seen p hp hpa)
      have hsf' : Squarefree (acc * p) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop_ap, hsf, hp.squarefree⟩
      have hacc_seen' : ∀ q, q.Prime → q ∣ acc * p → q ∈ p :: seen := by
        intro q hq hqap
        rcases hq.dvd_mul.mp hqap with hqa | hqp
        · exact List.mem_cons_of_mem p (hacc_seen q hq hqa)
        · rcases hp.eq_one_or_self_of_dvd q hqp with h1 | rfl
          · exact absurd h1 hq.ne_one
          · exact List.mem_cons_self ..
      have hiff' : ∀ q, q.Prime → (q ∣ (acc * p) * stripP p 12 k ↔ q ∣ k0) := by
        intro q hq
        rw [← hiff q hq, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul]
        by_cases hqp : q = p
        · subst hqp
          have hpk : q ∣ k := Nat.dvd_of_mod_eq_zero hdiv
          simp [hpk]
        · rw [hs4 q hq hqp]
          have hnq : ¬ q ∣ p := by
            intro h
            rcases hp.eq_one_or_self_of_dvd q h with h1 | rfl
            · exact hq.ne_one h1
            · exact hqp rfl
          simp [hnq]
      have hseen' : ∀ q ∈ p :: seen, ¬ q ∣ stripP p 12 k := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hs
        · exact hs3
        · intro hqd
          have hqp : q ≠ p := fun h => hp_not_seen (h ▸ hs)
          -- wait: seen elements might not be known prime unless we track it; easier: just use stripP_dvd!
          -- Every prime factor of stripP divides k, wait: stripP p 12 k ∣ k!
          have hdvd_k : stripP p 12 k ∣ k := by
            have aux : ∀ f x : ℕ, stripP p f x ∣ x := by
              intro f
              induction f with
              | zero => intro x; exact dvd_refl x
              | succ f ih =>
                intro x
                simp only [stripP]
                by_cases hx : x % p = 0
                · simp only [beq_iff_eq.mpr hx, ↓reduceIte]
                  exact dvd_trans (ih (x / p)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hx))
                · simp only [beq_false_of_ne hx, ↓reduceIte]
                  exact dvd_refl x
            exact aux 12 k
          exact hseen q hs (dvd_trans hqd hdvd_k)
      exact radGo_inv ps (acc * p) (stripP p 12 k) k0 (p :: seen)
        hps' hnd' hdisj' (Nat.mul_pos hacc hp.pos) hs1 (by omega) hk0 hsf' hacc_seen' hiff' hseen' hcov'
    · have hdb : (k % p == 0) = false := beq_false_of_ne hdiv
      simp only [hdb, ↓reduceIte]
      have hseen' : ∀ q ∈ p :: seen, ¬ q ∣ k := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hs
        · exact fun h => hdiv (Nat.mod_eq_zero_of_dvd h)
        · exact hseen q hs
      have hacc_seen' : ∀ q, q.Prime → q ∣ acc → q ∈ p :: seen :=
        fun q hq hqa => List.mem_cons_of_mem p (hacc_seen q hq hqa)
      exact radGo_inv ps acc k k0 (p :: seen)
        hps' hnd' hdisj' hacc hk hklt hk0 hsf hacc_seen' hiff hseen' hcov'

private theorem smallPrimes_ok :
    (∀ p ∈ smallPrimes, p.Prime) ∧ smallPrimes.Nodup ∧
      (∀ q < 61, q.Prime → q ∈ smallPrimes) := by
  decide +kernel

private lemma radF_eq {k : ℕ} (hk : 0 < k) (hlt : k < 3721) : radF k = rad k := by
  have ⟨h1, h2, h3⟩ := smallPrimes_ok
  exact radGo_inv smallPrimes 1 k k [] h1 h2 (by simp) (by omega) hk hlt hk squarefree_one
    (fun q hq hq1 => absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one)
    (fun q _ => by simp) (by simp) (fun q hql hqp => Or.inr (h3 q hql hqp))

-- 8-level binary trie (256 buckets) for adjRads
private inductive Trie
  | leaf (xs : List ℕ)
  | node (l r : Trie)

private def Trie.empty : ℕ → Trie
  | 0 => .leaf []
  | d + 1 => .node (Trie.empty d) (Trie.empty d)

private def Trie.mem : Trie → ℕ → ℕ → Bool
  | .leaf xs, _, v => xs.contains v
  | .node l r, k, v => if k % 2 == 0 then l.mem (k / 2) v else r.mem (k / 2) v

private def Trie.ins : Trie → ℕ → ℕ → Trie
  | .leaf xs, _, v => .leaf (v :: xs)
  | .node l r, k, v => if k % 2 == 0 then .node (l.ins (k / 2) v) r else .node l (r.ins (k / 2) v)

private lemma Trie.mem_empty : ∀ d k v : ℕ, (Trie.empty d).mem k v = false
  | 0, _, _ => rfl
  | d + 1, k, v => by
    simp only [Trie.empty, Trie.mem]
    split_ifs <;> exact Trie.mem_empty d _ _

private lemma Trie.mem_ins_self : ∀ (t : Trie) (k x : ℕ), (t.ins k x).mem k x = true
  | .leaf xs, _, x => by simp [Trie.ins, Trie.mem]
  | .node l r, k, x => by
    simp only [Trie.ins]
    split_ifs with h1
    · simp only [Trie.mem, h1, ↓reduceIte, Trie.mem_ins_self]
    · simp only [Trie.mem, h1, Bool.false_eq_true, ↓reduceIte, Trie.mem_ins_self]

private lemma Trie.mem_ins_of_mem : ∀ (t : Trie) (k1 x k2 v : ℕ),
    t.mem k2 v = true → (t.ins k1 x).mem k2 v = true
  | .leaf xs, _, x, _, v, h => by
    simp only [Trie.mem, List.contains_eq_mem, decide_eq_true_eq] at h
    simp only [Trie.ins, Trie.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons]
    exact Or.inr h
  | .node l r, k1, x, k2, v, h => by
    simp only [Trie.ins]
    split_ifs with h1
    · simp only [Trie.mem] at h ⊢
      split_ifs at h ⊢ with h2
      · exact Trie.mem_ins_of_mem l _ _ _ _ h
      · exact h
    · simp only [Trie.mem] at h ⊢
      split_ifs at h ⊢ with h2
      · exact h
      · exact Trie.mem_ins_of_mem r _ _ _ _ h

private lemma Trie.mem_ins_imp : ∀ (t : Trie) (k1 x k2 v : ℕ),
    (t.ins k1 x).mem k2 v = true → v = x ∨ t.mem k2 v = true
  | .leaf xs, _, x, _, v, h => by
    simp only [Trie.ins, Trie.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (by simp [Trie.mem, hmem])
  | .node l r, k1, x, k2, v, h => by
    simp only [Trie.ins] at h
    split_ifs at h with h1
    · simp only [Trie.mem] at h ⊢
      split_ifs at h ⊢ with h2
      · exact Trie.mem_ins_imp l _ _ _ _ h
      · exact Or.inr h
    · simp only [Trie.mem] at h ⊢
      split_ifs at h ⊢ with h2
      · exact Or.inr h
      · exact Trie.mem_ins_imp r _ _ _ _ h

private def TrieInv (t : Trie) (S : List ℕ) : Prop :=
  ∀ v, t.mem v v = true ↔ v ∈ S

private lemma TrieInv_ins {t : Trie} {S : List ℕ} (ht : TrieInv t S) (x : ℕ) :
    TrieInv (t.ins x x) (x :: S) := by
  intro v
  constructor
  · intro h
    rcases Trie.mem_ins_imp t x x v v h with rfl | hm
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x ((ht v).mp hm)
  · intro h
    rcases List.mem_cons.mp h with rfl | hm
    · exact Trie.mem_ins_self t v v
    · exact Trie.mem_ins_of_mem t x x v v ((ht v).mpr hm)

private def UsedInv (u : ℕ) (l : List ℕ) : Prop :=
  ∀ m, u.testBit m = true ↔ m ∈ l

private lemma eq_zero_of_testBit_one {j : ℕ} (h : (1 : ℕ).testBit j = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ k =>
    exfalso
    have hf : (1 : ℕ).testBit (k + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [hf] at h
    exact Bool.noConfusion h

private lemma UsedInv_ins {u : ℕ} {l : List ℕ} (hu : UsedInv u l) (x : ℕ) :
    UsedInv (u ||| (1 <<< x)) (x :: l) := by
  intro m
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro (h | ⟨hle, h1⟩)
    · exact Or.inr ((hu m).mp h)
    · have := eq_zero_of_testBit_one h1; exact Or.inl (by omega)
  · rintro (rfl | hm)
    · right; exact ⟨le_refl m, by simp⟩
    · left; exact (hu m).mpr hm

private def inadmB (u : ℕ) (tr : Trie) (h rh m : ℕ) : Bool :=
  u.testBit m || Nat.gcd m h == 1 || tr.mem (Nat.lcm (radF m) rh) (Nat.lcm (radF m) rh)

private def allInadm (u : ℕ) (tr : Trie) (h rh : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 => inadmB u tr h rh start && allInadm u tr h rh (start + 1) cnt

private lemma inadmB_spec {u h : ℕ} {tr : Trie} {l : List ℕ}
    (hl : l.headD 0 = h) (hh : 0 < h) (hhlt : h < 3721)
    (hu : UsedInv u l) (htr : TrieInv tr (adjRads l))
    {m : ℕ} (hm : 0 < m) (hmlt : m < 3721)
    (hb : inadmB u tr h (radF h) m = true) : ¬ Admissible l m := by
  intro ⟨_, hnotmem, hgcd, hnotrad⟩
  simp only [inadmB, Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with (h1 | h2) | h3
  · exact hnotmem ((hu m).mp h1)
  · rw [hl] at hgcd; omega
  · have hrad : Nat.lcm (radF m) (radF h) = rad (m * l.headD 0) := by
      rw [hl, radF_eq hm hmlt, radF_eq hh hhlt, rad_mul hm hh]
    rw [hrad] at h3
    exact hnotrad ((htr _).mp h3)

private lemma allInadm_spec {u h : ℕ} {tr : Trie} {l : List ℕ}
    (hl : l.headD 0 = h) (hh : 0 < h) (hhlt : h < 3721)
    (hu : UsedInv u l) (htr : TrieInv tr (adjRads l)) :
    ∀ start cnt : ℕ, allInadm u tr h (radF h) start cnt = true →
      ∀ m, start ≤ m → m < start + cnt → 0 < m → m < 3721 → ¬ Admissible l m
  | _, 0, _, _, _, _, _, _ => by omega
  | start, cnt + 1, hb, m, hlo, hhi, hm, hmlt => by
    simp only [allInadm, Bool.and_eq_true] at hb
    by_cases heq : m = start
    · subst heq
      exact inadmB_spec hl hh hhlt hu htr hm hmlt hb.1
    · exact allInadm_spec hl hh hhlt hu htr (start + 1) cnt hb.2 m (by omega) (by omega) hm hmlt

private lemma next_eq_below {l : List ℕ} {h nxt : ℕ} (hl : l.headD 0 = h)
    (h1 : nxt < h) (hadm : Admissible l nxt)
    (hnone : ∀ m, nxt < m → m < h → ¬ Admissible l m) : next l = nxt := by
  unfold next
  have hex : ∃ m, m < l.headD 0 ∧ Admissible l m := ⟨nxt, hl.symm ▸ h1, hadm⟩
  rw [if_pos hex]
  apply le_antisymm
  · apply csSup_le (⟨nxt, hl.symm ▸ h1, hadm⟩ : {m | m < l.headD 0 ∧ Admissible l m}.Nonempty)
    intro m ⟨hm1, hm2⟩
    rw [hl] at hm1
    by_contra hgt
    exact hnone m (by omega) hm1 hm2
  · apply le_csSup ⟨h, fun m hm => by rw [hl] at hm; exact le_of_lt hm.1⟩
    exact ⟨hl.symm ▸ h1, hadm⟩

private lemma next_eq_above {l : List ℕ} {h nxt : ℕ} (hl : l.headD 0 = h)
    (h1 : h < nxt) (hadm : Admissible l nxt)
    (hbelow : ∀ m, m < h → ¬ Admissible l m)
    (hmid : ∀ m, h < m → m < nxt → ¬ Admissible l m) : next l = nxt := by
  unfold next
  have hno : ¬ ∃ m, m < l.headD 0 ∧ Admissible l m := by
    rintro ⟨m, hm1, hm2⟩
    rw [hl] at hm1
    exact hbelow m hm1 hm2
  rw [if_neg hno]
  have hmem : nxt ∈ {m | l.headD 0 < m ∧ Admissible l m} := ⟨hl.symm ▸ h1, hadm⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hs := Nat.sInf_mem (⟨nxt, hmem⟩ : {m | l.headD 0 < m ∧ Admissible l m}.Nonempty)
    have hs1 : h < sInf {m | l.headD 0 < m ∧ Admissible l m} := lt_of_eq_of_lt hl.symm hs.1
    by_contra hlt
    exact hmid _ hs1 (by omega) hs.2

private def stepOK (h u : ℕ) (tr : Trie) (nxt : ℕ) : Bool :=
  let rh := radF h
  let r := Nat.lcm (radF nxt) rh
  0 < nxt && nxt < 3721 && !u.testBit nxt && 1 < Nat.gcd nxt h && !tr.mem r r &&
  if nxt < h then allInadm u tr h rh (nxt + 1) (h - 1 - nxt)
  else h < nxt && allInadm u tr h rh 1 (h - 1) && allInadm u tr h rh (h + 1) (nxt - 1 - h)

private lemma adjRads_cons (x y : ℕ) (ys : List ℕ) :
    adjRads (x :: y :: ys) = rad (x * y) :: adjRads (y :: ys) := rfl

private def runSteps (h u : ℕ) (tr : Trie) : List ℕ → Bool
  | [] => true
  | nxt :: rest =>
    stepOK h u tr nxt &&
      runSteps nxt (u ||| (1 <<< nxt)) (tr.ins (Nat.lcm (radF nxt) (radF h)) (Nat.lcm (radF nxt) (radF h))) rest

private lemma runSteps_spec : ∀ (rest : List ℕ) (k h u : ℕ) (tr : Trie) (ys : List ℕ),
    terms k = h :: ys → 0 < h → h < 3721 →
    UsedInv u (h :: ys) → TrieInv tr (adjRads (h :: ys)) →
    runSteps h u tr rest = true →
    terms (k + rest.length) = rest.reverse ++ (h :: ys)
  | [], k, h, _, _, ys, htk, _, _, _, _, _ => by simpa using htk
  | nxt :: rest, k, h, u, tr, ys, htk, hh, hhlt, hu, htr, hrun => by
    simp only [runSteps, Bool.and_eq_true] at hrun
    have hst := hrun.1
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hst
    have hnxt_pos : 0 < nxt := hst.1.1.1.1.1
    have hnxt_lt : nxt < 3721 := hst.1.1.1.1.2
    have hnxt_unused : nxt ∉ h :: ys := by
      intro hm; have := (hu nxt).mpr hm; rw [hst.1.1.1.2] at this; exact Bool.noConfusion this
    have hgcd : 1 < Nat.gcd nxt h := hst.1.1.2
    have hrad_eq : Nat.lcm (radF nxt) (radF h) = rad (nxt * h) := by
      rw [radF_eq hnxt_pos hnxt_lt, radF_eq hh hhlt, rad_mul hnxt_pos hh]
    have hrad_unused : rad (nxt * h) ∉ adjRads (h :: ys) := by
      intro hm
      have := (htr _).mpr hm
      rw [← hrad_eq, hst.1.2] at this
      exact Bool.noConfusion this
    have hadm : Admissible (h :: ys) nxt := ⟨hnxt_pos, hnxt_unused, hgcd, hrad_unused⟩
    have hnext : next (h :: ys) = nxt := by
      by_cases hlt : nxt < h
      · simp only [hlt, ↓reduceIte] at hst
        exact next_eq_below (h := h) rfl hlt hadm (fun m h1 h2 =>
          allInadm_spec (h := h) rfl hh hhlt hu htr (nxt + 1) (h - 1 - nxt) hst.2 m (by omega) (by omega) (by omega) (by omega))
      · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst
        exact next_eq_above (h := h) rfl hst.2.1.1 hadm
          (fun m hm => by
            by_cases hm0 : m = 0
            · subst hm0; intro ⟨h0, _⟩; omega
            · exact allInadm_spec (h := h) rfl hh hhlt hu htr 1 (h - 1) hst.2.1.2 m (by omega) (by omega) (by omega) (by omega))
          (fun m h1 h2 =>
            allInadm_spec (h := h) rfl hh hhlt hu htr (h + 1) (nxt - 1 - h) hst.2.2 m (by omega) (by omega) (by omega) (by omega))
    have htk1 : terms (k + 1) = nxt :: h :: ys := by
      simp only [terms, htk, hnext]
    have hu' : UsedInv (u ||| (1 <<< nxt)) (nxt :: h :: ys) := UsedInv_ins hu nxt
    have htr' : TrieInv (tr.ins (Nat.lcm (radF nxt) (radF h)) (Nat.lcm (radF nxt) (radF h))) (adjRads (nxt :: h :: ys)) := by
      rw [adjRads_cons, hrad_eq]
      exact TrieInv_ins htr (rad (nxt * h))
    have ih := runSteps_spec rest (k + 1) nxt (u ||| (1 <<< nxt)) _ (h :: ys) htk1 hnxt_pos hnxt_lt hu' htr' hrun.2
    have hlen : k + (nxt :: rest).length = (k + 1) + rest.length := by simp; omega
    rw [hlen, ih]
    simp [List.reverse_cons, List.append_assoc]

private def sc0 : List ℕ := [6, 10, 8, 14, 12, 22, 20, 26, 24, 34, 32, 38, 36, 46, 44, 42, 40, 35, 25, 15, 21, 9, 3, 33, 30, 39, 27, 51, 45, 55, 11, 77, 70, 68, 66, 62, 60, 58, 56, 52, 16, 74, 72, 82, 80, 76, 28, 78, 69, 63, 57, 19, 95, 90, 86, 84, 87, 81, 93, 75, 65, 13, 91, 105, 102, 100, 94, 92, 64, 88, 98, 106, 104, 110, 85, 50, 115, 23, 161, 154, 152, 148, 146, 144, 142, 140, 138, 136, 134, 132, 130, 126, 124, 122, 120, 118, 116, 114, 112, 119, 49, 7, 133, 175, 165, 159, 156, 153, 147, 141, 135, 129, 123, 117, 111, 99, 143, 121, 187, 176, 174, 172, 170, 166, 164, 158, 150, 178, 168, 177, 171, 183, 162, 186, 184, 182, 160, 155, 145, 125, 5, 185, 180, 188, 128, 194, 192, 201, 195, 190, 196, 202, 200, 206, 204, 189, 203, 29, 232, 230, 228, 226, 224, 222, 220, 218, 216, 214, 212, 210, 205, 41, 287, 280, 278, 276, 274, 272, 266, 264, 262, 260, 258, 256, 254, 252, 249, 246, 244, 242, 238, 236, 234, 231, 219, 213, 207, 198, 208, 221, 169, 247, 209, 253, 275, 265, 255, 245, 235, 215, 43, 301, 273, 267, 261, 237, 225, 285, 282, 279, 217, 31, 248, 268, 250, 284, 270, 291, 243, 303, 300, 298, 296, 290, 286, 4, 292, 240, 302, 294, 309, 297, 318, 316, 314, 312, 310, 308, 306, 304, 322, 320, 305, 295, 59, 354, 352, 346, 344, 342, 340, 338, 334, 332, 330, 328, 326, 324, 339, 336, 329, 315, 259, 37, 333, 327, 321, 107, 428, 426, 424, 422, 420, 418, 416, 412, 410, 408, 406, 404, 402, 400, 398, 396, 394, 392, 388, 386, 384, 382]
private def sc1 : List ℕ := [380, 378, 371, 364, 362, 360, 358, 356, 350, 348, 345, 335, 325, 299, 351, 357, 323, 289, 17, 391, 374, 372, 370, 368, 366, 363, 341, 319, 377, 390, 385, 365, 355, 71, 497, 483, 477, 471, 465, 462, 460, 458, 456, 454, 452, 450, 446, 444, 442, 440, 438, 436, 434, 430, 415, 405, 399, 393, 387, 381, 375, 369, 411, 288, 376, 414, 429, 423, 417, 139, 556, 554, 552, 550, 548, 546, 544, 542, 540, 538, 536, 534, 532, 530, 528, 526, 524, 522, 519, 516, 514, 512, 502, 500, 498, 496, 494, 492, 489, 480, 478, 476, 474, 472, 470, 468, 466, 464, 432, 447, 441, 435, 425, 395, 79, 553, 539, 518, 511, 504, 501, 495, 490, 488, 482, 448, 427, 413, 343, 455, 445, 89, 623, 616, 614, 612, 610, 608, 606, 604, 602, 600, 598, 596, 594, 592, 590, 588, 586, 584, 582, 580, 578, 574, 572, 570, 568, 566, 564, 562, 560, 558, 549, 543, 537, 531, 525, 515, 510, 508, 506, 473, 451, 407, 481, 403, 507, 459, 453, 151, 755, 745, 740, 738, 736, 734, 732, 730, 728, 722, 718, 716, 714, 712, 710, 708, 706, 704, 698, 696, 694, 692, 690, 688, 686, 682, 680, 678, 676, 674, 672, 670, 668, 666, 664, 662, 660, 658, 656, 654, 652, 650, 646, 644, 642, 640, 638, 636, 634, 632, 630, 628, 626, 624, 622, 620, 618, 615, 609, 603, 597, 591, 585, 579, 573, 567, 561, 555, 545, 535, 520, 505, 485, 475, 437, 361, 551, 513, 589, 527, 493, 595, 581, 469, 67, 737, 715, 705, 700, 685, 675, 669, 663, 657, 651, 645, 639, 633, 627, 621, 575, 565, 113, 791, 777, 774, 772, 770, 766, 764, 762, 760, 758, 756, 754, 752, 748, 746, 744, 742]
private def sc2 : List ℕ := [726, 724, 702, 687, 681, 648, 699, 693, 679, 665, 655, 635, 625, 695, 605, 517, 484, 583, 53, 689, 637, 611, 559, 533, 697, 629, 703, 684, 711, 576, 717, 239, 956, 954, 952, 950, 948, 946, 944, 942, 940, 938, 936, 934, 932, 930, 928, 926, 924, 922, 920, 918, 916, 914, 912, 910, 908, 906, 904, 902, 898, 896, 894, 892, 890, 888, 886, 884, 878, 876, 874, 872, 870, 868, 866, 864, 862, 860, 858, 856, 854, 852, 850, 848, 846, 844, 842, 840, 838, 836, 834, 832, 830, 828, 826, 824, 822, 820, 818, 816, 814, 812, 806, 804, 802, 800, 795, 790, 788, 786, 784, 782, 780, 778, 776, 792, 781, 759, 753, 750, 723, 486, 741, 735, 707, 101, 808, 798, 796, 794, 768, 747, 729, 771, 765, 731, 799, 47, 893, 855, 849, 843, 837, 831, 825, 819, 813, 807, 801, 789, 783, 725, 667, 529, 713, 775, 785, 720, 835, 815, 805, 763, 749, 721, 103, 927, 921, 915, 909, 903, 897, 891, 885, 880, 869, 803, 671, 649, 767, 793, 61, 976, 974, 972, 966, 964, 962, 960, 958, 882, 873, 867, 861, 847, 833, 875, 865, 845, 895, 179, 1074, 1072, 1070, 1068, 1066, 1064, 1062, 1060, 1058, 1054, 1052, 1050, 1048, 1046, 1044, 1042, 1040, 1038, 1036, 1034, 1032, 1030, 1028, 1026, 1023, 1020, 1018, 1016, 1014, 1011, 1005, 1002, 998, 996, 994, 992, 990, 986, 984, 982, 980, 978, 975, 970, 968, 913, 83, 1079, 1053, 1047, 1041, 1035, 1029, 1017, 999, 993, 987, 981, 969, 963, 957, 951, 945, 939, 933, 900, 879, 293, 1172, 1170, 1168, 1166, 1164, 1162, 1160, 1158, 1156, 1154, 1152, 1150, 1148, 1146, 1144, 1142, 1140, 1138, 1136, 1134, 1132, 1130, 1128, 1126, 1124, 1122, 1120, 1118, 1116, 1114, 1112, 1110]
private def sc3 : List ℕ := [1108, 1106, 1104, 1102, 1100, 1098, 1096, 1094, 1092, 1090, 1088, 1086, 1084, 1082, 1080, 1077, 1071, 1065, 1059, 1056, 1045, 1025, 1015, 1010, 1008, 1006, 1004, 988, 949, 923, 871, 1001, 979, 935, 925, 905, 181, 1267, 1260, 1258, 1256, 1254, 1252, 1250, 1244, 1242, 1240, 1238, 1236, 1234, 1232, 1230, 1228, 1226, 1224, 1222, 1220, 1218, 1216, 1214, 1212, 1210, 1208, 1206, 1204, 1202, 1200, 1198, 1196, 1194, 1192, 1190, 1186, 1184, 1182, 1180, 1178, 1176, 1174, 1078, 1076, 1024, 1022, 1012, 1000, 985, 965, 955, 810, 995, 199, 1393, 1386, 1384, 1382, 1380, 1378, 1376, 1374, 1372, 1366, 1364, 1362, 1360, 1358, 1356, 1354, 1352, 1346, 1344, 1342, 1340, 1338, 1336, 1334, 1332, 1330, 1328, 1326, 1324, 1322, 1320, 1318, 1316, 1314, 1312, 1310, 1308, 1306, 1304, 1302, 1300, 1298, 1294, 1292, 1290, 1288, 1286, 1284, 1282, 1280, 1270, 1268, 1266, 1264, 1262, 1248, 1246, 1239, 1233, 1227, 1221, 1215, 1209, 1203, 1197, 1191, 1188, 1185, 1179, 1173, 1167, 1161, 1155, 1149, 1143, 1137, 1131, 1125, 1119, 1113, 1107, 1101, 1095, 1089, 1083, 1007, 931, 917, 889, 127, 1397, 1375, 1355, 1345, 1335, 1329, 1323, 1317, 1311, 1305, 1299, 1293, 1287, 1281, 1275, 1272, 1263, 1257, 1251, 1245, 1235, 1225, 1205, 1195, 1175, 1165, 1145, 1135, 1115, 1105, 1085, 1075, 1055, 211, 1477, 1463, 1456, 1454, 1452, 1450, 1448, 1446, 1444, 1442, 1440, 1438, 1436, 1434, 1432, 1430, 1428, 1426, 1424, 1422, 1420, 1418, 1416, 1414, 1412, 1410, 1408, 1406, 1404, 1402, 1400, 1398, 1396, 1394, 1390, 1388, 1370, 1368, 1359, 1353, 1347, 1341, 1278, 1276, 1274, 1261, 1183, 1169, 1141, 1127, 1099, 1057, 1043, 973, 959, 137, 1507, 1496, 1494, 1492, 1490, 1488, 1486, 1484, 1482, 1480, 1478, 1476, 1474, 1472, 1466, 1464, 1462, 1460, 1455, 1449, 1443, 1437, 1431, 1425, 1419, 1413, 1407, 1401, 1395]
private def sc4 : List ℕ := [1389, 1383, 1377, 1371, 1365, 1351, 1337, 1309, 1295, 1285, 1265, 1255, 251, 1506, 1504, 1502, 1500, 1498, 1491, 1485, 1479, 1473, 1470, 1468, 1458, 1348, 337, 1685, 1680, 1678, 1676, 1674, 1670, 1668, 1666, 1664, 1662, 1660, 1658, 1656, 1654, 1652, 1650, 1648, 1646, 1644, 1642, 1640, 1638, 1636, 1634, 1632, 1630, 1628, 1626, 1624, 1622, 1620, 1618, 1616, 1614, 1612, 1610, 1608, 1606, 1604, 1602, 1598, 1596, 1594, 1592, 1590, 1588, 1586, 1584, 1582, 1580, 1578, 1576, 1574, 1572, 1570, 1568, 1562, 1560, 1558, 1556, 1554, 1552, 1550, 1548, 1546, 1544, 1542, 1540, 1538, 1536, 1532, 1530, 1528, 1526, 1524, 1522, 1520, 1518, 1516, 1514, 1512, 1510, 1508, 1495, 1475, 1465, 1445, 1435, 1415, 1405, 1385, 1350, 1315, 263, 1841, 1834, 1832, 1830, 1828, 1826, 1824, 1822, 1820, 1818, 1816, 1814, 1812, 1810, 1808, 1806, 1804, 1802, 1798, 1796, 1794, 1792, 1790, 1788, 1786, 1784, 1782, 1780, 1778, 1776, 1774, 1772, 1770, 1768, 1766, 1764, 1762, 1760, 1758, 1756, 1754, 1752, 1750, 1748, 1746, 1744, 1742, 1740, 1738, 1736, 1734, 1732, 1730, 1728, 1726, 1724, 1722, 1720, 1718, 1716, 1714, 1712, 1710, 1708, 1706, 1704, 1702, 1700, 1698, 1696, 1694, 1692, 1684, 1682, 1672, 1661, 1639, 1617, 1611, 1605, 1599, 1593, 1587, 1581, 1575, 1569, 1563, 1557, 1551, 1545, 1539, 1533, 1527, 1521, 1515, 1509, 1503, 1497, 1467, 1461, 1392, 1363, 1269, 1081, 989, 943, 851, 1073, 899, 841, 1189, 779, 817, 1121, 1003, 901, 1037, 1139, 1207, 1241, 73, 1387, 1349, 1273, 1159, 1403, 1357, 1219, 1325, 1505, 1421, 1379, 1253, 1211, 173, 1903, 1892, 1890, 1886, 1884, 1882, 1880, 1878, 1876, 1874, 1872, 1870, 1868, 1866, 1864, 1862, 1860, 1858, 1856, 1854, 1852, 1850, 1848, 1846, 1844, 1842, 1840, 1838, 1836, 1821, 1815, 1809, 1803, 1797, 1791, 1785, 1779, 1773, 1767, 1761, 1755, 1749, 1743, 1737]
private def sc5 : List ℕ := [1731, 1725, 1719, 1713, 1707, 1701, 1695, 1690, 1688, 1686, 1677, 1671, 1665, 1659, 1653, 1647, 1641, 1635, 1629, 1623, 1566, 1564, 1547, 1534, 1469, 1417, 1391, 1339, 1313, 1157, 1027, 1343, 1411, 1513, 1615, 1600, 1585, 1565, 1555, 1535, 1525, 1595, 1573, 1529, 1441, 1331, 1243, 1199, 1177, 1133, 1111, 1067, 97, 1649, 1683, 1689, 1296, 1833, 1827, 1813, 1799, 1771, 1757, 1729, 1703, 1651, 1625, 1645, 1631, 1603, 1589, 1561, 1519, 1457, 1333, 1271, 1147, 961, 1643, 1537, 1247, 1591, 1517, 1369, 1739, 1887, 1881, 1875, 1869, 1863, 1857, 1851, 1845, 1839, 1800, 1765, 1745, 1735, 1715, 1705, 1675, 1655, 331, 1986, 1984, 1982, 1980, 1978, 1976, 1974, 1972, 1970, 1968, 1966, 1964, 1962, 1960, 1958, 1956, 1954, 1952, 1950, 1948, 1946, 1944, 1942, 1940, 1938, 1936, 1934, 1932, 1930, 1928, 1926, 1924, 1922, 1918, 1916, 1914, 1912, 1910, 1908, 1906, 1904, 1902, 1900, 1898, 1896, 1894, 1888, 1829, 1711, 1769, 1885, 1865, 1855, 1835, 1825, 1805, 1795, 1775, 1633, 1541, 1679, 1817, 1501, 1577, 1691, 1843, 1919, 1717, 1751, 1819, 1853, 109, 2071, 2052, 2050, 2046, 2044, 2042, 2040, 2038, 2036, 2034, 2032, 2030, 2028, 2026, 2024, 2022, 2020, 2018, 2016, 2014, 2012, 2010, 2008, 2006, 2004, 2002, 2000, 1996, 1994, 1992, 1990, 1988, 1981, 1967, 1953, 1947, 1941, 1935, 1929, 1923, 1920, 1915, 1905, 1899, 1893, 631, 2524, 2522, 2520, 2518, 2516, 2514, 2512, 2510, 2508, 2506, 2504, 2502, 2500, 2498, 2496, 2494, 2492, 2490, 2488, 2486, 2484, 2482, 2480, 2478, 2476, 2474, 2472, 2470, 2468, 2466, 2464, 2462, 2460, 2458, 2456, 2454, 2452, 2450, 2446, 2444, 2442, 2440, 2438, 2436, 2434, 2432, 2426, 2424, 2422, 2420, 2418, 2416, 2414, 2412, 2410, 2408, 2406, 2404, 2402, 2400, 2398, 2396, 2394, 2392, 2390, 2388, 2386, 2384, 2382, 2380, 2378, 2376, 2374, 2372, 2370, 2368, 2366, 2364, 2362]
private def sc6 : List ℕ := [2360, 2358, 2356, 2354, 2352, 2346, 2344, 2342, 2340, 2338, 2336, 2334, 2332, 2330, 2328, 2326, 2324, 2322, 2320, 2318, 2316, 2314, 2312, 2306, 2304, 2302, 2300, 2298, 2296, 2294, 2292, 2290, 2288, 2286, 2284, 2282, 2280, 2278, 2276, 2274, 2272, 2270, 2268, 2266, 2264, 2262, 2260, 2258, 2256, 2254, 2252, 2250, 2248, 2246, 2244, 2242, 2240, 2238, 2236, 2234, 2232, 2230, 2228, 2226, 2224, 2222, 2220, 2218, 2216, 2214, 2212, 2210, 2206, 2204, 2202, 2200, 2198, 2196, 2194, 2192, 2190, 2188, 2186, 2184, 2182, 2180, 2174, 2172, 2170, 2168, 2166, 2164, 2162, 2160, 2158, 2156, 2154, 2152, 2150, 2148, 2146, 2144, 2142, 2140, 2138, 2136, 2134, 2132, 2130, 2128, 2126, 2124, 2122, 2120, 2118, 2116, 2114, 2112, 2110, 2108, 2106, 2104, 2102, 2100, 2098, 2096, 2094, 2092, 2090, 2088, 2086, 2084, 2082, 2080, 2078, 2076, 2074, 2072, 2070, 2068, 2066, 2064, 2062, 2060, 2055, 2049, 2043, 2037, 2031, 2025, 2019, 2013, 2007, 2001, 1995, 1989, 1983, 1977, 1971, 1965, 1959, 1917, 1911, 1883, 1687, 1673, 1897, 271, 2439, 2433, 2427, 2421, 2415, 2409, 2403, 2397, 2391, 2385, 2379, 2373, 2367, 2361, 2355, 2349, 2343, 2337, 2331, 2325, 2319, 2313, 2307, 2301, 2295, 2289, 2283, 2277, 2271, 2265, 2259, 2253, 2247, 2241, 2235, 2229, 2223, 2217, 2211, 2208, 2199, 2193, 2187, 2181, 2175, 2169, 2163, 2157, 2151, 2145, 2139, 2133, 2127, 2121, 2115, 2109, 2103, 2097, 2091, 2085, 2079, 2073, 2067, 2061, 1998, 1961, 2035, 2015, 2005, 1985, 1975, 1955, 1945, 1925, 1895, 379, 2653, 2639, 2632, 2630, 2628, 2626, 2624, 2622, 2620, 2618, 2616, 2614, 2612, 2610, 2608, 2606, 2604, 2602, 2600, 2598, 2596, 2594, 2592, 2590, 2588, 2586, 2584, 2582, 2580, 2578, 2576, 2574, 2572, 2570, 2568, 2566, 2564, 2562, 2560, 2558, 2556, 2554, 2552, 2546, 2544, 2542, 2540, 2538, 2536, 2534, 2532, 2530, 2528, 2526, 2523, 2517]
private def sc7 : List ℕ := [2511, 2505, 2499, 2493, 2487, 2481, 2475, 2469, 2463, 2457, 2451, 2445, 2435, 2430, 2428, 2350, 2348, 2310, 2308, 2178, 2123, 2101, 2057, 1991, 1969, 1859, 1837, 1793, 1727, 157, 2041, 1963, 1937, 1807, 1781, 2054, 2048, 2634, 2631, 2625, 2619, 2613, 2607, 2601, 2595, 2589, 2583, 2577, 2571, 2565, 2559, 2553, 2550, 2548, 2513, 2485, 2471, 2443, 2429, 2401, 2387, 2365, 2345, 2335, 2315, 2305, 2285, 2275, 2261, 2233, 2219, 2191, 2177, 2149, 2135, 2125, 2105, 2095, 2075, 2065, 2051, 2023, 2009, 1939, 277, 2770, 2768, 2766, 2764, 2762, 2760, 2758, 2756, 2754, 2752, 2750, 2748, 2746, 2744, 2742, 2740, 2738, 2734, 2732, 2730, 2728, 2726, 2724, 2722, 2720, 2718, 2716, 2714, 2712, 2710, 2708, 2706, 2704, 2702, 2700, 2696, 2694, 2692, 2690, 2688, 2685, 2680, 2678, 2676, 2674, 2672, 2670, 2668, 2666, 2664, 2655, 2649, 2643, 2640, 2638, 2636, 2448, 2431, 2405, 2395, 2375, 2299, 2189, 2167, 197, 2561, 2509, 2483, 2353, 2327, 2249, 2197, 2171, 2119, 2093, 2047, 1909, 2185, 2165, 2155, 2045, 409, 2863, 2856, 2854, 2852, 2850, 2848, 2846, 2844, 2842, 2840, 2838, 2836, 2834, 2832, 2830, 2828, 2826, 2824, 2822, 2820, 2818, 2816, 2814, 2812, 2810, 2808, 2806, 2804, 2802, 2800, 2798, 2796, 2794, 2792, 2790, 2788, 2786, 2784, 2782, 2780, 2778, 2776, 2774, 2772, 2765, 2755, 2745, 2739, 2733, 2727, 2721, 2715, 2709, 2703, 2697, 2691, 2682, 2667, 2661, 2658, 2656, 2654, 2652, 2650, 2648, 2646, 2644, 2642, 2176, 2159, 1921, 2147, 2033, 1957, 2369, 2323, 2231, 2425, 2255, 2245, 2225, 2215, 2205, 2195, 439, 3073, 3066, 3064, 3062, 3060, 3058, 3056, 3054, 3052, 3050, 3048, 3046, 3044, 3042, 3038, 3036, 3034, 3032, 3030, 3028, 3026, 3022, 3020, 3018, 3016, 3014, 3012, 3010, 3008, 3006, 3004, 3002, 2998, 2996, 2994, 2992, 2990, 2988, 2986, 2984, 2982, 2980, 2978, 2976, 2974, 2972, 2970, 2968]
private def sc8 : List ℕ := [2966, 2964, 2962, 2960, 2958, 2956, 2954, 2952, 2950, 2948, 2946, 2944, 2942, 2940, 2938, 2936, 2934, 2932, 2930, 2928, 2926, 2924, 2922, 2920, 2918, 2916, 2908, 2906, 2904, 2902, 2900, 2898, 2896, 2894, 2892, 2890, 2886, 2884, 2882, 2880, 2878, 2876, 2874, 2872, 2870, 2868, 2866, 2864, 2862, 2860, 2858, 2736, 2717, 2698, 2686, 2684, 2660, 2641, 2603, 2527, 2413, 2489, 2227, 131, 2751, 2737, 2723, 2681, 2611, 2597, 2569, 2555, 2545, 2535, 2529, 2058, 2056, 108, 2547, 2541, 2519, 2497, 2453, 2321, 2563, 233, 3029, 3003, 2997, 2991, 2985, 2979, 2973, 2967, 2961, 2955, 2949, 2943, 2937, 2931, 2925, 2919, 2913, 2910, 2905, 2895, 2889, 2883, 2877, 2871, 2865, 2859, 2853, 2847, 2841, 2835, 2829, 2823, 2817, 2811, 2805, 2799, 2793, 2787, 2781, 2775, 2769, 2763, 2757, 2679, 2673, 2651, 2629, 2585, 2575, 2525, 2515, 2495, 2465, 2455, 491, 3437, 3423, 3417, 3414, 3412, 3410, 3408, 3406, 3404, 3402, 3398, 3396, 3394, 3392, 3390, 3388, 3386, 3384, 3382, 3380, 3378, 3376, 3374, 3372, 3370, 3368, 3366, 3364, 3362, 3358, 3356, 3354, 3352, 3350, 3348, 3346, 3344, 3342, 3340, 3338, 3336, 3334, 3332, 3326, 3324, 3322, 3320, 3318, 3316, 3314, 3312, 3310, 3308, 3306, 3304, 3302, 3300, 3298, 3296, 3294, 3292, 3290, 3288, 3286, 3284, 3282, 3280, 3278, 3276, 3274, 3272, 3270, 3268, 3266, 3264, 3262, 3260, 3258, 3256, 3254, 3252, 3250, 3248, 3246, 3244, 3242, 3240, 3238, 3236, 3234, 3232, 3230, 3228, 3226, 3224, 3222, 3220, 3218, 3216, 3214, 3212, 3210, 3208, 3206, 3204, 3202, 3200, 3198, 3196, 3194, 3192, 3190, 3188, 3186, 3184, 3182, 3180, 3178, 3176, 3174, 3171, 3165, 3162, 3160, 3158, 3156, 3154, 3152, 3150, 3148, 3146, 3144, 3142, 3140, 3138, 3136, 3134, 3132, 3130, 3128, 3126, 3124, 3122, 3120, 3118, 3116, 3114, 3112, 3110, 3108, 3106, 3104, 3102, 3100, 3098, 3096, 3094, 3092, 3090]
private def sc9 : List ℕ := [3088, 3086, 3084, 3082, 3080, 3074, 3072, 3070, 3068, 3055, 3045, 3040, 3035, 3025, 3005, 2995, 2975, 2965, 2945, 2935, 2915, 2893, 2849, 2827, 2783, 2761, 2695, 2675, 2665, 2645, 2635, 2615, 2605, 521, 3647, 3640, 3638, 3636, 3634, 3632, 3630, 3628, 3626, 3624, 3622, 3620, 3618, 3616, 3614, 3612, 3610, 3608, 3606, 3604, 3602, 3600, 3598, 3596, 3594, 3592, 3590, 3588, 3586, 3584, 3582, 3580, 3578, 3576, 3574, 3572, 3570, 3568, 3566, 3564, 3562, 3560, 3558, 3556, 3554, 3552, 3550, 3548, 3546, 3544, 3542, 3540, 3538, 3536, 3534, 3532, 3530, 3528, 3526, 3524, 3522, 3520, 3518, 3516, 3514, 3512, 3510, 3508, 3506, 3504, 3502, 3500, 3494, 3492, 3490, 3488, 3486, 3484, 3482, 3480, 3478, 3476, 3474, 3472, 3470, 3468, 3466, 3464, 3462, 3460, 3458, 3456, 3454, 3452, 3450, 3448, 3446, 3444, 3442, 3440, 3438, 3436, 3434, 3432, 3426, 3424, 3422, 3420, 3418, 3416, 3409, 3395, 3385, 3365, 3360, 3355, 3345, 3339, 3333, 3327, 3321, 3315, 3309, 3303, 3297, 3291, 3285, 3279, 3273, 3267, 3261, 3255, 3249, 3243, 3237, 3231, 3225, 3219, 3213, 3207, 3201, 3195, 3189, 3183, 3177, 3159, 3153, 3147, 3141, 3135, 3129, 3123, 3117, 3111, 3105, 3099, 3093, 3087, 3081, 3078, 3076, 3024, 3017, 2989, 2947, 2933, 2912, 2899, 2873, 2839, 2771, 2669, 2567, 2533, 2363, 2329, 2907, 2901, 2637, 96, 3009, 3000, 2914, 2888, 2869, 2831, 149, 3427, 3381]

private def allSteps : List ℕ := sc0 ++ sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 ++ sc7 ++ sc8 ++ sc9

private def initTrie : Trie := (Trie.empty 8).ins 2 2

private theorem run_all_ok : runSteps 2 6 initTrie allSteps = true := by
  decide +kernel

private lemma terms_length : ∀ k : ℕ, (terms k).length = k + 2
  | 0 => rfl
  | k + 1 => by simp [terms, terms_length k]

private lemma reverse_getD_add : ∀ d k i : ℕ, i < (terms k).length →
    (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0
  | 0, _, _, _ => rfl
  | d + 1, k, i, hi => by
    have hstep : (terms (k + d + 1)).reverse.getD i 0 = (terms (k + d)).reverse.getD i 0 := by
      simp only [terms, List.reverse_cons]
      have hlen : i < (terms (k + d)).reverse.length := by
        rw [List.length_reverse, terms_length]; rw [terms_length] at hi; omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
          List.getD_eq_getElem _ _ hlen, List.getElem_append_left hlen]
    calc (terms (k + (d + 1))).reverse.getD i 0
        = (terms (k + d + 1)).reverse.getD i 0 := by rw [Nat.add_assoc]
      _ = (terms (k + d)).reverse.getD i 0 := hstep
      _ = (terms k).reverse.getD i 0 := reverse_getD_add d k i hi

private lemma terms_final : terms allSteps.length = allSteps.reverse ++ [2, 1] := by
  have hu0 : UsedInv 6 [2, 1] := by
    intro m
    by_cases hm : m < 4
    · interval_cases m <;> decide
    · constructor
      · intro h
        have hf : (6 : ℕ).testBit m = false := Nat.testBit_lt_two_pow (by
          have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
        rw [hf] at h; exact Bool.noConfusion h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have htr0 : TrieInv initTrie (adjRads [2, 1]) := by
    have hadj : adjRads [2, 1] = [2] := by
      change [rad (2 * 1)] = [2]
      rw [← radF_eq (by omega) (by omega)]
      decide
    rw [hadj]
    have hemp : TrieInv (Trie.empty 8) [] := by
      intro v; simp [Trie.mem_empty]
    exact TrieInv_ins hemp 2
  simpa using runSteps_spec allSteps 0 2 6 initTrie [1] rfl (by omega) (by omega) hu0 htr0 run_all_ok

private def fullSeq : List ℕ := [1, 2] ++ allSteps

private def posTab : List (ℕ × ℕ) := [(2, 2), (3, 25), (5, 143), (7, 104), (11, 33), (13, 64), (17, 321), (19, 54), (23, 80), (29, 160), (31, 224), (37, 276), (41, 174), (43, 213), (47, 740), (53, 621), (59, 257), (61, 783), (67, 567), (71, 336), (73, 1444), (79, 417), (83, 849), (89, 434), (97, 1555), (101, 728), (103, 767), (107, 280), (109, 1677), (113, 585), (127, 1083), (131, 2466), (137, 1173), (139, 372), (149, 2923)]

private theorem pos_ok : ∀ p < 151, p.Prime →
    ∃ n, posTab.lookup p = some n ∧ 1 ≤ n ∧ n ≤ allSteps.length ∧ fullSeq.getD (n - 1) 0 = p := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a394416_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp
  obtain ⟨n, _, hn1, hnK, hget⟩ := pos_ok p (by omega) hp
  refine ⟨n, hn1, ?_⟩
  unfold a
  have hd : n + (allSteps.length - n) = allSteps.length := by omega
  have hhi : n - 1 < (terms n).length := by rw [terms_length]; omega
  have hpref := reverse_getD_add (allSteps.length - n) n (n - 1) hhi
  rw [hd, terms_final] at hpref
  rw [← hpref]
  have hrev : (allSteps.reverse ++ [2, 1]).reverse = fullSeq := by
    simp [fullSeq]
  rw [hrev]
  exact hget
