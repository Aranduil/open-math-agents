import OMAReductions.R_operator_b_positivity_jack_characters_R1

-- Proof of operator-b-positivity-jack-characters.R1.H1
-- For every M : Nat and all-ones partition mu = 1^M, Delta_{1^M}(alpha) acts on every
-- degree-N power-sum basis element p_nu by the alpha-independent falling-factorial scalar
-- Nat.descFactorial N M. We construct explicit b-independent nonnegative-integer diagonal
-- coefficients a(M, k, I) : Nat (supported on k >= M) by induction on M such that
-- sum_{k <= N} sum_{I : Partition k} a(M, k, I) * heisenbergTerm I I nu tau
--   = Nat.descFactorial N M * basisVec nu tau.

open OMA.S_operator_b_positivity_jack_characters BigOperators

private lemma all_ones_parts {M : ℕ} (mu : Nat.Partition M) (h : ∀ r ∈ mu.parts, r = 1) :
    mu.parts = Multiset.replicate M 1 := by
  have h1 : mu.parts = Multiset.replicate (Multiset.card mu.parts) 1 := by
    rw [Multiset.eq_replicate]
    exact ⟨rfl, h⟩
  have hsum : mu.parts.sum = M := mu.parts_sum
  rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  rw [h1, hsum]

private def onePart (N : ℕ) : Nat.Partition N where
  parts := Multiset.replicate N 1
  parts_pos := fun hx => by
    have := Multiset.eq_of_mem_replicate hx
    omega
  parts_sum := by simp

private lemma zPart_onePart (N : ℕ) : zPart (onePart N) = Nat.factorial N := by
  unfold zPart onePart
  dsimp only
  cases N with
  | zero =>
    simp
  | succ n =>
    have hfin : (Multiset.replicate (n + 1) 1).toFinset = {1} := by
      rw [Multiset.toFinset_replicate]
      simp
    rw [hfin, Finset.prod_singleton, Multiset.count_replicate_self, one_pow, one_mul]

private lemma pHat_all_ones_hallInner {M N : ℕ} (mu : Nat.Partition M) (h : ∀ r ∈ mu.parts, r = 1)
    (α : ℚ) (J : Nat.Partition N → Nat.Partition N → ℚ) (hJ : IsJackFamily N α J)
    (lam : Nat.Partition N) :
    (1 / (Nat.factorial N : ℚ)) * hallInner (pHatComponent mu N) (J lam) =
      (Nat.descFactorial N M : ℚ) := by
  have hmu : mu.parts = Multiset.replicate M 1 := all_ones_parts mu h
  by_cases hMN : M ≤ N
  · have hparts : mu.parts + Multiset.replicate (N - M) 1 = (onePart N).parts := by
      rw [hmu, onePart]
      dsimp only
      rw [← Multiset.replicate_add]
      congr 1
      omega
    have hsum : hallInner (pHatComponent mu N) (J lam) =
        pHatComponent mu N (onePart N) * J lam (onePart N) * (zPart (onePart N) : ℚ) := by
      unfold hallInner
      rw [Finset.sum_eq_single (onePart N)]
      · intro nu _ hne
        have hp0 : pHatComponent mu N nu = 0 := by
          unfold pHatComponent
          rw [if_neg]
          intro hc
          apply hne
          exact Nat.Partition.ext (hc.2.trans hparts)
        simp [hp0]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    have hpVal : pHatComponent mu N (onePart N) =
        (Nat.factorial N : ℚ) / (Nat.factorial (N - M) : ℚ) := by
      unfold pHatComponent
      rw [if_pos ⟨hMN, hparts.symm⟩]
    have hJVal : J lam (onePart N) = 1 :=
      hJ.2.2 lam (onePart N) (fun r hr => Multiset.eq_of_mem_replicate hr)
    rw [hpVal, hJVal, zPart_onePart N, mul_one]
    have hNfac : (Nat.factorial N : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero N
    have hNMfac : (Nat.factorial (N - M) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (N - M)
    have hdesc_nat : Nat.descFactorial N M * Nat.factorial (N - M) = Nat.factorial N := by
      clear hNMfac hNfac hJVal hpVal hsum hparts hmu h hJ lam mu α J
      induction M with
      | zero => simp
      | succ m ih =>
        have hsub : N - m = (N - (m + 1)) + 1 := by omega
        calc Nat.descFactorial N (m + 1) * Nat.factorial (N - (m + 1))
          _ = (N - m) * Nat.descFactorial N m * Nat.factorial (N - (m + 1)) := by rw [Nat.descFactorial_succ]
          _ = Nat.descFactorial N m * ((N - m) * Nat.factorial (N - (m + 1))) := by ring
          _ = Nat.descFactorial N m * Nat.factorial (N - m) := by rw [hsub, Nat.factorial_succ]
          _ = Nat.factorial N := ih (by omega)
    have hdesc : (Nat.descFactorial N M : ℚ) * (Nat.factorial (N - M) : ℚ) = (Nat.factorial N : ℚ) := by
      exact_mod_cast hdesc_nat
    field_simp [hNfac, hNMfac]
    linarith
  · have hsum0 : hallInner (pHatComponent mu N) (J lam) = 0 := by
      unfold hallInner
      refine Finset.sum_eq_zero fun nu _ => ?_
      have hp0 : pHatComponent mu N nu = 0 := by
        unfold pHatComponent
        rw [if_neg]
        intro hc
        exact hMN hc.1
      simp [hp0]
    rw [hsum0, mul_zero]
    have hdesc0 : Nat.descFactorial N M = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [hdesc0]

private lemma heisenberg_diag_off {k N : ℕ} (I : Nat.Partition k) (nu tau : Nat.Partition N)
    (hne : tau.parts ≠ nu.parts) :
    heisenbergTerm I I nu tau = 0 := by
  unfold heisenbergTerm
  rw [if_neg]
  intro hc
  apply hne
  rw [hc.2, Multiset.sub_add_cancel hc.1]

private lemma heisenberg_diag_self_step {k N : ℕ} (I : Nat.Partition k) (nu : Nat.Partition N)
    (r : ℕ) (hr : 0 < r) :
    (r : ℚ) * ((nu.parts.count r - I.parts.count r : ℕ) : ℚ) * heisenbergTerm I I nu nu =
      heisenbergTerm (k := k + r)
        ⟨I.parts + {r},
          fun hx => by
            rcases Multiset.mem_add.mp hx with hxI | hxr
            · exact I.parts_pos hxI
            · simp only [Multiset.mem_singleton] at hxr; omega,
          by simp [I.parts_sum]⟩
        ⟨I.parts + {r},
          fun hx => by
            rcases Multiset.mem_add.mp hx with hxI | hxr
            · exact I.parts_pos hxI
            · simp only [Multiset.mem_singleton] at hxr; omega,
          by simp [I.parts_sum]⟩
        nu nu := by
  set J : Nat.Partition (k + r) :=
    ⟨I.parts + {r},
      fun hx => by
        rcases Multiset.mem_add.mp hx with hxI | hxr
        · exact I.parts_pos hxI
        · simp only [Multiset.mem_singleton] at hxr; omega,
      by simp [I.parts_sum]⟩
  by_cases hle : I.parts ≤ nu.parts
  · by_cases hlt : I.parts.count r < nu.parts.count r
    · have hJle : J.parts ≤ nu.parts := by
        rw [Multiset.le_iff_count]
        intro s
        by_cases hsr : s = r
        · subst hsr
          simp only [J, Multiset.count_add, Multiset.count_singleton_self]
          omega
        · simp only [J, Multiset.count_add, Multiset.count_singleton, if_neg hsr, add_zero]
          exact Multiset.le_iff_count.mp hle s
      have hIeq : (nu.parts - I.parts) + I.parts = nu.parts := Multiset.sub_add_cancel hle
      have hJeq : (nu.parts - J.parts) + J.parts = nu.parts := Multiset.sub_add_cancel hJle
      unfold heisenbergTerm
      rw [if_pos ⟨hle, hIeq.symm⟩, if_pos ⟨hJle, hJeq.symm⟩]
      have hJfin : J.parts.toFinset = insert r I.parts.toFinset := by
        ext s
        simp [J, Multiset.mem_toFinset]
      rw [hJfin]
      by_cases hrI : r ∈ I.parts.toFinset
      · rw [Finset.insert_eq_of_mem hrI]
        rw [← Finset.mul_prod_erase _ _ hrI, ← Finset.mul_prod_erase _ _ hrI]
        have hrest : ∏ s ∈ I.parts.toFinset.erase r,
            (s : ℚ) ^ (J.parts.count s) * (Nat.descFactorial (nu.parts.count s) (J.parts.count s) : ℚ) =
            ∏ s ∈ I.parts.toFinset.erase r,
            (s : ℚ) ^ (I.parts.count s) * (Nat.descFactorial (nu.parts.count s) (I.parts.count s) : ℚ) := by
          refine Finset.prod_congr rfl fun s hs => ?_
          have hsr : s ≠ r := Finset.ne_of_mem_erase hs
          simp [J, Multiset.count_add, Multiset.count_singleton, hsr]
        rw [hrest]
        have hcr : J.parts.count r = I.parts.count r + 1 := by
          simp [J, Multiset.count_add, Multiset.count_singleton_self]
        rw [hcr, pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
        ring
      · rw [Finset.prod_insert hrI]
        have hrest : ∏ s ∈ I.parts.toFinset,
            (s : ℚ) ^ (J.parts.count s) * (Nat.descFactorial (nu.parts.count s) (J.parts.count s) : ℚ) =
            ∏ s ∈ I.parts.toFinset,
            (s : ℚ) ^ (I.parts.count s) * (Nat.descFactorial (nu.parts.count s) (I.parts.count s) : ℚ) := by
          refine Finset.prod_congr rfl fun s hs => ?_
          have hsr : s ≠ r := fun h => hrI (h ▸ hs)
          simp [J, Multiset.count_add, Multiset.count_singleton, hsr]
        rw [hrest]
        have h0 : I.parts.count r = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hrI)
        have hcr : J.parts.count r = 1 := by
          simp [J, Multiset.count_add, Multiset.count_singleton_self, h0]
        rw [hcr, h0, Nat.sub_zero, pow_one, Nat.descFactorial_one]
    · have hsub0 : nu.parts.count r - I.parts.count r = 0 := by omega
      have hJnot : ¬ J.parts ≤ nu.parts := by
        intro hJle
        have := Multiset.le_iff_count.mp hJle r
        simp only [J, Multiset.count_add, Multiset.count_singleton_self] at this
        omega
      have hH0 : heisenbergTerm J J nu nu = 0 := by unfold heisenbergTerm; rw [if_neg (fun h => hJnot h.1)]
      rw [hH0, hsub0]; simp
  · have hJnot : ¬ J.parts ≤ nu.parts := by
      intro hJle
      apply hle
      exact le_trans (by simp [J]) hJle
    unfold heisenbergTerm
    rw [if_neg (fun h => hle h.1), if_neg (fun h => hJnot h.1)]
    ring

private def erasePart {k : ℕ} (J : Nat.Partition k) (r : ℕ) (hr : r ∈ J.parts) :
    Nat.Partition (k - r) where
  parts := J.parts.erase r
  parts_pos := fun hx => J.parts_pos (Multiset.mem_of_mem_erase hx)
  parts_sum := by
    have h1 := Multiset.sum_erase hr
    have h2 := J.parts_sum
    omega

private def diagCoeff : ℕ → ∀ k : ℕ, Nat.Partition k → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | M + 1, k, J =>
      (k - M) * diagCoeff M k J +
        ∑ r ∈ J.parts.toFinset.attach,
          diagCoeff M (k - r.1) (erasePart J r.1 (Multiset.mem_toFinset.mp r.2))

private lemma diagCoeff_eq_zero_of_lt : ∀ (M k : ℕ) (J : Nat.Partition k), k < M → diagCoeff M k J = 0
  | 0, _, _, h => by omega
  | M + 1, k, J, h => by
    unfold diagCoeff
    have h1 : k - M = 0 := by omega
    rw [h1, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hrpos : 0 < r.1 := J.parts_pos (Multiset.mem_toFinset.mp r.2)
    have hrle : r.1 ≤ k := by simpa [J.parts_sum] using Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp r.2)
    exact diagCoeff_eq_zero_of_lt M (k - r.1) _ (by omega)

private lemma diagCoeff_eval (M : ℕ) :
    ∀ (N : ℕ) (nu : Nat.Partition N),
      ∑ k ∈ Finset.range (N + 1), ∑ I : Nat.Partition k,
        (diagCoeff M k I : ℚ) * heisenbergTerm I I nu nu = (Nat.descFactorial N M : ℚ) := by
  induction M with
  | zero =>
    intro N nu
    rw [Finset.sum_eq_single 0]
    · have huniq : ∀ I : Nat.Partition 0, I = onePart 0 := fun I => by
        ext
        have hsum : I.parts.sum = 0 := I.parts_sum
        have hempty : I.parts = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hpos : 0 < x := I.parts_pos hx
          have hle : x ≤ I.parts.sum := Multiset.le_sum_of_mem hx
          omega
        simp [onePart, hempty]
      rw [Finset.sum_eq_single (onePart 0)]
      · unfold diagCoeff heisenbergTerm onePart
        simp
      · intro I _ hne; exact absurd (huniq I) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro k _ hk
      refine Finset.sum_eq_zero fun I _ => ?_
      cases k with
      | zero => exact absurd rfl hk
      | succ k' => simp [diagCoeff]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot
  | succ M ih =>
    intro N nu
    by_cases hMN : M ≤ N
    · have hdesc : (Nat.descFactorial N (M + 1) : ℚ) =
          ((N - M : ℕ) : ℚ) * (Nat.descFactorial N M : ℚ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul]
      rw [hdesc, ← ih N nu, Finset.mul_sum]
      -- Split each (N - M) * a(M, k, I) * H(I, I) = (k - M) * a * H + (N - k) * a * H
      have hsplit : ∀ k ∈ Finset.range (N + 1),
          ((N - M : ℕ) : ℚ) * ∑ I : Nat.Partition k, (diagCoeff M k I : ℚ) * heisenbergTerm I I nu nu =
          (∑ I : Nat.Partition k, ((k - M : ℕ) : ℚ) * (diagCoeff M k I : ℚ) * heisenbergTerm I I nu nu) +
          (∑ I : Nat.Partition k, (diagCoeff M k I : ℚ) *
            ∑ r ∈ nu.parts.toFinset, (r : ℚ) * ((nu.parts.count r - I.parts.count r : ℕ) : ℚ) *
              heisenbergTerm I I nu nu) := by
        intro k hk
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hkM : k < M
        · have ha0 : diagCoeff M k I = 0 := diagCoeff_eq_zero_of_lt M k I hkM
          simp [ha0]
        · push_neg at hkM
          by_cases hle : I.parts ≤ nu.parts
          · have hNk : ((N - k : ℕ) : ℚ) =
                ∑ r ∈ nu.parts.toFinset, (r : ℚ) * ((nu.parts.count r - I.parts.count r : ℕ) : ℚ) := by
              have hnat : N - k = ∑ r ∈ nu.parts.toFinset, r * (nu.parts.count r - I.parts.count r) := by
                have hmsum : ∀ s : Multiset ℕ, s.sum = ∑ r ∈ s.toFinset, r * s.count r := by
                  intro s
                  induction s using Multiset.induction_on with
                  | empty => simp
                  | cons a t iht =>
                    rw [Multiset.sum_cons, iht, Multiset.toFinset_cons]
                    by_cases hat : a ∈ t.toFinset
                    · rw [Finset.insert_eq_of_mem hat, ← Finset.add_sum_erase _ _ hat, ← Finset.add_sum_erase _ _ hat]
                      have hrest : ∑ r ∈ t.toFinset.erase a, r * Multiset.count r (a ::ₘ t) =
                          ∑ r ∈ t.toFinset.erase a, r * Multiset.count r t := by
                        refine Finset.sum_congr rfl fun r hr => ?_
                        have hra : r ≠ a := Finset.ne_of_mem_erase hr
                        simp [Multiset.count_cons_of_ne hra]
                      rw [hrest, Multiset.count_cons_self]
                      ring
                    · rw [Finset.sum_insert hat]
                      have ha0 : Multiset.count a t = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hat)
                      have hrest : ∑ r ∈ t.toFinset, r * Multiset.count r (a ::ₘ t) =
                          ∑ r ∈ t.toFinset, r * Multiset.count r t := by
                        refine Finset.sum_congr rfl fun r hr => ?_
                        have hra : r ≠ a := fun h => hat (h ▸ hr)
                        simp [Multiset.count_cons_of_ne hra]
                      rw [hrest, Multiset.count_cons_self, ha0]
                      ring
                have hNsum : N = ∑ r ∈ nu.parts.toFinset, r * nu.parts.count r :=
                  nu.parts_sum.symm.trans (hmsum nu.parts)
                have hksum : k = ∑ r ∈ nu.parts.toFinset, r * I.parts.count r := by
                  have h1 : k = ∑ r ∈ I.parts.toFinset, r * I.parts.count r :=
                    I.parts_sum.symm.trans (hmsum I.parts)
                  trans (∑ r ∈ I.parts.toFinset, r * I.parts.count r)
                  · exact h1
                  · have hsub : I.parts.toFinset ⊆ nu.parts.toFinset := by
                      intro r hr
                      rw [Multiset.mem_toFinset] at hr ⊢
                      exact Multiset.subset_of_le hle hr
                    exact Finset.sum_subset hsub fun r _ hr => by
                      have : I.parts.count r = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hr)
                      simp [this]
                have hadd : (∑ r ∈ nu.parts.toFinset, r * (nu.parts.count r - I.parts.count r)) +
                    (∑ r ∈ nu.parts.toFinset, r * I.parts.count r) =
                    ∑ r ∈ nu.parts.toFinset, r * nu.parts.count r := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  have hcle : I.parts.count r ≤ nu.parts.count r := Multiset.le_iff_count.mp hle r
                  rw [← mul_add, Nat.sub_add_cancel hcle]
                omega
              exact_mod_cast hnat
            have hNM_split : ((N - M : ℕ) : ℚ) = ((k - M : ℕ) : ℚ) + ((N - k : ℕ) : ℚ) := by
              have : N - M = (k - M) + (N - k) := by omega
              exact_mod_cast this
            rw [← Finset.sum_mul, ← hNk, hNM_split]
            ring
          · have hH0 : heisenbergTerm I I nu nu = 0 := by
              unfold heisenbergTerm
              rw [if_neg (fun h => hle h.1)]
            simp [hH0]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      -- Now match the RHS expansion of diagCoeff (M + 1)
      have hrhs :
          ∑ k ∈ Finset.range (N + 1), ∑ J : Nat.Partition k, (diagCoeff (M + 1) k J : ℚ) * heisenbergTerm J J nu nu =
          (∑ k ∈ Finset.range (N + 1), ∑ J : Nat.Partition k,
            ((k - M : ℕ) : ℚ) * (diagCoeff M k J : ℚ) * heisenbergTerm J J nu nu) +
          (∑ k ∈ Finset.range (N + 1), ∑ J : Nat.Partition k,
            (∑ r ∈ J.parts.toFinset.attach,
              (diagCoeff M (k - r.1) (erasePart J r.1 (Multiset.mem_toFinset.mp r.2)) : ℚ)) *
              heisenbergTerm J J nu nu) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [diagCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
        ring
      rw [hrhs]
      congr 1
      -- Reindex the second double sum via (k, I, r) <-> (k + r, I + {r}, r)
      have hstep_sum :
          (∑ k ∈ Finset.range (N + 1), ∑ I : Nat.Partition k,
            (diagCoeff M k I : ℚ) *
              ∑ r ∈ nu.parts.toFinset,
                (r : ℚ) * ((nu.parts.count r - I.parts.count r : ℕ) : ℚ) * heisenbergTerm I I nu nu) =
          ∑ k ∈ Finset.range (N + 1), ∑ J : Nat.Partition k,
            ∑ r ∈ J.parts.toFinset.attach,
              (diagCoeff M (k - r.1) (erasePart J r.1 (Multiset.mem_toFinset.mp r.2)) : ℚ) *
                heisenbergTerm J J nu nu := by
        -- Rewrite left side using heisenberg_diag_self_step and sum over sigma type
        have hLHS_rew :
            (∑ k ∈ Finset.range (N + 1), ∑ I : Nat.Partition k,
              (diagCoeff M k I : ℚ) *
                ∑ r ∈ nu.parts.toFinset,
                  (r : ℚ) * ((nu.parts.count r - I.parts.count r : ℕ) : ℚ) * heisenbergTerm I I nu nu) =
            ∑ k ∈ Finset.range (N + 1), ∑ I : Nat.Partition k, ∑ r ∈ nu.parts.toFinset.attach,
              (diagCoeff M k I : ℚ) *
                heisenbergTerm (k := k + r.1)
                  ⟨I.parts + {r.1},
                    fun hx => by
                      rcases Multiset.mem_add.mp hx with hxI | hxr
                      · exact I.parts_pos hxI
                      · simp only [Multiset.mem_singleton] at hxr
                        exact hxr ▸ nu.parts_pos (Multiset.mem_toFinset.mp r.2),
                    by simp [I.parts_sum]⟩
                  ⟨I.parts + {r.1},
                    fun hx => by
                      rcases Multiset.mem_add.mp hx with hxI | hxr
                      · exact I.parts_pos hxI
                      · simp only [Multiset.mem_singleton] at hxr
                        exact hxr ▸ nu.parts_pos (Multiset.mem_toFinset.mp r.2),
                    by simp [I.parts_sum]⟩
                  nu nu := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_attach nu.parts.toFinset]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [heisenberg_diag_self_step I nu r.1 (nu.parts_pos (Multiset.mem_toFinset.mp r.2))]
        rw [hLHS_rew]
        -- Use a clean Finset.sum_bij_ne_zero on Finset.sigma of Finset.sigma!
        let S1 := ((Finset.range (N + 1)).sigma fun k =>
          (Finset.univ : Finset (Nat.Partition k))).sigma fun p => nu.parts.toFinset
        let S2 := ((Finset.range (N + 1)).sigma fun k =>
          (Finset.univ : Finset (Nat.Partition k))).sigma fun p => p.2.parts.toFinset
        have hS1 :
            (∑ k ∈ Finset.range (N + 1), ∑ I : Nat.Partition k, ∑ r ∈ nu.parts.toFinset.attach,
              (diagCoeff M k I : ℚ) *
                heisenbergTerm (k := k + r.1)
                  ⟨I.parts + {r.1},
                    fun hx => by
                      rcases Multiset.mem_add.mp hx with hxI | hxr
                      · exact I.parts_pos hxI
                      · simp only [Multiset.mem_singleton] at hxr
                        exact hxr ▸ nu.parts_pos (Multiset.mem_toFinset.mp r.2),
                    by simp [I.parts_sum]⟩
                  ⟨I.parts + {r.1},
                    fun hx => by
                      rcases Multiset.mem_add.mp hx with hxI | hxr
                      · exact I.parts_pos hxI
                      · simp only [Multiset.mem_singleton] at hxr
                        exact hxr ▸ nu.parts_pos (Multiset.mem_toFinset.mp r.2),
                    by simp [I.parts_sum]⟩
                  nu nu) =
            ∑ x ∈ S1,
              if hr : 0 < x.2 then
                (diagCoeff M x.1.1 x.1.2 : ℚ) *
                  heisenbergTerm (k := x.1.1 + x.2)
                    ⟨x.1.2.parts + {x.2},
                      fun hx => by
                        rcases Multiset.mem_add.mp hx with hxI | hxr
                        · exact x.1.2.parts_pos hxI
                        · simp only [Multiset.mem_singleton] at hxr; omega,
                      by simp [x.1.2.parts_sum]⟩
                    ⟨x.1.2.parts + {x.2},
                      fun hx => by
                        rcases Multiset.mem_add.mp hx with hxI | hxr
                        · exact x.1.2.parts_pos hxI
                        · simp only [Multiset.mem_singleton] at hxr; omega,
                      by simp [x.1.2.parts_sum]⟩
                    nu nu
              else 0 := by
          simp only [S1, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_attach nu.parts.toFinset]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : 0 < r.1 := nu.parts_pos (Multiset.mem_toFinset.mp r.2)
          simp [hr]
        have hS2 :
            (∑ k ∈ Finset.range (N + 1), ∑ J : Nat.Partition k,
              ∑ r ∈ J.parts.toFinset.attach,
                (diagCoeff M (k - r.1) (erasePart J r.1 (Multiset.mem_toFinset.mp r.2)) : ℚ) *
                  heisenbergTerm J J nu nu) =
            ∑ y ∈ S2,
              if hr : y.2 ∈ y.1.2.parts then
                (diagCoeff M (y.1.1 - y.2) (erasePart y.1.2 y.2 hr) : ℚ) *
                  heisenbergTerm y.1.2 y.1.2 nu nu
              else 0 := by
          simp only [S2, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.sum_attach J.parts.toFinset]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : r.1 ∈ J.parts := Multiset.mem_toFinset.mp r.2
          simp [hr]
        rw [hS1, hS2]
        refine Finset.sum_bij_ne_zero
          (fun x hx hne =>
            ⟨⟨x.1.1 + x.2, ⟨x.1.2.parts + {x.2},
              fun hmem => by
                rcases Multiset.mem_add.mp hmem with hxI | hxr
                · exact x.1.2.parts_pos hxI
                · simp only [Multiset.mem_singleton] at hxr
                  have hr : x.2 ∈ nu.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
                  exact hxr ▸ nu.parts_pos hr,
              by simp [x.1.2.parts_sum]⟩⟩, x.2⟩)
          ?_ ?_ ?_ ?_
        · intro x hx hne
          have hxr : x.2 ∈ nu.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
          have hrpos : 0 < x.2 := nu.parts_pos hxr
          simp only [hrpos, ↓reduceDIte] at hne
          let J0 : Nat.Partition (x.1.1 + x.2) :=
            ⟨x.1.2.parts + {x.2},
              fun hx => by
                rcases Multiset.mem_add.mp hx with hxI | hxr
                · exact x.1.2.parts_pos hxI
                · simp only [Multiset.mem_singleton] at hxr; omega,
              by simp [x.1.2.parts_sum]⟩
          have hHne : heisenbergTerm J0 J0 nu nu ≠ 0 := by
            intro h0; exact hne (by simp [J0, h0])
          have hle : x.1.2.parts + {x.2} ≤ nu.parts := by
            by_contra hnot
            apply hHne
            unfold heisenbergTerm
            rw [if_neg (fun h => hnot h.1)]
          have hsumle : x.1.1 + x.2 ≤ N := by
            have h1 := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
            rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, x.1.2.parts_sum, nu.parts_sum] at h1
            omega
          simp only [S2, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, true_and,
            Multiset.mem_toFinset]
          exact ⟨⟨by omega, trivial⟩, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))⟩
        · intro x1 hx1 hne1 x2 hx2 hne2 heq
          have hr : x1.2 = x2.2 := congrArg Sigma.snd heq
          have hk : x1.1.1 + x1.2 = x2.1.1 + x2.2 := by
            have h1 := congrArg Sigma.fst heq
            exact congrArg Sigma.fst h1
          have hk' : x1.1.1 = x2.1.1 := by omega
          have hp : x1.1.2.parts + {x1.2} = x2.1.2.parts + {x2.2} := by
            have h1 := congrArg Sigma.fst heq
            have h2 := congrArg (fun p : (k : ℕ) × Nat.Partition k => p.2.parts) h1
            exact h2
          rw [hr] at hp
          have hp' : x1.1.2.parts = x2.1.2.parts := add_right_cancel hp
          cases x1 with
          | mk p1 r1 =>
            cases x2 with
            | mk p2 r2 =>
              cases p1 with
              | mk k1 I1 =>
                cases p2 with
                | mk k2 I2 =>
                  dsimp at hr hk' hp'
                  subst hr; subst hk'
                  have hI : I1 = I2 := Nat.Partition.ext hp'
                  subst hI
                  rfl
        · intro y hy hne
          have hyr : y.2 ∈ y.1.2.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hy).2
          simp only [hyr, ↓reduceDIte] at hne
          have hHne : heisenbergTerm y.1.2 y.1.2 nu nu ≠ 0 := by
            intro h0; exact hne (by simp [h0])
          have hle : y.1.2.parts ≤ nu.parts := by
            by_contra hnot
            apply hHne
            unfold heisenbergTerm
            rw [if_neg (fun h => hnot h.1)]
          have hyr_nu : y.2 ∈ nu.parts := Multiset.subset_of_le hle hyr
          have hyk : y.1.1 < N + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hy).1).1
          let x0 : ((k : ℕ) × Nat.Partition k) × ℕ :=
            ⟨⟨y.1.1 - y.2, erasePart y.1.2 y.2 hyr⟩, y.2⟩
          -- Use Sigma construction
          refine ⟨⟨⟨y.1.1 - y.2, erasePart y.1.2 y.2 hyr⟩, y.2⟩, ?_, ?_, ?_⟩
          · simp only [S1, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, true_and,
              Multiset.mem_toFinset]
            exact ⟨⟨by omega, trivial⟩, hyr_nu⟩
          · have hrpos : 0 < y.2 := y.1.2.parts_pos hyr
            simp only [hrpos, ↓reduceDIte]
            intro h0
            apply hne
            have hparts_eq : (erasePart y.1.2 y.2 hyr).parts + {y.2} = y.1.2.parts := by
              simp only [erasePart]; rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hyr]
            have hlen : y.1.1 - y.2 + y.2 = y.1.1 := by
              have hle1 : y.2 ≤ y.1.1 := by
                have := Multiset.le_sum_of_mem hyr
                rw [y.1.2.parts_sum] at this
                exact this
              omega
            let J1 : Nat.Partition (y.1.1 - y.2 + y.2) :=
              ⟨(erasePart y.1.2 y.2 hyr).parts + {y.2},
                fun hx => by
                  rcases Multiset.mem_add.mp hx with hxI | hxr
                  · exact (erasePart y.1.2 y.2 hyr).parts_pos hxI
                  · simp only [Multiset.mem_singleton] at hxr; omega,
                by simp [(erasePart y.1.2 y.2 hyr).parts_sum]⟩
            have hHeq : heisenbergTerm J1 J1 nu nu =
                heisenbergTerm y.1.2 y.1.2 nu nu := by
              unfold heisenbergTerm
              dsimp only [J1]
              simp [hparts_eq]
            rw [hHeq] at h0
            exact h0
          · have hparts_eq : (erasePart y.1.2 y.2 hyr).parts + {y.2} = y.1.2.parts := by
              simp only [erasePart]; rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hyr]
            have hlen : y.1.1 - y.2 + y.2 = y.1.1 := by
              have hle1 : y.2 ≤ y.1.1 := by
                have := Multiset.le_sum_of_mem hyr
                rw [y.1.2.parts_sum] at this
                exact this
              omega
            cases y with
            | mk py ry =>
              cases py with
              | mk ky Jy =>
                dsimp at hparts_eq hlen hyr ⊢
                refine Sigma.ext ?_ (heq_of_eq rfl)
                refine Sigma.ext hlen ?_
                have hcast : ∀ (k1 k2 : ℕ) (h : k1 = k2) (P1 : Nat.Partition k1) (P2 : Nat.Partition k2),
                    P1.parts = P2.parts → HEq P1 P2 := by
                  rintro k _ rfl P1 P2 hp
                  exact heq_of_eq (Nat.Partition.ext hp)
                exact hcast _ _ hlen _ _ hparts_eq
        · intro x hx hne
          have hxr : x.2 ∈ nu.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
          have hrpos : 0 < x.2 := nu.parts_pos hxr
          have hmem : x.2 ∈ x.1.2.parts + {x.2} := Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
          simp only [hrpos, ↓reduceDIte, hmem]
          congr 2
          have hsub : x.1.1 + x.2 - x.2 = x.1.1 := Nat.add_sub_cancel x.1.1 x.2
          have hcast : ∀ (k1 k2 : ℕ) (h : k1 = k2) (P1 : Nat.Partition k1) (P2 : Nat.Partition k2),
              P1.parts = P2.parts → diagCoeff M k1 P1 = diagCoeff M k2 P2 := by
            rintro k _ rfl P1 P2 hp
            have : P1 = P2 := Nat.Partition.ext hp
            rw [this]
          exact hcast _ _ hsub.symm _ _ (by simp only [erasePart]; rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head])
      rw [hstep_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_mul]
    · have hdesc0 : Nat.descFactorial N (M + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hdesc0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun I _ => ?_
      have hklt : k < M + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [diagCoeff_eq_zero_of_lt (M + 1) k I hklt]
      simp

theorem OMA.solution : OMA.R_operator_b_positivity_jack_characters_R1.H1 := by
  intro M mu hOnes
  let c : ∀ k : ℕ, Nat.Partition k → Nat.Partition k → Polynomial ℕ :=
    fun k I J => if I = J then Polynomial.C (diagCoeff M k I) else 0
  refine ⟨c, fun N α _ J hJ nu lam => ?_⟩
  rw [pHat_all_ones_hallInner mu hOnes α J hJ lam]
  have hact : normalOrderAction c α nu = fun tau => (Nat.descFactorial N M : ℚ) * basisVec nu tau := by
    ext tau
    unfold normalOrderAction
    have hinner : ∀ k ∈ Finset.range (N + 1),
        ∑ I : Nat.Partition k, ∑ J' : Nat.Partition k,
          evalNatPoly (c k I J') (α - 1) * heisenbergTerm I J' nu tau =
        ∑ I : Nat.Partition k, (diagCoeff M k I : ℚ) * heisenbergTerm I I nu tau := by
      intro k _
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_eq_single I]
      · simp only [c, ↓reduceIte, evalNatPoly]
        by_cases h0 : diagCoeff M k I = 0
        · simp [h0]
        · have hdeg : (Polynomial.C (diagCoeff M k I)).natDegree = 0 := Polynomial.natDegree_C _
          rw [hdeg]
          simp
      · intro J' _ hne
        have hne' : I ≠ J' := Ne.symm hne
        simp [c, hne', evalNatPoly]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [Finset.sum_congr rfl hinner]
    by_cases htau : tau.parts = nu.parts
    · have hteq : tau = nu := Nat.Partition.ext htau
      subst hteq
      simp only [basisVec, ↓reduceIte, mul_one]
      exact diagCoeff_eval M N tau
    · simp only [basisVec, htau, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun I _ => ?_
      rw [heisenberg_diag_off I nu tau htau, mul_zero]
  rw [hact]
  unfold hallInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tau _ => ?_
  ring
