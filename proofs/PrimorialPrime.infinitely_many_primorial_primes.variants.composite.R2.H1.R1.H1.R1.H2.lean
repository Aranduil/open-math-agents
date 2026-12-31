import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H1_R1

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def scanPrimes : ℕ → List ℕ
  | 0 => []
  | n + 1 => if isPrimeB n then n :: scanPrimes n else scanPrimes n

private lemma mem_scanPrimes : ∀ n x : ℕ, x ∈ scanPrimes n ↔ x < n ∧ x.Prime
  | 0, x => by simp [scanPrimes]
  | n + 1, x => by
    simp only [scanPrimes]
    split_ifs with h
    · rw [List.mem_cons, mem_scanPrimes, isPrimeB_iff] at *
      constructor
      · rintro (rfl | ⟨hlt, hp⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
        · exact Or.inr ⟨hlt, hp⟩
        · exact Or.inl rfl
    · rw [mem_scanPrimes]
      constructor
      · rintro ⟨hlt, hp⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
        · exact ⟨hlt, hp⟩
        · exact absurd ((isPrimeB_iff x).mpr hp) h

private lemma nodup_scanPrimes : ∀ n : ℕ, (scanPrimes n).Nodup
  | 0 => by simp [scanPrimes]
  | n + 1 => by
    simp only [scanPrimes]
    split_ifs
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_scanPrimes n⟩
      intro hmem
      have := (mem_scanPrimes n n).mp hmem
      omega
    · exact nodup_scanPrimes n

private def prodMod (m : ℕ) : List ℕ → ℕ
  | [] => 1 % m
  | a :: l => (a * prodMod m l) % m

private lemma prodMod_eq (m : ℕ) : ∀ l : List ℕ, prodMod m l = l.prod % m
  | [] => rfl
  | a :: l => by
    simp only [prodMod, List.prod_cons]
    rw [prodMod_eq m l, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma scan_check :
    (scanPrimes 1998).length = 302 ∧ prodMod 13613 (scanPrimes 1998) = 13612 := by
  decide +kernel

private lemma kthPrimorial_mono {a b : ℕ} (h : a ≤ b) :
    Nat.kthPrimorial a ≤ Nat.kthPrimorial b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.kthPrimorial_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime m).pos)

private lemma witness_302 :
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial 302 := by
  have hnodup : (scanPrimes 1998).Nodup := nodup_scanPrimes 1998
  let S : Finset ℕ := (scanPrimes 1998).toFinset
  have hS_eq : S = (Finset.range 1998).filter Nat.Prime := by
    ext x
    simp [S, mem_scanPrimes]
  have hS_card : S.card = 302 := by
    rw [List.toFinset_card_of_nodup hnodup, scan_check.1]
  have hcnt : Nat.count Nat.Prime 1998 = 302 := by
    rw [Nat.count_eq_card_filter_range, ← hS_eq, hS_card]
  let T : Finset ℕ := (Finset.range 302).image (Nat.nth Nat.Prime)
  have hTS : T ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [hS_eq, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_nth_prime i⟩
    have hi' : i < Nat.count Nat.Prime 1998 := by omega
    exact Nat.nth_lt_of_lt_count hi'
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hT_card : T.card = 302 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hT_eq_S : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hP_eq : Nat.kthPrimorial 302 = (scanPrimes 1998).prod := by
    unfold Nat.kthPrimorial
    have himg : ∏ x ∈ T, x = ∏ i ∈ Finset.range 302, Nat.nth Nat.Prime i :=
      Finset.prod_image (f := fun x : ℕ => x) (g := Nat.nth Nat.Prime) (fun a _ b _ h => hinj h)
    rw [← himg, hT_eq_S]
    simpa [S] using List.prod_toFinset (fun x : ℕ => x) hnodup
  have hmod : Nat.kthPrimorial 302 % 13613 = 13612 := by
    rw [hP_eq, ← prodMod_eq 13613 (scanPrimes 1998), scan_check.2]
  have hdvd : 13613 ∣ Nat.kthPrimorial 302 + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  have h6 : Nat.kthPrimorial 6 = 30030 := by
    rw [Nat.kthPrimorial_succ, Nat.kthPrimorial_five, Nat.nth_prime_five_eq_thirteen]
  have hbig : 13613 < Nat.kthPrimorial 302 := by
    have hle : Nat.kthPrimorial 6 ≤ Nat.kthPrimorial 302 := kthPrimorial_mono (by omega)
    omega
  rintro ⟨q, _, hq2, hq1⟩
  have hq2_eq : q + 2 = Nat.kthPrimorial 302 + 1 := by omega
  rw [← hq2_eq] at hdvd
  rcases hq2.eq_one_or_self_of_dvd 13613 hdvd with h1 | hself <;> omega

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H1_R1.H2 := by
  intro B _ hB
  exact ⟨302, by omega, witness_302⟩
