import OMAReductions.R_oeis_a361629_R1

-- Step oeis-a361629.R1.H2: hypothesis H2 of reduction oeis-a361629.R1
-- Credit: @vika527

section Proof
open OMA.S_oeis_a361629

private lemma tab_length (N : ℕ) : (tab N).length = N := by
  induction N <;> simp [tab, *]

private lemma a_succ (n : ℕ) : a (n + 1) = next (tab n) := by
  simp [a, tab, tab_length]

private lemma tab_eq (N : ℕ) : tab N = (List.range N).map fun k => a (k + 1) := by
  induction N <;> simp [tab, List.range_succ, a_succ, *]

private lemma tab_sub {m n : ℕ} (h : m ≤ n) : (tab m).Sublist (tab n) := by
  rw [tab_eq, tab_eq]
  exact (List.range_sublist.2 h).map _

private lemma a_mem (n : ℕ) : a (n + 1) ∈ tab (n + 1) := by
  simp [tab, a_succ]

private lemma prod_succ (n : ℕ) : (tab (n + 1)).prod = (tab n).prod * a (n + 1) := by
  simp [tab, a_succ]

private lemma bestPrime_spec {x y : ℕ} (hx : 0 < x) (hy : 2 ≤ y) :
    (bestPrime x y).Prime ∧ bestPrime x y ∣ x * y ∧
      ∀ q, q.Prime → ¬ q ∣ x → q ∣ y → q ≤ bestPrime x y := by
  have : ((x * y).primeFactors.filter fun p => cnt x y p =
      if ∃ p ∈ (x * y).primeFactors, cnt x y p = 1 then 1 else 2).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    split_ifs with h
    · exact h
    · obtain ⟨p, hp⟩ : (x * y).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by nlinarith)
      have h1 : cnt x y p ≠ 1 := fun hc => h ⟨p, hp, hc⟩
      have hm := Nat.mem_primeFactors.1 hp
      have := hm.1.dvd_mul.1 hm.2.1
      refine ⟨p, hp, ?_⟩
      by_cases p ∣ x <;> by_cases p ∣ y <;> simp_all [cnt]
  have h := Finset.sup_mem_of_nonempty (f := id) this
  rw [Set.image_id] at h
  have := Nat.mem_primeFactors.1 (Finset.mem_filter.1 h).1
  refine ⟨this.1, this.2.1, fun q hq h1 h2 => ?_⟩
  have hm : q ∈ (x * y).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hq, h2.mul_left _, (Nat.mul_pos hx (by omega)).ne'⟩
  have hc : cnt x y q = 1 := by simp [cnt, h1, h2]
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hm, by rwa [if_pos ⟨q, hm, hc⟩]⟩)

private lemma a_step (n : ℕ) (hp : (bestPrime (a (n + 1)) (a (n + 2))).Prime) :
    IsLeast {m | 1 ≤ m ∧ bestPrime (a (n + 1)) (a (n + 2)) ∣ m ∧ m ∉ tab (n + 2)} (a (n + 3)) := by
  have ht (k) (h : k < n + 2) : (tab (n + 2)).getD k 0 = a (k + 1) := by simp [tab_eq, h]
  rw [a_succ (n + 2), next, tab_length, if_neg (by omega),
    ht (n + 2 - 2) (by omega), ht (n + 2 - 1) (by omega)]
  refine ⟨Nat.sInf_mem ?_, fun _ => Nat.sInf_le⟩
  obtain ⟨M, hM⟩ := (tab (n + 2)).toFinset.bddAbove
  refine ⟨_ * (M + 1), Nat.mul_pos hp.pos M.succ_pos, dvd_mul_right _ _, fun h => ?_⟩
  have := hM (List.mem_toFinset.2 h)
  nlinarith [hp.pos]

private lemma a_basics (n : ℕ) : 0 < a (n + 1) ∧ (0 < n → 2 ≤ a (n + 1)) ∧ a (n + 1) ∉ tab n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨Nat.one_pos, nofun, List.not_mem_nil⟩
    | 1 => exact ⟨Nat.two_pos, fun _ => le_rfl, by decide⟩
    | k + 2 =>
      have hp := (bestPrime_spec (ih k (by omega)).1 ((ih (k + 1) (by omega)).2.1 k.succ_pos)).1
      obtain ⟨⟨h0, hd, hn⟩, -⟩ := a_step k hp
      exact ⟨h0, fun _ => hp.two_le.trans (Nat.le_of_dvd h0 hd), hn⟩

private noncomputable def maxP : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxP n) ((a (n + 1)).primeFactors.sup id)

private lemma le_maxP {n q : ℕ} (hq : q.Prime) (h : q ∣ (tab n).prod) : q ≤ maxP n := by
  induction n with
  | zero => exact absurd h hq.not_dvd_one
  | succ n ih =>
    rw [prod_succ, hq.dvd_mul] at h
    exact h.elim (fun h => le_max_of_le_left (ih h)) fun h => le_max_of_le_right
      (Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hq, h, (a_basics n).1.ne'⟩))

private lemma inv (k : ℕ) : (maxP (k + 2)).Prime ∧
    (∀ q, q.Prime → q ≤ maxP (k + 2) → q ∣ (tab (k + 2)).prod) ∧
    (∀ q, q.Prime → q ≤ maxP (k + 1) → q ∈ tab (k + 2)) ∧
    (0 < k → maxP (k + 1) < maxP (k + 2) →
      (∀ q, q.Prime → maxP (k + 1) < q → maxP (k + 2) ≤ q) ∧
      ¬ (a (k + 2)).Prime ∧
      bestPrime (a (k + 1)) (a (k + 2)) = maxP (k + 2) ∧
      maxP (k + 2) ∉ tab (k + 2)) := by
  induction k with
  | zero =>
    have h2 : maxP (0 + 2) = 2 := by
      simp [maxP, show a 1 = 1 from rfl, show a 2 = 2 from rfl, Nat.prime_two.primeFactors]
    refine ⟨by rw [h2]; exact Nat.prime_two, fun q hq h => ?_, fun q hq h => ?_, by omega⟩
    · obtain rfl : q = 2 := by have := hq.two_le; omega
      exact dvd_rfl
    · simp [maxP, show a 1 = 1 from rfl, hq.ne_zero] at h
  | succ k ih =>
    obtain ⟨hMp, hseg, hprev, hfresh⟩ := ih
    have hbp := bestPrime_spec (a_basics k).1 ((a_basics (k + 1)).2.1 k.succ_pos)
    obtain ⟨⟨h0, hpa, -⟩, hmin⟩ := a_step k hbp.1
    have hsub := tab_sub (Nat.le_succ (k + 2))
    have key : ∀ q, q.Prime → q ≤ maxP (k + 2) → q ∈ tab (k + 3) := by
      intro q hq hle
      by_cases hlt : 0 < k ∧ maxP (k + 1) < maxP (k + 2)
      · obtain ⟨hleast, -, hbpe, hnot⟩ := hfresh hlt.1 hlt.2
        rw [hbpe] at hpa hmin
        have ha : a (k + 3) = maxP (k + 2) :=
          le_antisymm (hmin ⟨hMp.pos, dvd_rfl, hnot⟩) (Nat.le_of_dvd h0 hpa)
        obtain h | h := hle.eq_or_lt
        · rw [h, ← ha]
          exact a_mem _
        · exact hsub.subset (hprev q hq (not_lt.1 fun h' => h.not_ge (hleast q hq h')))
      · refine hsub.subset ?_
        by_cases hk : 0 < k
        · exact hprev q hq (hle.trans (not_lt.1 fun h => hlt ⟨hk, h⟩))
        · obtain rfl : k = 0 := by omega
          obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hseg q hq hle)
          exact a_mem 1
    by_cases hnew : ∃ q, q.Prime ∧ q ∣ a (k + 3) ∧ maxP (k + 2) < q
    · obtain ⟨q, hq, hqa, hgt⟩ := hnew
      generalize bestPrime (a (k + 1)) (a (k + 2)) = p at hbp hpa hmin
      have hpM : p ≤ maxP (k + 2) := le_maxP hbp.1
        (hbp.2.1.trans (prod_succ (k + 1) ▸ mul_dvd_mul_right (List.dvd_prod (a_mem k)) _))
      have hmin' : ∀ r, r.Prime → maxP (k + 2) < r → a (k + 3) ≤ p * r := fun r hr h =>
        hmin ⟨Nat.mul_pos hbp.1.pos hr.pos, dvd_mul_right _ _, fun h' =>
          h.not_ge (le_maxP hr ((dvd_mul_left _ _).trans (List.dvd_prod h')))⟩
      have ha : a (k + 3) = p * q := le_antisymm (hmin' q hq hgt) (Nat.le_of_dvd h0
        (((Nat.coprime_primes hbp.1 hq).2 (by omega)).mul_dvd_of_dvd_of_dvd hpa hqa))
      have hleast : ∀ r, r.Prime → maxP (k + 2) < r → q ≤ r := fun r hr h =>
        Nat.le_of_mul_le_mul_left (ha.symm.trans_le (hmin' r hr h)) hbp.1.pos
      have hmax : maxP (k + 3) = q := by
        show max (maxP (k + 2)) ((a (k + 3)).primeFactors.sup id) = q
        rw [ha, Nat.primeFactors_mul hbp.1.ne_zero hq.ne_zero, Finset.sup_union,
          hbp.1.primeFactors, hq.primeFactors]
        simp
        omega
      refine ⟨hmax ▸ hq, fun r hr h => ?_, key, fun _ _ => ?_⟩
      · obtain h' | h' := le_or_gt r (maxP (k + 2))
        · exact (hseg r hr h').trans hsub.prod_dvd_prod
        · obtain rfl : r = q := le_antisymm (h.trans_eq hmax) (hleast r hr h')
          exact hqa.trans (List.dvd_prod (a_mem _))
      · rw [hmax]
        refine ⟨hleast, ha ▸ Nat.not_prime_mul hbp.1.ne_one hq.ne_one, ?_, fun h => ?_⟩
        · have hb := bestPrime_spec (a_basics (k + 1)).1 ((a_basics (k + 2)).2.1 (by omega))
          exact le_antisymm ((le_maxP hb.1 (hb.2.1.trans
            (prod_succ (k + 2) ▸ mul_dvd_mul_right (List.dvd_prod (a_mem _)) _))).trans_eq hmax)
            (hb.2.2 q hq (fun h => hgt.not_ge (le_maxP hq (h.trans (List.dvd_prod (a_mem _))))) hqa)
        · rw [tab, List.mem_append, List.mem_singleton, ← a_succ, ha] at h
          obtain h | h := h
          · exact hgt.not_ge (le_maxP hq (List.dvd_prod h))
          · exact h.not_lt (lt_mul_of_one_lt_left hq.pos hbp.1.one_lt)
    · have hmax : maxP (k + 3) = maxP (k + 2) := max_eq_left (Finset.sup_le fun r hr =>
        not_lt.1 fun h =>
          hnew ⟨r, Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr, h⟩)
      exact ⟨hmax ▸ hMp, fun r hr h => (hseg r hr (h.trans_eq hmax)).trans hsub.prod_dvd_prod,
        key, fun _ h => absurd h hmax.not_gt⟩

end Proof

theorem OMA.solution : OMA.R_oeis_a361629_R1.H2 := by
  open OMA.S_oeis_a361629 in
  intro i j hi hj hpi hpj hlt
  by_contra! hji
  obtain _ | _ | _ | k := j
  · omega
  · exact Nat.not_prime_one hpj
  · exact hlt.not_ge hpi.two_le
  · obtain ⟨-, -, hprev, hfresh⟩ := inv (k + 1)
    have hin := hprev _ hpi (hlt.le.trans ((le_maxP hpj (List.dvd_prod (a_mem _))).trans
      (not_lt.1 fun h => (hfresh k.succ_pos h).2.1 hpj)))
    obtain _ | n := i
    · omega
    exact (a_basics n).2.2
      ((tab_sub (Nat.le_of_lt_succ (hji.lt_of_ne fun h => (h ▸ hlt).false))).subset hin)
