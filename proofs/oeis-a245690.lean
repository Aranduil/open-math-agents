import OMAStatements.S_oeis_a245690

open OMA.S_oeis_a245690

lemma OMA.lpnd_spec (n : ℕ) (hn : 0 < n) :
    (lpnd n).Prime ∧ ¬ lpnd n ∣ n ∧ ∀ q, q.Prime → q < lpnd n → q ∣ n := by
  have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ n}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, Nat.not_dvd_of_pos_of_lt hn (by omega)⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro q hq hlt
  by_contra hnd
  have h : lpnd n ≤ q := Nat.sInf_le ⟨hq, hnd⟩
  omega

lemma OMA.sdiv_spec (n m : ℕ) (h1 : lpnd n < m) (h2 : m ∣ n) :
    lpnd n < sdiv n ∧ sdiv n ∣ n ∧ sdiv n ≤ m := by
  have hmem : sdiv n ∈ {d : ℕ | lpnd n < d ∧ d ∣ n} := Nat.sInf_mem ⟨m, h1, h2⟩
  exact ⟨hmem.1, hmem.2, Nat.sInf_le ⟨h1, h2⟩⟩

lemma OMA.prim_dvd {n p m : ℕ} (hm : m < p)
    (hmin : ∀ q, q.Prime → q < p → q ∣ n) : primorial m ∣ n := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro q hq
    exact Nat.prime_iff.1 (Finset.mem_filter.1 hq).2
  · intro q hq
    obtain ⟨h,hq⟩ := Finset.mem_filter.1 hq
    exact hmin q hq (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp h)) hm)

/-- A small prime always admits a divisor within the next five integers. -/
lemma OMA.small : ∀ p : Fin 239, p.val.Prime → 7 ≤ p.val →
    ∃ j : Fin 5, p.val + (j.val + 1) ∣ primorial (p.val - 1) := by
  decide +kernel

lemma OMA.lower (n : ℕ) (hn : 3 ≤ n) (ha : a n = 6) : 7 * primorial 238 ≤ n := by
  have hn0 : 0 < n := by omega
  obtain ⟨hpr, hnd, hmin⟩ := OMA.lpnd_spec n hn0
  generalize hp : lpnd n = p at hpr hnd hmin
  unfold a at ha
  rw [hp] at ha
  have h7 : 7 ≤ p := by have := Nat.mod_lt (sdiv n) hpr.pos; omega
  rcases Nat.lt_or_ge p 239 with h239 | h239
  · obtain ⟨j,hj⟩ := OMA.small ⟨p,h239⟩ hpr h7
    have hd : p + (j.val + 1) ∣ n :=
      dvd_trans hj (OMA.prim_dvd (m := p-1) (by omega) hmin)
    obtain ⟨s1,_,s3⟩ := OMA.sdiv_spec n _ (by omega) hd
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_lt (show p < sdiv n by omega)
    rw [e, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at ha
    omega
  have hQ : primorial 238 ∣ n := OMA.prim_dvd (by omega) hmin
  rcases Nat.eq_or_lt_of_le h239 with h | h
  · subst h
    have h246 : 246 ∣ n := dvd_trans (show 246 ∣ primorial 238 by decide +kernel) hQ
    obtain ⟨s1, s2, s3⟩ := OMA.sdiv_spec n (2 * 3 * 41) (by rw [hp]; norm_num) h246
    rw [hp] at s1
    have hs : sdiv n = 245 := by omega
    rw [hs] at s2
    have h49 : 49 ∣ n := dvd_trans (by norm_num) s2
    exact (show 7 * primorial 238 ≤ Nat.lcm (primorial 238) 49 by decide +kernel).trans
      (Nat.le_of_dvd hn0 (Nat.lcm_dvd hQ h49))
  · exact (show 7 * primorial 238 ≤ Nat.lcm (primorial 238) 239 by decide +kernel).trans
      (Nat.le_of_dvd hn0 (Nat.lcm_dvd hQ (hmin 239 (by norm_num) h)))

lemma OMA.dvd_prim (q : ℕ) (hq : q.Prime) (h : q < 239) : q ∣ primorial 238 := by
  unfold primorial
  exact Finset.dvd_prod_of_mem (λ p ↦ p)
    (Finset.mem_filter.2 ⟨Finset.mem_range.mpr (by omega), hq⟩)

lemma OMA.af : a (7 * primorial 238) = 6 := by
  have hpos : 0 < 7 * primorial 238 := by
    have := primorial_pos 238
    omega
  obtain ⟨hpr, hnd, hmin⟩ := OMA.lpnd_spec (7 * primorial 238) hpos
  have hle : lpnd (7 * primorial 238) ≤ 239 := by
    unfold lpnd
    apply Nat.sInf_le
    refine ⟨by norm_num, ?_⟩
    decide +kernel
  have hge : 239 ≤ lpnd (7 * primorial 238) := by
    by_contra hlt
    apply hnd
    exact Dvd.dvd.mul_left (OMA.dvd_prim _ hpr (by omega)) 7
  have hp : lpnd (7 * primorial 238) = 239 := by omega
  have h245 : 245 ∣ 7 * primorial 238 := by
    decide +kernel
  obtain ⟨s1, s2, s3⟩ := OMA.sdiv_spec (7 * primorial 238) 245 (by rw [hp]; norm_num) h245
  rw [hp] at s1
  have hs : sdiv (7 * primorial 238) = 245 := by
    generalize sdiv (7 * primorial 238) = d at s1 s2 s3
    interval_cases d <;> first | rfl | exact absurd s2 (by decide +kernel)
  unfold a
  rw [hs, hp]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245690.main) := by
  intro h
  have hleast : IsLeast {n | 3 ≤ n ∧ a n = 6} (7 * primorial 238) :=
    ⟨⟨by have := primorial_pos 238; omega, OMA.af⟩, λ n hn ↦ OMA.lower n hn.1 hn.2⟩
  obtain ⟨⟨m, hm⟩, _⟩ := h 6 (by norm_num) _ hleast
  rcases Nat.lt_or_ge m 239 with hlt | hge
  · have h1 : primorial m ≤ primorial 238 := primorial_mono (by omega)
    have h2 := primorial_pos 238
    omega
  · have h1 : 239 ∣ primorial m := by
      unfold primorial
      exact Finset.dvd_prod_of_mem (λ p ↦ p)
        (Finset.mem_filter.2 ⟨Finset.mem_range.mpr (by omega), by norm_num⟩)
    rw [← hm] at h1
    exact absurd h1 (by decide +kernel)
