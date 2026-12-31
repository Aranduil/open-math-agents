import OMAReductions.R_oeis_a076043_R1

-- Step oeis-a076043.R1.H1: hypothesis H1 of reduction oeis-a076043.R1
-- Credit: @torikunn
-- H1 := ∃ a : ℕ → ℕ, IsGreedy a

namespace OeisA076043H1

open OMA.S_oeis_a076043 Classical

private lemma prime_sq_dvd_sub_not_two {c t : ℕ} (hc : Squarefree c) (hlt : c < (2 * t) ^ 2)
    (h4 : 2 ^ 2 ∣ (2 * t) ^ 2 - c) : False := by
  have h4sq : 4 ∣ (2 * t) ^ 2 := ⟨t ^ 2, by ring⟩
  have h4sub : 4 ∣ (2 * t) ^ 2 - c := by simpa using h4
  have h4c : 4 ∣ c := by
    have hadd : 4 ∣ (2 * t) ^ 2 - c + c := by
      rw [Nat.sub_add_cancel hlt.le]
      exact h4sq
    exact (Nat.dvd_add_right h4sub).mp hadd
  have hu : IsUnit (2 : ℕ) := hc 2 (by simpa using h4c)
  rw [Nat.isUnit_iff] at hu
  omega

private lemma prime_sq_dvd_sub_not_dvd_c {c t p : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (hlt : c < (2 * t) ^ 2) (hdiv : p ^ 2 ∣ (2 * t) ^ 2 - c) : ¬ p ∣ c := by
  intro hpc
  have hpsub : p ∣ (2 * t) ^ 2 - c := dvd_trans (dvd_pow_self p (by decide)) hdiv
  have heq : (2 * t) ^ 2 - c + c = (2 * t) ^ 2 := Nat.sub_add_cancel hlt.le
  have hp2t2 : p ∣ (2 * t) ^ 2 := heq ▸ dvd_add hpsub hpc
  have hp2t : p ∣ 2 * t := hp.dvd_of_dvd_pow hp2t2
  have hpt : p ∣ t := by
    rcases hp.dvd_mul.mp hp2t with h2 | ht
    · have := Nat.le_of_dvd (by decide) h2
      have := hp.two_le
      omega
    · exact ht
  have hp2sq : p ^ 2 ∣ (2 * t) ^ 2 := by
    obtain ⟨k, rfl⟩ := hpt
    exact ⟨4 * k ^ 2, by ring⟩
  have hp2c : p ^ 2 ∣ c := by
    have hadd : p ^ 2 ∣ (2 * t) ^ 2 - c + c := by
      rw [heq]
      exact hp2sq
    exact (Nat.dvd_add_right hdiv).mp hadd
  have hu : IsUnit p := hc p (by simpa [pow_two] using hp2c)
  rw [Nat.isUnit_iff] at hu
  exact hp.ne_one hu

private lemma two_roots_mod_prime_sq {c p t₁ t₂ : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (h1 : c < (2 * t₁) ^ 2) (h2 : c < (2 * t₂) ^ 2)
    (hd1 : p ^ 2 ∣ (2 * t₁) ^ 2 - c) (hd2 : p ^ 2 ∣ (2 * t₂) ^ 2 - c) :
    ((p ^ 2 : ℕ) : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) ∨ ((p ^ 2 : ℕ) : ℤ) ∣ (t₁ : ℤ) + (t₂ : ℤ) := by
  have hnpc : ¬ p ∣ c := prime_sq_dvd_sub_not_dvd_c hc hp hp2 h1 hd1
  have hz1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
    have : (((2 * t₁) ^ 2 - c : ℕ) : ℤ) = ((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
      rw [Nat.cast_sub h1.le, Nat.cast_pow]
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr hd1
  have hz2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
    have : (((2 * t₂) ^ 2 - c : ℕ) : ℤ) = ((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
      rw [Nat.cast_sub h2.le, Nat.cast_pow]
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr hd2
  have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ 4 * (((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ))) := by
    have hEq : 4 * (((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ))) =
        (((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ)) - (((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ)) := by
      push_cast
      ring
    rw [hEq]
    exact dvd_sub hz1 hz2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp4 : ¬ (p : ℤ) ∣ (4 : ℤ) := by
    intro h
    have h' : p ∣ 4 := Int.natCast_dvd_natCast.mp h
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h')
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le
    omega
  have hprod : (p : ℤ) ^ 2 ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ)) := by
    have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
      have : IsCoprime (p : ℤ) 4 := (hpZ.coprime_iff_not_dvd).mpr hp4
      exact this.pow_left
    exact hcop.dvd_of_dvd_mul_left (by simpa [Nat.cast_pow] using hdiff)
  by_cases hminus : (p : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ)
  · left
    have hnotplus : ¬ (p : ℤ) ∣ (t₁ : ℤ) + (t₂ : ℤ) := by
      intro hplus
      have h2t : (p : ℤ) ∣ 2 * (t₁ : ℤ) := by
        have hEq : 2 * (t₁ : ℤ) = ((t₁ : ℤ) - (t₂ : ℤ)) + ((t₁ : ℤ) + (t₂ : ℤ)) := by ring
        rw [hEq]
        exact dvd_add hminus hplus
      have h2tN : p ∣ 2 * t₁ := Int.natCast_dvd_natCast.mp (by simpa using h2t)
      have hpc : p ∣ c := by
        have hsq : p ∣ (2 * t₁) ^ 2 := dvd_trans h2tN (dvd_pow_self _ (by decide))
        have hpsub : p ∣ (2 * t₁) ^ 2 - c := dvd_trans (dvd_pow_self p (by decide)) hd1
        have hadd : p ∣ (2 * t₁) ^ 2 - c + c := by
          rw [Nat.sub_add_cancel h1.le]
          exact hsq
        exact (Nat.dvd_add_right hpsub).mp hadd
      exact hnpc hpc
    simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_right 2 hnotplus hprod
  · right
    simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_left 2 hminus hprod

private lemma card_filter_prime_sq_le {c p T0 X : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2) :
    ((Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)).card ≤ 2 * (X / p ^ 2 + 1) := by
  set S := (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)
  by_cases hne : S.Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    have ht0_mem := Finset.mem_filter.mp ht0
    have ht0_lo : T0 ≤ t0 := (Finset.mem_Icc.mp ht0_mem.1).1
    let r1 := t0 % p ^ 2
    let f : ℕ → Bool × ℕ := fun t => (decide (t % p ^ 2 = r1), t / p ^ 2)
    have hcard : S.card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (X / p ^ 2 + 1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro t ht
        have hm := Finset.mem_filter.mp ht
        have htx : t ≤ X := (Finset.mem_Icc.mp hm.1).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right htx)
      · intro t1 ht1 t2 ht2 heq
        have hdiv_eq : t1 / p ^ 2 = t2 / p ^ 2 := congrArg Prod.snd heq
        have hbool_eq : decide (t1 % p ^ 2 = r1) = decide (t2 % p ^ 2 = r1) := congrArg Prod.fst heq
        have hmod_cases : ∀ t ∈ S, t % p ^ 2 = r1 ∨ t % p ^ 2 = (p ^ 2 - r1) % p ^ 2 := by
          intro t ht
          have hmt := Finset.mem_filter.mp ht
          have hlot : T0 ≤ t := (Finset.mem_Icc.mp hmt.1).1
          have h2r := two_roots_mod_prime_sq hc hp hp2 (hT0 t hlot) (hT0 t0 ht0_lo) hmt.2 ht0_mem.2
          have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
          rcases h2r with hsub | hadd
          · left
            have hm : (t : ℤ) % ((p ^ 2 : ℕ) : ℤ) = (t0 : ℤ) % ((p ^ 2 : ℕ) : ℤ) :=
              (Int.modEq_iff_dvd.mpr hsub).symm
            exact_mod_cast hm
          · right
            have hmod0 : ((t + t0 : ℕ) : ℤ) % ((p ^ 2 : ℕ) : ℤ) = 0 :=
              Int.emod_eq_zero_of_dvd (by simpa [Nat.cast_add] using hadd)
            have hnat : (t + t0) % p ^ 2 = 0 := by exact_mod_cast hmod0
            have hr1_lt : r1 < p ^ 2 := Nat.mod_lt t0 hp2pos
            have ht_lt : t % p ^ 2 < p ^ 2 := Nat.mod_lt t hp2pos
            have hsum_mod : (t % p ^ 2 + r1) % p ^ 2 = 0 := by
              simpa [r1, Nat.add_mod] using hnat
            by_cases hr1z : r1 = 0
            · simp [hr1z] at hsum_mod ⊢
              exact hsum_mod
            · have hdiv_sum : p ^ 2 ∣ t % p ^ 2 + r1 := Nat.dvd_of_mod_eq_zero hsum_mod
              obtain ⟨q, hq⟩ := hdiv_sum
              have hq_lt : q < 2 := by nlinarith
              interval_cases q
              · simp at hq; omega
              · have heq_sum : t % p ^ 2 = p ^ 2 - r1 := by omega
                rw [heq_sum, Nat.mod_eq_of_lt (by omega)]
        have hmod_eq : t1 % p ^ 2 = t2 % p ^ 2 := by
          by_cases h1 : t1 % p ^ 2 = r1
          · have h2 : t2 % p ^ 2 = r1 := by
              rw [decide_eq_true h1] at hbool_eq
              exact of_decide_eq_true hbool_eq.symm
            rw [h1, h2]
          · have h2 : t2 % p ^ 2 ≠ r1 := by
              rw [decide_eq_false h1] at hbool_eq
              exact of_decide_eq_false hbool_eq.symm
            have c1 := (hmod_cases t1 ht1).resolve_left h1
            have c2 := (hmod_cases t2 ht2).resolve_left h2
            rw [c1, c2]
        calc
          t1 = p ^ 2 * (t1 / p ^ 2) + t1 % p ^ 2 := (Nat.div_add_mod t1 (p ^ 2)).symm
          _ = p ^ 2 * (t2 / p ^ 2) + t2 % p ^ 2 := by rw [hdiv_eq, hmod_eq]
          _ = t2 := Nat.div_add_mod t2 (p ^ 2)
    simpa [Finset.card_product] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma telescope_recip (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, ((1 : ℚ) / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ)) =
      1 - 1 / ((K + 1 : ℕ) : ℚ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    ring

private lemma odd_sq_recip_sum_lt_quarter (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 : ℚ) / ((2 * i + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / 4 := by
  have hterm : ∀ i ∈ Finset.Icc 1 K,
      (1 : ℚ) / ((2 * i + 1 : ℕ) : ℚ) ^ 2 ≤ (1 / 4 : ℚ) * (1 / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiq : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1q : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < i + 1 by omega)
    have hdiff : (1 : ℚ) / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ) = 1 / ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) := by
      field_simp
      push_cast
      ring
    rw [hdiff]
    have hden : (4 : ℚ) * ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) ≤ ((2 * i + 1 : ℕ) : ℚ) ^ 2 := by
      push_cast
      nlinarith
    have hden_pos : (0 : ℚ) < 4 * ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) := by positivity
    rw [show (1 / 4 : ℚ) * (1 / ((i : ℚ) * ((i + 1 : ℕ) : ℚ))) =
      1 / (4 * ((i : ℚ) * ((i + 1 : ℕ) : ℚ))) by ring]
    exact one_div_le_one_div_of_le hden_pos hden
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, telescope_recip K] at hsum
  have hpos : (0 : ℚ) ≤ 1 / ((K + 1 : ℕ) : ℚ) := by positivity
  linarith

private lemma small_bad_bound {c T0 X : ℕ} (hc : Squarefree c)
    (hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2) :
    5 * ((Finset.Icc T0 X).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)).card ≤ 3 * X := by
  set P := (Finset.Icc 3 (X / 10)).filter Nat.Prime
  set SmallBad := (Finset.Icc T0 X).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)
  have hsub : SmallBad ⊆ P.biUnion (fun p => (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)) := by
    intro t ht
    obtain ⟨htI, p, hp, hp3, hple, hdvd⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hple⟩, hp⟩,
      Finset.mem_filter.mpr ⟨htI, hdvd⟩⟩
  have hcard1 : SmallBad.card ≤ ∑ p ∈ P, 2 * (X / p ^ 2 + 1) := by
    calc
      SmallBad.card ≤ (P.biUnion (fun p => (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, ((Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * (X / p ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpm := Finset.mem_filter.mp hp
        have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hpm.1).1
        exact card_filter_prime_sq_le hc hpm.2 (by omega) hT0
  have hP_odd : ∀ p ∈ P, p % 2 = 1 := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hpm.1).1
    exact Nat.odd_iff.mp (hpm.2.odd_of_ne_two (by omega))
  let K := X / 20
  have hP_sub : P ⊆ (Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1) := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hpi := Finset.mem_Icc.mp hpm.1
    have hodd := hP_odd p hp
    refine Finset.mem_image.mpr ⟨(p - 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩, by omega⟩
  have hP_card : P.card ≤ K := by
    calc
      P.card ≤ ((Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1)).card := Finset.card_le_card hP_sub
      _ ≤ (Finset.Icc 1 K).card := Finset.card_image_le
      _ = K := by simp
  have hsumQ : (SmallBad.card : ℚ) ≤ (3 : ℚ) / 5 * (X : ℚ) := by
    have h1Q : (SmallBad.card : ℚ) ≤ ∑ p ∈ P, (2 * ((X : ℚ) / ((p : ℚ) ^ 2) + 1)) := by
      have hcast : (SmallBad.card : ℚ) ≤ ((∑ p ∈ P, 2 * (X / p ^ 2 + 1) : ℕ) : ℚ) := by
        exact_mod_cast hcard1
      refine hcast.trans ?_
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p _
      push_cast
      have hdiv : ((X / p ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / ((p : ℚ) ^ 2) := by
        exact_mod_cast Nat.cast_div_le (m := X) (n := p ^ 2) (α := ℚ)
      linarith
    have hsplit : ∑ p ∈ P, (2 * ((X : ℚ) / ((p : ℚ) ^ 2) + 1)) =
        2 * (X : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) + 2 * (P.card : ℚ) := by
      have : ∀ p ∈ P, (2 : ℚ) * ((X : ℚ) / (p : ℚ) ^ 2 + 1) =
          2 * (X : ℚ) * (1 / (p : ℚ) ^ 2) + 2 := fun p _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hrec : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 4 := by
      have hle1 : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 ≤
          ∑ p ∈ (Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1), (1 : ℚ) / ((p : ℕ) : ℚ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
      have hinj : Set.InjOn (fun i : ℕ => 2 * i + 1) (Finset.Icc 1 K : Set ℕ) := by
        intro i _ j _ h
        dsimp only at h
        omega
      rw [Finset.sum_image hinj] at hle1
      exact hle1.trans (odd_sq_recip_sum_lt_quarter K)
    have hKQ : (P.card : ℚ) ≤ (X : ℚ) / 20 := by
      have h1 : (P.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hP_card
      have h2 : (K : ℚ) ≤ (X : ℚ) / 20 := by
        exact_mod_cast Nat.cast_div_le (m := X) (n := 20) (α := ℚ)
      exact h1.trans h2
    have hX0 : (0 : ℚ) ≤ X := Nat.cast_nonneg X
    rw [hsplit] at h1Q
    nlinarith
  have h5Q : (5 * SmallBad.card : ℚ) ≤ (3 * X : ℚ) := by linarith
  exact_mod_cast h5Q

private lemma large_prime_double_step {c d k1 k2 p1 p2 : ℕ}
    (hc : 0 < c) (hd : 1 ≤ d) (hk : k1 < k2)
    (heq1 : k1 ^ 2 = d * p1 ^ 2 + c) (heq2 : k2 ^ 2 = d * p2 ^ 2 + c)
    (hmodk : k1 % c = k2 % c) (hmodp : p1 % c = p2 % c) :
    2 * p1 < p2 := by
  have hp_lt : p1 < p2 := by
    by_contra! hle
    have : d * p2 ^ 2 ≤ d * p1 ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hle 2)
    have : k1 ^ 2 < k2 ^ 2 := Nat.pow_lt_pow_left hk (by decide)
    omega
  have hp2_pos : 0 < p2 := by omega
  have hsq_diff : (k1 * p2) ^ 2 = (k2 * p1) ^ 2 + c * (p2 ^ 2 - p1 ^ 2) := by
    have hp2_ge : p1 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hp_lt.le 2
    zify [hp2_ge]
    have h1z : (k1 : ℤ) ^ 2 = (d : ℤ) * (p1 : ℤ) ^ 2 + (c : ℤ) := by exact_mod_cast heq1
    have h2z : (k2 : ℤ) ^ 2 = (d : ℤ) * (p2 : ℤ) ^ 2 + (c : ℤ) := by exact_mod_cast heq2
    nlinarith
  have hkp_lt : k2 * p1 < k1 * p2 := by
    have hp2_gt : p1 ^ 2 < p2 ^ 2 := Nat.pow_lt_pow_left hp_lt (by decide)
    have : (k2 * p1) ^ 2 < (k1 * p2) ^ 2 := by
      rw [hsq_diff]
      have : 0 < c * (p2 ^ 2 - p1 ^ 2) := Nat.mul_pos hc (by omega)
      omega
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hdvd : c ∣ k1 * p2 - k2 * p1 := by
    have hmod_eq : (k1 * p2) % c = (k2 * p1) % c := by
      rw [Nat.mul_mod, hmodk, ← hmodp, ← Nat.mul_mod, mul_comm]
    exact (Nat.modEq_iff_dvd' hkp_lt.le).mp hmod_eq.symm
  have hge_c : c ≤ k1 * p2 - k2 * p1 := Nat.le_of_dvd (by omega) hdvd
  have hprod_eq : (k1 * p2 - k2 * p1) * (k1 * p2 + k2 * p1) = c * (p2 ^ 2 - p1 ^ 2) := by
    have hle : k2 * p1 ≤ k1 * p2 := hkp_lt.le
    have hp2_ge : p1 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hp_lt.le 2
    zify [hle, hp2_ge]
    have hsqz : ((k1 : ℤ) * (p2 : ℤ)) ^ 2 =
        ((k2 : ℤ) * (p1 : ℤ)) ^ 2 + (c : ℤ) * ((p2 : ℤ) ^ 2 - (p1 : ℤ) ^ 2) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hsq_diff
      push_cast [Nat.cast_sub hp2_ge] at this
      exact this
    nlinarith [hsqz]
  have hsum_le : k1 * p2 + k2 * p1 ≤ p2 ^ 2 - p1 ^ 2 := by
    have h1 : c * (k1 * p2 + k2 * p1) ≤ c * (p2 ^ 2 - p1 ^ 2) := by
      rw [← hprod_eq]
      exact Nat.mul_le_mul_right _ hge_c
    exact Nat.le_of_mul_le_mul_left h1 hc
  have hk1_gt : p1 < k1 := by
    by_contra! hle
    have : k1 ^ 2 ≤ p1 ^ 2 := Nat.pow_le_pow_left hle 2
    have : p1 ^ 2 ≤ d * p1 ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hk2_gt : p2 < k2 := by
    by_contra! hle
    have : k2 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hle 2
    have : p2 ^ 2 ≤ d * p2 ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2p : 2 * p1 * p2 < p2 ^ 2 := by
    have hlt1 : p1 * p2 < k1 * p2 := Nat.mul_lt_mul_of_pos_right hk1_gt hp2_pos
    have hlt2 : p2 * p1 ≤ k2 * p1 := Nat.mul_le_mul_right p1 hk2_gt.le
    have : p2 ^ 2 - p1 ^ 2 ≤ p2 ^ 2 := Nat.sub_le _ _
    nlinarith
  nlinarith

private lemma large_bad_bound {c T0 X : ℕ} (hc : 0 < c) (hX : 20 ≤ X)
    (hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2) :
    ((Finset.Icc T0 X).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ X / 10 < p ∧ p < 2 * X ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)).card ≤ 2000 * c ^ 2 := by
  set LargeBad := (Finset.Icc T0 X).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ X / 10 < p ∧ p < 2 * X ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)
  let L := X / 10 + 1
  have h2X_lt : 2 * X < 32 * L := by dsimp [L]; omega
  have hex : ∀ t : ℕ, t ∈ LargeBad →
      ∃ p : ℕ, p.Prime ∧ X / 10 < p ∧ p < 2 * X ∧ p ^ 2 ∣ (2 * t) ^ 2 - c :=
    fun t ht => (Finset.mem_filter.mp ht).2
  let pickP : ℕ → ℕ := fun t =>
    if h : t ∈ LargeBad then Classical.choose (hex t h) else 0
  have hpick : ∀ t (ht : t ∈ LargeBad),
      (pickP t).Prime ∧ X / 10 < pickP t ∧ pickP t < 2 * X ∧ (pickP t) ^ 2 ∣ (2 * t) ^ 2 - c := by
    intro t ht
    dsimp only [pickP]
    rw [dif_pos ht]
    exact Classical.choose_spec (hex t ht)
  let pickD : ℕ → ℕ := fun t => ((2 * t) ^ 2 - c) / (pickP t) ^ 2
  have hdyadic : ∀ p, L ≤ p → p < 32 * L → ∃ j : Fin 5, 2 ^ j.val * L ≤ p ∧ p < 2 ^ (j.val + 1) * L := by
    intro p hlo hhi
    by_cases h1 : p < 2 * L
    · exact ⟨⟨0, by decide⟩, by simp; omega, by simp; omega⟩
    by_cases h2 : p < 4 * L
    · exact ⟨⟨1, by decide⟩, by simp; omega, by simp; omega⟩
    by_cases h3 : p < 8 * L
    · exact ⟨⟨2, by decide⟩, by simp; omega, by simp; omega⟩
    by_cases h4 : p < 16 * L
    · exact ⟨⟨3, by decide⟩, by simp; omega, by simp; omega⟩
    exact ⟨⟨4, by decide⟩, by simp; omega, by simp; omega⟩
  let pickJ : ℕ → Fin 5 := fun t =>
    if h : t ∈ LargeBad then
      Classical.choose (hdyadic (pickP t) (by have := (hpick t h).2.1; dsimp [L]; omega)
        ((hpick t h).2.2.1.trans h2X_lt))
    else ⟨0, by decide⟩
  have hpickJ : ∀ t (ht : t ∈ LargeBad),
      2 ^ (pickJ t).val * L ≤ pickP t ∧ pickP t < 2 ^ ((pickJ t).val + 1) * L := by
    intro t ht
    dsimp only [pickJ]
    rw [dif_pos ht]
    exact Classical.choose_spec (hdyadic (pickP t) (by have := (hpick t ht).2.1; dsimp [L]; omega)
      ((hpick t ht).2.2.1.trans h2X_lt))
  let f : ℕ → (ℕ × ℕ) × (ℕ × Fin 5) := fun t => ((pickD t, (2 * t) % c), (pickP t % c, pickJ t))
  let target := (Finset.range 400 ×ˢ Finset.range c) ×ˢ (Finset.range c ×ˢ (Finset.univ : Finset (Fin 5)))
  have hle : LargeBad.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      have hpt := hpick t ht
      have htI := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      have hdiv_eq : pickD t * (pickP t) ^ 2 = (2 * t) ^ 2 - c := Nat.div_mul_cancel hpt.2.2.2
      have hX_lt_10p : X < 10 * pickP t := by omega
      have hd_lt : pickD t < 400 := by
        have h1 : pickD t * (pickP t) ^ 2 < 400 * (pickP t) ^ 2 := calc
          pickD t * (pickP t) ^ 2 = (2 * t) ^ 2 - c := hdiv_eq
          _ ≤ (2 * t) ^ 2 := Nat.sub_le _ _
          _ ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ < (20 * pickP t) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
          _ = 400 * (pickP t) ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right h1
      change f t ∈ target
      dsimp only [f, target]
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      exact ⟨⟨hd_lt, Nat.mod_lt _ hc⟩, Nat.mod_lt _ hc⟩
    · intro t1 ht1 t2 ht2 hfeq
      by_contra hne
      have hd_eq : pickD t1 = pickD t2 := congrArg (fun x => x.1.1) hfeq
      have hmk_eq : (2 * t1) % c = (2 * t2) % c := congrArg (fun x => x.1.2) hfeq
      have hmp_eq : pickP t1 % c = pickP t2 % c := congrArg (fun x => x.2.1) hfeq
      have hj_eq : pickJ t1 = pickJ t2 := congrArg (fun x => x.2.2) hfeq
      have hpt1 := hpick t1 ht1
      have hpt2 := hpick t2 ht2
      have ht1I := Finset.mem_Icc.mp (Finset.mem_filter.mp ht1).1
      have ht2I := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2).1
      have heq1 : (2 * t1) ^ 2 = pickD t1 * (pickP t1) ^ 2 + c := by
        have hsub := Nat.div_mul_cancel hpt1.2.2.2
        have hlt := hT0 t1 ht1I.1
        dsimp [pickD]
        omega
      have heq2 : (2 * t2) ^ 2 = pickD t1 * (pickP t2) ^ 2 + c := by
        have hsub := Nat.div_mul_cancel hpt2.2.2.2
        have hlt := hT0 t2 ht2I.1
        rw [hd_eq]
        dsimp [pickD]
        omega
      have hd1 : 1 ≤ pickD t1 := by
        have hlt := hT0 t1 ht1I.1
        by_contra! hz
        have : pickD t1 = 0 := by omega
        rw [this, zero_mul, zero_add] at heq1
        omega
      have hj1 := hpickJ t1 ht1
      have hj2 := hpickJ t2 ht2
      rw [← hj_eq] at hj2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := large_prime_double_step hc hd1 (by omega : 2 * t1 < 2 * t2) heq1 heq2 hmk_eq hmp_eq
        rw [pow_succ'] at hj2
        nlinarith
      · have hstep := large_prime_double_step hc hd1 (by omega : 2 * t2 < 2 * t1) heq2 heq1 hmk_eq.symm hmp_eq.symm
        rw [pow_succ'] at hj1
        nlinarith
  have htarget : target.card = 2000 * c ^ 2 := by
    simp [target, Finset.card_product]
    ring
  omega

private lemma exists_squarefree_succ (c B : ℕ) (hc : Squarefree c) (hc1 : 1 < c) :
    ∃ m : ℕ, B < m ∧ Squarefree m ∧ IsSquare (c + m) := by
  let T0 := c + B + 1
  let X := 10 * (T0 + 2000 * c ^ 2 + 10)
  have hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2 := by
    intro t ht
    have : c < t := by dsimp [T0] at ht; omega
    nlinarith
  set I := Finset.Icc T0 X
  set SmallBad := I.filter (fun t => ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)
  set LargeBad := I.filter (fun t => ∃ p : ℕ, p.Prime ∧ X / 10 < p ∧ p < 2 * X ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)
  have hsmall : 5 * SmallBad.card ≤ 3 * X := small_bad_bound (X := X) hc hT0
  have hlarge : LargeBad.card ≤ 2000 * c ^ 2 :=
    large_bad_bound (X := X) (by omega) (by dsimp [X]; omega) hT0
  have hIcard : I.card = X + 1 - T0 := by simp [I, Nat.card_Icc]
  have hXdef : X = 10 * (T0 + 2000 * c ^ 2 + 10) := rfl
  have hlt : (SmallBad ∪ LargeBad).card < I.card := by
    have hu : (SmallBad ∪ LargeBad).card ≤ SmallBad.card + LargeBad.card := Finset.card_union_le _ _
    omega
  obtain ⟨t, htI, htbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have htlo : T0 ≤ t := (Finset.mem_Icc.mp htI).1
  have hthi : t ≤ X := (Finset.mem_Icc.mp htI).2
  have hct : c < (2 * t) ^ 2 := hT0 t htlo
  refine ⟨(2 * t) ^ 2 - c, ?_, ?_, ?_⟩
  · have hcb : c + B < (2 * t) ^ 2 := by
      dsimp [T0] at htlo
      nlinarith
    omega
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hpsq : p ^ 2 ∣ (2 * t) ^ 2 - c := by simpa [pow_two] using hdvd
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      exact prime_sq_dvd_sub_not_two hc hct hpsq
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hplt : p < 2 * X := by
      have hpos : 0 < (2 * t) ^ 2 - c := by omega
      have hle : p ^ 2 ≤ (2 * t) ^ 2 - c := Nat.le_of_dvd hpos hpsq
      have hlt2 : p ^ 2 < (2 * X) ^ 2 := by
        have : (2 * t) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      by_contra! hge
      have := Nat.pow_le_pow_left hge 2
      omega
    apply htbad
    by_cases hple : p ≤ X / 10
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htI, p, hp, hp3, hple, hpsq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htI, p, hp, by omega, hplt, hpsq⟩)
  · refine ⟨2 * t, ?_⟩
    rw [Nat.add_sub_of_le hct.le, pow_two]

private lemma exists_eligible (used : Finset ℕ) (prev : ℕ) (h1 : 1 < prev) (hsf : Squarefree prev) :
    ∃ m : ℕ, eligible used prev m := by
  let B := max 1 (used.sup id)
  obtain ⟨m, hmB, hmsf, hmsq⟩ := exists_squarefree_succ prev B hsf h1
  refine ⟨m, ?_, hmsf, ?_, hmsq⟩
  · have : 1 ≤ B := le_max_left _ _
    omega
  · intro hmem
    have hle : m ≤ used.sup id := Finset.le_sup (f := id) hmem
    have : used.sup id ≤ B := le_max_right _ _
    omega

private noncomputable def nextVal (l : List ℕ) : ℕ :=
  sInf {m : ℕ | eligible l.toFinset (l.getLastD 0) m}

private noncomputable def build : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => build n ++ [nextVal (build n)]

private lemma getLastD_mem_of_ne_nil (l : List ℕ) (d : ℕ) (hne : l ≠ []) : l.getLastD d ∈ l := by
  induction l generalizing d with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      rw [List.getLastD_cons]
      exact List.mem_cons_of_mem a (ih a (List.cons_ne_nil b tl'))

private lemma build_spec (n : ℕ) :
    (build n).length = n + 1 ∧
      (∀ x ∈ build n, 1 < x ∧ Squarefree x) ∧
      (build n).headD 0 = 2 := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, rfl⟩
    intro x hx
    simp only [build, List.mem_singleton] at hx
    subst hx
    exact ⟨by decide, Nat.prime_two.squarefree⟩
  | succ n ih =>
    obtain ⟨hlen, hall, hhead⟩ := ih
    have hne : build n ≠ [] := by intro h; simp [h] at hlen
    have hlast_mem : (build n).getLastD 0 ∈ build n := getLastD_mem_of_ne_nil (build n) 0 hne
    obtain ⟨h1, hsf⟩ := hall _ hlast_mem
    have hex := exists_eligible (build n).toFinset ((build n).getLastD 0) h1 hsf
    have hmem : eligible (build n).toFinset ((build n).getLastD 0) (nextVal (build n)) :=
      Nat.sInf_mem hex
    refine ⟨by simp [build, hlen], ?_, ?_⟩
    · intro x hx
      simp only [build, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · exact ⟨hmem.1, hmem.2.1⟩
    · cases hbn : build n with
      | nil => exact absurd hbn hne
      | cons hd tl =>
        simp only [hbn, List.headD_cons] at hhead
        simp [build, hbn, hhead]

private noncomputable def seq (n : ℕ) : ℕ :=
  if n = 0 then 0 else (build (n - 1)).getLastD 0

private lemma build_getLastD_eq (n : ℕ) : (build n).getLastD 0 = seq (n + 1) := by
  simp [seq]

private lemma build_mem_iff (n : ℕ) (x : ℕ) :
    x ∈ build n ↔ x ∈ (Finset.Icc 1 (n + 1)).image seq := by
  induction n with
  | zero =>
    simp [build, seq]
  | succ n ih =>
    have hI : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.image_insert, Finset.mem_insert]
    simp only [build, List.mem_append, List.mem_singleton, ih, or_comm]
    have hlast : seq (n + 2) = nextVal (build n) := by
      simp [seq, build]
    rw [hlast]

private lemma build_toFinset_eq (n : ℕ) :
    (build n).toFinset = (Finset.Icc 1 (n + 1)).image seq := by
  ext x
  rw [List.mem_toFinset, build_mem_iff]

end OeisA076043H1

theorem OMA.solution : OMA.R_oeis_a076043_R1.H1 := by
  refine ⟨OeisA076043H1.seq, ?_, ?_⟩
  · simp [OeisA076043H1.seq, OeisA076043H1.build]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hspec := OeisA076043H1.build_spec k
    have hne : OeisA076043H1.build k ≠ [] := by intro h; simp [h] at hspec
    have hlast_mem : (OeisA076043H1.build k).getLastD 0 ∈ OeisA076043H1.build k :=
      OeisA076043H1.getLastD_mem_of_ne_nil _ 0 hne
    obtain ⟨h1, hsf⟩ := hspec.2.1 _ hlast_mem
    have hex := OeisA076043H1.exists_eligible (OeisA076043H1.build k).toFinset
      ((OeisA076043H1.build k).getLastD 0) h1 hsf
    have hnext : OeisA076043H1.seq (k + 1 + 1) = OeisA076043H1.nextVal (OeisA076043H1.build k) := by
      simp [OeisA076043H1.seq, OeisA076043H1.build]
    rw [hnext, ← OeisA076043H1.build_toFinset_eq k, ← OeisA076043H1.build_getLastD_eq k]
    refine ⟨Nat.sInf_mem hex, fun m hm => Nat.sInf_le hm⟩
