import OMAReductions.R_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095_R1

-- Proof of nearest-neighbour-spacing-on-the-sphere-is-exponential-p-0095.R1.H1
-- Proves the alternating binomial telescoping identity:
--   sum_{k=1}^M (-1)^{k-1} C(d, k) = 1 - (-1)^M C(d - 1, M)  for d >= 1,
-- averages over finite E n to sandwich |Close n t| / |E n| between even and odd
-- Bonferroni partial sums, and uses convergence of the Taylor series of 1 - exp(-t).

open OMA.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095
section
open Classical

private lemma E_fin (n : ℕ) : (E n).Finite := by
  have hsub : E n ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ)) := by
    intro x hx i _
    have hsum : ∑ j : Fin 3, x j ^ 2 = (n : ℤ) := hx
    have hle : x i ^ 2 ≤ (n : ℤ) := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin 3 => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith
    have hsq_ge : |x i| ≤ x i ^ 2 := by
      have h0 : 0 ≤ |x i| := abs_nonneg (x i)
      have h1 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
      nlinarith
    exact abs_le.mp (le_trans hsq_ge hle)
  have hpi : (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  exact hpi.subset hsub

private lemma alt_binom_telescope (d M : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (Nat.choose d k : ℝ) =
      1 - (-1 : ℝ) ^ M * (Nat.choose (d - 1) M : ℝ) := by
  induction M with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hpas : (Nat.choose d (m + 1) : ℝ) =
        (Nat.choose (d - 1) m : ℝ) + (Nat.choose (d - 1) (m + 1) : ℝ) := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
    rw [hpas]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private lemma bonferroni_even (d m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * (Nat.choose d k : ℝ) ≤
      if 0 < d then (1 : ℝ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [lt_self_iff_false, ↓reduceIte]
    have h0 : ∀ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * (Nat.choose 0 k : ℝ) = 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    rw [Finset.sum_eq_zero h0]
  · have hd1 : 1 ≤ d := by omega
    rw [if_pos (by omega : 0 < d), alt_binom_telescope d (2 * m) hd1]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (d - 1) (2 * m) : ℝ) := Nat.cast_nonneg _
    linarith

private lemma bonferroni_odd (d m : ℕ) :
    (if 0 < d then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) * (Nat.choose d k : ℝ) := by
  by_cases hd : d = 0
  · subst hd
    simp only [lt_self_iff_false, ↓reduceIte]
    have h0 : ∀ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) * (Nat.choose 0 k : ℝ) = 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
    rw [Finset.sum_eq_zero h0]
  · have hd1 : 1 ≤ d := by omega
    rw [if_pos (by omega : 0 < d), alt_binom_telescope d (2 * m + 1) hd1]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd]
    have hnonneg : (0 : ℝ) ≤ (Nat.choose (d - 1) (2 * m + 1) : ℝ) := Nat.cast_nonneg _
    linarith

private lemma tendsto_alt_exp (t : ℝ) :
    Filter.Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds (1 - Real.exp (-t))) := by
  have hsum : HasSum (fun k : ℕ => (-t) ^ k / (k.factorial : ℝ)) (Real.exp (-t)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-t)
  have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), (-t) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-t))) :=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub : Filter.Tendsto
      (fun M : ℕ => 1 - ∑ k ∈ Finset.range (M + 1), (-t) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-t))) :=
    tendsto_const_nhds.sub htend
  refine hsub.congr fun M => ?_
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hrew : ∑ k ∈ Finset.range M, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ) =
      -(∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp only [Nat.add_sub_cancel]
      have hpow : (-t) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) := by
        rw [← mul_pow]; ring_nf
      rw [hpow, pow_succ]
      ring
  linarith

theorem OMA.solution : OMA.R_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095_R1.H1 := by
  intro t δ ht hδ
  have htend := tendsto_alt_exp t
  rw [Metric.tendsto_atTop] at htend
  rcases htend (δ / 2) (by linarith) with ⟨M0, hM0⟩
  let m : ℕ := M0
  let M : ℕ := 2 * m + 1
  let η : ℝ := δ / (2 * ((M : ℝ) + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  refine ⟨M, η, hη, fun n hcard hMom => ?_⟩
  have hEfin : (E n).Finite := E_fin n
  let S : Finset (Fin 3 → ℤ) := hEfin.toFinset
  have hScard : (S.card : ℝ) = ((E n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card (E n) hEfin).symm
  have hNpos : (0 : ℝ) < ((E n).ncard : ℝ) := Nat.cast_pos.mpr hcard
  let deg : (Fin 3 → ℤ) → ℕ := fun x =>
    ({y : Fin 3 → ℤ | y ∈ E n ∧ y ≠ x ∧
      ((E n).ncard : ℝ) / 4 *
        (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}).ncard
  have hdeg_pos_iff : ∀ x ∈ S, 0 < deg x ↔ x ∈ Close n t := by
    intro x hx
    have hxE : x ∈ E n := hEfin.mem_toFinset.mp hx
    have hnbhd_fin : ({y : Fin 3 → ℤ | y ∈ E n ∧ y ≠ x ∧
        ((E n).ncard : ℝ) / 4 *
          (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}).Finite :=
      hEfin.subset fun y hy => hy.1
    rw [Set.ncard_pos hnbhd_fin]
    constructor
    · rintro ⟨y, hyE, hyx, hle⟩
      exact ⟨hxE, y, hyE, hyx, hle⟩
    · rintro ⟨_, y, hyE, hyx, hle⟩
      exact ⟨y, hyE, hyx, hle⟩
  have hclose_sum : ((Close n t).ncard : ℝ) = ∑ x ∈ S, if 0 < deg x then (1 : ℝ) else 0 := by
    have hCfin : (Close n t).Finite := hEfin.subset fun x hx => hx.1
    rw [Set.ncard_eq_toFinset_card (Close n t) hCfin]
    have hfilt : hCfin.toFinset = S.filter (fun x => 0 < deg x) := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      constructor
      · intro hx
        have hxS : x ∈ S := hEfin.mem_toFinset.mpr hx.1
        exact ⟨hxS, (hdeg_pos_iff x hxS).mpr hx⟩
      · rintro ⟨hxS, hpos⟩
        exact (hdeg_pos_iff x hxS).mp hpos
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have htsum_eq : ∀ k : ℕ,
      (∑' x : Fin 3 → ℤ, if x ∈ E n then (Nat.choose (deg x) k : ℝ) else 0) =
        ∑ x ∈ S, (Nat.choose (deg x) k : ℝ) := by
    intro k
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [hEfin.mem_toFinset.mp hx]
    · intro x hx
      have hx' : x ∉ E n := by simpa [S, Set.Finite.mem_toFinset] using hx
      simp [hx']
  -- Lower bound from 2*m
  have hlow_sum :
      ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) *
        ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) ≤
      ((Close n t).ncard : ℝ) / ((E n).ncard : ℝ) := by
    rw [hclose_sum]
    have hstep :
        ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) *
          ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) =
        (∑ x ∈ S, ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * (Nat.choose (deg x) k : ℝ)) /
          ((E n).ncard : ℝ) := by
      have h1 : ∀ k ∈ Finset.Icc 1 (2 * m),
          (-1 : ℝ) ^ (k - 1) * ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) =
          ∑ x ∈ S, ((-1 : ℝ) ^ (k - 1) * (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ) := by
        intro k _
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
    rw [hstep]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact Finset.sum_le_sum fun x _ => bonferroni_even (deg x) m
  -- Upper bound from 2*m+1
  have hup_sum :
      ((Close n t).ncard : ℝ) / ((E n).ncard : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) *
        ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) := by
    rw [hclose_sum]
    have hstep :
        ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) *
          ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) =
        (∑ x ∈ S, ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) * (Nat.choose (deg x) k : ℝ)) /
          ((E n).ncard : ℝ) := by
      have h1 : ∀ k ∈ Finset.Icc 1 (2 * m + 1),
          (-1 : ℝ) ^ (k - 1) * ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) =
          ∑ x ∈ S, ((-1 : ℝ) ^ (k - 1) * (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ) := by
        intro k _
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
    rw [hstep]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact Finset.sum_le_sum fun x _ => bonferroni_odd (deg x) m
  -- Bound the moment approximation error for any L <= M
  have herr : ∀ L : ℕ, L ≤ M →
      |(∑ k ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (k - 1) *
          ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ))) -
        (∑ k ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ)))| < δ / 2 := by
    intro L hLM
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.Icc 1 L,
          ((-1 : ℝ) ^ (k - 1) * ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) -
            (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ)))|
          ≤ ∑ k ∈ Finset.Icc 1 L,
              |(-1 : ℝ) ^ (k - 1) * ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) -
                (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 L, η := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
            have hmk := hMom k hk1 (le_trans hkL hLM)
            rw [htsum_eq k] at hmk
            have hfac : (-1 : ℝ) ^ (k - 1) * ((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) -
                (-1 : ℝ) ^ (k - 1) * (t ^ k / (k.factorial : ℝ)) =
                (-1 : ℝ) ^ (k - 1) * (((∑ x ∈ S, (Nat.choose (deg x) k : ℝ)) / ((E n).ncard : ℝ)) -
                  t ^ k / (k.factorial : ℝ)) := by ring
            rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hmk.le
      _ = ((Finset.Icc 1 L).card : ℝ) * η := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < δ / 2 := by
            have hcardL : (Finset.Icc 1 L).card = L := by simp
            rw [hcardL]
            have hLlt : (L : ℝ) < (M : ℝ) + 1 := by
              have : (L : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hLM
              linarith
            dsimp [η]
            have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
            have hmul : (L : ℝ) * (δ / (2 * ((M : ℝ) + 1))) <
                ((M : ℝ) + 1) * (δ / (2 * ((M : ℝ) + 1))) :=
              mul_lt_mul_of_pos_right hLlt (div_pos hδ (by positivity))
            have hsimp : ((M : ℝ) + 1) * (δ / (2 * ((M : ℝ) + 1))) = δ / 2 := by
              field_simp [ne_of_gt hMpos]
            linarith
  have heven_tail := hM0 (2 * m) (by omega)
  have hodd_tail := hM0 (2 * m + 1) (by omega)
  rw [Real.dist_eq] at heven_tail hodd_tail
  have heven_err := herr (2 * m) (by omega)
  have hodd_err := herr (2 * m + 1) (le_refl M)
  rw [abs_lt] at heven_tail hodd_tail heven_err hodd_err ⊢
  constructor <;> linarith

end
