import OMAStatements.S_oeis_a292306

open Filter Finset Asymptotics
open scoped Topology BigOperators

namespace OMA.S_oeis_a292306

private lemma twice_sum_succ (k : ℕ) :
    (∑ i ∈ range k, (i + 1)) * 2 = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mul, ih]
    ring

private lemma card_sq_le {n : ℕ} (p : Nat.Partition n) (hp : p.parts.Nodup) :
    p.parts.card ^ 2 ≤ 2 * n := by
  let s := p.parts.toFinset
  have hs : s.val = p.parts := Multiset.dedup_eq_self.mpr hp
  let e := s.orderEmbOfFin rfl
  have heAux (j : ℕ) (hj : j < s.card) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero => exact p.parts_pos (Multiset.mem_toFinset.mp (s.orderEmbOfFin_mem _ _))
    | succ j ih =>
      have hjprev : j < s.card := by omega
      have hstep := e.strictMono (show (⟨j, hjprev⟩ : Fin s.card) < ⟨j + 1, hj⟩ from
        Nat.lt_succ_self j)
      have := ih hjprev
      omega
  have he (i : Fin s.card) : i.val + 1 ≤ e i := heAux i.val i.isLt
  have hsum : (∑ i ∈ range s.card, (i + 1)) ≤ n := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    calc
      _ ≤ ∑ i, e i := sum_le_sum fun i _ => he i
      _ = ∑ x ∈ s, x := by
        have hmap : map e.toEmbedding univ = s := map_orderEmbOfFin_univ s rfl
        change (∑ i, e.toEmbedding i) = _
        simpa only [hmap] using (sum_map univ e.toEmbedding (fun x => x)).symm
      _ = n := by rw [sum_eq_multiset_sum, hs]; simpa using p.parts_sum
  have ht := twice_sum_succ s.card
  rw [← hs]
  change s.card ^ 2 ≤ 2 * n
  nlinarith

private lemma exists_partition {n k : ℕ} (hk : (k + 1) * (k + 2) ≤ 2 * n) :
    ∃ p : Nat.Partition n, p.parts.Nodup ∧ p.parts.card = k + 1 := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩
  let s := (range k).map e
  let t := ∑ i ∈ range k, (i + 1)
  let m := n - t
  have ht : t * 2 = k * (k + 1) := twice_sum_succ k
  have hnt : t + (k + 1) ≤ n := by nlinarith
  have hm : k < m := by dsimp [m]; omega
  have hsm : ∀ x ∈ s, 0 < x ∧ x ≤ k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    have := mem_range.mp hi
    change 0 < i + 1 ∧ i + 1 ≤ k
    omega
  have hms : m ∉ s := fun h => (Nat.not_le_of_lt hm) (hsm m h).2
  have hsum : ∑ x ∈ insert m s, x = n := by
    rw [sum_insert hms, sum_map]
    change m + t = n
    dsimp [m]
    omega
  let p : Nat.Partition n :=
    ⟨(insert m s).val, fun {i} hi => by
      change i ∈ insert m s at hi
      rcases mem_insert.mp hi with rfl | hi
      · omega
      · exact (hsm i hi).1,
      by simpa [sum_eq_multiset_sum] using hsum⟩
  refine ⟨p, (insert m s).nodup, ?_⟩
  change (insert m s).card = k + 1
  rw [card_insert_of_notMem hms, card_map, card_range]

private lemma bounds {n : ℕ} (hn : 2 ≤ n) :
    (n ^ n) ^ ((2 * n).sqrt - 1) ≤ a n ∧
      a n ≤ 2 ^ n * (n ^ n) ^ (2 * n).sqrt := by
  have hr : 2 ≤ (2 * n).sqrt := Nat.le_sqrt.2 (by omega)
  have hsq := Nat.sqrt_le (2 * n)
  let k := (2 * n).sqrt - 2
  have hk : k + 2 = (2 * n).sqrt := by dsimp [k]; omega
  obtain ⟨p, hp, hpc⟩ := exists_partition
    (show (k + 1) * (k + 2) ≤ 2 * n from by
      rw [hk]
      exact (Nat.mul_le_mul_right _ (by omega)).trans hsq)
  constructor
  · rw [show (2 * n).sqrt - 1 = p.parts.card by omega]
    unfold a
    have hmem : p ∈ (univ : Finset (Nat.Partition n)).filter (fun q => q.parts.Nodup) :=
      mem_filter.mpr ⟨mem_univ p, hp⟩
    exact single_le_sum (f := fun q : Nat.Partition n => (n ^ n) ^ q.parts.card)
      (fun _ _ => Nat.zero_le _) hmem
  · let s := (univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup)
    calc
      a n ≤ ∑ _ ∈ s, (n ^ n) ^ (2 * n).sqrt := by
        apply sum_le_sum
        intro q hq
        exact Nat.pow_le_pow_right (by positivity)
          (Nat.le_sqrt'.mpr (card_sq_le q (mem_filter.mp hq).2))
      _ = s.card * (n ^ n) ^ (2 * n).sqrt := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        calc
          s.card ≤ Fintype.card (Nat.Partition n) := by
            simpa using card_le_card (filter_subset (fun p : Nat.Partition n => p.parts.Nodup) univ)
          _ ≤ Fintype.card (Composition n) :=
            Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
              Nat.Partition.ofComposition_surj
          _ ≤ 2 ^ n := by rw [composition_card]; exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma log_bounds {n : ℕ} (hn : 2 ≤ n) :
    (√(2 * (n : ℝ)) - 2) * ((n : ℝ) * Real.log n) ≤ Real.log (a n : ℝ) ∧
    Real.log (a n : ℝ) ≤ (√(2 * (n : ℝ)) + 1) * ((n : ℝ) * Real.log n) := by
  obtain ⟨hl, hu⟩ := bounds hn
  let r := (2 * n).sqrt
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hnR
  have hr : 1 ≤ r := by
    apply Nat.le_sqrt.2
    dsimp
    omega
  have hfloor : (r : ℝ) ≤ √(2 * (n : ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' (2 * n)
  have hceil : √(2 * (n : ℝ)) ≤ (r : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' (2 * n)).le
  have hlR : ((n : ℝ) ^ n) ^ (r - 1) ≤ (a n : ℝ) := by exact_mod_cast hl
  have huR : (a n : ℝ) ≤ (2 : ℝ) ^ n * ((n : ℝ) ^ n) ^ r := by exact_mod_cast hu
  have ha : (0 : ℝ) < a n := (by positivity : 0 < ((n : ℝ) ^ n) ^ (r - 1)).trans_le hlR
  have hlLog := Real.log_le_log (by positivity) hlR
  have huLog := Real.log_le_log ha huR
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hr, Nat.cast_one] at hlLog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at huLog
  constructor
  · exact (mul_le_mul_of_nonneg_right (show √(2 * (n : ℝ)) - 2 ≤ (r : ℝ) - 1 by linarith)
      (by positivity)).trans hlLog
  · calc
      _ ≤ (n : ℝ) * Real.log 2 + (r : ℝ) * ((n : ℝ) * Real.log n) := huLog
      _ ≤ (n : ℝ) * Real.log n + √(2 * (n : ℝ)) * ((n : ℝ) * Real.log n) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog2 hn0.le)
          (mul_le_mul_of_nonneg_right hfloor (by positivity))
      _ = _ := by ring

private theorem equivalent : type_of% @main := by
  let s (n : ℕ) := √(2 * (n : ℝ))
  have hs : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        tendsto_natCast_atTop_atTop)
  apply IsLittleO.isEquivalent
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [eventually_ge_atTop 2,hs.eventually_ge_atTop (3/2/c+1/2)] with n hn h
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hn' : (0 : ℝ) < n := by linarith
  have hp : Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) = s n * n := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hn', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    unfold s
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [Pi.sub_apply,Real.norm_eq_abs,hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)
  have v := (div_le_iff₀ hc).mp (show 3/2/c ≤ s n-1/2 by linarith)
  have w := mul_le_mul_of_nonneg_right v (mul_nonneg hn'.le (Real.log_pos hn1).le)
  obtain ⟨l,u⟩ := log_bounds hn
  rw [abs_le]
  unfold s at *
  constructor <;> linarith only [l,u,w]

end OMA.S_oeis_a292306

theorem OMA.solution : type_of% @OMA.S_oeis_a292306.main :=
  OMA.S_oeis_a292306.equivalent
