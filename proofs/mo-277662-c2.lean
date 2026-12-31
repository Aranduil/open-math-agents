import OMAStatements.S_mo_277662_c2

open OMA.S_mo_277662_c2 Filter Topology Finset

private lemma l0 {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n k : ℕ) : 0 ≤ lossProb p n k := by
  have : 0 ≤ 1 - p := by linarith
  unfold lossProb; positivity

private lemma lz {p : ℝ} {n k : ℕ} (h : n < k) : lossProb p n k = 0 := by
  simp [lossProb, Nat.choose_eq_zero_of_lt h]

private lemma mom (p : ℝ) (n m : ℕ) :
    ∑ k ∈ range (n + 1), lossProb p n k * (k.choose m : ℝ) = (n.choose m : ℝ) * p ^ m := by
  rcases lt_or_ge n m with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega)]; simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show m + r + 1 = m + (r + 1) by ring, sum_range_add,
      sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hk)]; simp, zero_add]
    have key : ∀ j ∈ range (r + 1), lossProb p (m + r) (m + j) * ((m + j).choose m : ℝ) =
        ((m + r).choose m : ℝ) * p ^ m * (p ^ j * (1 - p) ^ (r - j) * (r.choose j : ℝ)) := fun j hj => by
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have := Nat.choose_mul (n := m + r) (k := m + j) (s := m) (by omega)
      rw [show m + r - m = r by omega, show m + j - m = j by omega] at this
      have h2 : ((m + r).choose (m + j) : ℝ) * ((m + j).choose m : ℝ) =
          ((m + r).choose m : ℝ) * (r.choose j : ℝ) := by exact_mod_cast this
      unfold lossProb; rw [show m + r - (m + j) = r - j by omega, pow_add]
      linear_combination (p ^ m * p ^ j * (1 - p) ^ (r - j)) * h2
    rw [sum_congr rfl key, ← mul_sum, ← add_pow]; simp

private lemma mom' (p : ℝ) (n m : ℕ) :
    ∑ k ∈ range (n + 1), lossProb p n k * ((n - k).choose m : ℝ) = (n.choose m : ℝ) * (1 - p) ^ m := by
  rw [← mom (1 - p) n m, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  unfold lossProb; rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, Nat.choose_symm hk']; ring

private lemma lsum (p : ℝ) (n : ℕ) : ∑ k ∈ range (n + 1), lossProb p n k = 1 := by simpa using mom p n 0

private lemma lle {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n k : ℕ) : lossProb p n k ≤ 1 := by
  rcases lt_or_ge n k with h | h
  · rw [lz h]; norm_num
  · rw [← lsum p n]; exact single_le_sum (fun i _ => l0 h0 h1 n i) (mem_range.2 (by omega))

private lemma newtL (n : ℕ) : Real.log (n.factorial : ℝ) = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * coeff m := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun k : ℕ => Real.log (k.factorial : ℝ)) n 0
  simp only [zero_add, smul_eq_mul, mul_one] at h; rw [h]
  refine sum_congr rfl fun m _ => ?_
  rw [fwdDiff_iter_eq_sum_shift, nsmul_eq_mul]; congr 1
  exact sum_congr rfl fun k _ => by simp

private lemma extS (f : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * f m = ∑ m ∈ range (N + 1), (n.choose m : ℝ) * f m :=
  sum_subset (fun _ hx => mem_range.2 (by rw [mem_range] at hx; omega))
    fun _ _ hx => by rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hx; omega)]; simp

private lemma nw (f : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), lossProb p n k * (∑ m ∈ range (k + 1), (k.choose m : ℝ) * f m) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (p ^ m * f m) := by
  rw [sum_congr rfl fun k hk => by rw [extS f (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_sum], sum_comm]
  exact sum_congr rfl fun m _ => by simp_rw [← mul_assoc]; rw [← sum_mul, mom]

private lemma nw' (f : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), lossProb p n k * (∑ m ∈ range (n - k + 1), ((n - k).choose m : ℝ) * f m) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * ((1 - p) ^ m * f m) := by
  rw [sum_congr rfl fun k _ => by rw [extS f (Nat.sub_le n k), mul_sum], sum_comm]
  exact sum_congr rfl fun m _ => by simp_rw [← mul_assoc]; rw [← sum_mul, mom']

private noncomputable def hh (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), lossProb p n k * Real.log (lossProb p n k)

private lemma logL {p : ℝ} (h0 : 0 < p) {n k : ℕ} (hk : k ≤ n) :
    lossProb p n k * Real.log (lossProb p n k) = lossProb p n k * Real.log (n.factorial : ℝ) -
      lossProb p n k * Real.log (k.factorial : ℝ) - lossProb p n k * Real.log ((n - k).factorial : ℝ) +
      lossProb p n k * k * Real.log p + lossProb p n k * ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
  by_cases hz : lossProb p n k = 0
  · simp [hz]
  · have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hq : (1 - p) ^ (n - k) ≠ 0 := fun h => hz (by unfold lossProb; rw [h, mul_zero])
    have hp : p ^ k ≠ 0 := by positivity
    have e : Real.log (lossProb p n k) = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ) -
        Real.log ((n - k).factorial : ℝ) + k * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
      unfold lossProb
      rw [Real.log_mul (mul_ne_zero hc hp) hq, Real.log_mul hc hp, Real.log_pow, Real.log_pow]
      have : (n.factorial : ℝ) = (n.choose k : ℝ) * k.factorial * (n - k).factorial := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul hc (by positivity)]; ring
    rw [e]; ring

private lemma hhEq {p : ℝ} (h0 : 0 < p) (n : ℕ) :
    hh p n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (coeff m * (1 - p ^ m - (1 - p) ^ m)) +
      n * (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  unfold hh
  rw [sum_congr rfl fun k hk => logL h0 (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul]; rw [lsum]
  have a1 := nw coeff p n; have a2 := nw' coeff p n; simp only [← newtL] at a1 a2
  have b1 := mom p n 1; have b2 := mom' p n 1; simp only [Nat.choose_one_right, pow_one] at b1 b2
  rw [a1, a2, b1, b2, newtL n, one_mul, ← sum_sub_distrib, ← sum_sub_distrib,
    sum_congr rfl fun m _ => show (n.choose m : ℝ) * coeff m - (n.choose m : ℝ) * (p ^ m * coeff m) -
      (n.choose m : ℝ) * ((1 - p) ^ m * coeff m) = (n.choose m : ℝ) * (coeff m * (1 - p ^ m - (1 - p) ^ m)) by ring]
  ring

private noncomputable def FF (p : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  N * (1 - x 1) * (Real.log p + (1 - p) / p * Real.log (1 - p)) +
    ∑ m ∈ Icc 2 N, (N.choose m : ℝ) * coeff m * ((1 - p ^ m - (1 - p) ^ m) * (1 - x m) / (1 - (1 - p) ^ m))

private noncomputable def dd (p : ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  coeff m * ((1 - p ^ m - (1 - p) ^ m) * (1 - x m) / (1 - (1 - p) ^ m)) +
    if m = 1 then (1 - x 1) * (Real.log p + (1 - p) / p * Real.log (1 - p)) else 0

private lemma FFeq (p : ℝ) (x : ℕ → ℝ) (N : ℕ) : FF p x N = ∑ m ∈ range (N + 1), (N.choose m : ℝ) * dd p x m := by
  have c0 : coeff 0 = 0 := by simp [coeff]
  have c1 : coeff 1 = 0 := by simp [coeff, sum_range_succ]
  unfold FF dd; simp only [mul_add, sum_add_distrib]; rw [add_comm]; congr 1
  · symm; rw [← sum_subset (s₁ := Icc 2 N)]
    · exact sum_congr rfl fun _ _ => by ring
    · intro y hy; rw [mem_Icc] at hy; exact mem_range.2 (by omega)
    · intro y hy hy'; rcases (show y = 0 ∨ y = 1 by rw [mem_range] at hy; rw [mem_Icc] at hy'; omega) with rfl | rfl <;> simp [c0, c1]
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]; rcases N with _ | N <;> simp; ring

private lemma FFst {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (x y : ℕ → ℝ) (hxy : ∀ m, y m = (1 - p) ^ m * x m) (n : ℕ) :
    FF p y n = hh p n + ∑ k ∈ range (n + 1), lossProb p n k * FF p x (n - k) := by
  simp only [FFeq]; rw [nw', hhEq h0]
  have hn : (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (if m = 1 then (p * Real.log p + (1 - p) * Real.log (1 - p)) else 0) := by
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]; rcases n with _ | n <;> simp
  rw [hn, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have c0 : coeff 0 = 0 := by simp [coeff]
  have c1 : coeff 1 = 0 := by simp [coeff, sum_range_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dd, c0]
  · by_cases h : m = 1
    · subst h; simp only [dd, c1, hxy, if_true, pow_one, zero_mul, zero_add]; field_simp; ring
    · have : (1 - p) ^ m < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      have : 1 - (1 - p) ^ m ≠ 0 := by linarith
      simp only [dd, hxy, if_neg h, add_zero]; field_simp; ring

private lemma sSt {β : Type} (g : ℕ × β → ℝ) (n : ℕ) (s : ℕ → ℝ)
    (h : ∀ k, HasSum (fun y => g (k, y)) (s k)) (hz : ∀ k, n < k → ∀ y, g (k, y) = 0) :
    HasSum g (∑ k ∈ range (n + 1), s k) := by
  rw [show g = fun x => ∑ k ∈ range (n + 1), if x.1 = k then g x else 0 from funext fun ⟨a, y⟩ => by
    simp only [sum_ite_eq, mem_range]; split_ifs with h' <;> [rfl; exact hz a (by omega) y]]
  refine hasSum_sum fun k _ => ?_
  have hi : Function.Injective (fun y : β => (k, y)) := fun _ _ h => (Prod.mk.inj h).2
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def] using h k
  · rintro ⟨a, y⟩ hx; exact if_neg fun e => hx ⟨y, by subst e; rfl⟩

private lemma chn {α β : Type} (c : ℕ × β → α) (hc : Function.Bijective c) (p : ℝ) (n : ℕ)
    (P : α → ℝ) (Q : ℕ → β → ℝ) (hP : ∀ a y, P (c (a, y)) = lossProb p n a * Q (n - a) y) (M e : ℕ → ℝ)
    (hM : ∀ k, HasSum (Q k) (M k)) (he : ∀ k, HasSum (fun y => Q k y * Real.log (Q k y)) (e k)) :
    HasSum P (∑ k ∈ range (n + 1), lossProb p n k * M (n - k)) ∧
    HasSum (fun y => P y * Real.log (P y))
      (∑ k ∈ range (n + 1), (lossProb p n k * Real.log (lossProb p n k) * M (n - k) + lossProb p n k * e (n - k))) := by
  constructor
  · rw [← (Equiv.ofBijective c hc).hasSum_iff]
    exact sSt _ n _ (fun k => by simpa [Function.comp_def, hP] using (hM (n - k)).mul_left (lossProb p n k))
      fun k hk y => by simp [hP, lz hk]
  · rw [← (Equiv.ofBijective c hc).hasSum_iff]
    refine sSt _ n _ (fun k => (((hM (n - k)).mul_left (lossProb p n k * Real.log (lossProb p n k))).add
      ((he (n - k)).mul_left (lossProb p n k))).congr_fun fun y => ?_) fun k hk y => by simp [hP, lz hk]
    simp only [Function.comp_def, Equiv.ofBijective_apply, hP]
    by_cases h1 : lossProb p n k = 0; · simp [h1]
    by_cases h2 : Q (n - k) y = 0; · simp [h2]
    rw [Real.log_mul h1 h2]; ring

private lemma fCons {T : ℕ} (N : ℕ) (p : ℝ) (a : ℕ) (k : Fin T → ℕ) :
    pathProb N p (Fin.cons a k : Fin (T + 1) → ℕ) = lossProb p N a * pathProb (N - a) p k := by
  unfold pathProb; rw [tprod_fintype, tprod_fintype, Fin.prod_univ_succ]; congr 1
  refine prod_congr rfl fun t _ => ?_
  have e : ∑ s ∈ Iio t.succ, (Fin.cons a k : Fin (T + 1) → ℕ) s = a + ∑ s ∈ Iio t, k s := by
    rw [show Iio t.succ = univ.filter (· < t.succ) by ext; simp, show Iio t = univ.filter (· < t) by ext; simp,
      sum_filter, sum_filter, Fin.sum_univ_succ]; simp
  simp [remaining, e, Nat.sub_sub]

private lemma fMain {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (T : ℕ) : ∀ N : ℕ,
    HasSum (fun k : Fin T → ℕ => pathProb N p k) 1 ∧
    HasSum (fun k : Fin T → ℕ => pathProb N p k * Real.log (pathProb N p k)) (FF p (fun m => (1 - p) ^ (m * T)) N) := by
  induction T with
  | zero =>
    intro N; have e : ∀ k : Fin 0 → ℕ, pathProb N p k = 1 := fun k => by unfold pathProb; rw [tprod_fintype]; simp
    simp [e, FF]
  | succ T ih =>
    intro N
    have bij : Function.Bijective (fun x : ℕ × (Fin T → ℕ) => (Fin.cons x.1 x.2 : Fin (T + 1) → ℕ)) :=
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => let ⟨a, b⟩ := Fin.cons_inj.1 h; Prod.ext a b, fun k => ⟨(k 0, Fin.tail k), Fin.cons_self_tail k⟩⟩
    have c := chn _ bij p N (fun k => pathProb N p k) (fun n k => pathProb n p k) (fCons N p) (fun _ => 1) _
      (fun k => (ih k).1) (fun k => (ih k).2)
    refine ⟨by simpa [lsum] using c.1, ?_⟩
    rw [FFst h0 h1 (fun m => (1 - p) ^ (m * T)) (fun m => (1 - p) ^ (m * (T + 1))) (fun m => by ring) N]
    simpa [sum_add_distrib, hh] using c.2

private lemma mlt (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : Multipliable f := by
  refine ⟨⨅ s : Finset ℕ, ∏ i ∈ s, f i, ?_⟩
  have ha : Antitone fun s : Finset ℕ => ∏ i ∈ s, f i := fun s t hst => by
    show ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i; rw [← prod_sdiff hst]
    exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i) (prod_le_one (fun i _ => h0 i) fun i _ => h1 i)
  simpa [HasProd] using tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨s, rfl⟩; exact prod_nonneg fun i _ => h0 i⟩

private def cN (x : ℕ × (ℕ → ℕ)) : ℕ → ℕ | 0 => x.1 | t + 1 => x.2 t

private lemma nCons {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N a : ℕ) (k : ℕ → ℕ) :
    pathProb N p (cN (a, k)) = lossProb p N a * pathProb (N - a) p k := by
  have e : ∀ t : ℕ, lossProb p (remaining N (cN (a, k)) (t + 1)) (cN (a, k) (t + 1)) = lossProb p (remaining (N - a) k t) (k t) := fun t => by
    have : ∑ s ∈ Iio (t + 1), cN (a, k) s = a + ∑ s ∈ Iio t, k s := by
      rw [Nat.Iio_eq_range, sum_range_succ', add_comm, Nat.Iio_eq_range]; rfl
    unfold remaining; rw [this, Nat.sub_sub]; rfl
  unfold pathProb; rw [tprod_eq_zero_mul']
  · simp only [e]; rfl
  · exact mlt _ (fun _ => l0 h0 h1 _ _) (fun _ => lle h0 h1 _ _)

private lemma trf {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (N : ℕ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hpos : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ φ x) (B : ℝ) (S : ℕ → ℝ) (hB : ∀ T, S T ≤ B)
    (hS : ∀ T : ℕ, HasSum (fun k : Fin T → ℕ => φ (pathProb N p k)) (S T)) :
    Summable (fun k : ℕ → ℕ => φ (pathProb N p k)) := by
  have hp : ∀ k : ℕ → ℕ, Tendsto (fun T : ℕ => pathProb N p (fun t : Fin T => k t)) atTop (𝓝 (pathProb N p k)) := fun k => by
    have r : ∀ T, pathProb N p (fun t : Fin T => k t) = ∏ t ∈ range T, lossProb p (remaining N k t) (k t) := fun T => by
      unfold pathProb; rw [tprod_fintype, prod_range]
      exact prod_congr rfl fun t _ => by unfold remaining; rw [← Fin.map_valEmbedding_Iio, sum_map]; rfl
    simp only [r]; exact (mlt _ (fun _ => l0 h0 h1 _ _) (fun _ => lle h0 h1 _ _)).hasProd.tendsto_prod_nat
  refine summable_of_sum_le (c := B) (fun k => hpos _
    (ge_of_tendsto' (hp k) fun _ => by unfold pathProb; rw [tprod_fintype]; exact prod_nonneg fun _ _ => l0 h0 h1 _ _)
    (le_of_tendsto' (hp k) fun _ => by unfold pathProb; rw [tprod_fintype]; exact prod_le_one (fun _ _ => l0 h0 h1 _ _) fun _ _ => lle h0 h1 _ _)) fun s => ?_
  refine le_of_tendsto (tendsto_finsetSum _ fun k _ => (hφ.tendsto _).comp (hp k)) ?_
  have ev : ∀ᶠ T : ℕ in atTop, ∀ k ∈ s, ∀ l ∈ s, (∀ t : Fin T, k t = l t) → k = l := by
    rw [eventually_all_finset]; intro k _; rw [eventually_all_finset]; intro l _
    by_cases h : k = l
    · exact Eventually.of_forall fun _ _ => h
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
      filter_upwards [eventually_gt_atTop t] with T hT hh using absurd (hh ⟨t, hT⟩) ht
  filter_upwards [ev] with T hT; classical
  dsimp only [Function.comp_def]
  rw [← sum_image (f := fun k : Fin T → ℕ => φ (pathProb N p k)) (g := fun (k : ℕ → ℕ) (t : Fin T) => k t)
    fun k hk l hl h => hT k hk l hl fun t => congrFun h t]
  refine (sum_le_hasSum _ (fun k _ => hpos _
    (by unfold pathProb; rw [tprod_fintype]; exact prod_nonneg fun _ _ => l0 h0 h1 _ _)
    (by unfold pathProb; rw [tprod_fintype]; exact prod_le_one (fun _ _ => l0 h0 h1 _ _) fun _ _ => lle h0 h1 _ _)) (hS T)).trans (hB T)

private lemma unq {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (h A B : ℕ → ℝ) (hz : A 0 = B 0)
    (hA : ∀ n, A n = h n + ∑ k ∈ range (n + 1), lossProb p n k * A (n - k))
    (hB : ∀ n, B n = h n + ∑ k ∈ range (n + 1), lossProb p n k * B (n - k)) (n : ℕ) : A n = B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hz
    have a := hA n; have b := hB n; rw [sum_range_succ'] at a b
    rw [sum_congr rfl fun k hk => by rw [ih (n - (k + 1)) (by rw [mem_range] at hk; omega)]] at a
    have e : lossProb p n 0 = (1 - p) ^ n := by simp [lossProb]
    have : (1 - p) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    rw [e, Nat.sub_zero] at a b
    have : (1 - (1 - p) ^ n) * (A n - B n) = 0 := by linear_combination a - b
    rcases mul_eq_zero.1 this with h | h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_277662_c2.main := by
  intro N p h0 h1
  refine ⟨fun T => by unfold IsEntropy; simpa only [FF, one_mul] using (fMain h0 h1 T N).2, ?_⟩
  unfold IsEntropy
  suffices HasSum (fun k : ℕ → ℕ => pathProb N p k * Real.log (pathProb N p k)) (FF p (fun _ => 0) N) by
    simpa only [FF, sub_zero, mul_one] using this
  have s1 : ∀ n, Summable (fun k : ℕ → ℕ => pathProb n p k) := fun n =>
    trf h0 h1 n id continuous_id (fun _ h _ => h) 1 (fun _ => 1) (fun _ => le_rfl) fun T => (fMain h0 h1 T n).1
  have s2 : ∀ n, Summable (fun k : ℕ → ℕ => pathProb n p k * Real.log (pathProb n p k)) := fun n => by
    have hx : ∀ m T : ℕ, |1 - (1 - p) ^ (m * T)| ≤ 1 := fun m T => by
      have := pow_nonneg (show 0 ≤ 1 - p by linarith) (m * T)
      have := pow_le_one₀ (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith) (n := m * T)
      rw [abs_le]; constructor <;> linarith
    have hB : ∀ T : ℕ, -FF p (fun m => (1 - p) ^ (m * T)) n ≤
        |(n : ℝ) * (Real.log p + (1 - p) / p * Real.log (1 - p))| +
        ∑ m ∈ Icc 2 n, |(n.choose m : ℝ) * coeff m * ((1 - p ^ m - (1 - p) ^ m) / (1 - (1 - p) ^ m))| := fun T => by
      refine (neg_le_abs _).trans ((abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_))))
      · rw [show (n : ℝ) * (1 - (1 - p) ^ (1 * T)) * (Real.log p + (1 - p) / p * Real.log (1 - p)) =
            (1 - (1 - p) ^ (1 * T)) * (n * (Real.log p + (1 - p) / p * Real.log (1 - p))) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hx _ _)
      · rw [show (n.choose m : ℝ) * coeff m * ((1 - p ^ m - (1 - p) ^ m) * (1 - (1 - p) ^ (m * T)) / (1 - (1 - p) ^ m)) =
            (1 - (1 - p) ^ (m * T)) * ((n.choose m : ℝ) * coeff m * ((1 - p ^ m - (1 - p) ^ m) / (1 - (1 - p) ^ m))) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hx _ _)
    simpa using (trf h0 h1 n (fun x => -(x * Real.log x)) Real.continuous_mul_log.neg
      (fun _ h h' => by linarith [Real.mul_log_nonpos h h']) _ _ hB fun T => (fMain h0 h1 T n).2.neg).neg
  have cBij : Function.Bijective cN :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (congrFun h 0) (funext fun t => congrFun h (t + 1)),
     fun k => ⟨(k 0, fun t => k (t + 1)), funext fun t => by cases t <;> rfl⟩⟩
  have c := fun n => chn cN cBij p n (fun k => pathProb n p k) (fun n k => pathProb n p k)
    (nCons h0 h1 n) _ _ (fun k => (s1 k).hasSum) (fun k => (s2 k).hasSum)
  have zP : ∀ k : ℕ → ℕ, k ≠ 0 → pathProb 0 p k = 0 := fun k hk =>
    let ⟨t, ht⟩ := Function.ne_iff.1 hk
    tprod_of_exists_eq_zero ⟨t, lz (by simpa [remaining] using Nat.pos_of_ne_zero ht)⟩
  have zP' : pathProb 0 p (0 : ℕ → ℕ) = 1 := by simp [pathProb, remaining, lossProb]
  have m1 : ∀ n, ∑' k : ℕ → ℕ, pathProb n p k = 1 := unq h0 h1 (fun _ => 0) _ (fun _ => 1)
    (by rw [tsum_eq_single 0 zP, zP']) (fun n => by simpa using (c n).1.tsum_eq) (fun n => by simp [lsum])
  rw [← unq h0 h1 (hh p) (fun n => ∑' k : ℕ → ℕ, pathProb n p k * Real.log (pathProb n p k)) (FF p (fun _ => 0))
    (by rw [tsum_eq_single 0 fun k hk => by rw [zP k hk, zero_mul], zP']; simp [FF])
    (fun n => by have := (c n).2.tsum_eq; simpa only [m1, mul_one, sum_add_distrib, hh] using this)
    (fun n => FFst h0 h1 _ _ (fun _ => by simp) n) N]
  exact (s2 N).hasSum
