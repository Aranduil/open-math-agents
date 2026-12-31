import OMAReductions.R_mo_203696_R1_H2_R2

/-!
# A product bound for characters of exact order

The question about restricted digits is due to Roland Bacher (MO 203696).
We prove the primitive-character estimate of reduction mo-203696.R1.H2.R2.

Sample every tenth factor for L = floor(log₂ T) steps. Code the points on
the circle by a finite cover at scale 1/(2p¹⁰). Different orders up to T⁴
give different words, by expansion at this scale and separation of roots.

Give the symbol near 1 weight 1. A fixed power R of the single factor is
small enough off this neighborhood that all other weights sum to at most 1.
The word weights therefore sum to at most 2^L. At most T³ orders can have
a word of weight greater than T⁻². On the other orders, coprimality allows
the estimate to be used afresh in each of 3R consecutive blocks.
-/

open Finset

namespace ArcPack

lemma expand {P : ℕ} (hp : 0 < P) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : ‖z - w‖ ≤ 1 / (2 * (P : ℝ))) :
    (P : ℝ) * ‖z - w‖ ≤ 2 * ‖z^P - w^P‖ := by
  have hP : 0 < (P : ℝ) := by exact_mod_cast hp
  have powGap (i : ℕ) : ‖z^i - w^i‖ ≤ (i : ℝ) * ‖z - w‖ := by
    rw [← geom_sum₂_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [norm_mul, norm_pow, hz, hw] using
      (norm_sum_le (range i) (fun j => z^j * w^(i-1-j)))
  let f := fun i : ℕ => z^i * w^(P-1-i)
  have near (i : ℕ) (hi : i ∈ range P) : ‖w^(P-1) - f i‖ ≤ (1 : ℝ) / 2 := by
    have hi' := mem_range.mp hi
    have eq : w^(P-1) - f i = (w^i - z^i) * w^(P-1-i) := by
      rw [sub_mul, ← pow_add, show i + (P-1-i) = P-1 by omega]
    rw [eq, norm_mul, norm_pow, hw, one_pow, mul_one, norm_sub_rev]
    calc
      _ ≤ (i : ℝ) * ‖z - w‖ := powGap i
      _ ≤ (P : ℝ) * (1 / (2 * (P : ℝ))) :=
        mul_le_mul (by exact_mod_cast hi'.le) h (norm_nonneg _) hP.le
      _ = 1 / 2 := by field_simp
  have close : ‖(∑ _i ∈ range P, w^(P-1)) - ∑ i ∈ range P, f i‖ ≤ (P : ℝ) / 2 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum near).trans ?_)
    simp [div_eq_mul_inv]
  have center : ‖∑ _i ∈ range P, w^(P-1)‖ = (P : ℝ) := by
    simp [nsmul_eq_mul, norm_pow, hw]
  have lower : (P : ℝ) ≤ 2 * ‖∑ i ∈ range P, f i‖ := by
    have hl := (norm_sub_norm_le (∑ _i ∈ range P, w^(P-1)) (∑ i ∈ range P, f i)).trans close
    rw [center] at hl
    linarith
  rw [← geom_sum₂_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right lower (norm_nonneg _)

lemma separate {z w : ℂ} {P : ℕ} (hp : 0 < P) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : z^P = w^P) (hne : z ≠ w) : 1 / (2 * (P : ℝ)) < ‖z - w‖ := by
  by_contra! hsmall
  have bound := expand hp hz hw hsmall
  rw [h, sub_self, norm_zero, mul_zero] at bound
  exact (not_lt_of_ge bound) (mul_pos (by exact_mod_cast hp) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

lemma cover (δ : ℝ) (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ℕ) (code : ℂ → ι) (wt : ι → ℝ),
      0 < R ∧ (∀ i, 0 ≤ wt i) ∧ (∑ i, wt i) ≤ 2 ∧
      (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → code z = code w → ‖z - w‖ ≤ δ) ∧
      (∀ z : ℂ, ‖z‖ = 1 → (‖1 + z‖ / 2)^R ≤ wt (code z)) := by
  classical
  have hd' : 0 < δ / 2 := by positivity
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_sphere (0 : ℂ) 1).finite_cover_balls hd'
  let _ : Fintype ↥s := hs.fintype
  let center : Option ↥s → ℂ
    | none => 1
    | some x => x.val
  have hcode : ∀ z : ℂ, ∃ i : Option ↥s, ‖z‖ = 1 →
      dist z (center i) < δ / 2 ∧ (i ≠ none → δ / 2 ≤ dist z 1) := by
    intro z
    by_cases hz : ‖z‖ = 1
    · by_cases h : dist z 1 < δ / 2
      · exact ⟨none, fun _ => ⟨h, fun hn => (hn rfl).elim⟩⟩
      · have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
        obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hcover hz')
        exact ⟨some ⟨x, hx⟩, fun _ => ⟨Metric.mem_ball.mp hzx, fun _ => le_of_not_gt h⟩⟩
    · exact ⟨none, fun h => (hz h).elim⟩
  choose code hc using hcode
  let c : ℝ := 1 / ((Fintype.card ↥s : ℝ) + 1)
  have hcpos : 0 < c := by unfold c; positivity
  let wt : Option ↥s → ℝ
    | none => 1
    | some _ => c
  let q : ℝ := Real.sqrt (1 - (δ / 2)^2 / 4)
  have hq : q < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    nlinarith [sq_pos_of_pos hd']
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hcpos hq
  refine ⟨Option ↥s, inferInstance, n + 1, code, wt, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact zero_le_one
    | some _ => exact hcpos.le
  · rw [Fintype.sum_option]
    change 1 + (∑ _i : ↥s, c) ≤ 2
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    have hle : (Fintype.card ↥s : ℝ) * c ≤ 1 := by
      unfold c
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · intro z w hz hw hzw
    have hz' := (hc z hz).1
    rw [hzw] at hz'
    rw [← dist_eq_norm]
    exact (dist_triangle_right z w (center (code w))).trans (by linarith [(hc w hw).1])
  · intro z hz
    have hnonneg : 0 ≤ ‖1 + z‖ / 2 := by positivity
    cases h : code z with
    | none =>
      change (‖1 + z‖ / 2) ^ (n + 1) ≤ 1
      apply pow_le_one₀ hnonneg
      have hsum := norm_add_le (1 : ℂ) z
      rw [norm_one, hz] at hsum
      linarith
    | some i =>
      have hdistant := (hc z hz).2 (by simp [h])
      rw [dist_comm, dist_eq_norm] at hdistant
      have hpar := parallelogram_law_with_norm ℂ (1 : ℂ) z
      rw [norm_one, hz] at hpar
      have hsq : (‖1 + z‖ / 2)^2 ≤ 1 - (δ / 2)^2 / 4 := by
        nlinarith [pow_le_pow_left₀ hd'.le hdistant 2]
      have hbase : ‖1 + z‖ / 2 ≤ q :=
        (Real.le_sqrt hnonneg ((sq_nonneg _).trans hsq)).mpr hsq
      calc
        _ ≤ q ^ (n + 1) := pow_le_pow_left₀ hnonneg hbase _
        _ ≤ q ^ n := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (hnonneg.trans hbase) _) hq.le
        _ ≤ wt (some i) := hn.le

/-- Equal symbols give expansion by at least 2²⁰ at each step. After L steps
this beats the separation bound for distinct roots of orders up to T⁴. -/
lemma distinguish {ι : Type} {p T L : ℕ} (hp : 5 ≤ p) (hl : 0 < L)
    (ht : T < 2 ^ (L + 1)) (code : ℂ → ι)
    (small : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → code z = code w →
      ‖z - w‖ ≤ 1 / (2 * ((p^10 : ℕ) : ℝ)))
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : q ≤ T^4) (hr' : r ≤ T^4)
    (oz : orderOf z = q) (ow : orderOf w = r)
    (he : ∀ i < L, code (z ^ (p ^ (10 * i))) = code (w ^ (p ^ (10 * i)))) :
    q = r := by
  have big : (2 : ℝ) * 2^20 ≤ ((p^10 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * 2^20 ≤ p^10 from
      (by decide : 2 * 2^20 ≤ 5^10).trans (Nat.pow_le_pow_left hp _))
  have hn (i : ℕ) (hi : i ≤ L) :
      (2 : ℝ)^(20*i) * ‖z-w‖ ≤ ‖z ^ (p ^ (10*i)) - w ^ (p ^ (10*i))‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hzi : ‖z ^ (p^(10*i))‖ = 1 := by rw [norm_pow, hz, one_pow]
      have hwi : ‖w ^ (p^(10*i))‖ = 1 := by rw [norm_pow, hw, one_pow]
      have hs := expand (P := p^10) (by positivity) hzi hwi (small _ _ hzi hwi (he i hi))
      rw [Nat.mul_succ 10, pow_add p, pow_mul z, pow_mul w, Nat.mul_succ 20, pow_add]
      have hstep := (mul_le_mul_of_nonneg_right big (norm_nonneg _)).trans hs
      have hm := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : (0 : ℝ) ≤ 2^20)
      linarith only [hm, hstep]
  have close : (2 : ℝ)^(20*L) * ‖z-w‖ ≤ 2 := by
    apply (hn L le_rfl).trans
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_pow, hz, hw, one_pow]
    norm_num
  have size : 4 * (q*r) ≤ 2^(20*L) := by
    calc
      _ ≤ 4 * (T^4*T^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hq' hr')
      _ = 4 * T^8 := by ring
      _ ≤ 4 * (2^(L+1))^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
      _ = 2^(2 + (L+1)*8) := by rw [pow_add _ 2, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra hne
  have hs : z^(q*r) = w^(q*r) := by
    rw [pow_mul, ← oz, pow_orderOf_eq_one, one_pow, Nat.mul_comm, pow_mul,
        ← ow, pow_orderOf_eq_one, one_pow]
  have far := separate (by positivity : 0 < q*r) hz hw hs (fun e =>
    hne (oz.symm.trans ((congrArg orderOf e).trans ow)))
  have far' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((q*r : ℕ) : ℝ))).mp far
  have size' : 4 * ((q*r : ℕ) : ℝ) ≤ (2 : ℝ)^(20*L) := by exact_mod_cast size
  linarith only [far', close, mul_le_mul_of_nonneg_right size' (norm_nonneg (z-w))]

/-- The R-th moment on one sample of each exceptional order is bounded
by the mass of the whole product space of symbols. -/
lemma count_orders {ι : Type} [Fintype ι] {p T L R : ℕ} (hp : 5 ≤ p) (hl : 0 < L)
    (ht : T < 2 ^ (L + 1)) (ht' : 2^L ≤ T) (code : ℂ → ι) (wt : ι → ℝ)
    (pos : ∀ i, 0 ≤ wt i) (total : ∑ i, wt i ≤ 2)
    (small : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → code z = code w →
      ‖z - w‖ ≤ 1 / (2 * ((p^10 : ℕ) : ℝ)))
    (bound : ∀ z : ℂ, ‖z‖ = 1 → (‖1 + z‖ / 2)^R ≤ wt (code z))
    (E : Finset ℕ) (bad : ∀ q ∈ E, 2 ≤ q ∧ q ≤ T^4 ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ orderOf z = q ∧
        1 < (T : ℝ)^2 * (∏ i ∈ range L, ‖1 + z ^ (p ^ (10 * i))‖ / 2)^R) :
    E.card ≤ T^3 := by
  classical
  choose z hz ho hb using fun q : E => (bad q.val q.property).2.2
  let word : E → Fin L → ι := fun q i => code (z q ^ (p ^ (10 * i.val)))
  have inj : Function.Injective word := by
    intro q r he
    apply Subtype.ext
    obtain ⟨hq,hq',_⟩ := bad q.val q.property
    obtain ⟨hr,hr',_⟩ := bad r.val r.property
    exact distinguish hp hl ht code small (hz q) (hz r) hq hr hq' hr'
      (ho q) (ho r) (fun i hi => congrFun he ⟨i,hi⟩)
  let mass := fun f : Fin L → ι => ∏ i, wt (f i)
  have high (q : E) : 1 ≤ (T : ℝ)^2 * mass (word q) := by
    apply (hb q).le.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_pow]
    apply prod_le_prod (fun i _ => by positivity)
    intro i _
    apply bound
    rw [norm_pow, hz q, one_pow]
  have low : ∑ q : E, mass (word q) ≤ T := by
    calc
      _ = ∑ f ∈ univ.image word, mass f := (sum_image inj.injOn).symm
      _ ≤ ∑ f, mass f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => pos _)
      _ = ∏ _i : Fin L, ∑ i, wt i := (Fintype.prod_sum (fun _ : Fin L => wt)).symm
      _ = (∑ i, wt i)^L := by simp
      _ ≤ (2 : ℝ)^L := pow_le_pow_left₀ (sum_nonneg fun i _ => pos i) total _
      _ ≤ _ := by exact_mod_cast ht'
  have card : (E.card : ℝ) ≤ (T : ℝ)^3 := by
    calc
      _ = ∑ _q : E, (1 : ℝ) := by simp
      _ ≤ ∑ q : E, (T : ℝ)^2 * mass (word q) := sum_le_sum (fun q _ => high q)
      _ = (T : ℝ)^2 * ∑ q : E, mass (word q) := (mul_sum _ _ _).symm
      _ ≤ (T : ℝ)^2 * T := mul_le_mul_of_nonneg_left low (sq_nonneg _)
      _ = _ := by ring
  exact_mod_cast card

lemma repeat_decay {p q L R : ℕ} (hc : p.Coprime q) (hr : 0 < R)
    {T : ℝ} (ht : 0 < T)
    (h : ∀ w : ℂ, ‖w‖ = 1 → orderOf w = q →
      T^2 * (∏ i ∈ range L, (‖1 + w ^ (p ^ (10 * i))‖ / 2)) ^ R ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (ho : orderOf z = q) :
    T^6 * (∏ i ∈ range (10 * L * (R * 3)), (‖1 + z ^ (p ^ i)‖ / 2)) ≤ 1 := by
  let f (i : ℕ) := ‖1 + z ^ (p ^ i)‖ / 2
  have nonneg (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have bound (i : ℕ) : f i ≤ 1 := by
    unfold f
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hz, one_pow]
    norm_num
  have block (m : ℕ) :
      T^2 * (∏ i ∈ range (10 * L), f (m + i)) ^ R ≤ 1 := by
    have cop : (orderOf z).Coprime (p ^ m) := by
      rw [ho]
      exact hc.symm.pow_right m
    have shifted := h (z ^ (p ^ m)) (by rw [norm_pow, hz, one_pow])
      (cop.orderOf_pow.trans ho)
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (prod_nonneg (fun i _ => nonneg (m + i))) ?_ R)
      (sq_nonneg T)) shifted
    have sub : (range L).image (fun i => 10 * i) ⊆ range (10 * L) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by have := mem_range.mp hj; omega)
    refine (prod_le_prod_of_subset_of_le_one sub (fun i _ => nonneg (m + i))
      (fun i _ _ => bound (m + i))).trans ?_
    rw [prod_image (by intro i _ j _ he; dsimp at he; omega)]
    simp only [f, pow_add, pow_mul]
    exact le_rfl
  have many (k : ℕ) :
      T ^ (2 * k) * (∏ i ∈ range (10 * L * k), f i) ^ R ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.mul_succ, prod_range_add, pow_add, mul_pow,
        mul_mul_mul_comm]
      have hn : 0 ≤ ∏ i ∈ range (10 * L), f (10 * L * k + i) :=
        prod_nonneg fun i _ => nonneg _
      exact (mul_le_mul ih (block (10 * L * k)) (by positivity) zero_le_one).trans
        (by simp)
  apply le_of_pow_le_pow_left₀ hr.ne' zero_le_one
  rw [one_pow, mul_pow, ← pow_mul, show 6 * R = 2 * (R * 3) by omega]
  exact many (R * 3)

end ArcPack

theorem OMA.solution : OMA.R_mo_203696_R1_H2_R2.H1 := by
  classical
  intro p hp
  obtain ⟨ι, inst, R, code, wt, hr, pos, total, small, bound⟩ :=
    ArcPack.cover (1 / (2 * ((p^10 : ℕ) : ℝ))) (by positivity)
  refine ⟨p * 10 * (R * 3), ?_⟩
  intro T ht
  let L := Nat.log 2 T
  have hl : 0 < L := Nat.log_pos (by decide) ht
  have hlo : 2^L ≤ T := Nat.pow_log_le_self _ (by omega)
  have hhi : T < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) T
  let Bad := fun q : ℕ => ∃ z : ℂ, ‖z‖ = 1 ∧ orderOf z = q ∧
    1 < (T : ℝ)^2 * (∏ i ∈ range L, ‖1 + z ^ (p ^ (10 * i))‖ / 2)^R
  let E := (Icc 2 (T^4)).filter Bad
  refine ⟨10 * L * (R * 3), E, ?_, ?_, ?_⟩
  · calc
      _ ≤ (2^p)^(10 * L * (R * 3)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2^L)^(p * 10 * (R * 3)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left hlo _
  · apply ArcPack.count_orders hp hl hhi hlo code wt pos total small bound
    intro q hq
    obtain ⟨hqr, hbad⟩ := mem_filter.mp hq
    exact ⟨(mem_Icc.mp hqr).1, (mem_Icc.mp hqr).2, hbad⟩
  · intro q hq hq' hc hn z hz ho
    apply ArcPack.repeat_decay hc hr (by positivity : 0 < (T : ℝ)) _ z hz ho
    intro w hw ow
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hq'⟩, w, hw, ow, h⟩)
