import OMAReductions.R_oeis_a257314_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417300 (target)

/-!
For each odd prime p remove the two classes 0, -16 mod p. Center the
indicator of the removed classes, giving mean zero and second moment at
most 2/p. Products indexed by distinct odd squarefree levels are orthogonal
over a full period. The cost of incomplete periods is at most Q^4, where Q
is the largest level. On survivors the sum of products is constant. Its
value is at least a constant times log² Q by counting pairs of squarefree
integers with a given gcd.
-/

namespace ShiftSieve

open Finset

private noncomputable def localFactor (p n : ℕ) : ℝ :=
  2 * (p:ℝ)⁻¹ - if p ∣ n ∨ p ∣ n+16 then 1 else 0

private noncomputable def weight (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localFactor p n

private lemma abs_weight (d n : ℕ) : |weight d n| ≤ 1 := by
  unfold weight
  rw [abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hu := mul_inv_le_one_of_le₀ hp' (by positivity)
  have hl : 0 ≤ 2 * (p:ℝ)⁻¹ := by positivity
  unfold localFactor
  rw [abs_le]
  split <;> constructor <;> linarith

private lemma periodic (d n t : ℕ) (hd : d ∣ t) :
    weight d (t+n) = weight d n := by
  apply prod_congr rfl
  intro p hp
  have hpt : p ∣ t := (Nat.mem_primeFactors.mp hp).2.1.trans hd
  have he (r : ℕ) : p ∣ t+r ↔ p ∣ r := (Nat.dvd_add_iff_right hpt).symm
  simp only [localFactor,add_assoc,he]

private lemma split (p d n : ℕ) (hp : p.Prime) (hd : Squarefree (p*d)) :
    weight (p*d) n = localFactor p n * weight d n := by
  obtain ⟨hc,_,h⟩ := Nat.squarefree_mul_iff.mp hd
  have he : p ∉ d.primeFactors :=
    fun ht => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp ht).2.1
  unfold weight
  rw [Nat.primeFactors_mul hp.ne_zero h.ne_zero,hp.primeFactors,singleton_union,
    prod_insert he]

private lemma block_sum (p h : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (p*h), f n = ∑ r ∈ range h, ∑ k ∈ range p, f (k*h+r) := by
  rw [sum_comm]
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private lemma one_hit (p h r : ℕ) (hp : 0 < p) (hc : p.Coprime h) :
    ∃ k ∈ range p, ∀ i ∈ range p, p ∣ i*h+r ↔ i=k := by
  let f := fun i => (i*h+r)%p
  have hsub : (range p).image f ⊆ range p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hinj : Set.InjOn f (range p : Set ℕ) := by
    intro i hi j hj he
    change i*h+r ≡ j*h+r [MOD p] at he
    have hm := Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_right_cancel' _ he)
    exact hm.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hall := eq_of_subset_of_card_le hsub (card_image_of_injOn hinj).ge
  have h0 : 0 ∈ (range p).image f := hall.symm ▸ (mem_range.mpr hp)
  obtain ⟨k,hk,hf⟩ := mem_image.mp h0
  refine ⟨k,hk,?_⟩
  intro i hi
  rw [Nat.dvd_iff_mod_eq_zero]
  change f i = 0 ↔ _
  exact ⟨fun h => hinj hi hk (h.trans hf.symm), fun h => h ▸ hf⟩

private lemma averages (p h r : ℕ) (hp : p.Prime) (ho : p.Coprime 2) (hc : p.Coprime h) :
    (∑ k ∈ range p, localFactor p (k*h+r)) = 0 ∧
    (∑ k ∈ range p, (localFactor p (k*h+r))^2) ≤ 2 := by
  obtain ⟨i,hi,hu⟩ := one_hit p h r hp.pos hc
  obtain ⟨j,hj,hv⟩ := one_hit p h (r+16) hp.pos hc
  have hne : i ≠ j := by
    intro he
    have h1 := (hu i hi).mpr rfl
    have h2 := (hv i hi).mpr he
    rw [← add_assoc] at h2
    have h16 : p ∣ 16 := (Nat.dvd_add_iff_right h1).mpr h2
    exact hp.ne_one ((ho.pow_right 4).eq_one_of_dvd h16)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hvalue (k : ℕ) (hk : k ∈ range p) :
      localFactor p (k*h+r) = 2*(p:ℝ)⁻¹ - (if k=i then 1 else 0) -
        (if k=j then 1 else 0) := by
    simp only [localFactor,add_assoc,hu k hk,hv k hk]
    by_cases h : k=i
    · simp [h,hne]
    · simp [h]
  constructor
  · rw [sum_congr rfl hvalue,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
      sum_ite_eq_of_mem' _ _ (fun _ => (1:ℝ)) hi,sum_ite_eq_of_mem' _ _ (fun _ => (1:ℝ)) hj]
    field_simp
    ring
  · have hs (k : ℕ) (hk : k ∈ range p) :
        (localFactor p (k*h+r))^2 = (2*(p:ℝ)⁻¹)^2 +
          (if k=i then 1-4*(p:ℝ)⁻¹ else 0) + (if k=j then 1-4*(p:ℝ)⁻¹ else 0) := by
      rw [hvalue k hk]
      by_cases h : k=i
      · simp only [h,if_true,if_neg hne]; ring
      · rw [if_neg h,if_neg h]
        split <;> ring
    rw [sum_congr rfl hs,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
      sum_ite_eq_of_mem' _ _ (fun _ => 1-4*(p:ℝ)⁻¹) hi,
      sum_ite_eq_of_mem' _ _ (fun _ => 1-4*(p:ℝ)⁻¹) hj]
    field_simp
    linarith

private lemma diag (d : ℕ) (hd : Squarefree d) (hc : d.Coprime 2) :
    ∑ n ∈ range d, (weight d n)^2 ≤ (2:ℝ)^d.primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d=1
    · simp [h,weight]
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨hpu,_,hu⟩ := Nat.squarefree_mul_iff.mp hd
    have hu0 := Nat.pos_of_ne_zero hu.ne_zero
    have hlt : u < p*u := by nlinarith [hp.one_lt]
    have hpm := Nat.Coprime.of_dvd_left (dvd_mul_right p u) hc
    have hum := Nat.Coprime.of_dvd_left (dvd_mul_left u p) hc
    have hn : p ∉ u.primeFactors :=
      fun ht => hp.coprime_iff_not_dvd.mp hpu (Nat.mem_primeFactors.mp ht).2.1
    rw [block_sum,Nat.primeFactors_mul hp.ne_zero hu.ne_zero,hp.primeFactors,singleton_union,
      card_insert_of_notMem hn,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih u hlt hu hum) (by norm_num))
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    have hs (k : ℕ) : (weight (p*u) (k*u+r))^2 =
        (localFactor p (k*u+r))^2 * (weight u r)^2 := by
      rw [split _ _ _ hp hd, periodic _ _ _ (dvd_mul_left u k),mul_pow]
    simp_rw [hs]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (averages p u r hp hpm hpu).2 (sq_nonneg _)

private lemma cross (d e p : ℕ) (hd : Squarefree d) (hc : d.Coprime 2)
    (hp : p ∈ d.primeFactors) (he : ¬p ∣ e) :
    ∑ n ∈ range (d*e), weight d n * weight e n = 0 := by
  obtain ⟨hpr,⟨u,rfl⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hpu := Nat.coprime_of_squarefree_mul hd
  have hpm := Nat.Coprime.of_dvd_left (dvd_mul_right p u) hc
  have hpe := hpr.coprime_iff_not_dvd.mpr he
  rw [mul_assoc,block_sum]
  apply sum_eq_zero
  intro r _
  have hs (k : ℕ) :
      weight (p*u) (k*(u*e)+r) * weight e (k*(u*e)+r) =
        localFactor p (k*(u*e)+r) * (weight u r * weight e r) := by
    have hu : u ∣ k*(u*e) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have he : e ∣ k*(u*e) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [split _ _ _ hpr hd, periodic _ _ _ hu, periodic _ _ _ he,mul_assoc]
  simp_rw [hs]
  rw [← sum_mul,(averages p (u*e) r hpr hpm (hpu.mul_right hpe)).1,
    zero_mul]

private lemma orthogonal (d e : ℕ) (hd : Squarefree d) (he : Squarefree e)
    (hdm : d.Coprime 2) (hem : e.Coprime 2) (hne : d ≠ e) :
    ∑ n ∈ range (d*e), weight d n * weight e n = 0 := by
  by_cases h : d.primeFactors ⊆ e.primeFactors
  · have h' : ¬e.primeFactors ⊆ d.primeFactors := by
      intro hi
      have eq := h.antisymm hi
      exact hne (by
        calc
          _ = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
          _ = ∏ p ∈ e.primeFactors, p := by rw [eq]
          _ = _ := Nat.prod_primeFactors_of_squarefree he)
    obtain ⟨p,hp,hpd⟩ := not_subset.mp h'
    have hnd : ¬p ∣ d :=
      fun h => hpd (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hd.ne_zero⟩)
    rw [mul_comm d e]
    simpa only [mul_comm (weight d _)] using cross e d p he hem hp hnd
  · obtain ⟨p,hp,hpe⟩ := not_subset.mp h
    exact cross d e p hd hdm hp (fun h => hpe
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,he.ne_zero⟩))

private lemma partial_period (f : ℕ → ℝ) (P X : ℕ) (hP : 0 < P) (C : ℝ)
    (hC : 0 ≤ C) (hmean : ∑ r ∈ range P, f r ≤ C) (hu : ∀ n, f n ≤ 1)
    (hper : ∀ k n, f (k*P+n) = f n) :
    ∑ n ∈ range X, f n ≤ X / (P:ℝ) * C + P := by
  have hh : ∑ n ∈ range X, f n =
      (∑ r ∈ range P, ∑ k ∈ range (X/P), f (k*P+r)) +
      ∑ n ∈ range (X%P), f (X/P*P+n) := by
    rw [← block_sum,← sum_range_add,Nat.div_add_mod']
  rw [hh]
  apply add_le_add
  · simp_rw [hper,sum_const,card_range,nsmul_eq_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right Nat.cast_div_le hC)
  · calc
      _ ≤ ∑ _n ∈ range (X%P), (1:ℝ) := sum_le_sum (fun _ _ => hu _)
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one,card_range];exact_mod_cast (Nat.mod_lt X hP).le

private def levels (m Q : ℕ) := (Icc 1 Q).filter fun d => Squarefree d ∧ d.Coprime m

private noncomputable def mass (Q : ℕ) :=
  ∑ d ∈ levels 2 Q, (d:ℝ)⁻¹ * 2^d.primeFactors.card

private lemma one_mass (Q : ℕ) (hQ : 1 ≤ Q) : 1 ≤ mass Q := by
  have h1 : 1 ∈ levels 2 Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hQ⟩,
    squarefree_one, Nat.coprime_one_left 2⟩
  simpa [mass] using single_le_sum
    (f:=fun d : ℕ => (d:ℝ)⁻¹ * 2^d.primeFactors.card) (fun _ _ => by positivity) h1

private lemma pair (Q X d e : ℕ) (hd : d ∈ levels 2 Q) (he : e ∈ levels 2 Q) :
    ∑ n ∈ range X, weight d n * weight e n ≤
      (if d=e then X * ((d:ℝ)⁻¹ * 2^d.primeFactors.card) else 0) + (Q:ℝ)^2 := by
  obtain ⟨hdI,hds,hdc⟩ := mem_filter.mp hd
  obtain ⟨heI,hes,hec⟩ := mem_filter.mp he
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdI
  obtain ⟨he1,he2⟩ := mem_Icc.mp heI
  have hu (n : ℕ) : weight d n * weight e n ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_mul (abs_weight _ _) (abs_weight _ _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  split
  next hde =>
    subst e
    have hh := partial_period (fun n => weight d n * weight d n) d X hd1 (2^d.primeFactors.card)
      (by positivity) (by simpa only [sq] using diag d hds hdc) hu
      (fun k n => by rw [periodic _ _ _ (dvd_mul_left _ _)])
    rw [div_eq_mul_inv,mul_assoc] at hh
    exact hh.trans (add_le_add_right (by exact_mod_cast (show d ≤ Q^2 by nlinarith)) _)
  next hde =>
    have hh := partial_period (fun n => weight d n * weight e n) (d*e) X
      (Nat.mul_pos hd1 he1) 0 le_rfl (orthogonal d e hds hes hdc hec hde).le hu
      (fun k n => by
        rw [periodic d _ _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
          periodic e _ _ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)])
    rw [mul_zero] at hh
    exact hh.trans (add_le_add_right (by exact_mod_cast (show d*e ≤ Q^2 by nlinarith)) _)

private lemma energy_bound (Q X : ℕ) :
    ∑ n ∈ range X, (∑ d ∈ levels 2 Q, weight d n)^2 ≤ X * mass Q + (Q:ℝ)^4 := by
  let t := levels 2 Q
  have ht : (t.card:ℝ) ≤ Q := by
    have : t.card ≤ (Icc 1 Q).card := card_le_card (filter_subset _ _)
    simpa using this
  calc
    _ = ∑ d ∈ t, ∑ e ∈ t, ∑ n ∈ range X, weight d n * weight e n := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      simp only [t,mul_comm (weight d _)]
    _ ≤ ∑ d ∈ t, ∑ e ∈ t, ((if d=e then X * ((d:ℝ)⁻¹ * 2^d.primeFactors.card) else 0) + (Q:ℝ)^2) :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he => pair _ _ _ _ hd he))
    _ = X * mass Q + (t.card:ℝ)^2 * (Q:ℝ)^2 := by
      unfold mass
      rw [mul_sum]
      simp_rw [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro d hd
        exact sum_ite_eq_of_mem t d (fun _ => (X:ℝ) * ((d:ℝ)⁻¹ * 2^d.primeFactors.card)) hd
      · simp only [sum_const,nsmul_eq_mul]
        ring
    _ ≤ _ := by gcongr; nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg t.card) ht 2]

private noncomputable def σ (m : ℕ) := ∑ d ∈ m.divisors, (d:ℝ)⁻¹

private lemma σ_nonneg (m : ℕ) : 0 ≤ σ m :=
  sum_nonneg (fun _ _ => by positivity)

private lemma sum_squares (Q : ℕ) : ∑ b ∈ Icc 1 Q, ((b:ℝ)⁻¹)^2 ≤ 2 := by
  by_cases h : Q = 0
  · simp [h]
  have hQ : 1 ≤ Q := by omega
  let f := fun b : ℕ => -(2:ℝ)/b
  have ht (b : ℕ) (hb : b ∈ Icc 1 Q) : ((b:ℝ)⁻¹)^2 ≤ f (b+1) - f b := by
    have hu : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
    have hb' : (0:ℝ) < b := by linarith
    unfold f
    push_cast
    field_simp
    linarith
  refine (sum_le_sum ht).trans ?_
  rw [sum_Icc_sub hQ]
  unfold f
  push_cast
  rw [neg_div,div_one]
  linarith [show (0:ℝ) ≤ 2 / ((Q:ℝ)+1) by positivity]

private noncomputable def mass1 (m Q : ℕ) := ∑ d ∈ levels m Q, (d:ℝ)⁻¹

/-- Each n ≤ Q is b²uv with u dividing m and v squarefree and
coprime to m. Take gcd with m in the squarefree part of n. -/
private lemma cover (m Q : ℕ) (hm : 0 < m) :
    Icc 1 Q ⊆ ((Icc 1 Q) ×ˢ m.divisors ×ˢ levels m Q).image
      fun t => t.1^2 * (t.2.1*t.2.2) := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  obtain ⟨a,b,ha,hb,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hl
  let u := Nat.gcd a m
  have hud : u ∣ m := Nat.gcd_dvd_right _ _
  obtain ⟨v,hv⟩ : u ∣ a := Nat.gcd_dvd_left _ _
  have hsv : Squarefree (u*v) := hv ▸ hf
  obtain ⟨hc,_,hsv'⟩ := Nat.squarefree_mul_iff.mp hsv
  have hvm : v.Coprime m := by
    refine Nat.coprime_of_dvd' fun p _ hp hpm => ?_
    have hpa : p ∣ a := hv.symm ▸ dvd_mul_of_dvd_right hp u
    have hpu : p ∣ u := Nat.dvd_gcd hpa hpm
    have h := Nat.dvd_gcd hpu hp
    rwa [hc.gcd_eq_one] at h
  have hbn : b ∣ n := by rw [← he,sq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hvn : v ∣ n := by rw [← he,hv]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hbQ := (Nat.le_of_dvd hl hbn).trans hu
  have hvQ := (Nat.le_of_dvd hl hvn).trans hu
  exact mem_image.mpr ⟨(b,u,v),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,hbQ⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hud,hm.ne'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hvn hl,hvQ⟩,hsv',hvm⟩⟩⟩,
        by simp only [← hv,he]⟩

private lemma mass_lower (m Q : ℕ) (hm : 0 < m) :
    (harmonic Q:ℝ) ≤ 2 * σ m * mass1 m Q := by
  let t := (Icc 1 Q) ×ˢ m.divisors ×ˢ levels m Q
  let f := fun t : ℕ × ℕ × ℕ => t.1^2 * (t.2.1*t.2.2)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  calc
    _ ≤ ∑ j ∈ t.image f, (j:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (cover m Q hm) (fun _ _ _ => by positivity)
    _ ≤ ∑ z ∈ t, (f z:ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ b ∈ Icc 1 Q, ((b:ℝ)⁻¹)^2) * σ m * mass1 m Q := by
      unfold t σ mass1
      rw [mul_assoc]
      simp only [sum_product,f,Nat.cast_mul,Nat.cast_pow,mul_inv,inv_pow]
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro u _
      rw [mul_sum,mul_sum]
    _ ≤ _ := by
      have hmass : 0 ≤ mass1 m Q := sum_nonneg (fun _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sum_squares _) (σ_nonneg _)) hmass

private def rough (Q X : ℕ) :=
  (range X).filter fun n => Q < n.minFac ∧ Q < (n+16).minFac

private lemma on_rough (Q n d : ℕ) (hr : Q < n.minFac ∧ Q < (n+16).minFac)
    (hd : d ∈ levels 2 Q) :
    weight d n = (d:ℝ)⁻¹ * 2^d.primeFactors.card := by
  obtain ⟨hl,hs,_⟩ := mem_filter.mp hd
  calc
    _ = ∏ p ∈ d.primeFactors, 2 * (p:ℝ)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hpr,hpd,hdn⟩ := Nat.mem_primeFactors.mp hp
      have hpQ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hpd).trans (mem_Icc.mp hl).2
      have hf : ¬p ∣ n := fun h => hr.1.not_ge ((Nat.minFac_le_of_dvd hpr.two_le h).trans hpQ)
      have hg : ¬p ∣ n+16 := fun h => hr.2.not_ge ((Nat.minFac_le_of_dvd hpr.two_le h).trans hpQ)
      simp [localFactor,hf,hg]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,prod_inv_distrib,← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hs,mul_comm]

private lemma rough_bound (Q X : ℕ) (hQ : 1 ≤ Q) (hX : Q^4 ≤ X) :
    ((rough Q X).card:ℝ) * mass Q ≤ 2*X := by
  have hm := one_mass Q hQ
  apply le_of_mul_le_mul_right _ (show 0 < mass Q by linarith)
  calc
    _ = ∑ n ∈ rough Q X, (∑ d ∈ levels 2 Q, weight d n)^2 := by
      rw [mul_assoc, ← sq, ← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      congr 1
      exact sum_congr rfl (fun d hd => (on_rough Q n d (mem_filter.mp hn).2 hd).symm)
    _ ≤ ∑ n ∈ range X, (∑ d ∈ levels 2 Q, weight d n)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy_bound Q X
    _ ≤ _ := by nlinarith [show (Q:ℝ)^4 ≤ X by exact_mod_cast hX]

private lemma card_div (f : ℕ) (hf : Squarefree f) :
    f.divisors.card = 2^f.primeFactors.card := by
  rw [Nat.card_divisors hf.ne_zero,← prod_const]
  apply prod_congr rfl
  intro p hp
  obtain ⟨h,hp,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hf h hp]

private def indices (L : ℕ) := (Icc 1 L) ×ˢ ((levels 2 (L^2)).sigma Nat.divisors)

private def expand (z : ℕ × (Σ _ : ℕ, ℕ)) : ℕ × ℕ :=
  (z.1*z.2.2, z.1*(z.2.1 / z.2.2))

/-- The gcd and the two coprime cofactors of a pair of squarefree levels
give a smaller squarefree product together with a distinguished divisor. -/
private lemma pair_cover (L : ℕ) :
    (levels 2 L ×ˢ levels 2 L) ⊆ (indices L).image expand := by
  rintro ⟨d,e⟩ h
  obtain ⟨hd,he⟩ := mem_product.mp h
  obtain ⟨hdI,hds,hdc⟩ := mem_filter.mp hd
  obtain ⟨heI,hes,hec⟩ := mem_filter.mp he
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdI
  obtain ⟨he1,he2⟩ := mem_Icc.mp heI
  let k := Nat.gcd d e
  let r := d / k
  let t := e / k
  have hk : 0 < k := Nat.gcd_pos_of_pos_left e hd1
  have hkL : k ≤ L := (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d e)).trans hd2
  have hkr : k*r = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hkt : k*t = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hrd : r ∣ d := ⟨k,by rw [mul_comm,hkr]⟩
  have hte : t ∣ e := ⟨k,by rw [mul_comm,hkt]⟩
  have hr := Nat.pos_of_dvd_of_pos hrd hd1
  have ht := Nat.pos_of_dvd_of_pos hte he1
  have hw := Nat.mul_pos hr ht
  have hL : r*t ≤ L^2 := by
    rw [sq]
    exact Nat.mul_le_mul ((Nat.le_of_dvd hd1 hrd).trans hd2) ((Nat.le_of_dvd he1 hte).trans he2)
  have hs : Squarefree (r*t) := Nat.squarefree_mul_iff.mpr
    ⟨Nat.coprime_div_gcd_div_gcd hk,hds.squarefree_of_dvd hrd,hes.squarefree_of_dvd hte⟩
  have hc : (r*t).Coprime 2 := (Nat.Coprime.of_dvd_left hrd hdc).mul_left
    (Nat.Coprime.of_dvd_left hte hec)
  refine mem_image.mpr ⟨(k,⟨r*t,r⟩),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkL⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hw,hL⟩,hs,hc⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hw.ne'⟩⟩⟩,?_⟩
  simp only [expand,hkr,Nat.mul_div_cancel_left _ hr,hkt]

private lemma pair_mass (L : ℕ) : (mass1 2 L)^2 ≤ 2 * mass (L^2) := by
  let g := fun x : ℕ × ℕ => (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹
  have hval (k f r : ℕ) (hr : r ∈ f.divisors) :
      g (expand (k,⟨f,r⟩)) = ((k:ℝ)⁻¹)^2 * (f:ℝ)⁻¹ := by
    have he : f = r * (f/r) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1).symm
    change ((↑(k*r):ℝ)⁻¹ * (↑(k*(f/r)):ℝ)⁻¹) = _
    conv_rhs => rw [he]
    simp only [Nat.cast_mul,mul_inv]
    ring
  calc
    _ = ∑ x ∈ levels 2 L ×ˢ levels 2 L, g x := by
      unfold mass1
      rw [sq,sum_product,sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    _ ≤ ∑ x ∈ (indices L).image expand, g x :=
      sum_le_sum_of_subset_of_nonneg (pair_cover L) (fun _ _ _ => by unfold g; positivity)
    _ ≤ ∑ z ∈ indices L, g (expand z) :=
      sum_image_le_of_nonneg (fun _ _ => by unfold g; positivity)
    _ = (∑ k ∈ Icc 1 L, ((k:ℝ)⁻¹)^2) * mass (L^2) := by
      unfold indices mass
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro k _
      rw [sum_sigma,mul_sum]
      apply sum_congr rfl
      intro f hf
      rw [sum_congr rfl (hval k f),sum_const,nsmul_eq_mul,
        card_div f (mem_filter.mp hf).2.1]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_squares _) (by
      unfold mass
      exact sum_nonneg fun _ _ => by positivity)

private lemma lower (L : ℕ) : (harmonic L:ℝ)^2 ≤ 18 * mass (L^2) := by
  have h := mass_lower 2 L (by decide)
  have h2 : σ 2 = 3/2 := by norm_num [σ,Nat.prime_two.divisors]
  rw [h2] at h
  have h0 : (0:ℝ) ≤ harmonic L := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg fun _ _ => by positivity
  nlinarith [pair_mass L]

private def block (j : ℕ) := (Ico (2^j) (2^(j+1))).filter
  (fun m : ℕ => (m-16).Prime ∧ m < m.minFac^12)

private lemma into_rough {Q j : ℕ} (hj : 24 ≤ j) (hQ : Q^12 ≤ 2^j) (hq : 1 ≤ Q) :
    (block j).card ≤ (rough Q (2^(j+1))).card := by
  have h64 : 64 ≤ 2^j := by
    exact le_trans (show 64 ≤ 2^6 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  apply card_le_card_of_injOn (fun m => m - 16)
  · intro m hm
    obtain ⟨hi,hp,hf⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hq2 := (Nat.pow_le_pow_right hq (show 2 ≤ 12 by decide)).trans (hQ.trans hl)
    have hlt : Q < m-16 := by
      by_cases h : Q ≤ 24
      · omega
      have : Q + 16 < Q^2 := by nlinarith
      omega
    refine mem_filter.mpr ⟨mem_range.mpr (by change m-16 < 2^(j+1); omega),by rwa [hp.minFac_eq],?_⟩
    rw [Nat.sub_add_cancel (by omega : 16 ≤ m)]
    by_contra! h
    exact hf.not_ge ((Nat.pow_le_pow_left h 12).trans (hQ.trans hl))
  · intro m hm n hn he
    have hm' := (mem_Ico.mp (mem_filter.mp hm).1).1
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).1
    change m - 16 = n - 16 at he
    omega

private lemma scale {j : ℕ} (hj : 24 ≤ j) :
    ((j:ℝ)+1)^2 ≤ (96^2*18) * mass ((2^(j/24))^2) := by
  let L : ℕ := 2^(j/24)
  have hl : (j/24:ℕ) * Real.log 2 ≤ (harmonic L:ℝ) := by
    calc
      _ = Real.log (L:ℝ) := by unfold L; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      _ ≤ Real.log (↑(L+1:ℕ):ℝ) := Real.log_le_log (by unfold L; positivity) (by exact_mod_cast Nat.le_succ L)
      _ ≤ _ := log_add_one_le_harmonic L
  have hj' : (j:ℝ)+1 ≤ 48 * (↑(j/24:ℕ):ℝ) := by
    exact_mod_cast (show j+1 ≤ 48*(j/24) by omega)
  have hu : (j:ℝ)+1 ≤ 96 * (harmonic L:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) (j/24))]
  calc
    _ ≤ (96 * (harmonic L:ℝ))^2 := pow_le_pow_left₀ (by positivity) hu _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (lower L) (by norm_num)

private lemma bound (j : ℕ) :
    ((block j).card:ℝ) * ((j:ℝ)+1)^2 ≤ 663552 * 2^j := by
  by_cases hj : 24 ≤ j
  · let Q : ℕ := (2^(j/24))^2
    have hq : 1 ≤ Q := by unfold Q; exact Nat.succ_le_of_lt (by positivity)
    have hQ : Q^12 ≤ 2^j := by
      unfold Q
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : Q^4 ≤ 2^(j+1) :=
      (Nat.pow_le_pow_right hq (by decide : 4 ≤ 12)).trans
        (hQ.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    have hm : 0 ≤ mass Q := le_trans zero_le_one (one_mass Q hq)
    calc
      _ ≤ ((rough Q (2^(j+1))).card:ℝ) * ((96^2*18) * mass Q) :=
        mul_le_mul (by exact_mod_cast into_rough hj hQ hq) (scale hj) (sq_nonneg _) (by positivity)
      _ = 96^2*18 * (((rough Q (2^(j+1))).card:ℝ) * mass Q) := by ring
      _ ≤ 96^2*18 * (2 * (↑(2^(j+1):ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left (rough_bound _ _ hq h4) (by norm_num)
      _ = _ := by push_cast; ring
  · have hc : (block j).card ≤ 2^(j+1) := by
      refine le_trans (card_le_card (filter_subset _ _)) ?_
      rw [Nat.card_Ico]
      exact Nat.sub_le _ _
    have hs : ((j:ℝ)+1)^2 ≤ 24^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j+1 ≤ 24 by omega)) _
    calc
      _ ≤ 2^(j+1) * (24:ℝ)^2 :=
        mul_le_mul (by exact_mod_cast hc) hs (sq_nonneg _) (by positivity)
      _ ≤ _ := by rw [pow_succ]; linarith [show (0:ℝ) ≤ 2^j by positivity]

end ShiftSieve

theorem OMA.solution : OMA.R_oeis_a257314_R1_H2_R1.H2 := by
  exact ⟨663552, by norm_num, ShiftSieve.bound⟩
