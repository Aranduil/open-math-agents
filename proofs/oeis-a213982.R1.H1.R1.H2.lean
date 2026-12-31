import OMAReductions.R_oeis_a213982_R1_H1_R1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418200
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418032
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379666

/-!
Large exponents in approximations to the nth prime by a prime times a power of two.

Sieve q and 2^m q ± k together. Off the primes dividing 2k one excludes
two classes. The centered products are orthogonal on whole periods, and
the sum of the products on survivors is bounded below using pairs of
squarefree integers weighted by reciprocal product. The price of removing
the exceptional primes is at most the square of the reciprocal divisor
sum at 2k, whose mean is bounded. The remaining geometric tail in m is
arbitrarily small. We use only the Chebyshev bound on the nth prime.
-/

namespace DyadicSieve

open Finset Filter

private structure Pattern where
  base : ℕ
  pos : 0 < base
  shift : ℕ → ℕ
  regular : ∀ p : ℕ, p.Prime → p.Coprime base → ¬p ∣ shift p

variable (S : Pattern)

private noncomputable def localFactor (p n : ℕ) : ℝ :=
  2 * (p:ℝ)⁻¹ - if p ∣ n ∨ p ∣ n+S.shift p then 1 else 0

private noncomputable def weight (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localFactor S p n

private lemma abs_weight (d n : ℕ) : |weight S d n| ≤ 1 := by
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
    weight S d (t+n) = weight S d n := by
  apply prod_congr rfl
  intro p hp
  have hpt : p ∣ t := (Nat.mem_primeFactors.mp hp).2.1.trans hd
  have he (r : ℕ) : p ∣ t+r ↔ p ∣ r := (Nat.dvd_add_iff_right hpt).symm
  simp only [localFactor,add_assoc,he]

private lemma split (p d n : ℕ) (hp : p.Prime) (hd : Squarefree (p*d)) :
    weight S (p*d) n = localFactor S p n * weight S d n := by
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

private lemma averages (p h r : ℕ) (hp : p.Prime) (ho : p.Coprime S.base) (hc : p.Coprime h) :
    (∑ k ∈ range p, localFactor S p (k*h+r)) = 0 ∧
    (∑ k ∈ range p, (localFactor S p (k*h+r))^2) ≤ 2 := by
  obtain ⟨i,hi,hu⟩ := one_hit p h r hp.pos hc
  obtain ⟨j,hj,hv⟩ := one_hit p h (r+S.shift p) hp.pos hc
  have hne : i ≠ j := by
    intro he
    have h1 := (hu i hi).mpr rfl
    have h2 := (hv i hi).mpr he
    rw [← add_assoc] at h2
    exact S.regular p hp ho ((Nat.dvd_add_iff_right h1).mpr h2)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hvalue (k : ℕ) (hk : k ∈ range p) :
      localFactor S p (k*h+r) = 2*(p:ℝ)⁻¹ - (if k=i then 1 else 0) -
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
        (localFactor S p (k*h+r))^2 = (2*(p:ℝ)⁻¹)^2 +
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

private lemma diag (d : ℕ) (hd : Squarefree d) (hc : d.Coprime S.base) :
    ∑ n ∈ range d, (weight S d n)^2 ≤ (2:ℝ)^d.primeFactors.card := by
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
    have hs (k : ℕ) : (weight S (p*u) (k*u+r))^2 =
        (localFactor S p (k*u+r))^2 * (weight S u r)^2 := by
      rw [split S _ _ _ hp hd, periodic S _ _ _ (dvd_mul_left u k),mul_pow]
    simp_rw [hs]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (averages S p u r hp hpm hpu).2 (sq_nonneg _)

private lemma cross (d e p : ℕ) (hd : Squarefree d) (hc : d.Coprime S.base)
    (hp : p ∈ d.primeFactors) (he : ¬p ∣ e) :
    ∑ n ∈ range (d*e), weight S d n * weight S e n = 0 := by
  obtain ⟨hpr,⟨u,rfl⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hpu := Nat.coprime_of_squarefree_mul hd
  have hpm := Nat.Coprime.of_dvd_left (dvd_mul_right p u) hc
  have hpe := hpr.coprime_iff_not_dvd.mpr he
  rw [mul_assoc,block_sum]
  apply sum_eq_zero
  intro r _
  have hs (k : ℕ) :
      weight S (p*u) (k*(u*e)+r) * weight S e (k*(u*e)+r) =
        localFactor S p (k*(u*e)+r) * (weight S u r * weight S e r) := by
    have hu : u ∣ k*(u*e) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have he : e ∣ k*(u*e) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [split S _ _ _ hpr hd, periodic S _ _ _ hu, periodic S _ _ _ he,mul_assoc]
  simp_rw [hs]
  rw [← sum_mul,(averages S p (u*e) r hpr hpm (hpu.mul_right hpe)).1,
    zero_mul]

private lemma orthogonal (d e : ℕ) (hd : Squarefree d) (he : Squarefree e)
    (hdm : d.Coprime S.base) (hem : e.Coprime S.base) (hne : d ≠ e) :
    ∑ n ∈ range (d*e), weight S d n * weight S e n = 0 := by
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
    simpa only [mul_comm (weight S d _)] using cross S e d p he hem hp hnd
  · obtain ⟨p,hp,hpe⟩ := not_subset.mp h
    exact cross S d e p hd hdm hp (fun h => hpe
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
  ∑ d ∈ levels S.base Q, (d:ℝ)⁻¹ * 2^d.primeFactors.card

private lemma one_mass (Q : ℕ) (hQ : 1 ≤ Q) : 1 ≤ mass S Q := by
  have h1 : 1 ∈ levels S.base Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hQ⟩,
    squarefree_one, Nat.coprime_one_left S.base⟩
  simpa [mass] using single_le_sum
    (f:=fun d : ℕ => (d:ℝ)⁻¹ * 2^d.primeFactors.card) (fun _ _ => by positivity) h1

private lemma pair (Q X d e : ℕ) (hd : d ∈ levels S.base Q) (he : e ∈ levels S.base Q) :
    ∑ n ∈ range X, weight S d n * weight S e n ≤
      (if d=e then X * ((d:ℝ)⁻¹ * 2^d.primeFactors.card) else 0) + (Q:ℝ)^2 := by
  obtain ⟨hdI,hds,hdc⟩ := mem_filter.mp hd
  obtain ⟨heI,hes,hec⟩ := mem_filter.mp he
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdI
  obtain ⟨he1,he2⟩ := mem_Icc.mp heI
  have hu (n : ℕ) : weight S d n * weight S e n ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_mul (abs_weight S _ _) (abs_weight S _ _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  split
  next hde =>
    subst e
    have hh := partial_period (fun n => weight S d n * weight S d n) d X hd1 (2^d.primeFactors.card)
      (by positivity) (by simpa only [sq] using diag S d hds hdc) hu
      (fun k n => by rw [periodic S _ _ _ (dvd_mul_left _ _)])
    rw [div_eq_mul_inv,mul_assoc] at hh
    exact hh.trans (add_le_add_right (by exact_mod_cast (show d ≤ Q^2 by nlinarith)) _)
  next hde =>
    have hh := partial_period (fun n => weight S d n * weight S e n) (d*e) X
      (Nat.mul_pos hd1 he1) 0 le_rfl (orthogonal S d e hds hes hdc hec hde).le hu
      (fun k n => by
        rw [periodic S d _ _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
          periodic S e _ _ (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)])
    rw [mul_zero] at hh
    exact hh.trans (add_le_add_right (by exact_mod_cast (show d*e ≤ Q^2 by nlinarith)) _)

private lemma energy_bound (Q X : ℕ) :
    ∑ n ∈ range X, (∑ d ∈ levels S.base Q, weight S d n)^2 ≤ X * mass S Q + (Q:ℝ)^4 := by
  let t := levels S.base Q
  have ht : (t.card:ℝ) ≤ Q := by
    have : t.card ≤ (Icc 1 Q).card := card_le_card (filter_subset _ _)
    simpa using this
  calc
    _ = ∑ d ∈ t, ∑ e ∈ t, ∑ n ∈ range X, weight S d n * weight S e n := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      simp only [t,mul_comm (weight S d _)]
    _ ≤ ∑ d ∈ t, ∑ e ∈ t, ((if d=e then X * ((d:ℝ)⁻¹ * 2^d.primeFactors.card) else 0) + (Q:ℝ)^2) :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he => pair S _ _ _ _ hd he))
    _ = X * mass S Q + (t.card:ℝ)^2 * (Q:ℝ)^2 := by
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

private def survives (Q n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime S.base → p ≤ Q → ¬p ∣ n ∧ ¬p ∣ n + S.shift p

private noncomputable def rough (Q X : ℕ) := by
  classical
  exact (range X).filter (survives S Q)

private lemma on_rough (Q n d : ℕ) (hr : survives S Q n)
    (hd : d ∈ levels S.base Q) :
    weight S d n = (d:ℝ)⁻¹ * 2^d.primeFactors.card := by
  obtain ⟨hl,hs,hc⟩ := mem_filter.mp hd
  calc
    _ = ∏ p ∈ d.primeFactors, 2 * (p:ℝ)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hpr,hpd,hdn⟩ := Nat.mem_primeFactors.mp hp
      have hpQ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hpd).trans (mem_Icc.mp hl).2
      obtain ⟨hf,hg⟩ := hr p hpr (Nat.Coprime.of_dvd_left hpd hc) hpQ
      simp [localFactor,hf,hg]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,prod_inv_distrib,← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hs,mul_comm]

private lemma rough_bound (Q X : ℕ) (hQ : 1 ≤ Q) (hX : Q^4 ≤ X) :
    ((rough S Q X).card:ℝ) * mass S Q ≤ 2*X := by
  classical
  have hm := one_mass S Q hQ
  apply le_of_mul_le_mul_right _ (show 0 < mass S Q by linarith)
  calc
    _ = ∑ n ∈ rough S Q X, (∑ d ∈ levels S.base Q, weight S d n)^2 := by
      rw [mul_assoc, ← sq, ← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro n hn
      congr 1
      exact sum_congr rfl (fun d hd => (on_rough S Q n d (mem_filter.mp hn).2 hd).symm)
    _ ≤ ∑ n ∈ range X, (∑ d ∈ levels S.base Q, weight S d n)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy_bound S Q X
    _ ≤ _ := by nlinarith [show (Q:ℝ)^4 ≤ X by exact_mod_cast hX]

private lemma card_div (f : ℕ) (hf : Squarefree f) :
    f.divisors.card = 2^f.primeFactors.card := by
  rw [Nat.card_divisors hf.ne_zero,← prod_const]
  apply prod_congr rfl
  intro p hp
  obtain ⟨h,hp,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hf h hp]

private def indices (L : ℕ) := (Icc 1 L) ×ˢ ((levels S.base (L^2)).sigma Nat.divisors)

private def expand (z : ℕ × (Σ _ : ℕ, ℕ)) : ℕ × ℕ :=
  (z.1*z.2.2, z.1*(z.2.1 / z.2.2))

/-- The gcd and the two coprime cofactors of a pair S of squarefree levels
give a smaller squarefree product together with a distinguished divisor. -/
private lemma pair_cover (L : ℕ) :
    (levels S.base L ×ˢ levels S.base L) ⊆ (indices S L).image expand := by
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
  have hc : (r*t).Coprime S.base := (Nat.Coprime.of_dvd_left hrd hdc).mul_left
    (Nat.Coprime.of_dvd_left hte hec)
  refine mem_image.mpr ⟨(k,⟨r*t,r⟩),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkL⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hw,hL⟩,hs,hc⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hw.ne'⟩⟩⟩,?_⟩
  simp only [expand,hkr,Nat.mul_div_cancel_left _ hr,hkt]

private lemma pair_mass (L : ℕ) : (mass1 S.base L)^2 ≤ 2 * mass S (L^2) := by
  let g := fun x : ℕ × ℕ => (x.1:ℝ)⁻¹ * (x.2:ℝ)⁻¹
  have hval (k f r : ℕ) (hr : r ∈ f.divisors) :
      g (expand (k,⟨f,r⟩)) = ((k:ℝ)⁻¹)^2 * (f:ℝ)⁻¹ := by
    have he : f = r * (f/r) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1).symm
    change ((↑(k*r):ℝ)⁻¹ * (↑(k*(f/r)):ℝ)⁻¹) = _
    conv_rhs => rw [he]
    simp only [Nat.cast_mul,mul_inv]
    ring
  calc
    _ = ∑ x ∈ levels S.base L ×ˢ levels S.base L, g x := by
      unfold mass1
      rw [sq,sum_product,sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    _ ≤ ∑ x ∈ (indices S L).image expand, g x :=
      sum_le_sum_of_subset_of_nonneg (pair_cover S L) (fun _ _ _ => by unfold g; positivity)
    _ ≤ ∑ z ∈ indices S L, g (expand z) :=
      sum_image_le_of_nonneg (fun _ _ => by unfold g; positivity)
    _ = (∑ k ∈ Icc 1 L, ((k:ℝ)⁻¹)^2) * mass S (L^2) := by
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


private lemma lower (L : ℕ) :
    (harmonic L:ℝ)^2 ≤ 8 * (σ S.base)^2 * mass S (L^2) := by
  have h0 : (0:ℝ) ≤ harmonic L := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (2 * σ S.base * mass1 S.base L)^2 :=
      pow_le_pow_left₀ h0 (mass_lower S.base L S.pos) 2
    _ = 4 * (σ S.base)^2 * (mass1 S.base L)^2 := by ring
    _ ≤ 4 * (σ S.base)^2 * (2 * mass S (L^2)) :=
      mul_le_mul_of_nonneg_left (pair_mass S L) (by positivity)
    _ = _ := by ring

private lemma scale {j : ℕ} (hj : 24 ≤ j) :
    ((j:ℝ)+1)^2 ≤ (96^2*8) * (σ S.base)^2 * mass S ((2^(j/24))^2) := by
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
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (lower S L) (by norm_num : (0:ℝ) ≤ 96^2)).trans (by unfold L; apply le_of_eq; ring)

private noncomputable def v (n : ℕ) := ((n:ℝ)^(3/2:ℝ))⁻¹
private noncomputable def V : ℝ := ∑' n, v n

private lemma v_nonneg (n : ℕ) : 0 ≤ v n := by unfold v; positivity

private lemma mul_v (d : ℕ) (hd : 0 < d) :
    v d = ((d:ℝ) * Real.sqrt d)⁻¹ := by
  unfold v
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add (by positivity : 0 < (d:ℝ)),Real.rpow_one]

private lemma max_div (X d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (↑(X / max d e) : ℝ) * ((d:ℝ)⁻¹ * (e:ℝ)⁻¹) ≤ X * (v d * v e) := by
  have hm : 0 < max d e := lt_of_lt_of_le hd (le_max_left _ _)
  have h : Real.sqrt d * Real.sqrt e ≤ (↑(max d e):ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (show d*e ≤ max d e ^ 2 by
      rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))⟩
  have hc : (↑(X / max d e) : ℝ) * (Real.sqrt d * Real.sqrt e) ≤ X :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans (by exact_mod_cast Nat.div_mul_le_self X (max d e))
  rw [mul_v d hd, mul_v e he]
  field_simp
  nlinarith

private lemma σ_sum (X : ℕ) :
    ∑ k ∈ Ioc 0 X, (σ k)^2 ≤ X * V^2 := by
  let D := Ioc 0 X
  let f := fun y : ℕ × ℕ => (y.1:ℝ)⁻¹ * (y.2:ℝ)⁻¹
  have ha (k : ℕ) (hk : k ∈ D) :
      (σ k)^2 ≤ ∑ y ∈ D ×ˢ D, if max y.1 y.2 ∣ k then f y else 0 := by
    have sub (d : ℕ) (hd : d ∈ k.divisors) : d ∈ D := by
      obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (mem_Ioc.mp hk).1,
        (Nat.le_of_dvd (mem_Ioc.mp hk).1 hd).trans (mem_Ioc.mp hk).2⟩
    rw [← sum_filter]
    calc
      _ = ∑ y ∈ k.divisors ×ˢ k.divisors, f y := by
        unfold σ f
        rw [sq,sum_product,sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => by unfold f; positivity)
        intro y hy
        obtain ⟨hd,he⟩ := mem_product.mp hy
        refine mem_filter.mpr ⟨mem_product.mpr ⟨sub _ hd,sub _ he⟩,?_⟩
        rcases max_choice y.1 y.2 with h|h <;> rw [h]
        · exact (Nat.mem_divisors.mp hd).1
        · exact (Nat.mem_divisors.mp he).1
  have hv : Summable v := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hh : ∑ d ∈ D, v d ≤ V := hv.sum_le_tsum D (fun _ _ => v_nonneg _)
  calc
    _ ≤ ∑ k ∈ D, ∑ y ∈ D ×ˢ D, if max y.1 y.2 ∣ k then f y else 0 := sum_le_sum ha
    _ = ∑ y ∈ D ×ˢ D, ∑ k ∈ D, if max y.1 y.2 ∣ k then f y else 0 := sum_comm
    _ ≤ ∑ y ∈ D ×ˢ D, (X:ℝ) * (v y.1 * v y.2) := by
      apply sum_le_sum
      rintro ⟨d,e⟩ h
      obtain ⟨hd,he⟩ := mem_product.mp h
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      exact max_div X d e (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
    _ = X * (∑ d ∈ D, v d)^2 := by
      rw [← mul_sum,sq,sum_product,sum_mul]
      exact congrArg ((X:ℝ) * ·) (sum_congr rfl fun d _ => (mul_sum D v (v d)).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => v_nonneg _) hh 2) (by positivity)

private lemma σ_even (H : ℕ) :
    ∑ k ∈ Icc 1 H, (σ (2*k))^2 ≤ 2 * H * V^2 := by
  have sub : ((Icc 1 H).image (fun k => 2*k)) ⊆ Ioc 0 (2*H) := by
    intro n h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ n ∈ ((Icc 1 H).image (fun k => 2*k)), (σ n)^2 :=
      (sum_image (f:=fun n => (σ n)^2) (by intro a _ b _ he; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      (by simpa using σ_sum (2*H))

private def Q (j : ℕ) := (2^(j/24))^2
private def W (j m : ℕ) := (64*(j+1)*2^j) / 2^m + 2^(j/2)

/-- The two sieving classes are distinct away from the factors of 2k.
We encode either sign as p + a = 2^m q + b, with (a,b) = (k,0) or (0,k). -/
private lemma pattern_exists {m k a b : ℕ} (hk : 0 < k)
    (hand : (a = k ∧ b = 0) ∨ (a = 0 ∧ b = k)) :
    ∃ B : Pattern, B.base = 2*k ∧ ∀ d : ℕ, d.Prime → d.Coprime B.base →
      ∀ p q : ℕ, p + a = 2^m*q + b → d ∣ q + B.shift d → d ∣ p := by
  have h (d : ℕ) : ∃ t : ℕ, d.Prime → d.Coprime (2*k) →
      ¬d ∣ t ∧ ∀ p q : ℕ, p + a = 2^m*q + b → d ∣ q + t → d ∣ p := by
    by_cases ok : d.Prime ∧ d.Coprime (2*k)
    · obtain ⟨hp,ho⟩ := ok
      obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_right.mp ho
      let c := a + (d-1)*b
      have hc : c+b = a+d*b := by
        unfold c
        rw [add_assoc, ← Nat.succ_mul, show (d-1).succ = d by have := hp.pos; omega]
      have hnd : ¬d ∣ c := by
        intro h
        have hn := hp.coprime_iff_not_dvd.mp hv
        rcases hand with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · apply hn; simpa [c] using h
        · apply hn
          have hd : d ∣ c+b := by rw [hc, zero_add]; exact dvd_mul_right _ _
          exact (Nat.dvd_add_iff_right h).mpr hd
      obtain ⟨i,hi,hu'⟩ := one_hit d (2^m) c hp.pos (hu.pow_right m)
      have hd : d ∣ 2^m*i+c := by rw [mul_comm]; exact (hu' i hi).mpr rfl
      refine ⟨i, fun _ _ => ⟨fun h => hnd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h _)).mpr hd),?_⟩⟩
      intro p q eq hq
      have he : p + (2^m*i+c) = 2^m*(q+i) + d*b := by rw [mul_add]; omega
      exact (Nat.dvd_add_iff_left hd).mpr
        (he.symm ▸ (dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_right d b)))
    · exact ⟨1,fun hp ho => (ok ⟨hp,ho⟩).elim⟩
  choose t ht using h
  exact ⟨⟨2*k,by omega,t,fun d hp ho => (ht d hp ho).1⟩,rfl,
    fun d hp ho => (ht d hp ho).2⟩

private def hits (j m a b : ℕ) :=
  ((range (W j m)).filter fun q =>
    q.Prime ∧ (2^m*q+b-a).Prime).image fun q => 2^m*q+b-a

private lemma hit_bound {j m k a b : ℕ} (hj : 24 ≤ j) (hk : 0 < k)
    (hand : (a = k ∧ b = 0) ∨ (a = 0 ∧ b = k)) :
    ((hits j m a b).card:ℝ) * ((j:ℝ)+1)^2 ≤
      4 * (Q j:ℝ) * ((j:ℝ)+1)^2 + 147456 * (σ (2*k))^2 * W j m := by
  classical
  obtain ⟨B,hB,hshift⟩ := pattern_exists (m:=m) hk hand
  have hsub : hits j m a b ⊆ range (Q j+1) ∪
      ((range (Q j+1) ∪ rough B (Q j) (W j m)).image fun q => 2^m*q+b-a) := by
    intro p hp
    obtain ⟨q,hq,eq⟩ := mem_image.mp hp
    obtain ⟨hlt,hpr,hpp⟩ := mem_filter.mp hq
    rw [eq] at hpp
    have e : p+a = 2^m*q+b := by have := hpp.pos; omega
    by_cases pl : p ≤ Q j
    · exact mem_union_left _ (mem_range.mpr (by omega))
    refine mem_union_right _ (mem_image.mpr ⟨q,?_,eq⟩)
    by_cases ql : q ≤ Q j
    · exact mem_union_left _ (mem_range.mpr (by omega))
    refine mem_union_right _ (mem_filter.mpr ⟨hlt,?_⟩)
    intro d hd ho hl
    exact ⟨fun h => ql (((Nat.prime_dvd_prime_iff_eq hd hpr).mp h).symm.le.trans hl),
      fun h => pl (((Nat.prime_dvd_prime_iff_eq hd hpp).mp (hshift d hd ho p q e h)).symm.le.trans hl)⟩
  have hq : 1 ≤ Q j := by change 0 < Q j; unfold Q; positivity
  have hw : Q j ^ 4 ≤ W j m := by
    apply le_add_left
    unfold Q
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (hits j m a b).card ≤ 4 * Q j + (rough B (Q j) (W j m)).card := by
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    have h := ht.trans (Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _)
    rw [card_range] at h
    omega
  have hr := scale B hj
  rw [hB] at hr
  calc
    _ ≤ (4*(Q j:ℝ) + (rough B (Q j) (W j m)).card) * ((j:ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ ≤ 4*(Q j:ℝ)*((j:ℝ)+1)^2 + (rough B (Q j) (W j m)).card *
        ((96^2*8:ℝ) * (σ (2*k))^2 * mass B (Q j)) := by
      rw [add_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hr (by positivity)) _
    _ = 4*(Q j:ℝ)*((j:ℝ)+1)^2 + (96^2*8:ℝ) * (σ (2*k))^2 *
        ((rough B (Q j) (W j m)).card * mass B (Q j)) := by ring
    _ ≤ 4*(Q j:ℝ)*((j:ℝ)+1)^2 + (96^2*8:ℝ) * (σ (2*k))^2 * (2*W j m) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (rough_bound B _ _ hq hw) (by positivity)) _
    _ = _ := by ring

private def column (j H m : ℕ) :=
  (Icc 1 H).biUnion fun k => hits j m k 0 ∪ hits j m 0 k

private lemma column_bound {j : ℕ} (hj : 24 ≤ j) (H m : ℕ) :
    ((column j H m).card:ℝ) * ((j:ℝ)+1)^2 ≤
      H * (8 * (Q j:ℝ) * ((j:ℝ)+1)^2 + 589824 * V^2 * W j m) := by
  let L := ((j:ℝ)+1)^2
  have hh : (column j H m).card ≤ ∑ k ∈ Icc 1 H,
      ((hits j m k 0).card + (hits j m 0 k).card) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le _ _)
  have he : (column j H m).card ≤ ∑ k ∈ Icc 1 H,
      (((hits j m k 0).card:ℝ) + (hits j m 0 k).card) := by exact_mod_cast hh
  calc
    _ ≤ (∑ k ∈ Icc 1 H, (((hits j m k 0).card:ℝ) + (hits j m 0 k).card)) * L :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ ∑ k ∈ Icc 1 H,
        (8 * (Q j:ℝ) * L + 294912 * (σ (2*k))^2 * W j m) := by
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      have h := (mem_Icc.mp hk).1
      unfold L
      linarith only [hit_bound (m:=m) (a:=k) (b:=0) hj h (.inl ⟨rfl,rfl⟩),
        hit_bound (m:=m) (a:=0) (b:=k) hj h (.inr ⟨rfl,rfl⟩)]
    _ = H * (8 * (Q j:ℝ) * L) + 294912 * (∑ k ∈ Icc 1 H, (σ (2*k))^2) * W j m := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel,
        ← sum_mul,← mul_sum]
    _ ≤ H * (8 * (Q j:ℝ) * L) + 294912 * (2 * H * V^2) * W j m := by
      gcongr; exact σ_even H
    _ = _ := by unfold L; ring

private def total (j H K : ℕ) :=
  (range (2*j+1)).biUnion fun u => column j H (K+u)

private lemma sum_width (j K : ℕ) :
    ∑ u ∈ range (2*j+1), (W j (K+u):ℝ) ≤
      128*((j:ℝ)+1)*2^j*(1/2:ℝ)^K + (2*(j:ℝ)+1)*2^(j/2) := by
  have hh : ∑ u ∈ range (2*j+1), (1/2:ℝ)^u ≤ 2 := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
      _ (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let y := 64*((j:ℝ)+1)*2^j*(1/2:ℝ)^K
  calc
    _ ≤ ∑ u ∈ range (2*j+1), (y * (1/2:ℝ)^u + 2^(j/2)) := by
      apply sum_le_sum
      intro u _
      unfold W
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
      apply add_le_add_left
      refine Nat.cast_div_le.trans ?_
      unfold y
      push_cast
      rw [pow_add]
      simp only [one_div, inv_pow]
      apply le_of_eq
      field_simp
    _ = y * (∑ u ∈ range (2*j+1), (1/2:ℝ)^u) + (2*(j:ℝ)+1)*2^(j/2) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range]
      push_cast
      rfl
    _ ≤ y * 2 + (2*(j:ℝ)+1)*2^(j/2) := by unfold y; gcongr
    _ = _ := by unfold y; ring

private lemma total_bound {j H : ℕ} (hj : 24 ≤ j) (K : ℕ)
    {t : ℝ} (ht : 0 < t) (hH : (H:ℝ) ≤ t * (j+1)) :
    ((total j H K).card:ℝ) ≤
      t * ((16*((j:ℝ)+1)^2 + 1179648*V^2)*2^(j/2) +
        75497472*V^2*2^j*(1/2:ℝ)^K) := by
  let A := (j:ℝ) + 1
  let D := 128*A*2^j*(1/2:ℝ)^K + 2*A*2^(j/2)
  have hc : ((total j H K).card:ℝ) ≤
      ∑ u ∈ range (2*j+1), ((column j H (K+u)).card:ℝ) := by
    exact_mod_cast (show (total j H K).card ≤
      ∑ u ∈ range (2*j+1), (column j H (K+u)).card from card_biUnion_le)
  have ha : 0 < A := by unfold A; positivity
  have ha' : 2*(j:ℝ)+1 ≤ 2*A := by unfold A; linarith
  have hw : ∑ u ∈ range (2*j+1), (W j (K+u):ℝ) ≤ D := by
    refine (sum_width j K).trans ?_
    unfold D
    exact add_le_add_right (mul_le_mul_of_nonneg_right ha' (by positivity)) _
  have hq : (Q j:ℝ) ≤ 2^(j/2) := by
    exact_mod_cast (show Q j ≤ 2^(j/2) by
      unfold Q
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  calc
    _ ≤ (∑ u ∈ range (2*j+1), ((column j H (K+u)).card:ℝ)) * A^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ ∑ u ∈ range (2*j+1), (H:ℝ) *
        (8 * (Q j:ℝ) * A^2 + 589824 * V^2 * W j (K+u)) := by
      rw [sum_mul]
      exact sum_le_sum fun u _ => column_bound hj H (K+u)
    _ = H * ((2*(j:ℝ)+1) * (8*(Q j:ℝ)*A^2) +
        589824*V^2*(∑ u ∈ range (2*j+1), (W j (K+u):ℝ))) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum]
      push_cast
      rfl
    _ ≤ (t*A) * ((2*A) * (8*2^(j/2)*A^2) + 589824*V^2*D) := by
      gcongr
    _ = _ := by unfold D A; ring

private lemma exp_large {j : ℕ} (hj : 24 ≤ j) : 64*(j+1) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

private lemma nth_bound {j n : ℕ} (hj : 24 ≤ j) (hn : n ≤ 2^(j+1)) :
    Nat.nth Nat.Prime (n-1) ≤ 32*(j+1)*2^j := by
  let X := 32*(j+1)*2^j
  have hx : 1 < X := by
    have := (show 0 < (2:ℕ)^j by positivity)
    unfold X
    nlinarith
  have hx' : X+1 ≤ 2^(2*j) := by
    rw [two_mul,pow_add]
    unfold X
    have hh := Nat.mul_le_mul_right (2^j) (exp_large hj)
    unfold X at hx
    linarith only [hh,hx]
  have hlog : Real.log ((X:ℝ)+1) ≤ 2*((j:ℝ)+1) := by
    have h := Real.log_le_log (by positivity : 0 < (X:ℝ)+1)
      (by exact_mod_cast hx' : (X:ℝ)+1 ≤ 2^(2*j))
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith [Real.log_two_lt_d9,(Nat.cast_nonneg (α:=ℝ) j)]
  have hlo : Real.log (X:ℝ) ≤ 2*((j:ℝ)+1) :=
    (Real.log_le_log (by positivity) (by linarith : (X:ℝ) ≤ X+1)).trans hlog
  have hc : ((2:ℝ)^(j+1)) ≤ X.primeCounting := by
    refine le_trans ?_ (Chebyshev.pi_ge X)
    apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hx))).mpr
    have hxlog : 16*((j:ℝ)+1)*2^j ≤ X*Real.log 2 := by
      calc
        _ = X*(1/2:ℝ) := by unfold X;push_cast;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (2:ℝ)^(j+1) by positivity)
    have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
      (show 0 ≤ (j:ℝ)+1 by positivity)
    rw [pow_succ] at hmul ⊢
    linarith only [hmul,hxlog,hlog,h1,show 0 < (j:ℝ)+1 by positivity]
  have hcnt : 2^(j+1) ≤ X.primeCounting := by exact_mod_cast hc
  apply Nat.le_of_lt_succ
  change Nat.nth Nat.Prime (n-1) < X+1
  apply Nat.nth_lt_of_lt_count
  change n-1 < X.primeCounting
  have : 0 < (2:ℕ)^(j+1) := by positivity
  omega

private def event (K H n : ℕ) : Prop :=
  ∃ k ∈ Icc 1 H, ∃ m ≥ K, ∃ q : ℕ, q.Prime ∧
    ((Nat.nth Nat.Prime (n-1):ℤ) + k = 2^m*(q:ℤ) ∨
     (Nat.nth Nat.Prime (n-1):ℤ) - k = 2^m*(q:ℤ))

private lemma event_mem {n K H j : ℕ} (hj : 24 ≤ j)
    (hn : n ≤ 2^(j+1)) (hH : H ≤ (j+1)*2^j) (h : event K H n) :
    Nat.nth Nat.Prime (n-1) ∈ total j H K := by
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hx : p ≤ 32*(j+1)*2^j := nth_bound hj hn
  obtain ⟨k,hk,m,hm,q,hq,eq⟩ := h
  have he : p+k = 2^m*q ∨ p = 2^m*q+k := by
    rcases eq with e|e
    · left;unfold p;exact_mod_cast e
    · right;unfold p;exact_mod_cast sub_eq_iff_eq_add.mp e
  have hs : q*2^m ≤ 64*(j+1)*2^j := by
    rw [mul_comm q]
    have := (mem_Icc.mp hk).2
    rw [mul_assoc] at hx ⊢
    omega
  have hqm : q < W j m := by
    have le := (Nat.le_div_iff_mul_le (by positivity)).mpr hs
    have : 0 < (2:ℕ)^(j/2) := by positivity
    unfold W
    omega
  have hml : m ≤ 2*j := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
    calc
      _ ≤ q*2^m := Nat.le_mul_of_pos_left _ hq.pos
      _ ≤ _ := hs
      _ ≤ _ := by rw [two_mul,pow_add]; exact Nat.mul_le_mul_right _ (exp_large hj)
  refine mem_biUnion.mpr ⟨m-K,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le hm]
  refine mem_biUnion.mpr ⟨k,hk,?_⟩
  have mark (a b : ℕ) (e : p+a = 2^m*q+b) : p ∈ hits j m a b := by
    have e' : 2^m*q+b-a = p := by omega
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr hqm,hq,e'.symm ▸ hp⟩,e'⟩
  rcases he with e|e
  · exact mem_union_left _ (mark k 0 (by omega))
  · exact mem_union_right _ (mark 0 k (by omega))

open scoped Classical in
private lemma event_bound {K H j N : ℕ} (hj : 24 ≤ j)
    (hn : N ≤ 2^(j+1)) (hH : H ≤ (j+1)*2^j) :
    (∑ n ∈ Icc 1 N, if event K H n then (1:ℝ) else 0) ≤ ((total j H K).card:ℝ) := by
  have hi : ((Icc 1 N).filter (event K H)).card ≤ (total j H K).card := by
    apply card_le_card_of_injOn (fun n => Nat.nth Nat.Prime (n-1))
    · intro n h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact event_mem hj ((mem_Icc.mp h₁).2.trans hn) hH h₂
    · intro n h l h' eq
      have nx := (mem_Icc.mp (mem_filter.mp h).1).1
      have lx := (mem_Icc.mp (mem_filter.mp h').1).1
      have e : n-1 = l-1 := Nat.nth_injective Nat.infinite_setOfPred_prime eq
      omega
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hi

private lemma small_error {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      t * ((16*((j:ℝ)+1)^2+1179648*V^2)*2^(j/2)) ≤ (ε/2)*2^j := by
  let c := t * (256 + 1179648 * V^2)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (show (0:ℝ) < (ε/2)/c by positivity)))
  filter_upwards [eventually_ge_atTop (2*J+24)] with j hj
  let l := j/2
  have hh : J ≤ l := by unfold l; omega
  have hp : (l:ℝ)^2 / 2^l < (ε/2)/c := hJ l hh
  have hh' : c * (l:ℝ)^2 ≤ (ε/2)*2^l := by
    have := (div_lt_div_iff₀ (by positivity) hc).mp hp
    linarith
  have he : (j:ℝ)+1 ≤ 4*l := by exact_mod_cast (show j+1 ≤ 4*l by unfold l;omega)
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by unfold l;omega)
  have hv : V^2 ≤ V^2 * (l:ℝ)^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hl)
  have he' : (16*((j:ℝ)+1)^2+1179648*V^2) ≤ (256+1179648*V^2)*(l:ℝ)^2 := by
    linarith only [hv,pow_le_pow_left₀ (by positivity) he 2]
  calc
    _ ≤ (c * (l:ℝ)^2) * 2^l := by
      unfold c
      rw [mul_assoc t _ ((l:ℝ)^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (by positivity)) ht.le
    _ ≤ ((ε/2) * 2^l) * 2^l := mul_le_mul_of_nonneg_right hh' (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by unfold l; omega)) (by positivity)

private lemma radius_le {t : ℝ} (ht : 0 < t) {N j : ℕ}
    (hN : 1 ≤ N) (hn : N ≤ 2^(j+1)) :
    (↑⌊t * Real.log (N:ℝ)⌋₊:ℝ) ≤ t * (j+1) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine (Nat.floor_le (mul_nonneg ht.le (Real.log_nonneg hx))).trans ?_
  apply mul_le_mul_of_nonneg_left _ ht.le
  have h := Real.log_le_log (by linarith : 0 < (N:ℝ))
    (by exact_mod_cast hn : (N:ℝ) ≤ 2^(j+1))
  rw [Real.log_pow] at h
  push_cast at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

open scoped Classical in
private lemma main_bound {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N, if event K ⌊t * Real.log N⌋₊ n then (1:ℝ) else 0) / N ≤ ε := by
  have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (t * (75497472*V^2))
  rw [mul_zero] at ha
  filter_upwards [ha.eventually (gt_mem_nhds (half_pos hε))] with K hK
  change t * (75497472*V^2)*(1/2:ℝ)^K < ε/2 at hK
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (small_error ht hε)
  obtain ⟨R,hR⟩ := exists_nat_gt t
  filter_upwards [eventually_ge_atTop (2^(J+R+24):ℕ)] with N hN
  let j := Nat.log 2 N
  let H := ⌊t * Real.log N⌋₊
  have hj : J+R+24 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hle : 2^j ≤ N := Nat.pow_log_le_self _ hN0.ne'
  have hn : N ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) N).le
  have hH : (H:ℝ) ≤ t*(j+1) := radius_le ht hN0 hn
  have hH' : H ≤ (j+1)*2^j := by
    have ht' : t ≤ (2:ℝ)^j := hR.le.trans (by exact_mod_cast
      (show R ≤ 2^j from le_trans (by omega : R ≤ j) Nat.lt_two_pow_self.le))
    have h := hH.trans (mul_le_mul_of_nonneg_right ht' (by positivity))
    rw [mul_comm] at h
    exact_mod_cast h
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  refine (event_bound (K:=K) (by omega : 24 ≤ j) hn hH').trans
    ((total_bound (by omega : 24 ≤ j) K ht hH).trans ?_)
  have herr := hJ j (by omega)
  have hmain := mul_le_mul_of_nonneg_right hK.le (by positivity : 0 ≤ (2:ℝ)^j)
  have hlast := mul_le_mul_of_nonneg_left
    (by exact_mod_cast hle : (2:ℝ)^j ≤ N) hε.le
  linarith only [herr,hmain,hlast]

open scoped Classical in
theorem large_exponent_tail :
  let P := fun n k m : ℕ =>
    let p := (Nat.nth Nat.Prime (n-1) : ℤ)
    ∃ q : ℕ, q.Prime ∧ (p + k = 2^m * (q:ℤ) ∨ p - k = 2^m * (q:ℤ))
  ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N, if ∃ k ∈ Icc 1 ⌊t * Real.log N⌋₊, ∃ m ≥ K, P n k m
      then (1:ℝ) else 0) / N ≤ ε := by
  intro P t ht ε hε
  filter_upwards [main_bound ht hε] with K hK
  filter_upwards [hK] with N hN
  refine le_trans (le_of_eq ?_) hN
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun n _ => ?_)
  by_cases h : event K ⌊t * Real.log N⌋₊ n
  · rw [if_pos h]
    apply if_pos
    exact h
  · rw [if_neg h]
    apply if_neg
    exact h


end DyadicSieve

theorem OMA.solution : OMA.R_oeis_a213982_R1_H1_R1.H2 :=
  DyadicSieve.large_exponent_tail
