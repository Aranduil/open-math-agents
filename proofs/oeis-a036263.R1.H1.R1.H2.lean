import OMAReductions.R_oeis_a036263_R1_H1_R1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/408566 (target by @MonMothma1ABY)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418811
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418200
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418032
-- Source: https://doi.org/10.1112/S0025579300016442 (P. X. Gallagher, small prime cutoff)

/-!
Binomial moments for intervals ending at primes.

Fix the number of earlier primes chosen in each interval. For each
anchor class modulo a small primorial, count sets of offsets avoiding
all the small primes. Then sieve the anchor itself and the chosen
offsets simultaneously by every remaining prime up to a power cutoff,
omitting primes dividing differences of offsets. As in Gallagher's
treatment of singular series, a cutoff of order log of the interval
length makes the cost of the omitted primes bounded for each fixed
moment order. No asymptotic for prime tuples is required.

The sieve uses normalized centered products and an induction on the
number of forbidden residues. The induction retains a factor at every
old prime which pays for the coprimality restriction at the next step.
-/

namespace AnchorSieve
open Finset Filter

private noncomputable def cost (s p : ℕ) : ℝ := s / ((p-s:ℕ):ℝ)
private noncomputable def term (s d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, cost s p
private lemma cost_nonneg (s p : ℕ) : 0 ≤ cost s p := by unfold cost; positivity
private lemma term_nonneg (s d : ℕ) : 0 ≤ term s d :=
  prod_nonneg (fun _ _ => cost_nonneg _ _)

private structure Pattern where
  base : ℕ
  pos : 0 < base
  a : ℕ
  b : ℕ
  offsets : Finset ℕ
  regular : ∀ p : ℕ, p.Prime → p.Coprime base →
    2 * offsets.card ≤ p ∧ p.Coprime a ∧ Set.InjOn (· % p) (offsets : Set ℕ)

variable (S : Pattern)

private noncomputable def hits (p n : ℕ) : ℝ :=
  ∑ x ∈ S.offsets, if p ∣ S.a*n+S.b+x then 1 else 0
private noncomputable def localFactor (p n : ℕ) : ℝ :=
  cost S.offsets.card p - (cost S.offsets.card p+1)*hits S p n
private noncomputable def weight (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localFactor S p n

private lemma alternatives (p n : ℕ) (hp : p.Prime) (hc : p.Coprime S.base) :
    localFactor S p n = cost S.offsets.card p ∨ localFactor S p n = -1 := by
  by_cases h : ∃ x ∈ S.offsets, p ∣ S.a*n+S.b+x
  · obtain ⟨x,hx,h⟩ := h
    have hu : hits S p n = 1 := by
      unfold hits
      rw [sum_eq_single_of_mem x hx, if_pos h]
      intro y hy hn
      refine if_neg fun hf => hn ?_
      apply (S.regular p hp hc).2.2 hy hx
      exact Nat.ModEq.add_left_cancel' (S.a*n+S.b)
        ((Nat.dvd_iff_mod_eq_zero.mp hf).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm)
    right
    rw [localFactor,hu]
    ring
  · push Not at h
    have hz : hits S p n = 0 := sum_eq_zero fun x hx => if_neg (h x hx)
    left
    simp [localFactor,hz]

private lemma abs_weight (d n : ℕ) (hc : d.Coprime S.base) : |weight S d n| ≤ 1 := by
  unfold weight
  rw [abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hm := Nat.Coprime.of_dvd_left hpd hc
  rcases alternatives S p n hpr hm with h | h
  · rw [h,abs_of_nonneg (cost_nonneg _ _)]
    have hk := (S.regular p hpr hm).1
    have := hpr.pos
    exact div_le_one_of_le₀ (by exact_mod_cast (show S.offsets.card ≤ p-S.offsets.card by omega)) (by positivity)
  · simp [h]

private lemma periodic (d n t : ℕ) (hd : d ∣ t) :
    weight S d (t+n) = weight S d n := by
  apply prod_congr rfl
  intro p hp
  have hpt : p ∣ S.a*t := dvd_mul_of_dvd_right ((Nat.mem_primeFactors.mp hp).2.1.trans hd) _
  have he (r : ℕ) : p ∣ S.a*t+r ↔ p ∣ r := (Nat.dvd_add_iff_right hpt).symm
  simp only [localFactor,hits,mul_add,add_assoc,he]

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
    (∑ k ∈ range p, (localFactor S p (k*h+r))^2) ≤ (p:ℝ) * cost S.offsets.card p := by
  obtain ⟨hs,ha,_⟩ := S.regular p hp ho
  have ht : ∑ k ∈ range p, hits S p (k*h+r) = (S.offsets.card:ℝ) := by
    unfold hits
    rw [sum_comm]
    have hm (x : ℕ) (_ : x ∈ S.offsets) :
        (∑ k ∈ range p, if p ∣ S.a*(k*h+r)+S.b+x then (1:ℝ) else 0) = 1 := by
      obtain ⟨j,hj,hiff⟩ := one_hit p (S.a*h) (S.a*r+S.b+x) hp.pos (ha.mul_right hc)
      have hd (i : ℕ) (hi : i ∈ range p) :
          p ∣ S.a*(i*h+r)+S.b+x ↔ i=j := by
        rw [show S.a*(i*h+r)+S.b+x = i*(S.a*h)+(S.a*r+S.b+x) by ring, hiff i hi]
      rw [sum_eq_single_of_mem j hj,if_pos ((hd j hj).mpr rfl)]
      intro y hy hn
      exact if_neg (mt (hd y hy).mp hn)
    rw [sum_congr rfl hm]
    simp
  have hz : (∑ k ∈ range p, localFactor S p (k*h+r)) = 0 := by
    unfold localFactor
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,ht]
    have := hp.pos
    have hpos : (0:ℝ) < p-(S.offsets.card:ℝ) :=
      sub_pos.mpr (by exact_mod_cast (show S.offsets.card < p by omega))
    rw [cost,Nat.cast_sub (by omega)]
    field_simp
    ring
  refine ⟨hz,?_⟩
  have hsquare (k : ℕ) (_ : k ∈ range p) :
      (localFactor S p (k*h+r))^2 = cost S.offsets.card p +
        (cost S.offsets.card p-1) * localFactor S p (k*h+r) := by
    rcases alternatives S p (k*h+r) hp ho with h | h <;> rw [h] <;> ring
  rw [sum_congr rfl hsquare,sum_add_distrib,← mul_sum,hz,sum_const,nsmul_eq_mul,card_range]
  simp

private lemma diag (d : ℕ) (hd : Squarefree d) (hc : d.Coprime S.base) :
    ∑ n ∈ range d, (weight S d n)^2 ≤ (d:ℝ)*term S.offsets.card d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d=1
    · simp [h,weight,term]
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨hpu,_,hu⟩ := Nat.squarefree_mul_iff.mp hd
    have hu0 := Nat.pos_of_ne_zero hu.ne_zero
    have hlt : u < p*u := by nlinarith [hp.one_lt]
    have hpm := Nat.Coprime.of_dvd_left (dvd_mul_right p u) hc
    have hum := Nat.Coprime.of_dvd_left (dvd_mul_left u p) hc
    have hn : p ∉ u.primeFactors :=
      fun ht => hp.coprime_iff_not_dvd.mp hpu (Nat.mem_primeFactors.mp ht).2.1
    unfold term
    rw [block_sum,Nat.primeFactors_mul hp.ne_zero hu.ne_zero,hp.primeFactors,singleton_union,
      prod_insert hn,Nat.cast_mul,mul_mul_mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih u hlt hu hum) (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _)))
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
  ∑ d ∈ levels S.base Q, term S.offsets.card d

private lemma one_mass (Q : ℕ) (hQ : 1 ≤ Q) : 1 ≤ mass S Q := by
  have h1 : 1 ∈ levels S.base Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hQ⟩,
    squarefree_one, Nat.coprime_one_left S.base⟩
  simpa [mass,term] using single_le_sum
    (f:=fun d : ℕ => term S.offsets.card d) (fun _ _ => term_nonneg _ _) h1

private lemma pair (Q X d e : ℕ) (hd : d ∈ levels S.base Q) (he : e ∈ levels S.base Q) :
    ∑ n ∈ range X, weight S d n * weight S e n ≤
      (if d=e then X * (term S.offsets.card d) else 0) + (Q:ℝ)^2 := by
  obtain ⟨hdI,hds,hdc⟩ := mem_filter.mp hd
  obtain ⟨heI,hes,hec⟩ := mem_filter.mp he
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdI
  obtain ⟨he1,he2⟩ := mem_Icc.mp heI
  have hu (n : ℕ) : weight S d n * weight S e n ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_mul (abs_weight S _ _ hdc) (abs_weight S _ _ hec) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  split
  next hde =>
    subst e
    have hh := partial_period (fun n => weight S d n * weight S d n) d X hd1 ((d:ℝ)*term S.offsets.card d)
      (mul_nonneg (Nat.cast_nonneg _) (term_nonneg _ _)) (by simpa only [sq] using diag S d hds hdc) hu
      (fun k n => by rw [periodic S _ _ _ (dvd_mul_left _ _)])
    have hdn : (d:ℝ) ≠ 0 := by positivity
    rw [← mul_assoc,div_mul_cancel₀ _ hdn] at hh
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
    _ ≤ ∑ d ∈ t, ∑ e ∈ t, ((if d=e then X * (term S.offsets.card d) else 0) + (Q:ℝ)^2) :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he => pair S _ _ _ _ hd he))
    _ = X * mass S Q + (t.card:ℝ)^2 * (Q:ℝ)^2 := by
      unfold mass
      rw [mul_sum]
      simp_rw [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro d hd
        exact sum_ite_eq_of_mem t d (fun _ => (X:ℝ) * (term S.offsets.card d)) hd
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
  ∀ p : ℕ, p.Prime → p.Coprime S.base → p ≤ Q → ∀ x ∈ S.offsets, ¬p ∣ S.a*n+S.b+x

private noncomputable def rough (Q X : ℕ) := by
  classical
  exact (range X).filter (survives S Q)

private lemma on_rough (Q n d : ℕ) (hr : survives S Q n)
    (hd : d ∈ levels S.base Q) :
    weight S d n = term S.offsets.card d := by
  obtain ⟨hl,hs,hc⟩ := mem_filter.mp hd
  show weight S d n = ∏ p ∈ d.primeFactors, cost S.offsets.card p
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpr,hpd,hdn⟩ := Nat.mem_primeFactors.mp hp
  have hpQ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hpd).trans (mem_Icc.mp hl).2
  have hf := hr p hpr (Nat.Coprime.of_dvd_left hpd hc) hpQ
  have hz : hits S p n = 0 := sum_eq_zero fun x hx => if_neg (hf x hx)
  simp [localFactor,hz]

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

private lemma divisors_expansion (f g : ℕ → ℝ) {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (f p + g p)) =
      ∑ z ∈ d.divisorsAntidiagonal,
        (∏ p ∈ z.1.primeFactors, f p) * (∏ p ∈ z.2.primeFactors, g p) := by
  let F := ArithmeticFunction.prodPrimeFactors f
  let G := ArithmeticFunction.prodPrimeFactors g
  have eq := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors f)
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors g) hd
  rw [ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,ArithmeticFunction.mul_apply] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply prod_congr rfl
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1
    rw [ArithmeticFunction.add_apply,ArithmeticFunction.prodPrimeFactors_apply h.ne_zero,
      ArithmeticFunction.prodPrimeFactors_apply h.ne_zero,h.primeFactors,prod_singleton,prod_singleton]
  · apply sum_congr rfl
    intro z hz
    obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hne : z.1*z.2 ≠ 0 := he ▸ h0
    rw [ArithmeticFunction.prodPrimeFactors_apply (left_ne_zero_of_mul hne),
      ArithmeticFunction.prodPrimeFactors_apply (right_ne_zero_of_mul hne)]

private lemma inv_prod {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (p:ℝ)⁻¹) = (d:ℝ)⁻¹ := by
  rw [prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]

private lemma reciprocal_prod {d : ℕ} (hd : Squarefree d) :
    σ d = ∏ p ∈ d.primeFactors, (1+(p:ℝ)⁻¹) := by
  simp_rw [add_comm (1:ℝ)]
  rw [divisors_expansion (fun p => (p:ℝ)⁻¹) (fun _ => 1) hd]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (∏ p ∈ a.primeFactors, (p:ℝ)⁻¹) *
    (∏ _p ∈ b.primeFactors, (1:ℝ)))]
  apply sum_congr rfl
  intro a ha
  have h := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp ha).1 hd
  simp [inv_prod h]

private lemma reciprocal_mul {m d : ℕ} (hm : Squarefree m) (hd : Squarefree d)
    (hc : m.Coprime d) : σ (m*d) = σ m * σ d := by
  rw [reciprocal_prod (Nat.squarefree_mul_iff.mpr ⟨hc,hm,hd⟩),reciprocal_prod hm,
    reciprocal_prod hd,Nat.primeFactors_mul hm.ne_zero hd.ne_zero,prod_union hc.disjoint_primeFactors]

private lemma reciprocal_pos {d : ℕ} (hd : Squarefree d) : 0 < σ d := by
  rw [reciprocal_prod hd]
  exact prod_pos fun _ _ => by positivity

private lemma cost_lift (k p : ℕ) (hp : k+1 < p) :
    cost k p * (1 + (p:ℝ)⁻¹) + (p:ℝ)⁻¹ ≤ cost (k+1) p := by
  have hab : (k:ℝ)+1 < p := by exact_mod_cast hp
  have ha : (0:ℝ) < p-(k:ℝ) := by linarith
  have hb : (0:ℝ) < p-((k:ℝ)+1) := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  simp only [cost,Nat.cast_sub (show k ≤ p by omega),Nat.cast_sub hp.le,Nat.cast_add,Nat.cast_one]
  calc
    _ = ((k:ℝ)+1) / (p-k) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

private lemma expanded_term (k : ℕ) {d : ℕ} (hd : Squarefree d)
    (ha : ∀ p ∈ d.primeFactors, k+1 < p) :
    (∑ z ∈ d.divisorsAntidiagonal, term k z.1 * σ z.1 * (z.2:ℝ)⁻¹) ≤ term (k+1) d := by
  let f (p : ℕ) := cost k p * (1+(p:ℝ)⁻¹)
  calc
    _ = ∑ z ∈ d.divisorsAntidiagonal,
          (∏ p ∈ z.1.primeFactors, f p) * (∏ p ∈ z.2.primeFactors, (p:ℝ)⁻¹) := by
      apply sum_congr rfl
      intro z hz
      have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
      obtain ⟨_,h1,h2⟩ := Nat.squarefree_mul_iff.mp
        (show Squarefree (z.1*z.2) by rw [he];exact hd)
      unfold f term
      rw [prod_mul_distrib,reciprocal_prod h1,inv_prod h2]
    _ ≤ _ := by
      rw [← divisors_expansion f (fun p => (p:ℝ)⁻¹) hd]
      apply Finset.prod_le_prod
      · intro p _
        unfold f
        exact add_nonneg (mul_nonneg (cost_nonneg _ _) (by positivity)) (by positivity)
      · exact fun p hp => cost_lift _ _ (ha p hp)

/-- Lift the sieve dimension by one. For each permitted d, multiply by a fresh
squarefree divisor coprime to md. Regroup by the product, using the local
inequality at every prime in that product. -/
private lemma lift (m k Y L : ℕ) (hp : ∀ p : ℕ, p.Prime → p.Coprime m → k+1 < p) :
    (∑ d ∈ levels m Y, term k d * σ d * mass1 (m*d) L) ≤
      ∑ e ∈ levels m (Y*L), term (k+1) e := by
  let A := (levels m Y).sigma fun d => levels (m*d) L
  let B := (levels m (Y*L)).sigma fun e => e.divisorsAntidiagonal
  let f (z : Σ _:ℕ, ℕ) : Σ _:ℕ, ℕ × ℕ := ⟨z.1*z.2, z.1,z.2⟩
  let w (z : Σ _:ℕ, ℕ × ℕ) := term k z.2.1 * σ z.2.1 * (z.2.2:ℝ)⁻¹
  have hinj : Function.Injective f := by
    rintro ⟨d,a⟩ ⟨e,b⟩ h
    simp [f] at h
    simpa using h.2
  have hsub : A.image f ⊆ B := by
    intro z hz
    obtain ⟨⟨d,a⟩,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨hda,haa⟩ := mem_sigma.mp hd
    change a ∈ levels (m*d) L at haa
    change d ∈ levels m Y at hda
    obtain ⟨hd,hds,hdc⟩ := mem_filter.mp hda
    obtain ⟨ha,has,hac⟩ := mem_filter.mp haa
    obtain ⟨hd0,hdY⟩ := mem_Icc.mp hd
    obtain ⟨ha0,haL⟩ := mem_Icc.mp ha
    obtain ⟨ham,had⟩ := Nat.coprime_mul_iff_right.mp hac
    have hda0 : 1 ≤ d*a := Nat.mul_pos hd0 ha0
    apply mem_sigma.mpr
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hda0,Nat.mul_le_mul hdY haL⟩,
      Nat.squarefree_mul_iff.mpr ⟨had.symm,hds,has⟩,Nat.coprime_mul_iff_left.mpr ⟨hdc,ham⟩⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.ne_of_gt hda0⟩⟩
  calc
    _ = ∑ z ∈ A.image f, w z := by
      rw [sum_image hinj.injOn,sum_sigma]
      simp only [w,f,mass1,mul_sum]
    _ ≤ ∑ z ∈ B, w z := sum_le_sum_of_subset_of_nonneg hsub
      (fun z _ _ => mul_nonneg (mul_nonneg (term_nonneg _ _) (σ_nonneg _)) (by positivity))
    _ ≤ _ := by
      rw [sum_sigma]
      apply sum_le_sum
      intro e he
      obtain ⟨_,hs,hc⟩ := mem_filter.mp he
      apply expanded_term _ hs
      intro p hpe
      exact hp p (Nat.mem_primeFactors.mp hpe).1
        (Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp hpe).2.1 hc)

private lemma lifted_mass {m : ℕ} (hm : Squarefree m) (k L : ℕ)
    (hp : ∀ p : ℕ, p.Prime → p.Coprime m → k < p) :
    (harmonic L:ℝ)^k ≤ (2 * σ m)^k * ∑ d ∈ levels m (L^k), term k d := by
  induction k with
  | zero =>
    have h1 : 1 ∈ levels m 1 := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by decide⟩,
      squarefree_one, Nat.coprime_one_left m⟩
    simpa [term] using single_le_sum
      (f:=fun d : ℕ => term 0 d) (fun _ _ => term_nonneg _ _) h1
  | succ k ih =>
    have hσ := reciprocal_pos hm
    have hh : 0 ≤ (harmonic L:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact sum_nonneg fun _ _ => by push_cast;positivity
    rw [pow_succ,pow_succ,pow_succ]
    calc
      _ ≤ ((2 * σ m)^k * ∑ d ∈ levels m (L^k), term k d) * harmonic L :=
        mul_le_mul_of_nonneg_right (ih (fun p h hc => Nat.lt_of_succ_lt (hp p h hc))) hh
      _ ≤ (2 * σ m)^k * (2 * σ m) *
          ∑ d ∈ levels m (L^k), term k d * σ d * mass1 (m*d) L := by
        rw [mul_assoc,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sum_mul,mul_sum]
        apply sum_le_sum
        intro d hd
        obtain ⟨_,hs,hc⟩ := mem_filter.mp hd
        have h := mass_lower (m*d) L (Nat.pos_of_ne_zero (mul_ne_zero hm.ne_zero hs.ne_zero))
        rw [reciprocal_mul hm hs hc.symm] at h
        exact (mul_le_mul_of_nonneg_left h (term_nonneg k d)).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (lift _ _ _ _ hp) (by positivity)

/-- Product of positive differences of a pattern, to control the primes
omitted on account of coincident residues. -/
private def Δ (D : Finset ℕ) :=
  ∏ x ∈ D, ∏ y ∈ D, if x < y then y-x else 1

private lemma delta_pos (D : Finset ℕ) : 0 < Δ D := by
  apply prod_pos
  intro x _
  apply prod_pos
  intro y _
  split <;> omega

private lemma delta_le {D : Finset ℕ} {H : ℕ} (hH : 1 ≤ H)
    (hD : ∀ x ∈ D, x ≤ H) : Δ D ≤ H^(D.card*D.card) := by
  rw [pow_mul]
  apply prod_le_pow_card
  intro x _
  apply prod_le_pow_card
  intro y hy
  specialize hD y hy
  split <;> omega

private lemma delta_inj {D : Finset ℕ} {p : ℕ} (h : ¬ p ∣ Δ D) :
    Set.InjOn (· % p) (D : Set ℕ) := by
  have aux : ∀ x ∈ D, ∀ y ∈ D, x < y → x % p ≠ y % p := by
    intro x hx y hy hlt heq
    apply h
    apply dvd_trans _ (dvd_prod_of_mem _ hx)
    apply dvd_trans _ (dvd_prod_of_mem _ hy)
    simpa [hlt] using (Nat.modEq_iff_dvd' hlt.le).mp heq
  intro x hx y hy he
  rcases lt_trichotomy x y with hlt | eq | hlt
  · exact (aux x hx y hy hlt he).elim
  · exact eq
  · exact (aux y hy x hx hlt he.symm).elim

private def extra (s : ℕ) (D : Finset ℕ) := (Δ D).primeFactors.filter (s < ·)
private def extraProd (s : ℕ) (D : Finset ℕ) := ∏ p ∈ extra s D, p

private lemma extra_prime {p s : ℕ} {D : Finset ℕ} (h : p ∈ extra s D) : p.Prime :=
  (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1

private lemma extra_sq (s : ℕ) (D : Finset ℕ) : Squarefree (extraProd s D) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (extra_prime hp).squarefree
  apply Nat.coprime_iff_isRelPrime.mp
  exact (Nat.coprime_primes (extra_prime hp) (extra_prime hq)).mpr hpq

private lemma extra_factors (s : ℕ) (D : Finset ℕ) :
    (extraProd s D).primeFactors = extra s D := Nat.primeFactors_prod fun _ h => extra_prime h

private lemma extra_coprime (s : ℕ) (D : Finset ℕ) : (primorial s).Coprime (extraProd s D) := by
  apply Nat.coprime_of_dvd
  intro p hp hpd he
  have h : p ∈ (extraProd s D).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,he,(extra_sq _ _).ne_zero⟩
  rw [extra_factors] at h
  exact not_lt_of_ge (hp.dvd_primorial_iff.mp hpd) (mem_filter.mp h).2

private lemma extra_card {s H : ℕ} {D : Finset ℕ}
    (hs : 16^(D.card*D.card) ≤ s) (hH : 1 ≤ H) (hu : H ≤ 4^(s+1))
    (hD : ∀ x ∈ D, x ≤ H) : (extra s D).card ≤ s := by
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have he : extraProd s D ∣ Δ D :=
    dvd_trans (prod_dvd_prod_of_subset _ _ (fun x => x) (filter_subset _ _))
      (Nat.prod_primeFactors_dvd _)
  have hu' : H ≤ 16^s := calc
    H ≤ 4^(s+1) := hu
    _ ≤ 4^(2*s) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul];rfl
  have aux : (s+1)^(extra s D).card ≤ (s+1)^s := calc
    _ ≤ extraProd s D := pow_card_le_prod _ _ _ (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ Δ D := Nat.le_of_dvd (delta_pos _) he
    _ ≤ H^(D.card*D.card) := delta_le hH hD
    _ ≤ (16^s)^(D.card*D.card) := Nat.pow_le_pow_left hu' _
    _ = (16^(D.card*D.card))^s := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < s+1)).mp aux

private lemma extra_bound {s : ℕ} {D : Finset ℕ}
    (hs : 0 < s) (h : (extra s D).card ≤ s) : σ (extraProd s D) ≤ 3 := by
  have hs' : 0 < (s:ℝ) := by positivity
  rw [reciprocal_prod (extra_sq _ _),extra_factors]
  calc
    _ ≤ (Real.exp (s:ℝ)⁻¹)^(extra s D).card := by
      rw [← prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hps : s < p := (mem_filter.mp hp).2
      rw [add_comm]
      exact (add_le_add_left (by gcongr : (p:ℝ)⁻¹ ≤ (s:ℝ)⁻¹) _).trans
        (Real.add_one_le_exp _)
    _ ≤ (Real.exp (s:ℝ)⁻¹)^s := by gcongr; exact Real.one_le_exp (by positivity)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul,mul_inv_cancel₀ hs'.ne']
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

private lemma reciprocal_totient {m : ℕ} (hm : Squarefree m) :
    (m.totient:ℝ) * σ m ≤ m := by
  have hh := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv]
    at hh
  rw [hh,reciprocal_prod hm,mul_assoc,← prod_mul_distrib]
  exact mul_le_of_le_one_right (by positivity)
    (prod_le_one (fun p hp => by
      obtain ⟨h,_,_⟩ := Nat.mem_primeFactors.mp hp
      have he : (1:ℝ) ≤ p := by exact_mod_cast h.one_le
      exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ he)) (by positivity))
      (fun p _ => by nlinarith [sq_nonneg (p:ℝ)⁻¹]))

private lemma large_prime {s p : ℕ} {D : Finset ℕ}
    (hp : p.Prime) (hc : p.Coprime (primorial s * extraProd s D)) :
    s < p ∧ p.Coprime (primorial s) ∧ Set.InjOn (· % p) (D : Set ℕ) := by
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_right.mp hc
  have hsp : s < p :=
    lt_of_not_ge fun h => hp.coprime_iff_not_dvd.mp hl (hp.dvd_primorial_iff.mpr h)
  refine ⟨hsp,hl,delta_inj ?_⟩
  intro hd
  have he : p ∈ extra s D :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,(delta_pos D).ne'⟩,hsp⟩
  exact hp.coprime_iff_not_dvd.mp hr (dvd_prod_of_mem _ he)

private def params (P Y Q a : ℕ) (D : Finset ℕ) :=
  (range Y).filter fun z => ∀ x ∈ D, Q < P*z+a+x ∧ (P*z+a+x).Prime

/-- Sieve the anchor and all fixed offsets at once. -/
private lemma params_bound {s H Y J L : ℕ} {D : Finset ℕ} (a : ℕ)
    (hs : 16^(D.card*D.card) ≤ s) (hk : 2*D.card ≤ s)
    (hH : 1 ≤ H) (hu : H ≤ 4^(s+1)) (hD : ∀ x ∈ D, x ≤ H)
    (hL : 0 < L) (hY : (L^D.card)^4 ≤ Y)
    (hJ : (J:ℝ) ≤ 32*D.card*(harmonic L:ℝ)) :
    ((params (primorial s) Y (L^D.card) a D).card:ℝ) * (J:ℝ)^D.card ≤
      2 * Y * (192 * D.card * σ (primorial s))^D.card := by
  classical
  have hP := squarefree_primorial s
  have he := extra_sq s D
  have hc := extra_coprime s D
  have hm := Nat.squarefree_mul_iff.mpr ⟨hc,hP,he⟩
  let R : Pattern := {
    base := primorial s * extraProd s D
    pos := Nat.pos_of_ne_zero hm.ne_zero
    a := primorial s
    b := a
    offsets := D
    regular := by
      intro p hp hco
      obtain ⟨hl,hc',hi⟩ := large_prime hp hco
      exact ⟨hk.trans hl.le,hc',hi⟩ }
  let Q := L^D.card
  have hsub : params (primorial s) Y Q a D ⊆ rough R Q Y := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    refine ⟨hz,?_⟩
    intro p hp _ hpQ x hx hd
    obtain ⟨hl,hpr⟩ := hh x hx
    have hu' := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (not_lt_of_ge hpQ) (hu'.symm ▸ hl)
  have he' := extra_bound (lt_of_lt_of_le (by positivity) hs) (extra_card hs hH hu hD)
  have hm' : (harmonic L:ℝ)^D.card ≤ (2 * σ R.base)^D.card * mass R Q := by
    apply lifted_mass hm
    intro p hp hco
    exact lt_of_le_of_lt (by omega) (large_prime hp hco).1
  have hc' : σ R.base ≤ σ (primorial s) * 3 := by
    change σ (primorial s * extraProd s D) ≤ _
    rw [reciprocal_mul hP he hc]
    exact mul_le_mul_of_nonneg_left he' (σ_nonneg _)
  have h₁ := reciprocal_pos hP
  have h₂ : 0 < σ R.base := reciprocal_pos hm
  have h₃ : 0 ≤ mass R Q := le_trans zero_le_one (one_mass R Q (pow_pos hL _))
  have hmass : (J:ℝ)^D.card ≤ (192*D.card*σ (primorial s))^D.card * mass R Q := calc
    _ ≤ (32*D.card*(harmonic L:ℝ))^D.card := pow_le_pow_left₀ (by positivity) hJ _
    _ ≤ ((32:ℝ)*D.card)^D.card * ((2 * σ R.base)^D.card * mass R Q) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm' (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_pow]
      apply mul_le_mul_of_nonneg_right _ h₃
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ 32*D.card*(2*(σ (primorial s)*3)) := by gcongr
        _ = _ := by ring
  calc
    _ ≤ ((rough R Q Y).card:ℝ) * ((192 * D.card * σ (primorial s))^D.card * mass R Q) :=
      mul_le_mul (by exact_mod_cast card_le_card hsub) hmass (by positivity) (by positivity)
    _ = ((rough R Q Y).card:ℝ) * mass R Q * (192 * D.card * σ (primorial s))^D.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rough_bound R Q Y (pow_pos hL _) hY) (by positivity)

/-- For an anchor congruent to a+H, the possible shifted offsets below
H are those x for which a+x is coprime to the primorial. -/
private def slots (P H a : ℕ) := (range H).filter fun x => P.Coprime (a+x)

private lemma slots_count {P H : ℕ} (a : ℕ) (hP : Squarefree P) (hH : P ≤ H) :
    ((slots P H a).card:ℝ) * σ P ≤ 2 * H := by
  have hp := Nat.pos_of_ne_zero hP.ne_zero
  have hcard : (slots P H a).card ≤ (H/P+1)*P.totient := by
    rw [Nat.totient_eq_card_coprime,← card_range (H/P+1),← card_product]
    apply card_le_card_of_injOn (fun x => (x/P,(a+x)%P))
    · intro x hx
      obtain ⟨hl,hc⟩ := mem_filter.mp hx
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hl).le)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩⟩
      change P.Coprime ((a+x)%P)
      rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
      exact hc
    · intro x _ y _ he
      have hd : x/P = y/P := congrArg Prod.fst he
      have hm : x%P = y%P := Nat.ModEq.add_left_cancel' a (congrArg Prod.snd he)
      have := Nat.mod_add_div x P
      rw [hd,hm,Nat.mod_add_div] at this
      exact this.symm
  have ha : (H/P+1)*P ≤ 2*H := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self H P
    omega
  calc
    _ ≤ (((H/P+1)*P.totient:ℕ):ℝ) * σ P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (σ_nonneg _)
    _ ≤ (((H/P+1)*P:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (reciprocal_totient hP) (by positivity)
    _ ≤ _ := by exact_mod_cast ha

private def allParams (P H Y Q r : ℕ) :=
  (slots P P H).sigma fun a =>
    ((slots P H a).powersetCard r).sigma fun F =>
      params P Y Q a (insert H F)

private lemma slots_bound {P H : ℕ} (a r : ℕ) (hP : Squarefree P) (hH : P ≤ H) :
    (((slots P H a).powersetCard r).card:ℝ) * σ P ^ r ≤ (2 * (H:ℝ))^r / r.factorial := by
  rw [card_powersetCard]
  have hσ := reciprocal_pos hP
  calc
    _ ≤ (((slots P H a).card:ℝ)^r / r.factorial) * σ P ^ r :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,← mul_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (slots_count _ hP hH) _) (by positivity)

private lemma all_count {s H Y J L r : ℕ} (hs : 16^((r+1)*(r+1)) ≤ s)
    (hk : 2*(r+1) ≤ s) (hH : primorial s ≤ H) (hu : H ≤ 4^(s+1))
    (hL : 0 < L) (hY : (L^(r+1))^4 ≤ Y)
    (hJ : (J:ℝ) ≤ 32*((r+1:ℕ):ℝ)*(harmonic L:ℝ)) :
    ((allParams (primorial s) H Y (L^(r+1)) r).card:ℝ) * (J:ℝ)^(r+1) ≤
      (2 * Y * (192 * ((r+1:ℕ):ℝ))^(r+1)) * (2 * primorial s) *
        ((2 * (H:ℝ))^r / r.factorial) := by
  let P := primorial s
  let C := (2:ℝ) * Y * (192 * ((r+1:ℕ):ℝ))^(r+1)
  let u := (2 * (H:ℝ))^r / r.factorial
  have hP : Squarefree P := squarefree_primorial _
  have hC : 0 ≤ C := by unfold C;positivity
  have hσ := reciprocal_pos hP
  have hu' : 0 ≤ u := by unfold u;positivity
  have ha (a : ℕ) :
      ((((slots P H a).powersetCard r).sigma fun F =>
        params P Y (L^(r+1)) a (insert H F)).card:ℝ) * (J:ℝ)^(r+1) ≤
        C * σ P * u := by
    let B := (slots P H a).powersetCard r
    rw [card_sigma,Nat.cast_sum,sum_mul]
    calc
      _ ≤ ∑ _F ∈ B, C * σ P * σ P^r := by
        apply sum_le_sum
        intro F hF
        obtain ⟨hb,hc⟩ := mem_powersetCard.mp hF
        have hle : ∀ x ∈ F, x < H := fun _ hx => mem_range.mp (mem_filter.mp (hb hx)).1
        have hd : (insert H F).card = r+1 :=
          (card_insert_of_notMem (fun h => (lt_irrefl H) (hle H h))).trans (by rw [hc])
        have hd' : ∀ x ∈ insert H F, x ≤ H := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hf
          · exact le_rfl
          · exact (hle x hf).le
        have hw := params_bound (Y:=Y) (s:=s) (J:=J) a (by rw [hd];exact hs) (by rw [hd];exact hk)
          (le_trans (primorial_pos s) hH) hu hd' hL (by rw [hd];exact hY)
          (show (J:ℝ) ≤ 32 * (insert H F).card * (harmonic L:ℝ) by rw [hd];exact hJ)
        rw [hd] at hw
        apply hw.trans_eq
        unfold C P
        rw [mul_pow (192*((r+1:ℕ):ℝ)),pow_succ' (σ (primorial s))]
        ring
      _ = C * σ P * ((B.card:ℝ) * σ P^r) := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (slots_bound _ _ hP hH) (by positivity)
  rw [allParams,card_sigma,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _a ∈ slots P P H, C * σ P * u := sum_le_sum fun a _ => ha a
    _ = C * (((slots P P H).card:ℝ) * σ P) * u := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (slots_count _ hP le_rfl) hC) hu'

private noncomputable def anchor (i : ℕ) := Nat.nth Nat.Prime i

private noncomputable def offsets (H i : ℕ) :=
  (range H).filter fun x => (anchor i + x - H).Prime

/-- Encode a prior prime p by the shifted offset p+H−anchor. -/
private lemma prior_le {H i : ℕ} {u : ℝ} (hu : u ≤ H) :
    ((Icc 1 i).filter fun j =>
      (anchor i:ℝ) - (anchor (j-1):ℝ) ≤ u).card ≤ (offsets H i).card := by
  apply card_le_card_of_injOn (fun j => anchor (j-1)+H-anchor i)
  · intro j hj
    obtain ⟨hl,hd⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    have hm : anchor (j-1) < anchor i :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hh : anchor i ≤ anchor (j-1)+H := by
      exact_mod_cast (sub_le_iff_le_add'.mp (hd.trans hu))
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp only;omega),?_⟩
    rw [show anchor i + (anchor (j-1)+H-anchor i) - H = anchor (j-1) by omega]
    exact Nat.prime_nth_prime _
  · intro j hj l hl heq
    have aux (k : ℕ) (hk : k ∈ ((Icc 1 i).filter fun j =>
        (anchor i:ℝ) - (anchor (j-1):ℝ) ≤ u)) :
        1 ≤ k ∧ anchor i ≤ anchor (k-1)+H := by
      obtain ⟨hl,hd⟩ := mem_filter.mp hk
      exact ⟨(mem_Icc.mp hl).1,by exact_mod_cast sub_le_iff_le_add'.mp (hd.trans hu)⟩
    obtain ⟨hj1,hj2⟩ := aux j hj
    obtain ⟨hl1,hl2⟩ := aux l hl
    have he : anchor (j-1) = anchor (l-1) := by dsimp only at heq;omega
    have := Nat.nth_injective Nat.infinite_setOfPred_prime he
    omega

private lemma prime_slot {s z a x : ℕ} (h : (primorial s*z+a+x).Prime)
    (hl : s < primorial s*z+a+x) : (primorial s).Coprime (a+x) := by
  have hc := (h.coprime_iff_not_dvd.mpr (mt h.dvd_primorial_iff.mp (not_le_of_gt hl))).symm
  rw [add_assoc,add_comm (primorial s*z),Nat.coprime_add_mul_left_right] at hc
  exact hc

private noncomputable def late (n H Q s : ℕ) :=
  (Icc 1 n).filter fun i => H+Q+s < anchor i

private noncomputable def encoding (P H : ℕ) (w : Σ _:ℕ, Finset ℕ) :
    Σ _:ℕ, Σ _:Finset ℕ, ℕ :=
  ⟨(anchor w.1-H)%P,w.2,(anchor w.1-H)/P⟩

private lemma late_bound {n H Q s Y : ℕ} (r : ℕ)
    (hY : ∀ i ≤ n, anchor i < Y * primorial s) :
    ((late n H Q s).sigma fun i => (offsets H i).powersetCard r).card ≤
      (allParams (primorial s) H Y Q r).card := by
  let P := primorial s
  have hp := primorial_pos s
  apply card_le_card_of_injOn (encoding P H)
  · rintro ⟨i,F⟩ hi
    obtain ⟨ha,hb⟩ := mem_sigma.mp hi
    change i ∈ late n H Q s at ha
    change F ∈ (offsets H i).powersetCard r at hb
    obtain ⟨hl,hh⟩ := mem_filter.mp ha
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hb
    let d := anchor i-H
    let a := d%P
    let z := d/P
    have he : P*z+a = d := by unfold a z;rw [add_comm,Nat.mod_add_div]
    have hz : z < Y := (Nat.div_lt_iff_lt_mul hp).mpr
      (lt_of_le_of_lt (Nat.sub_le _ _) (hY _ (mem_Icc.mp hl).2))
    have ht (x : ℕ) (hx : x ∈ insert H F) : (P*z+a+x).Prime := by
      rw [he]
      rcases mem_insert.mp hx with rfl | hf
      · rw [show d+x = anchor i by unfold d;omega]
        exact Nat.prime_nth_prime _
      · rw [show d+x = anchor i+x-H by unfold d;omega]
        exact (mem_filter.mp (hsub hf)).2
    have hx (x : ℕ) (hf : x ∈ insert H F) : P.Coprime (a+x) :=
      prime_slot (ht x hf) (by rw [he]; unfold d;omega)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt d hp),?_⟩,mem_sigma.mpr ⟨?_,?_⟩⟩
    · change P.Coprime (H+a)
      rw [add_comm]
      exact hx _ (mem_insert_self _ _)
    · apply mem_powersetCard.mpr
      refine ⟨?_,hc⟩
      intro x hf
      exact mem_filter.mpr ⟨(mem_filter.mp (hsub hf)).1,hx x (mem_insert_of_mem hf)⟩
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr hz,?_⟩
      change ∀ x ∈ insert H F, Q < P*z+a+x ∧ (P*z+a+x).Prime
      exact fun x hf => ⟨by rw [he];unfold d;omega,ht x hf⟩
  · rintro ⟨i,F⟩ hi ⟨j,G⟩ hj heq
    have hi' : i ∈ late n H Q s := (mem_sigma.mp hi).1
    have hj' : j ∈ late n H Q s := (mem_sigma.mp hj).1
    have hl := (mem_filter.mp hi').2
    have hr := (mem_filter.mp hj').2
    simp [encoding] at heq
    obtain ⟨hm,hF,hd⟩ := heq
    have he := Nat.mod_add_div (anchor i-H) P
    rw [hm,hd,Nat.mod_add_div] at he
    have hij : i = j := Nat.nth_injective Nat.infinite_setOfPred_prime
      (show anchor i = anchor j by omega)
    rw [hij,hF]

private lemma total_bound {n H Q s Y : ℕ} (r : ℕ)
    (hY : ∀ i ≤ n, anchor i < Y * primorial s) :
    (∑ i ∈ Icc 1 n, (offsets H i).card.choose r) ≤
      (H+Q+s)*H^r + (allParams (primorial s) H Y Q r).card := by
  let A := (Icc 1 n).filter fun i => ¬ H+Q+s < anchor i
  have ha : A.card ≤ H+Q+s := by
    have hu : A ⊆ Icc 1 (H+Q+s) := by
      intro i hi
      obtain ⟨hl,hh⟩ := mem_filter.mp hi
      have ht : i ≤ anchor i := Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
      exact mem_Icc.mpr ⟨(mem_Icc.mp hl).1,ht.trans (not_lt.mp hh)⟩
    simpa using card_le_card hu
  have he : (∑ i ∈ A, (offsets H i).card.choose r) ≤ (H+Q+s)*H^r := calc
    _ ≤ ∑ _i ∈ A, H^r := by
      apply sum_le_sum
      intro i _
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left
        (le_trans (card_le_card (filter_subset _ _)) (card_range _).le) r)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ha
  have hb := late_bound (Q:=Q) (H:=H) r hY
  rw [card_sigma] at hb
  simp only [card_powersetCard] at hb
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (fun i => H+Q+s < anchor i),add_comm]
  exact Nat.add_le_add he hb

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

private lemma poly_bound {T : ℕ} (hT : 1 ≤ T) (r : ℕ) :
    ∀ᶠ j : ℕ in atTop, 3 * (T*(j+1))^r ≤ 2^(j/2) := by
  let c := (3:ℝ) * ((T:ℝ)*4)^r
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/c by positivity)))
  filter_upwards [eventually_ge_atTop (2*J+2)] with j hj
  let l := j/2
  have hh : J ≤ l := by unfold l;omega
  have hp : (l:ℝ)^r / 2^l < 1/c := hJ l hh
  have hl := (div_lt_div_iff₀ (by positivity) hc).mp hp
  rw [mul_comm _ c,one_mul] at hl
  have hj' : (j:ℝ)+1 ≤ 4*l := by exact_mod_cast (show j+1 ≤ 4*l by unfold l;omega)
  have he : (3:ℝ) * ((T:ℝ)*(j+1))^r ≤ 2^l := calc
    _ ≤ 3 * ((T:ℝ)*(4*l))^r := by gcongr
    _ = c * (l:ℝ)^r := by unfold c; rw [← mul_assoc (T:ℝ),mul_pow,mul_assoc]
    _ ≤ _ := hl.le
  exact_mod_cast he

private lemma harmonic_scale {k j : ℕ} (hk : 0 < k) (hj : 8*k ≤ j) :
    ((j+1:ℕ):ℝ) ≤ 32*k*(harmonic (2^(j/(8*k))):ℝ) := by
  let d := j/(8*k)
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have hlt : j < (d+1)*(8*k) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have he : ((j+1:ℕ):ℝ) ≤ 16*k*(d:ℝ) := by
    exact_mod_cast (show j+1 ≤ 16*k*d by nlinarith)
  let L : ℕ := 2^d
  have hl : (d:ℝ) * Real.log 2 ≤ (harmonic L:ℝ) := by
    calc
      _ = Real.log (L:ℝ) := by unfold L; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      _ ≤ Real.log (↑(L+1:ℕ):ℝ) := Real.log_le_log (by unfold L; positivity)
        (by exact_mod_cast Nat.le_succ L)
      _ ≤ _ := log_add_one_le_harmonic L
  have hu : (d:ℝ) ≤ 2 * (harmonic L:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) d)]
  exact he.trans ((mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (16:ℝ)*k)).trans_eq (by unfold L d;ring))

private lemma factorial_scale (r : ℕ) :
    (192 * ((r+1:ℕ):ℝ))^(r+1) / r.factorial ≤ (576:ℝ) * 1152^r := by
  let k := r+1
  have he : (k:ℝ)^r / r.factorial ≤ 3^k := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) r).trans ?_
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hk : (k:ℝ) ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  calc
    _ = (192:ℝ)^k * (k:ℝ) * ((k:ℝ)^r / r.factorial) := by
      conv_lhs => rw [mul_pow,pow_succ ((r+1:ℕ):ℝ)]
      unfold k
      ring
    _ ≤ (192:ℝ)^k * 2^r * 3^k := by gcongr
    _ = _ := by
      unfold k
      rw [mul_right_comm,← mul_pow,pow_succ',mul_assoc,← mul_pow]
      norm_num

private lemma scaled_sum {n Y P J T Z r : ℕ}
    (hJ : 0 < J) (hy : Y*P ≤ 33*J*n)
    (hz : (Z:ℝ) * (J:ℝ)^(r+1) ≤
      (2 * Y * (192 * ((r+1:ℕ):ℝ))^(r+1)) * (2 * P) *
        ((2 * ((T*J:ℕ):ℝ))^r / r.factorial)) :
    (Z:ℝ) ≤ 76032 * (2304*(T:ℝ))^r * n := by
  have hy' : (Y:ℝ)*P ≤ 33*J*n := by exact_mod_cast hy
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (J:ℝ)^(r+1))
  refine hz.trans ?_
  calc
    _ = 4 * ((Y:ℝ)*P) * ((192 * ((r+1:ℕ):ℝ))^(r+1) / r.factorial) *
        (2*T:ℝ)^r * (J:ℝ)^r := by
      rw [Nat.cast_mul,← mul_assoc (2:ℝ) (T:ℝ),mul_pow (2*T:ℝ)]
      ring
    _ ≤ 4 * (33*J*n) * (576 * 1152^r) * (2*T:ℝ)^r * (J:ℝ)^r := by
      gcongr
      exact factorial_scale r
    _ = _ := by
      rw [pow_succ (J:ℝ),mul_pow (2304:ℝ),mul_pow (2:ℝ),show (2304:ℝ)=1152*2 by norm_num,
        mul_pow (1152:ℝ)]
      ring

private lemma param_scale {n j H P : ℕ} (hj : 24 ≤ j)
    (hn : 2^j ≤ n) (hn' : n < 2^(j+1))
    (hP : 0 < P) (hPH : P ≤ H) (hH : H ≤ 2^(j/2)) :
    ∃ Y : ℕ, 2^(j/2) ≤ Y ∧ Y*P ≤ 33*(j+1)*n ∧ ∀ i ≤ n, anchor i < Y * P := by
  let X := 32*(j+1)*2^j
  let W := 2^(j/2)
  have hw : 0 < W := by unfold W;positivity
  have hw' : W * P ≤ 2^j := calc
    _ ≤ W * W := Nat.mul_le_mul_left _ (hPH.trans hH)
    _ ≤ _ := by unfold W;rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨X/P+W,Nat.le_add_left _ _,?_,?_⟩
  · rw [add_mul]
    have hx : X/P*P ≤ 32*(j+1)*n :=
      (Nat.div_mul_le_self X P).trans (Nat.mul_le_mul_left _ hn)
    nlinarith
  · intro i hi
    have hu : anchor i ≤ X := by
      simpa only [Nat.add_sub_cancel,X,anchor] using nth_bound (n:=i+1) hj (by omega)
    rw [← Nat.div_lt_iff_lt_mul hP]
    exact lt_of_le_of_lt (Nat.div_le_div_right hu) (by omega)

private lemma level_scale (j k : ℕ) :
    ((2^(j/(8*k)):ℕ)^k)^4 ≤ 2^(j/2) := by
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  exact le_trans (by apply le_of_eq;ring) (Nat.div_mul_le_self j (8*k))

private lemma early_scale {H Q s j r : ℕ} (hH : H ≤ 2^(j/2)) (hs : s ≤ H)
    (hQ : Q^4 ≤ 2^(j/2)) (hh : 3*H^r ≤ 2^(j/2)) :
    (H+Q+s)*H^r ≤ 2^j := by
  have hq : Q ≤ 2^(j/2) := le_trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) Q) hQ
  calc
    _ ≤ (2^(j/2)*3)*H^r := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^(j/2)*2^(j/2) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma combine {T n r : ℕ} (hT : 1 ≤ T) (hr : 0 < r) :
    (n:ℝ) + 76032 * (2304*(T:ℝ))^r * n ≤ (76033*(2304*(T:ℝ)))^r*n := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ha : (1:ℝ) ≤ (2304*(T:ℝ))^r := one_le_pow₀ (by linarith)
  have hc : (76033:ℝ) ≤ 76033^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 76033) (show 1 ≤ r from hr)
  calc
    _ ≤ 76033 * (2304*(T:ℝ))^r * n := by
      linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
    _ ≤ _ := by rw [mul_pow (76033:ℝ)];gcongr

private lemma moment {n j T r : ℕ} (hT : 1 ≤ T) (hr : 0 < r)
    (hj : 24 ≤ j) (hn : 2^j ≤ n) (hn' : n < 2^(j+1))
    (hk : 8*(r+1) ≤ j) (hH : T*(j+1) ≤ 2^(j/2))
    (hH' : 3*(T*(j+1))^r ≤ 2^(j/2))
    (hs : max (16^((r+1)*(r+1))) (2*(r+1)) ≤ Nat.log 4 (T*(j+1))) :
    (∑ i ∈ Icc 1 n, ((offsets (T*(j+1)) i).card.choose r:ℝ)) ≤
      (76033*(2304*(T:ℝ)))^r*n := by
  let H := T*(j+1)
  let s := Nat.log 4 H
  let P := primorial s
  let L : ℕ := 2^(j/(8*(r+1)))
  let Q := L^(r+1)
  have hpos : 0 < H := by unfold H; positivity
  have hP : P ≤ H := (primorial_le_four_pow _).trans (Nat.pow_log_le_self _ hpos.ne')
  obtain ⟨Y,hY,hy,hy'⟩ := param_scale hj hn hn' (primorial_pos s) hP hH
  have hQ : Q^4 ≤ 2^(j/2) := level_scale _ _
  have hb : (H+Q+s)*H^r ≤ n := (early_scale hH (Nat.log_le_self _ _) hQ hH').trans hn
  have hz := all_count (max_le_iff.mp hs).1 (max_le_iff.mp hs).2 hP
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) H).le
    (by unfold L; positivity : 0 < L) (hQ.trans hY) (harmonic_scale (by omega) hk)
  rw [← Nat.cast_sum]
  calc
    _ ≤ (((H+Q+s)*H^r + (allParams P H Y Q r).card:ℕ):ℝ) := by
      exact_mod_cast total_bound (Q:=Q) (H:=H) r hy'
    _ ≤ (n:ℝ) + 76032 * (2304*(T:ℝ))^r * n := by
      rw [Nat.cast_add]
      exact add_le_add (by exact_mod_cast hb) (scaled_sum (by omega) hy hz)
    _ ≤ _ := combine hT hr

private lemma window {t : ℝ} {T j n : ℕ} (ht : 0 ≤ t) (hT : 64*t ≤ T)
    (hj : 24 ≤ j) (hn : 2^j ≤ n) (hn' : n < 2^(j+1)) :
    2 * (t * ((anchor (n-1):ℝ) / n)) ≤ ((T*(j+1):ℕ):ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hn
  have hu : (anchor (n-1):ℝ) ≤ 32*((j:ℝ)+1)*n := by
    exact_mod_cast (nth_bound hj hn'.le).trans (Nat.mul_le_mul_left _ hn)
  have hdiv := (div_le_iff₀ hp).mpr hu
  calc
    _ ≤ 2 * (t * (32*((j:ℝ)+1))) := by gcongr
    _ = 64*t*((j:ℝ)+1) := by ring
    _ ≤ _ := by push_cast;gcongr

theorem binomial_bound :
    let p (i : ℕ) := (Nat.nth Nat.Prime (i-1) : ℝ)
    ∀ t : ℝ, 0 ≤ t →
      let L (n i : ℕ) := ((Icc 1 i).filter fun j =>
        p (i+1) - p j ≤ 2 * (t * (p n / n))).card
      ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Icc 1 n, ((L n i).choose r : ℝ)) ≤ A^r*n := by
  intro p t ht L
  obtain ⟨T,hT⟩ := exists_nat_gt (64*t+1)
  have ht' : (1:ℝ) ≤ T := by linarith
  have ht'' : 64*t ≤ T := by linarith
  have hT' : 1 ≤ T := by exact_mod_cast ht'
  refine ⟨76033*(2304*(T:ℝ)),by linarith,?_⟩
  intro r
  by_cases hr : r = 0
  · subst r
    filter_upwards with n
    simp
  let B := max (16^((r+1)*(r+1))) (2*(r+1))
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((poly_bound hT' 1).and (poly_bound hT' r))
  filter_upwards [eventually_ge_atTop (2^(J+24+8*(r+1)+4^B))] with n hn
  let j := Nat.log 2 n
  have hj : J+24+8*(r+1)+4^B ≤ j := Nat.le_log_of_pow_le (by decide) hn
  have hg := Nat.zero_le (4^B)
  have hn0 := lt_of_lt_of_le (by positivity) hn
  have hn1 : 2^j ≤ n := Nat.pow_log_le_self _ hn0.ne'
  have hn2 : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hs : B ≤ Nat.log 4 (T*(j+1)) :=
    Nat.le_log_of_pow_le (by decide)
      ((by omega : 4^B ≤ j+1).trans (Nat.le_mul_of_pos_left _ hT'))
  obtain ⟨h1,h2⟩ := hJ j (by omega)
  rw [pow_one] at h1
  have hu := window ht ht'' (by omega : 24 ≤ j) hn1 hn2
  refine le_trans ?_ (moment hT' (Nat.pos_of_ne_zero hr) (by omega) hn1 hn2
    (by omega) (by omega) h2 hs)
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply Nat.choose_le_choose
  unfold L p
  simp only [Nat.add_sub_cancel]
  exact prior_le hu


end AnchorSieve

theorem OMA.solution : OMA.R_oeis_a036263_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a036263_R1_H1_R1.H2
  simpa only [OMA.S_oeis_a036263.prime, Int.cast_natCast] using AnchorSieve.binomial_bound
