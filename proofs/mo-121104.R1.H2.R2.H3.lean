import OMAReductions.R_mo_121104_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open Classical
open Filter Topology Finset NumberField Polynomial
open Ideal (absNorm)

private def wt (n : ℕ) : ℝ := 1 / (n : ℝ)

private lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

private lemma wt_mul (m n : ℕ) : wt (m*n) = wt m * wt n := by
  simp [wt, mul_inv_rev, mul_comm]

private lemma wt_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : wt n ≤ wt m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast h)

private lemma wt_half {n : ℕ} (h : 1 < n) : wt n ≤ 1/2 :=
  calc
    wt n ≤ wt 2 := wt_anti (by decide) h
    _ = _ := by norm_num [wt]

private def har (n : ℕ) := ∑ i ∈ Icc 1 n, wt i

private lemma har_large (B : ℝ) : ∃ n, B < har n := by
  obtain ⟨n,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop B)).exists
  refine ⟨n, ?_⟩
  have e : har n = ∑ i ∈ range n, (1 / ((i : ℝ) + 1)) := by
    clear hn
    induction n with
    | zero => simp [har]
    | succ n ih =>
      unfold har at *
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_range_succ, ih]
      simp [wt]
  rwa [e]

-- A divisor-closed finite set loses at most a reciprocal norm fraction.
private lemma sieve {A : Type*} [CommMonoidWithZero A] [IsCancelMulZero A]
    (v : A → ℕ) (hv : ∀ a b, v (a*b) = v a * v b)
    (s : Finset A) (closed : ∀ a b, a*b ∈ s → b ∈ s)
    (t : Finset A) (ht : ∀ p ∈ t, 1 < v p ∧ p ≠ 0) :
    (∏ p ∈ t, (1 - wt (v p))) * (∑ a ∈ s, wt (v a)) ≤
      ∑ a ∈ s.filter (fun a => ∀ p ∈ t, ¬ p ∣ a), wt (v a) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    obtain ⟨hp,hp0⟩ := ht p (mem_insert_self _ _)
    specialize ih (fun q hq => ht q (mem_insert_of_mem hq))
    let u := s.filter (fun a => ∀ q ∈ t, ¬ q ∣ a)
    have sub : u.filter (fun a => p ∣ a) ⊆ u.image (fun b => p*b) := by
      intro a ha
      obtain ⟨ha,b,rfl⟩ := mem_filter.mp ha
      obtain ⟨hs,hh⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨closed p b hs, fun q hq hd =>
        hh q hq (dvd_mul_of_dvd_right hd p)⟩, rfl⟩
    have bd : (∑ a ∈ u.filter (fun a => p ∣ a), wt (v a)) ≤
        wt (v p) * ∑ a ∈ u, wt (v a) := by
      refine (sum_le_sum_of_subset_of_nonneg (f := fun a => wt (v a)) sub
        (fun _ _ _ => wt_nonneg _)).trans_eq ?_
      rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp0 h), mul_sum]
      exact sum_congr rfl fun b _ => by rw [hv, wt_mul]
    have eq : s.filter (fun a => ∀ q ∈ insert p t, ¬ q ∣ a) =
        u.filter (fun a => ¬ p ∣ a) := by
      ext a
      simp [u, and_left_comm, and_comm]
    rw [eq, prod_insert hpt, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by linarith [wt_half hp])).trans ?_
    change (1 - wt (v p)) * (∑ a ∈ u, wt (v a)) ≤ _
    linarith [sum_filter_add_sum_filter_not u (fun a => p ∣ a) (fun a => wt (v a))]

private abbrev Idl (K : Type) [Field K] [NumberField K] := Ideal (𝓞 K)

variable (K : Type) [Field K] [NumberField K]

private def ballI (n : ℕ) : Finset (Idl K) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.erase 0

private lemma in_ball (n : ℕ) (I : Idl K) :
    I ∈ ballI K n ↔ 0 < absNorm I ∧ absNorm I ≤ n := by
  simp [ballI, Nat.pos_iff_ne_zero, Ideal.absNorm_eq_zero_iff]

private def mass (n : ℕ) := ∑ I ∈ ballI K n, wt (absNorm I)


private lemma count_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
       c * n ≤ ((ballI K n).card : ℝ) ∧ ((ballI K n).card : ℝ) ≤ C * n := by
  let r := dedekindZeta_residue K
  have hr : 0 < r := dedekindZeta_residue_pos K
  have lim : Tendsto (fun n : ℕ => ((ballI K n).card : ℝ) / n) atTop (𝓝 r) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le]
    have h := Ideal.card_norm_le_eq_card_norm_le_add_one (S := 𝓞 K) n
    have hcard : Nat.card {I : Idl K // absNorm I ≤ n} =
        (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.card :=
      Nat.card_eq_card_finite_toFinset (Ideal.finite_setOfPred_absNorm_le n)
    rw [hcard] at h
    have hz : (0 : Idl K) ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset := by
      simp
    rw [ballI, card_erase_of_mem hz, h, Nat.add_sub_cancel]
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((lim.eventually
    (Ioo_mem_nhds (show r / 2 < r by linarith) (show r < r + 1 by linarith))).and
      (eventually_ge_atTop 1))
  refine ⟨min (r/2) (1 / ((N : ℝ)+1)), max (r+1) ((ballI K N).card : ℝ),
    by positivity, by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨⟨hl,hu⟩,h1⟩ := hN n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr h1
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans
      ((lt_div_iff₀ hp).mp hl).le, ((div_lt_iff₀ hp).mp hu).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)⟩
  by_cases hn0 : n = 0
  · subst n
    have e : ballI K 0 = ∅ := by
      ext I
      simp only [in_ball, notMem_empty, iff_false]
      omega
    simp [e]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hcard : (1 : ℝ) ≤ (ballI K n).card := by
    have h : 1 ∈ ballI K n := (in_ball K n 1).mpr (by simp [Nat.one_le_iff_ne_zero, hn0])
    exact_mod_cast (show 1 ≤ (ballI K n).card from card_pos.mpr ⟨1,h⟩)
  have sub : ballI K n ⊆ ballI K N := by
    intro I h
    rw [in_ball] at h ⊢
    omega
  constructor
  · refine le_trans ?_ hcard
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    have : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    linarith
  · exact (Nat.cast_le.mpr (card_le_card sub)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) h1))

-- Partial summation with the endpoint term kept on the left.
private lemma mass_step (n : ℕ) :
    mass K (n+1) - ((ballI K (n+1)).card : ℝ) * wt (n+1) =
    mass K n - ((ballI K n).card : ℝ) * wt (n+1) := by
  have sub : ballI K n ⊆ ballI K (n+1) := by
    intro I h
    rw [in_ball] at h ⊢
    omega
  unfold mass
  simp only [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (sum_subset sub (fun I hi hj => by
    rw [in_ball] at hi hj
    rw [show absNorm I = n+1 by omega, sub_self])).symm

private lemma mass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c * har n ≤ mass K n ∧ mass K n ≤ C * har n := by
  obtain ⟨c,C,hc,hC,h⟩ := count_bounds K
  refine ⟨c,C,hc,hC, fun n => ?_⟩
  have aux : c * har n + (((ballI K n).card : ℝ) - c*n) * wt (n+1) ≤ mass K n ∧
      mass K n ≤ C * har n + (((ballI K n).card : ℝ) - C*n) * wt (n+1) := by
    induction n with
    | zero =>
      have e : ballI K 0 = ∅ := by
        ext I
        simp only [in_ball, notMem_empty, iff_false]
        omega
      simp [mass, har, e]
    | succ n ih =>
      have he : har (n+1) = har n + wt (n+1) := by
        unfold har
        rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      have hd := sub_nonneg.mpr (wt_anti (Nat.succ_pos n) (Nat.le_succ (n+1)))
      have lo := mul_nonneg (sub_nonneg.mpr (h (n+1)).1) hd
      have up := mul_nonneg (sub_nonneg.mpr (h (n+1)).2) hd
      rw [he]
      simp only [Nat.cast_add, Nat.cast_one] at lo up ⊢
      constructor
      · linarith only [ih.1, mass_step K n, lo]
      · linarith only [ih.2, mass_step K n, up]
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h n).1)
    (wt_nonneg _))).trans aux.1, aux.2.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h n).2) (wt_nonneg _)))⟩


private def Many (P : ℕ → Prop) : Prop :=
  ∀ B : ℝ, ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ P p) ∧ B < ∑ p ∈ s, wt p

private lemma large_prime_mass (B : ℝ) :
    ∃ s : Finset (Idl K), (∀ I ∈ s, Prime I) ∧ B < ∑ I ∈ s, wt (absNorm I) := by
  obtain ⟨c,_,hc,_,h⟩ := mass_bounds K
  obtain ⟨n,hn⟩ := har_large (1 / (Real.exp (-2 * B) * c))
  let s := (ballI K n).filter Prime
  have hs : ∀ I ∈ s, Prime I := fun _ hi => (mem_filter.mp hi).2
  have hnrm : ∀ I ∈ s, 1 < absNorm I ∧ I ≠ 0 := by
    intro I hi
    have hp := hs I hi
    have h0 := ((in_ball K n I).mp (mem_filter.mp hi).1).1
    have h1 : absNorm I ≠ 1 := fun e =>
      hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp e))
    exact ⟨by omega,hp.ne_zero⟩
  have closed : ∀ a b : Idl K, a*b ∈ ballI K n → b ∈ ballI K n := by
    intro a b hab
    rw [in_ball, map_mul] at hab
    exact (in_ball K n b).mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul hab.1.ne'),
      (Nat.le_of_dvd hab.1 (dvd_mul_left _ _)).trans hab.2⟩
  have hsub : (ballI K n).filter (fun a => ∀ p ∈ s, ¬ p ∣ a) ⊆ {1} := by
    intro I hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    by_cases hu : IsUnit I
    · exact mem_singleton.mpr (isUnit_iff_eq_one.mp hu)
    have h0 : I ≠ 0 := (mem_erase.mp hi).1
    obtain ⟨P,hP,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    exfalso
    apply ha P _ hdiv
    refine mem_filter.mpr ⟨?_, hP.prime⟩
    have hI := (in_ball K n I).mp hi
    have hd := map_dvd absNorm hdiv
    exact (in_ball K n P).mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hI.1.ne' hd),
      (Nat.le_of_dvd hI.1 hd).trans hI.2⟩
  have hbound : (∏ I ∈ s, (1 - wt (absNorm I))) * mass K n ≤ 1 := by
    refine (sieve absNorm (map_mul absNorm) _ closed s hnrm).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (f := fun I : Idl K => wt (absNorm I)) hsub
      (fun _ _ _ => wt_nonneg _)).trans_eq ?_
    simp [wt]
  refine ⟨s,hs,?_⟩
  by_contra! hle
  have lower : Real.exp (-2 * B) ≤ ∏ I ∈ s, (1 - wt (absNorm I)) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (by norm_num : (-2 : ℝ) ≤ 0))).trans ?_
    rw [mul_sum, Real.exp_sum]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun I hi => ?_
    have ht := wt_half (hnrm I hi).1
    have ht0 := wt_nonneg (absNorm I)
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * wt (absNorm I)))
      (show 0 ≤ 1 - wt (absNorm I) by linarith)]
  have hm : 0 ≤ mass K n := sum_nonneg fun _ _ => wt_nonneg _
  have hh := (div_lt_iff₀ (by positivity : 0 < Real.exp (-2 * B) * c)).mp hn
  linarith only [hh, mul_le_mul_of_nonneg_left (h n).1 (Real.exp_pos (-2 * B)).le,
    mul_le_mul_of_nonneg_right lower hm, hbound]

private def belowI (I : Idl K) := absNorm (Ideal.under ℤ I)

private lemma below_prime (I : Idl K) (h : Prime I) : (belowI K I).Prime := by
  let : I.IsPrime := Ideal.isPrime_of_prime h
  let : NeZero I := ⟨h.ne_zero⟩
  exact Nat.absNorm_under_prime I

private lemma norm_power (I : Idl K) (h : Prime I) :
    ∃ e : ℕ, 0 < e ∧ absNorm I = belowI K I ^ e := by
  let : I.IsPrime := Ideal.isPrime_of_prime h
  let : I.IsMaximal := (Ideal.isPrime_of_prime h).isMaximal h.ne_zero
  obtain ⟨p,e,he,hm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hd : belowI K I ∣ p := by
    rw [← Int.natCast_dvd_natCast]
    exact Int.cast_mem_ideal_iff.mp (by simpa using hm : ((p : ℤ) : 𝓞 K) ∈ I)
  exact ⟨e,he,by rwa [(Nat.prime_dvd_prime_iff_eq (below_prime K I h) hp).mp hd]⟩

private lemma fiber_bound (s : Finset (Idl K)) (hs : ∀ I ∈ s, Prime I)
    (p : ℕ) (hp : p.Prime) :
    (s.filter (fun I => belowI K I = p)).card ≤ Module.finrank ℚ K := by
  let : Fact p.Prime := ⟨hp⟩
  let p0 : Ideal ℤ := Ideal.span {(p : ℤ)}
  let : p0.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have h0 : p0 ≠ ⊥ := by simp [p0, hp.ne_zero]
  have hbound : (IsDedekindDomain.primesOverFinset p0 (𝓞 K)).card ≤
      Module.finrank ℚ K := by
    have hcard_eq : Fintype.card (p0.primesOver (𝓞 K)) =
        (IsDedekindDomain.primesOverFinset p0 (𝓞 K)).card := by
      rw [Set.fintypeCard_eq_ncard, Set.ncard_eq_toFinset_card']
      congr 1
      ext P
      simp [← IsDedekindDomain.coe_primesOverFinset h0]
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (p := p0) (S := 𝓞 K)
    have hle : Fintype.card (p0.primesOver (𝓞 K)) ≤
        ∑ q : p0.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun q _ => ?_
      exact Nat.succ_le_of_lt (Nat.mul_pos (q.1.ramificationIdx_pos ℤ)
        (q.1.inertiaDeg_pos ℤ))
    calc (IsDedekindDomain.primesOverFinset p0 (𝓞 K)).card
        = Fintype.card (p0.primesOver (𝓞 K)) := hcard_eq.symm
      _ ≤ ∑ q : p0.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := hle
      _ = Module.finrank ℤ (𝓞 K) := hsum
      _ = Module.finrank ℚ K := RingOfIntegers.rank K
  refine le_trans (card_le_card ?_) hbound
  intro I hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine (IsDedekindDomain.mem_primesOverFinset_iff h0 _).mpr ⟨Ideal.isPrime_of_prime (hs I hi),?_⟩
  change Ideal.LiesOver I (Ideal.span {(p : ℤ)})
  rw [show (p : ℤ) = (belowI K I : ℤ) by exact_mod_cast he.symm]
  exact Int.liesOver_span_absNorm I

-- Prime ideals of higher residue degree give a bounded square-summable error.
private lemma many_degree_one (A : ℕ) :
    Many (fun p => A < p ∧ ∃ I : Idl K, absNorm I = p) := by
  intro B
  let D : ℝ := Module.finrank ℚ K
  let E : ℝ := ∑' n : ℕ, wt (n^2)
  have summ : Summable (fun n : ℕ => wt (n^2)) := by
    simp [wt]
  obtain ⟨s,hs,hl⟩ := large_prime_mass K (D * (E + ((A : ℝ)+1) + B))
  let t := s.image (belowI K)
  have ht : ∀ p ∈ t, p.Prime := by
    intro p hp
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hp
    exact below_prime K I (hs I hI)
  let good := fun p => A < p ∧ ∃ I : Idl K, absNorm I = p
  refine ⟨t.filter good, fun p hp => ⟨ht _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,?_⟩
  by_contra! hB
  let f := fun p : ℕ => wt (p^2) + (if p ≤ A then (1 : ℝ) else 0) +
    (if good p then wt p else 0)
  have major : ∀ I ∈ s, wt (absNorm I) ≤ f (belowI K I) := by
    intro I hi
    let p := belowI K I
    obtain ⟨e,he,hpow⟩ := norm_power K I (hs I hi)
    have hp : p.Prime := below_prime K I (hs I hi)
    change wt (absNorm I) ≤ wt (p^2) + (if p ≤ A then 1 else 0) + (if good p then wt p else 0)
    by_cases h1 : e = 1
    · have hI : absNorm I = p := by simpa [h1] using hpow
      rw [hI]
      by_cases hpa : p ≤ A
      · rw [if_pos hpa, if_neg (show ¬ good p from fun hg => (not_lt.mpr hpa) hg.1)]
        linarith [wt_half hp.one_lt, wt_nonneg (p^2)]
      · rw [if_neg hpa, if_pos (show good p from ⟨lt_of_not_ge hpa,I,hI⟩)]
        linarith [wt_nonneg (p^2)]
    · have hb := wt_anti (pow_pos hp.pos 2)
        (show p^2 ≤ absNorm I by rw [hpow]; exact Nat.pow_le_pow_right hp.pos (by omega))
      split_ifs <;> linarith [wt_nonneg p]
  have hsum : ∑ p ∈ t, f p ≤ E + ((A : ℝ)+1) + B := by
    unfold f
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    refine add_le_add (add_le_add (summ.sum_le_tsum t (fun _ _ => wt_nonneg _)) ?_) hB
    have sub : t.filter (fun p => p ≤ A) ⊆ range (A+1) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    simpa using (sum_le_sum_of_subset_of_nonneg (f := fun _ => (1 : ℝ)) sub
      (fun _ _ _ => zero_le_one))
  apply (not_le.mpr hl)
  refine (sum_le_sum major).trans ?_
  rw [← sum_fiberwise_of_maps_to' (show ∀ I ∈ s, belowI K I ∈ t from
    fun _ hi => mem_image_of_mem _ hi) f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (show 0 ≤ D by unfold D; positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber_bound K s hs p (ht p hp)))
    (by unfold f; split_ifs <;> linarith [wt_nonneg p, wt_nonneg (p^2)])


private def DoubleNorm (p : ℕ) :=
  ∃ I J : Idl K, absNorm I = p ∧ absNorm J = p ∧ I ≠ J

private def Missing (p : ℕ) := ¬ ∃ I : Idl K, absNorm I = p

private lemma prime_of_norm {p : ℕ} (hp : p.Prime) (I : Idl K) (h : absNorm I = p) :
    Prime I :=
  (Ideal.irreducible_of_irreducible_absNorm (I := I)
    (by rw [h]; exact (Nat.prime_iff.mp hp).irreducible)).prime

private lemma lift_avoiding (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ DoubleNorm K p)
    (Q : ℕ → Idl K) (hq : ∀ p ∈ s, absNorm (Q p) = p)
    (a : ℕ) (ha : 0 < a) (haveNorm : ∀ p : ℕ, p.Prime → p ∣ a → ¬ Missing K p) :
    ∃ I : Idl K, absNorm I = a ∧ ∀ p ∈ s, ¬ Q p ∣ I := by
  induction a using induction_on_primes with
  | zero => omega
  | one =>
    refine ⟨1,map_one _,fun p hp => ?_⟩
    exact fun hd => (prime_of_norm K (hs p hp).1 _ (hq p hp)).not_isUnit (isUnit_of_dvd_one hd)
  | prime_mul p a hp ih =>
    obtain ⟨I,hI,hi⟩ := ih (Nat.pos_of_ne_zero (right_ne_zero_of_mul ha.ne'))
      (fun q hq' hd => haveNorm q hq' (dvd_mul_of_dvd_right hd p))
    have hex : ∃ J : Idl K, absNorm J = p ∧ (p ∈ s → Q p ≠ J) := by
      by_cases hps : p ∈ s
      · obtain ⟨U,V,hu,hv,hne⟩ := (hs p hps).2
        by_cases he : Q p = U
        · exact ⟨V,hv,fun _ => he.symm ▸ hne⟩
        · exact ⟨U,hu,fun _ => he⟩
      · obtain ⟨J,hJ⟩ := not_not.mp (show ¬ ¬ ∃ J : Idl K, absNorm J = p from
          haveNorm p hp (dvd_mul_right _ _))
        exact ⟨J,hJ,fun hh => (hps hh).elim⟩
    obtain ⟨J,hJ,hne⟩ := hex
    refine ⟨J*I,by rw [map_mul, hJ, hI],fun q hqs hd => ?_⟩
    have hQ := prime_of_norm K (hs q hqs).1 _ (hq q hqs)
    have he := (prime_dvd_prime_iff_eq hQ (prime_of_norm K hp J hJ)).mp
      ((hQ.dvd_or_dvd hd).resolve_right (hi q hqs))
    have eq : q = p := (hq q hqs).symm.trans ((congrArg absNorm he).trans hJ)
    subst q
    exact hne hqs he

private lemma har_mul (M n : ℕ) : har (M*n) ≤ har n + M := by
  by_cases hn : n = 0
  · simp [hn]
  let s := Icc 1 (M*n)
  have a : ∑ i ∈ s.filter (fun i => i ≤ n), wt i ≤ har n :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩) (fun _ _ _ => wt_nonneg _)
  have b : ∑ i ∈ s.filter (fun i => ¬ i ≤ n), wt i ≤ (M : ℝ) := by
    refine (sum_le_sum (fun i hi => wt_anti (Nat.pos_of_ne_zero hn)
      (le_of_not_ge (mem_filter.mp hi).2 : n ≤ i))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : (s.filter (fun i => ¬ i ≤ n)).card ≤ M*n :=
      (card_filter_le _ _).trans_eq (by simp [s,Nat.card_Icc])
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (wt_nonneg _)).trans_eq ?_
    rw [wt,Nat.cast_mul]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  exact (sum_filter_add_sum_filter_not s (fun i => i ≤ n) wt).symm.le.trans (add_le_add a b)

-- The extra ideal Q p records p. No Q p divides any of the chosen lifts.
private lemma tag_bound (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ DoubleNorm K p)
    (M n : ℕ) (hM : ∀ p ∈ s, p ≤ M) (ht : t ⊆ Icc 1 n)
    (hgood : ∀ a ∈ t, ∀ p : ℕ, p.Prime → p ∣ a → ¬ Missing K p) :
    (∑ p ∈ s, wt p) * (∑ a ∈ t, wt a) ≤ mass K (M*n) := by
  choose! Q hq using (show ∀ p ∈ s, ∃ I : Idl K, absNorm I = p from
    fun p hp => by obtain ⟨I,_,hI,_⟩ := (hs p hp).2; exact ⟨I,hI⟩)
  choose! J hj hav using (fun a ha => lift_avoiding K s hs Q hq a
    (mem_Icc.mp (ht ha)).1 (hgood a ha))
  let F := fun x : ℕ × ℕ => Q x.1 * J x.2
  have inj : Set.InjOn F ↑(s ×ˢ t) := by
    rintro ⟨p,a⟩ hx ⟨q,b⟩ hy he
    obtain ⟨hp,ha⟩ := mem_product.mp hx
    obtain ⟨hq',hb⟩ := mem_product.mp hy
    change Q p * J a = Q q * J b at he
    have hP := prime_of_norm K (hs p hp).1 _ (hq p hp)
    have dvd : Q p ∣ Q q * J b := he ▸ dvd_mul_right _ _
    have eq := (prime_dvd_prime_iff_eq hP (prime_of_norm K (hs q hq').1 _ (hq q hq'))).mp
      ((hP.dvd_or_dvd dvd).resolve_right (hav b hb p hp))
    have ep : p = q := (hq p hp).symm.trans ((congrArg absNorm eq).trans (hq q hq'))
    subst q
    have ej := mul_left_cancel₀ hP.ne_zero he
    exact Prod.ext rfl ((hj a ha).symm.trans ((congrArg absNorm ej).trans (hj b hb)))
  have sub : (s ×ˢ t).image F ⊆ ballI K (M*n) := by
    intro I hi
    obtain ⟨⟨p,a⟩,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,ha⟩ := mem_product.mp hx
    have ha' := mem_Icc.mp (ht ha)
    rw [in_ball]
    change 0 < absNorm (Q p * J a) ∧ absNorm (Q p * J a) ≤ M*n
    rw [map_mul,hq p hp,hj a ha]
    exact ⟨Nat.mul_pos (hs p hp).1.pos ha'.1, Nat.mul_le_mul (hM p hp) ha'.2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun I : Idl K => wt (absNorm I))
    sub (fun _ _ _ => wt_nonneg _))
  rw [sum_image inj, sum_product, sum_mul]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by simp only [F,map_mul,hq p hp,hj a ha,wt_mul]

private lemma many_missing (hd : Many (DoubleNorm K)) : Many (Missing K) := by
  intro B
  by_contra! hB
  obtain ⟨_,C,_,hC,hC'⟩ := mass_bounds K
  let δ := Real.exp (-2 * B)
  have hd0 : 0 < δ := Real.exp_pos _
  obtain ⟨s,hs,hl⟩ := hd (2*C/δ)
  let M := s.sup id
  obtain ⟨n,hn⟩ := har_large M
  let u := (Icc 1 n).filter (fun p => p.Prime ∧ Missing K p)
  have hu : ∀ p ∈ u, p.Prime ∧ Missing K p := fun _ hp => (mem_filter.mp hp).2
  have hsum : ∑ p ∈ u, wt p ≤ B := hB u hu
  have lower : δ ≤ ∏ p ∈ u, (1 - wt p) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum (by norm_num : (-2 : ℝ) ≤ 0))).trans ?_
    rw [mul_sum, Real.exp_sum]
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have ht := wt_half (hu p hp).1.one_lt
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [wt_nonneg p, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * wt p))
      (show 0 ≤ 1 - wt p by linarith)]
  let t := (Icc 1 n).filter (fun a => ∀ p ∈ u, ¬ p ∣ a)
  have closed : ∀ a b, a*b ∈ Icc 1 n → b ∈ Icc 1 n := by
    intro a b hab
    obtain ⟨hp,hle⟩ := mem_Icc.mp hab
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hp)),
      (Nat.le_of_dvd hp (dvd_mul_left _ _)).trans hle⟩
  have hn0 : 0 < har n := (Nat.cast_nonneg _).trans_lt hn
  have ht : δ * har n ≤ ∑ a ∈ t, wt a := by
    have hs := sieve (A := ℕ) (v := fun x => x) (fun _ _ => rfl) (Icc 1 n) closed u
      (fun p hp => ⟨(hu p hp).1.one_lt, (hu p hp).1.ne_zero⟩)
    rw [Finset.filter_congr_decidable] at hs
    have h1 : δ * har n ≤ (∏ p ∈ u, (1 - wt p)) * har n :=
      mul_le_mul_of_nonneg_right lower hn0.le
    refine h1.trans ?_
    rw [show har n = ∑ a ∈ Icc 1 n, wt a from rfl]
    have ht_eq : t = (Icc 1 n).filter (fun a => ∀ p ∈ u, ¬ p ∣ a) := by
      ext a; simp [t]
    rwa [← ht_eq] at hs
  have hb := tag_bound K s t hs M n (fun p hp => le_sup (f := id) hp)
    (filter_subset _ _) (by
      intro a ha p hp hdv hbad
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      obtain ⟨ha1,han⟩ := mem_Icc.mp ha
      exact hh p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
        (Nat.le_of_dvd ha1 hdv).trans han⟩,hp,hbad⟩) hdv)
  have hbig := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd0).mp hl) hn0
  have hsmall := hb.trans (((hC' (M*n)).2).trans
    (mul_le_mul_of_nonneg_left (har_mul M n) hC.le))
  linarith only [hbig,hsmall,mul_lt_mul_of_pos_left hn hC,
    mul_le_mul_of_nonneg_left ht (sum_nonneg (s := s) (fun p _ => wt_nonneg p))]


-- Kummer-Dedekind, restricted to linear factors.
private lemma root_injection (θ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (he : ¬ p ∣ RingOfIntegers.exponent θ) :
    ∃ F : {x : ZMod p // aeval x (minpoly ℤ θ) = 0} → Idl K,
      Function.Injective F ∧ ∀ x, absNorm (F x) = p := by
  let : Fact p.Prime := ⟨hp⟩
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let R := {x : ZMod p // aeval x (minpoly ℤ θ) = 0}
  have mem : ∀ x : R, X - C x.val ∈ RingOfIntegers.monicFactorsMod θ p := by
    intro x
    have hn := Polynomial.map_monic_ne_zero (f := Int.castRingHom (ZMod p))
      (minpoly.monic θ.isIntegral)
    rw [RingOfIntegers.monicFactorsMod, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hn]
    refine ⟨irreducible_X_sub_C _,monic_X_sub_C _,dvd_iff_isRoot.mpr ?_⟩
    rw [IsRoot, eval_map]
    exact x.property
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod he
  let F := fun x : R => (e.symm ⟨_,mem x⟩).val
  refine ⟨F,?_,?_⟩
  · intro x y heq
    have hxy : X - C x.val = X - C y.val :=
      congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    apply Subtype.ext
    simpa using congrArg (Polynomial.eval (0 : ZMod p)) hxy
  · intro x
    let P := e.symm ⟨_,mem x⟩
    let : P.val.IsPrime := P.property.1
    let : P.val.LiesOver (Ideal.span {(p : ℤ)}) := P.property.2
    let : P.val.IsMaximal := Ideal.primesOver.isMaximal P
    have hd : P.val.inertiaDeg ℤ = (X - C x.val).natDegree :=
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' he (mem x)
    change absNorm P.val = p
    rw [Ideal.absNorm_eq_pow_inertiaDeg' P.val hp,
      Ideal.inertiaDeg'_eq_inertiaDeg _ P.val, hd, natDegree_X_sub_C, pow_one]

private lemma exponent_nonzero (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ ({(θ : K)} : Set K) = ⊤) :
    RingOfIntegers.exponent θ ≠ 0 := by
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)) hθ
  let d := algebraMap ℚ K (Algebra.discr ℚ b.basis)
  have hd : d ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
    (Algebra.discr_not_zero_of_basis ℚ b.basis)
  have hm : d ∈ IsLocalization.coeSubmodule K (conductor ℤ θ) := by
    apply mem_coeSubmodule_conductor.mpr
    intro z
    have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := b)
      (show IsIntegral ℤ b.gen from θ.isIntegral_coe) z.isIntegral_coe
    rw [Algebra.smul_def] at h
    exact h
  intro he
  have hc : conductor ℤ θ = ⊥ :=
    Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (Ideal.absNorm_eq_zero_iff.mp he)
  rw [hc, IsLocalization.coeSubmodule_bot, Submodule.mem_bot] at hm
  exact hd hm

private lemma map_zero_aeval {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (g : ℤ[X]) (x : A) (h : aeval x g = 0) : aeval (φ x) g = 0 := by
  change aeval (φ.toIntAlgHom x) g = 0
  rw [aeval_algHom_apply, h, map_zero]

private lemma conjugates_give_double (θ : 𝓞 K) (he : RingOfIntegers.exponent θ ≠ 0)
    (L : Type) [Field L] [NumberField L] (a b : 𝓞 L) (hne : a ≠ b)
    (ha : aeval a (minpoly ℤ θ) = 0) (hb : aeval b (minpoly ℤ θ) = 0) :
    Many (DoubleNorm K) := by
  let D := (Algebra.norm ℤ (a-b)).natAbs
  have hd : 0 < D := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  intro B
  obtain ⟨s,hs,hl⟩ := many_degree_one L (max D (RingOfIntegers.exponent θ)) B
  refine ⟨s,?_,hl⟩
  intro p hp
  obtain ⟨hp,hbig,I,hI⟩ := hs p hp
  have he' : ¬ p ∣ RingOfIntegers.exponent θ :=
    fun dvd => (not_le.mpr (lt_of_le_of_lt (le_max_right _ _) hbig))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero he) dvd)
  let : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (by rw [hI]; exact hp.ne_zero)
  let _inst : Fintype (𝓞 L ⧸ I) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 L ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card]
    exact hI
  let e := ZMod.ringEquivOfPrime (𝓞 L ⧸ I) hp hcard
  let φ := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have hdiff : φ a ≠ φ b := by
    intro h
    have eq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := e.symm.injective h
    have hm : a-b ∈ I := Ideal.Quotient.eq.mp eq
    have dvd : p ∣ D := by
      unfold D
      rw [← hI, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact Ideal.absNorm_dvd_norm_of_mem hm
    exact (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hbig)) (Nat.le_of_dvd hd dvd)
  obtain ⟨F,hi,hF⟩ := root_injection K θ hp he'
  let x : {x : ZMod p // aeval x (minpoly ℤ θ) = 0} := ⟨φ a,map_zero_aeval φ _ a ha⟩
  let y : {x : ZMod p // aeval x (minpoly ℤ θ) = 0} := ⟨φ b,map_zero_aeval φ _ b hb⟩
  exact ⟨hp,F x,F y,hF x,hF y,fun h => hdiff (congrArg Subtype.val (hi h))⟩


private lemma scaled_root (f g : ℤ[X]) (c : ℤ) (hd : f ∣ g.comp (C c * X))
    {A : Type*} [CommRing A] (x : A) (hx : aeval x f = 0) :
    aeval ((c : A) * x) g = 0 := by
  have h := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hd hx
  rwa [aeval_comp, map_mul, aeval_C, aeval_X, algebraMap_int_eq] at h

private lemma many_double_of_div (θ : 𝓞 K) (he : RingOfIntegers.exponent θ ≠ 0)
    (f : ℤ[X]) (c : ℤ) (hc : c ≠ 0) (hd : f ∣ (minpoly ℤ θ).comp (C c * X))
    (hir : Irreducible (f.map (algebraMap ℤ ℚ))) (hdeg : 4 < f.natDegree) :
    Many (DoubleNorm K) := by
  let F := f.map (algebraMap ℤ ℚ)
  let L := F.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hcard : 1 < Fintype.card (F.rootSet L) := by
    have hc : Fintype.card (F.rootSet L) = F.natDegree :=
      Polynomial.card_rootSet_eq_natDegree (p := F) (K := L) hir.separable
        (Polynomial.SplittingField.splits F)
    rw [hc]
    have hFdeg : F.natDegree = f.natDegree := by
      unfold F
      rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
    rw [hFdeg]
    omega
  have : Nontrivial (F.rootSet L) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (F.rootSet L)
  have hroot (z : F.rootSet L) : aeval ((c : L) * z.val) (minpoly ℤ θ) = 0 := by
    apply scaled_root f _ c hd
    rw [← aeval_map_algebraMap ℚ]
    exact aeval_eq_zero_of_mem_rootSet z.property
  let u := fun z : F.rootSet L => (⟨(c : L) * z.val,
    ⟨minpoly ℤ θ,minpoly.monic θ.isIntegral,hroot z⟩⟩ : 𝓞 L)
  have hu (z : F.rootSet L) : aeval (u z) (minpoly ℤ θ) = 0 := by
    apply (aeval_algebraMap_eq_zero_iff L (u z) (minpoly ℤ θ)).mp
    exact hroot z
  refine conjugates_give_double K θ he L (u x) (u y) ?_ (hu x) (hu y)
  intro heq
  have e : (c : L) * x.val = (c : L) * y.val := congrArg (fun a : 𝓞 L => (a : L)) heq
  exact hxy (Subtype.ext (mul_left_cancel₀ (Int.cast_ne_zero.mpr hc) e))

private def Obstruct (f : ℤ[X]) (p : ℕ) :=
  (f.leadingCoeff : ZMod p) ≠ 0 ∧ ∀ x : ZMod p, aeval x f ≠ 0

private lemma many_obstruct_aux (θ : 𝓞 K) (he : RingOfIntegers.exponent θ ≠ 0)
    (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) (hd : f ∣ (minpoly ℤ θ).comp (C c * X))
    (hm : Many (DoubleNorm K)) : Many (Obstruct f) := by
  let A := max f.leadingCoeff.natAbs (RingOfIntegers.exponent θ)
  intro B
  obtain ⟨s,hs,hl⟩ := many_missing K hm (B + (A : ℝ)+1)
  refine ⟨s.filter (fun p => ¬ p ≤ A),?_,?_⟩
  · intro p hp
    obtain ⟨hps,hpA⟩ := mem_filter.mp hp
    obtain ⟨hp,hn⟩ := hs p hps
    refine ⟨hp,?_,?_⟩
    · intro h0
      have dvd : p ∣ f.leadingCoeff.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      exact hpA ((Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf)) dvd).trans
        (le_max_left _ _))
    · intro x hx
      have he' : ¬ p ∣ RingOfIntegers.exponent θ := fun h =>
        hpA ((Nat.le_of_dvd (Nat.pos_of_ne_zero he) h).trans (le_max_right _ _))
      obtain ⟨F,_,hF⟩ := root_injection K θ hp he'
      exact hn ⟨_,hF ⟨_,scaled_root f _ c hd x hx⟩⟩
  · have low : ∑ p ∈ s.filter (fun p => p ≤ A), wt p ≤ (A : ℝ) + 1 := by
      have sub : s.filter (fun p => p ≤ A) ⊆ range (A+1) :=
        fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) (fun p hp => ?_)).trans ?_
      · linarith [wt_half (hs p (mem_filter.mp hp).1).1.one_lt]
      · simpa using (sum_le_sum_of_subset_of_nonneg (f := fun _ => (1 : ℝ)) sub
          (fun _ _ _ => zero_le_one))
    linarith [sum_filter_add_sum_filter_not s (fun p => p ≤ A) wt]

-- Scale a root to an algebraic integer. Gauss's lemma gives divisibility
-- over the integers, so that the same scaling works in every residue field.
private lemma many_obstruct (f : ℤ[X]) (hf : Irreducible f) (hdeg : 4 < f.natDegree) :
    Many (Obstruct f) := by
  let F := f.map (algebraMap ℤ ℚ)
  have hp := hf.isPrimitive (by omega)
  have hir : Irreducible F := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hf
  let : Fact (Irreducible F) := ⟨hir⟩
  let E := AdjoinRoot F
  let x : E := AdjoinRoot.root F
  have hx : IsAlgebraic ℤ x := ⟨f,hf.ne_zero,by
    rw [AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self (f := F)⟩
  obtain ⟨c,hc,hint⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hint
  let θ : 𝓞 E := ⟨(c : E) * x,hint⟩
  have gen : Algebra.adjoin ℚ ({(θ : E)} : Set E) = ⊤ := by
    let S := Algebra.adjoin ℚ ({(θ : E)} : Set E)
    have ht : (c : E) * x ∈ S := Algebra.subset_adjoin (Set.mem_singleton (θ : E))
    have hmem : x ∈ S := by
      have h := S.mul_mem (S.algebraMap_mem ((c : ℚ)⁻¹)) ht
      rw [map_inv₀, map_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hc)] at h
      exact h
    apply top_unique
    have hroot : Algebra.adjoin ℚ ({(AdjoinRoot.root F : E)} : Set E) = ⊤ := by
      change Algebra.adjoin ℚ ({(AdjoinRoot.root F : AdjoinRoot F)} : Set (AdjoinRoot F)) = ⊤
      exact AdjoinRoot.adjoinRoot_eq_top (f := F)
    rw [← hroot]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
  have he := exponent_nonzero E θ gen
  have hd : f ∣ (minpoly ℤ θ).comp (C c * X) := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr
    change F ∣ Polynomial.map (algebraMap ℤ ℚ) _
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq_of_algebra, aeval_comp,
      map_mul, aeval_C, aeval_X]
    change aeval (θ : E) (minpoly ℤ θ) = 0
    rw [← θ.minpoly_coe]
    exact minpoly.aeval ℤ (θ : E)
  exact many_obstruct_aux E θ he f hf.ne_zero c hd
    (many_double_of_div E θ he f c hc hd hir hdeg)


-- Homogenization at the reduced numerator and denominator.
private def binaryValue (f : ℤ[X]) (x : ℚ) : ℤ :=
  ∑ i ∈ range (f.natDegree+1), f.coeff i * x.num^i * (x.den : ℤ)^(f.natDegree-i)

private lemma binary_eval (f : ℤ[X]) (x : ℚ) {A : Type*} [Field A]
    (h : (x.den : A) ≠ 0) :
    (binaryValue f x : A) = aeval ((x.num : A) / x.den) f * (x.den : A)^f.natDegree := by
  rw [binaryValue, aeval_def, eval₂_eq_sum_range, sum_mul]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [algebraMap_int_eq, Int.coe_castRingHom, div_eq_mul_inv,
    pow_sub₀ _ h hle]
  ring

private lemma binary_unit (f : ℤ[X]) (x : ℚ) {p : ℕ} (hp : p.Prime)
    (ho : Obstruct f p) : (binaryValue f x : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : (x.den : ZMod p) = 0
  · have ha : (x.num : ZMod p) ≠ 0 := by
      intro ha
      have h1 : p ∣ x.num.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
      have h2 := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hd := Nat.dvd_gcd h1 h2
      rw [x.reduced.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    rw [binaryValue]
    push_cast
    rw [sum_eq_single f.natDegree]
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact mul_ne_zero ho.1 (pow_ne_zero _ ha)
    · intro i hi hne
      have hi' := mem_range.mp hi
      rw [hb, zero_pow (by omega : f.natDegree-i ≠ 0),mul_zero]
    · simp
  · rw [binary_eval f x hb]
    exact mul_ne_zero (ho.2 _) (pow_ne_zero _ hb)

private lemma integral_twist (v : ℤ) (d : ℕ) (hs : Squarefree d)
    (z : ℚ) (h : (v : ℚ) = -(d : ℚ) * z^2) : d ∣ v.natAbs := by
  have he : v * (z.den : ℤ)^2 = -(d : ℤ) * z.num^2 := by
    have hq : (v : ℚ) * (z.den : ℚ)^2 = -(d : ℚ) * (z.num : ℚ)^2 := by
      rw [h, mul_assoc, ← mul_pow, Rat.mul_den_eq_num]
    exact_mod_cast hq
  have hab := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast] at hab
  have hd : z.den^2 ∣ d * z.num.natAbs^2 := by rw [← hab]; exact dvd_mul_left _ _
  have hd' : z.den^2 ∣ d := (z.reduced.symm.pow 2 2).dvd_mul_right.mp hd
  have h1 : z.den = 1 := isUnit_iff_eq_one.mp (hs z.den (by rwa [← sq]))
  rw [h1, one_pow, mul_one] at hab
  exact ⟨_,hab⟩

private lemma local_avoid (f : ℤ[X]) (he : Even f.natDegree) {d : ℕ}
    (hs : Squarefree d) (x y : ℚ) (h : aeval x f = -(d : ℚ) * y^2)
    {p : ℕ} (hp : p.Prime) (ho : Obstruct f p) : ¬ p ∣ d := by
  obtain ⟨k,hk⟩ := he
  have hb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hv : (binaryValue f x : ℚ) = -(d : ℚ) * (y * (x.den : ℚ)^k)^2 := by
    rw [binary_eval f x hb, Rat.num_div_den, h, hk, pow_add]
    ring
  intro hd
  have hdv := hd.trans (integral_twist _ _ hs _ hv)
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hdv
  exact binary_unit f x hp ho ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdv)

private lemma small_ratio (ε : ℝ) (hε : 0 < ε) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hl : -Real.log ε < ∑ p ∈ s, wt p) :
    ((∏ p ∈ s, p).totient : ℝ) / (∏ p ∈ s, p : ℕ) < ε := by
  let m := ∏ p ∈ s, p
  have hm : 0 < m := prod_pos fun p hp => (hs p hp).pos
  have eq : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ s, (1 - wt p) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    rw [show m.primeFactors = s from Nat.primeFactors_prod hs] at h
    simpa [wt,one_div] using h
  change (m.totient : ℝ) / m < ε
  rw [eq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  calc
    _ ≤ ∏ p ∈ s, Real.exp (-wt p) := by
      refine prod_le_prod (fun p hp => by linarith [wt_half (hs p hp).one_lt]) fun p _ => ?_
      linarith [Real.add_one_le_exp (-wt p)]
    _ = Real.exp (-(∑ p ∈ s, wt p)) := by rw [← Real.exp_sum, sum_neg_distrib]
    _ < ε := (Real.exp_lt_exp.mpr (by linarith : -(∑ p ∈ s, wt p) < Real.log ε)).trans_eq
      (Real.exp_log hε)

end

theorem OMA.solution : OMA.R_mo_121104_R1_H2_R2.H3 := by
  intro f hf hdeg he ε hε
  obtain ⟨s,hs,hl⟩ := many_obstruct f hf hdeg (-Real.log ε)
  refine ⟨∏ p ∈ s, p, Finset.prod_pos (fun p hp => (hs p hp).1.pos),
    small_ratio ε hε s (fun p hp => (hs p hp).1) hl, ?_⟩
  rintro d _ hsf ⟨x,y,h⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hpr,ho⟩ := hs p hp
  exact (hpr.coprime_iff_not_dvd.mpr (local_avoid f he hsf x y h hpr ho)).symm
