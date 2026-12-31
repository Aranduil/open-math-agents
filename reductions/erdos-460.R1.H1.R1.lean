import OMAReductions.R_erdos_460_R1

-- Credit: @ErwinTxp

namespace OMA.R_erdos_460_R1_H1_R1

open Finset Filter OMA.S_erdos_460

/-!
# Sparse low values and a pointwise reduction at level 2

The two uniform conclusions `sparse_rough_prefix` and `sparse_partial_sum`
below are unconditional, for every real threshold. They give arbitrarily
thin periodic covers of the exceptional integers (up to a finite initial
segment) and upper Banach density zero, respectively. On one full
primorial period the reciprocal sum of forced offsets has unbounded
mean as the cutoff grows, but variance at most 1/2 independently of it.
Only the elementary estimate on the *sum* of the correlations is used.
Related density-one work is discussed at https://erdos460paper.lovable.app/.

Density zero alone leaves a pointwise problem. The two inputs for the last
theorem separate short-interval prime counts from that problem. Partial
summation gives mass at least 2/5 from terminal primes. This leaves only
n for which the rough prefix up to sqrt n contributes less than 8/5.
For these n, `terminal_certificate_iff` removes the entire greedy recursion
and gives a necessary and sufficient finite witness condition. The remaining
witness problem is open here. No claim of pointwise divergence is made.

Sources: https://www.erdosproblems.com/460 and its forum, the statement by
@YourFriendPollux and the threshold in @zxcipo753's erdos-460.R1.
-/

/- A prime obstruction to a candidate divides its distance from an earlier
offset. To show that a surviving candidate is actually taken, one only needs
the recursion up to that candidate. No property of the tail beyond n is used.
See also https://www.ulam.ai/research/erdos-460-v2.pdf for the observation. -/
private lemma survives_gcd {n t : ℕ} (ht : t < n)
    (hs : ∀ p ∈ Nat.primesLE t, n % p ≠ t % p) {u : ℕ} (hu : u < t) :
    Int.gcd ((n : ℤ) - t) ((n : ℤ) - u) = 1 := by
  rw [← Int.natCast_sub ht.le, ← Int.natCast_sub (hu.trans ht).le,
    Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp hpt hpu
  have hdiff : p ∣ t - u := by
    rw [show t - u = n - u - (n - t) by omega]
    exact Nat.dvd_sub hpu hpt
  have hle : p ≤ t := (Nat.le_of_dvd (by omega) hdiff).trans (by omega)
  exact hs p (Nat.mem_primesLE.mpr ⟨hle, hp⟩) ((Nat.modEq_iff_dvd' ht.le).mpr hpt).symm

private lemma greedy_rule (n k : ℕ) (hk : 1 < k) :
    a n k = sInf {m : ℕ | a n (k - 1) < m ∧
      ∀ i < k, Int.gcd ((n : ℤ) - m) ((n : ℤ) - a n i) = 1} := by
  unfold a
  conv => lhs; rw [Nat.strongRec]
  simp only [dif_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega)]

private lemma forced_offset {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (hs : ∀ p ∈ Nat.primesLE t, n % p ≠ t % p) :
    ∃ i < n, a n i = t := by
  by_contra! miss
  have h (k : ℕ) (hk : k ≤ t) : k ≤ a n k ∧ a n k < t := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have he := miss k (lt_of_le_of_lt hk htn)
      suffices k ≤ a n k ∧ a n k ≤ t from ⟨this.1, this.2.lt_of_ne he⟩
      by_cases h0 : k = 0
      · subst k
        have hkn : a n 0 = 0 := by unfold a; rw [Nat.strongRec]; simp
        omega
      by_cases h1 : k = 1
      · subst k
        have hkn : a n 1 = 1 := by unfold a; rw [Nat.strongRec]; simp
        omega
      let s := {m : ℕ | a n (k - 1) < m ∧
        ∀ i < k, Int.gcd ((n : ℤ) - m) ((n : ℤ) - a n i) = 1}
      have hprev := ih (k - 1) (by omega) (by omega)
      have htmem : t ∈ s :=
        ⟨hprev.2, fun i hi => survives_gcd htn hs (ih i hi (hi.le.trans hk)).2⟩
      have hmin : a n (k - 1) < sInf s := (Nat.sInf_mem ⟨t, htmem⟩).1
      rw [greedy_rule n k (by omega)]
      change k ≤ sInf s ∧ sInf s ≤ t
      exact ⟨by omega, Nat.sInf_le htmem⟩
  exact (h t le_rfl).2.not_ge (h t le_rfl).1

private lemma forced_sum {n : ℕ} {s : Finset ℕ} (hr : ∀ t ∈ s, 0 < t ∧ t < n)
    (hs : ∀ t ∈ s, ∀ p ∈ Nat.primesLE t, n % p ≠ t % p) :
    ∑ t ∈ s, (1 : ℝ) / t ≤ partialSum n := by
  classical
  have hx (t : ℕ) (ht : t ∈ s) : ∃ i < n, a n i = t :=
    forced_offset (hr t ht).1 (hr t ht).2 (hs t ht)
  choose! f hf he using hx
  have hinj : Set.InjOn f ↑s := by
    intro t ht u hu htu
    rw [← he t ht, ← he u hu, htu]
  have hass : s.image f ⊆ range n := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hf t ht)
  let w : ℕ → ℝ := fun i => if 0 < a n i ∧ a n i < n then 1 / (a n i : ℝ) else 0
  calc
    _ = ∑ i ∈ s.image f, w i := by
      rw [sum_image hinj]
      exact sum_congr rfl fun t ht => by dsimp [w]; rw [he t ht, if_pos (hr t ht)]
    _ ≤ ∑ i ∈ range n, w i := sum_le_sum_of_subset_of_nonneg hass
      (fun i _ _ => by dsimp [w]; split <;> positivity)
    _ = _ := rfl

/- Finite product measure. The CRT is only used for a squarefree product. -/
private lemma joint_modulus {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {u v : ℕ} (h : ∀ p ∈ S, u % p = v % p) :
    u ≡ v [MOD ∏ p ∈ S, p] := by
  suffices hh : ∀ a b : ℕ, a ≤ b → (∀ p ∈ S, a % p = b % p) → a ≡ b [MOD ∏ p ∈ S, p] by
    rcases le_total u v with huv | hvu
    · exact hh u v huv h
    · exact (hh v u hvu (fun p hp => (h p hp).symm)).symm
  intro a b hab H
  rw [Nat.modEq_iff_dvd' hab]
  clear h
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hpr := hS p (mem_insert_self p S)
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpr (hS' q hq)).mpr (by rintro rfl; exact hp hq)
    exact hc.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' hab).mp (H p (mem_insert_self p S)))
      (ih hS' (fun q hq => H q (mem_insert_of_mem hq)))

private lemma crt_mean {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℕ → ℝ) :
    (∑ n ∈ range (∏ p ∈ S, p), ∏ p ∈ S, w p (n % p)) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (∑ r ∈ range p, w p r) / (p : ℝ) := by
  classical
  let N := ∏ p ∈ S, p
  let f : Fin N → ((p : ↥S) → Fin p.val) :=
    fun n p => ⟨n.val % p.val, Nat.mod_lt _ (hS p p.property).pos⟩
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro u v he
      apply Fin.ext
      refine (joint_modulus hS ?_).eq_of_lt_of_lt u.isLt v.isLt
      intro p hp
      exact congrArg Fin.val (congrFun he ⟨p, hp⟩)
    · rw [Fintype.card_fin, Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_subtype S (fun _ => Iff.rfl) (fun p => p)
  rw [prod_div_distrib, Nat.cast_prod]
  congr 1
  calc
    _ = ∑ n : Fin N, ∏ p ∈ S, w p (n.val % p) :=
      (Fin.sum_univ_eq_sum_range (fun n => ∏ p ∈ S, w p (n % p)) N).symm
    _ = ∑ x : ((p : ↥S) → Fin p.val), ∏ p : ↥S, w p (x p).val :=
      Fintype.sum_equiv (Equiv.ofBijective f hb) _ _ fun n =>
        Finset.prod_subtype S (fun _ => Iff.rfl) (fun p => w p (n.val % p))
    _ = ∏ p : ↥S, ∑ r : Fin p.val, w p r.val := (Fintype.prod_sum
      (fun (p : ↥S) (r : Fin p.val) => w p r.val)).symm
    _ = _ := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact (Finset.prod_subtype S (fun _ => Iff.rfl)
        (fun p => ∑ r ∈ range p, w p r)).symm

private lemma exclude_one {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∑ r ∈ range p, (if r ≠ b % p then (1 : ℝ) else 0) = (p : ℝ) - 1 := by
  have hm := mem_range.mpr (Nat.mod_lt b hp.pos)
  have h (r : ℕ) : (if r ≠ b % p then (1 : ℝ) else 0) =
      1 - (if b % p = r then (1 : ℝ) else 0) := by
    by_cases hh : r = b % p
    · simp [hh]
    · simp [hh, Ne.symm hh]
  simp_rw [h, sum_sub_distrib]
  simp [hm]

private lemma exclude_two {p : ℕ} (hp : p.Prime) (a b : ℕ) (hab : a ≤ b) :
    ∑ r ∈ range p, (if r ≠ a % p then (1 : ℝ) else 0) * (if r ≠ b % p then 1 else 0) =
      (p : ℝ) - 2 + (if p ∣ b - a then 1 else 0) := by
  have hm := mem_range.mpr (Nat.mod_lt a hp.pos)
  have h (r : ℕ) : (if r ≠ a % p then (1 : ℝ) else 0) * (if r ≠ b % p then 1 else 0) =
      (if r ≠ b % p then (1 : ℝ) else 0) -
        (if a % p = r then (if r ≠ b % p then 1 else 0) else 0) := by
    by_cases hh : r = a % p
    · simp [hh]
    · simp [hh, Ne.symm hh]
  simp_rw [h]
  rw [sum_sub_distrib, exclude_one hp, sum_ite_eq, if_pos hm]
  have hd : a % p = b % p ↔ p ∣ b - a := Nat.modEq_iff_dvd' hab
  by_cases hq : a % p = b % p
  · rw [if_neg (not_not.mpr hq), if_pos (hd.mp hq)]; ring
  · rw [if_pos hq, if_neg (mt hd.mpr hq)]; ring
private lemma avoid_product {S T : Finset ℕ} (hT : T ⊆ S) (n t : ℕ) :
    (∏ p ∈ S, if p ∈ T then (if n % p ≠ t % p then (1 : ℝ) else 0) else 1) =
      if ∀ p ∈ T, n % p ≠ t % p then 1 else 0 := by
  rw [prod_ite_mem, inter_eq_right.mpr hT, prod_boole]

private lemma pair_mean {S A B : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hA : A ⊆ B) (hB : B ⊆ S) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ range (∏ p ∈ S, p),
      (if ∀ p ∈ A, n % p ≠ a % p then (1 : ℝ) else 0) *
        (if ∀ p ∈ B, n % p ≠ b % p then 1 else 0)) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      (∏ p ∈ B, ((p : ℝ) - 1) / p) *
      ∏ p ∈ A, ((p : ℝ) - 2 + (if p ∣ b - a then 1 else 0)) / (p - 1 : ℝ) := by
  let w (p r : ℕ) :=
    (if p ∈ A then (if r ≠ a % p then (1 : ℝ) else 0) else 1) *
    (if p ∈ B then (if r ≠ b % p then (1 : ℝ) else 0) else 1)
  have hw (n : ℕ) : ∏ p ∈ S, w p (n % p) =
      (if ∀ p ∈ A, n % p ≠ a % p then (1 : ℝ) else 0) *
        (if ∀ p ∈ B, n % p ≠ b % p then 1 else 0) := by
    unfold w
    rw [prod_mul_distrib, avoid_product (hA.trans hB), avoid_product hB]
  simp_rw [← hw]
  rw [crt_mean hS w]
  calc
    _ = ∏ p ∈ S, (if p ∈ B then ((p : ℝ) - 1) / p else 1) *
        (if p ∈ A then ((p : ℝ) - 2 + (if p ∣ b - a then 1 else 0)) / (p - 1 : ℝ)
          else 1) := by
      refine prod_congr rfl fun p hp => ?_
      have hpr := hS p hp
      have hpos : 1 < (p : ℝ) := by exact_mod_cast hpr.one_lt
      by_cases ha : p ∈ A
      · simp only [w, if_pos ha, if_pos (hA ha)]
        rw [exclude_two hpr a b hab]
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp
      · simp only [w, if_neg ha, one_mul, mul_one]
        by_cases hb : p ∈ B
        · simp only [if_pos hb, exclude_one hpr]
        · simp [hb, ne_of_gt (show (0 : ℝ) < p by linarith)]
    _ = _ := by
      rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr hB,
        inter_eq_right.mpr (hA.trans hB)]

/- The central second moment is controlled by its diagonal. -/
private lemma primorial_pos (K : ℕ) : 0 < ∏ p ∈ Nat.primesLE K, p :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp hp).2.pos

private lemma raw_moments {K P : ℕ} (hP : P = ∏ p ∈ Nat.primesLE K, p)
    (v : ℕ → ℝ) (hv : ∀ t, v t = ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p)
    (I : ℕ → ℕ → ℝ) (hI : ∀ n t, I n t =
      if ∀ p ∈ Nat.primesLE t, n % p ≠ t % p then (1 : ℝ) else 0)
    (G : ℕ → ℕ → ℝ) (hG : ∀ a d, G a d = ∏ p ∈ Nat.primesLE a,
      ((p : ℝ) - 2 + (if p ∣ d then 1 else 0)) / (p - 1 : ℝ))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K) :
    (∑ n ∈ range P, ((I n a - v a) / a) * ((I n b - v b) / b)) =
      P / (a : ℝ) * (v b / b * (G a (b-a) - v a)) := by
  subst P
  let Q := ∏ p ∈ Nat.primesLE K, p
  have hne : (Q : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos K).ne'
  have hpr (p : ℕ) (hp : p ∈ Nat.primesLE K) := (Nat.mem_primesLE.mp hp).2
  have mean (t : ℕ) (ht : t ≤ K) : ∑ n ∈ range Q, I n t = (Q : ℝ) * v t := by
    rw [mul_comm]
    apply (div_eq_iff hne).mp
    have h := pair_mean hpr (empty_subset (Nat.primesLE t))
      (Nat.primesLE_mono ht) (Nat.zero_le t)
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, if_true, one_mul, prod_empty,
      mul_one] at h
    simp_rw [hI, hv]
    exact h
  have pair : ∑ n ∈ range Q, I n a * I n b = (Q : ℝ) * (v b * G a (b-a)) := by
    rw [mul_comm]
    apply (div_eq_iff hne).mp
    simp_rw [hI, hv, hG]
    exact pair_mean hpr (Nat.primesLE_mono hab) (Nat.primesLE_mono hb) hab
  calc
    _ = ((∑ n ∈ range Q, I n a * I n b) - (∑ n ∈ range Q, I n a) * v b -
        v a * (∑ n ∈ range Q, I n b) + ∑ _n ∈ range Q, v a * v b) / a / b := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib,
        sum_div, sum_div]
      exact sum_congr rfl fun n _ => by ring
    _ = _ := by
      rw [mean a (hab.trans hb), mean b hb, pair, sum_const, card_range, nsmul_eq_mul]
      unfold Q
      ring

private lemma diagonal_bound (m : ℕ) :
    (∑ a ∈ Ioc 0 m, (1 : ℝ) / a ^ 2) ≤ 2 - 2 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    have h : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤
        2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 1 + 1) := by
      field_simp
      linarith
    linarith

/- Conditional survival for the earlier offset. At distance d its p-factor
is (p-2+1[p|d])/(p-1). The average over *each prefix* is bounded by the
unconditional product. In particular, no estimate of a singular series
or error term from an inclusion-exclusion truncation is needed. -/
private lemma stretch_sum {p D : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 D, if p ∣ d then f d else 0) =
      ∑ j ∈ Ioc 0 (D / p), f (p * j) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => p * j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj0, hjD⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hj0,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hjD⟩, dvd_mul_right _ _⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro d hd
    obtain ⟨hd, j, rfl⟩ := mem_filter.mp hd
    obtain ⟨h0, hD⟩ := mem_Ioc.mp hd
    exact ⟨j, mem_Ioc.mpr ⟨by by_contra! he; simp [show j = 0 by omega] at h0, (Nat.le_div_iff_mul_le hp).mpr
      (by rwa [mul_comm])⟩, rfl⟩

private lemma prime_bias {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, ∏ p ∈ S,
      ((p : ℝ) - 2 + (if p ∣ d then 1 else 0)) / (p - 1 : ℝ)) ≤
    D * ∏ p ∈ S, ((p : ℝ) - 1) / p := by
  induction S using Finset.induction_on generalizing D with
  | empty => simp
  | @insert p S hp ih =>
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hpr := hS p (mem_insert_self p S)
    have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpos : (0 : ℝ) < p := by linarith
    let v := ∏ q ∈ S, ((q : ℝ) - 1) / q
    let F (d : ℕ) := ∏ q ∈ S, ((q : ℝ) - 2 +
      (if q ∣ d then 1 else 0)) / (q - 1 : ℝ)
    have hv : 0 ≤ v := by
      apply prod_nonneg
      intro q hq
      have hq1 : 1 < (q : ℝ) := by exact_mod_cast (hS' q hq).one_lt
      exact div_nonneg (by linarith) (by linarith)
    have hf (j : ℕ) : F (p * j) = F j := by
      refine prod_congr rfl fun q hq => ?_
      have hn : ¬q ∣ p := fun hd => hp
        ((((Nat.dvd_prime hpr).mp hd).resolve_left (hS' q hq).ne_one) ▸ hq)
      simp only [(hS' q hq).dvd_mul, or_iff_right hn]
    have hmul : (∑ d ∈ Ioc 0 D, if p ∣ d then F d else 0) ≤ ((D : ℝ) / p) * v := by
      rw [stretch_sum hpr.pos]
      simp_rw [hf]
      refine (ih hS' (D / p)).trans (mul_le_mul_of_nonneg_right ?_ hv)
      rw [le_div_iff₀ hpos]
      exact_mod_cast Nat.div_mul_le_self D p
    have hsum : (∑ d ∈ Ioc 0 D, F d) ≤ D * v := ih hS' D
    have he (d : ℕ) :
        ((p : ℝ) - 2 + (if p ∣ d then 1 else 0)) / (p - 1 : ℝ) * F d =
        (((p : ℝ) - 2) * F d + (if p ∣ d then F d else 0)) / (p - 1 : ℝ) := by
      split <;> ring
    simp_rw [prod_insert hp]
    change (∑ d ∈ Ioc 0 D, ((p : ℝ) - 2 + (if p ∣ d then 1 else 0)) /
      (p - 1 : ℝ) * F d) ≤ (D : ℝ) * (((p : ℝ) - 1) / p * v)
    simp_rw [he]
    rw [← sum_div, sum_add_distrib, ← mul_sum]
    have h1 : (0 : ℝ) < p - 1 := by linarith
    refine (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ p - 2)) hmul) h1.le).trans ?_
    apply le_of_eq
    field_simp
    ring

private lemma abel_nonpos (f w : ℕ → ℝ) (hf : ∀ D, ∑ d ∈ Ioc 0 D, f d ≤ 0)
    (hw : Antitone w) (hw0 : ∀ d, 0 ≤ w d) (D : ℕ) :
    ∑ d ∈ Ioc 0 D, w d * f d ≤ 0 := by
  suffices ∑ d ∈ Ioc 0 D, w d * f d ≤ w D * ∑ d ∈ Ioc 0 D, f d from
    this.trans (mul_nonpos_of_nonneg_of_nonpos (hw0 D) (hf D))
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), mul_add]
    exact add_le_add_left (ih.trans
      (mul_le_mul_of_nonpos_right (hw (Nat.le_succ D)) (hf D))) _

private lemma shifted_sum (a K : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Ioc a K, f b = ∑ d ∈ Ioc 0 (K - a), f (a + d) := by
  symm
  refine sum_bij (fun d _ => a + d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    rw [mem_Ioc] at hd ⊢
    omega
  · intro d _ e _ he
    omega
  · intro b hb
    rw [mem_Ioc] at hb
    exact ⟨b - a, mem_Ioc.mpr (by omega), by omega⟩

private lemma v_pos (t : ℕ) : 0 < ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p := by
  apply prod_pos
  intro p hp
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact div_pos (by linarith) (by linarith)

private lemma v_anti : Antitone fun t : ℕ =>
    ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p := by
  intro a b hab
  have h := Nat.primesLE_mono hab
  have he : ∏ p ∈ Nat.primesLE b \ Nat.primesLE a, ((p : ℝ) - 1) / p ≤ 1 := by
    have hh (p : ℕ) (hp : p ∈ Nat.primesLE b \ Nat.primesLE a) : 1 < (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.one_lt
    apply prod_le_one
    · exact fun p hp => div_nonneg (by linarith [hh p hp]) (by linarith [hh p hp])
    · intro p hp
      rw [div_le_iff₀ (show (0 : ℝ) < p by linarith [hh p hp])]
      linarith
  dsimp
  rw [← prod_sdiff h]
  exact mul_le_of_le_one_left (v_pos a).le he

private lemma weighted_nonpos {a : ℕ} (ha : 0 < a) (K : ℕ)
    (v : ℕ → ℝ) (hv : ∀ t, v t = ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p)
    (g : ℕ → ℝ) (hg : ∀ D, ∑ d ∈ Ioc 0 D, g d ≤ D * v a) :
    ∑ b ∈ Ioc a K, v b / b * (g (b - a) - v a) ≤ 0 := by
  rw [shifted_sum]
  simp only [Nat.add_sub_cancel_left]
  apply abel_nonpos (fun d => g d - v a) (fun d => v (a + d) / (a + d : ℕ))
  · intro D
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    exact sub_nonpos.mpr (hg D)
  · intro i j hij
    dsimp only
    rw [hv, hv]
    exact div_le_div₀ (v_pos _).le (v_anti (Nat.add_le_add_left hij a))
      (by positivity) (by exact_mod_cast Nat.add_le_add_left hij a)
  · intro d
    rw [hv]
    exact div_nonneg (v_pos _).le (by positivity)

private lemma sum_triangle (K P : ℕ) (X : ℕ → ℕ → ℝ)
    (hoff : ∀ a ∈ Ioc 0 K, ∑ b ∈ Ioc a K, ∑ n ∈ range P, X n a * X n b ≤ 0) :
    ∑ n ∈ range P, (∑ a ∈ Ioc 0 K, X n a)^2 ≤
    ∑ a ∈ Ioc 0 K, ∑ n ∈ range P, (X n a)^2 := by
  suffices h : ∀ l ≤ K, ∑ n ∈ range P, (∑ a ∈ Ioc l K, X n a)^2 ≤
      ∑ a ∈ Ioc l K, ∑ n ∈ range P, (X n a)^2 from h 0 (Nat.zero_le _)
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self => simp
  | of_succ l hl ih =>
    have he : Ioc l K = insert (l + 1) (Ioc (l + 1) K) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    have hx : l + 1 ∉ Ioc (l + 1) K := by simp
    have h := hoff (l + 1) (mem_Ioc.mpr (by omega))
    rw [sum_comm] at h
    simp_rw [← mul_sum] at h
    simp_rw [he, sum_insert hx, add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
    linarith
private lemma period_variance {K P : ℕ} (hP : P = ∏ p ∈ Nat.primesLE K, p)
    (v : ℕ → ℝ) (hv : ∀ t, v t = ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p)
    (I : ℕ → ℕ → ℝ) (hI : ∀ n t, I n t =
      if ∀ p ∈ Nat.primesLE t, n % p ≠ t % p then (1 : ℝ) else 0) :
    ∑ n ∈ range P, ((∑ a ∈ Ioc 0 K, I n a / a) - ∑ a ∈ Ioc 0 K, v a / a)^2 ≤
      (P : ℝ) / 2 := by
  let G (a d : ℕ) : ℝ := ∏ p ∈ Nat.primesLE a,
    ((p : ℝ) - 2 + (if p ∣ d then 1 else 0)) / (p - 1 : ℝ)
  let X (n a : ℕ) := (I n a - v a) / (a : ℝ)
  have cov (a b : ℕ) (hab : a ≤ b) (hb : b ≤ K) :
      (∑ n ∈ range P, X n a * X n b) =
        P / (a : ℝ) * (v b / b * (G a (b-a) - v a)) :=
    raw_moments hP v hv I hI G (fun _ _ => rfl) hab hb
  have hoff (a : ℕ) (ha : a ∈ Ioc 0 K) :
      ∑ b ∈ Ioc a K, ∑ n ∈ range P, X n a * X n b ≤ 0 := by
    have hg (D : ℕ) : ∑ d ∈ Ioc 0 D, G a d ≤ D * v a := by
      rw [hv]
      exact prime_bias (fun p hp => (Nat.mem_primesLE.mp hp).2) D
    calc
      _ = ∑ b ∈ Ioc a K, P / (a : ℝ) * (v b / b * (G a (b-a) - v a)) :=
        sum_congr rfl fun b hb => cov a b (mem_Ioc.mp hb).1.le (mem_Ioc.mp hb).2
      _ ≤ 0 := by
        rw [← mul_sum]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (weighted_nonpos (mem_Ioc.mp ha).1 K v hv (G a) hg)
  have hdiag (a : ℕ) (ha : a ∈ Ioc 0 K) :
      ∑ n ∈ range P, (X n a)^2 ≤ (P : ℝ) / 4 * ((1 : ℝ) / a ^ 2) := by
    have hg : G a 0 = 1 := by
      refine prod_eq_one fun p hp => ?_
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      rw [if_pos (dvd_zero p), div_eq_iff (by linarith : (p : ℝ) - 1 ≠ 0)]
      ring
    simp_rw [sq (X _ a)]
    rw [cov a a le_rfl (mem_Ioc.mp ha).2, Nat.sub_self, hg]
    have hq : v a * (1 - v a) ≤ 1 / 4 := by nlinarith [sq_nonneg (v a - 1/2)]
    have hm := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ P / (a : ℝ)^2 by positivity)
    calc
      _ = (P : ℝ) / (a : ℝ)^2 * (v a * (1 - v a)) := by ring
      _ ≤ (P : ℝ) / (a : ℝ)^2 * (1 / 4) := hm
      _ = _ := by ring
  simp_rw [← sum_sub_distrib, ← sub_div]
  refine (sum_triangle K P X hoff).trans ((sum_le_sum hdiag).trans ?_)
  rw [← mul_sum]
  have h2 : (∑ a ∈ Ioc 0 K, (1 : ℝ) / a ^ 2) ≤ 2 :=
    (diagonal_bound K).trans (sub_le_self _ (by positivity))
  exact (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (P : ℝ) / 4 by positivity)).trans
    (by linarith)

/- An elementary bound on the reciprocal Euler product. The factorial
argument in the first lemma is classical. Compare the sum_log_div_prime_le
estimate in proofs/arxiv-2511.19744.R3.H1.lean. Here the estimate is used in
a comparison principle for a recurrence, with the barrier log t - 1/2. -/
private lemma log_prime_bound {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) ≤ Real.log n + Real.log 4 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hf : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
      fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero n⟩⟩
  have he : ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p =
      Real.log n.factorial := by
    have h := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
    rw [hf] at h
    conv => rhs; rw [h, Nat.cast_prod]
    rw [Real.log_prod]
    · simp_rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero
  have hlo : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)) -
      Chebyshev.theta n ≤ Real.log n.factorial := by
    rw [← he, Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have pr := (Nat.mem_primesLE.mp hp).2
    have h1 : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial pr (show Nat.log p n < Nat.log p n + 2 by omega)]
      have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr (by omega)
      simpa using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have h2 : (n : ℝ) / p - 1 ≤ (n.factorial.factorization p : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast pr.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp0, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add pr.pos (a := n)).le.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right p h1) p)
    convert mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg p) using 1
    ring
  have hhi : Real.log n.factorial ≤ (n : ℝ) * Real.log n := by
    simpa [Real.log_pow] using Real.log_le_log
      (show (0 : ℝ) < n.factorial by positivity)
      (show (n.factorial : ℝ) ≤ (n : ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  apply le_of_mul_le_mul_left _ hn'
  linarith [Chebyshev.theta_le_log4_mul_x hn'.le]

private lemma prime_mass (c : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := c) (fun p => by dsimp; positivity)
  intro s
  obtain ⟨n, hn, hc⟩ := h (s.sup Subtype.val)
  apply le_trans _ hc.le
  have hsub : s.image Subtype.val ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨(le_sup (f := Subtype.val) hq).trans hn, q.property⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p)
    hsub (by intros; positivity)
  refine le_trans (le_of_eq ?_) hh
  refine sum_bij (fun p _ => p.val) (fun p hp => mem_image_of_mem _ hp)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact ⟨p, hp, rfl⟩

private lemma euler_recurrence (M : ℕ → ℝ)
    (hM : ∀ t, M t = (∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p)⁻¹) (n : ℕ) :
    M n = 1 + ∑ p ∈ Nat.primesLE n, M p / p := by
  induction n with
  | zero => simp [hM]
  | succ n ih =>
    rw [Nat.primesLE_succ]
    by_cases hp : Nat.Prime (n+1)
    · have hn : n+1 ∉ Nat.primesLE n := by simp [Nat.mem_primesLE]
      rw [if_pos hp, sum_insert hn, add_left_comm, ← ih]
      have ht : 1 < ((n+1 : ℕ) : ℝ) := by exact_mod_cast hp.one_lt
      have hf : ((n+1 : ℕ) : ℝ) ≠ 0 := by linarith
      have hg : ((n+1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
      rw [hM (n+1), hM n, Nat.primesLE_succ, if_pos hp, prod_insert hn, mul_inv]
      rw [inv_div]
      field_simp
      ring
    · rw [if_neg hp, ← ih, hM, hM, Nat.primesLE_succ, if_neg hp]

private lemma barrier_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.log p - 1 / 2 := by
  have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ p by exact_mod_cast hp)
  linarith [Real.log_two_gt_d9]

private lemma euler_bound (v : ℕ → ℝ)
    (hv : ∀ t, v t = ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (v n)⁻¹ ≤ C * Real.log n := by
  let M (t : ℕ) := (v t)⁻¹
  have hm (t : ℕ) : 0 < M t := by
    unfold M
    rw [hv]
    exact inv_pos.mpr (v_pos t)
  have hr := euler_recurrence M (fun t => by unfold M; rw [hv])
  obtain ⟨N, hN⟩ := prime_mass (2 * Real.log 4 + 3)
  let b (t : ℕ) := Real.log t - 1 / 2
  let F (t : ℕ) := M t / b t
  have hF (t : ℕ) (ht : 2 ≤ t) : 0 < F t := div_pos (hm t) (barrier_pos ht)
  have hb (t : ℕ) (ht : 2 ≤ t) : M t = F t * b t :=
    (div_mul_cancel₀ _ (barrier_pos ht).ne').symm
  obtain ⟨k, hk, hmx⟩ := exists_max_image (Icc 2 (N + 2)) F
    ⟨2, mem_Icc.mpr (by omega)⟩
  let C := max (F k) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn
  obtain ⟨m, hm', hmf⟩ := exists_max_image (Icc 2 n) F ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  obtain ⟨hm2, hmn⟩ := mem_Icc.mp hm'
  have hfm : F m ≤ C := by
    by_cases h : m < N
    · exact (hmx m (mem_Icc.mpr (by omega))).trans (le_max_left _ _)
    have hsub : ∑ p ∈ Nat.primesLE m, b p / (p : ℝ) ≤ b m - 1 := by
      have e (p : ℕ) : b p / (p : ℝ) = Real.log p / (p : ℝ) - (1/2) * (1 / p) := by
        unfold b
        ring
      simp_rw [e, sum_sub_distrib, ← mul_sum]
      unfold b
      linarith [log_prime_bound (show 0 < m by omega), hN m (by omega)]
    have hcomp : ∑ p ∈ Nat.primesLE m, M p / p ≤ F m * (b m - 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (hF m hm2).le)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpm, hpr⟩ := Nat.mem_primesLE.mp hp
      have hratio := hmf p (mem_Icc.mpr ⟨hpr.two_le, hpm.trans hmn⟩)
      rw [hb p hpr.two_le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio (barrier_pos hpr.two_le).le) (by positivity)
    have hle : F m ≤ 1 := by linarith [hr m, hb m hm2]
    exact hle.trans (le_max_right _ _)
  change M n ≤ _
  rw [hb n hn]
  have hfn := (hmf n (mem_Icc.mpr ⟨hn, le_rfl⟩)).trans hfm
  exact mul_le_mul hfn (by unfold b; linarith) (barrier_pos hn).le hC.le

private lemma loglog_step {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log k) ≤
      1 / Real.log k / k := by
  have hk' : (0 : ℝ) < k := by positivity
  have hh := Real.log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hl := Real.log_pos (show (1 : ℝ) < (k : ℝ) + 1 by linarith)
  have h : Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
    rw [← Real.log_div (by positivity) hk'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  rw [← Real.log_div hl.ne' hh.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  calc
    _ = (Real.log ((k : ℝ) + 1) - Real.log k) / Real.log k := by
      rw [sub_div, div_self hh.ne']
    _ ≤ (1 / k) / Real.log k := div_le_div_of_nonneg_right h hh.le
    _ = _ := by ring

private lemma growing_mean (v : ℕ → ℝ)
    (hv : ∀ t, v t = ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p)
    (C : ℝ) (hC : 0 < C) (hc : ∀ n : ℕ, 2 ≤ n → (v n)⁻¹ ≤ C * Real.log n) :
    ∀ T : ℝ, ∃ K : ℕ, T ≤ ∑ a ∈ Ioc 0 K, v a / a := by
  have hv' (k : ℕ) : 0 < v k := by rw [hv]; exact v_pos _
  have h (m : ℕ) (hm : 1 ≤ m) :
      Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log 2) ≤
        C * ∑ k ∈ Ioc 0 m, v k / k := by
    induction m, hm using Nat.le_induction with
    | base =>
      norm_num
      exact mul_nonneg hC.le (hv' 1).le
    | succ m hm ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _), mul_add]
      have hn : 2 ≤ m+1 := by omega
      have hl : 0 < Real.log ((m+1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hstep := loglog_step hn
      have ha : (1 : ℝ) / Real.log ((m+1 : ℕ) : ℝ) ≤ C * v (m+1) := by
        rw [div_le_iff₀ hl]
        have hg := (inv_le_iff_one_le_mul₀ (hv' (m+1))).mp (hc _ hn)
        linarith
      have hb := hstep.trans (div_le_div_of_nonneg_right ha
        (show (0 : ℝ) ≤ ((m+1 : ℕ) : ℝ) by positivity))
      rw [mul_div_assoc] at hb
      push_cast at hb ⊢
      linarith
  intro T
  let Z := C * T + Real.log (Real.log 2)
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (Real.exp Z))
  have hK0 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans hK
  have hx : Real.exp Z ≤ Real.log ((K : ℝ) + 1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hy : Z ≤ Real.log (Real.log ((K : ℝ) + 1)) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).mpr hx
  refine ⟨K, le_of_mul_le_mul_left ?_ hC⟩
  unfold Z at hy
  linarith [h K hK0]

/- The small values have arbitrarily thin periodic covers. This gives a
uniform estimate on intervals wherever they start, not just initial segments. -/
private lemma small_residues {P : ℕ} (hP : 0 < P) {y : ℕ → ℝ} {m T ε : ℝ}
    (he : 0 < ε) (hm : T + (1 + 1 / ε) ≤ m)
    (h : ∑ r ∈ range P, (y r - m)^2 ≤ (P : ℝ) / 2) :
    ((range P).filter (fun r => y r < T)).card < ε * (P : ℝ) := by
  let s := (range P).filter (fun r => y r < T)
  have h₂ : (1 : ℝ) / ε ≤ (1 + 1 / ε)^2 := by
    have h₁ : (0 : ℝ) < 1 / ε := by positivity
    nlinarith [sq_nonneg (1 / ε)]
  have hh : (s.card : ℝ) * (1 / ε) ≤ (P : ℝ) / 2 := by
    calc
      _ = ∑ _r ∈ s, 1 / ε := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ s, (y r - m)^2 := by
        refine sum_le_sum fun r hr => h₂.trans ?_
        have hr' := (mem_filter.mp hr).2
        have h₁ : (0 : ℝ) < 1 / ε := by positivity
        rw [← neg_sq (y r - m)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ ∑ r ∈ range P, (y r - m)^2 := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := h
  change (s.card : ℝ) < _
  rw [mul_comm ε, ← div_lt_iff₀ he]
  rw [← mul_div_assoc, mul_one] at hh
  have : 0 < (P : ℝ) := by positivity
  linarith

private lemma same_rough {P K n : ℕ} (hP : P = ∏ p ∈ Nat.primesLE K, p)
    (t : ℕ) (ht : t ≤ K) :
    (∀ p ∈ Nat.primesLE t, n % P % p ≠ t % p) ↔
      ∀ p ∈ Nat.primesLE t, n % p ≠ t % p := by
  have he (p : ℕ) (hp : p ∈ Nat.primesLE t) : n % P % p = n % p := by
    have hd : p ∣ P := by
      rw [hP]
      exact dvd_prod_of_mem (fun x => x) (Nat.primesLE_mono ht hp)
    exact Nat.mod_mod_of_dvd n hd
  exact ⟨fun h p hp => by simpa only [he p hp] using h p hp,
    fun h p hp => by rw [he p hp]; exact h p hp⟩

/-- Every fixed exceptional level of the initial rough contribution can
eventually be covered by residue classes of arbitrarily small total density.
This holds with cutoff sqrt n, so the classes also cover the exceptional
values of the full greedy sum. No density theorem is assumed. -/
lemma sparse_rough_prefix (T ε : ℝ) (he : 0 < ε) :
    ∃ P N : ℕ, 0 < P ∧ ∃ B : Finset ℕ, B ⊆ range P ∧ (B.card : ℝ) < ε * P ∧
      ∀ n : ℕ, N ≤ n →
        (∑ a ∈ (Ioc 0 (Nat.sqrt n)).filter
          (fun a => ∀ p ∈ Nat.primesLE a, n % p ≠ a % p), (1 : ℝ) / a) < T →
          n % P ∈ B := by
  let v (t : ℕ) := ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p
  let I (n t : ℕ) := if ∀ p ∈ Nat.primesLE t, n % p ≠ t % p then (1 : ℝ) else 0
  obtain ⟨C, hC, hc⟩ := euler_bound v (fun _ => rfl)
  obtain ⟨K, hK⟩ := growing_mean v (fun _ => rfl) C hC hc (T + (1 + 1 / ε))
  let P := ∏ p ∈ Nat.primesLE K, p
  let y (r : ℕ) := ∑ a ∈ Ioc 0 K, I r a / a
  have hP : 0 < P := primorial_pos K
  have hvar := period_variance (K := K) (P := P) rfl v (fun _ => rfl) I (fun _ _ => rfl)
  refine ⟨P, K^2, hP, (range P).filter (fun r => y r < T), filter_subset _ _,
    small_residues (y := y) hP he hK hvar, ?_⟩
  intro n hn hexc
  have hkn : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hP), lt_of_le_of_lt ?_ hexc⟩
  calc
    y (n % P) = ∑ a ∈ (Ioc 0 K).filter
        (fun a => ∀ p ∈ Nat.primesLE a, n % p ≠ a % p), (1 : ℝ) / a := by
      rw [sum_filter]
      refine sum_congr rfl fun a ha => ?_
      unfold I
      simp only [same_rough (n := n) (K := K) (P := P) rfl a (mem_Ioc.mp ha).2,
        ite_div, zero_div]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      obtain ⟨ha0, haK⟩ := mem_Ioc.mp ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha0, haK.trans hkn⟩, hs⟩

private lemma prefix_range {n t : ℕ} (hn : 2 ≤ n) (ht : t ∈ Ioc 0 (Nat.sqrt n)) :
    0 < t ∧ t < n := by
  obtain ⟨h0, h1⟩ := mem_Ioc.mp ht
  have hs := Nat.le_sqrt.mp h1
  refine ⟨h0, ?_⟩
  by_contra! h
  nlinarith

private lemma prefix_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ t ∈ (Ioc 0 (Nat.sqrt n)).filter
      (fun t => ∀ p ∈ Nat.primesLE t, n % p ≠ t % p), (1 : ℝ) / t) ≤ partialSum n := by
  exact forced_sum (fun _ ht => prefix_range hn (mem_filter.mp ht).1)
    (fun _ ht => (mem_filter.mp ht).2)

/-- Upper density zero even on intervals translated by arbitrary nonnegative
integers. The length threshold is uniform in the translation. -/
lemma sparse_partial_sum (T ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ m : ℕ, L ≤ m → ∀ u : ℕ,
      (((Ico u (u+m)).filter (fun n => partialSum n < T)).card : ℝ) < ε * m := by
  classical
  obtain ⟨P, N, hp, B, _hB, hb, he⟩ := sparse_rough_prefix T (ε / 2) (by positivity)
  let J := max N 2
  obtain ⟨L, hL⟩ := exists_nat_gt (((J : ℝ) + ε * P) / (ε / 2))
  refine ⟨L, fun m hm u => ?_⟩
  have hL' : (J : ℝ) + ε * P < (m : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp
      (hL.trans_le (by exact_mod_cast hm))
  let A := (Ico u (u+m)).filter (fun n => partialSum n < T)
  let C := B ×ˢ Icc (u / P) ((u+m) / P)
  let f (n : ℕ) := (n % P, n / P)
  have hc : (A.filter (fun n => J ≤ n)).card ≤ C.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro n hn
      obtain ⟨hn, hj⟩ := mem_filter.mp hn
      obtain ⟨hn, hs⟩ := mem_filter.mp hn
      obtain ⟨hu, hm'⟩ := mem_Ico.mp hn
      have hn2 := le_trans (le_max_right N 2) hj
      have hnN := le_trans (le_max_left N 2) hj
      exact mem_product.mpr ⟨he n hnN (lt_of_le_of_lt (prefix_le hn2) hs),
        mem_Icc.mpr ⟨Nat.div_le_div_right hu, Nat.div_le_div_right hm'.le⟩⟩
    · intro x _ y _ h
      have h1 : x % P = y % P := congrArg Prod.fst h
      have h2 : x / P = y / P := congrArg Prod.snd h
      calc
        x = x % P + P * (x / P) := (Nat.mod_add_div _ _).symm
        _ = y := by rw [h1, h2, Nat.mod_add_div]
  have hearly : (A.filter (fun n => ¬J ≤ n)).card ≤ J := by
    refine le_trans (card_le_card (t := range J) ?_) (card_range J).le
    exact fun n hn => mem_range.mpr (not_le.mp (mem_filter.mp hn).2)
  have hA : A.card ≤ J + C.card := by
    have heq := card_filter_add_card_filter_not (s := A) (fun n => J ≤ n)
    omega
  let D := (u + m) / P + 1 - u / P
  have hD : P * D ≤ m + 2 * P := by
    have hu : u < u / P * P + P := Nat.lt_div_mul_add hp
    have hm' := Nat.div_mul_le_self (u+m) P
    have hle : u / P ≤ (u + m) / P :=
      Nat.div_le_div_right (show u ≤ u + m by omega)
    unfold D
    rw [mul_comm, Nat.sub_mul, Nat.add_mul, one_mul]
    omega
  have hc' : C.card = B.card * D := by rw [card_product, Nat.card_Icc]
  rw [hc'] at hA
  have hd : (P : ℝ) * D ≤ (m : ℝ) + 2 * P := by exact_mod_cast hD
  have hcc : (B.card : ℝ) * D ≤ ε / 2 * ((m : ℝ) + 2 * P) := by
    refine (mul_le_mul_of_nonneg_right hb.le (by positivity : (0 : ℝ) ≤ D)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hA' : (A.card : ℝ) ≤ (J : ℝ) + B.card * D := by exact_mod_cast hA
  change (A.card : ℝ) < _
  nlinarith

/- Pointwise certificate. To avoid any hypothesis about the infinite greedy
recursion, first identify its initial segment as the unique set given by
the earlier-neighbour rule in the ordered graph of gcd conflicts. -/
private lemma first_zero (n : ℕ) : a n 0 = 0 := by
  unfold a
  rw [Nat.strongRec]
  simp

private lemma first_one (n : ℕ) : a n 1 = 1 := by
  unfold a
  rw [Nat.strongRec]
  simp

private lemma enough_candidates {n k : ℕ} (hh : ∀ i < k, a n i ≠ n) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ i < k, Int.gcd ((n : ℤ) - m) ((n : ℤ) - a n i) = 1 := by
  let g (i : ℕ) := ((n : ℤ) - a n i).natAbs
  let q := ∏ i ∈ range k, g i
  have hq : 0 < q := by
    apply prod_pos
    intro i hi
    have h := hh i (mem_range.mp hi)
    unfold g
    apply Int.natAbs_pos.mpr
    omega
  let L := (B + 1) * q
  refine ⟨n + (L + 1), ?_, ?_⟩
  · have : B + 1 ≤ L := Nat.le_mul_of_pos_right _ hq
    omega
  intro i hi
  have hd : g i ∣ L := dvd_mul_of_dvd_right (dvd_prod_of_mem g (mem_range.mpr hi)) _
  rw [show (n : ℤ) - ((n + (L + 1) : ℕ) : ℤ) = -((L + 1 : ℕ) : ℤ) by omega]
  change (Int.natAbs (-((L + 1 : ℕ) : ℤ))).gcd (g i) = 1
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  rw [add_comm, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, Nat.coprime_add_iff_left hd]
  exact Nat.coprime_one_right _

private lemma greedy_full {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    a n k ≠ n ∧ (0 < k → a n (k - 1) < a n k) ∧
    ∀ i < k, Int.gcd ((n : ℤ) - a n k) ((n : ℤ) - a n i) = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      simp [first_zero, Nat.ne_of_lt (by omega : 0 < n)]
    by_cases h1 : k = 1
    · subst k
      refine ⟨by rw [first_one]; omega, by simp [first_zero, first_one], ?_⟩
      intro i hi
      rw [show i = 0 by omega, first_zero, first_one]
      have hv : Int.gcd ((n : ℤ) - (1 : ℕ)) ((n : ℤ) - (0 : ℕ)) = 1 :=
        survives_gcd (by omega : 1 < n) (by simp) (by omega : 0 < 1)
      exact hv
    have hm := enough_candidates (n := n) (k := k) (fun i hi => (ih i hi).1) (a n (k-1))
    have hu : a n (k - 1) < a n k ∧
        ∀ i < k, Int.gcd ((n : ℤ) - a n k) ((n : ℤ) - a n i) = 1 := by
      rw [greedy_rule n k (by omega)]
      exact Nat.sInf_mem (s := {m : ℕ | a n (k-1) < m ∧
        ∀ i < k, Int.gcd ((n : ℤ) - m) ((n : ℤ) - a n i) = 1}) hm
    refine ⟨?_, fun _ => hu.1, hu.2⟩
    intro he
    have hz := hu.2 0 (by omega)
    rw [he, first_zero] at hz
    simp at hz
    omega

private lemma greedy_kernel {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : Finset ℕ, A ⊆ range n ∧ (∑ t ∈ A, (1 : ℝ) / t) = partialSum n ∧
      ∀ t < n, t ∈ A ↔ ∀ u < t, u ∈ A → Nat.Coprime (n - t) (n - u) := by
  classical
  have hmono : StrictMono (a n) := strictMono_nat_of_lt_succ fun i => by
    simpa using (greedy_full hn (i+1)).2.1 (by omega)
  let A := ((range n).image (a n)).filter (fun t => t < n)
  have hmem {t : ℕ} (ht : t < n) : t ∈ A ↔ ∃ i, a n i = t := by
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp (mem_filter.mp h).1
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr
        (lt_of_le_of_lt (hmono.id_le i) ht)), ht⟩
  refine ⟨A, fun _ ht => mem_range.mpr (mem_filter.mp ht).2, ?_, ?_⟩
  · unfold A partialSum
    rw [sum_filter, sum_image hmono.injective.injOn]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < a n i
    · simp [hi]
    · simp [show a n i = 0 by omega]
  intro t ht
  rw [hmem ht]
  constructor
  · rintro ⟨k, rfl⟩ u hu h
    obtain ⟨i, rfl⟩ := (hmem (hu.trans ht)).mp h
    have hc := (greedy_full hn k).2.2 i (hmono.lt_iff_lt.mp hu)
    rwa [← Int.natCast_sub ht.le, ← Int.natCast_sub (hu.trans ht).le,
      Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one] at hc
  intro hadm
  by_cases h0 : t = 0
  · exact ⟨0, by rw [first_zero, h0]⟩
  by_cases h1 : t = 1
  · exact ⟨1, by rw [first_one, h1]⟩
  have hex : ∃ i, t ≤ a n i := ⟨t, hmono.id_le t⟩
  let k := Nat.find hex
  have hk : t ≤ a n k := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < k) : a n i < t := lt_of_not_ge (Nat.find_min hex hi)
  have h2 : 1 < k := by
    by_contra! hk1
    have hm := hmono.monotone hk1
    rw [first_one] at hm
    omega
  refine ⟨k, le_antisymm ?_ hk⟩
  rw [greedy_rule n k h2]
  apply Nat.sInf_le
  refine ⟨hmin (k-1) (by omega), ?_⟩
  intro i hi
  have ha := hmin i hi
  rw [← Int.natCast_sub ht.le, ← Int.natCast_sub (ha.trans ht).le,
    Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
  exact hadm _ ha ((hmem (ha.trans ht)).mpr ⟨i, rfl⟩)

/-- A set of offsets is certified if every possible earlier blocker is
itself blocked by an even earlier member of the set. This local certificate
does not have to classify the offsets outside the set. -/
private lemma certified_subset {n : ℕ} {A F : Finset ℕ}
    (hk : ∀ t < n, t ∈ A ↔ ∀ u < t, u ∈ A → Nat.Coprime (n - t) (n - u))
    (hF : F ⊆ range n)
    (hc : ∀ t ∈ F, ∀ u < t, ¬Nat.Coprime (n-t) (n-u) →
      ∃ j ∈ F, j < u ∧ ¬Nat.Coprime (n-u) (n-j)) :
    F ⊆ A := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have htn := mem_range.mp (hF ht)
    apply (hk t htn).mpr
    intro u hu huA
    by_contra h
    obtain ⟨j, hj, hj0, hbad⟩ := hc t ht u hu h
    exact hbad ((hk u (hu.trans htn)).mp huA j hj0 (ih j (hj0.trans hu) hj))

/- For t > sqrt n cut out the offsets whose translate is a prime larger
than n/2. These are isolated vertices even when 0 is retained. -/
private lemma isolated_prime {n t u : ℕ} (h : t < n - t) (hp : (n-t).Prime)
    (hu : u < n) (hne : u ≠ t) : Nat.Coprime (n - t) (n - u) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.eq_of_dvd_of_lt_two_mul (a := n-u) (by omega) hd (by omega)
  omega

/-- Remove the terminal prime window exactly. The remaining weighted
certificate is necessary as well as sufficient. It uses only comparisons,
finite sets and gcds, with no call to the greedy recursion. -/
lemma terminal_certificate_iff {n : ℕ} (hn : 2 ≤ n) (T : ℝ)
    (W : Finset ℕ)
    (hW : W = (Ioc (Nat.sqrt n) n).filter (fun t => t < n-t ∧ (n-t).Prime)) :
    T ≤ partialSum n ↔
      ∃ F : Finset ℕ, F ⊆ range n ∧ Disjoint F W ∧
        (∀ t ∈ F, ∀ u < t, ¬Nat.Coprime (n-t) (n-u) →
          ∃ j ∈ F, j < u ∧ ¬Nat.Coprime (n-u) (n-j)) ∧
        T ≤ (∑ t ∈ W, (1 : ℝ) / t) + ∑ t ∈ F, (1 : ℝ) / t := by
  obtain ⟨A, ha, hsum, hk⟩ := greedy_kernel hn
  have hw (t : ℕ) (ht : t ∈ W) : t < n-t ∧ (n-t).Prime := by
    rw [hW] at ht
    exact (mem_filter.mp ht).2
  have hsub : W ⊆ A := by
    intro t ht
    obtain ⟨h, hp⟩ := hw t ht
    exact (hk t (by omega)).mpr fun u hu _ => isolated_prime h hp (by omega) hu.ne
  rw [← hsum]
  constructor
  · intro h
    refine ⟨A \ W, sdiff_subset.trans ha, sdiff_disjoint, ?_, ?_⟩
    · intro t ht u hu hconf
      have hta := (mem_sdiff.mp ht).1
      have hun : u < n := hu.trans (mem_range.mp (ha hta))
      have hua : u ∉ A := fun h => hconf ((hk t (mem_range.mp (ha hta))).mp hta u hu h)
      rw [hk u hun] at hua
      push Not at hua
      obtain ⟨j, hj, hjA, hjb⟩ := hua
      refine ⟨j, mem_sdiff.mpr ⟨hjA, ?_⟩, hj, hjb⟩
      intro hjW
      exact hjb (isolated_prime (hw j hjW).1 (hw j hjW).2 hun hj.ne').symm
    · rw [add_comm, sum_sdiff hsub]
      exact h
  · rintro ⟨F, hf, hd, hcert, h⟩
    have hfa := certified_subset hk hf hcert
    rw [← sum_union hd.symm] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (union_subset hsub hfa)
      (fun _ _ _ => by positivity))

/- Transfer from counts over short prime intervals. The exponent 7/12
is strictly above 17/30. The input below is a weak consequence on the
natural-number scale of the short interval prime number theorem. See
Guth and Maynard, https://arxiv.org/abs/2405.20552. No analytic estimate
for primes is assumed for the results about exceptional density. -/
private lemma harmonic_window (k m : ℕ) :
    Real.log ((m : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
      ∑ t ∈ Ioc k m, (1 : ℝ) / t := by
  by_cases h : m ≤ k
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    exact sub_nonpos.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))
  have hkm : k ≤ m := by omega
  clear h
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have h : Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    rw [sum_Ioc_succ_top hkm, Nat.cast_succ]
    linarith

private lemma cutoff_log {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, (∀ d : ℕ, k < d → n^7 ≤ d^12) ∧
      Real.log ((k : ℝ) + 1) ≤ (7/12 : ℝ) * Real.log n + Real.log 2 := by
  have hex : ∃ a : ℕ, n^7 ≤ a^12 :=
    ⟨n, Nat.pow_le_pow_right (by omega) (by decide)⟩
  let a := Nat.find hex
  have ha : n^7 ≤ a^12 := Nat.find_spec hex
  have ha2 : 2 ≤ a := by
    by_contra! ha1
    have h := Nat.pow_le_pow_left (show a ≤ 1 by omega) 12
    exact (show ¬ (2 : ℕ)^7 ≤ 1^12 by decide) ((Nat.pow_le_pow_left hn 7).trans
      (ha.trans h))
  let k := a - 1
  have hk : 0 < k := by unfold k; omega
  have hpow : k^12 < n^7 := lt_of_not_ge (Nat.find_min hex
    (show k < a by unfold k; omega))
  refine ⟨k, fun d hd => ha.trans (Nat.pow_le_pow_left (show a ≤ d by unfold k at hd; omega) _), ?_⟩
  have hlog := Real.log_le_log (show (0 : ℝ) < (k : ℝ)^12 by positivity)
    (show (k : ℝ)^12 ≤ (n : ℝ)^7 by exact_mod_cast hpow.le)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hle : (k : ℝ) + 1 ≤ (k : ℝ) * 2 := by
    exact_mod_cast (show k+1 ≤ k*2 by omega)
  have hw := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by norm_num)] at hw
  norm_num at hlog
  linarith

private lemma useful_lengths {n k : ℕ} (hn : 2 ≤ n)
    (hlog : 120 * Real.log 6 ≤ Real.log n)
    (hk : Real.log ((k : ℝ) + 1) ≤ (7/12 : ℝ) * Real.log n + Real.log 2) :
    (2/5 : ℝ) * Real.log n ≤ 49/50 * ∑ t ∈ Ioc k (n/3), (1 : ℝ) / t := by
  have hcast : (n : ℝ) ≤ (((n / 3 : ℕ) : ℝ) + 1) * 3 := by
    exact_mod_cast (show n ≤ (n / 3 + 1) * 3 by omega)
  have hx := Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by positivity) (by norm_num)] at hx
  have h6 : Real.log 6 = Real.log 3 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  linarith [harmonic_window k (n/3), Real.log_natCast_nonneg n]

private lemma count_to_weight (k m : ℕ) (A : Finset ℕ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ d : ℕ, k < d → d ≤ m →
      (49/50 : ℝ) * d ≤ L * ((Ioc 0 d ∩ A).card : ℝ)) :
    (49/50 : ℝ) * (∑ t ∈ Ioc k m, (1 : ℝ) / t) ≤
      L * ∑ t ∈ A, (1 : ℝ) / t := by
  let f (d : ℕ) : ℝ := (if k < d then 49 / 50 else 0) - (if d ∈ A then L else 0)
  let w (d : ℕ) := (1 : ℝ) / (max d 1 : ℕ)
  have hw : Antitone w := by
    intro a b hab
    unfold w
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast max_le_max hab (le_refl 1))
  have hsum (d : ℕ) (hd : d ≤ m) : ∑ t ∈ Ioc 0 d, f t ≤ 0 := by
    have hfilter : (Ioc 0 d).filter (fun x => k < x) = Ioc k d := by
      ext t
      simp only [mem_filter, mem_Ioc]
      omega
    have hA : (Ioc 0 d).filter (fun t => t ∈ A) = Ioc 0 d ∩ A := by ext; simp
    unfold f
    rw [sum_sub_distrib, sub_nonpos, ← sum_filter, ← sum_filter, hfilter, hA,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ioc, mul_comm, mul_comm _ L]
    by_cases hkd : k < d
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le d k)
        (by norm_num : (0 : ℝ) ≤ 49/50)).trans (h d hkd hd)
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
      exact mul_nonneg hL (by positivity)
  have hh (D : ℕ) : ∑ t ∈ Ioc 0 D, (if t ≤ m then f t else 0) ≤ 0 := by
    have he : (Ioc 0 D).filter (fun t => t ≤ m) = Ioc 0 (min D m) := by
      ext; simp [and_assoc]
    rw [← sum_filter, he]
    exact hsum _ (min_le_right _ _)
  have hmain := abel_nonpos _ w hh hw (fun d => by unfold w; positivity) m
  have he (t : ℕ) (ht : t ∈ Ioc 0 m) :
      w t * (if t ≤ m then f t else 0) =
        (if k < t then (49 / 50 : ℝ) * (1 / t) else 0) -
        (if t ∈ A then L * (1 / t) else 0) := by
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp ht
    simp only [if_pos h₁, w, f, max_eq_left (show 1 ≤ t by omega)]
    split_ifs <;> ring
  have h₁ : (Ioc 0 m).filter (fun x => k < x) = Ioc k m := by
    ext t; simp only [mem_filter, mem_Ioc]; omega
  rw [sum_congr rfl he, sum_sub_distrib, sub_nonpos, ← sum_filter, ← sum_filter,
    h₁, ← mul_sum, ← mul_sum] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (fun _ ht => (mem_filter.mp ht).2) (fun _ _ _ => by positivity)) hL)

private lemma terminal_weight {n : ℕ} (hn : 2 ≤ n)
    (hlog : 120 * Real.log 6 ≤ Real.log n)
    (hc : ∀ d : ℕ, d ≤ n / 3 → n^7 ≤ d^12 →
      (49/50 : ℝ) * d ≤ Real.log n * (((Ioc (Nat.sqrt n) d).filter
        (fun t => (n-t).Prime)).card : ℝ)) :
    (2/5 : ℝ) ≤ ∑ t ∈ (Ioc (Nat.sqrt n) n).filter
      (fun t => t < n-t ∧ (n-t).Prime), (1 : ℝ) / t := by
  obtain ⟨k, hk, hkr⟩ := cutoff_log hn
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  apply le_of_mul_le_mul_right _ hl
  refine (useful_lengths hn hlog hkr).trans ?_
  rw [mul_comm _ (Real.log n)]
  refine count_to_weight k (n/3) _ _ hl.le ?_
  intro d hd hdn
  apply (hc d hdn (hk d hd)).trans
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hl.le
  intro t ht
  obtain ⟨ht, hpr⟩ := mem_filter.mp ht
  obtain ⟨hs, ht⟩ := mem_Ioc.mp ht
  exact mem_inter.mpr ⟨mem_Ioc.mpr (by omega),
    mem_filter.mpr ⟨mem_Ioc.mpr (by omega), by omega, hpr⟩⟩

private lemma prefix_plus_terminal {n : ℕ} (hn : 2 ≤ n) :
    (∑ t ∈ (Ioc 0 (Nat.sqrt n)).filter
      (fun t => ∀ p ∈ Nat.primesLE t, n % p ≠ t % p), (1 : ℝ) / t) +
    (∑ t ∈ (Ioc (Nat.sqrt n) n).filter
      (fun t => t < n-t ∧ (n-t).Prime), (1 : ℝ) / t) ≤ partialSum n := by
  let U := (Ioc 0 (Nat.sqrt n)).filter (fun t => ∀ p ∈ Nat.primesLE t, n % p ≠ t % p)
  let W := (Ioc (Nat.sqrt n) n).filter (fun t => t < n-t ∧ (n-t).Prime)
  have hd : Disjoint U W := by
    refine disjoint_left.mpr fun t hu hw => ?_
    exact (mem_Ioc.mp (mem_filter.mp hw).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hu).1).2
  change (∑ t ∈ U, (1 : ℝ) / t) + (∑ t ∈ W, (1 : ℝ) / t) ≤ _
  rw [← sum_union hd]
  apply forced_sum
  · intro t ht
    rcases mem_union.mp ht with hu | hw
    · exact prefix_range hn (mem_filter.mp hu).1
    · have ht1 := (mem_Ioc.mp (mem_filter.mp hw).1).1
      have ht2 := (mem_filter.mp hw).2.1
      omega
  · intro t ht p hp
    rcases mem_union.mp ht with hu | hw
    · exact (mem_filter.mp hu).2 p hp
    · obtain ⟨hlt, hpr⟩ := (mem_filter.mp hw).2
      obtain ⟨hle, hpp⟩ := Nat.mem_primesLE.mp hp
      intro he
      have hdv : p ∣ n-t := (Nat.modEq_iff_dvd' (by omega : t ≤ n)).mp he.symm
      have := (hpr.dvd_iff_eq hpp.ne_one).mp hdv
      omega

/-- An analytic input. A 98% lower estimate for primes on the stated
length scales, discarding the nearest floor(sqrt n) offsets. These scales
are deliberately inside the known short-interval asymptotic range. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, d ≤ n / 3 → n^7 ≤ d^12 →
    (49/50 : ℝ) * d ≤ Real.log n * (((Ioc (Nat.sqrt n) d).filter
      (fun t => (n-t).Prime)).card : ℝ)

/-- The remaining arithmetic input is confined to the sparse set proved
above. Certify enough weight off the terminal prime window by answering
every earlier gcd conflict with a still earlier conflict. The offset 0 is
allowed and has weight 0. No test on later neighbours is required. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∑ t ∈ (Ioc 0 (Nat.sqrt n)).filter
      (fun t => ∀ p ∈ Nat.primesLE t, n % p ≠ t % p), (1 : ℝ) / t) < 8/5 →
    let W := (Ioc (Nat.sqrt n) n).filter (fun t => t < n-t ∧ (n-t).Prime)
    ∃ F : Finset ℕ, F ⊆ range n ∧ Disjoint F W ∧
      (∀ t ∈ F, ∀ u < t, ¬Nat.Coprime (n-t) (n-u) →
        ∃ j ∈ F, j < u ∧ ¬Nat.Coprime (n-u) (n-j)) ∧
      (2 : ℝ) ≤ (∑ t ∈ W, (1 : ℝ) / t) + ∑ t ∈ F, (1 : ℝ) / t

theorem main : H1 → H2 → OMA.R_erdos_460_R1.H1 := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (120 * Real.log 6))
  refine ⟨N + M + L + 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  by_cases h : (∑ t ∈ (Ioc 0 (Nat.sqrt n)).filter
      (fun t => ∀ p ∈ Nat.primesLE t, n % p ≠ t % p), (1 : ℝ) / t) < 8/5
  · exact (terminal_certificate_iff hn2 2 _ rfl).mpr (hM n (by omega) h)
  · have hlog : 120 * Real.log 6 ≤ Real.log n :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (hL.le.trans (by exact_mod_cast (show L ≤ n by omega)))
    have hw := terminal_weight hn2 hlog (hN n (by omega))
    exact le_trans (by norm_num : (2 : ℝ) ≤ 8/5 + 2/5)
      ((add_le_add (le_of_not_gt h) hw).trans (prefix_plus_terminal hn2))

end OMA.R_erdos_460_R1_H1_R1
