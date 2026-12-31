import OMAStatements.S_mo_187396_c2

open OMA.S_mo_187396_c2

private theorem stepS (n : ℕ) (x : ℝ) :
    geomPartialSum (n + 1) x = geomPartialSum n x + x ^ (n + 1) := by
  exact Finset.sum_range_succ _ _

private theorem geomId (n : ℕ) (x : ℝ) :
    (1 - x) * geomPartialSum n x = 1 - x ^ (n + 1) := by
  induction n with
  | zero => simp [geomPartialSum]
  | succ n ih => rw [stepS, mul_add, ih, pow_succ x (n + 1)]; ring

private theorem posS (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 < geomPartialSum n x := by
  induction n with
  | zero => simp [geomPartialSum]
  | succ n ih => rw [stepS]; exact add_pos_of_pos_of_nonneg ih (pow_nonneg hx _)

private theorem monoS (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    geomPartialSum n x < geomPartialSum n y := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [stepS, geomPartialSum, Finset.sum_range_succ] using hxy
    | succ n =>
      rw [stepS (n+1) x, stepS (n+1) y]
      exact add_lt_add_of_lt_of_le (ih (by omega)) (pow_le_pow_left₀ hx hxy.le _)

private theorem edgeS (n : ℕ) :
    IsRoot n (((n : ℝ) + 1) / ((n : ℝ) + 2)) 1 := by
  have h0 : geomPartialSum n 0 = 1 := by
    induction n with
    | zero => simp [geomPartialSum]
    | succ n ih => simp [stepS, ih]
  have h1 : geomPartialSum n 1 = (n : ℝ) + 1 := by simp [geomPartialSum]
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold IsRoot
  rw [sub_self, h0, h1]
  field_simp
  ring

private theorem lowerChord (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ 1-a)
    (hab : 1-a ≤ a) :
    (1 + (n : ℝ)*(1-a)) * geomPartialSum n a ≥
    (1 + (n : ℝ)*a) * geomPartialSum n (1-a) := by
  have hd (i : ℕ) (hi : 1 ≤ i) :
      a^(i+1) - (1-a)^(i+1) ≤ a^i - (1-a)^i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab j)
      (mul_nonneg ha hb)
    rw [pow_succ a (j+1), pow_succ (1-a) (j+1), pow_succ a j, pow_succ (1-a) j]
    linarith only [h]
  have hs : geomPartialSum n a - geomPartialSum n (1-a) ≥
      (n : ℝ)*(a^(n+1)-(1-a)^(n+1)) := by
    induction n with
    | zero => simp [geomPartialSum]
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_left (hd (n+1) (by omega)) (Nat.cast_nonneg n)
      rw [stepS, stepS, Nat.cast_succ]
      linarith only [ih, h, hd (n+1) (by omega)]
  have h1 := congrArg (fun z : ℝ => (n : ℝ)*z) (geomId n a)
  have h2 := congrArg (fun z : ℝ => (n : ℝ)*z) (geomId n (1-a))
  simp only [sub_sub_cancel] at h2
  linarith only [hs, h1, h2]

private theorem upperTangent (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ 1-a) :
    (2 + ((n : ℝ)+1)*(1-a)) * geomPartialSum n a ≤
    ((n : ℝ)+1)*(1+a) * geomPartialSum n (1-a) := by
  have hg : 1+(1-a) ≤ geomPartialSum n (1-a) := by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [stepS, geomPartialSum, Finset.sum_range_succ]
      | succ n =>
        rw [stepS]
        exact ih (by omega) |>.trans (le_add_of_nonneg_right (pow_nonneg hb _))
  have hpair (i : ℕ) (hi : i ∈ Finset.range (n+1)) : a^i + a^(n-i) ≤ 1 + a^n := by
    have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha (by linarith) (n := i)))
      (sub_nonneg.mpr (pow_le_one₀ ha (by linarith) (n := n-i)))
    have hh : i + (n-i) = n := by have := Finset.mem_range.mp hi; omega
    have hm : a^i * a^(n-i) = a^n := by rw [← pow_add, hh]
    linarith only [h, hm]
  have hs := Finset.sum_le_sum hpair
  have hr : (∑ i ∈ Finset.range (n+1), a^(n-i)) = geomPartialSum n a := by
    simpa [geomPartialSum] using Finset.sum_range_reflect (fun i : ℕ => a^i) (n+1)
  rw [Finset.sum_add_distrib, hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hs
  change geomPartialSum n a + geomPartialSum n a ≤ _ at hs
  have h := congrArg (fun z : ℝ => ((n : ℝ)+1)*z) (geomId n a)
  rw [pow_succ a n] at h
  have hp : a^n ≤ a := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ]
    exact mul_le_of_le_one_left ha (pow_le_one₀ ha (by linarith))
  have hp' := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ)+1) hb)
  have hg' := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ)+1) (by linarith : 0 ≤ 1+a))
  linarith only [hs, h, hp', hg']

private theorem rootExists (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1/2 ≤ p)
    (hq : p ≤ ((n : ℝ)+1)/((n : ℝ)+2)) :
    ∃ t ∈ Set.Icc (1/2 : ℝ) 1, IsRoot n p t := by
  let f := fun t : ℝ => (1-p)*geomPartialSum n t - p*geomPartialSum n (1-t)
  have hc : Continuous f := by unfold f geomPartialSum; fun_prop
  have hl : f (1/2) ≤ 0 := by
    dsimp [f]
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    have hs := posS n (1/2) (by norm_num)
    nlinarith
  have hu : 0 ≤ f 1 := by
    have h := edgeS n
    unfold IsRoot at h
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hq 1)
      (posS n 1 (by norm_num)).le
    have h₀ := mul_le_mul_of_nonneg_right hq (posS n (1-1) (by norm_num)).le
    change 0 ≤ (1-p)*geomPartialSum n 1 - p*geomPartialSum n (1-1)
    exact sub_nonneg.mpr (h₀.trans (h.symm.le.trans h₁))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f (1/2)) (f 1) from ⟨hl, hu⟩)
  exact ⟨t, ht, sub_eq_zero.mp he⟩

private theorem rootsOrder (n : ℕ) (hn : 1 ≤ n) (p q t u : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hpq : p ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : IsRoot n p t) (hs : IsRoot n q u) :
    t ≤ u ∧ (p < q → t < u) := by
  have aux : u ≤ t → q ≤ p ∧ (u < t → q < p) := by
    intro hut
    have ha : geomPartialSum n u ≤ geomPartialSum n t :=
      hut.eq_or_lt.elim (fun h => by rw [h]) (fun h => (monoS n hn hu h).le)
    have hb : geomPartialSum n (1-t) ≤ geomPartialSum n (1-u) :=
      hut.eq_or_lt.elim (fun h => by rw [h]) (fun h => (monoS n hn (sub_nonneg.mpr ht') (by linarith)).le)
    unfold IsRoot at hr hs
    have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)
    have h₂ := mul_le_mul_of_nonneg_left hb hp.le
    have hsum := add_pos (posS n u hu) (posS n (1-u) (sub_nonneg.mpr hu'))
    have hd : (q-p)*(geomPartialSum n u + geomPartialSum n (1-u)) ≤ 0 := by
      linarith only [h₁, h₂, hr, hs]
    refine ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left hd hsum), fun hut' => ?_⟩
    have hs₁ := mul_lt_mul_of_pos_left (monoS n hn hu hut') (sub_pos.mpr hp')
    have hd' : (q-p)*(geomPartialSum n u + geomPartialSum n (1-u)) < 0 := by
      linarith only [hs₁, h₂, hr, hs]
    exact sub_neg.mp (neg_of_mul_neg_left hd' hsum.le)
  exact ⟨le_of_not_gt (fun h => (not_lt_of_ge hpq) ((aux h.le).2 h)),
    fun h => lt_of_not_ge (fun h' => (not_le_of_gt h) (aux h').1)⟩

theorem OMA.solution : type_of% @OMA.S_mo_187396_c2.main := by
  have hhalf (n : ℕ) : IsRoot n (1/2) (1/2) := by
    unfold IsRoot
    norm_num
  have hpOne (n : ℕ) (p : ℝ) (h : p ≤ ((n : ℝ)+1)/((n : ℝ)+2)) : p < 1 := by
    apply lt_of_le_of_lt h
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  refine ⟨?_, ?_, ?_, fun n _ => ⟨hhalf n, edgeS n⟩, ?_, ?_⟩
  · intro n hn p hp hq
    obtain ⟨t, ht, hr⟩ := rootExists n hn p hp hq
    have ht₀ : 0 ≤ t := by linarith [ht.1]
    refine ⟨t, ⟨ht₀, ht.2, hr⟩, ?_⟩
    rintro u ⟨hu, hu', hs⟩
    have h := hpOne n p hq
    exact le_antisymm (rootsOrder n hn p p u t (by linarith) h le_rfl hu hu' ht₀ ht.2 hs hr).1
      (rootsOrder n hn p p t u (by linarith) h le_rfl ht₀ ht.2 hu hu' hr hs).1
  · intro n hn p t hp hq ht ht' hr
    have hmid := (rootsOrder n hn (1/2) p (1/2) t (by norm_num) (by norm_num)
      hp (by norm_num) (by norm_num) ht ht' (hhalf n) hr).1
    have hab : 1-t ≤ t := by linarith
    have hb : 0 ≤ 1-t := by linarith
    have hsum := add_pos (posS n t ht) (posS n (1-t) hb)
    have hid := geomId n t
    have hid' := geomId n (1-t)
    rw [sub_sub_cancel] at hid'
    have hc := lowerChord n t ht hb hab
    have hu := upperTangent n hn t ht hb
    have hpow := pow_le_pow_left₀ hb hab (n+1)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold IsRoot at hr
    refine ⟨?_, sub_le_iff_le_add.mpr ((div_le_iff₀ (by positivity)).2 ?_), (le_div_iff₀ hn').2 ?_⟩
    · apply sub_nonneg.mp
      apply (mul_nonneg_iff_of_pos_right hsum).mp
      linarith only [hr, hid, hid', hpow]
    · have hh : (2*((n : ℝ)+2)*p-(1+t)*((n : ℝ)+1)) *
          (geomPartialSum n t+geomPartialSum n (1-t)) ≤ 0 := by
        linarith only [hu, congrArg (fun x : ℝ => 2*((n : ℝ)+2)*x) hr]
      have hh' := nonpos_of_mul_nonpos_left hh hsum
      linarith
    · have hh : (((n : ℝ)*t+1)-((n : ℝ)+2)*p) *
          (geomPartialSum n t+geomPartialSum n (1-t)) ≤ 0 := by
        linarith only [hc, congrArg (fun x : ℝ => ((n : ℝ)+2)*x) hr]
      have hh' := nonpos_of_mul_nonpos_left hh hsum
      linarith
  · intro n hn p q t u hp hpq hq ht ht' hr hu hu' hs
    exact (rootsOrder n hn p q t u (by linarith) (hpOne n p (hpq.le.trans hq))
      hpq.le ht ht' hu hu' hr hs).2 hpq
  · intro p hp hq
    refine ⟨by linarith, by linarith, ?_⟩
    simp [IsRoot, geomPartialSum, Finset.sum_range_succ]
    ring
  · intro p hp hq
    obtain ⟨t, ht, hr⟩ := rootExists 2 (by norm_num) p hp.le (by norm_num; exact hq)
    have he : (1-2*p)*t^2 + (1+2*p)*t + 1-4*p = 0 := by
      simp [IsRoot, geomPartialSum, Finset.sum_range_succ] at hr
      linarith only [hr]
    have hd : -3+28*p-28*p^2 = (2*p+1-(4*p-2)*t)^2 := by
      have hh := congrArg (fun x : ℝ => 4*(2*p-1)*x) he
      linarith only [hh]
    have hs : 0 ≤ 2*p+1-(4*p-2)*t := by
      have hh := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4*p-2 by linarith)
      linarith
    have ht' : (2*p+1-Real.sqrt (-3+28*p-28*p^2))/(4*p-2) = t := by
      rw [hd, Real.sqrt_sq hs]
      apply (div_eq_iff (by linarith : 4*p-2 ≠ 0)).2
      ring
    dsimp only
    rw [ht']
    exact ⟨by linarith [ht.1], ht.2, hr⟩
