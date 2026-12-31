import OMAStatements.S_oeis_a221686

namespace OMA.S_oeis_a221686

open PowerSeries Finset



/-- The values u and v differ by 2 or more (a bad pair: they do not differ by 1 or less). -/
def bad (u v : ℕ) : Prop := u + 2 ≤ v ∨ v + 2 ≤ u

instance (u v : ℕ) : Decidable (bad u v) := by unfold bad; infer_instance

theorem bad_comm (u v : ℕ) : bad u v ↔ bad v u := by unfold bad; omega

set_option maxHeartbeats 900000 in
theorem good_iff (x : Fin 7 → ℕ) : good x ↔
    ¬ (bad (x 2) (x 3) ∧ bad (x 3) (x 4)) ∧
    (¬ (bad (x 1) (x 2) ∧ bad (x 2) (x 3)) ∧ ¬ bad (x 0) (x 1)) ∧
    (¬ (bad (x 3) (x 4) ∧ bad (x 4) (x 5)) ∧ ¬ bad (x 5) (x 6)) := by
  simp [good,Fin.forall_fin_succ,Fin.exists_fin_succ,bad]
  omega

def T (n : ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)) :=
  ((range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)) ×ˢ range (n + 1) ×ˢ
    (range (n + 1) ×ˢ range (n + 1))).filter fun t =>
      ¬ (bad t.1.1 t.1.2.1 ∧ bad t.1.2.1 t.1.2.2) ∧
      (¬ (bad t.2.1 t.1.1 ∧ bad t.1.1 t.1.2.1) ∧ ¬ bad 0 t.2.1) ∧
      (¬ (bad t.1.2.1 t.1.2.2 ∧ bad t.1.2.2 t.2.2.1) ∧ ¬ bad t.2.2.1 t.2.2.2)

/-- The array of a tuple of T. -/
def ψ (t : (ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)) : Fin 7 → ℕ :=
  ![0, t.2.1, t.1.1, t.1.2.1, t.1.2.2, t.2.2.1, t.2.2.2]

def back (x : Fin 7 → ℕ) := ((x 2,x 3,x 4),x 1,(x 5,x 6))

theorem ψ_inj : Function.Injective ψ :=
  Function.LeftInverse.injective (g := back) (by intro x; rfl)

theorem set_eq (n : ℕ) :
    {x : Fin 7 → ℕ | x 0 = 0 ∧ (∀ i, x i ≤ n) ∧ good x} = ψ '' (T n : Set _) := by
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_image,mem_coe]
  constructor
  · intro h
    refine ⟨back x,?_,?_⟩
    · simp [T,back,good_iff,Fin.forall_fin_succ] at h ⊢
      grind
    · funext j; fin_cases j <;> first | rfl | exact h.1.symm
  · rintro ⟨y,hy,rfl⟩
    simp [T,ψ,good_iff,Fin.forall_fin_succ] at hy ⊢
    grind

theorem a_eq (n : ℕ) : a n = (T n).card := by
  unfold a
  rw [set_eq, Set.ncard_image_of_injective _ ψ_inj, Set.ncard_coe_finset]

/-- The number of values in 0..n whose pair with y is not bad. -/
def f (n y : ℕ) : ℕ := ((range (n + 1)).filter fun w => ¬ bad w y).card

/-- F = the sum of f over 0..n. -/
def F (n : ℕ) : ℤ := ∑ y ∈ range (n + 1), (f n y : ℤ)

/-- D(y) = the sum of f over the bad partners of y. -/
def D (n y : ℕ) : ℤ := ∑ w ∈ range (n + 1), if bad w y then (f n w : ℤ) else 0

/-- The indicator of the values x1 whose pair with x0 = 0 is not bad. -/
def gz (y : ℕ) : ℤ := if ¬ bad 0 y then 1 else 0

/-- G = the sum of gz over 0..n. -/
def G (n : ℕ) : ℤ := ∑ y ∈ range (n + 1), gz y

/-- E(y) = the sum of gz over the bad partners of y. -/
def E (n y : ℕ) : ℤ := ∑ w ∈ range (n + 1), if bad w y then gz w else 0

/-- The completions x1 of (u, v) = (x2, x3) on the left, with x0 = 0. -/
def Lc (n u v : ℕ) : ℕ :=
  ((range (n + 1)).filter fun x1 => ¬ (bad x1 u ∧ bad u v) ∧ ¬ bad 0 x1).card

theorem Lc_int (n u v : ℕ) : (Lc n u v : ℤ) = G n - if bad u v then E n u else 0 := by
  unfold Lc G E gz
  rw [card_filter]
  push_cast
  by_cases h : bad u v
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun x1 _ => ?_)
    by_cases h1 : bad x1 u <;> by_cases h0 : bad 0 x1 <;> simp [h, h1, h0]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun x1 _ => ?_)
    simp [h]

/-- The completions (r1, r2) of (u, v) on the right. -/
def Rt (n u v : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun r => ¬ (bad u v ∧ bad v r.1) ∧ ¬ bad r.1 r.2).card

theorem Rt_int (n u v : ℕ) : (Rt n u v : ℤ) = F n - if bad u v then D n v else 0 := by
  have hR : Rt n u v = ∑ r1 ∈ range (n + 1), if ¬ (bad u v ∧ bad v r1) then f n r1 else 0 := by
    unfold Rt f
    rw [card_filter, sum_product]
    refine sum_congr rfl (fun r1 _ => ?_)
    by_cases h : ¬ (bad u v ∧ bad v r1)
    · rw [if_pos h, card_filter]
      refine sum_congr rfl (fun r2 _ => ?_)
      simp only [h, not_false_eq_true, true_and, bad_comm r1 r2]
    · rw [if_neg h]
      simp [h]
  rw [hR]
  push_cast
  unfold F D
  by_cases h : bad u v
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun r1 _ => ?_)
    by_cases h1 : bad v r1 <;> simp [h, h1, bad_comm r1 v]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun r1 _ => ?_)
    simp [h]

/-- P(z) = the sum over y of (F - [bad y z] D(y)). -/
def P (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), (F n - if bad y z then D n y else 0)

/-- Q(z) = the sum over the bad partners y of z of (F - D(y)). -/
def Q (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), if bad y z then F n - D n y else 0

/-- PL(z) = the sum over y of (G - [bad y z] E(y)). -/
def PL (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), (G n - if bad y z then E n y else 0)

/-- QL(z) = the sum over the bad partners y of z of (G - E(y)). -/
def QL (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), if bad y z then G n - E n y else 0

theorem card_T (n : ℕ) : (T n).card = ∑ m ∈ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1),
    if ¬ (bad m.1 m.2.1 ∧ bad m.2.1 m.2.2) then Lc n m.1 m.2.1 * Rt n m.2.1 m.2.2 else 0 := by
  unfold T
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun m _ => ?_)
  by_cases hP : ¬ (bad m.1 m.2.1 ∧ bad m.2.1 m.2.2)
  · rw [if_pos hP]
    unfold Lc Rt
    rw [card_filter, card_filter, sum_mul_sum, sum_product]
    refine sum_congr rfl (fun l _ => sum_congr rfl (fun r _ => ?_))
    simp only [hP, true_and]
    split_ifs <;> simp_all
  · rw [if_neg hP]
    simp [hP]

theorem a_sum (n : ℕ) : (a n : ℤ) = ∑ z ∈ range (n + 1), (PL n z * P n z - QL n z * Q n z) := by
  rw [a_eq, card_T]
  push_cast
  simp only [Lc_int, Rt_int]
  rw [sum_product]
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  have hpt : ∀ y w : ℕ, (if ¬ (bad y z ∧ bad z w) then
      (G n - if bad y z then E n y else 0) * (F n - if bad z w then D n w else 0) else 0) =
      (G n - if bad y z then E n y else 0) * (F n - if bad w z then D n w else 0) -
      (if bad y z then G n - E n y else 0) * (if bad w z then F n - D n w else 0) := by
    intro y w
    have hc : bad w z ↔ bad z w := bad_comm w z
    by_cases hA : bad y z <;> by_cases hB : bad z w <;> simp [hA, hB, hc]
  simp only [hpt, sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum]
  rfl

theorem csum (n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ∑ y ∈ range (n + 1), (if ¬ bad y z then g y else 0) =
      (if 0 < z then g (z - 1) else 0) + g z + (if z < n then g (z + 1) else 0) := by
  have h1 : ∀ y, (if ¬ bad y z then g y else 0) = (if y = z - 1 ∧ 0 < z then g y else 0) +
      (if y = z then g y else 0) + (if y = z + 1 then g y else 0) := by
    intro y
    by_cases ha : y = z + 1
    · have hb : ¬ (y = z - 1 ∧ 0 < z) := by omega
      have hb' : ¬ y = z := by omega
      have hc : ¬ bad y z := by unfold bad; omega
      rw [if_pos hc, if_neg hb, if_neg hb', if_pos ha, zero_add, zero_add]
    · by_cases hb : y = z - 1 ∧ 0 < z
      · have hb' : ¬ y = z := by omega
        have hc : ¬ bad y z := by unfold bad; omega
        rw [if_pos hc, if_pos hb, if_neg hb', if_neg ha, add_zero, add_zero]
      · by_cases hb' : y = z
        · have hc : ¬ bad y z := by unfold bad; omega
          rw [if_pos hc, if_neg hb, if_pos hb', if_neg ha, zero_add, add_zero]
        · have hc : bad y z := by unfold bad; omega
          rw [if_neg (not_not_intro hc), if_neg hb, if_neg hb', if_neg ha, add_zero, add_zero]
  rw [sum_congr rfl (fun y _ => h1 y), sum_add_distrib, sum_add_distrib]
  congr 1
  congr 1
  · by_cases hz0 : 0 < z
    · rw [if_pos hz0]
      have : ∀ y, (if y = z - 1 ∧ 0 < z then g y else 0) = (if y = z - 1 then g y else 0) := by
        intro y
        simp only [hz0, and_true]
      rw [sum_congr rfl (fun y _ => this y), sum_ite_eq', if_pos (mem_range.2 (by omega))]
    · rw [if_neg hz0]
      refine sum_eq_zero (fun y _ => ?_)
      rw [if_neg (by omega)]
  · rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  · rw [sum_ite_eq']
    by_cases h : z < n
    · rw [if_pos (mem_range.2 (by omega)), if_pos h]
    · rw [if_neg (by rw [mem_range]; omega), if_neg h]

theorem bsum (n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ∑ y ∈ range (n + 1), (if bad y z then g y else 0) =
      (∑ y ∈ range (n + 1), g y) -
        ((if 0 < z then g (z - 1) else 0) + g z + (if z < n then g (z + 1) else 0)) := by
  rw [← csum n g z hz, ← sum_sub_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases h : bad y z <;> simp [h]

theorem totb (n : ℕ) (g : ℕ → ℤ) :
    ∑ z ∈ range (n + 1), ∑ y ∈ range (n + 1), (if bad y z then g y else 0) =
      (n - 2) * (∑ y ∈ range (n + 1), g y) + g 0 + g n := by
  rw [sum_congr rfl (fun z hz => bsum n g z (Nat.lt_succ_iff.1 (mem_range.1 hz))),
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_add_distrib]
  have h1 : ∑ z ∈ range (n + 1), (if 0 < z then g (z - 1) else 0) =
      (∑ y ∈ range (n + 1), g y) - g n := by
    rw [sum_range_succ', sum_range_succ, if_neg (lt_irrefl 0), add_zero]
    simp
  have h2 : ∑ z ∈ range (n + 1), (if z < n then g (z + 1) else 0) =
      (∑ y ∈ range (n + 1), g y) - g 0 := by
    rw [sum_range_succ, if_neg (lt_irrefl n), add_zero,
      sum_congr rfl (fun z hz => if_pos (mem_range.1 hz)), sum_range_succ' (fun y => g y) n]
    ring
  rw [h1, h2]
  push_cast
  ring

theorem f_val (n y : ℕ) (hy : y ≤ n) : (f n y : ℤ) = 1 + (if 0 < y then 1 else 0) + (if y < n then 1 else 0) := by
  have h := csum n (fun _ => 1) y hy
  unfold f
  rw [card_filter]
  push_cast
  rw [h]
  split_ifs <;> ring

theorem F_val (n : ℕ) : F n = 3 * n + 1 := by
  unfold F
  rw [sum_congr rfl (fun y hy => f_val n y (Nat.lt_succ_iff.1 (mem_range.1 hy)))]
  have h1 : ∑ y ∈ range (n + 1), (if 0 < y then (1 : ℤ) else 0) = n := by
    rw [sum_range_succ']
    simp
  have h2 : ∑ y ∈ range (n + 1), (if y < n then (1 : ℤ) else 0) = n := by
    rw [sum_range_succ, if_neg (lt_irrefl n), add_zero,
      sum_congr rfl (fun y hy => if_pos (mem_range.1 hy))]
    simp
  simp only [sum_add_distrib, sum_sub_distrib, h1, h2, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem D_val (n y : ℕ) (hy : y ≤ n) :
    D n y = F n - ((if 0 < y then (f n (y - 1) : ℤ) else 0) + (f n y : ℤ) +
      (if y < n then (f n (y + 1) : ℤ) else 0)) :=
  bsum n (fun w => (f n w : ℤ)) y hy

theorem TD_val (n : ℕ) : ∑ y ∈ range (n + 1), D n y = (n - 2) * F n + f n 0 + f n n := by
  unfold D F
  exact totb n (fun w => (f n w : ℤ))

theorem gz_val (y : ℕ) : gz y = if y ≤ 1 then 1 else 0 := by
  unfold gz
  by_cases h : y ≤ 1
  · rw [if_pos h, if_pos (show ¬ bad 0 y by unfold bad; omega)]
  · rw [if_neg h, if_neg (not_not_intro (show bad 0 y by unfold bad; omega))]

theorem G_val (n : ℕ) (hn : 1 ≤ n) : G n = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold G
  rw [sum_range_succ', sum_range_succ']
  simp only [gz_val]
  rw [sum_congr rfl (fun i _ => if_neg (by omega))]
  simp

theorem E_val (n y : ℕ) (hy : y ≤ n) :
    E n y = G n - ((if 0 < y then gz (y - 1) else 0) + gz y + (if y < n then gz (y + 1) else 0)) :=
  bsum n gz y hy

theorem TE_val (n : ℕ) : ∑ y ∈ range (n + 1), E n y = (n - 2) * G n + gz 0 + gz n := by
  unfold E G
  exact totb n gz

theorem P_val (n z : ℕ) (hz : z ≤ n) : P n z = (n + 1) * F n -
    ((∑ y ∈ range (n + 1), D n y) - ((if 0 < z then D n (z - 1) else 0) + D n z +
      (if z < n then D n (z + 1) else 0))) := by
  unfold P
  rw [sum_sub_distrib, bsum n (D n) z hz, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem Q_val (n z : ℕ) (hz : z ≤ n) : Q n z = ((n + 1) * F n - ∑ y ∈ range (n + 1), D n y) -
    ((if 0 < z then F n - D n (z - 1) else 0) + (F n - D n z) +
      (if z < n then F n - D n (z + 1) else 0)) := by
  unfold Q
  rw [bsum n (fun y => F n - D n y) z hz, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem PL_val (n z : ℕ) (hz : z ≤ n) : PL n z = (n + 1) * G n -
    ((∑ y ∈ range (n + 1), E n y) - ((if 0 < z then E n (z - 1) else 0) + E n z +
      (if z < n then E n (z + 1) else 0))) := by
  unfold PL
  rw [sum_sub_distrib, bsum n (E n) z hz, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem QL_val (n z : ℕ) (hz : z ≤ n) : QL n z = ((n + 1) * G n - ∑ y ∈ range (n + 1), E n y) -
    ((if 0 < z then G n - E n (z - 1) else 0) + (G n - E n z) +
      (if z < n then G n - E n (z + 1) else 0)) := by
  unfold QL
  rw [bsum n (fun y => G n - E n y) z hz, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem mid (m zz : ℕ) (h1 : 4 ≤ zz) (h2 : zz ≤ m + 4) :
    PL (m + 7) zz * P (m + 7) zz - QL (m + 7) zz * Q (m + 7) zz = 153 * (m : ℤ) + 936 := by
  simp (disch := omega) only [PL_val, QL_val, P_val, Q_val, D_val, f_val, F_val, gz_val, G_val, E_val, TD_val, TE_val, if_pos, if_neg]
  push_cast
  ring

/-- The closed form for n >= 7. -/
theorem a_big (m : ℕ) : (a (m + 7) : ℤ) = 153 * ((m + 7 : ℕ) : ℤ) ^ 2 - 213 * ((m + 7 : ℕ) : ℤ) + 96 := by
  rw [a_sum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
  have hmid : ∀ i ∈ range (m + 1),
      PL (m + 7) (i + 1 + 1 + 1 + 1) * P (m + 7) (i + 1 + 1 + 1 + 1) - QL (m + 7) (i + 1 + 1 + 1 + 1) * Q (m + 7) (i + 1 + 1 + 1 + 1) = 153 * (m : ℤ) + 936 := by
    intro i hi
    rw [mem_range] at hi
    exact mid m (i + 1 + 1 + 1 + 1) (by omega) (by omega)
  rw [sum_congr rfl hmid, sum_const, card_range, nsmul_eq_mul]
  simp (disch := omega) only [PL_val, QL_val, P_val, Q_val, D_val, f_val, F_val, gz_val, G_val, E_val, TD_val, TE_val, if_pos, if_neg]
  push_cast
  ring

set_option maxHeartbeats 1300000 in
theorem small : (a 1 : ℤ) = 64 ∧ (a 2 : ℤ) = 320 ∧ (a 3 : ℤ) = 844 ∧ (a 4 : ℤ) = 1692 ∧ (a 5 : ℤ) = 2856 ∧ (a 6 : ℤ) = 4326 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> rw [a_sum] <;>
    simp only [sum_range_succ, sum_range_zero] <;>
    simp (disch := omega) only [PL_val, QL_val, P_val, Q_val, D_val, f_val, F_val, gz_val, G_val, E_val, TD_val, TE_val, if_pos, if_neg] <;>
    norm_num

theorem a_poly (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 153 * (n : ℤ) ^ 2 - 213 * (n : ℤ) + 96 := by
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := small
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | h
  · rw [v4]; norm_num
  · rw [v5]; norm_num
  · rw [v6]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    exact a_big m

end OMA.S_oeis_a221686

open PowerSeries OMA.S_oeis_a221686 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221686.main := by
  have h := a_poly
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := small
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|n) <;>
      simp (disch := omega) [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4,h] <;>
      ring
  · intro n p
    simp (disch := omega) only [h,Nat.cast_sub,Nat.cast_ofNat]
    ring
