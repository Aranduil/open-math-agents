import OMAStatements.S_oeis_a221577
-- Credit: @yongukpark

namespace OMA.S_oeis_a221577

open PowerSeries Finset



/-- The values u and v differ by exactly 1. -/
def adj (u v : ℕ) : Prop := u = v + 1 ∨ v = u + 1

instance (u v : ℕ) : Decidable (adj u v) := by unfold adj; infer_instance

theorem adj_comm (u v : ℕ) : adj u v ↔ adj v u := by unfold adj; omega

set_option maxHeartbeats 1400000 in
theorem good_iff (x : Fin 7 → ℕ) : good x ↔
    ¬ (adj (x 2) (x 3) ∧ adj (x 3) (x 4)) ∧
    (¬ (adj (x 1) (x 2) ∧ adj (x 2) (x 3)) ∧ ¬ adj (x 0) (x 1)) ∧
    (¬ (adj (x 3) (x 4) ∧ adj (x 4) (x 5)) ∧ ¬ adj (x 5) (x 6)) := by
  simp [good,Fin.forall_fin_succ,Fin.exists_fin_succ,adj]
  grind

def T (n : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)) ×ˢ (range (n + 1) ×ˢ range (n + 1)) ×ˢ
    (range (n + 1) ×ˢ range (n + 1))).filter fun t =>
      ¬ (adj t.1.1 t.1.2.1 ∧ adj t.1.2.1 t.1.2.2) ∧
      (¬ (adj t.2.1.1 t.1.1 ∧ adj t.1.1 t.1.2.1) ∧ ¬ adj t.2.1.2 t.2.1.1) ∧
      (¬ (adj t.1.2.1 t.1.2.2 ∧ adj t.1.2.2 t.2.2.1) ∧ ¬ adj t.2.2.1 t.2.2.2)

/-- The array of a tuple of T. -/
def ψ (t : (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Fin 7 → ℕ :=
  ![t.2.1.2, t.2.1.1, t.1.1, t.1.2.1, t.1.2.2, t.2.2.1, t.2.2.2]

def back (x : Fin 7 → ℕ) := ((x 2,x 3,x 4),(x 1, x 0),(x 5,x 6))

theorem ψ_inj : Function.Injective ψ :=
  Function.LeftInverse.injective (g := back) (by intro x; rfl)

theorem set_eq (n : ℕ) : {x : Fin 7 → ℕ | (∀ i, x i ≤ n) ∧ good x} = ψ '' (T n : Set _) := by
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

/-- The number of values in 0..n not adjacent to y. -/
def f (n y : ℕ) : ℕ := ((range (n + 1)).filter fun w => ¬ adj w y).card

/-- The completions (x1, x0) of (x2, x3) on the left. -/
def L (n x2 x3 : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun l => ¬ (adj l.1 x2 ∧ adj x2 x3) ∧ ¬ adj l.2 l.1).card

/-- The completions (x5, x6) of (x3, x4) on the right. -/
def Rt (n x3 x4 : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun r => ¬ (adj x3 x4 ∧ adj x4 r.1) ∧ ¬ adj r.1 r.2).card

theorem card_T (n : ℕ) : (T n).card = ∑ m ∈ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1),
    if ¬ (adj m.1 m.2.1 ∧ adj m.2.1 m.2.2) then L n m.1 m.2.1 * Rt n m.2.1 m.2.2 else 0 := by
  unfold T
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun m _ => ?_)
  by_cases hP : ¬ (adj m.1 m.2.1 ∧ adj m.2.1 m.2.2)
  · rw [if_pos hP]
    unfold L Rt
    rw [card_filter, card_filter, sum_mul_sum, sum_product]
    refine sum_congr rfl (fun l _ => sum_congr rfl (fun r _ => ?_))
    simp only [hP, true_and]
    split_ifs <;> simp_all
  · rw [if_neg hP]
    simp [hP]

theorem L_eq (n x2 x3 : ℕ) :
    L n x2 x3 = ∑ x1 ∈ range (n + 1), if ¬ (adj x1 x2 ∧ adj x2 x3) then f n x1 else 0 := by
  unfold L f
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun x1 _ => ?_)
  by_cases h : ¬ (adj x1 x2 ∧ adj x2 x3)
  · rw [if_pos h, card_filter]
    refine sum_congr rfl (fun x0 _ => ?_)
    simp only [h, not_false_eq_true, true_and]
  · rw [if_neg h]
    simp [h]

theorem Rt_eq (n x3 x4 : ℕ) :
    Rt n x3 x4 = ∑ x5 ∈ range (n + 1), if ¬ (adj x3 x4 ∧ adj x4 x5) then f n x5 else 0 := by
  unfold Rt f
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun x5 _ => ?_)
  by_cases h : ¬ (adj x3 x4 ∧ adj x4 x5)
  · rw [if_pos h, card_filter]
    refine sum_congr rfl (fun x6 _ => ?_)
    simp only [h, not_false_eq_true, true_and, adj_comm x5 x6]
  · rw [if_neg h]
    simp [h]

/-- F = the sum of f over 0..n. -/
def F (n : ℕ) : ℤ := ∑ y ∈ range (n + 1), (f n y : ℤ)

/-- D(y) = the sum of f over the values adjacent to y. -/
def D (n y : ℕ) : ℤ := ∑ w ∈ range (n + 1), if adj w y then (f n w : ℤ) else 0

theorem L_int (n x2 x3 : ℕ) : (L n x2 x3 : ℤ) = F n - if adj x2 x3 then D n x2 else 0 := by
  rw [L_eq]
  push_cast
  unfold F D
  by_cases h : adj x2 x3
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun x1 _ => ?_)
    by_cases h1 : adj x1 x2 <;> simp [h, h1]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun x1 _ => ?_)
    simp [h]

theorem Rt_int (n x3 x4 : ℕ) : (Rt n x3 x4 : ℤ) = F n - if adj x3 x4 then D n x4 else 0 := by
  rw [Rt_eq]
  push_cast
  unfold F D
  by_cases h : adj x3 x4
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun x5 _ => ?_)
    by_cases h1 : adj x4 x5 <;> simp [h, h1, adj_comm x5 x4]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun x5 _ => ?_)
    simp [h]

/-- P(z) = the sum over y of the left completions of (y, z). -/
def P (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), (F n - if adj y z then D n y else 0)

/-- Q(z) = the same sum over the y adjacent to z only, with y adjacent to z. -/
def Q (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), if adj y z then F n - D n y else 0

theorem a_sum (n : ℕ) : (a n : ℤ) = ∑ z ∈ range (n + 1), (P n z * P n z - Q n z * Q n z) := by
  rw [a_eq, card_T]
  push_cast
  simp only [L_int, Rt_int]
  rw [sum_product]
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  have hpt : ∀ y w : ℕ, (if ¬ (adj y z ∧ adj z w) then
      (F n - if adj y z then D n y else 0) * (F n - if adj z w then D n w else 0) else 0) =
      (F n - if adj y z then D n y else 0) * (F n - if adj w z then D n w else 0) -
      (if adj y z then F n - D n y else 0) * (if adj w z then F n - D n w else 0) := by
    intro y w
    have hc : adj w z ↔ adj z w := adj_comm w z
    by_cases hA : adj y z <;> by_cases hB : adj z w <;> simp [hA, hB, hc]
  simp only [hpt, sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum]
  rfl

theorem nsum (n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ∑ y ∈ range (n + 1), (if adj y z then g y else 0) =
      (if 0 < z then g (z - 1) else 0) + (if z < n then g (z + 1) else 0) := by
  have h1 : ∀ y, (if adj y z then g y else 0) =
      (if y = z - 1 ∧ 0 < z then g y else 0) + (if y = z + 1 then g y else 0) := by
    intro y
    by_cases ha : y = z + 1
    · have hb : ¬ (y = z - 1 ∧ 0 < z) := by omega
      have hc : adj y z := Or.inl ha
      rw [if_pos hc, if_neg hb, if_pos ha, zero_add]
    · by_cases hb : y = z - 1 ∧ 0 < z
      · have hc : adj y z := by unfold adj; omega
        rw [if_pos hc, if_pos hb, if_neg ha, add_zero]
      · have hc : ¬ adj y z := by unfold adj; omega
        rw [if_neg hc, if_neg hb, if_neg ha, add_zero]
  rw [sum_congr rfl (fun y _ => h1 y), sum_add_distrib]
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
  · rw [sum_ite_eq']
    by_cases h : z < n
    · rw [if_pos (mem_range.2 (by omega)), if_pos h]
    · rw [if_neg (by rw [mem_range]; omega), if_neg h]

theorem f_val (n y : ℕ) (hy : y ≤ n) :
    (f n y : ℤ) = n + 1 - (if 0 < y then 1 else 0) - (if y < n then 1 else 0) := by
  have h := nsum n (fun _ => 1) y hy
  unfold f
  rw [card_filter]
  push_cast
  have : ∀ w, (if ¬ adj w y then (1 : ℤ) else 0) = 1 - (if adj w y then 1 else 0) := by
    intro w
    by_cases hw : adj w y <;> simp [hw]
  rw [sum_congr rfl (fun w _ => this w), sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

theorem F_val (n : ℕ) : F n = n ^ 2 + 1 := by
  unfold F
  rw [sum_congr rfl (fun y hy => f_val n y (Nat.lt_succ_iff.1 (mem_range.1 hy))), sum_sub_distrib,
    sum_sub_distrib]
  have h1 : ∑ y ∈ range (n + 1), (if 0 < y then (1 : ℤ) else 0) = n := by
    rw [sum_range_succ']
    simp
  have h2 : ∑ y ∈ range (n + 1), (if y < n then (1 : ℤ) else 0) = n := by
    rw [sum_range_succ, if_neg (lt_irrefl n), add_zero,
      sum_congr rfl (fun y hy => if_pos (mem_range.1 hy))]
    simp
  rw [h1, h2, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem D_val (n y : ℕ) (hy : y ≤ n) :
    D n y = (if 0 < y then (f n (y - 1) : ℤ) else 0) + (if y < n then (f n (y + 1) : ℤ) else 0) :=
  nsum n (fun w => (f n w : ℤ)) y hy

theorem P_val (n z : ℕ) (hz : z ≤ n) :
    P n z = (n + 1) * F n - ((if 0 < z then D n (z - 1) else 0) + (if z < n then D n (z + 1) else 0)) := by
  unfold P
  rw [sum_sub_distrib, nsum n (D n) z hz, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem Q_val (n z : ℕ) (hz : z ≤ n) :
    Q n z = (if 0 < z then F n - D n (z - 1) else 0) + (if z < n then F n - D n (z + 1) else 0) :=
  nsum n (fun y => F n - D n y) z hz

theorem PQ_mid (m z : ℕ) (h1 : 3 ≤ z) (h2 : z ≤ m + 3) :
    P (m + 6) z = (m + 7) * ((m + 6) ^ 2 + 1) - 4 * (m + 5) ∧
      Q (m + 6) z = 2 * ((m + 6) ^ 2 + 1) - 4 * (m + 5) := by
  constructor
  · simp (disch := omega) only [P_val, D_val, f_val, F_val, if_pos, if_neg]
    push_cast
    ring
  · simp (disch := omega) only [Q_val, D_val, f_val, F_val, if_pos, if_neg]
    push_cast
    ring

/-- The closed form for n >= 6. -/
theorem a_big (m : ℕ) : (a (m + 6) : ℤ) = ((m + 6 : ℕ) : ℤ) ^ 7 + 3 * ((m + 6 : ℕ) : ℤ) ^ 6 -
    7 * ((m + 6 : ℕ) : ℤ) ^ 5 + 29 * ((m + 6 : ℕ) : ℤ) ^ 4 - 41 * ((m + 6 : ℕ) : ℤ) ^ 3 +
    45 * ((m + 6 : ℕ) : ℤ) ^ 2 - 33 * ((m + 6 : ℕ) : ℤ) + 19 := by
  rw [a_sum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ',
    sum_range_succ']
  have hmid : ∀ i ∈ range (m + 1), P (m + 6) (i + 1 + 1 + 1) * P (m + 6) (i + 1 + 1 + 1) -
      Q (m + 6) (i + 1 + 1 + 1) * Q (m + 6) (i + 1 + 1 + 1) =
      ((m + 7) * ((m + 6) ^ 2 + 1) - 4 * (m + 5)) * ((m + 7) * ((m + 6) ^ 2 + 1) - 4 * (m + 5)) -
      (2 * ((m + 6) ^ 2 + 1) - 4 * (m + 5)) * (2 * ((m + 6) ^ 2 + 1) - 4 * (m + 5)) := by
    intro i hi
    rw [mem_range] at hi
    rw [(PQ_mid m (i + 1 + 1 + 1) (by omega) (by omega)).1,
      (PQ_mid m (i + 1 + 1 + 1) (by omega) (by omega)).2]
  rw [sum_congr rfl hmid, sum_const, card_range, nsmul_eq_mul]
  simp (disch := omega) only [P_val, Q_val, D_val, f_val, F_val, if_pos, if_neg]
  push_cast
  ring

theorem small : (a 1 : ℤ) = 16 ∧ (a 2 : ℤ) = 345 ∧ (a 3 : ℤ) = 4240 ∧ (a 4 : ℤ) = 26911 ∧
    (a 5 : ℤ) = 117104 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_sum] <;> simp only [sum_range_succ, sum_range_zero] <;>
    simp (disch := omega) only [P_val, Q_val, D_val, f_val, F_val, if_pos, if_neg] <;> norm_num

/-- The closed form for n >= 3 (Hardin's empirical polynomial). -/
theorem a_poly (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = (n : ℤ) ^ 7 + 3 * (n : ℤ) ^ 6 - 7 * (n : ℤ) ^ 5 +
    29 * (n : ℤ) ^ 4 - 41 * (n : ℤ) ^ 3 + 45 * (n : ℤ) ^ 2 - 33 * (n : ℤ) + 19 := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | rfl | h
  · rw [small.2.2.1]; norm_num
  · rw [small.2.2.2.1]; norm_num
  · rw [small.2.2.2.2]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact a_big m

end OMA.S_oeis_a221577

open PowerSeries OMA.S_oeis_a221577 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221577.main := by
  have h := a_poly
  obtain ⟨v1,v2,v3,v4,v5⟩ := small
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|n) <;>
      simp (disch := omega) [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,h] <;>
      ring
  · intro n p
    simp (disch := omega) only [h,Nat.cast_sub,Nat.cast_ofNat]
    ring
