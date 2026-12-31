import OMAStatements.S_oeis_a221518

namespace OMA.S_oeis_a221518

open PowerSeries Finset

/-- The values u and v differ by at most 1. -/
def cl (u v : ℕ) : Prop := u ≤ v + 1 ∧ v ≤ u + 1

instance (u v : ℕ) : Decidable (cl u v) := by unfold cl; infer_instance

theorem cl_comm (u v : ℕ) : cl u v ↔ cl v u := by unfold cl; omega

theorem good_iff (x : Fin 7 → ℕ) : good x ↔
    ¬ (cl (x 2) (x 3) ∧ cl (x 3) (x 4)) ∧
    (¬ (cl (x 1) (x 2) ∧ cl (x 2) (x 3)) ∧ ¬ cl (x 0) (x 1)) ∧
    (¬ (cl (x 3) (x 4) ∧ cl (x 4) (x 5)) ∧ ¬ cl (x 5) (x 6)) := by
  simp [good,Fin.forall_fin_succ,Fin.exists_fin_succ,cl]
  omega

def T (n : ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)) :=
  ((range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)) ×ˢ range (n + 1) ×ˢ
    (range (n + 1) ×ˢ range (n + 1))).filter fun t =>
      ¬ (cl t.1.1 t.1.2.1 ∧ cl t.1.2.1 t.1.2.2) ∧
      (¬ (cl t.2.1 t.1.1 ∧ cl t.1.1 t.1.2.1) ∧ ¬ cl 0 t.2.1) ∧
      (¬ (cl t.1.2.1 t.1.2.2 ∧ cl t.1.2.2 t.2.2.1) ∧ ¬ cl t.2.2.1 t.2.2.2)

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

/-- The number of values in 0..n not close to y. -/
def fc (n y : ℕ) : ℕ := ((range (n + 1)).filter fun w => ¬ cl w y).card

/-- The completions x1 of (x2, x3) on the left (x0 = 0). -/
def Lc (n x2 x3 : ℕ) : ℕ :=
  ((range (n + 1)).filter fun x1 => ¬ (cl x1 x2 ∧ cl x2 x3) ∧ ¬ cl 0 x1).card

/-- The completions (x5, x6) of (x3, x4) on the right. -/
def Rc (n x3 x4 : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun r => ¬ (cl x3 x4 ∧ cl x4 r.1) ∧ ¬ cl r.1 r.2).card

theorem card_T (n : ℕ) : (T n).card = ∑ m ∈ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1),
    if ¬ (cl m.1 m.2.1 ∧ cl m.2.1 m.2.2) then Lc n m.1 m.2.1 * Rc n m.2.1 m.2.2 else 0 := by
  unfold T
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun m _ => ?_)
  by_cases hP : ¬ (cl m.1 m.2.1 ∧ cl m.2.1 m.2.2)
  · rw [if_pos hP]
    unfold Lc Rc
    rw [card_filter, card_filter, sum_mul_sum, sum_product]
    refine sum_congr rfl (fun l _ => sum_congr rfl (fun r _ => ?_))
    simp only [hP]
    split_ifs <;> simp_all
  · rw [if_neg hP]
    simp [hP]

theorem Rc_eq (n x3 x4 : ℕ) :
    Rc n x3 x4 = ∑ x5 ∈ range (n + 1), if ¬ (cl x3 x4 ∧ cl x4 x5) then fc n x5 else 0 := by
  unfold Rc fc
  rw [card_filter, sum_product]
  refine sum_congr rfl (fun x5 _ => ?_)
  by_cases h : ¬ (cl x3 x4 ∧ cl x4 x5)
  · rw [if_pos h, card_filter]
    refine sum_congr rfl (fun x6 _ => ?_)
    simp only [h, not_false_eq_true, true_and, cl_comm x5 x6]
  · rw [if_neg h]
    simp [h]

/-- The indicator of the values not close to 0, that is, of the values >= 2. -/
def gz (y : ℕ) : ℤ := if ¬ cl 0 y then 1 else 0

/-- G = the number of values in 0..n not close to 0. -/
def G (n : ℕ) : ℤ := ∑ y ∈ range (n + 1), gz y

/-- E(y) = the number of values in 0..n close to y and not close to 0. -/
def E (n y : ℕ) : ℤ := ∑ w ∈ range (n + 1), if cl w y then gz w else 0

/-- F = the sum of fc over 0..n. -/
def F (n : ℕ) : ℤ := ∑ y ∈ range (n + 1), (fc n y : ℤ)

/-- D(y) = the sum of fc over the values close to y. -/
def D (n y : ℕ) : ℤ := ∑ w ∈ range (n + 1), if cl w y then (fc n w : ℤ) else 0

theorem Lc_int (n x2 x3 : ℕ) : (Lc n x2 x3 : ℤ) = G n - if cl x2 x3 then E n x2 else 0 := by
  unfold Lc G E gz
  rw [card_filter]
  push_cast
  by_cases h : cl x2 x3
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun x1 _ => ?_)
    by_cases h1 : cl x1 x2 <;> by_cases h0 : cl 0 x1 <;> simp [h, h1, h0]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun x1 _ => ?_)
    simp [h]

theorem Rc_int (n x3 x4 : ℕ) : (Rc n x3 x4 : ℤ) = F n - if cl x3 x4 then D n x4 else 0 := by
  rw [Rc_eq]
  push_cast
  unfold F D
  by_cases h : cl x3 x4
  · rw [if_pos h, ← sum_sub_distrib]
    refine sum_congr rfl (fun x5 _ => ?_)
    by_cases h1 : cl x4 x5 <;> simp [h, h1, cl_comm x5 x4]
  · rw [if_neg h, sub_zero]
    refine sum_congr rfl (fun x5 _ => ?_)
    simp [h]

def PL (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), (G n - if cl y z then E n y else 0)

def QL (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), if cl y z then G n - E n y else 0

def PR (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), (F n - if cl y z then D n y else 0)

def QR (n z : ℕ) : ℤ := ∑ y ∈ range (n + 1), if cl y z then F n - D n y else 0

theorem a_sum (n : ℕ) :
    (a n : ℤ) = ∑ z ∈ range (n + 1), (PL n z * PR n z - QL n z * QR n z) := by
  rw [a_eq, card_T]
  push_cast
  simp only [Lc_int, Rc_int]
  rw [sum_product]
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  have hpt : ∀ y w : ℕ, (if ¬ (cl y z ∧ cl z w) then
      (G n - if cl y z then E n y else 0) * (F n - if cl z w then D n w else 0) else 0) =
      (G n - if cl y z then E n y else 0) * (F n - if cl w z then D n w else 0) -
      (if cl y z then G n - E n y else 0) * (if cl w z then F n - D n w else 0) := by
    intro y w
    have hc : cl w z ↔ cl z w := cl_comm w z
    by_cases hA : cl y z <;> by_cases hB : cl z w <;> simp [hA, hB, hc]
  simp only [hpt, sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum]
  rfl

theorem csum (n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ∑ y ∈ range (n + 1), (if cl y z then g y else 0) =
      (if 0 < z then g (z - 1) else 0) + g z + (if z < n then g (z + 1) else 0) := by
  have h1 : ∀ y, (if cl y z then g y else 0) = (if y = z - 1 ∧ 0 < z then g y else 0) +
      (if y = z then g y else 0) + (if y = z + 1 then g y else 0) := by
    intro y
    by_cases ha : y = z + 1
    · have hb : ¬ (y = z - 1 ∧ 0 < z) := by omega
      have hb' : ¬ y = z := by omega
      have hc : cl y z := by unfold cl; omega
      rw [if_pos hc, if_neg hb, if_neg hb', if_pos ha, zero_add, zero_add]
    · by_cases hb : y = z - 1 ∧ 0 < z
      · have hb' : ¬ y = z := by omega
        have hc : cl y z := by unfold cl; omega
        rw [if_pos hc, if_pos hb, if_neg hb', if_neg ha, add_zero, add_zero]
      · by_cases hb' : y = z
        · have hc : cl y z := by unfold cl; omega
          rw [if_pos hc, if_neg hb, if_pos hb', if_neg ha, zero_add, add_zero]
        · have hc : ¬ cl y z := by unfold cl; omega
          rw [if_neg hc, if_neg hb, if_neg hb', if_neg ha, add_zero, add_zero]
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

theorem gz_val (y : ℕ) : gz y = if 2 ≤ y then 1 else 0 := by
  unfold gz cl
  by_cases h : 2 ≤ y
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem G_val (n : ℕ) (hn : 1 ≤ n) : G n = n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold G
  rw [sum_range_succ', sum_range_succ']
  simp only [gz_val]
  rw [sum_congr rfl (fun i _ => if_pos (by omega)), if_neg (by omega), if_neg (by omega)]
  simp

theorem E_val (n y : ℕ) (hy : y ≤ n) :
    E n y = (if 0 < y then gz (y - 1) else 0) + gz y + (if y < n then gz (y + 1) else 0) :=
  csum n gz y hy

theorem fc_val (n y : ℕ) (hy : y ≤ n) :
    (fc n y : ℤ) = n - (if 0 < y then 1 else 0) - (if y < n then 1 else 0) := by
  have h := csum n (fun _ => 1) y hy
  unfold fc
  rw [card_filter]
  push_cast
  have : ∀ w, (if ¬ cl w y then (1 : ℤ) else 0) = 1 - (if cl w y then 1 else 0) := by
    intro w
    by_cases hw : cl w y <;> simp [hw]
  rw [sum_congr rfl (fun w _ => this w), sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

theorem F_val (n : ℕ) : F n = n ^ 2 - n := by
  unfold F
  rw [sum_congr rfl (fun y hy => fc_val n y (Nat.lt_succ_iff.1 (mem_range.1 hy))),
    sum_sub_distrib, sum_sub_distrib]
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
    D n y = (if 0 < y then (fc n (y - 1) : ℤ) else 0) + (fc n y : ℤ) +
      (if y < n then (fc n (y + 1) : ℤ) else 0) :=
  csum n (fun w => (fc n w : ℤ)) y hy

theorem PL_val (n z : ℕ) (hz : z ≤ n) : PL n z = (n + 1) * G n -
    ((if 0 < z then E n (z - 1) else 0) + E n z + (if z < n then E n (z + 1) else 0)) := by
  unfold PL
  rw [sum_sub_distrib, csum n (E n) z hz, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem QL_val (n z : ℕ) (hz : z ≤ n) : QL n z = (if 0 < z then G n - E n (z - 1) else 0) +
    (G n - E n z) + (if z < n then G n - E n (z + 1) else 0) :=
  csum n (fun y => G n - E n y) z hz

theorem PR_val (n z : ℕ) (hz : z ≤ n) : PR n z = (n + 1) * F n -
    ((if 0 < z then D n (z - 1) else 0) + D n z + (if z < n then D n (z + 1) else 0)) := by
  unfold PR
  rw [sum_sub_distrib, csum n (D n) z hz, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem QR_val (n z : ℕ) (hz : z ≤ n) : QR n z = (if 0 < z then F n - D n (z - 1) else 0) +
    (F n - D n z) + (if z < n then F n - D n (z + 1) else 0) :=
  csum n (fun y => F n - D n y) z hz

theorem mid (m z : ℕ) (h1 : 4 ≤ z) (h2 : z ≤ m + 4) :
    PL (m + 7) z * PR (m + 7) z - QL (m + 7) z * QR (m + 7) z =
      ((m + 8) * (m + 6) - 9) * ((m + 8) * ((m + 7) ^ 2 - (m + 7)) - 9 * (m + 5)) -
      3 * (m + 3) * (3 * (((m + 7) ^ 2 - (m + 7)) - 3 * (m + 5))) := by
  simp (disch := omega) only [PL_val, QL_val, PR_val, QR_val, E_val, gz_val, G_val, D_val, fc_val,
    F_val, if_pos]
  push_cast
  ring

/-- The closed form for n >= 7. -/
theorem a_big (m : ℕ) : (a (m + 7) : ℤ) = ((m + 7 : ℕ) : ℤ) ^ 6 + ((m + 7 : ℕ) : ℤ) ^ 5 -
    29 * ((m + 7 : ℕ) : ℤ) ^ 4 + 104 * ((m + 7 : ℕ) : ℤ) ^ 3 - 173 * ((m + 7 : ℕ) : ℤ) ^ 2 +
    136 * ((m + 7 : ℕ) : ℤ) - 40 := by
  rw [a_sum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ',
    sum_range_succ', sum_range_succ']
  have hmid : ∀ i ∈ range (m + 1),
      PL (m + 7) (i + 1 + 1 + 1 + 1) * PR (m + 7) (i + 1 + 1 + 1 + 1) -
      QL (m + 7) (i + 1 + 1 + 1 + 1) * QR (m + 7) (i + 1 + 1 + 1 + 1) =
      ((m + 8) * (m + 6) - 9) * ((m + 8) * ((m + 7) ^ 2 - (m + 7)) - 9 * (m + 5)) -
      3 * (m + 3) * (3 * (((m + 7) ^ 2 - (m + 7)) - 3 * (m + 5))) := by
    intro i hi
    rw [mem_range] at hi
    exact mid m (i + 1 + 1 + 1 + 1) (by omega) (by omega)
  rw [sum_congr rfl hmid, sum_const, card_range, nsmul_eq_mul]
  simp (disch := omega) only [PL_val, QL_val, PR_val, QR_val, E_val, gz_val, G_val, D_val, fc_val,
    F_val, if_pos, if_neg]
  push_cast
  ring

theorem small : (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 8 ∧ (a 3 : ℤ) = 248 ∧ (a 4 : ℤ) = 2088 ∧
    (a 5 : ℤ) = 9940 ∧ (a 6 : ℤ) = 33860 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_sum] <;> simp only [sum_range_succ, sum_range_zero] <;>
    simp (disch := omega) only [PL_val, QL_val, PR_val, QR_val, E_val, gz_val, G_val, D_val,
      fc_val, F_val, if_pos, if_neg] <;> norm_num

/-- The closed form for n >= 4 (Hardin's empirical polynomial). -/
theorem a_poly (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = (n : ℤ) ^ 6 + (n : ℤ) ^ 5 - 29 * (n : ℤ) ^ 4 +
    104 * (n : ℤ) ^ 3 - 173 * (n : ℤ) ^ 2 + 136 * (n : ℤ) - 40 := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | rfl | h
  · rw [small.2.2.2.1]; norm_num
  · rw [small.2.2.2.2.1]; norm_num
  · rw [small.2.2.2.2.2]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    exact a_big m

end OMA.S_oeis_a221518

open PowerSeries OMA.S_oeis_a221518 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221518.main := by
  have h := a_poly
  obtain ⟨v1,v2,v3,v4,v5,v6⟩ := small
  generalize a = f at *
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|n) <;>
      simp (disch := omega) [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,h] <;>
      ring
  · intro n p
    simp (disch := omega) only [h,Nat.cast_sub,Nat.cast_ofNat]
    ring
