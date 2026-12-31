import OMAStatements.S_oeis_a308236

namespace OMA.S_oeis_a308236

open PowerSeries


/-- Controls: a(0) = 0 and the entry's terms a(1..24). -/
theorem controls : (List.range 25).map a =
    [0, 0, 0, 6, 0, 16, 24, 62, 42, 154, 130, 304, 280, 530, 504, 990, 820, 1448, 1452, 2260, 2040, 3318, 3080, 4634, 4398] := by
  decide

theorem sign_div (x y : ℕ) (hy : 0 < y) :
    Int.sign (((x / y : ℕ)) : ℤ) = if y ≤ x then 1 else 0 := by
  split_ifs with h
  · exact Int.sign_eq_one_of_pos (by exact_mod_cast Nat.div_pos h hy)
  · rw [Nat.div_eq_of_lt (by omega)]; rfl

/-- The triangles k <= i <= n - k - i with k + i > n - k - i, as pairs (k, i). -/
def tri (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n / 3)) ×ˢ (Finset.range (n + 1))).filter
    (fun x => x.1 ≤ x.2 ∧ x.2 ≤ (n - x.1) / 2 ∧ n - x.2 - x.1 < x.2 + x.1)

theorem a_tri (n : ℕ) : a n = ∑ x ∈ tri n, 2 * ((x.2 * x.1 + x.2 * (n - x.2 - x.1) + x.1 * (n - x.2 - x.1) : ℕ) : ℤ) := by
  unfold a tri
  simp only [Finset.mul_sum]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hI : Finset.Icc k ((n - k) / 2) =
      (Finset.range (n + 1)).filter (fun i => k ≤ i ∧ i ≤ (n - k) / 2) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hI, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  by_cases h1 : k ≤ i ∧ i ≤ (n - k) / 2
  · rw [if_pos h1, sign_div _ _ (by omega)]
    by_cases h2 : n - i - k < i + k
    · rw [if_pos (show n - i - k + 1 ≤ i + k by omega),
        if_pos (show k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k from ⟨h1.1, h1.2, h2⟩)]
      ring
    · rw [if_neg (show ¬(n - i - k + 1 ≤ i + k) by omega),
        if_neg (show ¬(k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k) by omega)]
      ring
  · rw [if_neg h1, if_neg (show ¬(k ≤ i ∧ i ≤ (n - k) / 2 ∧ n - i - k < i + k) by tauto)]

/-- The weight 2 (ik + ic + kc) in terms of (a, b, p). -/
def Wt (a b p : ℕ) : ℤ :=
  6 + 12 * (a : ℤ) + 16 * (b : ℤ) + 8 * (p : ℤ) +
    6 * (a : ℤ) ^ 2 + 10 * (b : ℤ) ^ 2 + 2 * (p : ℤ) ^ 2 + 16 * (a : ℤ) * (b : ℤ) +
    8 * (a : ℤ) * (p : ℤ) + 10 * (b : ℤ) * (p : ℤ)

theorem Wt_congr {a b p a' b' p' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : p = p') :
    Wt a b p = Wt a' b' p' := by
  rw [h1, h2, h3]

theorem w_poly (n k i a b p : ℕ) (hk : k = 1 + a + b) (hi : i = k + p) (hc : n - i - k = i + b) :
    2 * ((i * k + i * (n - i - k) + k * (n - i - k) : ℕ) : ℤ) = Wt a b p := by
  rw [hc, hi, hk]
  unfold Wt
  push_cast
  ring

theorem a_wt (n : ℕ) : a n = ∑ x ∈ tri n, Wt (x.1 - 1 - (n - x.1 - 2 * x.2)) (n - x.1 - 2 * x.2) (x.2 - x.1) := by
  rw [a_tri]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
  exact w_poly n x.1 x.2 _ _ _ (by omega) (by omega) (by omega)

/-- Indicator of the multiples of r. -/
def d0 (r u : ℕ) : ℤ := if u % r = 0 then 1 else 0

/-- u / r on the multiples of r, 0 elsewhere. -/
def d1 (r u : ℕ) : ℤ := if u % r = 0 then ((u / r : ℕ) : ℤ) else 0

/-- (u / r)^2 on the multiples of r, 0 elsewhere. -/
def d2 (r u : ℕ) : ℤ := if u % r = 0 then ((u / r : ℕ) : ℤ) ^ 2 else 0

theorem g0 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) : mk (d0 r) * (1 - X ^ r) = 1 := by
  ext u
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk, coeff_one]
  rcases hr with rfl | rfl | rfl <;> (unfold d0; split_ifs <;> omega)

theorem g1 (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) : mk (d1 r) * (1 - X ^ r) ^ 2 = X ^ r := by
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
  have e : mk (d1 r) * (1 - X ^ r) ^ 2 =
      mk (d1 r) - C 2 * (mk (d1 r) * X ^ r) + mk (d1 r) * X ^ (2 * r) := by
    rw [h2]; ring
  rw [e]
  ext u
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases hr with rfl | rfl | rfl <;> (unfold d1; split_ifs <;> omega)

theorem geom (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
    mk (d0 r) * (1-X^r)^3 = (1-X^r)^2 ∧ mk (d1 r) * (1-X^r)^3 = X^r*(1-X^r) ∧
    mk (d2 r) * (1-X^r)^3 = X^r + X^(2*r) := by
  have h : mk (d2 r) * (1-X^r) = C 2 * mk (d1 r) - mk (d0 r) + 1 := by
    ext u
    simp only [mul_sub,mul_one,map_sub,map_add,coeff_mul_X_pow',coeff_C_mul,coeff_mk,coeff_one]
    unfold d0 d1 d2
    by_cases hd : u % r = 0
    · by_cases hu : r ≤ u
      · have h1 : (((u-r)/r : ℕ) : ℤ)+1 = ((u/r : ℕ) : ℤ) := by
          rcases hr with rfl|rfl|rfl <;> omega
        rw [if_pos hd,if_pos hu,if_pos (show (u-r)%r = 0 by rcases hr with rfl|rfl|rfl <;> omega),
          if_neg (show u ≠ 0 by omega)]
        simp only [if_pos hd]
        rw [← h1]
        ring
      · have : u = 0 := by rcases hr with rfl|rfl|rfl <;> omega
        subst u
        simp [show r ≠ 0 by omega]
    · rcases hr with rfl|rfl|rfl <;> split_ifs <;> omega
  rw [map_ofNat C] at h
  refine ⟨?_,?_,?_⟩
  · linear_combination (1-X^r)^2 * g0 r hr
  · linear_combination (1-X^r) * g1 r hr
  · linear_combination (1-X^r)^2 * h - (1-X^r) * g0 r hr + 2 * g1 r hr

theorem coeff_triple (f g h : ℕ → ℤ) (m : ℕ) :
    coeff m (mk f * mk g * mk h) = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      f u * g (s - u) * h (m - s) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f * mk g) * coeff j (mk h)) m]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)) s, Finset.sum_mul]
  simp only [coeff_mk]

/-- The weight Wt(a, b, p) over the triples (a, b, p), with x^(3a + 4b + 2p). -/
noncomputable def P : PowerSeries ℤ :=
  C 6 * (mk (d0 3) * mk (d0 4) * mk (d0 2)) +
    C 12 * (mk (d1 3) * mk (d0 4) * mk (d0 2)) +
    C 16 * (mk (d0 3) * mk (d1 4) * mk (d0 2)) +
    C 8 * (mk (d0 3) * mk (d0 4) * mk (d1 2)) +
    C 6 * (mk (d2 3) * mk (d0 4) * mk (d0 2)) +
    C 10 * (mk (d0 3) * mk (d2 4) * mk (d0 2)) +
    C 2 * (mk (d0 3) * mk (d0 4) * mk (d2 2)) +
    C 16 * (mk (d1 3) * mk (d1 4) * mk (d0 2)) +
    C 8 * (mk (d1 3) * mk (d0 4) * mk (d1 2)) +
    C 10 * (mk (d0 3) * mk (d1 4) * mk (d1 2))

/-- The triples, as pairs (s, u) = (3a + 4b, 3a) with 3a + 4b + 2p = m. -/
def prodSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun y => y.2 ≤ y.1 ∧ y.2 % 3 = 0 ∧ (y.1 - y.2) % 4 = 0 ∧ (m - y.1) % 2 = 0)

theorem coeff_P (m : ℕ) :
    coeff m P = ∑ y ∈ prodSet m, Wt (y.2 / 3) ((y.1 - y.2) / 4) ((m - y.1) / 2) := by
  have hT : coeff m P = ∑ s ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (s + 1),
      (if u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then
        Wt (u / 3) ((s - u) / 4) ((m - s) / 2) else 0) := by
    unfold P
    simp only [map_add, coeff_C_mul, coeff_triple, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => ?_))
    unfold d0 d1 d2 Wt
    by_cases h1 : u % 3 = 0
    · by_cases h2 : (s - u) % 4 = 0
      · by_cases h3 : (m - s) % 2 = 0
        · simp only [if_pos h1, if_pos h2, if_pos h3, if_pos (show u % 3 = 0 ∧ (s - u) % 4 = 0 ∧
            (m - s) % 2 = 0 from ⟨h1, h2, h3⟩)]
          ring
        · simp only [if_pos h1, if_pos h2, if_neg h3, if_neg (show ¬(u % 3 = 0 ∧ (s - u) % 4 = 0 ∧
            (m - s) % 2 = 0) from fun h => h3 h.2.2)]
          ring
      · simp only [if_pos h1, if_neg h2, if_neg (show ¬(u % 3 = 0 ∧ (s - u) % 4 = 0 ∧
          (m - s) % 2 = 0) from fun h => h2 h.2.1)]
        ring
    · simp only [if_neg h1, if_neg (show ¬(u % 3 = 0 ∧ (s - u) % 4 = 0 ∧
        (m - s) % 2 = 0) from fun h => h1 h.1)]
      ring
  rw [hT, prodSet, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  dsimp only
  simp only [Finset.mem_range] at hs
  have e1 : ∑ u ∈ Finset.range (s + 1), (if u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then
      Wt (u / 3) ((s - u) / 4) ((m - s) / 2) else 0) =
      ∑ u ∈ Finset.range (s + 1), (if u ≤ s ∧ u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0 then
      Wt (u / 3) ((s - u) / 4) ((m - s) / 2) else 0) :=
    Finset.sum_congr rfl (fun u hu => by
      simp only [Finset.mem_range] at hu
      simp only [show u ≤ s by omega, true_and])
  rw [e1]
  exact Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    (fun u _ hu' => by
      simp only [Finset.mem_range] at hu'
      rw [if_neg (show ¬(u ≤ s ∧ u % 3 = 0 ∧ (s - u) % 4 = 0 ∧ (m - s) % 2 = 0) by omega)])

theorem tri_prod (n : ℕ) (hn : 3 ≤ n) :
    ∑ x ∈ tri n, Wt (x.1 - 1 - (n - x.1 - 2 * x.2)) (n - x.1 - 2 * x.2) (x.2 - x.1) =
      ∑ y ∈ prodSet (n - 3), Wt (y.2 / 3) ((y.1 - y.2) / 4) ((n - 3 - y.1) / 2) := by
  apply Finset.sum_nbij' (fun x => (n - 3 - 2 * (x.2 - x.1), 3 * (x.1 - 1 - (n - x.1 - 2 * x.2))))
    (fun y => (1 + y.2 / 3 + (y.1 - y.2) / 4, 1 + y.2 / 3 + (y.1 - y.2) / 4 + (n - 3 - y.1) / 2))
  · intro x hx
    simp only [tri, prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hx ⊢
    omega
  · intro y hy
    simp only [tri, prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hy ⊢
    omega
  · intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    ext <;> simp only <;> omega
  · intro y hy
    simp only [prodSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    ext <;> simp only <;> omega
  · intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    dsimp only
    exact Wt_congr (by omega) (by omega) (by omega)

theorem a_coeff (n : ℕ) : a n = if 3 ≤ n then coeff (n - 3) P else 0 := by
  split_ifs with h
  · rw [a_wt, tri_prod n h, coeff_P]
  · rw [a_wt]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx
    omega

theorem hA : mk a = X ^ 3 * P := by
  ext n
  rw [coeff_mk, a_coeff, coeff_X_pow_mul']

/-- The common denominator of the series in P. -/
noncomputable def Q : PowerSeries ℤ := (1 - X ^ 3) ^ 3 * (1 - X ^ 4) ^ 3 * (1 - X ^ 2) ^ 3

set_option maxHeartbeats 2500000 in
theorem gf : mk a * ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) ^ 3 * (1 + X + X ^ 2) ^ 3) =
    2 * X ^ 3 * (3 + 6 * X + 14 * X ^ 2 + 25 * X ^ 3 + 50 * X ^ 4 + 69 * X ^ 5 + 92 * X ^ 6 +
        81 * X ^ 7 + 73 * X ^ 8 + 53 * X ^ 9 + 41 * X ^ 10 + 22 * X ^ 11 + 11 * X ^ 12) := by
  have hE : (((1 - X) ^ 4 * (1 + X) ^ 2) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg (fun p : PowerSeries ℤ => constantCoeff p) h
    simp at this
  apply mul_right_cancel₀ hE
  have combine (c x y z : PowerSeries ℤ) : c * (x*y*z) * Q =
      c * ((x*(1-X^3)^3)*(y*(1-X^4)^3)*(z*(1-X^2)^3)) := by unfold Q; ring
  have e : (1-X)^5*(1+X)^4*(1+X^2)^3*(1+X+X^2)^3 * ((1-X)^4*(1+X)^2) = Q := by
    unfold Q
    ring
  rw [hA,mul_assoc _ _ ((1-X)^4*(1+X)^2),e,mul_assoc]
  obtain ⟨a0,a1,a2⟩ := geom 3 (by decide)
  obtain ⟨b0,b1,b2⟩ := geom 4 (by decide)
  obtain ⟨c0,c1,c2⟩ := geom 2 (by decide)
  simp only [P,add_mul,combine,a0,a1,a2,b0,b1,b2,c0,c1,c2,map_ofNat]
  ring

end OMA.S_oeis_a308236

set_option maxHeartbeats 1200000 in
open PowerSeries OMA.S_oeis_a308236 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308236.main := by
  refine ⟨gf, ?_⟩
  rintro (_|n) hn
  · omega
  have h := gf
  ring_nf at h
  apply_fun coeff (n + 1) at h
  simp (disch := omega) only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
    coeff_X_pow,coeff_succ_mul_X,coeff_mk,if_neg,if_pos] at h
  rw [Nat.add_sub_cancel]
  linear_combination h
