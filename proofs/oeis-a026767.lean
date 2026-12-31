import OMAStatements.S_oeis_a026767

-- Kimberling's A026758. Adapted from @jleguina's proof of Mathar's
-- recurrence. A conserved quadratic in consecutive columns gives
-- the two boundary equations without introducing kernel roots.
open Finset PowerSeries OMA.S_oeis_a026767

noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma θ_sq (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by
  rw [pow_two, θ_mul]
  ring

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma T_big (n k : ℕ) (h : n < k) : T n k = 0 := by
  rcases n with _ | _ | n
  · simp only [T]
    rw [if_neg (by omega)]
  · simp only [T]
    rw [if_neg (by omega)]
  · rw [T, if_pos h]

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_diag (n : ℕ) : T n n = 1 := by
  rcases n with _ | _ | n
  · simp [T]
  · simp [T]
  · rw [T, if_neg (by omega), if_pos (Or.inr rfl)]

lemma T_rec (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n + 1) :
    T (n + 2) k = T (n + 1) (k - 1) + T (n + 1) k +
      (if n % 2 = 1 ∧ k ≤ (n + 1) / 2 then T n (k - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega)]
  split_ifs <;> ring

/-- Even rows are Pascal steps of the odd rows before them. -/
lemma T_even (m k : ℕ) : T (2 * m + 2) (k + 1) = T (2 * m + 1) k + T (2 * m + 1) (k + 1) := by
  rcases (show k + 1 ≤ 2 * m + 1 ∨ k = 2 * m + 1 ∨ 2 * m + 1 < k by omega) with h | h | h
  · have hr := T_rec (2 * m) (k + 1) (by omega) (by omega)
    rw [if_neg (by omega), add_zero, Nat.add_sub_cancel] at hr
    exact hr
  · subst h
    rw [T_big (2 * m + 1) (2 * m + 1 + 1) (by omega), T_diag (2 * m + 1), add_zero]
    exact T_diag (2 * m + 2)
  · rw [T_big (2 * m + 2) (k + 1) (by omega), T_big (2 * m + 1) k (by omega),
      T_big (2 * m + 1) (k + 1) (by omega)]

/-- Odd rows: the extra term on the lower half. -/
lemma T_odd (m k : ℕ) : T (2 * m + 3) (k + 1) = T (2 * m + 2) k + T (2 * m + 2) (k + 1) +
    (if k ≤ m then T (2 * m + 1) k else 0) := by
  rcases (show k + 1 ≤ 2 * m + 2 ∨ k = 2 * m + 2 ∨ 2 * m + 2 < k by omega) with h | h | h
  · have hr := T_rec (2 * m + 1) (k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring] at hr
    rw [hr]
    congr 1
    split_ifs with h1 h2 h2 <;> omega
  · subst h
    rw [T_big (2 * m + 2) (2 * m + 2 + 1) (by omega), if_neg (show ¬ (2 * m + 2 ≤ m) by omega),
      T_diag (2 * m + 2), add_zero, add_zero]
    exact T_diag (2 * m + 3)
  · rw [T_big (2 * m + 3) (k + 1) (by omega), T_big (2 * m + 2) k (by omega),
      T_big (2 * m + 2) (k + 1) (by omega), if_neg (show ¬ (k ≤ m) by omega)]

/-- Two rows at once: odd row to odd row. -/
lemma T_two (m k : ℕ) : T (2 * m + 3) (k + 2) = T (2 * m + 1) k +
    (if k + 1 ≤ m then 3 else 2) * T (2 * m + 1) (k + 1) + T (2 * m + 1) (k + 2) := by
  rw [T_odd m (k + 1), T_even m k, T_even m (k + 1)]
  split_ifs <;> ring

lemma T_two_one (m : ℕ) : T (2 * m + 3) 1 = 3 + T (2 * m + 1) 1 := by
  rw [T_odd m 0, if_pos (Nat.zero_le m), T_even m 0, T_zero, T_zero]
  ring

/-! ### The odd rows from the middle outwards -/

/-- l(m, i) = T(2m+1, m-i): the lower half of row 2m + 1, read leftwards from the middle. -/
def l (m i : ℕ) : ℕ := if i ≤ m then T (2 * m + 1) (m - i) else 0

/-- r(m, i) = T(2m+1, m+1+i): the upper half of row 2m + 1, read rightwards from the middle. -/
def r (m i : ℕ) : ℕ := T (2 * m + 1) (m + 1 + i)

lemma l_big (m i : ℕ) (h : m < i) : l m i = 0 := by
  rw [l, if_neg (by omega)]

lemma r_big (m i : ℕ) (h : m < i) : r m i = 0 :=
  T_big _ _ (by omega)

/-- The lower half: level steps of weight 3, the middle fed from the upper half. -/
lemma l_succ (m i : ℕ) :
    l (m + 1) i = l m (i + 1) + 3 * l m i + (if i = 0 then r m 0 else l m (i - 1)) := by
  rcases (show m + 1 < i ∨ i = m + 1 ∨ i = m ∨ i + 1 ≤ m by omega) with h | h | h | h
  · rw [l_big (m + 1) i h, l_big m (i + 1) (by omega), l_big m i (by omega),
      if_neg (show i ≠ 0 by omega), l_big m (i - 1) (by omega)]
  · subst h
    rw [l_big m (m + 1 + 1) (by omega), l_big m (m + 1) (by omega),
      if_neg (show m + 1 ≠ 0 by omega), Nat.add_sub_cancel]
    simp [l, T_zero]
  · subst h
    have e1 : l (i + 1) i = T (2 * i + 3) 1 := by
      rw [l, if_pos (by omega), show 2 * (i + 1) + 1 = 2 * i + 3 by ring,
        show i + 1 - i = 1 by omega]
    have e2 : l i i = 1 := by
      rw [l, if_pos le_rfl, Nat.sub_self, T_zero]
    rw [e1, T_two_one, l_big i (i + 1) (by omega), e2]
    rcases i with _ | j
    · rw [if_pos rfl]
      decide
    · rw [if_neg (by omega), l, if_pos (by omega), show j + 1 - (j + 1 - 1) = 1 by omega]
  · have e1 : l (m + 1) i = T (2 * m + 1) (m - 1 - i) + 3 * T (2 * m + 1) (m - 1 - i + 1) +
        T (2 * m + 1) (m - 1 - i + 2) := by
      rw [l, if_pos (by omega), show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
        show m + 1 - i = (m - 1 - i) + 2 by omega, T_two, if_pos (by omega)]
    have e2 : l m (i + 1) = T (2 * m + 1) (m - 1 - i) := by
      rw [l, if_pos (by omega), show m - (i + 1) = m - 1 - i by omega]
    have e3 : l m i = T (2 * m + 1) (m - 1 - i + 1) := by
      rw [l, if_pos (by omega), show m - i = m - 1 - i + 1 by omega]
    rw [e1, e2, e3]
    rcases i with _ | j
    · rw [if_pos rfl, r, show m + 1 + 0 = m - 1 - 0 + 2 by omega]
    · rw [if_neg (by omega), l, if_pos (by omega),
        show m - (j + 1 - 1) = m - 1 - (j + 1) + 2 by omega]

/-- The upper half: level steps of weight 2, the middle fed from the lower half. -/
lemma r_succ (m i : ℕ) :
    r (m + 1) i = (if i = 0 then l m 0 else r m (i - 1)) + 2 * r m i + r m (i + 1) := by
  have e1 : r (m + 1) i = T (2 * m + 1) (m + i) + 2 * T (2 * m + 1) (m + i + 1) +
      T (2 * m + 1) (m + i + 2) := by
    rw [r, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show m + 1 + 1 + i = (m + i) + 2 by ring,
      T_two, if_neg (by omega)]
  have e2 : r m i = T (2 * m + 1) (m + i + 1) := by
    rw [r, show m + 1 + i = m + i + 1 by ring]
  have e3 : r m (i + 1) = T (2 * m + 1) (m + i + 2) := by
    rw [r, show m + 1 + (i + 1) = m + i + 2 by ring]
  rw [e1, e2, e3]
  rcases i with _ | j
  · simp [l]
  · rw [if_neg (by omega), r, show m + 1 + (j + 1 - 1) = m + (j + 1) by omega]

private noncomputable def col (u : ℕ → ℕ → ℕ) (i : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => (u m i : ℚ)
private noncomputable def sm (u : ℕ → ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => ∑ i ∈ range (m+1), (u m i : ℚ)

-- The two halves evolve by identical rules, with different stay weights.
private lemma half (u v : ℕ → ℕ → ℕ) (c : ℕ) (u₀ : u 0 0 = 1)
    (stop : ∀ m i, m < i → u m i = 0)
    (step : ∀ m i, u (m+1) i = u m (i+1) + c*u m i + (if i = 0 then v m 0 else u m (i-1))) :
    (1 + X*col v 0 - X*col u 0)^2 = (1-(2+C (c:ℚ))*X)*col u 0*(1+X*col v 0) ∧
    (1-(2+C (c:ℚ))*X)*sm u = 1 + X*(col v 0 - col u 0) := by
  constructor
  · let A := col u
    let D : ℚ⟦X⟧ := 1 - C (c:ℚ)*X
    have s (i : ℕ) : A (i+1) = X*(A (i+2) + C (c:ℚ)*A (i+1) + A i) := by
      ext n
      cases n
      · simp [A,col,stop 0 (i+1) (by omega)]
      · simp [A,col,coeff_succ_X_mul,coeff_C_mul,-map_natCast,step]
    let I (m : ℕ) := (X*A m - D*A (m+1))*A m + (X*A (m+1))*A (m+1)
    have same (m : ℕ) : I 0 = I m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [ih]
        unfold I D
        linear_combination (A (m+2)-A m)*s m
    have z : I 0 = 0 := by
      ext n
      have e (B : ℚ⟦X⟧) (m : ℕ) (h : n < m) : coeff n (B*A m) = 0 := by
        apply coeff_mul_low
        intro j hj
        simp [A,col,stop j m (by omega)]
      rw [same (n+1)]
      unfold I
      rw [map_add,e _ _ (by omega),e _ _ (by omega),add_zero,map_zero]
    have b : A 0 = 1 + X*(A 1 + C (c:ℚ)*A 0 + col v 0) := by
      ext n
      cases n
      · simp [A,col,u₀]
      · simp [A,col,coeff_succ_X_mul,coeff_C_mul,-map_natCast,step,coeff_one]
    unfold I D at z
    change (1+X*col v 0-X*A 0)^2 = (1-(2+C (c:ℚ))*X)*A 0*(1+X*col v 0)
    linear_combination X*z - (1+X*col v 0-X*A 1)*b
  · have row (m : ℕ) : ∑ i ∈ range (m+2), (u (m+1) i : ℚ) =
        (2+(c:ℚ))*(∑ i ∈ range (m+1), (u m i : ℚ)) + (v m 0 - (u m 0:ℚ)) := by
      let f := fun i => (u m i : ℚ)
      have h (j : ℕ) : ∑ i ∈ range (m+1), f (i+j+1) =
          (∑ i ∈ range (m+1), f (i+j)) - f j := by
        have e := sum_range_succ' (fun i => f (i+j)) (m+1)
        rw [sum_range_succ,show f (m+1+j) = 0 by simp [f,stop m _ (show m < m+1+j by omega)]] at e
        simp only [add_zero,zero_add,show ∀ i, i+1+j=i+j+1 by intro i; omega] at e
        exact eq_sub_of_add_eq e.symm
      have l := h 0
      simp only [add_zero,f] at l
      have r := h 1
      simp only [f,l] at r
      rw [sum_range_succ']
      simp only [step,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,if_true,Nat.cast_add,Nat.cast_mul,
        sum_add_distrib,← mul_sum,l,r]
      ring
    rw [show (1-(2+C (c:ℚ))*X)*sm u = sm u - X*(C (2+c:ℚ)*sm u) by rw [map_add,map_ofNat]; ring]
    ext n
    cases n
    · simp [sm,u₀]
    · simp only [map_add (coeff _),map_sub (coeff _),coeff_succ_X_mul,coeff_C_mul,sm,col,coeff_mk,row,coeff_one,
        if_neg (Nat.succ_ne_zero _)]
      ring

def rs (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), T n k

lemma rs_odd (m : ℕ) : (rs (2*m+1) : ℚ) = coeff m (sm l + sm r) := by
  rw [rs,show 2*m+1+1=m+1+(m+1) by omega,sum_range_add,map_add,sm,sm,coeff_mk,coeff_mk]
  push_cast
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [l,if_pos (by omega),Nat.add_sub_cancel]

lemma rs_even (m : ℕ) : rs (2 * m + 2) = 2 * rs (2 * m + 1) := by
  have hL : rs (2 * m + 2) = ∑ k ∈ range (2 * m + 2), T (2 * m + 2) (k + 1) + 1 := by
    rw [rs, sum_range_succ', T_zero]
  rw [hL, sum_congr rfl (fun k _ => T_even m k), sum_add_distrib]
  have hA : ∑ k ∈ range (2 * m + 2), T (2 * m + 1) k = rs (2 * m + 1) := rfl
  have hB : ∑ k ∈ range (2 * m + 2), T (2 * m + 1) (k + 1) + 1 = rs (2 * m + 1) := by
    rw [rs, sum_range_succ' (fun k => T (2 * m + 1) k) (2 * m + 1), T_zero,
      show 2 * m + 2 = 2 * m + 1 + 1 by ring,
      sum_range_succ (fun k => T (2 * m + 1) (k + 1)) (2 * m + 1),
      T_big (2 * m + 1) (2 * m + 1 + 1) (by omega), add_zero]
  omega

lemma a_rs (n : ℕ) : a n = ∑ i ∈ range (n + 1), rs i := by
  rw [a]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have hz : ∑ k ∈ Ico (i + 1) (n + 1), T i k = 0 :=
    sum_eq_zero (fun k hk => T_big i k (by rw [mem_Ico] at hk; omega))
  rw [rs, ← sum_range_add_sum_Ico _ (show i + 1 ≤ n + 1 by omega), hz, add_zero]

noncomputable def Sodd : ℚ⟦X⟧ := PowerSeries.mk fun m => (rs (2 * m + 1) : ℚ)

lemma Wt_sq : ((1 - 4 * X) * (1 - 5 * X) * (1 + 2 * X * Sodd)) ^ 2 =
    (1 - X) * (1 - 4 * X) * (1 - 5 * X) := by
  have hl := half l r 3 (by decide) l_big l_succ
  have hr := half r l 2 (by decide) r_big fun m i => by rw [r_succ]; ring
  norm_num [map_ofNat] at hl hr
  have hSodd : (1-5*X)*(1-4*X)*Sodd = 2-9*X-X*(X*col l 0-X*col r 0) := by
    have b : Sodd = sm l + sm r := by ext m; rw [Sodd,coeff_mk,rs_odd]
    rw [b]
    linear_combination (1-4*X)*hl.2 + (1-5*X)*hr.2
  have d_quad : X^2*(X*col l 0-X*col r 0)^2 -
      (1-5*X+2*X^2)*(X*col l 0-X*col r 0)+X^2 = 0 := by
    linear_combination X*(1-4*X)*hl.1 - X*(1-5*X)*hr.1
  linear_combination (4*X^2)*d_quad + (2*X*((1-5*X+2*X^2 -
    2*X^2*(X*col l 0-X*col r 0)) + (1-4*X)*(1-5*X)*(1+2*X*Sodd)))*hSodd

lemma coeff_sub_X_pow (q : ℕ) (hq : q ≠ 0) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X ^ q : ℚ⟦X⟧)) = if q ∣ n then coeff (n / q) F else 0 := by
  rw [coeff_subst_X_pow hq]
  simp

noncomputable def Sx : ℚ⟦X⟧ := Sodd.subst (X ^ 2 : ℚ⟦X⟧)

noncomputable def Wx : ℚ⟦X⟧ := (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) * (1 + 2 * X ^ 2 * Sx)

lemma Wx_sq : Wx ^ 2 = (1 - X ^ 2) * (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) := by
  have ha : HasSubst (X ^ 2 : ℚ⟦X⟧) := HasSubst.X_pow (by norm_num)
  have h := congrArg (substAlgHom ha) Wt_sq
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, substAlgHom_X ha,
    coe_substAlgHom] at h
  rw [Wx, Sx]
  exact h

lemma coeff_Sx (j : ℕ) : coeff j Sx = if 2 ∣ j then (rs (2 * (j / 2) + 1) : ℚ) else 0 := by
  rw [Sx, coeff_sub_X_pow 2 (by norm_num)]
  simp [Sodd]

noncomputable def Gs : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

noncomputable def Rs : ℚ⟦X⟧ := PowerSeries.mk fun n => (rs n : ℚ)

lemma hGR : (1 - X) * Gs = Rs := by
  ext n
  rcases n with _ | n
  · simp [Gs, Rs, a_rs]
  · rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp only [Gs, Rs, coeff_mk]
    rw [a_rs, a_rs, sum_range_succ _ (n + 1)]
    push_cast
    ring

lemma hRs : Rs = 1 + (X + 2 * X ^ 2) * Sx := by
  ext n
  rw [add_mul, mul_assoc, map_add, map_add, coeff_one,
    show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [Rs, rs, T_zero]
  · rw [coeff_succ_X_mul, coeff_Sx 0, if_pos (dvd_zero 2)]
    simp [Rs]
  · rw [coeff_succ_X_mul, if_neg (show n + 1 + 1 ≠ 0 by omega),
      if_pos (show 2 ≤ n + 1 + 1 by omega), show n + 1 + 1 - 2 = n by omega, coeff_Sx, coeff_Sx]
    simp only [Rs, coeff_mk]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj
      rw [if_neg (show ¬ 2 ∣ j + j + 1 by omega), if_pos (show 2 ∣ j + j by omega),
        show (j + j) / 2 = j by omega, show j + j + 1 + 1 = 2 * j + 2 by ring, rs_even]
      push_cast
      ring
    · subst hj
      rw [if_pos (show 2 ∣ 2 * j + 1 + 1 by omega), if_neg (show ¬ 2 ∣ 2 * j + 1 by omega),
        show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by ring]
      ring

/-- The entry's series in terms of the square root W. -/
lemma hG : 2 * X * (1 - X) * ((1 - 4 * X ^ 2) * (1 - 5 * X ^ 2)) * Gs =
    (1 + 2 * X) * Wx - (1 - 4 * X ^ 2) * (1 - 5 * X ^ 2) := by
  have h := hGR.trans hRs
  unfold Wx
  linear_combination (2 * X * ((1 - 4 * X ^ 2) * (1 - 5 * X ^ 2))) * h

/-! ### The recurrence -/

/-- W satisfies a first-order equation, from W^2 = (1 - X^2)(1 - 4X^2)(1 - 5X^2). -/
lemma ode0 : (2 - 20 * X ^ 2 + 58 * X ^ 4 - 40 * X ^ 6) * θ Wx = (-20 * X ^ 2 + 116 * X ^ 4 - 120 * X ^ 6) * Wx := by
  have h := congrArg θ Wx_sq
  simp only [θ_sub, θ_mul, θ_sq, θ_X, θ_ofNat, θ_one] at h
  linear_combination (-2 * θ Wx) * Wx_sq + Wx * h

-- Differentiate once and eliminate the square root.
set_option maxHeartbeats 1600000 in
private lemma ode : θ (Gs) - X^1*θ (Gs) - C 10*(X^2*θ (Gs)) + C 10*(X^3*θ (Gs)) + C 29*(X^4*θ (Gs)) - C 29*(X^5*θ (Gs)) - C 20*(X^6*θ (Gs)) + C 20*(X^7*θ (Gs))
    + (Gs - C 4*(X^1*Gs) - C 12*(X^2*Gs) + C 36*(X^3*Gs) + C 33*(X^4*Gs) - C 84*(X^5*Gs) - C 10*(X^6*Gs) + C 40*(X^7*Gs)) =
    1 + C 2*(X^1) - C 6*(X^2) - C 8*(X^3) + C 5*(X^4) := by
  have e := hG
  have h := congrArg θ e
  simp only [θ_add,θ_mul,θ_neg,θ_sub,θ_one,θ_ofNat,θ_X,θ_X_pow] at h
  push_cast at h
  simp only [map_ofNat]
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  apply mul_left_cancel₀ (show (4-36*X^2+80*X^4 : ℚ⟦X⟧) ≠ 0 by
    intro w
    rw [← map_ofNat C 4] at w
    have := congrArg constantCoeff w
    norm_num at this)
  linear_combination (4*X*(40*X^5-5*X^4-41*X^3+6*X^2+7*X-1)) * e + (2-20*X^2+58*X^4-40*X^6) * h + (2*X+1) * ode0

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026767.main := by
  intro n hn
  have h := congrArg (coeff n) ode
  simp (disch := omega) only [map_add,map_sub,neg_mul,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,
    coeff_one,coeff_θ,Gs,coeff_mk,if_pos,if_neg,Nat.cast_sub] at h
  qify
  linear_combination h
