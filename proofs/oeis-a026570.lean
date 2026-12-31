import OMAStatements.S_oeis_a026570
-- Credit: @yongukpark

-- Adapted from @jleguina's proof of Mathar's recurrence for the
-- Kimberling array. A quadratic invariant replaces the kernel root.
open Finset PowerSeries OMA.S_oeis_a026570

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

lemma T_zero (i : ℕ) : T i 0 = 1 := by
  cases i with
  | zero => rfl
  | succ i => rw [T, if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_one (i : ℕ) : T (i + 1) 1 = (i + 2) / 2 := by
  rw [T, if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]

lemma T_rec (i j : ℕ) (h1 : 2 ≤ j) (h2 : j ≤ 2 * i) :
    T (i + 1) j = T i (j - 2) + T i j + (if (i + 1 + j) % 2 = 0 then T i (j - 1) else 0) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split_ifs <;> ring

lemma symm_row (n i j : ℕ) (h : i+j=2*n) : T n i = T n j := by
  induction n generalizing i j with
  | zero => rw [show i=j by omega]
  | succ n ih =>
    conv_lhs => rw [T]
    conv_rhs => rw [T]
    simp only [if_neg (show ¬2*(n+1) < i by omega), if_neg (show ¬2*(n+1) < j by omega),
      show (i=0 ∨ i=2*(n+1)) ↔ (j=0 ∨ j=2*(n+1)) by omega,
      show (i=1 ∨ i=2*(n+1)-1) ↔ (j=1 ∨ j=2*(n+1)-1) by omega,
      show (n+1+i)%2 = (n+1+j)%2 by omega]
    split_ifs <;> first | rfl | (
      have := ih (i-2) j (by omega)
      have := ih (i-1) (j-1) (by omega)
      have := ih i (j-2) (by omega)
      omega)

def v (n s : ℕ) : ℕ := if s ≤ n then T n (n - s) else 0

lemma v_big (n s : ℕ) (h : n < s) : v n s = 0 := by
  rw [v, if_neg (by omega)]

lemma v_eqT (n s : ℕ) (h : s ≤ n) : v n s = T n (n - s) := by
  rw [v, if_pos h]

/-- The middle column: v(n+1, 0) = v(n, 0) + 2 v(n, 1), by the symmetry of the rows. -/
lemma v_edge (n : ℕ) : v (n + 1) 0 = v n 0 + 2 * v n 1 := by
  rcases n with _ | n
  · decide
  · have hs := symm_row (n+1) n (n+2) (by omega)
    rw [v_eqT _ _ (by omega), v_eqT _ _ (by omega), v_eqT _ _ (by omega),
      show n + 1 + 1 - 0 = n + 2 by omega, show n + 1 - 0 = n + 1 by omega,
      show n + 1 - 1 = n by omega, T_rec (n + 1) (n + 2) (by omega) (by omega), if_pos (by omega),
      show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega, ← hs]
    ring

/-- The strings off the middle: from an even value one may also stay. -/
lemma v_rec (n s : ℕ) (hs : 1 ≤ s) :
    v (n + 1) s = v n (s - 1) + v n (s + 1) + (if s % 2 = 0 then v n s else 0) := by
  rcases (show n + 1 < s ∨ s = n + 1 ∨ s = n ∨ s + 1 ≤ n by omega) with h | h | h | h
  · rw [v_big _ _ h, v_big n (s - 1) (by omega), v_big n (s + 1) (by omega), v_big n s (by omega)]
    simp
  · subst h
    rw [v_eqT _ _ le_rfl, Nat.sub_self, T_zero, show n + 1 - 1 = n by omega, v_eqT n n le_rfl,
      Nat.sub_self, T_zero, v_big n (n + 1 + 1) (by omega), v_big n (n + 1) (by omega)]
    simp
  · subst h
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [v_eqT _ _ (by omega), show m + 1 + 1 - (m + 1) = 1 by omega, T_one, v_eqT _ _ (by omega),
      show m + 1 - (m + 1 - 1) = 1 by omega, show m + 1 = m + 1 by rfl, T_one,
      v_big _ (m + 1 + 1) (by omega), v_eqT _ (m + 1) le_rfl, Nat.sub_self, T_zero]
    split_ifs with h <;> omega
  · rw [v_eqT _ _ (by omega), v_eqT n (s - 1) (by omega), v_eqT n (s + 1) (by omega),
      v_eqT n s (by omega), T_rec n (n + 1 - s) (by omega) (by omega),
      show (n + 1 + (n + 1 - s)) % 2 = s % 2 by omega, show n + 1 - s - 2 = n - (s + 1) by omega,
      show n + 1 - s - 1 = n - s by omega, show n + 1 - s = n - (s - 1) by omega]
    ring

noncomputable def F (s : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (v n s : ℚ)

lemma edge : F 0 = 1 + X * (F 0 + F 1 + F 1) := by
  ext n
  rcases n with _ | m
  · have : v 0 0 = 1 := by decide
    simp [F, this]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
    simp only [F, map_add, coeff_mk]
    rw [v_edge m]
    push_cast
    ring

lemma step (s : ℕ) (h : 0 < s) :
    F s = X * (F (s-1) + F (s+1) + if s%2=0 then F s else 0) := by
  ext n
  cases n with
  | zero => simp [F,v_big _ _ h]
  | succ n =>
    split <;> simp_all only [F,coeff_succ_X_mul,map_add,coeff_mk,v_rec n s h,
      if_true,if_false,Nat.cast_add,Nat.cast_zero,map_zero,add_zero]

private noncomputable abbrev A (m : ℕ) := F (2*m)
private noncomputable abbrev D : ℚ⟦X⟧ := 1-X-2*X^2

lemma odd_step (m : ℕ) : F (2*m+1) = X * (A m + A (m+1)) := by
  simpa [A,mul_add] using step (2*m+1) (by omega)

lemma even_step (m : ℕ) : D*A (m+1) = X^2*(A m + A (m+2)) := by
  have h : A (m+1) = X * (F (2*m+1) + F (2*(m+1)+1) + A (m+1)) := by
    simpa [A,mul_add,show 2*m+2-1=2*m+1 by omega] using step (2*m+2) (by omega)
  unfold D
  linear_combination (1)*h + X*odd_step m + X*odd_step (m+1)

-- It is independent of m, and each coefficient vanishes far enough out.
private noncomputable def invariant (m : ℕ) : ℚ⟦X⟧ :=
  (X^2*A m - D*A (m+1))*A m + (X^2*A (m+1))*A (m+1)

private lemma vanish : invariant 0 = 0 := by
  have same (m : ℕ) : invariant 0 = invariant m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih]
      unfold invariant
      linear_combination (A (m+2)-A m) * even_step m
  ext n
  rw [same (n+1),invariant,map_add,map_zero]
  have z (B : ℚ⟦X⟧) (m : ℕ) (h : n < m) : coeff n (B*A m) = 0 := by
    apply coeff_mul_low
    intro j hj
    simp [A,F,v_big j (2*m) (by omega)]
  rw [z _ _ (by omega),z _ _ (by omega),add_zero]

lemma KL : F 0 ^ 2 * (1 - 2 * X - 3 * X ^ 2 + 4 * X ^ 3) = (1)^2 := by
  have b : D*A 0-2*X^2*A 1 = 1 := by
    change (1-X-2*X^2)*F 0-2*X^2*F 2 = _
    have h : F 1 = X * (F 0 + F 2) := odd_step 0
    linear_combination (1)*edge + 2*X*h
  have v := vanish
  unfold invariant at v
  change A 0^2 * _ = _
  unfold D at *
  linear_combination ((1-X-2*X^2)*A 0 - 2*X^2*A 1 + (1))*b - 4*X^2*v

lemma ode0 : (2 - 4 * X - 6 * X ^ 2 + 8 * X ^ 3) * θ (F 0) = (2 * X + 6 * X ^ 2 - 12 * X ^ 3) * F 0 := by
  have h := congrArg θ KL
  simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, Nat.cast_ofNat] at h
  have e : F 0 ≠ 0 := by
    intro u
    simpa [u] using congrArg constantCoeff edge
  apply mul_left_cancel₀ e
  linear_combination h

lemma hF1 : (2 * X) * F 1 = (-1) + (1 - X) * F 0 := by
  linear_combination (-1 : ℚ⟦X⟧) * edge

/-! ### The differential equation and the recurrence -/

-- Differentiate once and eliminate the middle column.
set_option maxHeartbeats 1600000 in
private lemma ode : θ (F 1) - C 2*(X^1*θ (F 1)) - C 3*(X^2*θ (F 1)) + C 4*(X^3*θ (F 1))
    + (F 1 - C 2*(X^1*F 1) - C 7*(X^2*F 1) + C 6*(X^3*F 1)) =
    C 2*(X^1) - X^2 := by
  have e := hF1
  have h := congrArg θ e
  simp only [θ_add,θ_mul,θ_neg,θ_sub,θ_one,θ_ofNat,θ_X,θ_X_pow] at h
  push_cast at h
  simp only [map_ofNat]
  apply mul_left_cancel₀ (show (4*X : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (by intro w; rw [← map_ofNat C 4] at w; have := congrArg constantCoeff w; rw [constantCoeff_C,map_zero] at this; norm_num at this) X_ne_zero)
  linear_combination (4*X^2*(X-2)) * e + (2-4*X-6*X^2+8*X^3) * h + (1-X) * ode0

private lemma value (m : ℕ) (hm : 1 ≤ m) : v m 1 = a m := by rw [v,if_pos hm,a]

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026570.main := by
  intro n hn
  have h := congrArg (coeff n) ode
  simp (disch := omega) only [map_add,map_sub,neg_mul,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,
    coeff_one,coeff_θ,F,coeff_mk,if_pos,if_neg,value,Nat.cast_sub] at h
  qify
  linear_combination h
