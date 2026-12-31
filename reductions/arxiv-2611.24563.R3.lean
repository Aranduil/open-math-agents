import OMAStatements.S_arxiv_2611_24563
-- Credit: @Qwert-ly

namespace OMA.R_arxiv_2611_24563_R3

open Finset Polynomial
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient newtonCoefficient)

/- R3. Only the three interior comparisons in H1, H2 and H3 remain.
   The recurrence is identified with the original Newton coefficients
   by finite binomial transforms. The height-zero comparisons use the
   gamma-column tests and first pair of columns from @brownjasonlee,
   following the positive refinements in R2 and @PythonProgrammer77.
   See newton_support, first_schur_rows and last_newton_center for the
   unconditional results in the notation of the target. -/

/- We introduce a height a counting the marked pairs. At height zero, shifting
   the polynomial variable by y just appends the new endpoint to the product. -/

section Pairs
variable {A : Type*} [CommRing A] (y : A)

lemma paired_exists :
    ∃ R : ℕ → ℕ → A[X],
      (∀ a, R 0 a = if a = 0 then 1 else 0) ∧
      ∀ m a, R (m+1) a =
        (X + (m : A[X])) * (R m a).comp (X + C y) +
        (m : A[X]) * (a : A[X]) * (R (m-1) (a-1)).comp (X + C y) := by
  let e : ℕ → A[X] := fun a => if a = 0 then 1 else 0
  let F : ℕ → (ℕ → A[X]) × (ℕ → A[X]) :=
    Nat.rec (motive := fun _ => (ℕ → A[X]) × (ℕ → A[X])) (e, e) fun m v =>
      (fun a => (X + (m : A[X])) * (v.1 a).comp (X + C y) +
        (m : A[X]) * (a : A[X]) * (v.2 (a-1)).comp (X + C y), v.1)
  refine ⟨fun m => (F m).1, fun _ => rfl, ?_⟩
  intro m a
  cases m <;> rfl

variable {R : ℕ → ℕ → A[X]}
variable (h0 : ∀ a, R 0 a = if a = 0 then 1 else 0)
variable (hs : ∀ m a, R (m+1) a =
        (X + (m : A[X])) * (R m a).comp (X + C y) +
        (m : A[X]) * (a : A[X]) * (R (m-1) (a-1)).comp (X + C y))

include h0 hs

lemma paired_above (m a : ℕ) (h : m < a) : R m a = 0 := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    cases m with
    | zero => rw [h0, if_neg (by omega)]
    | succ m =>
      rw [hs, ih m (by omega) a (by omega), ih (m-1) (by omega) (a-1) (by omega)]
      simp

omit h0 hs in
lemma shift_algebra {B : Type*} [CommRing B] (x y m a u v w z s t : B)
    (hu : u - y * v = s + m * y * w)
    (hw : a * (z - y * w) = a * t + (s - (x + (m-1)) * w) * y) :
    (x + m) * u + m * a * z - y * ((x + m) * v + m * (a + 1) * w) =
      (x + (1 + y) * m) * s + m * a * t := by
  calc
    _ = (x+m) * (u-y*v) + m * (a*(z-y*w)) - m*y*w := by ring
    _ = _ := by rw [hu, hw]; ring

/- A second recurrence in the same height has no translation.
   The cancellation uses only the preceding two layers. -/
lemma paired_dual (m a : ℕ) :
    R (m+1) a - C y * R (m+1) (a+1) =
      (X + (1 + C y) * (m : A[X])) * R m a +
        (m : A[X]) * (a : A[X]) * R (m-1) (a-1) := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    have shift (b i : ℕ) (hi : i ≤ m) :
        (R i b).comp (X + C y) - C y * (R i (b+1)).comp (X + C y) =
          R i b + (i : A[X]) * C y * (R (i-1) b).comp (X + C y) := by
      cases i with
      | zero => by_cases hb : b = 0 <;> simp [h0, hb]
      | succ i =>
        have h := congrArg (fun p : A[X] => p.comp (X + C y)) (ih i (by omega) b)
        simp only [sub_comp, mul_comp, C_comp, add_comp, X_comp, one_comp, natCast_comp] at h
        rw [h, hs i b, Nat.succ_sub_one, Nat.cast_succ]
        ring
    cases m with
    | zero =>
      rw [hs 0 a, hs 0 (a+1)]
      by_cases ha : a = 0 <;> simp [h0, ha]
    | succ m =>
      rw [hs (m+1) a, hs (m+1) (a+1), Nat.succ_sub_one, Nat.cast_succ a]
      apply shift_algebra _ _ _ _ _ _ _ _ _ _ (shift a (m+1) le_rfl)
      cases a with
      | zero => simp [hs m 0]
      | succ a =>
        simp only [Nat.succ_sub_one]
        rw [shift a m (by omega), hs m (a+1), Nat.succ_sub_one,
          Nat.cast_succ m]
        ring

lemma paired_product (m : ℕ) :
    R m 0 = ∏ i ∈ range m, (X + C ((i : A) + (↑(m-1-i : ℕ) : A) * y)) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [hs m 0, ih, Polynomial.prod_comp, prod_range_succ, Nat.succ_sub_one, Nat.sub_self]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, C_eq_natCast]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [add_comp, X_comp, C_comp, show m-i = m-1-i+1 by omega, Nat.cast_add, Nat.cast_one]
    simp only [map_add, map_mul, map_one]
    ring
end Pairs

lemma chern_product (d k : ℕ) (hk : k ≤ d+1) :
    chernAtOne k d =
    (∏ i ∈ range (d+1),
      (X + C ((i : ℤ[X]) + (↑(d-i : ℕ) : ℤ[X]) * X))).coeff (d+1-k) := by
  have hv : (univ : Finset (Fin (d+1))).map ⟨Fin.val, Fin.val_injective⟩ = range (d+1) := by
    ext i
    simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_range]
    exact ⟨fun ⟨j, h⟩ => h ▸ j.isLt, fun h => ⟨⟨i, h⟩, rfl⟩⟩
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_range]; omega), card_range,
    Nat.sub_sub_self hk, ← hv, powersetCard_map]
  simp [chernAtOne, prod_map]

/- Finite binomial transform. The extra slot for a pair is tracked by a, so
   all shifts have nonnegative binomial indices. -/
section Transform
variable {A : Type*} [CommRing A]

lemma choose_balance (m i : ℕ) :
    (m.choose i : A) * i + (m.choose (i+1) : A) * (i+1 : A) =
      (m : A) * (m.choose i : A) := by
  have h := Nat.add_one_mul_choose_eq m i
  rw [Nat.choose_succ_succ] at h
  have h' := congrArg (fun t : ℕ => (t : A)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h'
  linear_combination -h'

lemma choose_height (m i : ℕ) :
    (m.choose (i+1) : A) * (i+1 : A) =
      (m : A) * ((m-1).choose i : A) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun z : ℕ => (z : A)) (Nat.add_one_mul_choose_eq m i).symm

lemma sum_previous (f : ℤ → A) (c : ℕ → A) (m : ℕ)
    (hf : f (-1) = 0) (hc : c (m+1) = 0) :
    (∑ i ∈ range (m+1), c i * f ((i : ℤ)-1)) =
      ∑ i ∈ range (m+1), c (i+1) * f i := by
  rw [sum_range_succ' _ m, sum_range_succ _ m]
  simp [hf, hc]

lemma binom_advance (f : ℤ → A) (k m : ℕ) :
    (∑ i ∈ range (m+2), ((m+1).choose (k+1+i) : A) * f i) =
      (∑ i ∈ range (m+1), (m.choose (k+1+i) : A) * f i) +
        ∑ i ∈ range (m+1), (m.choose (k+i) : A) * f i := by
  rw [sum_range_succ _ (m+1), Nat.choose_eq_zero_of_lt (show m+1 < k+1+(m+1) by omega)]
  rw [Nat.cast_zero, zero_mul, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show k+1+i = k+i+1 by omega, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

lemma binom_down (f : ℤ → A) (k m : ℕ) (hf : f (-1) = 0) :
    (∑ i ∈ range (m+1), (m.choose (k+i) : A) * (f i + f ((i : ℤ)-1))) =
      ∑ i ∈ range (m+2), ((m+1).choose (k+1+i) : A) * f i := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_previous f (fun i => (m.choose (k+i) : A)) m hf (by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]), binom_advance, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show k+(i+1) = k+1+i by omega]

lemma binom_same (f : ℤ → A) (k m : ℕ) (hf : f (-1) = 0) :
    (∑ i ∈ range (m+1), ((m.choose (k+i) : A) * ((↑(k+i : ℕ)) : A)) *
        (f i + f ((i : ℤ)-1))) =
      (m : A) * ∑ i ∈ range (m+1), (m.choose (k+i) : A) * f i := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_previous f (fun i => (m.choose (k+i) : A) * (↑(k+i : ℕ) : A)) m hf (by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul])]
  rw [← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.add_assoc, Nat.cast_succ, ← add_mul, choose_balance, mul_assoc]

lemma binom_up (f : ℤ → A) (n a m : ℕ) :
    (∑ i ∈ range (m+1), (m.choose (n+a+i) : A) * (↑(n+a+i : ℕ) : A) *
        ((a : A) * f i)) =
      (m : A) * a * ∑ i ∈ range (m-1+1), ((m-1).choose (n+(a-1)+i) : A) * f i := by
  cases a with
  | zero => simp
  | succ a =>
    cases m with
    | zero =>
      simp [Nat.choose_eq_zero_of_lt (show 0 < n+(a+1) by omega)]
    | succ m =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one, sum_range_succ _ (m+1)]
      rw [Nat.choose_eq_zero_of_lt (show m+1 < n+(a+1)+(m+1) by omega)]
      simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show n+(a+1)+i = n+a+i+1 by omega, Nat.cast_succ (n+a+i),
        choose_height (A := A) (m+1) (n+a+i), Nat.succ_sub_one]
      ring

variable (y : A) {P : ℕ → ℕ → ℤ → A} {D : ℕ → ℕ → ℕ → A}
variable (p0 : ∀ a r, P 0 a r = if a = 0 ∧ r = 0 then 1 else 0)
variable (ps : ∀ n a r, P (n+1) a r =
    ((n : A) + a + (r : A)) * ((a : A) * P n (a-1) r +
      (1+y) * (P n a r + P n a (r-1))) +
    y * (P n (a+1) r + P n (a+1) (r-1)))
variable (hd : ∀ n a m, D n a m =
    ∑ i ∈ range (m+1), (m.choose (n+a+i) : A) * P n a i)

include p0 ps in
lemma transfer_neg (n a : ℕ) (r : ℤ) (hr : r < 0) : P n a r = 0 := by
  induction n generalizing a r with
  | zero => rw [p0, if_neg (by omega)]
  | succ n ih =>
    rw [ps, ih (a-1) r hr, ih a r hr, ih a (r-1) (by omega),
      ih (a+1) r hr, ih (a+1) (r-1) (by omega)]
    simp

include hd in
lemma binom_above (n a m : ℕ) (h : m < n+a) : D n a m = 0 := by
  rw [hd]
  refine sum_eq_zero fun i _ => ?_
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

include p0 hd in
lemma binom_zero (a m : ℕ) : D 0 a m = if a = 0 then 1 else 0 := by
  rw [hd]
  by_cases ha : a = 0
  · subst a
    simp [p0]
  · simp [p0, ha]

include p0 ps hd in
lemma binom_step (n a m : ℕ) :
    D (n+1) a (m+1) =
      D (n+1) a m + (1+y) * m * D n a m +
        (m : A) * a * D n (a-1) (m-1) + y * D n (a+1) (m+1) := by
  have hn (a : ℕ) : P n a (-1) = 0 := transfer_neg y p0 ps n a _ (by omega)
  rw [hd, hd, show n+1+a = n+a+1 by omega, binom_advance]
  have ht :
      (∑ i ∈ range (m+1), (m.choose (n+a+i) : A) * P (n+1) a i) =
        (∑ i ∈ range (m+1), (m.choose (n+a+i) : A) * (↑(n+a+i : ℕ) : A) *
          ((a : A) * P n (a-1) i)) +
        (1+y) * (∑ i ∈ range (m+1), ((m.choose (n+a+i) : A) * (↑(n+a+i : ℕ) : A)) *
          (P n a i + P n a ((i : ℤ)-1))) +
        y * ∑ i ∈ range (m+1), (m.choose (n+a+i) : A) *
          (P n (a+1) i + P n (a+1) ((i : ℤ)-1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ps, Int.cast_natCast, Nat.cast_add, Nat.cast_add]
    ring
  rw [ht, binom_up (P n (a-1)), binom_same _ _ _ (hn a), binom_down _ _ _ (hn (a+1)),
    hd n a m, hd n (a-1) (m-1), hd n (a+1) (m+1), ← Nat.add_assoc n a 1]
  ring
end Transform

section Characterization
variable {A : Type*} [CommRing A] (y : A)
variable {R : ℕ → ℕ → A[X]} {D E : ℕ → ℕ → ℕ → A}

lemma paired_coeff_step
    (h0 : ∀ a, R 0 a = if a = 0 then 1 else 0)
    (hs : ∀ m a, R (m+1) a =
        (X + (m : A[X])) * (R m a).comp (X + C y) +
        (m : A[X]) * (a : A[X]) * (R (m-1) (a-1)).comp (X + C y))
    (m a i : ℕ) :
    (R (m+1) a).coeff i =
      (if i = 0 then 0 else (R m a).coeff (i-1)) +
      (1+y) * m * (R m a).coeff i +
      (m : A) * a * (R (m-1) (a-1)).coeff i + y * (R (m+1) (a+1)).coeff i := by
  have h := sub_eq_iff_eq_add.mp (paired_dual y h0 hs m a)
  have he : (X * R m a).coeff i = if i = 0 then 0 else (R m a).coeff (i-1) := by
    cases i <;> simp [coeff_X_mul]
  have e₁ : (1 + C y) * (m : A[X]) = C ((1+y) * (m : A)) := by simp
  have e₂ : (m : A[X]) * (a : A[X]) = C ((m : A) * a) := by simp
  rw [h, e₁, e₂, add_mul]
  simp only [coeff_add, he, coeff_C_mul]

variable (hD0 : ∀ a m, D 0 a m = if a = 0 then 1 else 0)
variable (hDs : ∀ n a m, D (n+1) a (m+1) =
      D (n+1) a m + (1+y) * m * D n a m +
        (m : A) * a * D n (a-1) (m-1) + y * D n (a+1) (m+1))
variable (hDz : ∀ n a m, m < n+a → D n a m = 0)
variable (hE : ∀ m a i, E m a i = if a+i ≤ m then D (m-(a+i)) a m else 0)

include hD0 hDs hDz hE in
lemma dual_index (m a i : ℕ) :
    E (m+1) a i =
      (if i = 0 then 0 else E m a (i-1)) +
      (1+y) * m * E m a i +
      (m : A) * a * E (m-1) (a-1) i + y * E (m+1) (a+1) i := by
  by_cases hi : a+i ≤ m
  · let n := m-(a+i)
    have he : E (m+1) a i = D (n+1) a (m+1) := by
      rw [hE, if_pos (by omega), show m+1-(a+i) = n+1 by omega]
    have hp : (if i = 0 then 0 else E m a (i-1)) = D (n+1) a m := by
      split
      · exact (hDz _ _ _ (by omega)).symm
      · rw [hE, if_pos (by omega), show m-(a+(i-1)) = n+1 by omega]
    have hu : (m : A) * a * E (m-1) (a-1) i = (m : A) * a * D n (a-1) (m-1) := by
      by_cases ha : a = 0
      · simp [ha]
      rw [hE, if_pos (by omega), show m-1-(a-1+i) = n by omega]
    have hl : E (m+1) (a+1) i = D n (a+1) (m+1) := by
      rw [hE, if_pos (by omega), show m+1-(a+1+i) = n by omega]
    rw [he, hp, hu, hl, hE, if_pos hi]
    exact hDs n a m
  · have hu : (m : A) * a * E (m-1) (a-1) i = 0 := by
      by_cases h : m = 0
      · simp [h]
      rw [hE, if_neg (by omega), mul_zero]
    rw [hu, hE (m+1) (a+1), if_neg (show ¬a+1+i ≤ m+1 by omega), hE m a i, if_neg hi,
      mul_zero, mul_zero, add_zero, add_zero, add_zero]
    by_cases ha : a+i = m+1
    · rw [hE (m+1) a i, ha, if_pos le_rfl, Nat.sub_self, hD0]
      split
      · rename_i hz
        subst a
        rw [if_neg (by omega), hE, if_pos (by omega), show m-(0+(i-1)) = 0 by omega, hD0,
          if_pos rfl]
      · split
        · rfl
        rw [hE, if_pos (by omega), show m-(a+(i-1)) = 0 by omega, hD0, if_neg (by assumption)]
    · rw [hE, if_neg (by omega)]
      split
      · rfl
      rw [hE, if_neg (by omega)]

include hD0 hDs hDz hE in
lemma paired_coeff_eq
    (h0 : ∀ a, R 0 a = if a = 0 then 1 else 0)
    (hs : ∀ m a, R (m+1) a =
        (X + (m : A[X])) * (R m a).comp (X + C y) +
        (m : A[X]) * (a : A[X]) * (R (m-1) (a-1)).comp (X + C y))
    (m a i : ℕ) : (R m a).coeff i = E m a i := by
  induction m using Nat.strong_induction_on generalizing a i with
  | h m ih =>
    cases m with
    | zero =>
      rw [h0, hE]
      cases a <;> cases i <;> simp [hD0, coeff_one]
    | succ m =>
      suffices hu : ∀ b a : ℕ, m+1 < b+a → (R (m+1) a).coeff i = E (m+1) a i by
        exact hu (m+2) a (by omega)
      intro b
      induction b with
      | zero =>
        intro a ha
        rw [paired_above y h0 hs _ _ (by omega), coeff_zero, hE, if_neg (by omega)]
      | succ b hb =>
        intro a ha
        rw [paired_coeff_step y h0 hs, dual_index y hD0 hDs hDz hE, hb (a+1) (by omega),
          ih m (by omega), ih m (by omega), ih (m-1) (by omega)]

end Characterization

section Identification
variable {P : ℕ → ℕ → ℤ → ℤ[X]}
variable (p0 : ∀ a r, P 0 a r = if a = 0 ∧ r = 0 then 1 else 0)
variable (ps : ∀ n a r, P (n+1) a r =
    ((n : ℤ[X]) + (a : ℤ[X]) + (r : ℤ[X])) * ((a : ℤ[X]) * P n (a-1) r +
      (1+X) * (P n a r + P n a (r-1))) +
    X * (P n (a+1) r + P n (a+1) (r-1)))

include p0 ps in
lemma chern_sum (k d : ℕ) :
    chernAtOne k d = ∑ i ∈ range (d+2), ((d+1).choose (k+i) : ℤ[X]) * P k 0 i := by
  let D := fun n a m : ℕ => ∑ i ∈ range (m+1), (m.choose (n+a+i) : ℤ[X]) * P n a i
  let E := fun m a i : ℕ => if a+i ≤ m then D (m-(a+i)) a m else 0
  have hd : ∀ n a m, D n a m =
      ∑ i ∈ range (m+1), (m.choose (n+a+i) : ℤ[X]) * P n a i := fun _ _ _ => rfl
  change chernAtOne k d = D k 0 (d+1)
  by_cases hk : k ≤ d+1
  · obtain ⟨R, h0, hs⟩ := paired_exists (X : ℤ[X])
    have hc := paired_coeff_eq X (E := E) (binom_zero p0 hd) (binom_step X p0 ps hd)
      (binom_above hd) (fun _ _ _ => rfl) h0 hs (d+1) 0 (d+1-k)
    rw [paired_product X h0 hs, Nat.succ_sub_one, ← chern_product d k hk] at hc
    simpa [E, Nat.sub_sub_self hk] using hc
  · rw [binom_above hd _ _ _ (by omega)]
    apply sum_eq_zero
    intro s hs
    have hh := mem_powersetCard.mp hs
    have hb := card_le_card hh.1
    rw [hh.2, card_univ, Fintype.card_fin] at hb
    omega

end Identification

lemma choose_delta (m N : ℕ) :
    (∑ d ∈ range (N+1), (-1 : ℤ) ^ (N-d) * (N.choose d : ℤ) * (d.choose m : ℤ)) =
      if N = m then 1 else 0 := by
  have h := fwdDiff_iter_choose_zero m N
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_id, Nat.cast_id] using h

lemma choose_shift_delta (m N : ℕ) :
    (∑ d ∈ range (N+1), (-1 : ℤ) ^ (N-d) * (N.choose d : ℤ) * ((d+1).choose m : ℤ)) =
      (if N = m then 1 else 0) + (if N+1 = m then 1 else 0) := by
  cases m with
  | zero => simpa using choose_delta 0 N
  | succ m =>
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib, choose_delta,
      Nat.succ.injEq]
    rw [add_comm]

lemma sum_diagonal (f : ℤ → ℤ) (hz : ∀ r, r < 0 → f r = 0) (k M b : ℕ) (hm : M ≤ b) :
    (∑ i ∈ range (b+1), (if M = k+i then (1 : ℤ) else 0) * f i) = f ((M : ℤ)-k) := by
  by_cases hk : k ≤ M
  · rw [sum_eq_single_of_mem (M-k) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega), one_mul, Nat.cast_sub hk]
    · intro i _ hi
      rw [if_neg (by omega), zero_mul]
  · rw [hz _ (by omega)]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), zero_mul]

lemma recover_shifted (f : ℤ → ℤ) (g : ℕ → ℤ) (hz : ∀ r, r < 0 → f r = 0) (k N : ℕ)
    (h : ∀ d : ℕ, g d = ∑ i ∈ range (d+2), ((d+1).choose (k+i) : ℤ) * f i) :
    (∑ d ∈ range (N+1), (-1 : ℤ) ^ (N-d) * (N.choose d : ℤ) * g d) =
      f ((N : ℤ)-k) + f ((N : ℤ)-k+1) := by
  have extn (d : ℕ) (hd : d ∈ range (N+1)) :
      g d = ∑ i ∈ range (N+2), ((d+1).choose (k+i) : ℤ) * f i := by
    rw [h d]
    have hd' := mem_range.mp hd
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  calc
    _ = ∑ d ∈ range (N+1), ∑ i ∈ range (N+2),
        (-1 : ℤ) ^ (N-d) * (N.choose d : ℤ) * ((d+1).choose (k+i) : ℤ) * f i := by
          refine sum_congr rfl fun d hd => ?_
          rw [extn d hd, Finset.mul_sum]
          simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm]
      simp only [← Finset.sum_mul, choose_shift_delta, add_mul, sum_add_distrib]
      rw [sum_diagonal f hz k N (N+1) (by omega),
        sum_diagonal f hz k (N+1) (N+1) le_rfl, Nat.cast_succ, add_sub_right_comm]

section
variable {P : ℕ → ℕ → ℤ → ℤ[X]}
variable (p0 : ∀ a r, P 0 a r = if a = 0 ∧ r = 0 then 1 else 0)
variable (ps : ∀ n a r, P (n+1) a r =
    ((n : ℤ[X]) + (a : ℤ[X]) + (r : ℤ[X])) * ((a : ℤ[X]) * P n (a-1) r +
      (1+X) * (P n a r + P n a (r-1))) +
    X * (P n (a+1) r + P n (a+1) (r-1)))
include p0 ps

lemma shifted_identification (k j N : ℕ) :
    newtonCoefficient k j N =
      ((1-X) * P k 0 ((N : ℤ)-k)).coeff j +
      ((1-X) * P k 0 ((N : ℤ)-k+1)).coeff j := by
  have hc (d : ℕ) : schurCoefficient k j d = ((1-X) * chernAtOne k d).coeff j := by
    rw [sub_mul, one_mul, coeff_sub, schurCoefficient]
    cases j <;> simp [coeff_X_mul]
  refine recover_shifted (fun r => ((1-X) * P k 0 r).coeff j)
    (schurCoefficient k j) ?_ k N ?_
  · intro r hr
    rw [transfer_neg X p0 ps k 0 r hr, mul_zero, coeff_zero]
  · intro d
    rw [hc, chern_sum p0 ps, Finset.mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, coeff_natCast_mul]

end

/- Refine the shifted array by p, the number of pairs already closed.
   An unpaired step contributes 1+X and a completed pair contributes X. -/

lemma gamma_exists :
    ∃ G : ℕ → ℕ → ℤ → ℤ → ℤ,
      (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) ∧
      ∀ n a p r, G (n+1) a p r =
        ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
          (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)) := by
  let G : ℕ → ℕ → ℤ → ℤ → ℤ := Nat.rec (motive := fun _ => ℕ → ℤ → ℤ → ℤ)
    (fun a p r => if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
    (fun n f a p r => ((n : ℤ)+a+r) * (a * f (a-1) p r + f a p r + f a p (r-1)) +
      (f (a+1) (p-1) r + f (a+1) (p-1) (r-1)))
  exact ⟨G, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

section GammaSupport
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

lemma gamma_region (n a : ℕ) (p r : ℤ) (h : G n a p r ≠ 0) :
    0 ≤ p ∧ (a : ℤ)+2*p ≤ n ∧ 0 ≤ r ∧ (a : ℤ)+p+r ≤ n ∧
        (n = 0 ∨ 0 < a ∨ 0 < p ∨ 0 < r) := by
  induction n generalizing a p r with
  | zero =>
    rw [g0] at h
    split at h <;> omega
  | succ n ih =>
    rw [gs] at h
    have hor : (((n : ℤ)+a+r) ≠ 0 ∧
        ((a ≠ 0 ∧ G n (a-1) p r ≠ 0) ∨ G n a p r ≠ 0 ∨ G n a p (r-1) ≠ 0)) ∨
        G n (a+1) (p-1) r ≠ 0 ∨ G n (a+1) (p-1) (r-1) ≠ 0 := by
      by_contra! hn
      rcases hn with ⟨hn, h₂, h₃⟩
      rw [h₂, h₃, add_zero, add_zero] at h
      by_cases ht : (n : ℤ)+a+r = 0
      · simp [ht] at h
      obtain ⟨h₀, h₁, h₂⟩ := hn ht
      rw [h₁, h₂, add_zero, add_zero] at h
      by_cases ha : a = 0
      · simp [ha] at h
      simp [h₀ ha] at h
    rcases hor with ⟨ht, ⟨ha,hf⟩ | hf | hf⟩ | hf | hf
    · have := ih _ _ _ hf
      omega
    · have := ih _ _ _ hf
      omega
    · have := ih _ _ _ hf
      omega
    · have := ih _ _ _ hf
      omega
    · have := ih _ _ _ hf
      omega

lemma gamma_nonneg (n a : ℕ) (p r : ℤ) : 0 ≤ G n a p r := by
  induction n generalizing a p r with
  | zero => rw [g0]; split <;> omega
  | succ n ih =>
    by_cases hx : G (n+1) a p r = 0
    · exact hx.ge
    have hr := (gamma_region g0 gs _ _ _ _ hx).2.2.1
    rw [gs]
    exact add_nonneg (mul_nonneg (by omega) (add_nonneg (add_nonneg
      (mul_nonneg (by omega) (ih ..)) (ih ..)) (ih ..))) (add_nonneg (ih ..) (ih ..))

lemma gamma_positive (n a : ℕ) (p r : ℤ) (hv :
    0 ≤ p ∧ (a : ℤ)+2*p ≤ n ∧ 0 ≤ r ∧ (a : ℤ)+p+r ≤ n ∧
        (n = 0 ∨ 0 < a ∨ 0 < p ∨ 0 < r)) : 0 < G n a p r := by
  induction n generalizing a p r with
  | zero => rw [g0, if_pos (by omega)]; exact zero_lt_one
  | succ n ih =>
    have nn := gamma_nonneg g0 gs n
    have hh : 0 < (n : ℤ)+a+r ∨ 0 < p := by omega
    have hc : 0 ≤ (a : ℤ) * G n (a-1) p r :=
      mul_nonneg (by omega) (nn ..)
    rw [gs]
    by_cases hp : 0 < p
    · apply add_pos_of_nonneg_of_pos (mul_nonneg (by omega)
        (add_nonneg (add_nonneg hc (nn ..)) (nn ..)))
      by_cases hr : 0 < r
      · exact add_pos_of_nonneg_of_pos (nn ..) (ih _ _ _ (by omega))
      · exact add_pos_of_pos_of_nonneg (ih _ _ _ (by omega)) (nn ..)
    apply add_pos_of_pos_of_nonneg _ (add_nonneg (nn ..) (nn ..))
    apply mul_pos (by omega)
    by_cases ha : 0 < a ∧ (n = 0 ∨ 1 < a ∨ 0 < r)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (by omega) (ih _ _ _ (by omega))) (nn ..)) (nn ..)
    by_cases hi : (a : ℤ) + r ≤ n
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hc (ih _ _ _ (by omega))) (nn ..)
    exact add_pos_of_nonneg_of_pos (add_nonneg hc (nn ..)) (ih _ _ _ (by omega))

lemma gamma_support (n a : ℕ) (p r : ℤ) :
    G n a p r ≠ 0 ↔ 0 ≤ p ∧ (a : ℤ)+2*p ≤ n ∧ 0 ≤ r ∧ (a : ℤ)+p+r ≤ n ∧
        (n = 0 ∨ 0 < a ∨ 0 < p ∨ 0 < r) :=
  ⟨gamma_region g0 gs n a p r, fun h => ne_of_gt (gamma_positive g0 gs _ _ _ _ h)⟩

end GammaSupport

section Refinement
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {T : ℕ → ℕ → ℤ → ℤ → ℤ[X]}
variable (ht : ∀ n a p r, T n a p r =
    C (G n a p r) * ((1+X)^(n-a-2*p.toNat) * X^p.toNat))
include ht

lemma refined_step (n a : ℕ) (p r : ℤ) :
    T (n+1) a p r =
      ((n : ℤ[X])+(a : ℤ[X])+(r : ℤ[X])) * ((a : ℤ[X]) * T n (a-1) p r +
        (1+X) * (T n a p r + T n a p (r-1))) +
      X * (T n (a+1) (p-1) r + T n (a+1) (p-1) (r-1)) := by
  let b := (1+X : ℤ[X])^(n+1-a-2*p.toNat) * X^p.toNat
  have hu : C (↑a * G n (a-1) p r) * b = (a : ℤ[X]) * T n (a-1) p r := by
    by_cases ha : a = 0
    · simp [ha]
    rw [ht, show n-(a-1)-2*p.toNat = n+1-a-2*p.toNat by omega, map_mul, map_natCast, mul_assoc]
  have hv (s : ℤ) : C (G n a p s) * b = (1+X) * T n a p s := by
    rw [ht]
    by_cases hz : G n a p s = 0
    · simp [hz]
    have ht' := gamma_region g0 gs _ _ _ _ hz
    dsimp only [b]
    rw [show n+1-a-2*p.toNat = n-a-2*p.toNat+1 by omega, pow_succ]
    ring
  have hw (s : ℤ) : C (G n (a+1) (p-1) s) * b = X * T n (a+1) (p-1) s := by
    rw [ht]
    by_cases hz : G n (a+1) (p-1) s = 0
    · simp [hz]
    have ht' := gamma_region g0 gs _ _ _ _ hz
    dsimp only [b]
    rw [show n+1-a-2*p.toNat = n-(a+1)-2*(p-1).toNat by omega,
        show p.toNat = (p-1).toNat+1 by omega, pow_succ]
    ring
  have ec : C r = (r : ℤ[X]) := by
    simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* ℤ[X]) r)
  rw [ht, gs]
  change C _ * b = _
  rw [map_add, add_mul, map_mul, mul_assoc, map_add, map_add, map_natCast, map_natCast,
    ec, map_add, add_mul _ _ b, map_add, add_mul _ _ b, hu, hv r, hv (r-1), map_add, add_mul _ _ b,
    hw r, hw (r-1)]
  ring

lemma sum_refined_succ (n a : ℕ) (r : ℤ) :
    (∑ p ∈ range (n+2), T n a p r) = ∑ p ∈ range (n+1), T n a p r := by
  have hz : G n a ↑(n+1 : ℕ) r = 0 := by
    by_contra h
    have := gamma_region g0 gs _ _ _ _ h
    omega
  rw [sum_range_succ, ht n a ↑(n+1 : ℕ) r, hz, map_zero, zero_mul, add_zero]

lemma sum_refined_pred (n a : ℕ) (r : ℤ) :
    (∑ p ∈ range (n+2), T n a ((p : ℤ)-1) r) = ∑ p ∈ range (n+1), T n a p r := by
  have hz : G n a (-1) r = 0 := by
    by_contra h
    have := gamma_region g0 gs _ _ _ _ h
    omega
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub]
  rw [ht n a (-1) r, hz, map_zero, zero_mul, add_zero]

lemma sum_refined_step (n a : ℕ) (r : ℤ) :
    (∑ p ∈ range (n+2), T (n+1) a p r) =
      ((n : ℤ[X])+(a : ℤ[X])+(r : ℤ[X])) * ((a : ℤ[X]) * (∑ p ∈ range (n+1), T n (a-1) p r) +
        (1+X) * ((∑ p ∈ range (n+1), T n a p r) + ∑ p ∈ range (n+1), T n a p (r-1))) +
      X * ((∑ p ∈ range (n+1), T n (a+1) p r) + ∑ p ∈ range (n+1), T n (a+1) p (r-1)) := by
  simp only [refined_step g0 gs ht n, sum_add_distrib, ← Finset.mul_sum,
    sum_refined_succ g0 gs ht n, sum_refined_pred g0 gs ht n]

omit gs in
lemma sum_refined_zero (a : ℕ) (r : ℤ) :
    (∑ p ∈ range (0+1), T 0 a p r) = if a = 0 ∧ r = 0 then 1 else 0 := by
  rw [Nat.zero_add, sum_range_one, ht, g0]
  by_cases h : a = 0 ∧ r = 0 <;> simp [h]

end Refinement

section
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

lemma newton_gamma_polynomial (k j N : ℕ) :
    let S := fun r : ℤ => ∑ p ∈ range (k+1), G k 0 p r *
      ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j
    newtonCoefficient k j N = S ((N : ℤ)-k) + S ((N : ℤ)-k+1) := by
  let T := fun (n a : ℕ) (p r : ℤ) =>
    C (G n a p r) * ((1+X : ℤ[X])^(n-a-2*p.toNat) * X^p.toNat)
  have ht : ∀ n a p r, T n a p r =
      C (G n a p r) * ((1+X : ℤ[X])^(n-a-2*p.toNat) * X^p.toNat) := fun _ _ _ _ => rfl
  let P := fun (n a : ℕ) (r : ℤ) => ∑ p ∈ range (n+1), T n a p r
  have h := shifted_identification (P := P) (sum_refined_zero g0 ht) (sum_refined_step g0 gs ht) k j N
  intro S
  have hp (r : ℤ) : ((1-X) * P k 0 r).coeff j = S r := by
    dsimp only [P, S]
    rw [Finset.mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun p _ => ?_
    rw [ht, Int.toNat_natCast, Nat.sub_zero, mul_left_comm, coeff_C_mul]
  rw [h, hp, hp]
end

/- Projecting the gamma columns only needs ballot numbers. -/
lemma ballot_formula (w t : ℕ) :
    ((w : ℤ)+1) * ((1-X : ℤ[X]) * (1+X)^w).coeff t =
      ((w : ℤ)-2*t+1) * ((w+1).choose t : ℤ) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_one_add_X_pow]
  cases t with
  | zero => simp
  | succ t =>
    rw [coeff_X_mul, coeff_one_add_X_pow]
    have e := congrArg (fun u : ℕ => (u : ℤ)) (Nat.add_one_mul_choose_eq w t)
    rw [Nat.choose_succ_succ] at e ⊢
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at e ⊢
    linear_combination -2 * e

section Ballot
variable {k j : ℕ} {W : ℕ → ℤ}
variable (hj : 2*j ≤ k)
variable (hw : ∀ p : ℕ, W p =
    ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j)

include hw in
lemma ballot_above (p : ℕ) (hp : j < p) : W p = 0 := by
  rw [hw, ← mul_assoc, coeff_mul_X_pow', if_neg (by omega)]

include hw in
lemma ballot_eval (p : ℕ) (hp : p ≤ j) :
    (↑(k-2*p : ℕ)+1 : ℤ) * W p =
      ((↑(k-2*p : ℕ) : ℤ) - 2*↑(j-p : ℕ)+1) * ((k-2*p+1).choose (j-p) : ℤ) := by
  rw [hw, ← mul_assoc, coeff_mul_X_pow', if_pos hp]
  exact ballot_formula _ _

include hj hw in
lemma ballot_pos (p : ℕ) (hp : p ≤ j) : 0 < W p := by
  apply pos_of_mul_pos_right _ (show (0 : ℤ) ≤ ↑(k-2*p : ℕ)+1 by omega)
  rw [ballot_eval hw p hp]
  exact mul_pos (by omega) (by exact_mod_cast Nat.choose_pos (show j-p ≤ k-2*p+1 by omega))

end Ballot

section SchurRows
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {k j : ℕ} {W : ℕ → ℤ}
variable (hj : 2*j ≤ k)
variable (hw : ∀ p : ℕ, W p =
    ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j)

variable {S : ℤ → ℤ}
variable (hs : ∀ r, S r = ∑ p ∈ range (j+1), G k 0 p r * W p)

include hj hw hs

lemma schur_transfer (N : ℕ) :
    newtonCoefficient k j N = S ((N : ℤ)-k) + S ((N : ℤ)-k+1) := by
  have h (r : ℤ) : (∑ p ∈ range (k+1), G k 0 p r *
      ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j) = S r := by
    rw [hs]
    simp_rw [← hw]
    symm
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [ballot_above hw i (by omega), mul_zero]
  exact (newton_gamma_polynomial g0 gs k j N).trans (congrArg₂ (· + ·) (h _) (h _))

lemma schur_shifted_nonneg (r : ℤ) : 0 ≤ S r := by
  rw [hs]
  exact sum_nonneg fun p hp =>
    mul_nonneg (gamma_nonneg g0 gs ..) (ballot_pos hj hw p (mem_range.mp hp |> Nat.le_of_lt_succ)).le

lemma schur_shifted_support (r : ℤ) :
    S r ≠ 0 ↔ 0 ≤ r ∧ r ≤ k ∧ (k = 0 ∨ 0 < j ∨ 0 < r) := by
  rw [hs]
  constructor
  · intro hn
    obtain ⟨p, hp, hv⟩ := exists_ne_zero_of_sum_ne_zero hn
    have ht := gamma_region g0 gs _ _ _ _ (left_ne_zero_of_mul hv)
    rw [mem_range] at hp
    omega
  · intro hr
    apply ne_of_gt
    refine sum_pos' (fun p hp => mul_nonneg (gamma_nonneg g0 gs ..)
      (ballot_pos hj hw p (Nat.le_of_lt_succ (mem_range.mp hp))).le) ?_
    by_cases h : r = 0 ∧ 0 < j
    · exact ⟨1, mem_range.mpr (by omega), mul_pos (gamma_positive g0 gs _ _ _ _ (by omega))
        (ballot_pos hj hw _ (by omega))⟩
    exact ⟨0, mem_range.mpr (by omega), mul_pos (gamma_positive g0 gs _ _ _ _ (by omega))
      (ballot_pos hj hw _ (by omega))⟩

lemma schur_support (N : ℕ) :
    0 ≤ newtonCoefficient k j N ∧
      (newtonCoefficient k j N ≠ 0 ↔ N ≤ 2*k ∧ (k ≤ N ∨ (0 < j ∧ k = N+1))) := by
  rw [schur_transfer g0 gs hj hw hs]
  have u := schur_shifted_nonneg g0 gs hj hw hs ((N : ℤ)-k)
  have v := schur_shifted_nonneg g0 gs hj hw hs ((N : ℤ)-k+1)
  have hu := schur_shifted_support g0 gs hj hw hs ((N : ℤ)-k)
  have hv := schur_shifted_support g0 gs hj hw hs ((N : ℤ)-k+1)
  omega
end SchurRows

/- Unconditional, including the empty product and both support endpoints. -/
theorem newton_support (k j : ℕ) (hj : 2*j ≤ k) (N : ℕ) :
    0 ≤ newtonCoefficient k j N ∧
      (newtonCoefficient k j N ≠ 0 ↔ N ≤ 2*k ∧ (k ≤ N ∨ (0 < j ∧ k = N+1))) := by
  obtain ⟨G,g0,gs⟩ := gamma_exists
  let W := fun p : ℕ => ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j
  let S := fun r : ℤ => ∑ p ∈ range (j+1), G k 0 p r * W p
  exact schur_support (W := W) (S := S) g0 gs hj (fun _ => rfl) (fun _ => rfl) N

theorem newton_interval (k j : ℕ) (hj : 2*j ≤ k) (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (ha : newtonCoefficient k j a ≠ 0) (hc : newtonCoefficient k j c ≠ 0) :
    newtonCoefficient k j b ≠ 0 := by
  rw [(newton_support k j hj _).2] at ha hc ⊢
  omega

/- The variation of the Schur weights is bounded by that of the balanced row.
   The discarded amount is proportional to (k-2j)(k-2j+2). -/
lemma choose_two_steps (w t : ℕ) (ht : 0 < t) (hl : t ≤ w) :
    ((w+1).choose t : ℤ) * t * ((w : ℤ)+1-t) =
      ((w-1).choose (t-1) : ℤ) * w * ((w : ℤ)+1) := by
  cases w with
  | zero => omega
  | succ w =>
    cases t with
    | zero => omega
    | succ t =>
      have e₁ := congrArg (fun n : ℕ => (n : ℤ)) (Nat.add_one_mul_choose_eq (w+1) t)
      have e₂ := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_mul_succ_eq w t)
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show t ≤ w+1 by omega)] at e₂
      rw [Nat.cast_mul, Nat.cast_mul] at e₁
      rw [← e₁, e₂, Nat.cast_succ t, Nat.cast_succ (w+1)]
      ring

section
variable {k j : ℕ} {W : ℕ → ℤ}
variable (hj : 2*j ≤ k)
variable (hw : ∀ p : ℕ, W p =
    ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j)

include hj hw

lemma ballot_ratio (p : ℕ) (hp : p < j) :
    let w := (k : ℤ) - 2*p
    let t := (j : ℤ) - p
    (w-1) * w * W (p+1) = t * (w+1-t) * W p := by
  intro w t
  have h₁ := ballot_eval hw p (by omega)
  have h₂ := ballot_eval hw (p+1) hp
  have h₃ := choose_two_steps (k-2*p) (j-p) (by omega) (by omega)
  rw [show k-2*(p+1)+1 = k-2*p-1 by omega, show j-(p+1) = j-p-1 by omega] at h₂
  rw [show (↑(k-2*(p+1) : ℕ) : ℤ) = w-2 by omega,
    show (↑(j-p-1 : ℕ) : ℤ) = t-1 by omega] at h₂
  rw [show (↑(k-2*p : ℕ) : ℤ) = w by omega, show (↑(j-p : ℕ) : ℤ) = t by omega] at h₁ h₃
  apply mul_left_cancel₀ (show w+1 ≠ 0 by omega)
  linear_combination w*(w+1)*h₂ - t*(w+1-t)*h₁ - (w-2*t+1)*h₃

lemma ballot_curvature (p : ℕ) (hp : 0 < p) (hpj : p < j) :
    let w := (k : ℤ) - 2*p
    (w+4)*(w-1)*(W (p-1)*W (p+1)) ≤ (w+2)*(w+1)*(W p)^2 := by
  intro w
  let t := (j : ℤ) - p
  have h₁ : (w-1)*w*W (p+1) = t*(w+1-t)*W p := ballot_ratio hj hw p hpj
  have h₂ := ballot_ratio hj hw (p-1) (by omega)
  dsimp only at h₂
  rw [Nat.sub_add_cancel hp, show (j : ℤ)-↑(p-1 : ℕ) = t+1 by omega,
    show (k : ℤ)-2*↑(p-1 : ℕ) = w+2 by omega] at h₂
  have he : 0 ≤ (w-2*t)*(w-2*t+2)*(W (p-1)*W p) := by
    have hl := ballot_pos hj hw (p-1) (by omega)
    have hr := ballot_pos hj hw p (by omega)
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg hl.le hr.le)
  apply le_of_mul_le_mul_left _ (show 0 < w by omega)
  linear_combination (w+4)*W (p-1)*h₁ - w*W p*h₂ + he
end

/- A finite comparison theorem for three adjacent columns. Compare the
   middle column shifted by one row against the first. The last index
   has to be accounted for separately. -/

lemma cross_all {m : ℕ} (A B : ℕ → ℤ)
    (an : ∀ i, i ≤ m → 0 ≤ A i)
    (ap : ∀ i, 0 < i → i ≤ m → 0 < A i)
    (hs : ∀ i, i < m → A i * B (i+1) ≤ A (i+1) * B i)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : A i * B j ≤ A j * B i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i < j
    · apply le_of_mul_le_mul_left _ (ap j (by omega) (by omega))
      have h₁ := mul_le_mul_of_nonneg_left (hs j hj) (an i (by omega))
      have h₂ := mul_le_mul_of_nonneg_left (ih h.le (by omega)) (an (j+1) hj)
      linarith only [h₁,h₂]
    rcases show i = j ∨ i = j+1 by omega with h' | h'
    · rw [h']
      exact hs _ hj
    · rw [h']

lemma cross_pair (a b c d u v w z : ℤ) (ha : 0 < a) (hu : 0 < u)
    (h₁ : a * v ≤ u * b) (h₂ : u * c ≤ a * w)
    (h₃ : a * d ≤ b * c) (h₄ : u * z ≤ v * w) :
    a * z + u * d ≤ b * w + v * c := by
  have h := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  apply le_of_mul_le_mul_left _ (mul_pos ha hu)
  linarith only [h, mul_le_mul_of_nonneg_left h₃ (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg a)]

lemma cross_one (a b u v w z : ℤ) (ha : 0 ≤ a) (hu : 0 < u) (hw : 0 ≤ w)
    (h₁ : a * v ≤ u * b) (h₂ : u * z ≤ v * w) : a * z ≤ b * w := by
  apply le_of_mul_le_mul_left _ hu
  linarith only [mul_le_mul_of_nonneg_right h₁ hw, mul_le_mul_of_nonneg_left h₂ ha]

lemma cross_sum {m : ℕ} (A B E D : ℕ → ℤ)
    (an : ∀ i, i ≤ m → 0 ≤ A i)
    (ap : ∀ i, 0 < i → i ≤ m → 0 < A i)
    (en : ∀ i, i ≤ m → 0 ≤ E i)
    (ez : E 0 = 0) (dz : D 0 = 0)
    (h₁ : ∀ i, i < m → A i * B (i+1) ≤ A (i+1) * B i)
    (h₂ : ∀ i, i < m → A (i+1) * E i ≤ A i * E (i+1))
    (h₃ : ∀ i, i ≤ m → A i * D i ≤ B i * E i) :
    (∑ i ∈ range (m+1), A i) * (∑ i ∈ range (m+1), D i) ≤
      (∑ i ∈ range (m+1), B i) * (∑ i ∈ range (m+1), E i) := by
  have hm (i j : ℕ) (hi : i ≤ j) (hj : j ≤ m) :
      A i * D j + A j * D i ≤ B i * E j + B j * E i := by
    have he := cross_all A B an ap h₁ i j hi hj
    by_cases hz : i = 0
    · subst i
      rw [dz, ez, mul_zero, mul_zero, add_zero, add_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact h₃ _ hj
      exact cross_one _ _ _ _ _ _ (an _ (by omega)) (ap _ hj' hj) (en _ hj) he (h₃ j hj)
    have he' : A j * E i ≤ A i * E j := by
      have hh := cross_all A (fun t => -E t) an ap
        (fun t ht => by simp only [mul_neg, neg_le_neg_iff]; exact h₂ t ht) i j hi hj
      simpa only [mul_neg, neg_le_neg_iff] using hh
    exact cross_pair _ _ _ _ _ _ _ _ (ap i (by omega) (by omega)) (ap j (by omega) hj)
      he he' (h₃ i (by omega)) (h₃ j hj)
  have hall (i : ℕ) (hi : i ∈ range (m+1)) (j : ℕ) (hj : j ∈ range (m+1)) :
      A i * D j + A j * D i ≤ B i * E j + B j * E i := by
    rw [mem_range] at hi hj
    rcases le_total i j with h | h
    · exact hm i j h (by omega)
    rw [add_comm, add_comm (B i * E j)]
    exact hm j i h (by omega)
  have hs := sum_le_sum fun i hi => sum_le_sum (hall i hi)
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  linarith only [hs]

lemma sum_columns (m : ℕ) (A B C : ℕ → ℤ)
    (an : ∀ i, i ≤ m → 0 ≤ A i)
    (ap : ∀ i, 0 < i → i ≤ m → 0 < A i)
    (bn : ∀ i, i ≤ m → 0 ≤ B i)
    (h₁ : ∀ i, i < m → A i * B (i+1) ≤ A (i+1) * B i)
    (h₂ : ∀ i, i < m → A (i+1) * C i ≤ B (i+1) * B i)
    (h₃ : ∀ i, 0 < i → i < m → A (i+1) * B (i-1) ≤ A i * B i)
    (ht : A m * C m ≤ B m ^ 2) :
    (∑ i ∈ range (m+1), A i) * (∑ i ∈ range (m+1), C i) ≤
      (∑ i ∈ range (m+1), B i)^2 := by
  let prev := fun (f : ℕ → ℤ) (i : ℕ) => if i = 0 then 0 else f (i-1)
  have hp (f : ℕ → ℤ) : (∑ i ∈ range (m+1), prev f i) = ∑ i ∈ range m, f i := by
    rw [sum_range_succ']
    simp [prev]
  have hv : ∀ i, i < m → A (i+1) * prev B i ≤ A i * prev B (i+1) := by
    intro i hi
    simp only [prev, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    split
    · rw [mul_zero]
      exact mul_nonneg (an _ hi.le) (bn _ hi.le)
    exact h₃ i (by omega) hi
  have he : ∀ i, i ≤ m → 0 ≤ prev B i := by
    intro i hi
    unfold prev
    split
    · exact le_rfl
    exact bn _ (by omega)
  have hd : ∀ i, i ≤ m → A i * prev C i ≤ B i * prev B i := by
    intro i hi
    cases i with
    | zero => simp [prev]
    | succ i => simpa [prev] using h₂ i hi
  have hs := cross_sum A B (prev B) (prev C) an ap he rfl rfl h₁ hv hd
  rw [hp C, hp B] at hs
  have hl : (∑ i ∈ range (m+1), A i) * C m ≤ (∑ i ∈ range (m+1), B i) * B m := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hm : m = 0
    · rw [show i = m by omega, ← sq]
      exact ht
    exact cross_one _ _ _ _ _ _ (an _ hi') (ap _ (by omega) le_rfl) (bn _ le_rfl)
      (cross_all A B an ap h₁ i m hi' le_rfl) (by simpa only [sq] using ht)
  rw [sq, sum_range_succ C, mul_add]
  refine (add_le_add hs hl).trans ?_
  rw [← mul_add, ← sum_range_succ]

/- Work downwards from the top of each column. Here w = n-a-2p,
   h = n-a-p-r, L = 2n-p. The rescaling makes F at h = 0 exactly L!.
   The second tier has a quadratic formula and we bound the third. -/

section Tiers
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {c : ℕ → ℕ → ℕ → ℤ}
variable (hc : ∀ a p w, c a p w =
    (2 : ℤ)^(a+p+w) * 3^p * p.factorial * w.factorial)
variable {F : ℕ → ℕ → ℕ → ℤ → ℤ}
variable (hf : ∀ a p w h, F a p w h =
    c a p w * G (a+2*p+w) a p ((p : ℤ)+w-h))
include hc hf

omit g0 gs hf in
lemma tier_scale (a p w : ℕ) : 0 < c a p w := by
  rw [hc]
  positivity

omit g0 gs in
lemma tier_open (n a p w : ℕ) (hn : n+1 = a+2*p+w) (h : ℤ) :
    c a p w * (a * G n (a-1) p ((p : ℤ)+w-h)) = 2*a * F (a-1) p w h := by
  cases a with
  | zero => simp
  | succ a =>
    rw [hf, Nat.succ_sub_one, show n = a+2*p+w by omega, hc, hc,
      show a+1+p+w = a+p+w+1 by omega, pow_succ]
    ring

lemma tier_stay (n a p w : ℕ) (hn : n+1 = a+2*p+w) (h : ℤ) :
    c a p w * G n a p ((p : ℤ)+w-h-1) = 2*w * F a p (w-1) h := by
  cases w with
  | zero =>
    have hz : G n a p ((p : ℤ)+↑(0 : ℕ)-h-1) = 0 := by
      by_contra hx
      have := gamma_region g0 gs _ _ _ _ hx
      omega
    rw [hz]
    simp
  | succ w =>
    rw [hf, Nat.succ_sub_one, show n = a+2*p+w by omega, hc, hc,
      show a+p+(w+1) = a+p+w+1 by omega, pow_succ, Nat.factorial_succ]
    push_cast
    rw [show (p : ℤ)+(w+1)-h-1 = p+w-h by omega]
    ring

lemma tier_pair (n a p w : ℕ) (hn : n+1 = a+2*p+w) (h : ℤ) :
    c a p w * G n (a+1) ((p : ℤ)-1) ((p : ℤ)+w-h-1) =
      3*p * F (a+1) (p-1) w h := by
  cases p with
  | zero =>
    have hz : G n (a+1) ((↑(0 : ℕ) : ℤ)-1) (↑(0 : ℕ)+w-h-1) = 0 := by
      by_contra hx
      have := gamma_region g0 gs _ _ _ _ hx
      omega
    rw [hz]
    simp
  | succ p =>
    rw [hf, Nat.succ_sub_one, show n = a+1+2*p+w by omega, hc, hc,
      show a+(p+1)+w = a+1+p+w by omega, pow_succ (3 : ℤ), Nat.factorial_succ]
    push_cast
    rw [show (p : ℤ)+1+w-h-1 = p+w-h by omega, add_sub_cancel_right]
    ring

lemma tier_rec (a p w : ℕ) (hn : 0 < a+2*p+w) (h : ℤ) :
    F a p w h = (2*(a : ℤ)+3*p+2*w-h-1) *
      (2*a * F (a-1) p w h + 2*w * (F a p (w-1) h + F a p (w-1) (h-1))) +
      3*p * (F (a+1) (p-1) w h + F (a+1) (p-1) w (h-1)) := by
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha := tier_open hc hf n a p w hn'.symm h
  have hb := tier_stay g0 gs hc hf n a p w hn'.symm h
  have hb' := tier_stay g0 gs hc hf n a p w hn'.symm (h-1)
  have hc₁ := tier_pair g0 gs hc hf n a p w hn'.symm h
  have hc₂ := tier_pair g0 gs hc hf n a p w hn'.symm (h-1)
  rw [show (p : ℤ)+w-(h-1)-1 = p+w-h by omega] at hb' hc₂
  rw [hf, hn', gs, show (n : ℤ)+a+((p : ℤ)+w-h) = 2*a+3*p+2*w-h-1 by omega]
  linear_combination (2*(a : ℤ)+3*p+2*w-h-1) * (ha+hb+hb') + hc₁ + hc₂

omit hc in
lemma tier_above (a p w : ℕ) : F a p w (-1) = 0 := by
  rw [hf]
  have hz : G (a+2*p+w) a p ((p : ℤ)+w- -1) = 0 := by
    by_contra hx
    have := gamma_region g0 gs _ _ _ _ hx
    omega
  rw [hz, mul_zero]

end Tiers

section TierPolynomial
variable {D : ℤ → ℤ → ℤ → ℤ}
variable (hd : ∀ a p w, D a p w =
    40*w*(a+w-1)+p*(45*a+9+120*w+81*p))
include hd

lemma tier_linear (a p w : ℤ) :
    let L := 2*a+3*p+2*w
    (L-1)*D a p w = 2*a*D (a-1) p w + 2*w*(D a p (w-1)+30*(L-2)) +
      3*p*(D (a+1) (p-1) w+30*(L-1)) := by
  simp only [hd]
  ring

omit hd in
lemma tier_slack (a p w : ℤ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    0 ≤ 10125*a^2*p + 6400*a^2*w + 38880*a*p^2 + 52800*a*p*w - 18630*a*p +
      17600*a*w^2 - 20800*a*w + 36693*p^3 + 74880*p^2*w - 36126*p^2 +
      50400*p*w^2 - 65280*p*w + 7533*p + 11200*w^3 - 27200*w^2 + 16000*w := by
  have h₁ : 0 ≤ p*(p-1) := by
    rcases eq_or_lt_of_le hp with h | h
    · simp [← h]
    exact mul_nonneg hp (by omega)
  have h₂ : 0 ≤ w*(w-1) := by
    rcases eq_or_lt_of_le hw with h | h
    · simp [← h]
    exact mul_nonneg hw (by omega)
  have h₃ : 0 ≤ a*(a-1) := by
    rcases eq_or_lt_of_le ha with h | h
    · simp [← h]
    exact mul_nonneg ha (by omega)
  have h₄ : 0 ≤ w*(w-1)*(w-2) := by
    by_cases hh : w ≤ 1
    · interval_cases w <;> norm_num
    exact mul_nonneg h₂ (by omega)
  have h₅ : 0 ≤ 10125*a^2*p + 3200*a*w + 20250*a*p + 52800*a*p*w +
      567*p^2 + 9600*p*w + 50400*p*w^2 + 7533*p := by positivity
  linarith only [h₅, mul_nonneg h₃ hw, mul_nonneg ha h₁, mul_nonneg ha h₂,
    mul_nonneg h₁ hp, mul_nonneg h₁ hw, h₄, h₂]

lemma tier_quadratic (a p w : ℤ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hw : 0 ≤ w) :
    let L := 2*a+3*p+2*w
    2*a*D (a-1) p w ^ 2 + 2*w*(D a p (w-1) ^ 2 + 60*(L-3)*D a p (w-1)) +
      3*p*(D (a+1) (p-1) w ^ 2 + 60*(L-2)*D (a+1) (p-1) w) ≤
      (L-2)*D a p w ^ 2 := by
  simp only [hd]
  linear_combination tier_slack a p w ha hp hw

end TierPolynomial

lemma tier_lift (x s l t d : ℤ) (f : ℤ → ℤ) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (h : x ≠ 0 → s*f 0 = t ∧ 30*l*f 1 = d*f 0 ∧
      1800*l*(l-1)*f 2 ≤ d^2*f 0) :
    s*(x*f 0) = x*t ∧ 30*s*l*(x*f 1) = x*d*t ∧
      1800*s*l*(l-1)*(x*f 2) ≤ x*d^2*t := by
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨h₀,h₁,h₂⟩ := h hz
  rw [← h₀]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination s*x*h₁
  · have ht := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hs hx)
    linarith only [ht]

lemma tier_join (a p w L t d da db dc : ℤ) (f A B C : ℤ → ℤ)
    (hL : L = 2*a+3*p+2*w) (hl : 2 < L) (ht : 0 ≤ t)
    (ha : L*(L-1)*A 0 = 2*a*t ∧ 30*(L*(L-1))*(L-2)*A 1 = 2*a*da*t ∧
      1800*(L*(L-1))*(L-2)*(L-2-1)*A 2 ≤ 2*a*da^2*t)
    (hb : L*(L-1)*B 0 = 2*w*t ∧ 30*(L*(L-1))*(L-2)*B 1 = 2*w*db*t ∧
      1800*(L*(L-1))*(L-2)*(L-2-1)*B 2 ≤ 2*w*db^2*t)
    (hc : L*C 0 = 3*p*t ∧ 30*L*(L-1)*C 1 = 3*p*dc*t ∧
      1800*L*(L-1)*(L-1-1)*C 2 ≤ 3*p*dc^2*t)
    (h₀ : f 0 = (L-1)*(A 0+B 0)+C 0)
    (h₁ : f 1 = (L-2)*(A 1+B 1+B 0)+C 1+C 0)
    (h₂ : f 2 = (L-3)*(A 2+B 2+B 1)+C 2+C 1)
    (he : (L-1)*d = 2*a*da + 2*w*(db+30*(L-2)) + 3*p*(dc+30*(L-1)))
    (hg : 2*a*da^2 + 2*w*(db^2+60*(L-3)*db) +
      3*p*(dc^2+60*(L-2)*dc) ≤ (L-2)*d^2) :
    f 0 = t ∧ 30*L*f 1 = d*f 0 ∧ 1800*L*(L-1)*f 2 ≤ d^2*f 0 := by
  have he₀ : f 0 = t := by
    apply mul_left_cancel₀ (show L ≠ 0 by omega)
    rw [h₀]
    linear_combination ha.1 + hb.1 + hc.1 - t*hL
  rw [he₀, h₁, h₂]
  refine ⟨rfl, ?_, ?_⟩
  · apply mul_left_cancel₀ (show L-1 ≠ 0 by omega)
    linear_combination ha.2.1 + hb.2.1 + hc.2.1 + 30*(L-2)*hb.1 + 30*(L-1)*hc.1 - t*he
  · apply le_of_mul_le_mul_left _ (show 0 < L-2 by omega)
    have hb' := congrArg (fun x => 60*(L-3)*x) hb.2.1
    have hc' := congrArg (fun x => 60*(L-2)*x) hc.2.1
    linarith only [ha.2.2, hb.2.2, hc.2.2, hb', hc', mul_le_mul_of_nonneg_right hg ht]

lemma tier_fact_one (l m : ℕ) (h : l = m+1) :
    (l : ℤ) * m.factorial = l.factorial := by
  rw [h, Nat.factorial_succ, Nat.cast_mul]

lemma tier_fact_two (l m : ℕ) (h : l = m+2) :
    (l : ℤ) * (l-1) * m.factorial = l.factorial := by
  rw [mul_assoc, show (l : ℤ)-1 = ↑(m+1 : ℕ) by omega, tier_fact_one _ _ rfl,
    tier_fact_one _ _ h]

section TierTop
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {c : ℕ → ℕ → ℕ → ℤ}
variable (hc : ∀ a p w, c a p w =
    (2 : ℤ)^(a+p+w) * 3^p * p.factorial * w.factorial)
variable {F : ℕ → ℕ → ℕ → ℤ → ℤ}
variable (hf : ∀ a p w h, F a p w h =
    c a p w * G (a+2*p+w) a p ((p : ℤ)+w-h))
include hc hf
variable {D : ℤ → ℤ → ℤ → ℤ}
variable (hd : ∀ a p w, D a p w =
    40*w*(a+w-1)+p*(45*a+9+120*w+81*p))
include hd

lemma tier_facts_aux (n a p w : ℕ) (hn : a+2*p+w = n) :
    let l := 2*a+3*p+2*w
    F a p w 0 = l.factorial ∧
    30*(l : ℤ)*F a p w 1 = D a p w * F a p w 0 ∧
    1800*(l : ℤ)*(l-1)*F a p w 2 ≤ D a p w ^ 2 * F a p w 0 := by
  induction n using Nat.strong_induction_on generalizing a p w with
  | h n ih =>
    by_cases hn' : n < 2
    · have hp : p = 0 := by omega
      subst p
      rcases show a = 0 ∧ w = 0 ∨ a = 0 ∧ w = 1 ∨ a = 1 ∧ w = 0 by omega with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        norm_num [hf, hc, hd, Nat.factorial, gs, g0]
    let k := 2*a+3*p+2*w
    let L : ℤ := k
    let t : ℤ := k.factorial
    have hl : 2 < L := by omega
    have hs : 0 ≤ L*(L-1) := mul_nonneg (by omega) (by omega)
    have ha := tier_lift (2*a) (L*(L-1)) (L-2) t (D (a-1) p w)
      (F (a-1) p w) (by omega) hs (by
        intro hz
        have h := ih (a-1+2*p+w) (by omega) (a-1) p w rfl
        dsimp only at h
        rw [show (↑(2*(a-1)+3*p+2*w : ℕ) : ℤ) = L-2 by omega,
          show (↑(a-1 : ℕ) : ℤ) = a-1 by omega] at h
        exact ⟨by rw [h.1]; exact tier_fact_two k _ (by omega), h.2⟩)
    have hb := tier_lift (2*w) (L*(L-1)) (L-2) t (D a p (w-1))
      (F a p (w-1)) (by omega) hs (by
        intro hz
        have h := ih (a+2*p+(w-1)) (by omega) a p (w-1) rfl
        dsimp only at h
        rw [show (↑(2*a+3*p+2*(w-1) : ℕ) : ℤ) = L-2 by omega,
          show (↑(w-1 : ℕ) : ℤ) = w-1 by omega] at h
        exact ⟨by rw [h.1]; exact tier_fact_two k _ (by omega), h.2⟩)
    have hc' := tier_lift (3*p) L (L-1) t (D (a+1) (p-1) w)
      (F (a+1) (p-1) w) (by omega) (by omega) (by
        intro hz
        have h := ih (a+1+2*(p-1)+w) (by omega) (a+1) (p-1) w rfl
        dsimp only at h
        rw [show (↑(2*(a+1)+3*(p-1)+2*w : ℕ) : ℤ) = L-1 by omega,
          show (↑(p-1 : ℕ) : ℤ) = p-1 by omega, Nat.cast_add, Nat.cast_one] at h
        exact ⟨by rw [h.1]; exact tier_fact_one k _ (by omega), h.2⟩)
    have hl' : L = 2*a+3*p+2*w := by omega
    have hs' := tier_rec g0 gs hc hf a p w (by omega)
    rw [← hl'] at hs'
    refine tier_join a p w L t (D a p w) (D (a-1) p w) (D a p (w-1))
      (D (a+1) (p-1) w) (F a p w) (fun i => 2*a * F (a-1) p w i)
      (fun i => 2*w * F a p (w-1) i) (fun i => 3*p * F (a+1) (p-1) w i)
      hl' hl (by unfold t; positivity) ha hb hc' ?_ ?_ ?_ ?_ ?_
    · rw [hs' 0, zero_sub, tier_above g0 gs hf, tier_above g0 gs hf]
      ring
    · rw [hs' 1, sub_self]
      ring
    · rw [hs' 2, show (2 : ℤ)-1 = 1 by decide]
      ring
    · rw [hl']
      exact tier_linear hd _ _ _
    · rw [hl']
      exact tier_quadratic hd _ _ _ (by omega) (by omega) (by omega)

lemma tier_facts (p w : ℕ) :
    let l := 3*p+2*w
    F 0 p w 0 = l.factorial ∧
    30*(l : ℤ)*F 0 p w 1 = D 0 p w * F 0 p w 0 ∧
    1800*(l : ℤ)*(l-1)*F 0 p w 2 ≤ D 0 p w ^ 2 * F 0 p w 0 := by
  simpa only [mul_zero, zero_add, Nat.cast_zero] using
    tier_facts_aux g0 gs hc hf hd _ 0 p w rfl
end TierTop

section TierSigns
variable {D : ℤ → ℤ → ℤ → ℤ}
variable (hd : ∀ a p w, D a p w =
    40*w*(a+w-1)+p*(45*a+9+120*w+81*p))
include hd

lemma tier_signs (p w : ℤ) (hp : 1 ≤ p) (hw : 2 ≤ w) :
    let L := 3*p+2*w
    0 ≤ D 0 p w ∧ D 0 p w ≤ 2*D 0 (p+1) (w-2) ∧
      L*D 0 (p+1) (w-2) ≤ (L-1)*D 0 p w ∧
      p*w*D 0 (p-1) (w+2) ≤ (p+1)*(w+4)*D 0 p w := by
  obtain ⟨x,hx,rfl⟩ := le_iff_exists_nonneg_add.mp hp
  obtain ⟨y,hy,rfl⟩ := le_iff_exists_nonneg_add.mp hw
  simp only [hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring_nf
    positivity
  · have h : 0 ≤ 81*x^2 + 120*x*y + 255*x + 40*y^2 + 160*y + 274 := by positivity
    linear_combination h
  · have h : 0 ≤ 153*x^2 + 156*x*y + 339*x + 40*y^2 + 176*y + 66 := by positivity
    linear_combination h
  · have h : 0 ≤ 324*x^3 + 483*x^2*y + 2298*x^2 + 240*x*y^2 +
      2343*x*y + 5454*x + 40*y^3 + 600*y^2 + 2660*y + 3960 := by positivity
    linear_combination h
end TierSigns

lemma tier_exchange (L d e x y z u v : ℤ) (hl : 1 < L)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (h₁ : d ≤ 2*e) (h₂ : L*e ≤ (L-1)*d)
    (ha : 30*L*y = d*x) (hb : 30*(L-1)*v = e*u)
    (hc : 1800*L*(L-1)*z ≤ d^2*x) :
    z*u ≤ v*y ∧ v*x ≤ u*y := by
  have hn := mul_nonneg hx hu
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1800*L*(L-1) from
      mul_pos (mul_pos (by decide) (by omega)) (by omega))
    have hh := congrArg₂ (fun a b : ℤ => a*b) ha hb
    linarith only [hh, mul_le_mul_of_nonneg_right hc hu,
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd hn)]
  · apply le_of_mul_le_mul_left _ (show 0 < 30*L*(L-1) from
      mul_pos (mul_pos (by decide) (by omega)) (by omega))
    have h := mul_le_mul_of_nonneg_right h₂ hn
    linarith only [h, congrArg (fun t => t*((L-1)*u)) ha, congrArg (fun t => t*(L*x)) hb]

lemma tier_turn (L p w d e x y z u v : ℤ)
    (hl : 1 < L) (hp : 1 ≤ p) (hw : 2 ≤ w)
    (hh : p*w*e ≤ (p+1)*(w+4)*d)
    (ha : 30*L*y = d*x) (hb : 30*(L+1)*z = e*u)
    (hc : 3*(p+1)*L*v = 2*w*(w-1)*x)
    (hg : 3*p*(L+1)*x = 2*(w+2)*(w+1)*u) :
    (w+2)*(w+1)*(v*z) ≤ (w+4)*(w-1)*(y*x) := by
  have he : 60*(w+2)*(w+1)*z = 3*p*e*x := by
    apply mul_left_cancel₀ (show L+1 ≠ 0 by omega)
    linear_combination 2*(w+2)*(w+1)*hb - e*hg
  apply le_of_mul_le_mul_left _ (show 0 < 180*(p+1)*L from
    mul_pos (mul_pos (by decide) (by omega)) (by omega))
  have h := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 6*(w-1)*x^2 from mul_nonneg (mul_nonneg (by decide) (by omega)) (sq_nonneg _))
  have h' := congrArg₂ (fun a b : ℤ => a*b) hc he
  linarith only [h, h', congrArg (fun t => 6*(p+1)*(w+4)*(w-1)*x*t) ha]

section TierBridge
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {c : ℕ → ℕ → ℕ → ℤ}
variable (hc : ∀ a p w, c a p w =
    (2 : ℤ)^(a+p+w) * 3^p * p.factorial * w.factorial)
variable {F : ℕ → ℕ → ℕ → ℤ → ℤ}
variable (hf : ∀ a p w h, F a p w h =
    c a p w * G (a+2*p+w) a p ((p : ℤ)+w-h))
include hc hf
variable {D : ℤ → ℤ → ℤ → ℤ}
variable (hd : ∀ a p w, D a p w =
    40*w*(a+w-1)+p*(45*a+9+120*w+81*p))
include hd
variable {n : ℕ} {T : ℕ → ℤ → ℤ}
variable (ht : ∀ p h, T p h = G n 0 p ((n : ℤ)-p-h))
include ht

lemma tier_raw (p w : ℕ) (hw : n = 2*p+w) :
    let l := 3*p+2*w
    c 0 p w*T p 0 = l.factorial ∧
    30*(l : ℤ)*T p 1 = D 0 p w * T p 0 ∧
    1800*(l : ℤ)*(l-1)*T p 2 ≤ D 0 p w ^ 2 * T p 0 := by
  have hu (i : ℤ) : F 0 p w i = c 0 p w * T p i := by
    rw [hf, ht, zero_add, ← hw, show (p : ℤ)+w-i = n-p-i by omega]
  have h := tier_facts g0 gs hc hf hd p w
  simp only [hu] at h
  have hn := tier_scale hc 0 p w
  refine ⟨h.1, ?_, ?_⟩
  · apply mul_left_cancel₀ hn.ne'
    linear_combination h.2.1
  · apply le_of_mul_le_mul_left _ hn
    linarith only [h.2.2]

omit g0 gs hf hd ht in
lemma tier_scale_ratio (p w : ℕ) (hw : 2 ≤ w) :
    3*(p+1 : ℤ)*c 0 p w = 2*w*(w-1 : ℤ)*c 0 (p+1) (w-2) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [show 2+v = v+1+1 by omega, show v+1+1-2 = v by omega, hc, hc,
    show 0+p+(v+1+1) = 0+(p+1)+v+1 by omega,
    pow_succ (2 : ℤ), pow_succ (3 : ℤ), Nat.factorial_succ (p), Nat.factorial_succ (v+1),
    Nat.factorial_succ v]
  push_cast
  ring

lemma tier_ratio (p w : ℕ) (hn : n = 2*p+w) (hw : 2 ≤ w) :
    3*(p+1 : ℤ)*(3*p+2*w)*T (p+1) 0 = 2*w*(w-1 : ℤ)*T p 0 := by
  have ha := (tier_raw g0 gs hc hf hd ht p w hn).1
  have hb := (tier_raw g0 gs hc hf hd ht (p+1) (w-2) (by omega)).1
  have hd' := tier_fact_one (3*p+2*w) (3*(p+1)+2*(w-2)) (by omega)
  have he : (3*(p : ℤ)+2*w)*(c 0 (p+1) (w-2)*T (p+1) 0) = c 0 p w*T p 0 := by
    rw [ha, hb]
    push_cast at hd'
    exact hd'
  apply mul_left_cancel₀ (tier_scale hc 0 p w).ne'
  linear_combination ((3*(p : ℤ)+2*w)*T (p+1) 0) * tier_scale_ratio hc p w hw +
    (2*(w : ℤ)*(w-1)) * he

lemma tier_boundary (p w : ℕ) (hn : n = 2*p+w) (hp : 1 ≤ p) (hw : 2 ≤ w) :
    T p 2*T (p+1) 0 ≤ T (p+1) 1*T p 1 ∧
    T (p+1) 1*T p 0 ≤ T (p+1) 0*T p 1 ∧
    (w+2 : ℤ)*(w+1)*(T (p+1) 0*T (p-1) 1) ≤ (w+4 : ℤ)*(w-1)*(T p 1*T p 0) := by
  let L := 3*(p : ℤ)+2*w
  have hnn (i : ℕ) : 0 ≤ T i 0 := by rw [ht]; exact gamma_nonneg g0 gs ..
  have ha := (tier_raw g0 gs hc hf hd ht p w hn).2
  have hb := (tier_raw g0 gs hc hf hd ht (p+1) (w-2) (by omega)).2.1
  have hc' := (tier_raw g0 gs hc hf hd ht (p-1) (w+2) (by omega)).2.1
  have hr := tier_ratio g0 gs hc hf hd ht p w hn hw
  have hr' := tier_ratio g0 gs hc hf hd ht (p-1) (w+2) (by omega) (by omega)
  rw [show (↑(3*p+2*w : ℕ) : ℤ) = L by omega] at ha
  rw [show (↑(3*(p+1)+2*(w-2) : ℕ) : ℤ) = L-1 by omega,
    show (↑(w-2 : ℕ) : ℤ) = w-2 by omega, Nat.cast_add, Nat.cast_one] at hb
  rw [show (↑(3*(p-1)+2*(w+2) : ℕ) : ℤ) = L+1 by omega,
    show (↑(p-1 : ℕ) : ℤ) = p-1 by omega, Nat.cast_add, Nat.cast_ofNat] at hc'
  rw [show p-1+1 = p by omega, show (↑(p-1 : ℕ) : ℤ)+1 = p by omega,
    show 3*(↑(p-1 : ℕ) : ℤ)+2*↑(w+2 : ℕ) = L+1 by omega,
    show (↑(w+2 : ℕ) : ℤ)-1 = w+1 by omega, Nat.cast_add, Nat.cast_ofNat] at hr'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tier_signs hd p w (by omega) (by omega)
  have hh := tier_exchange L _ _ _ _ _ _ _ (by omega) (hnn p) (hnn (p+1)) h₀ h₁ h₂ ha.1 hb ha.2
  exact ⟨hh.1, hh.2, tier_turn L p w _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    h₃ ha.1 hc' hr hr'⟩
end TierBridge

section Terminal
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs


lemma terminal_signs (n p : ℕ) (hp : 1 ≤ p) (hu : 2*(p+1) ≤ n) :
    let r := (n : ℤ)-p
    let w := (n : ℤ)-2*p
    G n 0 p (r-2) * G n 0 ↑(p+1 : ℕ) (r-1) ≤
      G n 0 ↑(p+1 : ℕ) (r-2) * G n 0 p (r-1) ∧
    G n 0 ↑(p+1 : ℕ) (r-2) * G n 0 p r ≤
      G n 0 ↑(p+1 : ℕ) (r-1) * G n 0 p (r-1) ∧
    (w+2)*(w+1)*(G n 0 ↑(p+1 : ℕ) (r-1) * G n 0 ↑(p-1 : ℕ) r) ≤
      (w+4)*(w-1)*(G n 0 p (r-1) * G n 0 p r) := by
  let c := fun a p w : ℕ => (2 : ℤ)^(a+p+w) * 3^p * p.factorial * w.factorial
  let F := fun (a p w : ℕ) (h : ℤ) => c a p w * G (a+2*p+w) a p ((p : ℤ)+w-h)
  let D := fun a p w : ℤ => 40*w*(a+w-1)+p*(45*a+9+120*w+81*p)
  let T := fun (p : ℕ) (h : ℤ) => G n 0 p ((n : ℤ)-p-h)
  have h := tier_boundary (c := c) (F := F) (D := D) (T := T) (n := n) g0 gs
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    p (n-2*p) (by omega) hp (by omega)
  simp only [T, sub_zero,
    show (n : ℤ)-↑(p+1 : ℕ) = n-p-1 by omega,
    show (n : ℤ)-↑(p-1 : ℕ)-1 = n-p by omega,
    show (↑(n-2*p : ℕ) : ℤ) = n-2*p by omega,
    show (n : ℤ)-p-1-1 = n-p-2 by omega] at h
  exact h

end Terminal

/- At height zero, G n 0 p r is the gamma coefficient of the shifted row.
   All three comparisons below are independent of the Schur index.
   The omitted p = 0 and terminal comparisons are proved below. -/

def H1 : Prop :=
  ∀ G : ℕ → ℕ → ℤ → ℤ → ℤ,
    (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) →
    (∀ n a p r, G (n+1) a p r =
      ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
        (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1))) →
    ∀ (n p : ℕ) (r : ℤ), 4 ≤ n → 2*(p+1) ≤ n → 1 ≤ p → 1 ≤ r → (p : ℤ)+r+1 < n →
      G n 0 p (r-1) * G n 0 ↑(p+1 : ℕ) r ≤
        G n 0 ↑(p+1 : ℕ) (r-1) * G n 0 p r

def H2 : Prop :=
  ∀ G : ℕ → ℕ → ℤ → ℤ → ℤ,
    (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) →
    (∀ n a p r, G (n+1) a p r =
      ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
        (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1))) →
    ∀ (n p : ℕ) (r : ℤ), 4 ≤ n → 2*(p+1) ≤ n → 1 ≤ p → 1 ≤ r → (p : ℤ)+r+1 < n →
      G n 0 ↑(p+1 : ℕ) (r-1) * G n 0 p (r+1) ≤
        G n 0 ↑(p+1 : ℕ) r * G n 0 p r

def H3 : Prop :=
  ∀ G : ℕ → ℕ → ℤ → ℤ → ℤ,
    (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) →
    (∀ n a p r, G (n+1) a p r =
      ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
        (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1))) →
    ∀ (n p : ℕ) (r : ℤ), 4 ≤ n → 2*(p+1) ≤ n → 1 ≤ p → 1 ≤ r → (p : ℤ)+r < n →
      let w := (n : ℤ)-2*p
      (w+2)*(w+1)*(G n 0 ↑(p+1 : ℕ) (r-1) * G n 0 ↑(p-1 : ℕ) r) ≤
        (w+4)*(w-1)*(G n 0 p (r-1) * G n 0 p r)

/- The exceptional small cases for the second exchange are handled at
   the level of the actual projected row. -/
section Low
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

lemma first_two :
    G 2 0 0 0 = 0 ∧ G 2 0 0 1 = 2 ∧ G 2 0 0 2 = 3 ∧
    G 2 0 1 0 = 1 ∧ G 2 0 1 1 = 1 ∧ G 2 0 1 2 = 0 := by
  norm_num [gs, g0]

lemma first_three_zero :
    G 3 0 0 0 = 0 ∧ G 3 0 0 1 = 6 ∧ G 3 0 0 2 = 20 ∧ G 3 0 0 3 = 15 := by
  norm_num [gs, g0]

lemma first_three_one :
    G 3 0 1 0 = 4 ∧ G 3 0 1 1 = 14 ∧ G 3 0 1 2 = 10 ∧ G 3 0 1 3 = 0 := by
  norm_num [gs, g0]

end Low

/- Inequalities used only for the two leftmost gamma columns. -/
lemma adjacent_average (a b c u v w : ℤ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a*v ≤ b*u) (h' : b*w ≤ c*v) :
    (a+b)*(v+w) ≤ (b+c)*(u+v) := by
  have ht : a*w ≤ c*u := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_left h' ha, mul_le_mul_of_nonneg_left h hc]
  linarith only [h,h',ht]

lemma factorial_average (a b c d r : ℤ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : r * c * a ≤ (r-1) * b^2) (h' : (r+1) * d * b ≤ r * c^2) :
    (a+b) * (r*c + (r+1)*d) ≤ (b+c) * ((r-1)*b+r*c) :=
  adjacent_average a b c _ _ _ ha hb hc (by linarith only [h]) (by linarith only [h'])

lemma factorial_step (a b c d r t : ℤ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 1 ≤ r)
    (h : r * c * a ≤ (r-1) * b^2) (h' : (r+1) * d * b ≤ r * c^2) :
    (r+1) * ((t+1)*(c+d)) * ((t-1)*(a+b)) ≤ r * (t*(b+c))^2 := by
  have ht := factorial_average a b c d r ha hb hc h h'
  have ht' : a*c ≤ b^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < r by omega)
    linarith only [h, sq_nonneg b]
  have hS : (r+1)*(c+d)*(a+b) ≤ r*(b+c)^2 := by linarith only [ht, ht']
  have hs := mul_nonneg (mul_nonneg (show 0 ≤ r+1 by omega) (add_nonneg hc hd))
    (add_nonneg ha hb.le)
  linarith only [hs, mul_le_mul_of_nonneg_left hS (sq_nonneg t)]

/- This is the bound v(r+1)-v(r) ≤ 1/2, with v(r)=x(r-1)/(x(r-1)+x(r)).
   We clear the denominators. It propagates from just the preceding center. -/
lemma spacing_step (a b c d t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : 2 ≤ t) (h : b^2 ≤ a*b+b*c+3*a*c) :
    (t*(b+c))^2 ≤
      ((t-1)*(a+b)) * (t*(b+c)) + (t*(b+c)) * ((t+1)*(c+d)) +
      3 * ((t-1)*(a+b)) * ((t+1)*(c+d)) := by
  have h₁ : b^2 ≤ a*(b+c)+3*(a+b)*(c+d) := by
    linarith only [h, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg hb hc, mul_nonneg hb hd]
  have h₂ : 0 ≤ 3*(t^2-t-1) := by nlinarith only [ht]
  have h₃ : 0 ≤ t * ((t-2)*a*(b+c) + (t+1)*d*(b+c) + c^2) := by
    have : 0 ≤ t-2 := by omega
    have : 0 ≤ t := by omega
    positivity
  have h₄ := mul_nonneg h₂ (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd))
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t by omega)]

lemma extra_step (a b c n r : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 1 ≤ r) (hu : r ≤ n) (h : b^2 ≤ a*b+b*c+3*a*c) :
    ((r-1)*a+r*b)*((n+r+1)*(b+c)) ≤ (r*b+(r+1)*c)*((n+r)*(a+b)) := by
  have hs := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg (add_nonneg ha hb) (add_nonneg hb hc))
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ n+r by omega)
  linarith only [hs, ht, mul_nonneg ha (add_nonneg hb hc)]

lemma left_step (a b c d u v w r t : ℤ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (h : r*c*a ≤ (r-1)*b^2) (h' : (r+1)*d*b ≤ r*c^2)
    (g : a*v ≤ b*u) (g' : b*w ≤ c*v) :
    ((t-1)*(a+b)) * (t*(v+w)+((r+1)*d+r*c)) ≤
      (t*(b+c)) * ((t-1)*(u+v)+(r*c+(r-1)*b)) := by
  have h₁ := adjacent_average a b c u v w ha hb hc g g'
  have h₂ := factorial_average a b c d r ha hb hc h h'
  have pt : 0 ≤ t := by omega
  have pt' : 0 ≤ t-1 := by omega
  have hp := mul_nonneg (add_nonneg hb.le hc) (add_nonneg
    (mul_nonneg (show 0 ≤ r-1 by omega) hb.le) (mul_nonneg (show 0 ≤ r by omega) hc))
  linarith only [hp, mul_le_mul_of_nonneg_left h₁ (mul_nonneg pt pt'),
    mul_le_mul_of_nonneg_left h₂ pt']

lemma right_step (a b c u v w n r : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) (hr : 1 ≤ r) (hup : r ≤ n)
    (h : b^2 ≤ a*b+b*c+3*a*c) (g : u*b ≤ v*a) (g' : v*c ≤ w*b) :
    ((n+r-1)*(u+v)+(r*b+(r-1)*a)) * ((n+r+1)*(b+c)) ≤
      ((n+r)*(v+w)+((r+1)*c+r*b)) * ((n+r)*(a+b)) := by
  have h₁ := adjacent_average u v w a b c hu hv hw g g'
  have h₂ := extra_step a b c n r ha hb hc hr hup h
  have h₃ := mul_nonneg (add_nonneg hu hv.le) (add_nonneg hb hc)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (n+r))]

section FirstColumns
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

lemma below_zero (n a : ℕ) (r : ℤ) : G n a (-1) r = 0 := by
  by_contra h
  have := gamma_region g0 gs _ _ _ _ h
  omega

lemma plain_succ (n : ℕ) (r : ℤ) :
    G (n+1) 0 0 r = ((n : ℤ)+r) * (G n 0 0 (r-1) + G n 0 0 r) := by
  rw [gs]
  simp only [zero_sub, below_zero g0 gs, Nat.cast_zero, zero_mul, zero_add, add_zero]
  ring

lemma first_height (n : ℕ) (r : ℤ) :
    G n 1 0 r = (r+1) * G n 0 0 (r+1) := by
  induction n generalizing r with
  | zero =>
    by_cases h : r+1 = 0 <;> simp [g0, h]
  | succ n ih =>
    rw [gs n 1, plain_succ g0 gs]
    simp only [zero_sub, below_zero g0 gs, Nat.cast_one, one_mul, Nat.reduceSub,
      add_sub_cancel_right, ih r, ih (r-1), sub_add_cancel, add_zero]
    ring

lemma linear_succ (n : ℕ) (r : ℤ) :
    G (n+1) 0 1 r = ((n : ℤ)+r) * (G n 0 1 (r-1) + G n 0 1 r) +
      ((r+1)*G n 0 0 (r+1) + r*G n 0 0 r) := by
  rw [gs]
  simp only [sub_self, first_height g0 gs, sub_add_cancel, Nat.cast_zero,
    zero_mul, zero_add, add_zero]
  ring

lemma plain_zero (n : ℕ) (hn : 0 < n) : G n 0 0 0 = 0 := by
  by_contra h
  have := gamma_region g0 gs _ _ _ _ h
  omega

lemma beyond_edge (n : ℕ) (p r : ℤ) (h : (n : ℤ) < p+r) : G n 0 p r = 0 := by
  by_contra h'
  have := gamma_region g0 gs _ _ _ _ h'
  omega

lemma plain_ulc (n : ℕ) (r : ℤ) (hr : 1 ≤ r) :
    (r+1)*G n 0 0 (r+1)*G n 0 0 (r-1) ≤ r*G n 0 0 r^2 := by
  induction n generalizing r with
  | zero =>
    rw [beyond_edge g0 gs 0 0 (r+1) (by omega), mul_zero, zero_mul]
    exact mul_nonneg (by omega) (sq_nonneg _)
  | succ n ih =>
    by_cases he : (n : ℤ) < r
    · rw [beyond_edge g0 gs (n+1) 0 (r+1) (by omega), mul_zero, zero_mul]
      exact mul_nonneg (by omega) (sq_nonneg _)
    by_cases h : r = 1
    · rw [h, sub_self, plain_zero g0 gs _ (by omega), mul_zero]
      exact mul_nonneg (by omega) (sq_nonneg _)
    have hp := ih (r-1) (by omega)
    rw [sub_add_cancel] at hp
    simp only [plain_succ g0 gs n, add_sub_cancel_right, ← add_assoc, ← add_sub_assoc]
    exact factorial_step _ _ _ _ _ _ (gamma_nonneg g0 gs ..)
      (gamma_positive g0 gs _ _ _ _ (by omega)) (gamma_nonneg g0 gs ..)
      (gamma_nonneg g0 gs ..) hr hp (ih r hr)

lemma plain_spacing (n : ℕ) (hn : 3 ≤ n) (r : ℤ) (hr : 0 ≤ r) :
    G n 0 0 r^2 ≤ G n 0 0 (r-1)*G n 0 0 r + G n 0 0 r*G n 0 0 (r+1) +
      3*G n 0 0 (r-1)*G n 0 0 (r+1) := by
  induction n, hn using Nat.le_induction generalizing r with
  | base =>
    by_cases h : r ≤ 3
    · obtain ⟨h₀,h₁,h₂,h₃⟩ := first_three_zero g0 gs
      have h₄ := beyond_edge g0 gs 3 0 4 (by omega)
      interval_cases r <;> norm_num [h₀,h₁,h₂,h₃,h₄]
      exact gamma_nonneg g0 gs ..
    rw [beyond_edge g0 gs 3 0 r (by omega), beyond_edge g0 gs 3 0 (r+1) (by omega)]
    simp
  | succ n hn ih =>
    by_cases he : r = 0
    · have h : G (n+1) 0 0 (-1) = 0 := by
        by_contra h
        have := gamma_region g0 gs _ _ _ _ h
        omega
      simp [he, plain_zero g0 gs (n+1) (by omega), h]
    simp only [plain_succ g0 gs n, add_sub_cancel_right, ← add_assoc, ← add_sub_assoc]
    have h := ih (r-1) (by omega)
    rw [sub_add_cancel] at h
    exact spacing_step _ _ _ _ _ (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
      (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..) (by omega) h

lemma first_left (n : ℕ) (r : ℤ) (hr : 1 ≤ r) :
    G n 0 0 (r-1) * G n 0 1 r ≤ G n 0 1 (r-1) * G n 0 0 r := by
  induction n generalizing r with
  | zero =>
    rw [beyond_edge g0 gs 0 1 r (by omega), mul_zero]
    exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
  | succ n ih =>
    by_cases he : (n : ℤ) < r
    · rw [beyond_edge g0 gs (n+1) 1 r (by omega), mul_zero]
      exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
    by_cases h : r = 1
    · rw [h, sub_self, plain_zero g0 gs (n+1) (by omega), zero_mul]
      exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
    have ht := plain_ulc g0 gs n (r-1) (by omega)
    rw [sub_add_cancel] at ht
    have hu := plain_ulc g0 gs n r hr
    have hv := ih (r-1) (by omega)
    have hw := ih r hr
    rw [mul_comm (G n 0 1 (r-1-1))] at hv
    rw [mul_comm (G n 0 1 (r-1))] at hw
    rw [mul_comm (G (n+1) 0 1 (r-1))]
    simp only [plain_succ g0 gs n, linear_succ g0 gs n, sub_add_cancel, ← add_sub_assoc]
    exact left_step _ _ _ _ _ _ _ _ _ (gamma_nonneg g0 gs ..)
      (gamma_positive g0 gs _ _ _ _ (by omega)) (gamma_nonneg g0 gs ..) hr (by omega)
      ht hu hv hw

lemma first_right_base (r : ℤ) (hr : 1 ≤ r) (hu : r < 4) :
    G 4 0 1 (r-1) * G 4 0 0 (r+1) ≤ G 4 0 1 r * G 4 0 0 r := by
  obtain ⟨a,b,c,d⟩ := first_three_zero g0 gs
  obtain ⟨e,f,g,h⟩ := first_three_one g0 gs
  have hx := beyond_edge g0 gs 3 0 4 (by omega)
  have hy : G 3 0 1 (-1) = 0 := by
    by_contra h'
    have := gamma_region g0 gs _ _ _ _ h'
    omega
  rw [linear_succ g0 gs 3, linear_succ g0 gs 3, plain_succ g0 gs 3, plain_succ g0 gs 3]
  interval_cases r <;> norm_num [a,b,c,d,e,f,g,h,hx,hy]

lemma first_right (n : ℕ) (hn : 4 ≤ n) (r : ℤ) (hr : 0 ≤ r) :
    G n 0 1 (r-1) * G n 0 0 (r+1) ≤ G n 0 1 r * G n 0 0 r := by
  by_cases hz : r = 0
  · have hh : G n 0 1 (r-1) = 0 := by
      by_contra h
      have := gamma_region g0 gs _ _ _ _ h
      omega
    rw [hh, zero_mul]
    exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
  induction n, hn using Nat.le_induction generalizing r with
  | base =>
    by_cases hu : r < 4
    · exact first_right_base g0 gs _ (by omega) hu
    rw [beyond_edge g0 gs 4 0 (r+1) (by omega), mul_zero]
    exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
  | succ n hn ih =>
    by_cases he : (n : ℤ) < r
    · rw [beyond_edge g0 gs (n+1) 0 (r+1) (by omega), mul_zero]
      exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
    have hv : G n 0 1 (r-1-1) * G n 0 0 r ≤ G n 0 1 (r-1)*G n 0 0 (r-1) := by
      by_cases h : r = 1
      · have hh : G n 0 1 (r-1-1) = 0 := by
          by_contra h'
          have := gamma_region g0 gs _ _ _ _ h'
          omega
        rw [hh, zero_mul]
        exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
      simpa only [sub_add_cancel] using ih (r-1) (by omega) (by omega)
    have hw := ih r hr hz
    have ht := plain_spacing g0 gs n (by omega) r hr
    simp only [plain_succ g0 gs n, linear_succ g0 gs n, sub_add_cancel, add_sub_cancel_right,
      ← add_sub_assoc (n : ℤ) r 1, ← add_assoc (n : ℤ) r 1]
    exact right_step _ _ _ _ _ _ n r (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
      (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
      (gamma_positive g0 gs _ _ _ _ (by omega)) (gamma_nonneg g0 gs ..) (by omega)
      (by omega) ht hv hw

end FirstColumns

section Local
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

lemma exchange_left (k p : ℕ) (r : ℤ) (h₁ : H1 ∨ p = 0 ∨ (k : ℤ) ≤ r+1) (hk : 4 ≤ k)
    (hp : 2*(p+1) ≤ k) (hr : 1 ≤ r) :
    G k 0 p (r-1) * G k 0 ↑(p+1 : ℕ) r ≤
      G k 0 ↑(p+1 : ℕ) (r-1) * G k 0 p r := by
  by_cases he : (p : ℤ)+r < k
  · by_cases hz : p = 0
    · subst p
      simpa only [Nat.cast_zero, Nat.zero_add, Nat.cast_one] using first_left g0 gs k r hr
    by_cases ht : (p : ℤ)+r+1 < k
    · exact h₁.resolve_right (by omega) G g0 gs k p r hk hp (by omega) hr ht
    have h := (terminal_signs g0 gs k p (by omega) hp).1
    rw [show (k : ℤ)-p-2 = r-1 by omega, show (k : ℤ)-p-1 = r by omega] at h
    exact h
  have hz : G k 0 ↑(p+1 : ℕ) r = 0 := by
    by_contra h
    have := gamma_region g0 gs _ _ _ _ h
    omega
  rw [hz, mul_zero]
  exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)

lemma exchange_right (k p : ℕ) (r : ℤ) (h₂ : H2 ∨ p = 0 ∨ (k : ℤ) ≤ r+1) (hk : 4 ≤ k)
    (hp : 2*(p+1) ≤ k) (hr : 1 ≤ r) :
    G k 0 ↑(p+1 : ℕ) (r-1) * G k 0 p (r+1) ≤
      G k 0 ↑(p+1 : ℕ) r * G k 0 p r := by
  by_cases he : (p : ℤ)+r < k
  · by_cases hz : p = 0
    · subst p
      simpa only [Nat.cast_zero, Nat.zero_add, Nat.cast_one] using first_right g0 gs k hk r (by omega)
    by_cases ht : (p : ℤ)+r+1 < k
    · exact h₂.resolve_right (by omega) G g0 gs k p r hk hp (by omega) hr ht
    have h := (terminal_signs g0 gs k p (by omega) hp).2.1
    rw [show (k : ℤ)-p-2 = r-1 by omega, show (k : ℤ)-p-1 = r by omega, show (k : ℤ)-p = r+1 by omega] at h
    exact h
  have hz : G k 0 p (r+1) = 0 := by
    by_contra h
    have := gamma_region g0 gs _ _ _ _ h
    omega
  rw [hz, mul_zero]
  exact mul_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)

/- Except at p = 0, close the diagonal with the preceding gamma index.
   At p = 0 use the following one. -/
lemma gamma_diagonal (k p : ℕ) (r : ℤ) (h₁ : H1 ∨ p ≤ 1 ∨ (k : ℤ) ≤ r+1)
    (h₂ : H2 ∨ p ≤ 1 ∨ (k : ℤ) ≤ r+1) (hk : 4 ≤ k)
    (hp : 2*p ≤ k) (hr : 1 ≤ r) :
    G k 0 p (r-1) * G k 0 p (r+1) ≤ G k 0 p r ^ 2 := by
  by_cases hv : (p : ℤ)+r < k
  · cases p with
    | zero =>
      have a := exchange_left g0 gs k 0 r (.inr (.inl rfl)) hk (by omega) hr
      have b := exchange_right g0 gs k 0 r (.inr (.inl rfl)) hk (by omega) hr
      have u := gamma_nonneg g0 gs k 0 ↑(0 : ℕ) r
      have v := gamma_nonneg g0 gs k 0 ↑(0 : ℕ) (r-1)
      have w : 0 < G k 0 ↑(0+1 : ℕ) (r-1) := gamma_positive g0 gs _ _ _ _ (by omega)
      apply le_of_mul_le_mul_left _ w
      linarith only [mul_le_mul_of_nonneg_right a u, mul_le_mul_of_nonneg_right b v]
    | succ p =>
      have a := exchange_left g0 gs k p (r+1) (h₁.imp_right (by omega)) hk hp (by omega)
      rw [add_sub_cancel_right] at a
      have b := exchange_right g0 gs k p r (h₂.imp_right (by omega)) hk hp hr
      have u := gamma_nonneg g0 gs k 0 ↑(p+1 : ℕ) r
      have v := gamma_nonneg g0 gs k 0 ↑(p+1 : ℕ) (r-1)
      have w : 0 < G k 0 p r := gamma_positive g0 gs _ _ _ _ (by omega)
      apply le_of_mul_le_mul_left _ w
      linarith only [mul_le_mul_of_nonneg_left a v, mul_le_mul_of_nonneg_left b u]
  · have hz : G k 0 p (r+1) = 0 := by
      by_contra h
      have := gamma_region g0 gs _ _ _ _ h
      omega
    rw [hz, mul_zero]
    exact sq_nonneg _

end Local

lemma compensate (a b x z u v : ℤ)
    (ha : 0 < a) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (h : a*x ≤ b*z) (h' : b*u ≤ a*v) : x*u ≤ z*v := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right h hu, mul_le_mul_of_nonneg_right h' hz]

section Project
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {k j : ℕ} {W : ℕ → ℤ}
variable (hj : 2*j ≤ k)
variable (hw : ∀ p : ℕ, W p =
    ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j)

variable {S : ℤ → ℤ}
variable (hs : ∀ r, S r = ∑ p ∈ range (j+1), G k 0 p r * W p)

include hj hw

lemma weighted_turn (r : ℤ) (h₃ : H3 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1) (hk : 4 ≤ k) (hr : 1 ≤ r)
    (p : ℕ) (hp : 0 < p) (hpj : p < j) (hb : (p : ℤ)+r ≤ k) :
    (G k 0 ↑(p+1 : ℕ) (r-1) * W (p+1)) * (G k 0 ↑(p-1 : ℕ) r * W (p-1)) ≤
      (G k 0 p (r-1) * W p) * (G k 0 p r * W p) := by
  let w := (k : ℤ) - 2*p
  have hm : (w+2)*(w+1)*(G k 0 ↑(p+1 : ℕ) (r-1) * G k 0 ↑(p-1 : ℕ) r) ≤
      (w+4)*(w-1)*(G k 0 p (r-1) * G k 0 p r) := by
    rcases hb.eq_or_lt with he | he
    · have h := (terminal_signs g0 gs k p hp (by omega)).2.2
      rw [show (k : ℤ)-p = r by omega] at h
      exact h
    exact h₃.resolve_right (by omega) G g0 gs k p r hk (by omega) hp hr he
  have hw' := ballot_curvature hj hw p hp hpj
  have h := compensate ((w+2)*(w+1)) ((w+4)*(w-1))
    (G k 0 ↑(p+1 : ℕ) (r-1) * G k 0 ↑(p-1 : ℕ) r)
    (G k 0 p (r-1) * G k 0 p r) (W (p-1)*W (p+1)) (W p ^ 2)
    (mul_pos (by omega) (by omega)) (mul_nonneg (gamma_nonneg g0 gs ..)
      (gamma_nonneg g0 gs ..))
    (mul_nonneg (ballot_pos hj hw (p-1) (by omega)).le (ballot_pos hj hw (p+1) hpj).le) hm hw'
  linarith only [h]

omit hj hw in
include hs in
lemma schur_cut (m : ℕ) (hm : m ≤ j) (r : ℤ) (hr : m = j ∨ (k : ℤ) ≤ m + r) :
    S r = ∑ p ∈ range (m+1), G k 0 p r * W p := by
  rw [hs]
  symm
  refine sum_subset (range_mono (by omega)) fun p hp hp' => ?_
  rw [mem_range] at hp hp'
  have hz : G k 0 p r = 0 := by
    by_contra h
    have := gamma_region g0 gs _ _ _ _ h
    omega
  rw [hz, zero_mul]

include hs in
lemma project_lc (r : ℤ) (h₁ : H1 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1)
    (h₂ : H2 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1) (h₃ : H3 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1)
    (hk : 4 ≤ k) (hr : 1 ≤ r) (hu : r < k) :
    S (r-1) * S (r+1) ≤ S r ^ 2 := by
  let m := min j ((k : ℤ)+1-r).toNat
  have hm : m ≤ j := min_le_left _ _
  have hmr : (m : ℤ)+r ≤ (k : ℤ)+1 := by omega
  rw [schur_cut g0 gs hs m hm (r-1) (by omega), schur_cut g0 gs hs m hm (r+1) (by omega),
    schur_cut g0 gs hs m hm r (by omega)]
  have hwpos (p : ℕ) (hp : p ≤ m) := ballot_pos hj hw p (hp.trans hm)
  apply sum_columns m
    (fun p => G k 0 p (r-1) * W p)
    (fun p => G k 0 p r * W p)
    (fun p => G k 0 p (r+1) * W p)
  · exact fun p hp => mul_nonneg (gamma_nonneg g0 gs ..) (hwpos p hp).le
  · exact fun p hp hp' => mul_pos (gamma_positive g0 gs _ _ _ _ (by omega)) (hwpos p hp')
  · exact fun p hp => mul_nonneg (gamma_nonneg g0 gs ..) (hwpos p hp).le
  · intro p hp
    have h := exchange_left g0 gs k p r (h₁.imp_right (by omega)) hk (by omega) hr
    have hn := mul_nonneg (hwpos p hp.le).le (hwpos (p+1) hp).le
    linarith only [mul_le_mul_of_nonneg_right h hn]
  · intro p hp
    have h := exchange_right g0 gs k p r (h₂.imp_right (by omega)) hk (by omega) hr
    have hn := mul_nonneg (hwpos p hp.le).le (hwpos (p+1) hp).le
    linarith only [mul_le_mul_of_nonneg_right h hn]
  · exact fun p hp hp' => weighted_turn g0 gs hj hw r h₃ hk hr p hp (by omega) (by omega)
  · have h := gamma_diagonal g0 gs k m r (h₁.imp_right (by omega))
      (h₂.imp_right (by omega)) hk (by omega) hr
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (W m))]
end Project

section Low
variable {G : ℕ → ℕ → ℤ → ℤ → ℤ}
variable (g0 : ∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0)
variable (gs : ∀ n a p r, G (n+1) a p r =
    ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
      (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1)))
include g0 gs

variable {k j : ℕ} {W : ℕ → ℤ}
variable (hj : 2*j ≤ k)
variable (hw : ∀ p : ℕ, W p =
    ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j)

variable {S : ℤ → ℤ}
variable (hs : ∀ r, S r = ∑ p ∈ range (j+1), G k 0 p r * W p)

include hj hw hs

lemma small_lc (hk : k < 4) (r : ℤ) (hr : 1 ≤ r) (hu : r < k) :
    S (r-1) * S (r+1) ≤ S r ^ 2 := by
  rcases show k = 2 ∨ k = 3 by omega with h | h
  · subst k
    obtain ⟨a,b,c,d,e,f⟩ := first_two g0 gs
    rw [show r = 1 by omega]
    rcases show j = 0 ∨ j = 1 by omega with h | h
    · subst j
      norm_num [hs, sum_range_succ, a, b, c, hw, coeff_one_add_X_pow]
    · subst j
      have h₁ := ballot_eval hw 0 (by omega)
      have h₂ := ballot_eval hw 1 (by omega)
      norm_num [Nat.choose] at h₁ h₂
      have e₁ : W 0 = 1 := by omega
      have e₂ : W 1 = 1 := by omega
      norm_num [hs, sum_range_succ, a,b,c,d,e,f,e₁,e₂]
  · subst k
    obtain ⟨a,b,c,d⟩ := first_three_zero g0 gs
    obtain ⟨e,f,g,h⟩ := first_three_one g0 gs
    rcases show j = 0 ∨ j = 1 by omega with hj' | hj'
    · subst j
      rcases show r = 1 ∨ r = 2 by omega with rfl | rfl <;>
        norm_num [hs, sum_range_succ, a,b,c,d,hw,coeff_one_add_X_pow]
    · subst j
      have h₁ := ballot_eval hw 0 (by omega)
      have h₂ := ballot_eval hw 1 (by omega)
      norm_num [Nat.choose] at h₁ h₂
      have e₁ : W 0 = 2 := by omega
      have e₂ : W 1 = 1 := by omega
      rcases show r = 1 ∨ r = 2 by omega with rfl | rfl <;>
        norm_num [hs, sum_range_succ, a,b,c,d,e,f,g,h,e₁,e₂]

lemma shifted_lc (r : ℤ) (h₁ : H1 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1)
    (h₂ : H2 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1) (h₃ : H3 ∨ j ≤ 1 ∨ (k : ℤ) ≤ r+1) :
    S (r-1) * S (r+1) ≤ S r ^ 2 := by
  by_cases hi : 1 ≤ r ∧ r < k
  · by_cases hk : 4 ≤ k
    · exact project_lc g0 gs hj hw hs r h₁ h₂ h₃ hk hi.1 hi.2
    exact small_lc g0 gs hj hw hs (by omega) r hi.1 hi.2
  have hz : S (r-1) = 0 ∨ S (r+1) = 0 := by
    by_contra! h
    rw [schur_shifted_support g0 gs hj hw hs, schur_shifted_support g0 gs hj hw hs] at h
    omega
  rw [mul_eq_zero.mpr hz]
  exact sq_nonneg _
end Low

lemma pascal_lc {S : ℤ → ℤ} (hn : ∀ r, 0 ≤ S r)
    (hs : ∀ a b c, a < b → b < c → S a ≠ 0 → S c ≠ 0 → S b ≠ 0)
    (r : ℤ) (hl : ∀ s, r ≤ s → S (s-1) * S (s+1) ≤ S s ^ 2) :
    (S (r-1) + S r) * (S (r+1) + S (r+2)) ≤ (S r + S (r+1)) ^ 2 := by
  have h₁ := hl r le_rfl
  have h₂ := hl (r+1) (by omega)
  rw [add_sub_cancel_right, show r+1+1 = r+2 by omega] at h₂
  have h₃ : S (r-1) * S (r+2) ≤ S r * S (r+1) := by
    by_cases hz : S (r-1) = 0 ∨ S (r+2) = 0
    · rw [mul_eq_zero.mpr hz]
      exact mul_nonneg (hn _) (hn _)
    obtain ⟨ha,hb⟩ := not_or.mp hz
    have hp (i : ℤ) (ha' : r-1 < i) (hb' : i < r+2) : 0 < S i :=
      lt_of_le_of_ne (hn _) (Ne.symm (hs _ _ _ ha' hb' ha hb))
    apply le_of_mul_le_mul_left _ (mul_pos (hp r (by omega) (by omega))
      (hp (r+1) (by omega) (by omega)))
    linarith only [mul_le_mul h₁ h₂ (mul_nonneg (hn _) (hn _)) (sq_nonneg _)]
  linarith only [h₁,h₂,h₃]

lemma shifted_to_newton {k j : ℕ} {S : ℤ → ℤ}
    (he : ∀ N : ℕ, newtonCoefficient k j N = S ((N : ℤ)-k) + S ((N : ℤ)-k+1))
    (hn : ∀ r, 0 ≤ S r)
    (hs : ∀ r, S r ≠ 0 ↔ 0 ≤ r ∧ r ≤ k ∧ (k = 0 ∨ 0 < j ∨ 0 < r))
    (N : ℕ) (hl : ∀ r, (N : ℤ)-k+1 ≤ r → S (r-1) * S (r+1) ≤ S r ^ 2) :
    newtonCoefficient k j N * newtonCoefficient k j (N+2) ≤
      newtonCoefficient k j (N+1) ^ 2 := by
  have hc : ∀ a b c, a < b → b < c → S a ≠ 0 → S c ≠ 0 → S b ≠ 0 := by
    intro a b c h₁ h₂ ha hc
    rw [hs] at ha hc ⊢
    omega
  have hv := pascal_lc hn hc ((N : ℤ)-k+1) hl
  rw [he, he, he]
  rw [add_sub_cancel_right] at hv
  convert hv using 2 <;> congr 2 <;> omega

lemma newton_lc_of_exchanges (k j : ℕ) (hj : 2*j ≤ k)
    (N : ℕ) (h₁ : H1 ∨ j ≤ 1 ∨ 2*k ≤ N+2) (h₂ : H2 ∨ j ≤ 1 ∨ 2*k ≤ N+2)
    (h₃ : H3 ∨ j ≤ 1 ∨ 2*k ≤ N+2) :
    newtonCoefficient k j N * newtonCoefficient k j (N+2) ≤
      newtonCoefficient k j (N+1) ^ 2 := by
  obtain ⟨G,g0,gs⟩ := gamma_exists
  let W := fun p : ℕ => ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j
  let S := fun r : ℤ => ∑ p ∈ range (j+1), G k 0 p r * W p
  have hw : ∀ p, W p = ((1-X : ℤ[X]) * ((1+X)^(k-2*p) * X^p)).coeff j := fun _ => rfl
  have hs : ∀ r, S r = ∑ p ∈ range (j+1), G k 0 p r * W p := fun _ => rfl
  apply shifted_to_newton (schur_transfer g0 gs hj hw hs) (schur_shifted_nonneg g0 gs hj hw hs)
    (schur_shifted_support g0 gs hj hw hs) N
  intro r hr
  exact shifted_lc g0 gs hj hw hs r (h₁.imp_right (by omega)) (h₂.imp_right (by omega))
    (h₃.imp_right (by omega))

theorem first_schur_rows (k j : ℕ) (hj : 2*j ≤ k) (h : j ≤ 1) (N : ℕ) :
    newtonCoefficient k j N * newtonCoefficient k j (N+2) ≤
      newtonCoefficient k j (N+1) ^ 2 :=
  newton_lc_of_exchanges k j hj N (.inr (.inl h)) (.inr (.inl h)) (.inr (.inl h))

theorem last_newton_center (k j : ℕ) (hj : 2*j ≤ k) (N : ℕ) (h : 2*k ≤ N+2) :
    newtonCoefficient k j N * newtonCoefficient k j (N+2) ≤
      newtonCoefficient k j (N+1) ^ 2 :=
  newton_lc_of_exchanges k j hj N (.inr (.inr h)) (.inr (.inr h)) (.inr (.inr h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_24563.main := by
  intro h₁ h₂ h₃ k j hj
  exact ⟨fun N => (newton_support k j hj N).1,
    fun N => newton_lc_of_exchanges k j hj N (.inl h₁) (.inl h₂) (.inl h₃), newton_interval k j hj⟩

end OMA.R_arxiv_2611_24563_R3
