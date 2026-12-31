import OMAStatements.S_mo_361598_c2
namespace OMA.P_mo_361598_c2
open Finset

/-! ### the abstract recursion -/

section abstract
open PowerSeries
variable {K : Type*} [Field K]

/-- the inverse of `1 + a X^k` -/
noncomputable def G (a : ℕ → K) (k : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun m => if k ∣ m then (-a k) ^ (m / k) else 0

/-- logarithmic derivative of `1 + a X^k` -/
noncomputable def ell (a : ℕ → K) (k : ℕ) : K⟦X⟧ := k * (1 - G a k)

noncomputable def fac (a : ℕ → K) (k : ℕ) : K⟦X⟧ := 1 + C (a k) * X ^ k

noncomputable def PP (a : ℕ → K) (N : ℕ) : K⟦X⟧ := ∏ k ∈ Icc 1 N, fac a k

/-- The sum of the source over divisors. -/
noncomputable def LL (a : ℕ → K) (n : ℕ) : K := ∑ k ∈ n.divisors, -(k : K) * (-a k) ^ (n / k)

lemma PP_succ (a : ℕ → K) (N : ℕ) : PP a (N + 1) = PP a N * fac a (N + 1) :=
  prod_Icc_succ_top (by omega) _

lemma coeff_D (f : K⟦X⟧) (m : ℕ) : coeff m (X * derivative K f) = m * coeff m f := by
  cases m <;> simp [coeff_derivative, mul_comm]

lemma G_fac (a : ℕ → K) {k : ℕ} (hk : 0 < k) : G a k * fac a k = 1 := by
  ext m
  rw [fac, mul_add, mul_one, map_add, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  simp only [G, coeff_mk]
  by_cases h : k ≤ m
  · rw [if_pos h, if_neg (by omega : m ≠ 0)]
    simp only [Nat.dvd_sub_iff_left h dvd_rfl]
    split_ifs
    · rw [Nat.div_eq_sub_div hk h, pow_succ]; ring
    · simp
  · rw [if_neg h, mul_zero, add_zero]
    rcases m.eq_zero_or_pos with rfl | h'
    · simp
    · rw [if_neg (Nat.not_dvd_of_pos_of_lt h' (by omega)), if_neg h'.ne']

lemma D_PP (a : ℕ → K) (N : ℕ) : X * derivative K (PP a N) = (∑ k ∈ Icc 1 N, ell a k) * PP a N := by
  induction N with
  | zero => simp [PP]
  | succ N ih =>
    have h : X * derivative K (fac a (N + 1)) = ell a (N + 1) * fac a (N + 1) := by
      rw [ell, mul_assoc, sub_mul, one_mul, G_fac a (Nat.succ_pos N)]
      simp [fac]
      ring
    rw [PP_succ, sum_Icc_succ_top (by omega), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination PP a N * h + fac a (N + 1) * ih

lemma coeff_sum_ell (a : ℕ → K) {N m : ℕ} (hm : m ≠ 0) (h : m ≤ N) :
    coeff m (∑ k ∈ Icc 1 N, ell a k) = LL a m := by
  have e : ∀ k, coeff m (ell a k) = if k ∣ m then -(k : K) * (-a k) ^ (m / k) else 0 := fun k => by
    rw [ell, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    simp [G, hm, coeff_one, mul_ite, neg_ite]
  simp only [map_sum, e, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_divisors, and_iff_left hm]
  exact and_iff_right_of_imp fun hk => ⟨Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hm),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hk).trans h⟩

theorem abstract_mem [CharZero K] (R : Subring K) (a c : ℕ → K) (hc0 : c 0 = 1)
    (hc : ∀ m : ℕ, (m : K) * c m = ∑ j ∈ range m, LL a (j + 1) * c (m - 1 - j))
    (hR : ∀ m, c m ∈ R) : ∀ n, 1 ≤ n → a n ∈ R := by
  have coeff0 : ∀ N, coeff 0 (PP a N) = 1 := fun N => by
    rw [coeff_zero_eq_constantCoeff_apply, PP, map_prod]
    exact prod_eq_one fun k hk => by simp [fac, Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1]
  have agree : ∀ N m, m ≤ N → coeff m (PP a N) = c m := by
    intro N m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      cases m with
      | zero => rw [coeff0, hc0]
      | succ m =>
        apply mul_left_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero : ((m + 1 : ℕ) : K) ≠ 0)
        rw [hc, ← coeff_D, D_PP, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ', show coeff 0 (∑ k ∈ Icc 1 N, ell a k) = 0 by simp [ell, G], zero_mul, add_zero]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [coeff_sum_ell a (by omega : j + 1 ≠ 0) (by omega), ih _ (by omega) (by omega)]
        simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := agree (N + 1) (N + 1) le_rfl
    rw [PP_succ, fac, mul_add, mul_one, map_add, mul_left_comm, coeff_C_mul, coeff_mul_X_pow',
      if_pos le_rfl, Nat.sub_self, coeff0, mul_one] at h
    rw [eq_sub_of_add_eq' h]
    have : PP a N ∈ (PowerSeries.map R.subtype).range := by
      refine prod_mem fun k hk => ?_
      have := mem_Icc.1 hk
      exact ⟨1 + C ⟨a k, ih k (by omega) this.1⟩ * X ^ k, by simp [fac]⟩
    obtain ⟨g, hg⟩ := this
    rw [← hg, coeff_map]
    exact R.sub_mem (hR _) (coeff _ g).2

end abstract
/-! ### q-numbers over the integers -/

open Polynomial OMA.S_mo_361598_c2

noncomputable def qn (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

lemma qn_monic {n : ℕ} (h : 1 ≤ n) : (qn n).Monic := monic_geom_sum_X (by omega)

lemma qn_add (a b : ℕ) : qn (a + b) = qn a + X ^ a * qn b := by
  simp only [qn, sum_range_add, mul_sum, pow_add]

lemma qn_dvd {m n : ℕ} (h : m ∣ n) : qn m ∣ qn n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [qn]
  | succ k ih =>
    rw [Nat.mul_succ, qn_add]
    exact dvd_add ih (dvd_mul_left _ _)

noncomputable abbrev φ : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)
noncomputable abbrev ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
noncomputable abbrev ψ : ℤ[X] →+* RatFunc ℚ := ι.comp φ

lemma dvd_qn_gcd (h : ℚ[X]) (m n : ℕ) :
    h ∣ φ (qn m) → h ∣ φ (qn n) → h ∣ φ (qn (Nat.gcd m n)) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h2; simpa using h2
  | H1 m n _ ih =>
    intro h1 h2
    rw [Nat.gcd_rec]
    refine ih ?_ h1
    rw [← Nat.mod_add_div n m, qn_add, map_add, map_mul] at h2
    exact (dvd_add_left ((h1.trans (map_dvd φ (qn_dvd (dvd_mul_right _ _)))).mul_left _)).1 h2

noncomputable def U (n : ℕ) : ℤ[X] := ∏ j ∈ range n, qn (Nat.gcd (j + 1) n)

lemma U_monic (n : ℕ) : (U n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => qn_monic (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))

lemma U_pow_dvd (d m : ℕ) : U m ^ d ∣ U (m * d) := by
  have e : U m ^ d = ∏ j ∈ range (m * d), qn (Nat.gcd (j + 1) m) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ih, Nat.mul_succ, prod_range_add]
      simp only [U, add_assoc, Nat.gcd_mul_left_add_left]
  rw [e]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => qn_dvd (Nat.gcd_dvd_gcd_mul_right_right _ _ _)

lemma qn_dvd_U {n : ℕ} (h : 1 ≤ n) : qn n ∣ U n := by
  have := dvd_prod_of_mem (fun j => qn (Nat.gcd (j + 1) n)) (mem_range.2 (show n - 1 < n by omega))
  simpa [U, Nat.sub_add_cancel h] using this

/-! ### the source's functions -/

lemma br_eq (n : ℕ) : br n = φ (qn n) := by
  simp [br, qn, φ]

lemma polyGcd_eq (j n : ℕ) (hj : 1 ≤ j) : polyGcd (br j) (br n) = φ (qn (Nat.gcd j n)) := by
  classical
  have hm : (φ (qn (Nat.gcd j n))).Monic := (qn_monic (Nat.gcd_pos_of_pos_left _ hj)).map _
  rw [polyGcd, br_eq, br_eq, ← hm.normalize_eq_self]
  exact normalize_eq_normalize
    (dvd_qn_gcd _ j n (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    (EuclideanDomain.dvd_gcd (map_dvd φ (qn_dvd (Nat.gcd_dvd_left _ _)))
      (map_dvd φ (qn_dvd (Nat.gcd_dvd_right _ _))))

lemma u_eq (n : ℕ) : u n = φ (U n) := by
  rw [u, U, map_prod, prod_congr rfl fun j hj => polyGcd_eq j n (mem_Icc.1 hj).1,
    ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
  exact prod_congr (by simp) fun j _ => by rw [add_comm]

noncomputable def b (n : ℕ) : RatFunc ℚ := ψ (qn n)
noncomputable def v (n : ℕ) : RatFunc ℚ := ψ (U n)

lemma image_ne_zero {p : ℤ[X]} (h : p.Monic) : ψ p ≠ 0 :=
  (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℚ)).2 (h.map (Int.castRingHom ℚ)).ne_zero

lemma v_ne (n : ℕ) : v n ≠ 0 := image_ne_zero (U_monic n)

lemma r_rec (n : ℕ) : r n = ∑ d ∈ n.divisors.erase 1,
      (-1) ^ d * (v n / ((d : RatFunc ℚ) * v (n / d) ^ d)) * r (n / d) ^ d
    + (1 - RatFunc.X) ^ (n - 1) * v n / ((n : RatFunc ℚ) * b n) := by
  have hu : ∀ m, (u m : RatFunc ℚ) = v m := fun m => by rw [u_eq]; rfl
  have hb : ∀ m, (br m : RatFunc ℚ) = b m := fun m => by rw [br_eq]; rfl
  have e : {d ∈ n.divisors | 1 < d} = n.divisors.erase 1 := by
    rw [← filter_ne']
    exact filter_congr fun d hd => by have := Nat.pos_of_mem_divisors hd; omega
  rw [r, e]
  split_ifs with h
  · simp [h, v, b, U, qn]
  · simp only [hu, hb]
    rw [← sum_attach (n.divisors.erase 1)]

lemma LL_r {n : ℕ} (hn : 0 < n) :
    LL (fun k => r k / v k) n = (1 - RatFunc.X) ^ (n - 1) / b n := by
  have e : ∑ d ∈ n.divisors.erase 1, -((n / d : ℕ) : RatFunc ℚ) * (-(r (n / d) / v (n / d))) ^ (n / (n / d))
      = -(n / v n) * ∑ d ∈ n.divisors.erase 1,
        (-1) ^ d * (v n / ((d : RatFunc ℚ) * v (n / d) ^ d)) * r (n / d) ^ d := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd := Nat.mem_divisors.1 (mem_of_mem_erase hd)
    have h0 : (d : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_dvd_ne_zero hd.2 hd.1)
    have := v_ne n
    have := v_ne (n / d)
    rw [Nat.div_div_self hd.1 hd.2, Nat.cast_div hd.1 h0, neg_pow, div_pow]
    field_simp
  have := v_ne n
  have : b n ≠ 0 := image_ne_zero (qn_monic hn)
  have : (n : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [LL, ← Nat.sum_div_divisors, ← add_sum_erase _ _ (Nat.one_mem_divisors.2 hn.ne'), e,
    Nat.div_one, Nat.div_self hn, r_rec n]
  field_simp
  ring

lemma ratio {p q : ℤ[X]} (hq : q.Monic) (h : q ∣ p) : ψ p / ψ q ∈ ι.range := by
  obtain ⟨w, rfl⟩ := h
  rw [map_mul, mul_div_cancel_left₀ _ (image_ne_zero hq)]
  exact ⟨φ w, rfl⟩

/-- `r n` lies in `ℚ[q]` -/
lemma r_poly (n : ℕ) (hn : 1 ≤ n) : r n ∈ ι.range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc : ∀ m : ℕ, (m : RatFunc ℚ)⁻¹ ∈ ι.range := fun m => ⟨C (m : ℚ)⁻¹, by simp [ι]⟩
    rw [r_rec n]
    refine add_mem (sum_mem fun d hd => ?_) ?_
    · have h := Nat.dvd_of_mem_divisors (mem_of_mem_erase hd)
      have hd0 := Nat.pos_of_dvd_of_pos h hn
      have hd1 := (mem_erase.1 hd).1
      have hw := U_pow_dvd d (n / d)
      rw [Nat.div_mul_cancel h] at hw
      refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_) (pow_mem
        (ih _ (Nat.div_lt_self hn (by omega)) (Nat.div_pos (Nat.le_of_dvd hn h) hd0)) _)
      rw [div_mul_eq_div_div_swap, div_eq_mul_inv]
      refine mul_mem ?_ (hc d)
      have := ratio ((U_monic _).pow d) hw
      rwa [map_pow] at this
    · rw [mul_div_assoc, div_mul_eq_div_div_swap, div_eq_mul_inv (v n / b n), ← mul_assoc]
      exact mul_mem (mul_mem (pow_mem (sub_mem (one_mem _) (by exact ⟨X, RatFunc.algebraMap_X⟩)) _)
        (ratio (qn_monic hn) (qn_dvd_U hn))) (hc n)

/-- elements of `ℚ(q)` with a monic integral denominator -/
noncomputable def RR : Subring (RatFunc ℚ) where
  carrier := {x | ∃ M P : ℤ[X], M.Monic ∧ ψ M * x = ψ P}
  mul_mem' := fun ⟨M, P, hM, h⟩ ⟨N, Q, hN, h'⟩ =>
    ⟨M * N, P * Q, hM.mul hN, by rw [map_mul, map_mul, ← h, ← h']; ring⟩
  one_mem' := ⟨1, 1, monic_one, mul_one _⟩
  add_mem' := fun ⟨M, P, hM, h⟩ ⟨N, Q, hN, h'⟩ =>
    ⟨M * N, P * N + M * Q, hM.mul hN, by simp only [map_mul, map_add, ← h, ← h']; ring⟩
  zero_mem' := ⟨1, 0, monic_one, by simp⟩
  neg_mem' := fun ⟨M, P, hM, h⟩ => ⟨M, -P, hM, by rw [map_neg, ← h, mul_neg]⟩

lemma a_mem (n : ℕ) (hn : 1 ≤ n) : r n / v n ∈ RR := by
  have hb : ∀ m, b (m + 1) ≠ 0 := fun m => image_ne_zero (qn_monic m.succ_pos)
  have hbadd : ∀ i j, b (i + j) = b i + RatFunc.X ^ i * b j := fun i j => by simp [b, qn_add, ψ]
  have hbq : ∀ n, (RatFunc.X : RatFunc ℚ) ^ n = 1 - (1 - RatFunc.X) * b n := fun n => by
    rw [show b n = ∑ i ∈ range n, RatFunc.X ^ i by simp [b, qn, ψ]]
    linear_combination -mul_geom_sum (RatFunc.X : RatFunc ℚ) n
  set F : ℕ → RatFunc ℚ := fun m => (∏ i ∈ range m, b (i + 1))⁻¹ with hF
  have hFs : ∀ m, b (m + 1) * F (m + 1) = F m := fun m => by
    simp only [hF, prod_range_succ, mul_inv]
    field_simp [hb m]
  refine abstract_mem RR (fun k => r k / v k) F (by simp [hF]) (fun m => ?_) (fun m => ?_) n hn
  · have hL : ∀ j, LL (fun k => r k / v k) (j + 1) = (1 - RatFunc.X) ^ j / b (j + 1) :=
      fun j => LL_r j.succ_pos
    simp only [hL]
    induction m with
    | zero => simp
    | succ m ih =>
      apply mul_left_cancel₀ (hb m)
      have e : ∀ j ∈ range m, b (m + 1) * ((1 - RatFunc.X) ^ j / b (j + 1) * F (m - j)) =
          ((1 - RatFunc.X) ^ j * F (m - j) - (1 - RatFunc.X) ^ (j + 1) * F (m - (j + 1)))
            + (1 - RatFunc.X) ^ j / b (j + 1) * F (m - 1 - j) := by
        intro j hj
        have := mem_range.1 hj
        have := hb j
        rw [show m - (j + 1) = m - 1 - j by omega, ← hFs (m - 1 - j), show m - 1 - j + 1 = m - j by omega,
          show b (m + 1) = b (j + 1) + RatFunc.X ^ (j + 1) * b (m - j) by rw [← hbadd]; congr 1; omega,
          hbq (j + 1)]
        field_simp
        ring
      rw [Nat.add_sub_cancel, sum_range_succ, mul_add, mul_sum, sum_congr rfl e, sum_add_distrib,
        sum_range_sub' (fun j => (1 - RatFunc.X) ^ j * F (m - j)), ← ih, Nat.sub_zero, Nat.sub_self,
        ← hFs m]
      field_simp [hb m]
      push_cast
      ring
  · have hM : (∏ i ∈ range m, qn (i + 1)).Monic :=
      monic_prod_of_monic _ _ fun i _ => qn_monic i.succ_pos
    refine ⟨_, 1, hM, ?_⟩
    simp only [hF, b, ← map_prod, map_one, mul_inv_cancel₀ (image_ne_zero hM)]

end OMA.P_mo_361598_c2

open OMA.P_mo_361598_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_361598_c2.main := by
  intro n hn
  obtain ⟨P, hP⟩ := r_poly n hn
  obtain ⟨M, Q, hM, h⟩ := a_mem n hn
  have h1 : φ M * P = φ (Q * U n) := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, hP]
    change ψ M * _ = ψ (Q * U n)
    rw [map_mul ψ, ← h, mul_assoc]
    exact congrArg _ (div_mul_cancel₀ _ (v_ne n)).symm
  obtain ⟨T, hT⟩ := (Polynomial.map_dvd_map _ (RingHom.injective_int (Int.castRingHom ℚ)) hM).1 ⟨P, h1.symm⟩
  rw [hT, map_mul] at h1
  exact ⟨T, hP.symm.trans (congrArg ι (mul_left_cancel₀ (hM.map (Int.castRingHom ℚ)).ne_zero h1))⟩
