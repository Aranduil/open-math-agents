import OMAStatements.S_mo_395961_c2


open Polynomial OMA.S_mo_395961_c2

theorem aux_alg {A : Type*} [Ring A] (D S : A) (h : D * S = S * D - D * D) (k : ℕ) :
    (S - D) ^ (k + 1) = S ^ (k + 1) - ((k + 1 : ℕ) : A) * (D * S ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : ∀ a : A, a * ((k + 1 : ℕ) : A) = ((k + 1 : ℕ) : A) * a := fun a => (Nat.cast_commute _ a).symm
    have h' : S * D = D * S + D * D := by rw [h]; abel
    rw [pow_succ', ih, sub_mul, mul_sub, mul_sub, ← mul_assoc S _ (D * S ^ k), hc S,
      ← mul_assoc D _ (D * S ^ k), hc D, mul_assoc _ S, ← mul_assoc S D, h', mul_assoc _ D (D * S ^ k),
      add_mul, mul_assoc D S, ← pow_succ', ← pow_succ', mul_assoc D D, Nat.cast_succ (k + 1)]
    noncomm_ring

section
variable {K : Type} [CommRing K]

noncomputable def Dl : Module.End K K[X] := derivative
noncomputable def Bl : Module.End K K[X] where
  toFun := B
  map_add' a b := by simp only [B, map_add]; ring
  map_smul' a b := by simp [B]
noncomputable def Ll : Module.End K K[X] where
  toFun := L
  map_add' a b := by simp only [L, map_add]; ring
  map_smul' a b := by simp [L, smul_add]
noncomputable def Ml : Module.End K K[X] where
  toFun := M
  map_add' a b := by simp only [M, map_add]; ring
  map_smul' a b := by simp [M, smul_sub]

theorem DB : (Dl : Module.End K K[X]) * Bl = Bl * Dl - Dl * Dl := by
  ext1 n
  refine LinearMap.ext fun a => ?_
  show derivative (B _) = B (derivative _) - derivative (derivative _)
  simp only [B, map_neg, derivative_mul, derivative_X]; ring

theorem ML : (Ml : Module.End K K[X]) = Bl - Dl := rfl
theorem BL : (Bl : Module.End K K[X]) = Ll - Dl := by
  refine LinearMap.ext fun a => ?_
  show B a = L a - derivative a
  simp only [B, L]; ring
theorem LB : (Ll : Module.End K K[X]) = Bl + Dl := rfl
theorem DL : (Dl : Module.End K K[X]) * Ll = Ll * Dl - Dl * Dl := by
  rw [LB, mul_add, add_mul, DB]; abel

def V (d : ℕ) (q : K[X]) : Prop := ∀ m, d ≤ m → q.coeff m = 0

theorem V_D (d : ℕ) (q : K[X]) (h : V (d + 1) q) : V d (Dl q) := by
  intro m hm
  show (derivative q).coeff m = 0
  rw [coeff_derivative, h _ (by omega), zero_mul]

theorem V_B (d : ℕ) (q : K[X]) (h : V (d + 1) q) : V d (Bl q) := by
  intro m hm
  show (-(X * derivative (derivative q))).coeff m = 0
  rw [coeff_neg]
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative, coeff_derivative, h _ (by omega)]; simp

theorem V_L (d : ℕ) (q : K[X]) (h : V (d + 1) q) : V d (Ll q) := by
  intro m hm
  have := V_B d q h m hm
  have h2 := V_D d q h m hm
  rw [LB, LinearMap.add_apply, coeff_add, this, h2, add_zero]

theorem V_pow (S : Module.End K K[X]) (hS : ∀ d q, V (d + 1) q → V d (S q)) (k d : ℕ) (q : K[X])
    (h : V (d + k) q) : V d ((S ^ k) q) := by
  induction k generalizing d with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hS _ _ (ih _ (by rwa [show d + 1 + k = d + (k + 1) by ring]))

theorem V_zero (q : K[X]) (h : V 0 q) : q = 0 := by
  ext m; simpa using h m (Nat.zero_le _)

theorem V_nat (p : K[X]) : V (p.natDegree + 1) p := fun m hm =>
  coeff_eq_zero_of_natDegree_lt (by omega)

noncomputable def f (K : Type) [CommRing K] [Algebra ℚ K] (k : ℕ) : K :=
  algebraMap ℚ K ((k.factorial : ℚ)⁻¹)

theorem f_fac [Algebra ℚ K] (k : ℕ) : f K k * (k.factorial : K) = 1 := by
  have h : ((k.factorial : ℚ)) ≠ 0 := by positivity
  rw [f, ← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ h, map_one]

theorem f_succ [Algebra ℚ K] (k : ℕ) : f K (k + 1) * ((k + 1 : ℕ) : K) = f K k := by
  have h : ((k.factorial : ℚ)) ≠ 0 := by positivity
  rw [f, f, ← map_natCast (algebraMap ℚ K), ← map_mul]
  congr 1
  rw [Nat.factorial_succ]; push_cast; field_simp

theorem iter (S : Module.End K K[X]) (t : K) (k : ℕ) (p : K[X]) :
    (fun q => t • S q)^[k] p = t ^ k • (S ^ k) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', pow_succ' S, Module.End.mul_apply, map_smul,
      smul_smul]

theorem exp_eq [Algebra ℚ K] (S : Module.End K K[X]) (t : K) (p : K[X]) :
    expOp (fun q => t • S q) p =
      ∑ k ∈ Finset.range (p.natDegree + 1), (f K k * t ^ k) • (S ^ k) p := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iter, mul_smul, f, algebraMap_smul]

theorem exp_sub [Algebra ℚ K] (S : Module.End K K[X]) (hS : ∀ d q, V (d + 1) q → V d (S q))
    (h : Dl * S = S * Dl - Dl * Dl) (t : K) (p : K[X]) :
    expOp (fun q => t • (S - Dl : Module.End K K[X]) q) p =
      expOp (fun q => t • S q) p - t • derivative (expOp (fun q => t • S q) p) := by
  rw [exp_eq, exp_eq]
  have e1 : ∀ q : K[X], derivative q = Dl q := fun _ => rfl
  have e2 : Dl ((S ^ p.natDegree) p) = 0 := by
    apply V_zero
    apply V_D
    apply V_pow S hS
    rw [add_comm, add_comm 0]
    exact V_nat p
  rw [e1, map_sum, Finset.sum_range_succ (fun k => Dl ((f K k * t ^ k) • (S ^ k) p)), map_smul, e2,
    smul_zero, add_zero, Finset.sum_range_succ' _ p.natDegree, Finset.sum_range_succ' _ p.natDegree,
    Finset.smul_sum]
  have : ∀ k, (f K (k + 1) * t ^ (k + 1)) • ((S - Dl : Module.End K K[X]) ^ (k + 1)) p =
      (f K (k + 1) * t ^ (k + 1)) • (S ^ (k + 1)) p - t • Dl ((f K k * t ^ k) • (S ^ k) p) := by
    intro k
    rw [aux_alg _ _ h, LinearMap.sub_apply, smul_sub, map_smul, smul_smul]
    congr 1
    rw [Module.End.mul_apply, Module.End.natCast_apply, Module.End.mul_apply,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, ← f_succ k]
    congr 1; ring
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib]
  simp only [pow_zero]
  abel

theorem pow_X (S : Module.End K K[X]) (c : ℕ → K) (h : ∀ m, S (X ^ m) = c m • X ^ (m - 1))
    (n k : ℕ) : (S ^ k) (X ^ n) = (∏ j ∈ Finset.range k, c (n - j)) • X ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, Finset.prod_range_succ,
      Nat.sub_sub]

theorem exp_X [Algebra ℚ K] (S : Module.End K K[X]) (c : ℕ → K) (h : ∀ m, S (X ^ m) = c m • X ^ (m - 1))
    (t : K) (n : ℕ) : expOp (fun q => t • S q) (X ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        (f K k * t ^ k * ∏ j ∈ Finset.range k, c (n - j)) • X ^ (n - k) := by
  nontriviality K
  rw [exp_eq, natDegree_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_X S c h, smul_smul]

theorem M_X (m : ℕ) : Ml (X ^ m : K[X]) = (-((m:K)) ^ 2) • X ^ (m - 1) := by
  show M _ = _
  rcases m with _ | _ | m
  · simp [M]
  · simp [M]
  · simp only [M, derivative_X_pow, derivative_C_mul, smul_eq_C_mul, Nat.add_sub_cancel,
      show m + 1 + 1 - 1 = m + 1 by omega]
    simp only [map_neg, map_pow, map_natCast]
    push_cast; ring

theorem L_X (m : ℕ) : Ll (X ^ m : K[X]) = (-((m:K) * (m - 2))) • X ^ (m - 1) := by
  show L _ = _
  rcases m with _ | _ | m
  · simp [L]
  · simp [L]; norm_num
  · simp only [L, derivative_X_pow, derivative_C_mul, smul_eq_C_mul, Nat.add_sub_cancel,
      show m + 1 + 1 - 1 = m + 1 by omega]
    simp only [map_neg, map_mul, map_sub, map_natCast, map_ofNat]
    push_cast; ring

end

theorem tele {K : Type} [CommRing K] (t : K) (q : K[X]) (n : ℕ) :
    ∑ j ∈ Finset.range n, t ^ j • derivative^[j] (q - t • derivative q) =
      q - t ^ n • derivative^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, iterate_derivative_sub, iterate_derivative_smul,
      ← Function.iterate_succ_apply, smul_sub, smul_smul, pow_succ]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_395961_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ p
    constructor
    · simp only [L, map_neg, map_add, derivative_mul, derivative_X, derivative_one]
      ring
    · simp only [B, map_neg, derivative_mul, derivative_X]
      ring
  · intro K _ _ t p
    exact exp_sub Bl V_B DB t p
  · intro K _ _ t n
    refine (exp_X Ml _ M_X t n).trans (Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    have h : ∏ j ∈ Finset.range k, (-((n - j : ℕ) : K) ^ 2) =
        (-1) ^ k * ((k.factorial : K) * (n.choose k : K)) ^ 2 := by
      rw [Finset.prod_neg, Finset.card_range, Finset.prod_pow, ← Nat.cast_prod,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [h, neg_pow t]
    linear_combination ((-1) ^ k * t ^ k * (n.choose k : K) ^ 2 * (k.factorial : K)) * f_fac (K := K) k
  · intro K _ _ t p
    have h := exp_sub (K := K) Ll V_L DL t p
    rw [← BL] at h
    have h1 : expOp (fun q => t • B q) p = _ := h
    rw [h1, tele]
    have h2 : (Dl ^ (p.natDegree + 1)) (expOp (fun q => t • Ll q) p) = 0 := by
      apply V_zero
      apply V_pow Dl V_D
      rw [exp_eq]
      intro m hm
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_smul, V_pow Ll V_L k (p.natDegree + 1) p
        (fun i hi => V_nat p i (by omega)) m (by omega), smul_zero]
    rw [Module.End.pow_apply] at h2
    have h3 : derivative^[p.natDegree + 1] (expOp (fun q => t • L q) p) = 0 := h2
    show _ = expOp (fun q => t • L q) p - t ^ (p.natDegree + 1) •
      derivative^[p.natDegree + 1] (expOp (fun q => t • L q) p)
    rw [h3, smul_zero, sub_zero]
  · intro K _ _ t n
    refine (exp_X Ll _ L_X t n).trans (Finset.sum_congr rfl fun k hk => ?_)
    congr 1
    have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
    have h : ∏ j ∈ Finset.range k, (-(((n - j : ℕ) : K) * (((n - j : ℕ) : K) - 2))) =
        (-1) ^ k * ∏ j ∈ Finset.range k, (((n - j : ℤ) : K) * (((n - j : ℤ) : K) - 2)) := by
      rw [Finset.prod_neg, Finset.card_range]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [h, neg_pow t, Algebra.smul_def, f]
    ring
