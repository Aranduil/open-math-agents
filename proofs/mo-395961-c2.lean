import OMAStatements.S_mo_395961_c2

open Polynomial Function
open OMA.S_mo_395961_c2

private theorem parentIds {R : Type} [CommRing R] (p : R[X]) :
    L (L p) = X ^ 2 * derivative (derivative (derivative (derivative p))) ∧
      derivative (B p) - B (derivative p) = -derivative (derivative p) := by
  constructor <;> simp [L, B, derivative_mul] <;> ring

private theorem scaledIter {K : Type} [CommRing K] [Algebra ℚ K]
    (t : K) (T : K[X] → K[X]) (H : ∀ (c : K) p, T (c • p) = c • T p)
    (k : ℕ) (p : K[X]) :
    (fun q => t • T q)^[k] p = t^k • T^[k] p := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, H, smul_smul, pow_succ']

private theorem expRelation {K : Type} [CommRing K] [Algebra ℚ K]
    (A C : K[X] → K[X])
    (hA : ∀ p q, A (p - q) = A p - A q)
    (hAn : ∀ (k : ℕ) p, A (k • p) = k • A p)
    (hDiff : ∀ p, A p = C p - derivative p)
    (hComm : ∀ p, A (derivative p) = derivative (C p))
    (t : K) (p : K[X]) (N : ℕ)
    (hTop : derivative (C^[N] p) = 0)
    (hAs : ∀ (c : K) p, A (c • p) = c • A p)
    (hCs : ∀ (c : K) p, C (c • p) = c • C p) :
    (∑ k ∈ Finset.range (N+1), ((k.factorial : ℚ)⁻¹) • (fun q => t • A q)^[k] p) =
      (∑ k ∈ Finset.range (N+1), ((k.factorial : ℚ)⁻¹) • (fun q => t • C q)^[k] p) -
        t • derivative
          (∑ k ∈ Finset.range (N+1), ((k.factorial : ℚ)⁻¹) • (fun q => t • C q)^[k] p) := by
  have hp (k : ℕ) : A^[k+1] p = C^[k+1] p - (k+1) • derivative (C^[k] p) := by
    induction k with
    | zero => simpa using hDiff p
    | succ k ih =>
      rw [iterate_succ_apply' A, ih, hA, hAn, hComm, hDiff,
        ← iterate_succ_apply' C k p, ← iterate_succ_apply' C (k+1) p]
      simp only [Nat.succ_eq_add_one, add_nsmul, one_nsmul]
      abel
  have hs (k : ℕ) :
      ((Nat.factorial (k+1) : ℚ)⁻¹) • (fun q => t • A q)^[k+1] p =
      ((Nat.factorial (k+1) : ℚ)⁻¹) • (fun q => t • C q)^[k+1] p -
        t • derivative (((k.factorial : ℚ)⁻¹) • (fun q => t • C q)^[k] p) := by
    rw [scaledIter t A hAs, scaledIter t C hCs, scaledIter t C hCs, hp,
      smul_sub, smul_sub, derivative_smul, derivative_smul, pow_succ']
    have hfac : (↑(Nat.factorial (k+1)) : ℚ)⁻¹ * (↑(k+1) : ℚ) =
        (↑k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h : (↑(k+1) : ℚ) ≠ 0 := by positivity
      field_simp
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_comm (t * t^k) (↑(k+1) : ℚ),
      ← mul_smul (↑(Nat.factorial (k+1)) : ℚ)⁻¹ (↑(k+1) : ℚ), hfac,
      smul_comm t (↑k.factorial : ℚ)⁻¹, smul_smul]
  have ht : t • derivative
      (∑ k ∈ Finset.range (N+1), ((k.factorial : ℚ)⁻¹) • (fun q => t • C q)^[k] p) =
      ∑ k ∈ Finset.range N, t • derivative
        (((k.factorial : ℚ)⁻¹) • (fun q => t • C q)^[k] p) := by
    rw [Finset.sum_range_succ, map_add, smul_add, scaledIter t C hCs,
      derivative_smul, derivative_smul, hTop]
    simp [map_sum, Finset.smul_sum]
  rw [ht, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [hs, Finset.sum_sub_distrib, iterate_zero, id_eq, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul]
  abel

private theorem degreeB {K : Type} [CommRing K] (p : K[X]) (n : ℕ)
    (h : p.natDegree ≤ n+1) : (B p).natDegree ≤ n := by
  unfold B
  rw [natDegree_neg]
  have hd := natDegree_derivative_le p
  have hdd := natDegree_derivative_le (derivative p)
  by_cases hz : derivative (derivative p) = 0
  · simp [hz]
  have hp : (derivative (derivative p)).natDegree + 1 ≤ n := by
    have hh : (derivative p).natDegree ≠ 0 := by
      intro hh
      apply hz
      rw [eq_C_of_natDegree_eq_zero hh, derivative_C]
    omega
  have hb := natDegree_mul_le (p := (X : K[X])) (q := derivative (derivative p))
  have hx : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
  omega

private theorem degreeL {K : Type} [CommRing K] (p : K[X]) (n : ℕ)
    (h : p.natDegree ≤ n+1) : (L p).natDegree ≤ n := by
  change (B p + derivative p).natDegree ≤ n
  exact (natDegree_add_le _ _).trans (max_le (degreeB p n h) (by
    have := natDegree_derivative_le p
    omega))

private theorem topDeriv {K : Type} [CommRing K] (C : K[X] → K[X])
    (hc : ∀ p n, p.natDegree ≤ n+1 → (C p).natDegree ≤ n)
    (p : K[X]) (n : ℕ) (hn : p.natDegree ≤ n) :
    derivative (C^[n] p) = 0 := by
  induction n generalizing p with
  | zero =>
    have hz : p.natDegree = 0 := by omega
    simp only [iterate_zero, id_eq]
    rw [eq_C_of_natDegree_eq_zero hz, derivative_C]
  | succ n ih => rw [iterate_succ_apply]; exact ih _ (hc _ _ hn)

private theorem geom {K : Type} [CommRing K] (t : K) (q : K[X]) (N : ℕ)
    (h : derivative^[N+1] q = 0) :
    (∑ k ∈ Finset.range (N+1), t^k • derivative^[k] (q - t • derivative q)) = q := by
  have hd (k : ℕ) (a b : K[X]) :
      derivative^[k] (a - t • b) = derivative^[k] a - t • derivative^[k] b := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, map_sub, derivative_smul]
  simp only [hd, smul_sub, smul_smul, ← pow_succ, ← iterate_succ_apply,
    Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp [h]

private theorem linearFacts {K : Type} [CommRing K] [Algebra ℚ K]
    (t : K) (p : K[X]) :
    expOp (fun q => t • M q) p =
      expOp (fun q => t • B q) p - t • derivative (expOp (fun q => t • B q) p) ∧
    expOp (fun q => t • L q) p =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        t ^ j • derivative^[j] (expOp (fun q => t • B q) p) := by
  constructor
  · exact expRelation M B
      (by intros; simp [M, derivative_sub, mul_sub]; abel)
      (by intros; simp [M, derivative_smul, mul_nsmul, nsmul_sub]; ring)
      (by intros; rfl)
      (by intro q; simp [M, B, derivative_mul]; ring)
      t p _ (topDeriv B degreeB p _ le_rfl)
      (by intros; simp [M, smul_sub, smul_neg])
      (by intros; simp [B, smul_neg])
  · have hr : expOp (fun q => t • B q) p =
        expOp (fun q => t • L q) p - t • derivative (expOp (fun q => t • L q) p) :=
      expRelation B L
        (by intros; simp [B, derivative_sub, mul_sub]; ring)
        (by intros; simp [B, derivative_smul, mul_nsmul]; ring)
        (by intros; simp [L, B])
        (by intro q; simp [L, B, derivative_mul])
        t p _ (topDeriv L degreeL p _ le_rfl)
        (by intros; simp [B, smul_neg])
        (by intros; simp [L, smul_add, smul_neg])
    have hi (q : K[X]) (hq : q.natDegree ≤ p.natDegree) :
        derivative^[p.natDegree+1] q = 0 := by
      rw [iterate_succ_apply']
      exact topDeriv derivative (by intro r n hn; have := natDegree_derivative_le r; omega)
          q _ hq
    have hq : (expOp (fun q => t • L q) p).natDegree ≤ p.natDegree := by
      unfold expOp
      apply natDegree_sum_le_of_forall_le
      intro k hk
      rw [scaledIter t L (by intros; simp [L, smul_add, smul_neg])]
      refine (natDegree_smul_le _ _).trans ((natDegree_smul_le _ _).trans ?_)
      clear hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [iterate_succ_apply']
        exact degreeL _ _ (by omega)
    rw [hr, geom t _ _ (hi _ hq)]

private theorem monoIter {K : Type} [CommRing K] [Algebra ℚ K]
    (T : K[X] → K[X]) (f : ℤ → ℤ) (t : K)
    (hs : ∀ (c : K) p, T (c • p) = c • T p)
    (hm : ∀ m : ℕ, T (X^(m+1)) = (f (m+1) : K) • X^m)
    (n k : ℕ) (hk : k ≤ n) :
    (fun q => t • T q)^[k] (X^n) =
      (t^k * ∏ j ∈ Finset.range k, (f ((n : ℤ)-j) : K)) • X^(n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), hs]
    have he : n-k = (n-(k+1))+1 := by omega
    rw [show (X : K[X])^(n-k) = X^((n-(k+1))+1) by rw [← he], hm,
      Finset.prod_range_succ, pow_succ', smul_smul, smul_smul]
    have hz : ((↑(n-(k+1)) : ℤ)+1) = (n : ℤ)-k := by omega
    rw [hz]
    congr 1
    ring

private theorem signedProd {K : Type} [CommRing K] (t : K) (f : ℕ → K) (k : ℕ) :
    t^k * (∏ j ∈ Finset.range k, -(f j)) = (-t)^k * ∏ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, Finset.prod_range_succ]
    calc
      _ = (t^k * ∏ j ∈ Finset.range k, -(f j)) * ((-t) * f k) := by ring
      _ = _ := by rw [ih]; ring

private theorem monoFacts {K : Type} [CommRing K] [Algebra ℚ K] (t : K) (n : ℕ) :
    (expOp (fun q => t • M q) (X ^ n : K[X]) =
        ∑ k ∈ Finset.range (n + 1),
          ((-t) ^ k * ((n.choose k) ^ 2 * k.factorial : K)) • (X ^ (n - k) : K[X])) ∧
    (expOp (fun q => t • L q) (X ^ n : K[X]) =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℚ)⁻¹ •
            ((-t) ^ k * ∏ j ∈ Finset.range k, ((n - j : ℤ) * ((n - j : ℤ) - 2) : K))) •
            X ^ (n - k)) := by
  cases subsingleton_or_nontrivial K with
  | inl h => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr h =>
    simp only [expOp, natDegree_X_pow]
    constructor
    · apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [monoIter M (fun z => -(z*z)) t
        (by intros; simp [M, smul_sub, smul_neg])
        (by
          intro m
          cases m with
          | zero => simp [M]
          | succ m =>
            simp only [M, derivative_X_pow_succ, derivative_C_mul, Int.cast_neg,
              Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, smul_eq_C_mul]
            rw [pow_succ (X : K[X]) m, map_neg, map_mul]
            push_cast
            simp only [map_add, map_one]
            ring) n k hkn]
      simp only [Int.cast_neg, Int.cast_mul]
      rw [signedProd, Finset.prod_mul_distrib]
      have hprod : (∏ j ∈ Finset.range k, (((n : ℤ)-j : ℤ) : K)) =
          (n.choose k : K) * (k.factorial : K) := by
        calc
          _ = ∏ j ∈ Finset.range k, ((n-j : ℕ) : K) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
            rw [← Int.ofNat_sub hjn, Int.cast_natCast]
          _ = (n.descFactorial k : K) := by rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
          _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
      rw [hprod]
      have hf : (↑k.factorial : ℚ) ≠ 0 := by positivity
      have hc : algebraMap ℚ K ((↑k.factorial : ℚ)⁻¹) * (k.factorial : K) = 1 := by
        rw [← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ hf, map_one]
      rw [← smul_assoc]
      apply congrArg (fun a : K => a • (X : K[X])^(n-k))
      rw [Algebra.smul_def]
      rw [show algebraMap ℚ K ((↑k.factorial : ℚ)⁻¹) *
          ((-t)^k * ((n.choose k : K) * k.factorial *
            ((n.choose k : K) * k.factorial))) =
          (algebraMap ℚ K ((↑k.factorial : ℚ)⁻¹) * k.factorial) *
            ((-t)^k * ((n.choose k : K)^2 * k.factorial)) by ring, hc, one_mul]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [monoIter L (fun z => -(z*(z-2))) t
        (by intros; simp [L, smul_add, smul_neg])
        (by
          intro m
          cases m with
          | zero => simp [L]
          | succ m =>
            simp only [L, derivative_X_pow_succ, derivative_C_mul, Int.cast_neg,
              Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one,
              Int.cast_ofNat, smul_eq_C_mul]
            rw [pow_succ (X : K[X]) m, map_neg, map_mul]
            push_cast
            simp only [map_add, map_sub, map_one, map_ofNat]
            ring) n k hkn]
      simp only [Int.cast_neg]
      rw [signedProd, smul_assoc]
      push_cast
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_395961_c2.main := by
  exact ⟨fun _ _ p => parentIds p, fun _ _ _ t p => (linearFacts t p).1,
    fun _ _ _ t n => (monoFacts t n).1, fun _ _ _ t p => (linearFacts t p).2,
    fun _ _ _ t n => (monoFacts t n).2⟩
