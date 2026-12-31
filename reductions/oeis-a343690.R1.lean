import OMAStatements.S_oeis_a343690

-- Reduction oeis-a343690.R1 of A343690: Minimal value of positive discriminants of number fields of degree n.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a343690_R1

open NumberField NumberField.InfinitePlace Polynomial Module
open scoped NumberField NNReal IntermediateField

/- A counterexample would give an absolute minimizer with two or three real
places modulo four. To exclude a candidate, a smaller field of either sign
suffices. Both searches below have finite coefficient ranges at fixed degree.

The primitive case uses a box with one real coordinate below one in absolute
value. Every other coordinate is bounded by the same small radius. -/

def H1 : Prop :=
    ∀ (n : ℕ), 4 ≤ n → ∀ p : ℤ[X], p.Monic → p.natDegree = n →
    ∀ h : Irreducible (p.map (algebraMap ℤ ℚ)),
    let g := p.map (algebraMap ℤ ℚ)
    let _ : Fact (Irreducible g) := ⟨h⟩
    let K := AdjoinRoot g
    let _ : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis h.ne_zero).finite
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let d := (discr K).natAbs
    let s := nrComplexPlaces K
    2 ≤ nrRealPlaces K % 4 →
    d ≤ n^n * 2^(n-1) →
    ((n+1).Prime → d ≤ (n+1)^(n-1)) →
    3^(2*s)*n^(2*n) ≤ 4^(2*s)*n.factorial^2*d →
    (∀ i : ℕ, (p.coeff i).natAbs ^ (2*(n-1)) ≤ (d+1)^(n-i) * (n.choose i)^(2*(n-1))) →
    (∀ r ∈ (p.map (algebraMap ℤ ℂ)).roots, ‖r‖^(2*(n-1)) < (d : ℝ)+1) →
    (∃ z ∈ (p.map (algebraMap ℤ ℂ)).roots, z.im = 0 ∧ ‖z‖ < 1) →
    (∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), finrank ℚ L = n ∧ (discr L).natAbs < d

/- For a field with intermediate fields, make every conjugate except one
small instead. This forces the integer to generate the whole field. Pass to
a maximal proper base E and bound the norm R of the relative different. -/
def H2 : Prop :=
    ∀ (n : ℕ), 4 ≤ n → ∀ p : ℤ[X], p.Monic → p.natDegree = n →
    ∀ h : Irreducible (p.map (algebraMap ℤ ℚ)),
    let g := p.map (algebraMap ℤ ℚ)
    let _ : Fact (Irreducible g) := ⟨h⟩
    let K := AdjoinRoot g
    let _ : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis h.ne_zero).finite
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let d := (discr K).natAbs
    let s := nrComplexPlaces K
    2 ≤ nrRealPlaces K % 4 →
    d ≤ n^n * 2^(n-1) →
    ((n+1).Prime → d ≤ (n+1)^(n-1)) →
    3^(2*s)*n^(2*n) ≤ 4^(2*s)*n.factorial^2*d →
    (∀ i : ℕ, (p.coeff i).natAbs ≤ n.choose i * (d.sqrt + 1)) →
    (∃ z ∈ (p.map (algebraMap ℤ ℂ)).roots, ∀ r ∈ (p.map (algebraMap ℤ ℂ)).roots,
      r ≠ z → ‖r‖ < 1) →
    ∀ E : IntermediateField ℚ K, IsCoatom E →
    let _ : NumberField E := NumberField.of_tower ℚ K E
    let m := finrank ℚ E
    let e := finrank E K
    let R := Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 K))
    2 ≤ m → 2 ≤ e → m * e = n →
    d = R * (discr E).natAbs^e →
    (e = 2 → R ≤ 3^m) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), finrank ℚ L = n ∧ (discr L).natAbs < d

lemma parity_sign (n : ℕ) : (-1 : ℤ) ^ (n * (n - 1) / 2) = (-1 : ℤ) ^ (n / 2) := by
  have h (m : ℕ) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := by
    nth_rw 1 [← Nat.mod_add_div m 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [h, h (n / 2)]
  congr 1
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hx : n * (n - 1) = 2 * (2 * (k*k) - k) := by
      rw [Nat.mul_sub, mul_one, Nat.mul_sub, hk]; ring_nf
    have : k ≤ 2 * (k*k) := by nlinarith
    omega
  · have hx : n * (n - 1) = 2 * (2 * (k*k) + k) := by
      rw [hk, Nat.add_sub_cancel]; ring
    omega

lemma manyReal (K : Type) [Field K] [NumberField K] {n : ℕ}
    (h : finrank ℚ K = n)
    (hbad : (discr K).sign ≠ (-1 : ℤ) ^ (n / 2)) :
    2 ≤ nrRealPlaces K := by
  rw [sign_discr] at hbad
  have hh := card_add_two_mul_card_eq_rank K
  by_contra! hl
  exact hbad (congrArg (fun m : ℕ => (-1 : ℤ)^m) (by omega))

-- The third cyclotomic field beats every positive quadratic field.
lemma positiveQuad (K : Type) [Field K] [NumberField K]
    (h : finrank ℚ K = 2) (hp : 0 < discr K) : 3 < discr K := by
  have hR := manyReal K h (by rw [Int.sign_eq_one_of_pos hp]; norm_num)
  have hh := card_add_two_mul_card_eq_rank K
  have hc : nrComplexPlaces K = 0 := by omega
  have hb := NumberField.abs_discr_ge' K
  rw [h, hc, abs_of_pos hp] at hb
  norm_num [Nat.factorial] at hb
  exact_mod_cast (show (3:ℝ) < (discr K : ℝ) by linarith)

lemma negativeQuad :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧ discr K = -3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclotomicExtension {(3 : ℕ)} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  refine ⟨CyclotomicField 3 ℚ, inferInstance, inferInstance, ?_, ?_⟩
  · rw [IsCyclotomicExtension.finrank _ (cyclotomic.irreducible_rat (by decide : 0 < 3))]
    decide
  · rw [IsCyclotomicExtension.Rat.discr_prime 3]
    norm_num

-- Compute the norm of a linear expression by the characteristic polynomial.
lemma normShift {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K) (t : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K t - pb.gen) = (minpoly ℚ pb.gen).eval t := by
  rw [Algebra.norm_eq_matrix_det pb.basis, ← charpoly_leftMulMatrix pb,
    Matrix.eval_charpoly, map_sub, AlgHom.commutes]
  rfl

-- Changing from an integral basis to integral powers costs a nonzero integer square.
lemma indexSquare {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ pb.basis = (z : ℚ)^2 * (discr K : ℚ) := by
  classical
  let e := pb.basis.indexEquiv (integralBasis K)
  let v := fun j => pb.basis (e.symm j)
  let w : Free.ChooseBasisIndex ℤ (𝓞 K) → 𝓞 K :=
    fun j => ⟨v j, by dsimp [v]; rw [pb.basis_eq_pow]; exact hi.pow _⟩
  let M := (NumberField.RingOfIntegers.basis K).toMatrix w
  have hM : M.map (algebraMap ℤ ℚ) = (integralBasis K).toMatrix v := by
    ext i j
    exact (integralBasis_repr_apply K (w j) i).symm
  have hv : Matrix.vecMul (integralBasis K) ((M.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) = v := by
    rw [hM]
    funext j
    simpa only [Matrix.vecMul, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def, mul_comm] using (integralBasis K).sum_repr (v j)
  have H := Algebra.discr_of_matrix_vecMul (integralBasis K) (M.map (algebraMap ℤ ℚ))
  have hdet : (M.map (algebraMap ℤ ℚ)).det = (M.det : ℚ) :=
    ((algebraMap ℤ ℚ).map_det M).symm
  rw [hv, hdet, ← coe_discr K] at H
  change Algebra.discr ℚ (⇑pb.basis ∘ ⇑e.symm) = _ at H
  rw [Algebra.discr_reindex] at H
  refine ⟨M.det, ?_, H⟩
  intro h
  rw [h, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at H
  exact Algebra.discr_not_zero_of_basis ℚ pb.basis H

lemma rootData {f : ℤ[X]} (hm : f.Monic) (hp : Irreducible f) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (pb : PowerBasis ℚ K),
      finrank ℚ K = f.natDegree ∧ IsIntegral ℤ pb.gen ∧
      minpoly ℚ pb.gen = f.map (algebraMap ℤ ℚ) := by
  let g := f.map (algebraMap ℤ ℚ)
  have hi : Irreducible g := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hp
  have : Fact (Irreducible g) := ⟨hi⟩
  have hg : g.Monic := hm.map _
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  let : FiniteDimensional ℚ (AdjoinRoot g) := pb.finite
  let : NumberField (AdjoinRoot g) := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hmin : minpoly ℚ pb.gen = g := by
    have h := AdjoinRoot.minpoly_root hi.ne_zero
    rw [hg.leadingCoeff, inv_one, map_one, mul_one] at h
    exact h
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, pb, ?_, ?_, ?_⟩
  · rw [pb.finrank, AdjoinRoot.powerBasis_dim, show g.natDegree = f.natDegree from hm.natDegree_map _]
  · refine ⟨f, hm, ?_⟩
    have hr : aeval pb.gen g = 0 := (congrArg (aeval pb.gen) hmin.symm).trans (minpoly.aeval ℚ pb.gen)
    exact (aeval_map_algebraMap ℚ pb.gen f).symm.trans hr
  · exact hmin

-- Eisenstein at two for every degree and every even linear coefficient.
lemma trinom {n : ℕ} (hn : 2 ≤ n) (a : ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (pb : PowerBasis ℚ K),
      finrank ℚ K = n ∧ IsIntegral ℤ pb.gen ∧
      minpoly ℚ pb.gen = X ^ n + (C (2 * (a : ℚ)) * X + C 2) := by
  let f : ℤ[X] := X ^ n + (C (2 * a) * X + C 2)
  have hdeg : (C (2 * a) * X + C 2).degree < (n : WithBot ℕ) := by
    have hn' : (1 : WithBot ℕ) < n := by exact_mod_cast (show 1 < n by omega)
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) hn'
    · exact lt_of_le_of_lt degree_C_le (lt_trans zero_lt_one hn')
  have hm : f.Monic := monic_X_pow_add hdeg
  have hf : f.natDegree = n := by
    apply natDegree_eq_of_degree_eq_some
    unfold f
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  have hp : Irreducible f := by
    apply irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro m h
      rw [coe_lt_degree, hf] at h
      rw [Ideal.mem_span_singleton]
      simp only [f, coeff_add, coeff_X_pow, if_neg h.ne, zero_add, coeff_C_mul_X, coeff_C]
      split_ifs <;> simp
    · rw [degree_eq_natDegree hm.ne_zero, hf]
      exact_mod_cast (show 0 < n by omega)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [f, coeff_X_pow, ne_of_lt (show 0 < n by omega)]
    · exact hm.isPrimitive
  obtain ⟨K, F, NF, pb, hd, hi, hmin⟩ := rootData hm hp
  refine ⟨K, F, NF, pb, hd.trans hf, hi, ?_⟩
  rw [hmin]
  simp [f]
  rw [map_ofNat]

-- Write z = (n-1)c. Evaluate the norm of 1 - z times the generator.
lemma shiftedFactor {n : ℕ} (hn : 2 ≤ n) (c : ℚ) {K : Type} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hd : finrank ℚ K = n)
    (hp : minpoly ℚ pb.gen = X^n + (C (-2 * n * c) * X + C 2)) :
    Algebra.norm ℚ (1 - algebraMap ℚ K (((n : ℚ) - 1) * c) * pb.gen) =
      1 - 2*c*(((n : ℚ)-1)*c)^(n-1) := by
  let z : ℚ := ((n : ℚ) - 1) * c
  have he : n-1+1 = n := by omega
  by_cases h : z = 0
  · change Algebra.norm ℚ (1 - algebraMap ℚ K z * pb.gen) = 1 - 2*c*z^(n-1)
    simp [h, zero_pow (by omega : n-1 ≠ 0)]
  have hz : z^n = z^(n-1)*z := by rw [← pow_succ, he]
  have h1 : (1 - algebraMap ℚ K z * pb.gen) =
      algebraMap ℚ K z * (algebraMap ℚ K z⁻¹ - pb.gen) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel₀ h, map_one]
  change Algebra.norm ℚ (1 - algebraMap ℚ K z * pb.gen) = 1 - 2*c*z^(n-1)
  rw [h1, map_mul, Algebra.norm_algebraMap, hd, normShift, hp]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  rw [mul_add, ← mul_pow, mul_inv_cancel₀ h, one_pow, hz]
  have h2 : z * (-2 * (n:ℚ) * c * z⁻¹ + 2) = -2*c := by
    rw [mul_add, mul_left_comm, mul_inv_cancel₀ h]
    dsimp [z]; ring
  rw [mul_assoc, h2]; ring

lemma trinomDerivative {n : ℕ} (hn : 2 ≤ n) (c : ℚ) {K : Type} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hd : finrank ℚ K = n)
    (hp : minpoly ℚ pb.gen = X^n + (C (-2 * n * c) * X + C 2)) :
    Algebra.norm ℚ (aeval pb.gen (derivative (minpoly ℚ pb.gen))) =
      (n : ℚ)^n * 2^(n-1) * (1 - 2*c*(((n : ℚ)-1)*c)^(n-1)) := by
  have he : n-1+1 = n := by omega
  have ha : Algebra.norm ℚ pb.gen = (-1 : ℚ)^n * 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, ← pb.finrank, hd, hp]
    simp [coeff_X_pow, ne_of_lt (show 0 < n by omega)]
  have hr := minpoly.aeval ℚ pb.gen
  rw [hp] at hr
  simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, map_neg, map_ofNat, map_natCast] at hr
  have hdv : aeval pb.gen (derivative (minpoly ℚ pb.gen)) * pb.gen =
      algebraMap ℚ K (-2 * (n : ℚ)) * (1 - algebraMap ℚ K (((n : ℚ) - 1) * c) * pb.gen) := by
    rw [hp, derivative_add, derivative_X_pow, derivative_add, derivative_C_mul,
      derivative_X, derivative_C]
    simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, map_neg, map_ofNat, map_natCast,
      map_one, map_sub, mul_one, add_zero]
    rw [add_mul, mul_assoc, ← pow_succ, he]
    linear_combination (n : K) * hr
  apply mul_right_cancel₀ (show Algebra.norm ℚ pb.gen ≠ 0 by rw [ha]; positivity)
  rw [← map_mul, hdv, map_mul, Algebra.norm_algebraMap, hd, shiftedFactor hn c pb hd hp, ha]
  rw [show -2*(n:ℚ) = -1*2*n by ring, mul_pow, mul_pow, show (2:ℚ)^n = 2^(n-1)*2 by rw [← pow_succ, he]]
  ring

-- The choices c = 0 and c = 1 give opposite signs.
lemma trinomIdentity {n : ℕ} (hn : 2 ≤ n) (c : ℤ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (z : ℤ),
       finrank ℚ K = n ∧ z ≠ 0 ∧
       z^2 * discr K =
         (-1 : ℤ)^(n/2) * ((n : ℤ)^n * 2^(n-1) * (1-2*c*(((n : ℤ)-1)*c)^(n-1))) := by
  obtain ⟨K, f, nf, pb, hd, hint, hmin⟩ := trinom hn (-(n : ℤ)*c)
  have hp : minpoly ℚ pb.gen = X^n + (C (-2 * n * (c : ℚ)) * X + C 2) := by
    rw [hmin]; push_cast; ring_nf
  obtain ⟨z, hz, he⟩ := indexSquare pb hint
  rw [Algebra.discr_powerBasis_eq_norm, hd, trinomDerivative hn c pb hd hp] at he
  refine ⟨K, f, nf, z, hd, hz, ?_⟩
  rw [← parity_sign n]
  exact_mod_cast he.symm

lemma signUnit (n : ℕ) :
    (-1 : ℤ)^(n/2) = 1 ∨ (-1 : ℤ)^(n/2) = -1 := by
  rcases Nat.even_or_odd (n/2) with h|h
  · exact .inl (Even.neg_one_pow h)
  · exact .inr (Odd.neg_one_pow h)

lemma pureWitness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
       finrank ℚ K = n ∧ (discr K).sign = (-1 : ℤ)^(n/2) ∧
       (discr K).natAbs ≤ n^n * 2^(n-1) := by
  obtain ⟨K,f,nf,z,hd,hz,he⟩ := trinomIdentity hn 0
  simp only [mul_zero, zero_mul, sub_zero, mul_one] at he
  have hp : 0 < (n : ℤ)^n * 2^(n-1) := by positivity
  refine ⟨K,f,nf,hd,?_,?_⟩
  · rcases signUnit n with h|h <;> rw [h] at he ⊢
    · apply Int.sign_eq_one_of_pos
      exact pos_of_mul_pos_right (by rw [he]; simpa using hp) (sq_nonneg z)
    · apply Int.sign_eq_neg_one_of_neg
      exact neg_of_mul_neg_right (by rw [he]; simpa using hp) (sq_nonneg z)
  · have ha := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_natCast, show (2:ℤ).natAbs = 2 from rfl] at ha
    rw [← ha]
    exact Nat.le_mul_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr hz) _)

lemma rivalWitness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
       finrank ℚ K = n ∧ (discr K).sign = -((-1 : ℤ)^(n/2)) := by
  obtain ⟨K,f,nf,z,hd,hz,he⟩ := trinomIdentity hn 1
  simp only [mul_one] at he
  have h1 : 1 ≤ ((n : ℤ)-1)^(n-1) := one_le_pow₀ (by omega)
  have hp : (n : ℤ)^n * 2^(n-1) * (1 - 2*((n : ℤ)-1)^(n-1)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by omega)
  refine ⟨K,f,nf,hd,?_⟩
  rcases signUnit n with h|h <;> rw [h] at he ⊢
  · apply Int.sign_eq_neg_one_of_neg
    exact neg_of_mul_neg_right (by rw [he]; simpa using hp) (sq_nonneg z)
  · rw [neg_neg]
    apply Int.sign_eq_one_of_pos
    exact pos_of_mul_pos_right (by rw [he]; simpa using hp) (sq_nonneg z)

lemma wrongResidue {K : Type} [Field K] [NumberField K] {n : ℕ}
    (he : finrank ℚ K = n) (hs : (discr K).sign ≠ (-1 : ℤ)^(n/2)) :
    2 ≤ nrRealPlaces K % 4 := by
  rw [sign_discr] at hs
  have h := card_add_two_mul_card_eq_rank K
  by_contra! h'
  rcases Nat.even_or_odd (nrComplexPlaces K) with h₂ | h₂
  · have h₃ : Even (n/2) := Nat.even_iff.mpr (by rw [Nat.even_iff] at h₂; omega)
    rw [h₂.neg_one_pow, h₃.neg_one_pow] at hs
    contradiction
  · have h₃ : Odd (n/2) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at h₂; omega)
    rw [h₂.neg_one_pow, h₃.neg_one_pow] at hs
    contradiction

lemma discLower (K : Type) [Field K] [NumberField K] {n : ℕ} (hd : finrank ℚ K = n) :
    3^(2*nrComplexPlaces K)*n^(2*n) ≤ 4^(2*nrComplexPlaces K)*n.factorial^2*(discr K).natAbs := by
  let k := 2 * nrComplexPlaces K
  have h := abs_discr_ge' K
  rw [hd, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ (by positivity)] at h
  have h' : (4 / Real.pi) ^ k ≤ (4 / (3:ℝ))^k := by
    gcongr
    exact Real.pi_gt_three.le
  have h₂ : (n:ℝ)^(2*n) ≤ ((discr K).natAbs : ℝ) * ((4 / (3:ℝ))^k * (n.factorial:ℝ)^2) :=
    h.trans (by gcongr)
  rw [div_pow] at h₂
  have h₃ : (3:ℝ)^k * (n:ℝ)^(2*n) ≤ 4^k * (n.factorial:ℝ)^2 * (discr K).natAbs := by
    field_simp at h₂
    linarith
  exact_mod_cast h₃

lemma cycloCap {n : ℕ} (hp : (n+1).Prime) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      finrank ℚ K = n ∧ (discr K).natAbs = (n+1)^(n-1) := by
  have : Fact (n+1).Prime := ⟨hp⟩
  have : IsCyclotomicExtension {n+1} ℚ (CyclotomicField (n+1) ℚ) :=
    CyclotomicField.isCyclotomicExtension (n+1) ℚ
  refine ⟨CyclotomicField (n+1) ℚ, inferInstance, inferInstance, ?_, ?_⟩
  · rw [IsCyclotomicExtension.finrank _ (cyclotomic.irreducible_rat (Nat.succ_pos n)),
      Nat.totient_prime hp, Nat.add_sub_cancel]
  · rw [IsCyclotomicExtension.Rat.discr_prime (n+1)]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,
      Int.natAbs_natCast,show n+1-2 = n-1 by omega]

/- In a quadratic extension of a field with a real place, the norm of
the relative different cannot exceed 3 to the base degree at a minimum.
For comparison adjoin a primitive cube root of unity. Its derivative
2x+1 belongs to the different and squares to -3. -/
lemma quadraticDifferent (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (hdeg : finrank F L = 2)
    (x : 𝓞 L) (hgen : Algebra.adjoin F {(x : L)} = ⊤) (hx : x^2+x+1=0) :
    (discr L).natAbs ≤ 3^finrank ℚ F * (discr F).natAbs^2 := by
  have hint : IsIntegral (𝓞 F) x := (RingOfIntegers.isIntegral x).tower_top
  let p : (𝓞 F)[X] := X^2 + X + 1
  have hp : aeval x p = 0 := by simpa [p] using hx
  have hd : 2*x+1 ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have h := aeval_derivative_mem_differentIdeal (𝓞 F) F L x hgen
    have hv : aeval x (derivative p) = 2*x+1 := by simp [p]; norm_num
    rw [← hv]
    obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd hint hp
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  have hsq : (2*x+1)^2 = algebraMap ℤ (𝓞 L) (-3) := by
    norm_num
    linear_combination 4 * hx
  have hdvd := Int.ofNat_dvd_left.mp (Ideal.absNorm_dvd_norm_of_mem hd)
  have hk := congrArg (Algebra.norm ℤ) hsq
  rw [map_pow, Algebra.norm_algebraMap, RingOfIntegers.rank L,
    ← finrank_mul_finrank ℚ F L, hdeg] at hk
  have ht := congrArg Int.natAbs hk
  rw [Int.natAbs_pow, Int.natAbs_pow, pow_mul, show (-3:ℤ).natAbs = 3 from rfl] at ht
  have ht' := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ht.le
  have hn : 0 < (Algebra.norm ℤ (2*x+1)).natAbs := by
    have hp : 0 < (Algebra.norm ℤ (2*x+1)).natAbs^2 := by rw [ht]; positivity
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L), hdeg]
  exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd hn hdvd).trans ht')

lemma quadOverReal (F : Type) [Field F] [NumberField F] {w : InfinitePlace F} (hw : w.IsReal) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      finrank ℚ L = finrank ℚ F * 2 ∧
      (discr L).natAbs ≤ 3^finrank ℚ F * (discr F).natAbs^2 := by
  let p : F[X] := X^2 + X + 1
  have hd : p.natDegree = 2 := by unfold p; compute_degree!
  have hp : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]; decide
    · intro t he
      simp [p, IsRoot] at he
      have h := congrArg (embedding_of_isReal hw) he
      simp only [map_add, map_pow, map_one, map_zero] at h
      nlinarith [sq_nonneg (2 * embedding_of_isReal hw t + 1)]
  have : Fact (Irreducible p) := ⟨hp⟩
  let pb := AdjoinRoot.powerBasis hp.ne_zero
  let : FiniteDimensional F (AdjoinRoot p) := pb.finite
  let : NumberField (AdjoinRoot p) := NumberField.of_module_finite F _
  have hdim : finrank F (AdjoinRoot p) = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim,hd]
  have hroot : pb.gen^2 + pb.gen + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p,pb] using h
  have hi : IsIntegral ℤ pb.gen := by
    refine ⟨X^2+X+1, ?_, ?_⟩
    · monicity!
    · simpa using hroot
  let x : 𝓞 (AdjoinRoot p) := ⟨pb.gen,hi⟩
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, ?_,
    quadraticDifferent F _ hdim x pb.adjoin_gen_eq_top ?_⟩
  · rw [← finrank_mul_finrank ℚ F _, hdim]
  · apply Subtype.ext; exact hroot

lemma towerRestriction (K : Type) [Field K] [NumberField K] (E : IntermediateField ℚ K)
    {w : InfinitePlace K} (hw : w.IsReal)
    (hmin : ∀ (L : Type) [Field L] [NumberField L],
      finrank ℚ L = finrank ℚ K → (discr K).natAbs ≤ (discr L).natAbs) :
    let _ : NumberField E := NumberField.of_tower ℚ K E
    let R := Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 K))
    (discr K).natAbs = R * (discr E).natAbs ^ finrank E K ∧
     (finrank E K = 2 → R ≤ 3^finrank ℚ E) := by
  intro f R
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K)
  refine ⟨h, ?_⟩
  intro he
  obtain ⟨L,fl,nl,hl,hb⟩ := quadOverReal E (hw.comap (algebraMap E K))
  have hle := (hmin L (by rw [hl, ← finrank_mul_finrank ℚ E K, he])).trans hb
  rw [h,he] at hle
  exact Nat.le_of_mul_le_mul_right hle (pow_pos (Int.natAbs_pos.mpr (discr_ne_zero E)) _)

lemma realPlace (K : Type) [Field K] [NumberField K] {n : ℕ} (hk : finrank ℚ K = n)
    (hs : (discr K).sign ≠ (-1:ℤ)^(n/2)) : ∃ w : InfinitePlace K, w.IsReal := by
  classical
  have h : 0 < nrRealPlaces K := lt_of_lt_of_le (by decide : 0 < 2) (manyReal K hk hs)
  unfold nrRealPlaces at h
  rw [Fintype.card_pos_iff] at h
  obtain ⟨⟨w,hw⟩⟩ := h
  exact ⟨w,hw⟩

-- Minkowski boxes for a chosen real place.
open NumberField.mixedEmbedding
open scoped ENNReal

lemma box (K : Type) [Field K] [NumberField K] {b : ℝ≥0}
    (h : NNReal.sqrt ‖discr K‖₊ < b) :
    minkowskiBound K 1 < (convexBodyLTFactor K : ℝ≥0∞) * (b : ℝ≥0∞) := by
  have hpi : (2 : ℝ≥0) ≤ NNReal.pi := by
    change (2 : ℝ) ≤ Real.pi
    exact le_trans (by norm_num) Real.pi_gt_three.le
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul]
  rw [← card_add_two_mul_card_eq_rank K, pow_add, pow_mul]
  have H : (2⁻¹ : ℝ≥0∞) ^ nrComplexPlaces K * (2 ^ 2) ^ nrComplexPlaces K = 2 ^ nrComplexPlaces K := by
    rw [← mul_pow, sq, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have eq : (2⁻¹ : ℝ≥0∞) ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖discr K‖₊) *
      (2 ^ nrRealPlaces K * (2 ^ 2) ^ nrComplexPlaces K) =
      2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖discr K‖₊) := by
    conv_rhs => rw [← H]
    ac_rfl
  rw [eq, convexBodyLTFactor, ← ENNReal.coe_mul, ← ENNReal.coe_ofNat 2,
    ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h (by positivity))
    (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ (by positivity) hpi _) _) _)

lemma sqrtCut (K : Type) [Field K] [NumberField K] :
    NNReal.sqrt ‖discr K‖₊ < (((discr K).natAbs.sqrt+1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.natCast_natAbs, ← not_le]
    intro he
    have hh := pow_le_pow_left₀ (by positivity) he 2
    rw [NNReal.sq_sqrt] at hh
    have hl : (((discr K).natAbs : ℝ≥0)) < ((((discr K).natAbs.sqrt+1 : ℕ) : ℝ≥0))^2 := by
      rw [sq]
      exact_mod_cast Nat.lt_succ_sqrt _
    exact (not_le.mpr hl) hh

lemma pisotGenerator (K : Type) [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ x : 𝓞 K, ℚ⟮(x : K)⟯ = ⊤ ∧
      ‖w.embedding (x : K)‖ < (((discr K).natAbs.sqrt + 1 : ℕ) : ℝ) ∧
      ∀ φ : K →+* ℂ, φ ≠ w.embedding → ‖φ (x : K)‖ < 1 := by
  classical
  let b : ℝ≥0 := ↑((discr K).natAbs.sqrt+1 : ℕ)
  let f := fun v : InfinitePlace K => if v = w then b else (1 : ℝ≥0)
  have hvol : minkowskiBound K 1 < MeasureTheory.volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    have heq : ∏ v : InfinitePlace K, (f v) ^ v.mult = b := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
      have h : ∏ v ∈ Finset.univ.erase w, (f v) ^ v.mult = 1 := by
        apply Finset.prod_eq_one
        intro v hv
        simp [f,(Finset.mem_erase.mp hv).1]
      rw [h,one_mul,hw.mult_eq_one,pow_one,show f w = b by simp [f]]
    rw [heq]
    exact box K (sqrtCut K)
  obtain ⟨x,hx,h⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have hh (v : InfinitePlace K) (hvw : v ≠ w) : v (x : K) < 1 := by
    simpa [f,hvw] using h v
  refine ⟨x, is_primitive_element_of_infinitePlace_lt hx (w := w) (fun {v} => hh v) (.inl hw), ?_, ?_⟩
  · rw [norm_embedding_eq]
    simpa [f,b] using h w
  · intro φ hφ
    apply hh (InfinitePlace.mk φ)
    intro he
    have ha := InfinitePlace.mk_eq_iff.mp ((mk_embedding w).trans he.symm)
    rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw), or_self] at ha
    exact hφ ha.symm

lemma oneOutside {p : ℂ[X]} (hm : p.Monic) (hs : p.Separable)
    (z : ℂ) (hz : z ∈ p.roots)
    (hr : ∀ r ∈ p.roots, r ≠ z → ‖r‖ < 1) :
    p.mahlerMeasure = max 1 ‖z‖ := by
  have hn := nodup_roots hs
  obtain ⟨s,he⟩ := Multiset.exists_cons_of_mem hz
  rw [he, Multiset.nodup_cons] at hn
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hm.leadingCoeff,norm_one,one_mul,he,
    Multiset.map_cons,Multiset.prod_cons]
  have h : s.map (fun r => max 1 ‖r‖) = s.map (fun _ => (1:ℝ)) := by
    apply Multiset.map_congr rfl
    intro r hr'
    exact max_eq_left (hr r (by rw [he]; exact Multiset.mem_cons_of_mem hr')
      (by rintro rfl; exact hn.1 hr')).le
  rw [h, Multiset.prod_map_one, mul_one]

-- For a primitive field, excluding rational integers already forces generation.
lemma shortPrimitive (K : Type) [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) {n : ℕ} (hn : 4 ≤ n) (hd : finrank ℚ K = n)
    (hprim : ∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤) :
    ∃ (a : 𝓞 K) (b : ℝ≥0), b^(2*(n-1)) = ((discr K).natAbs : ℝ≥0) + 1 ∧
      ℚ⟮(a : K)⟯ = ⊤ ∧ w (a : K) < 1 ∧ ∀ v : InfinitePlace K, v (a : K) < (b:ℝ) := by
  classical
  let b : ℝ≥0 := (((discr K).natAbs : ℝ≥0) + 1) ^ ((↑(2*(n-1) : ℕ) : ℝ)⁻¹)
  have hb : b^(2*(n-1)) = ((discr K).natAbs : ℝ≥0) + 1 :=
    NNReal.rpow_inv_natCast_pow _ (by omega)
  have hb' : 1 ≤ (b : ℝ) := by
    rw [← NNReal.coe_one,NNReal.coe_le_coe]
    exact NNReal.one_le_rpow (by simp) (by positivity)
  have he : NNReal.sqrt ‖discr K‖₊ < b^(n-1) := by
    by_contra! h
    have ha := pow_le_pow_left₀ (by positivity) h 2
    rw [NNReal.sq_sqrt, ← pow_mul, mul_comm (n-1), hb, NNReal.natCast_natAbs] at ha
    exact not_le.mpr (lt_add_one _) ha
  let f := fun v : InfinitePlace K => if v = w then (1 : ℝ≥0) else b
  have hvol : minkowskiBound K 1 < MeasureTheory.volume (convexBodyLT K f) := by
    rw [convexBodyLT_volume]
    have heq : ∏ v : InfinitePlace K, (f v) ^ v.mult = b^(n-1) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w), show f w = 1 by simp [f], one_pow, mul_one]
      have hh := Finset.sum_erase_add Finset.univ (fun v : InfinitePlace K => v.mult) (Finset.mem_univ w)
      rw [hw.mult_eq_one, sum_mult_eq, hd] at hh
      have hs : ∑ v ∈ Finset.univ.erase w, v.mult = n - 1 := by omega
      rw [← hs, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun v hv => by simp [f,(Finset.mem_erase.mp hv).1]
    rw [heq]
    exact box K he
  obtain ⟨a,ha,h⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have h₀ : w (a : K) < 1 := by simpa [f] using h w
  refine ⟨a,b,hb,?_,h₀,?_⟩
  · refine (hprim _).resolve_left ?_
    intro hc
    obtain ⟨c,hc'⟩ := IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp hc)
    obtain ⟨φ,hφ⟩ := exists_conjugate_one_le_norm ha
    have hφ' : 1 ≤ InfinitePlace.mk φ (a : K) := hφ
    rw [← hc', show algebraMap ℚ K c = (c:K) from rfl, InfinitePlace.map_ratCast] at h₀ hφ'
    exact h₀.not_ge hφ'
  · intro v
    by_cases hv : v = w
    · exact hv.symm ▸ h₀.trans_le hb'
    · simpa [f,hv] using h v

lemma integralModel (K : Type) [Field K] [NumberField K] {n : ℕ} (hdeg : finrank ℚ K = n)
    (a : 𝓞 K) (hgen : ℚ⟮(a:K)⟯ = ⊤) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree = n ∧
      Irreducible (p.map (algebraMap ℤ ℚ)) ∧
      minpoly ℚ (a:K) = p.map (algebraMap ℤ ℚ) ∧
      (∀ r : ℂ, r ∈ (p.map (algebraMap ℤ ℂ)).roots ↔ ∃ φ : K →+* ℂ, φ (a:K) = r) := by
  let x := (a : K)
  have hi : IsIntegral ℤ x := a.property
  have hq : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  let p := minpoly ℤ x
  have hm : p.Monic := minpoly.monic hi
  have hmin : minpoly ℚ x = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  have hd : p.natDegree = n := by
    rw [← hm.natDegree_map (algebraMap ℤ ℚ), ← hmin, ← IntermediateField.adjoin.finrank hq,
      show ℚ⟮x⟯ = ⊤ from hgen, IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hdeg]
  let q := p.map (algebraMap ℤ ℂ)
  have eq : (minpoly ℚ x).map (algebraMap ℚ ℂ) = q := by
    rw [hmin, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hroots (r : ℂ) : r ∈ q.roots ↔ ∃ φ : K →+* ℂ, φ x = r := by
    rw [← eq, ← aroots_def, mem_aroots, ← mem_rootSet, ← Embeddings.range_eval_eq_rootSet_minpoly]
    rfl
  exact ⟨p,hm,hd,hmin ▸ minpoly.irreducible hq,hmin,hroots⟩

-- The exceptional root bounds the Mahler measure and hence every coefficient.
lemma coefficientBound (K : Type) [Field K] [NumberField K] {n : ℕ}
    (hdeg : finrank ℚ K = n) {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ (p : ℤ[X]) (x : K), p.Monic ∧ p.natDegree = n ∧
      Irreducible (p.map (algebraMap ℤ ℚ)) ∧
      minpoly ℚ x = p.map (algebraMap ℤ ℚ) ∧
      (∀ i : ℕ, (p.coeff i).natAbs ≤ n.choose i * ((discr K).natAbs.sqrt + 1)) ∧
      (∃ z ∈ (p.map (algebraMap ℤ ℂ)).roots, ∀ r ∈ (p.map (algebraMap ℤ ℂ)).roots, r ≠ z → ‖r‖ < 1) := by
  classical
  obtain ⟨a,hgen,hz,hsmall⟩ := pisotGenerator K hw
  obtain ⟨p,hm,hd,hp,hmin,hroots⟩ := integralModel K hdeg a hgen
  let x := (a:K)
  let q := p.map (algebraMap ℤ ℂ)
  have eq : (minpoly ℚ x).map (algebraMap ℚ ℂ) = q := by
    rw [show minpoly ℚ x = _ from hmin, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let z := w.embedding x
  have hz' : z ∈ q.roots := (hroots z).mpr ⟨_,rfl⟩
  have hother (r : ℂ) (hr : r ∈ q.roots) (hne : r ≠ z) : ‖r‖ < 1 := by
    obtain ⟨φ,rfl⟩ := (hroots _).mp hr
    exact hsmall φ (fun h => hne (by rw [h]))
  refine ⟨p, x, hm, hd, hp, hmin, ?_, z, hz', hother⟩
  intro i
  have hs : q.Separable := by rw [← eq]; exact (minpoly.irreducible (IsIntegral.of_finite ℚ x)).separable.map
  have hm' : q.Monic := hm.map _
  have hmz := oneOutside hm' hs z hz' hother
  have hb : q.mahlerMeasure ≤ (((discr K).natAbs.sqrt + 1 : ℕ) : ℝ) := by
    rw [hmz]
    exact max_le (by norm_num) hz.le
  have hle := (norm_coeff_le_choose_mul_mahlerMeasure i q).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  dsimp only [q] at hle
  rw [hm.natDegree_map, hd, coeff_map, show algebraMap ℤ ℂ (p.coeff i) = (p.coeff i : ℂ) from rfl,
    Complex.norm_intCast] at hle
  have hs' : |p.coeff i| ≤ (↑(n.choose i * ((discr K).natAbs.sqrt + 1)) : ℤ) := by exact_mod_cast hle
  rw [abs_le] at hs'
  omega

lemma primitiveCoeff (K : Type) [Field K] [NumberField K] {w : InfinitePlace K}
    (hw : w.IsReal) {n : ℕ} (hn : 4 ≤ n) (hd : finrank ℚ K = n)
    (hprim : ∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤) :
    ∃ (p : ℤ[X]) (x : K), p.Monic ∧ p.natDegree = n ∧
      Irreducible (p.map (algebraMap ℤ ℚ)) ∧
      minpoly ℚ x = p.map (algebraMap ℤ ℚ) ∧
      (∀ i : ℕ, (p.coeff i).natAbs ^ (2*(n-1)) ≤
        ((discr K).natAbs+1)^(n-i) * (n.choose i)^(2*(n-1))) ∧
      (∀ r ∈ (p.map (algebraMap ℤ ℂ)).roots, ‖r‖^(2*(n-1)) < ((discr K).natAbs : ℝ)+1) ∧
      (∃ z ∈ (p.map (algebraMap ℤ ℂ)).roots, z.im = 0 ∧ ‖z‖ < 1) := by
  obtain ⟨a,b,hb,hgen,hw₀,h⟩ := shortPrimitive K hw hn hd hprim
  obtain ⟨p,hm,hdp,hp,hmin,hroots⟩ := integralModel K hd a hgen
  have hr (r : ℂ) (hrr : r ∈ (p.map (algebraMap ℤ ℂ)).roots) : ‖r‖ < (b:ℝ) := by
    obtain ⟨φ,rfl⟩ := (hroots _).mp hrr
    exact h (InfinitePlace.mk φ)
  have hb' : (b:ℝ)^(2*(n-1)) = ((discr K).natAbs : ℝ) + 1 := by exact_mod_cast hb
  refine ⟨p,a,hm,hdp,hp,hmin,?_,?_,w.embedding (a:K),(hroots _).mpr ⟨_,rfl⟩,?_,?_⟩
  · intro i
    have hc := coeff_le_of_roots_le i hm (IsAlgClosed.splits _) (fun z hz => (hr z hz).le)
    rw [hdp, coeff_map, show algebraMap ℤ ℂ (p.coeff i) = (p.coeff i:ℂ) from rfl,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hc
    have hk := pow_le_pow_left₀ (by positivity) hc (2*(n-1))
    rw [mul_pow, ← pow_mul, mul_comm (n-i), pow_mul (b:ℝ), hb'] at hk
    exact_mod_cast hk
  · intro r hrr
    rw [← hb']
    exact pow_lt_pow_left₀ (hr r hrr) (norm_nonneg _) (by omega)
  · apply Complex.conj_eq_iff_im.mp
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)) (a:K)
  · rwa [norm_embedding_eq]

-- Transport the field back to a polynomial model, including its full ring discriminant.
lemma modelField (K : Type) [Field K] [NumberField K] {n : ℕ}
    (hdeg : finrank ℚ K = n) (p : ℤ[X]) (x : K)
    (hm : p.Monic) (hd : p.natDegree = n) (hi : Irreducible (p.map (algebraMap ℤ ℚ)))
    (he : minpoly ℚ x = p.map (algebraMap ℤ ℚ)) :
    let g := p.map (algebraMap ℤ ℚ)
    let _ : Fact (Irreducible g) := ⟨hi⟩
    let _ : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let _ : NumberField (AdjoinRoot g) := NumberField.of_module_finite ℚ _
    finrank ℚ (AdjoinRoot g) = n ∧ discr (AdjoinRoot g) = discr K ∧ Nonempty (AdjoinRoot g ≃ₐ[ℚ] K) := by
  intro g ig fg ng
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hd' : finrank ℚ (AdjoinRoot g) = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hm.natDegree_map, hd]
  have hp : minpoly ℚ pb.gen = g := by
    have hh := AdjoinRoot.minpoly_root hi.ne_zero
    rw [(hm.map _).leadingCoeff, inv_one, map_one, mul_one] at hh
    exact hh
  have hx : aeval x (minpoly ℚ pb.gen) = 0 := by
    rw [hp]
    exact (congrArg (aeval x) he.symm).trans (minpoly.aeval ℚ x)
  let u : AdjoinRoot g →ₐ[ℚ] K := pb.lift x hx
  have hu : Function.Surjective u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := u.toLinearMap) (hd'.trans hdeg.symm)).mp u.injective
  let e := AlgEquiv.ofBijective u ⟨u.injective,hu⟩
  exact ⟨hd', discr_eq_discr_of_algEquiv _ e, ⟨e⟩⟩

lemma primOfEquiv {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (e : L ≃ₐ[ℚ] K) (hprim : ∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤)
    (E : IntermediateField ℚ L) : E = ⊥ ∨ E = ⊤ := by
  rcases hprim (E.map e.toAlgHom) with h|h
  · left; apply IntermediateField.map_injective e.toAlgHom; rw [h, IntermediateField.map_bot]
  · right
    rw [← IntermediateField.comap_map e.toAlgHom E,h]
    exact top_unique (fun x _ => show e x ∈ (⊤ : IntermediateField ℚ K) from trivial)

lemma towerData (K : Type) [Field K] [NumberField K]
    (h : ¬ ∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤) :
    ∃ E : IntermediateField ℚ K, IsCoatom E ∧ 2 ≤ finrank ℚ E ∧ 2 ≤ finrank E K := by
  classical
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K (Field.exists_primitive_element ℚ K)
  push Not at h
  obtain ⟨S,hs,hs'⟩ := h
  obtain ⟨E,hE,hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom S).resolve_left hs'
  have hm : finrank ℚ E ≠ 1 := fun h₁ => hs (bot_unique
    (hle.trans_eq (IntermediateField.finrank_eq_one_iff.mp h₁)))
  have he : finrank E K ≠ 1 := fun h₁ => hE.1 (IntermediateField.finrank_eq_one_iff_eq_top.mp h₁)
  have ha : 0 < finrank ℚ E := finrank_pos
  have hb : 0 < finrank E K := finrank_pos
  exact ⟨E,hE, by omega, by omega⟩

lemma highSign (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 4 ≤ n)
    (K : Type) [Field K] [NumberField K] (hk : finrank ℚ K = n)
    (hmin : ∀ (L : Type) [Field L] [NumberField L],
      finrank ℚ L = n → (discr K).natAbs ≤ (discr L).natAbs) :
    (discr K).sign = (-1:ℤ)^(n/2) := by
  classical
  by_contra hs
  have hb : (discr K).natAbs ≤ n^n * 2^(n-1) := by
    obtain ⟨L,fl,nl,hd,_,h⟩ := pureWitness (show 2 ≤ n by omega)
    exact (hmin L hd).trans h
  have hcp (hp : (n+1).Prime) : (discr K).natAbs ≤ (n+1)^(n-1) := by
    obtain ⟨L,fl,nl,hd,h⟩ := cycloCap hp
    exact (hmin L hd).trans_eq h
  obtain ⟨w,hw⟩ := realPlace K hk hs
  by_cases hprim : ∀ E : IntermediateField ℚ K, E = ⊥ ∨ E = ⊤
  · obtain ⟨p,x,hm,hd,hi,he,hc,hr,hr'⟩ := primitiveCoeff K hw hn hk hprim
    let P := p.map (algebraMap ℤ ℚ)
    let M := AdjoinRoot P
    let ig : Fact (Irreducible P) := ⟨hi⟩
    let fg : FiniteDimensional ℚ M := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let ng : NumberField M := NumberField.of_module_finite ℚ M
    obtain ⟨hdm,heq,⟨e⟩⟩ := modelField K hk p x hm hd hi he
    have hres := h₁ n hn p hm hd hi
    dsimp only at hres
    have hmS : (discr M).sign ≠ (-1:ℤ)^(n/2) := by rw [heq]; exact hs
    have hprim' := primOfEquiv e hprim
    have hsub := hres (wrongResidue hdm hmS) (by rw [heq]; exact hb)
      (by rw [heq]; exact hcp) (discLower M hdm) (by rw [heq]; exact hc)
      (by rw [heq]; exact hr) hr' hprim'
    obtain ⟨L,fl,nl,hl,hlt⟩ := hsub
    rw [heq] at hlt
    exact hlt.not_ge (hmin L hl)
  · obtain ⟨p,x,hm,hd,hi,he,hc,hr⟩ := coefficientBound K hk hw
    let P := p.map (algebraMap ℤ ℚ)
    let M := AdjoinRoot P
    let ig : Fact (Irreducible P) := ⟨hi⟩
    let fg : FiniteDimensional ℚ M := (AdjoinRoot.powerBasis hi.ne_zero).finite
    let ng : NumberField M := NumberField.of_module_finite ℚ M
    obtain ⟨hdm,heq,⟨e⟩⟩ := modelField K hk p x hm hd hi he
    obtain ⟨E,hE,hm₂,he₂⟩ := towerData M (fun ht => hprim (primOfEquiv e.symm ht))
    have hmS : (discr M).sign ≠ (-1:ℤ)^(n/2) := by rw [heq]; exact hs
    obtain ⟨w',hw'⟩ := realPlace M hdm hmS
    obtain ⟨hR,hquad⟩ := towerRestriction M E hw' (by
      intro L fl nl hL
      rw [heq]
      exact hmin L (hL.trans hdm))
    have hres := h₂ n hn p hm hd hi
    dsimp only at hres
    have hsub := hres (wrongResidue hdm hmS) (by rw [heq]; exact hb)
      (by rw [heq]; exact hcp) (discLower M hdm) (by rw [heq]; exact hc)
      hr E hE hm₂ he₂ ((finrank_mul_finrank ℚ E M).trans hdm) hR hquad
    obtain ⟨L,fl,nl,hl,hlt⟩ := hsub
    rw [heq] at hlt
    exact hlt.not_ge (hmin L hl)

/- Cubic lower bound. In a totally real field the trace of the square of
a nonzero integer other than a sign exceeds the degree. Apply the strict
exponential tangent inequality to the squared real conjugates. -/
lemma trLarge {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (x : 𝓞 K) (h0 : x ≠ 0) (h1 : x*x ≠ 1) :
    (finrank ℚ K : ℤ) < Algebra.trace ℤ (𝓞 K) (x*x) := by
  classical
  let v := fun σ : K →ₐ[ℚ] ℂ => (σ (x : K)).re ^ 2
  have hx : (x : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp h0
  have hv (σ : K →ₐ[ℚ] ℂ) : (v σ : ℂ) = σ ((x*x : 𝓞 K) : K) := by
    have hi : (σ (x : K)).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
        (IsTotallyReal.complexEmbedding_isReal σ.toRingHom)) (x : K)
    have hh : ((σ (x : K)).re : ℂ) = σ (x : K) := by
      apply Complex.ext <;> simp [hi]
    dsimp only [v]
    rw [Complex.ofReal_pow, hh, pow_two]
    exact (map_mul σ (x : K) (x : K)).symm
  have htr : ∑ σ, v σ = (Algebra.trace ℤ (𝓞 K) (x*x) : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hv]
    rw [← trace_eq_sum_embeddings, ← Algebra.coe_trace_int]
    simp
  have hnorm : ∏ σ, v σ = ((Algebra.norm ℤ x : ℝ))^2 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hv]
    rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_mul]
    simp [sq]
  have hpos (σ : K →ₐ[ℚ] ℂ) : 0 < v σ := by
    refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm ?_)
    intro h
    have ha := hv σ
    rw [h, Complex.ofReal_zero] at ha
    exact mul_ne_zero hx hx (σ.injective (by rw [map_zero]; exact ha.symm))
  have hne (σ : K →ₐ[ℚ] ℂ) : v σ - 1 ≠ 0 := by
    intro h
    have ha := hv σ
    rw [sub_eq_zero.mp h, Complex.ofReal_one] at ha
    apply h1
    apply Subtype.ext
    exact σ.injective (ha.symm.trans (map_one σ).symm)
  have : Nonempty (K →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp (by rw [AlgHom.card]; exact finrank_pos)
  have hil := Finset.prod_lt_prod_of_nonempty (s := Finset.univ)
    (fun σ _ => hpos σ) (g := fun σ => Real.exp (v σ - 1))
    (fun σ _ => by simpa using Real.add_one_lt_exp (hne σ)) Finset.univ_nonempty
  rw [hnorm, ← Real.exp_sum, Finset.sum_sub_distrib, htr, Finset.sum_const, Finset.card_univ,
    AlgHom.card, nsmul_eq_mul, mul_one] at hil
  have hN : Algebra.norm ℤ x ≠ 0 := mt Algebra.norm_eq_zero_iff.mp h0
  have hsq : (1:ℝ) ≤ (Algebra.norm ℤ x : ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (Algebra.norm ℤ x)^2 by
      have := sq_pos_of_ne_zero hN; omega)
  have := Real.one_lt_exp_iff.mp (hsq.trans_lt hil)
  exact_mod_cast (sub_pos.mp this)

-- The vector 1 is primitive in the ring of integers.
lemma basisOne {K : Type} [Field K] [NumberField K] (hd : finrank ℚ K = 3) :
    ∃ x y : 𝓞 K, Algebra.discr ℤ ![1,x,y] = discr K := by
  classical
  let S := Submodule.span ℤ ({1} : Set (𝓞 K))
  let v : S := ⟨1, Submodule.mem_span_singleton_self _⟩
  have : Nontrivial S := ⟨⟨v, 0, by intro h; exact one_ne_zero (congrArg Subtype.val h : (1:𝓞 K) = 0)⟩⟩
  let b₀ := finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hd)
  obtain ⟨m, b⟩ := Submodule.smithNormalForm b₀ S
  have hm : m = 1 := by
    have hle : finrank ℤ S ≤ 1 := by
      simpa using (finrank_span_le_card (R := ℤ) ({1} : Set (𝓞 K)))
    have hpos : 0 < finrank ℤ S := finrank_pos
    rw [finrank_eq_card_basis b.bN, Fintype.card_fin] at hle hpos
    omega
  subst m
  let e := Equiv.swap (b.f 0) (0 : Fin 3)
  let B := b.bM.reindex e
  have eq : ∃ c : ℤ, c • B 0 = (1 : 𝓞 K) := by
    have h := b.bN.sum_repr v
    rw [Fin.sum_univ_one] at h
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_smul_of_tower, b.snf, smul_smul] at h'
    refine ⟨b.bN.repr v 0 * b.a 0, ?_⟩
    simpa [B, e, v] using h'
  obtain ⟨c,hc⟩ := eq
  rw [zsmul_eq_mul] at hc
  have hu : IsUnit c := by
    have h := congrArg (Algebra.norm ℤ) hc
    rw [map_mul, map_one, show (c : 𝓞 K) = algebraMap ℤ (𝓞 K) c from rfl, Algebra.norm_algebraMap,
      RingOfIntegers.rank K, hd] at h
    apply IsUnit.of_mul_eq_one (c^2 * Algebra.norm ℤ (B 0))
    convert h using 1; ring
  refine ⟨B 1,B 2, ?_⟩
  rw [← discr_eq_discr K B]
  have hvec : (B : Fin 3 → 𝓞 K) = ![B 0,B 1,B 2] := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  rcases Int.isUnit_iff.mp hu with h|h
  · simp [h] at hc
    rw [hc]; rfl
  · simp [h] at hc
    rw [show B 0 = -1 by exact neg_eq_iff_eq_neg.mp hc]
    simp [Algebra.discr, Matrix.det_fin_three, Algebra.traceMatrix_apply, Algebra.traceForm_apply]

open Algebra (trace)

lemma trOne {K : Type} [Field K] [NumberField K] (hd : finrank ℚ K = 3) :
    trace ℤ (𝓞 K) 1 = 3 := by
  simpa [RingOfIntegers.rank K, hd] using Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) 1

lemma centered {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (hd : finrank ℚ K = 3) (x : 𝓞 K)
    (hx : ∀ m : ℤ, x ≠ (m : 𝓞 K)) :
    11 ≤ 3 * trace ℤ (𝓞 K) (x*x) - (trace ℤ (𝓞 K) x)^2 := by
  let T := trace ℤ (𝓞 K)
  let a := (T x + 1) / 3
  let u := x - (a : 𝓞 K)
  have h (m : ℤ) : u ≠ (m : 𝓞 K) := by
    intro he
    apply hx (m+a)
    rw [Int.cast_add, ← he]
    exact (sub_add_cancel x (a : 𝓞 K)).symm
  have hsq : u*u ≠ 1 := by
    rw [← sq, Ne, sq_eq_one_iff]
    simpa using (show ¬(u = (↑(1:ℤ) : 𝓞 K) ∨ u = (↑(-1:ℤ) : 𝓞 K)) from not_or.mpr ⟨h 1,h (-1)⟩)
  have htr := trLarge u (by simpa using h 0) hsq
  rw [hd] at htr
  have h₁ : T 1 = 3 := trOne hd
  have h₂ : T u = T x - a*3 := by
    dsimp only [u]
    rw [map_sub, ← Int.smul_one_eq_cast, map_zsmul, h₁, zsmul_eq_mul, Int.cast_id]
  have h₃ : T (u*u) = T (x*x) - a*T x - a*T x + a*(a*3) := by
    have hu' : u*u = x*x - a • x - a • x + a • (a • (1 : 𝓞 K)) := by
      simp only [u, zsmul_eq_mul]; ring
    rw [hu', map_add, map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, h₁]
    simp only [zsmul_eq_mul, Int.cast_id]
  have hv : T u = -1 ∨ T u = 0 ∨ T u = 1 := by dsimp [a] at h₂; omega
  have he : 3 * T (x*x) - T x^2 = 3*T (u*u) - T u^2 := by rw [h₂, h₃]; ring
  rw [he]
  change ((3 : ℕ) : ℤ) < T (u*u) at htr
  rcases hv with hu|hu|hu <;> rw [hu] <;> norm_num <;> omega

lemma detTrace {K : Type} [Field K] [NumberField K]
    (hd : finrank ℚ K = 3) (x y : 𝓞 K) :
    3 * Algebra.discr ℤ ![1,x,y] =
      (3 * trace ℤ (𝓞 K) (x*x) - (trace ℤ (𝓞 K) x)^2) *
      (3 * trace ℤ (𝓞 K) (y*y) - (trace ℤ (𝓞 K) y)^2) -
      (3 * trace ℤ (𝓞 K) (x*y) - trace ℤ (𝓞 K) x * trace ℤ (𝓞 K) y)^2 := by
  simp [Algebra.discr, Matrix.det_fin_three, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    trOne hd, mul_comm y x]
  ring

-- Binary form reduction by minimizing the sum of the two diagonal entries.
lemma reducePair {A : Type} [AddCommGroup A] (q : A → ℤ) (r : A → A → ℤ)
    (hl : ∀ x, q x = 0 ∨ 11 ≤ q x)
    (hs : ∀ x y, r x y = r y x)
    (hp : ∀ x y, q (y+x) = q y + q x + 2*r x y)
    (hm : ∀ x y, q (y-x) = q y + q x - 2*r x y)
    (h₁ : ∀ x y, r x (y+x) = r x y + q x)
    (h₂ : ∀ x y, r x (y-x) = r x y - q x)
    (d : ℤ) (hd : 0 < d) (ex : ∃ x y, q x*q y - (r x y)^2 = d) : 90 < d := by
  classical
  let P := fun m : ℕ => ∃ x y, q x*q y - (r x y)^2 = d ∧ (q x + q y).toNat = m
  have hex : ∃ m, P m := by obtain ⟨x,y,h⟩ := ex; exact ⟨_,x,y,h,rfl⟩
  have hx : ∃ x y, q x*q y - (r x y)^2 = d ∧ (q x + q y).toNat = Nat.find hex ∧ q x ≤ q y := by
    obtain ⟨x,y,h,h'⟩ := Nat.find_spec hex
    rcases le_total (q x) (q y) with e|e
    · exact ⟨x,y,h,h',e⟩
    · exact ⟨y,x,by rw [hs y x, mul_comm, h],by rw [add_comm,h'],e⟩
  obtain ⟨x,y,h,h',e⟩ := hx
  have hmin (z : A) (hz : q x*q z - (r x z)^2 = d) : q y ≤ q z := by
    have hh : Nat.find hex ≤ (q x + q z).toNat := Nat.find_min' hex ⟨x,z,hz,rfl⟩
    have := hl x
    have := hl z
    omega
  have lo := hmin (y+x) (by rw [hp, h₁]; linear_combination h)
  have hi := hmin (y-x) (by rw [hm, h₂]; linear_combination h)
  rw [hp] at lo
  rw [hm] at hi
  have hb : 11 ≤ q x := (hl x).resolve_left (by
    intro hn; rw [hn, zero_mul] at h; nlinarith [sq_nonneg (r x y)])
  nlinarith [mul_nonneg (show 0 ≤ q x - 2*r x y by omega)
    (show 0 ≤ q x + 2*r x y by omega)]

lemma posCubic (K : Type) [Field K] [NumberField K] (hd : finrank ℚ K = 3)
    (hpos : 0 < discr K) : 23 < discr K := by
  have hR := manyReal K hd (by rw [Int.sign_eq_one_of_pos hpos]; norm_num)
  have hh := card_add_two_mul_card_eq_rank K
  have : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp (by omega)
  let T := trace ℤ (𝓞 K)
  let q := fun x : 𝓞 K => 3*T (x*x) - T x^2
  let r := fun x y : 𝓞 K => 3*T (x*y) - T x*T y
  have hl (x : 𝓞 K) : q x = 0 ∨ 11 ≤ q x := by
    by_cases ex : ∃ m : ℤ, x = m
    · obtain ⟨m,rfl⟩ := ex
      left
      have h (a : ℤ) : T a = a*3 := by
        rw [← Int.smul_one_eq_cast, map_zsmul, show T 1 = 3 from trOne hd, zsmul_eq_mul, Int.cast_id]
      dsimp only [q]
      rw [← Int.cast_mul, h, h]; ring
    · exact .inr (centered hd x (not_exists.mp ex))
  suffices 90 < 3*discr K by omega
  refine reducePair q r hl ?_ ?_ ?_ ?_ ?_ _ (by omega) ?_
  · intro x y; dsimp [r]; rw [mul_comm x y, mul_comm (T x) (T y)]
  · intro x y; simp only [q,r,add_mul,mul_add,mul_comm y x,map_add]; ring
  · intro x y; simp only [q,r,sub_mul,mul_sub,mul_comm y x,map_sub]; ring
  · intro x y; simp only [q,r,mul_add,map_add]; ring
  · intro x y; simp only [q,r,mul_sub,map_sub]; ring
  · obtain ⟨x,y,h⟩ := basisOne hd
    exact ⟨x,y,(detTrace hd x y).symm.trans (by rw [h])⟩

-- A negative cubic competitor from the polynomial X^3 - X - 1.
lemma negCubic :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      finrank ℚ K = 3 ∧ discr K < 0 ∧ (discr K).natAbs ≤ 23 := by
  let f : ℤ[X] := X^3 + (C (-1) * X + C (-1))
  have hdeg : (C (-1 : ℤ) * X + C (-1)).degree < ((3:ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hm : f.Monic := monic_X_pow_add hdeg
  have hf : f.natDegree = 3 := by
    apply natDegree_eq_of_degree_eq_some
    unfold f
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  have hp : Irreducible f := by
    apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hm.natDegree_map,hf]; decide
    · intro x
      have hh : ∀ y : ZMod 2, y^3 + (-1*y + -1) ≠ 0 := by decide
      simpa [f, IsRoot] using hh x
  obtain ⟨K,F,NF,pb,hd,hi,he⟩ := rootData hm hp
  rw [hf] at hd
  have hmin : minpoly ℚ pb.gen = X^3 + (C (-1) * X + C (-1)) := by rw [he]; simp [f]
  have hN : Algebra.norm ℚ pb.gen = 1 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, ← pb.finrank, hd, hmin]
    norm_num [coeff_X_pow]
  have ha := minpoly.aeval ℚ pb.gen
  rw [hmin] at ha
  simp at ha
  have hdv : aeval pb.gen (derivative (minpoly ℚ pb.gen)) * pb.gen =
      algebraMap ℚ K (-2) * (algebraMap ℚ K (-3/2) - pb.gen) := by
    rw [hmin, derivative_add, derivative_X_pow, derivative_add, derivative_C_mul,
      derivative_X, derivative_C]
    norm_num
    linear_combination 3 * ha
  obtain ⟨z,hz,hz'⟩ := indexSquare pb hi
  rw [Algebra.discr_powerBasis_eq_norm, hd] at hz'
  have h : Algebra.norm ℚ (aeval pb.gen (derivative (minpoly ℚ pb.gen))) = 23 := by
    calc
      _ = Algebra.norm ℚ (aeval pb.gen (derivative (minpoly ℚ pb.gen)) * pb.gen) := by
        rw [map_mul,hN,mul_one]
      _ = _ := by
        rw [hdv, map_mul, Algebra.norm_algebraMap, hd, normShift, hmin]
        norm_num
  rw [h] at hz'
  norm_num at hz'
  have he' : z^2 * discr K = -23 := by exact_mod_cast hz'.symm
  refine ⟨K,F,NF,hd, neg_of_mul_neg_right (by rw [he']; norm_num) (sq_nonneg z), ?_⟩
  have hm' := congrArg Int.natAbs he'
  rw [Int.natAbs_mul] at hm'
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero 2 hz))).trans_eq hm'

lemma lowSign {n : ℕ} (hn : 2 ≤ n) (hs : n < 4) (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K = n)
    (hmin : ∀ (L : Type) [Field L] [NumberField L],
      finrank ℚ L = n → (discr K).natAbs ≤ (discr L).natAbs) :
    (discr K).sign = (-1:ℤ)^(n/2) := by
  have hp : discr K < 0 := by
    by_contra! h
    have hpos := lt_of_le_of_ne h (discr_ne_zero K).symm
    interval_cases n
    · obtain ⟨L,f,nf,hr,hl⟩ := negativeQuad
      have h₁ := hmin L hr
      rw [hl, show (-3 : ℤ).natAbs = 3 from rfl] at h₁
      have h₂ := positiveQuad K hd hpos
      omega
    · obtain ⟨L,f,nf,hr,_,hl⟩ := negCubic
      have h₁ := (hmin L hr).trans hl
      have h₂ := posCubic K hd hpos
      omega
  rw [Int.sign_eq_neg_one_of_neg hp, show n/2 = 1 by omega, pow_one]

-- The opposite sign is populated. A failure of strict comparison gives a global minimizer.
lemma compare (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2 ≤ n) :
    let S := fun z : ℤ => ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      finrank ℚ K = n ∧ discr K = z
    let f := fun s : ℤ => sInf {d : ℕ | 0 < d ∧ S (s * (d:ℤ))}
    ((n%4 = 0 ∨ n%4 = 1) → f 1 < f (-1)) ∧
    ((n%4 = 2 ∨ n%4 = 3) → f (-1) < f 1) := by
  classical
  intro S f
  let t := (-1 : ℤ)^(n/2)
  let T := fun s : ℤ => {d : ℕ | 0 < d ∧ S (s * (d:ℤ))}
  have hmem (K : Type) [F : Field K] [NF : NumberField K] (h : finrank ℚ K = n) :
      (discr K).natAbs ∈ T (discr K).sign :=
    ⟨Int.natAbs_pos.mpr (discr_ne_zero K),K,F,NF,h,(Int.sign_mul_natAbs _).symm⟩
  have hne : (T (-t)).Nonempty := by
    obtain ⟨L,fL,nL,hd,he⟩ := rivalWitness hn
    have h := hmem L hd
    rw [he] at h
    exact ⟨_,h⟩
  have hlt : f t < f (-t) := by
    by_contra! hle
    obtain ⟨hpos,K,fK,nK,hd,hdisc⟩ := (show f (-t) ∈ T (-t) from Nat.sInf_mem hne)
    have ht : t = 1 ∨ t = -1 := signUnit n
    have habs : (discr K).natAbs = f (-t) := by
      rw [hdisc,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
      rcases ht with h|h <;> rw [h] <;> simp
    have hmin (L : Type) [Field L] [NumberField L] (hl : finrank ℚ L = n) :
        (discr K).natAbs ≤ (discr L).natAbs := by
      have hz : (discr L).sign = t ∨ (discr L).sign = -t := by
        rcases lt_or_gt_of_ne (discr_ne_zero L) with h|h
        · rw [Int.sign_eq_neg_one_of_neg h]; omega
        · rw [Int.sign_eq_one_of_pos h]; omega
      have h : f (discr L).sign ≤ (discr L).natAbs := Nat.sInf_le (hmem L hl)
      rw [habs]
      rcases hz with h'|h' <;> rw [h'] at h
      · exact hle.trans h
      · exact h
    have ht' : (discr K).sign = t := by
      rcases lt_or_ge n 4 with h|h
      · exact lowSign hn h K hd hmin
      · exact highSign h₁ h₂ h K hd hmin
    rw [hdisc] at ht'
    rcases ht with h|h
    · rw [h] at hpos
      rw [h, Int.sign_eq_neg_one_of_neg (by omega : -(1:ℤ) * (f (-1) : ℤ) < 0)] at ht'
      omega
    · rw [h, neg_neg] at hpos
      rw [h, neg_neg, Int.sign_eq_one_of_pos (by omega : (1:ℤ) * (f 1 : ℤ) > 0)] at ht'
      omega
  constructor
  · intro h
    have ht : t = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    rwa [ht] at hlt
  · intro h
    have ht : t = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rwa [ht,neg_neg] at hlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343690.main := by
  intro h₁ h₂ n hn
  have h := compare h₁ h₂ n hn
  simpa only [OMA.S_oeis_a343690.a, OMA.S_oeis_a343690.b, OMA.S_oeis_a343690.discrSet,
    Set.mem_ofPred_eq, one_mul, neg_one_mul] using h

end OMA.R_oeis_a343690_R1
