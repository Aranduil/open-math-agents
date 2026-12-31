import FormalConjectures.GreensOpenProblems.«59»
import Mathlib

/-!
# Balog 的光滑数分拆定理

先用平方差与小素因子归纳，把问题化为最小素因子超过界且至多含三个素因子的 N。
取 4/(9√e) < a，在略大于 N^(4/9) 的尺度上，Mertens 估计给出超过一半的
N^a-光滑数。在其中选一段短区间，比较方程 N = ℓmn + uw 对 m 和 n 的对称计数。

取 q = ℓm，给满足 uw ≡ N (mod q) 的 w 加上只支撑于光滑数的除数权。
用 Fejér 核估计各同余类的加权计数偏差。零频由等差数列计数控制，非零频由
加法互反律、分部求和及平方自由模数上的 Kloosterman 和界控制。
`Sizes.conclude` 汇合这些有限估计，`core` 选择参数并取极限。
-/

section
/- Charlie Dorsey (Raccoon Labs), Weil Bounds Toolkit, Apache-2.0.
https://github.com/charliedorsey/weil-bounds-toolkit/tree/7adcd23667b063ae54cc0e8707c89ce259e8fd31
Adapted for Lean 4.33.1 and consolidated into one file. -/

-- rml.stepanov.algebra
section
/-
# Hasse derivatives and multiplicities

Proves the Hasse-derivative root criterion, multiplicity bounds, and degree control
for auxiliary-polynomial derivatives. Reference: Harcos (2015), §4, equations
(14)–(15) and Lemmas 8–10; Stepanov (1972).
-/

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Polynomial

/-- A point has multiplicity at least `l` exactly when its first `l` Hasse
derivatives vanish.  This is Stepanov's Hasse-derivative criterion. -/
theorem hasseRootMultiplicityCriterion {F : Type*} [Field F]
    (h : F[X]) (x : F) (l : ℕ) :
    (X - C x) ^ l ∣ h ↔
      ∀ k < l, (hasseDeriv k h).eval x = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro hd k hk
    have := hd k hk
    simpa only [← taylor_apply, taylor_coeff] using this
  · intro hd k hk
    simpa only [← taylor_apply, taylor_coeff] using hd k hk

/-- If every point in `S` is a root of multiplicity at least `l` of a
nonzero polynomial, then `l * #S` is at most its degree.  This is the exact
counting step in Stepanov inequality (14). -/
theorem card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

/-- The `k`th Hasse derivative of `g * f^n` retains at least `n-k`
factors of `f`.  This is the divisibility part of Stepanov's Lemma 10. -/
theorem pow_sub_dvd_hasseDeriv_mul_pow {F : Type*} [Field F]
    (f g : F[X]) {n k : ℕ} (hk : k ≤ n) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k g with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [show g * f ^ (n + 1) = (g * f ^ n) * f by ring]
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : ij.1 ≤ n
      · obtain ⟨u, hu⟩ := ih (g := g) hi
        rw [hu]
        by_cases hj : ij.2 = 0
        · simp only [hj, add_zero] at *
          simp only [hasseDeriv_zero']
          have hsub : n + 1 - ij.1 = (n - ij.1) + 1 := by omega
          rw [← hij]
          rw [hsub, pow_succ]
          refine ⟨u, ?_⟩
          ring
        · have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
          have hle : n + 1 - k ≤ n - ij.1 := by omega
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (pow_dvd_pow f hle) u)
            (hasseDeriv ij.2 f)
      · have hi' : ij.1 = n + 1 := by omega
        have hk' : k = n + 1 := by omega
        simp [hk']

/-- Cancellation-safe form of the degree conclusion in Stepanov's Lemma 10.
The displayed inequality is equivalent to
`deg u ≤ deg g + k * deg f - k`. -/
theorem hasseDeriv_mul_pow_factor_degree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    ∃ u : F[X],
      hasseDeriv k (g * f ^ n) = f ^ (n - k) * u ∧
        u.natDegree + k ≤ g.natDegree + k * f.natDegree := by
  by_cases hD : hasseDeriv k (g * f ^ n) = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hD]
      simp
    simp only [natDegree_zero, zero_add]
    nlinarith
  · obtain ⟨u, hu⟩ := pow_sub_dvd_hasseDeriv_mul_pow f g hk
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hD
      rw [hu, hu0, mul_zero]
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hD
      simp [hg0]
    have hsource : k ≤ (g * f ^ n).natDegree := by
      by_contra hkn
      have hlt : (g * f ^ n).natDegree < k := Nat.lt_of_not_ge hkn
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
    have hdegree0 := natDegree_hasseDeriv_le (g * f ^ n) k
    have hdegree : (hasseDeriv k (g * f ^ n)).natDegree + k ≤
        (g * f ^ n).natDegree := by omega
    rw [hu, natDegree_mul (pow_ne_zero _ hf) hu0, natDegree_pow,
      natDegree_mul hg0 (pow_ne_zero _ hf), natDegree_pow] at hdegree
    have hn : n = (n - k) + k := by omega
    have hnmul : n * f.natDegree =
        (n - k) * f.natDegree + k * f.natDegree := by
      exact (congrArg (fun a : ℕ => a * f.natDegree) hn).trans
        (Nat.add_mul (n - k) k f.natDegree)
    rw [hnmul] at hdegree
    refine ⟨u, hu, ?_⟩
    omega

/-- Canonical quotient after removing the guaranteed factor `f^(n-k)` from
the Hasse derivative. -/
noncomputable def hassePowerQuotient {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) : F[X] :=
  Classical.choose (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- Exact factorization defining `hassePowerQuotient`. -/
theorem hassePowerQuotient_spec {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      f ^ (n - k) * hassePowerQuotient f hk g :=
  Classical.choose_spec (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- For fixed `f`, `n`, and `k`, the quotient in Stepanov's Lemma 10 depends
linearly on `g`. -/
noncomputable def hassePowerQuotientLinearMap {F : Type*} [Field F]
    (f : F[X]) (hf : f ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    F[X] →ₗ[F] F[X] where
  toFun := hassePowerQuotient f hk
  map_add' g h := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (g + h) * f ^ n = g * f ^ n + h * f ^ n by ring]
    rw [map_add]
    rw [hassePowerQuotient_spec f hk,
      hassePowerQuotient_spec f hk]
    ring
  map_smul' c g := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (c • g) * f ^ n = c • (g * f ^ n) by
      simp [smul_eq_C_mul]
      ring]
    rw [map_smul]
    rw [hassePowerQuotient_spec f hk]
    simp only [smul_eq_C_mul]
    rw [RingHom.id_apply]
    ring

/-- Degree bound for the canonical quotient, in the cancellation-safe form
of Stepanov's inequality (16). -/
theorem hassePowerQuotient_natDegree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    (hassePowerQuotient f hk g).natDegree + k ≤
      g.natDegree + k * f.natDegree := by
  obtain ⟨u, hu, hdeg⟩ := hasseDeriv_mul_pow_factor_degree f g hf hfdeg hk
  have heq : hassePowerQuotient f hk g = u := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk, ← hu]
  simpa only [heq] using hdeg

/-- Lucas-theorem divisibility needed to show that the `k`th Hasse
derivative does not see an `X^(j*q)` block when `q` is a prime power and
`0 < k < q`. -/
theorem prime_dvd_choose_mul_prime_pow
    {p : ℕ} (hp : p.Prime) (n j k : ℕ)
    (hk0 : 0 < k) (hk : k < p ^ n) :
    p ∣ (j * p ^ n).choose k := by
  induction n generalizing j k with
  | zero => simp at hk; omega
  | succ n ih =>
      letI : Fact p.Prime := ⟨hp⟩
      have hp0 : 0 < p := hp.pos
      have hmod := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (j * p ^ (n + 1)) k p inferInstance
      have hNmod : j * p ^ (n + 1) % p = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        rw [pow_succ]
        simpa [mul_assoc] using dvd_mul_left p (j * p ^ n)
      rw [hNmod] at hmod
      by_cases hkmod : k % p = 0
      · have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero hkmod
        have hkdiv0 : 0 < k / p :=
          Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp0
        have hkdiv : k / p < p ^ n := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa [pow_succ] using hk
        have hNdiv : j * p ^ (n + 1) / p = j * p ^ n := by
          calc
            j * p ^ (n + 1) / p = (j * p ^ n) * p / p := by
              simp only [pow_succ, mul_assoc]
            _ = j * p ^ n := by
              rw [mul_comm]
              exact Nat.mul_div_cancel_left _ hp0
        have hd := ih (j := j) (k := k / p) hkdiv0 hkdiv
        rw [hkmod, Nat.choose_zero_right, one_mul, hNdiv] at hmod
        exact Nat.modEq_zero_iff_dvd.mp
          (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
        have hchoose : (0 : ℕ).choose (k % p) = 0 :=
          Nat.choose_eq_zero_of_lt hkmodpos
        rw [hchoose, zero_mul] at hmod
        exact Nat.modEq_zero_iff_dvd.mp hmod

/-- A positive Hasse derivative below `q=p^n` annihilates every Frobenius
block `X^(j*q)`. -/
theorem hasseDeriv_X_mul_prime_pow_eq_zero
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk0 : 0 < k) (hk : k < p ^ n) :
    hasseDeriv k (X ^ (j * p ^ n) : F[X]) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  have hdvd : p ∣ (j * p ^ n).choose k :=
    prime_dvd_choose_mul_prime_pow Fact.out n j k hk0 hk
  have hcast : ((j * p ^ n).choose k : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).2 hdvd
  rw [hcast, zero_mul, monomial_zero_right]

/-- Below the prime-power block size, Hasse differentiation acts only on
the coefficient polynomial in `g * X^(j*q)`.  This is the exact identity
used to pass from equation (18) to equation (20). -/
theorem hasseDeriv_mul_X_mul_prime_pow
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk : k < p ^ n) (g : F[X]) :
    hasseDeriv k (g * X ^ (j * p ^ n)) =
      hasseDeriv k g * X ^ (j * p ^ n) := by
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · intro a ha hane
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases ha2 : a.2 = 0
    · exfalso
      apply hane
      ext <;> omega
    · have ha2pos : 0 < a.2 := Nat.pos_of_ne_zero ha2
      have ha2lt : a.2 < p ^ n := by omega
      rw [hasseDeriv_X_mul_prime_pow_eq_zero ha2pos ha2lt, mul_zero]
  · simp

end RML.ExpSum.Stepanov
end

-- rml.stepanov.auxiliary
section
/-
# Auxiliary-polynomial coefficient space

Constructs the coefficient space and base-`q` encoding of Harcos (2015), §5, equations
(18)–(22). The variable-versus-equation count yields a nonzero solution, and the
degree decomposition prevents cancellation; see also Stepanov (1972).
-/

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Module Polynomial

/-- A polynomial is a square after extension to an algebraic closure
exactly when it is a nonzero scalar times a square over the ground field.
This predicate is the form needed in Stepanov's
nonvanishing argument. -/
def IsScalarSquare {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ g : F[X], f = C c * g ^ 2

/-- UFD cancellation used in the auxiliary-polynomial nonvanishing proof. -/
theorem isScalarSquare_of_sq_mul_eq_sq_mul_C
    {F : Type*} [Field F] {f r s : F[X]} {c : F}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (heq : r ^ 2 * f = s ^ 2 * C c) :
    IsScalarSquare f := by
  have hu : IsUnit (C c : F[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd0 : r ^ 2 ∣ s ^ 2 * C c := ⟨f, heq.symm⟩
  have hd : r ^ 2 ∣ s ^ 2 := (hu.dvd_mul_right).mp hd0
  have hrs : r ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := F[X]) (n := 2) (by norm_num)).mp hd
  obtain ⟨t, rfl⟩ := hrs
  refine ⟨c, hc, t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc
    r ^ 2 * f = (r * t) ^ 2 * C c := heq
    _ = r ^ 2 * (C c * t ^ 2) := by ring

/-- The pairs of coefficient families `(r_j,s_j)` in Stepanov equation
(18), with every polynomial of degree strictly less than `d`. -/
abbrev StepanovCoefficientSpace (F : Type*) [Field F]
    (J d : ℕ) :=
  (Fin J → Polynomial.degreeLT F d) ×
    (Fin J → Polynomial.degreeLT F d)

/-- Exact number `2 J d` of scalar variables in the auxiliary-polynomial
coefficient space. -/
theorem finrank_stepanovCoefficientSpace {F : Type*} [Field F]
    (J d : ℕ) :
    finrank F (StepanovCoefficientSpace F J d) = 2 * J * d := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d),
    Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ]
  simp
  ring

/-- Exact number `l E` of scalar equations in an `l`-tuple of polynomial
constraints of degree below `E`. -/
theorem finrank_stepanovConstraintSpace {F : Type*} [Field F]
    (l E : ℕ) :
    finrank F (Fin l → Polynomial.degreeLT F E) = l * E := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F E),
    Fintype.card_fin, Finset.sum_const, Finset.card_univ]
  simp

/-- A homogeneous finite-dimensional linear system with fewer equations
than variables has a nonzero solution. -/
theorem exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

/-- A base-`q` sum of polynomial blocks of degree below `q` has a unique
block expansion.  This is the exact algebra behind the first congruence in
the nonvanishing argument following equation (19). -/
theorem polynomial_block_sum_eq_zero_iff
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q : ℕ)
    (hdeg : ∀ j < J, (P j).natDegree < q) :
    (∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) ↔
      ∀ j < J, P j = 0 := by
  constructor
  · intro hsum j hj
    ext n
    have hn : q ≤ n → (P j).coeff n = 0 := by
      intro hqn
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hdeg j hj) hqn)
    by_cases hnq : n < q
    · have hc := congrArg (Polynomial.lcoeff F (n + j * q)) hsum
      simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)] at hc
      · simpa [coeff_mul_X_pow', Nat.le_add_left,
          Nat.add_sub_cancel_right] using hc
      · intro i hi hij
        simp only [Finset.mem_range] at hi
        by_cases hijlt : i < j
        · rw [coeff_mul_X_pow', if_pos]
          · apply coeff_eq_zero_of_natDegree_lt
            have hmul : (i + 1) * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hijlt)
            have hadd : q + i * q ≤ n + j * q := by
              calc
                q + i * q = (i + 1) * q := by ring
                _ ≤ j * q := hmul
                _ ≤ n + j * q := Nat.le_add_left _ _
            have hdiff : q ≤ n + j * q - i * q :=
              Nat.le_sub_of_add_le hadd
            exact (hdeg i hi).trans_le hdiff
          · have hmul : i * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.le_of_lt hijlt)
            exact hmul.trans (Nat.le_add_left _ _)
        · rw [coeff_mul_X_pow', if_neg]
          have hji : j < i :=
            lt_of_le_of_ne (Nat.le_of_not_gt hijlt) hij.symm
          have hmul : (j + 1) * q ≤ i * q :=
            Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hji)
          have hlt : n + j * q < i * q := by
            calc
              n + j * q < q + j * q := Nat.add_lt_add_right hnq _
              _ = (j + 1) * q := by ring
              _ ≤ i * q := hmul
          exact Nat.not_le_of_lt hlt
    · exact hn (Nat.le_of_not_gt hnq)
  · intro hzero
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.1 hj), zero_mul]

/-- If every earlier block vanishes and a base-`q` block sum is zero, its
first remaining block is divisible by `X^q`.  Unlike block uniqueness, this
statement requires no degree bound and is the congruence actually used in
the source nonvanishing argument after equation (19). -/
theorem X_pow_dvd_first_nonzero_polynomial_block
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q i : ℕ)
    (hi : i < J) (hprev : ∀ j < i, P j = 0)
    (hsum : ∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + i * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j hj hji
    simp only [Finset.mem_range] at hj
    by_cases hji_lt : j < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : i < j :=
        lt_of_le_of_ne (Nat.le_of_not_gt hji_lt) hji.symm
      have hmul : (i + 1) * q ≤ j * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + i * q < j * q := by
        calc
          n + i * q < q + i * q := Nat.add_lt_add_right hn _
          _ = (i + 1) * q := by ring
          _ ≤ j * q := hmul
      exact Nat.not_le_of_lt hlt

/-- Over a finite field, `f^q` is congruent to its constant coefficient
modulo `X^q`.  This is the Frobenius congruence used verbatim in the
nonvanishing argument following equation (19). -/
theorem X_card_pow_dvd_pow_card_sub_C_coeff_zero
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.coeff 0) := by
  rw [← FiniteField.expand_card f]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_expand (Fintype.card_pos) f]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hndvd : ¬ Fintype.card F ∣ n := by
      intro hdvd
      exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd hn)
    rw [if_neg hndvd, zero_sub, coeff_C]
    simp [hn0]

/-- Squaring the first-block congruence and applying finite-field
Frobenius gives the source congruence
`r² f ≡ s² f(0) (mod X^q)`. -/
theorem X_card_pow_dvd_sq_mul_sub_sq_mul_C
    {F : Type*} [Field F] [Fintype F]
    {f r s : F[X]} (hqodd : Odd (Fintype.card F))
    (hd : X ^ Fintype.card F ∣
      r + s * f ^ ((Fintype.card F - 1) / 2)) :
    X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.coeff 0) := by
  let q := Fintype.card F
  let e := (q - 1) / 2
  have he : 2 * e + 1 = q := by
    rcases hqodd with ⟨t, ht⟩
    dsimp [q, e]
    omega
  have h1 : X ^ q ∣ (r + s * f ^ e) * ((r - s * f ^ e) * f) :=
    dvd_mul_of_dvd_left hd _
  have h1' : X ^ q ∣ r ^ 2 * f - s ^ 2 * f ^ q := by
    convert h1 using 1
    rw [← he]
    ring
  have hfrob := X_card_pow_dvd_pow_card_sub_C_coeff_zero f
  have h2 : X ^ q ∣ s ^ 2 * (f ^ q - C (f.coeff 0)) :=
    dvd_mul_of_dvd_right hfrob _
  have htotal := dvd_add h1' h2
  convert htotal using 1
  ring

/-- A polynomial of degree below `q` divisible by `X^q` is zero. -/
theorem eq_zero_of_X_pow_dvd_of_natDegree_lt
    {F : Type*} [Field F] {P : F[X]} {q : ℕ}
    (hd : X ^ q ∣ P) (hdeg : P.natDegree < q) : P = 0 := by
  obtain ⟨u, rfl⟩ := hd
  by_cases hu : u = 0
  · simp [hu]
  have hx : (X ^ q : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul hx hu, natDegree_X_pow] at hdeg
  omega

/-- Under the source degree restriction, the preceding congruence is an
actual polynomial identity. -/
theorem sq_mul_eq_sq_mul_C_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) ^ 2 * f - (s : F[X]) ^ 2 * C (f.coeff 0)) :
    (r : F[X]) ^ 2 * f = (s : F[X]) ^ 2 * C (f.coeff 0) := by
  have hrdeg : (r : F[X]).natDegree < d := by
    by_cases hr : (r : F[X]) = 0
    · simp [hr, hd]
    · exact (natDegree_lt_iff_degree_lt hr).2 (mem_degreeLT.1 r.2)
  have hsdeg : (s : F[X]).natDegree < d := by
    by_cases hs : (s : F[X]) = 0
    · simp [hs, hd]
    · exact (natDegree_lt_iff_degree_lt hs).2 (mem_degreeLT.1 s.2)
  have hleft : (((r : F[X]) ^ 2 * f).natDegree) < Fintype.card F := by
    calc
      _ ≤ 2 * (r : F[X]).natDegree + f.natDegree := by
        exact natDegree_mul_le.trans
          (Nat.add_le_add_right
            (natDegree_pow_le : ((r : F[X]) ^ 2).natDegree ≤
              2 * (r : F[X]).natDegree) _)
      _ ≤ 2 * (d - 1) + f.natDegree := by omega
      _ < _ := hsize
  have hright : (((s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) <
      Fintype.card F := by
    calc
      _ ≤ 2 * (s : F[X]).natDegree := by
        calc
          _ = (C (f.coeff 0) * (s : F[X]) ^ 2).natDegree := by rw [mul_comm]
          _ ≤ ((s : F[X]) ^ 2).natDegree := natDegree_C_mul_le _ _
          _ ≤ 2 * (s : F[X]).natDegree := by exact natDegree_pow_le
      _ ≤ 2 * (d - 1) := by omega
      _ ≤ 2 * (d - 1) + f.natDegree := Nat.le_add_right _ _
      _ < _ := hsize
  have hdeg : (((r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hleft hright)
  have hz : (r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0) = 0 :=
    eq_zero_of_X_pow_dvd_of_natDegree_lt hdiv hdeg
  exact sub_eq_zero.mp hz

/-- One coefficient block in equation (18) is injective modulo `X^q`
under the source nonsquare and degree hypotheses. -/
theorem stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) + (s : F[X]) *
        f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have hcong := X_card_pow_dvd_sq_mul_sub_sq_mul_C hqodd hdiv
  have heq := sq_mul_eq_sq_mul_C_of_X_card_pow_dvd hd hsize r s hcong
  have hr : (r : F[X]) = 0 := by
    by_contra hr
    exact hnsq (isScalarSquare_of_sq_mul_eq_sq_mul_C hf0 hr heq)
  have hs : (s : F[X]) = 0 := by
    rw [hr, zero_pow (by norm_num), zero_mul] at heq
    have hc : (C (f.coeff 0) : F[X]) ≠ 0 := C_ne_zero.mpr hf0
    exact eq_zero_of_pow_eq_zero
      (mul_eq_zero.mp heq.symm |>.resolve_right hc)
  exact ⟨Subtype.ext hr, Subtype.ext hs⟩

/-- In a finite base-`q` block sum, if all earlier blocks vanish, the
first remaining block is divisible by `X^q`. -/
theorem X_pow_dvd_first_fin_polynomial_block
    {F : Type*} [Field F]
    {J q : ℕ} (P : Fin J → F[X]) (i : Fin J)
    (hprev : ∀ j : Fin J, (j : ℕ) < i → P j = 0)
    (hsum : ∑ j : Fin J, P j * X ^ ((j : ℕ) * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + (i : ℕ) * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j _hj hji
    by_cases hji_lt : (j : ℕ) < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : (i : ℕ) < j := lt_of_le_of_ne
        (Nat.le_of_not_gt hji_lt) (fun h ↦ hji (Fin.ext h.symm))
      have hmul : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + (i : ℕ) * q < (j : ℕ) * q := by
        calc
          n + (i : ℕ) * q < q + (i : ℕ) * q :=
            Nat.add_lt_add_right hn _
          _ = ((i : ℕ) + 1) * q := by ring
          _ ≤ (j : ℕ) * q := hmul
      exact Nat.not_le_of_lt hlt
  · simp

/-- The polynomial inside the leading factor `f^l` in Stepanov equation
(18). -/
noncomputable def stepanovAuxiliaryCore
    {F : Type*} [Field F] (f : F[X])
    (q J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
      X ^ ((j : ℕ) * q)

/-- Stepanov's auxiliary polynomial `h_a`; the sign `a` enters the
homogeneous constraints rather than this defining expression. -/
noncomputable def stepanovAuxiliary
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  f ^ l * stepanovAuxiliaryCore f q J d v

/-- Exact equation (18), exposed as a theorem for later source-order
composition. -/
theorem stepanovAuxiliary_equation18
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) :
    stepanovAuxiliary f q l J d v =
      f ^ l * ∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
          X ^ ((j : ℕ) * q) := rfl

/-- The nonzero coefficient vector supplied by the homogeneous system
produces a genuinely nonzero auxiliary polynomial.  This completes the
nonvanishing paragraph following equation (19), rather than assuming it. -/
theorem stepanovAuxiliary_ne_zero
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {l J d : ℕ} (hf : f ≠ 0) (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (v : StepanovCoefficientSpace F J d) (hv : v ≠ 0) :
    stepanovAuxiliary f (Fintype.card F) l J d v ≠ 0 := by
  intro hzero
  have hcore : stepanovAuxiliaryCore f (Fintype.card F) J d v = 0 := by
    unfold stepanovAuxiliary at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hf)
  have hall : ∀ i : ℕ, (hi : i < J) →
      v.1 ⟨i, hi⟩ = 0 ∧ v.2 ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ii : Fin J := ⟨i, hi⟩
      have hprev : ∀ j : Fin J, (j : ℕ) < ii →
          ((v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) = 0 := by
        intro j hj
        obtain ⟨hr, hs⟩ := ih j hj j.isLt
        rw [hr, hs]
        simp
      have hdiv : X ^ Fintype.card F ∣
          (v.1 ii : F[X]) + (v.2 ii : F[X]) *
            f ^ ((Fintype.card F - 1) / 2) := by
        apply X_pow_dvd_first_fin_polynomial_block
          (fun j : Fin J => (v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) ii hprev
        exact hcore
      exact stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
        hd hqodd hsize hf0 hnsq (v.1 ii) (v.2 ii) hdiv
  apply hv
  apply Prod.ext
  · funext i
    exact (hall i i.isLt).1
  · funext i
    exact (hall i i.isLt).2

/-- Exact Hasse-derivative factorization (20) for the auxiliary polynomial.
The two quotient families are the source polynomials `r_j^(k)` and
`s_j^(k)` from Lemma 10. -/
theorem stepanovAuxiliary_equation20
    {F : Type*} [Field F] {p n l J d k : ℕ}
    [Fact p.Prime] [CharP F p]
    (f : F[X]) (v : StepanovCoefficientSpace F J d)
    (hk : k ≤ l) (hkq : k < p ^ n) :
    hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v) =
      f ^ (l - k) * ∑ j : Fin J,
        (hassePowerQuotient f hk (v.1 j) +
          hassePowerQuotient f
            (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
              f ^ ((p ^ n - 1) / 2)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
  let e := (p ^ n - 1) / 2
  have hkle : k ≤ l + e := by omega
  have hsource : stepanovAuxiliary f (p ^ n) l J d v =
      ∑ j : Fin J,
        ((v.1 j : F[X]) * f ^ l + (v.2 j : F[X]) * f ^ (l + e)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
    rw [stepanovAuxiliary_equation18]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp [e]
    ring
  rw [hsource, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hasseDeriv_mul_X_mul_prime_pow hkq]
  rw [map_add]
  rw [hassePowerQuotient_spec f hk]
  rw [hassePowerQuotient_spec f hkle]
  have hexp : l + e - k = (l - k) + e := by omega
  rw [hexp, pow_add]
  dsimp [e]
  ring

/-- Source-sharp cancellation-safe form of equation (21).  Moving `k` to
the right recovers `deg g^(k) < d + k (deg f - 1)` without truncated
subtraction in the Lean statement. -/
theorem stepanovQuotient_equation21
    {F : Type*} [Field F] (f : F[X])
    (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {d N k : ℕ} (hd : 0 < d) (hk : k ≤ N)
    (g : Polynomial.degreeLT F d) :
    (hassePowerQuotient f hk g).natDegree + k <
      d + k * f.natDegree := by
  have hgdeg : (g : F[X]).natDegree < d := by
    by_cases hg : (g : F[X]) = 0
    · rw [hg, natDegree_zero]
      exact hd
    · exact (natDegree_lt_iff_degree_lt hg).2
        (Polynomial.mem_degreeLT.1 g.2)
  exact (hassePowerQuotient_natDegree f g hf hfdeg hk).trans_lt
    (Nat.add_lt_add_right hgdeg _)

/-- The `k`th homogeneous polynomial constraint in equation (22). -/
noncomputable def stepanovConstraintPolynomial
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (q l J d k : ℕ) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    (hassePowerQuotient f hk (v.1 j) +
      C a * hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
      X ^ (j : ℕ)

/-- Exact degree count behind equations (21)--(22). -/
theorem stepanovConstraintPolynomial_natDegree
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    {q l J d k : ℕ} (hd : 0 < d) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovConstraintPolynomial f a q l J d k hk v).natDegree <
      d + k * (f.natDegree - 1) + J := by
  have hbase : d + k * (f.natDegree - 1) + k =
      d + k * f.natDegree := by
    have hm' : f.natDegree - 1 + 1 = f.natDegree := by omega
    calc
      d + k * (f.natDegree - 1) + k =
          d + (k * (f.natDegree - 1) + k * 1) := by omega
      _ = d + k * ((f.natDegree - 1) + 1) := by rw [Nat.mul_add]
      _ = d + k * f.natDegree := by rw [hm']
  unfold stepanovConstraintPolynomial
  have hsum : (∑ j : Fin J,
      (hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) * X ^ (j : ℕ)).natDegree ≤
      d + k * (f.natDegree - 1) + J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    have hr := stepanovQuotient_equation21 f hf hm hd hk (v.1 j)
    have hs := stepanovQuotient_equation21 f hf hm hd
      (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)
    have hr' : (hassePowerQuotient f hk (v.1 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hs' : (hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hterm : ((hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
        X ^ (j : ℕ)).natDegree < d + k * (f.natDegree - 1) + J := by
      calc
        _ ≤ max (hassePowerQuotient f hk (v.1 j)).natDegree
            (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree + j := by
          exact natDegree_mul_le.trans
            (add_le_add (natDegree_add_le _ _) (by simp))
        _ < d + k * (f.natDegree - 1) + J := by
          have hca : (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
              d + k * (f.natDegree - 1) :=
            (natDegree_C_mul_le _ _).trans_lt hs'
          exact Nat.add_lt_add (max_lt hr' hca) j.isLt
    exact Nat.le_pred_of_lt hterm
  exact hsum.trans_lt (by omega)

/-- The complete homogeneous linear system (22), with each row placed in
its source-sharp degree-bounded polynomial space. -/
noncomputable def stepanovConstraintLinearMap
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d) :
    StepanovCoefficientSpace F J d →ₗ[F]
      ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (f.natDegree - 1) + J)) where
  toFun v k := ⟨stepanovConstraintPolynomial f a q l J d k k.isLt.le v, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : stepanovConstraintPolynomial f a q l J d k k.isLt.le v = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz, Nat.cast_lt]
      exact stepanovConstraintPolynomial_natDegree
        f a hf hm hd k.isLt.le v⟩
  map_add' v w := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (v + w) =
      stepanovConstraintPolynomial f a q l J d k k.isLt.le v +
        stepanovConstraintPolynomial f a q l J d k k.isLt.le w
    unfold stepanovConstraintPolynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((v + w).1 j) =
        hassePowerQuotient f k.isLt.le (v.1 j) +
          hassePowerQuotient f k.isLt.le (w.1 j) := by
      change hassePowerQuotient f k.isLt.le (v.1 j + w.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_add _ _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((v + w).2 j) =
        hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) +
          hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (w.2 j) := by
      change hassePowerQuotient f _ (v.2 j + w.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_add _ _
    rw [hr, hs]
    ring
  map_smul' c v := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (c • v) =
      c • stepanovConstraintPolynomial f a q l J d k k.isLt.le v
    unfold stepanovConstraintPolynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((c • v).1 j) =
        c • hassePowerQuotient f k.isLt.le (v.1 j) := by
      change hassePowerQuotient f k.isLt.le (c • v.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_smul c _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((c • v).2 j) =
        c • hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) := by
      change hassePowerQuotient f _ (c • v.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_smul c _
    rw [hr, hs]
    simp only [smul_eq_C_mul]
    ring

/-- Exact scalar equation count of system (22). -/
theorem finrank_stepanovConstraintSystem
    {F : Type*} [Field F] (m l J d : ℕ) :
    finrank F ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa using Module.finrank_eq_card_basis
    (Polynomial.degreeLT.basis F (d + (k : ℕ) * (m - 1) + J))

/-- Dimension-count existence theorem for a nonzero solution of all
constraints (22).  Its hypothesis is the exact source variable-versus-row
count, before the later numerical choice of `l` and `J`. -/
theorem exists_stepanovCoefficient_constraints_eq_zero
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    ∃ v : StepanovCoefficientSpace F J d,
      v ≠ 0 ∧ stepanovConstraintLinearMap f a hf hm q l J d hd v = 0 := by
  apply exists_ne_zero_solution_of_finrank_lt
  rw [finrank_stepanovConstraintSystem,
    finrank_stepanovCoefficientSpace]
  exact hdim

/-- A zero of the `k`th row of (22) forces the `k`th Hasse derivative of
the auxiliary polynomial to vanish at every point with quadratic value
`a`. -/
theorem stepanovConstraint_implies_hasse_eval_zero
    {F : Type*} [Field F] [Fintype F]
    {p n l J d k : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a x : F) (v : StepanovCoefficientSpace F J d)
    (hk : k < l) (hlq : l ≤ p ^ n)
    (ha : (f.eval x) ^ ((p ^ n - 1) / 2) = a)
    (hconstraint :
      stepanovConstraintPolynomial f a (p ^ n) l J d k hk.le v = 0) :
    (hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v)).eval x = 0 := by
  rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
  rw [eval_mul]
  suffices hsum : (eval x) (∑ j : Fin J,
      (hassePowerQuotient f hk.le (v.1 j) +
        hassePowerQuotient f
          (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
            f ^ ((p ^ n - 1) / 2)) * X ^ ((j : ℕ) * p ^ n)) = 0 by
    rw [hsum, mul_zero]
  have hc := congrArg (eval x) hconstraint
  unfold stepanovConstraintPolynomial at hc
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] at hc ⊢
  rw [ha]
  have hxq : x ^ (p ^ n) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hjq (j : Fin J) : (j : ℕ) * p ^ n = p ^ n * (j : ℕ) :=
    Nat.mul_comm _ _
  simp_rw [hjq, pow_mul, hxq]
  simpa [mul_comm] using hc

/-- If the whole system (22) vanishes, every point where `f(x)` is zero
or has quadratic value `a` is a root of the auxiliary polynomial with
multiplicity at least `l`; this is implication (17). -/
theorem stepanovAuxiliary_uniform_rootMultiplicity
    {F : Type*} [Field F] [Fintype F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hlq : l ≤ p ^ n)
    (v : StepanovCoefficientSpace F J d)
    (hconstraints :
      stepanovConstraintLinearMap f a hf hm (p ^ n) l J d hd v = 0)
    (x : F)
    (hx : f.eval x = 0 ∨
      (f.eval x) ^ ((p ^ n - 1) / 2) = a) :
    (X - C x) ^ l ∣ stepanovAuxiliary f (p ^ n) l J d v := by
  apply (hasseRootMultiplicityCriterion _ _ _).2
  intro k hk
  rcases hx with hx0 | hxa
  · rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
    rw [eval_mul, eval_pow, hx0]
    have hlk : 0 < l - k := Nat.sub_pos_of_lt hk
    rw [zero_pow hlk.ne', zero_mul]
  · apply stepanovConstraint_implies_hasse_eval_zero
      hcard f a x v hk hlq hxa
    have hkzero := congrFun hconstraints ⟨k, hk⟩
    exact congrArg Subtype.val hkzero

/-- The source degree estimate for the Stepanov auxiliary polynomial.
This is the strict form of the estimate immediately preceding (14). -/
theorem stepanovAuxiliary_natDegree_lt
    {F : Type*} [Field F] (f : F[X])
    {q l J d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovAuxiliary f q l J d v).natDegree <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  let e := (q - 1) / 2
  have hcore : (stepanovAuxiliaryCore f q J d v).natDegree <
      d + e * f.natDegree + J * q := by
    unfold stepanovAuxiliaryCore
    have hsum : (∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree ≤
        d + e * f.natDegree + J * q - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _hj
      have hr : (v.1 j : F[X]).natDegree < d := by
        by_cases hz : (v.1 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.1 j).2)
      have hs : (v.2 j : F[X]).natDegree < d := by
        by_cases hz : (v.2 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.2 j).2)
      have hterm : (((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree <
          d + e * f.natDegree + J * q := by
        calc
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]) * f ^ e).natDegree + (j : ℕ) * q := by
            exact natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_add_le _ _) (by simp))
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]).natDegree + e * f.natDegree) + (j : ℕ) * q := by
            gcongr
            exact natDegree_mul_le.trans
              (Nat.add_le_add_left natDegree_pow_le _)
          _ < d + e * f.natDegree + J * q := by
            have hmax : max (v.1 j : F[X]).natDegree
                ((v.2 j : F[X]).natDegree + e * f.natDegree) <
                d + e * f.natDegree := by
              apply max_lt
              · exact hr.trans_le (Nat.le_add_right _ _)
              · exact Nat.add_lt_add_right hs _
            exact Nat.add_lt_add hmax
              (Nat.mul_lt_mul_of_pos_right j.isLt hq)
      exact Nat.le_pred_of_lt hterm
    exact hsum.trans_lt (by omega)
  unfold stepanovAuxiliary
  calc
    _ ≤ l * f.natDegree + (stepanovAuxiliaryCore f q J d v).natDegree := by
      exact natDegree_mul_le.trans
        (Nat.add_le_add_right natDegree_pow_le _)
    _ < l * f.natDegree + (d + e * f.natDegree + J * q) :=
      Nat.add_lt_add_left hcore _
    _ = f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
      dsimp [e]
      ring

/-- Stepanov inequality (14), with the exact source parameter conditions.
The left side counts every zero of `f` together with every point where its
quadratic character has the prescribed value. -/
theorem stepanov_point_set_cardinality_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hl : 0 < l) (hlq : l ≤ p ^ n)
    (hqodd : Odd (p ^ n))
    (hsize : 2 * (d - 1) + f.natDegree < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card <
      f.natDegree * (l + ((p ^ n - 1) / 2)) + d + J * (p ^ n) := by
  classical
  obtain ⟨v, hv, hconstraints⟩ :=
    exists_stepanovCoefficient_constraints_eq_zero
      f a hf hm (p ^ n) l J d hd hdim
  have hqoddF : Odd (Fintype.card F) := by
    rw [hcard]
    exact hqodd
  have hsizeF : 2 * (d - 1) + f.natDegree < Fintype.card F := by
    rw [hcard]
    exact hsize
  have haux : stepanovAuxiliary f (p ^ n) l J d v ≠ 0 := by
    simpa only [hcard] using
      (stepanovAuxiliary_ne_zero (f := f) (l := l) (J := J) (d := d)
        hf hd hqoddF hsizeF hf0 hnsq v hv)
  have hmul : l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card ≤
      (stepanovAuxiliary f (p ^ n) l J d v).natDegree := by
    apply card_mul_le_natDegree_of_uniform_rootMultiplicity _ haux _ hl
    intro x hx
    exact stepanovAuxiliary_uniform_rootMultiplicity
      hcard f a hf hm hd hlq v hconstraints x (Finset.mem_filter.mp hx).2
  exact hmul.trans_lt (stepanovAuxiliary_natDegree_lt f
    (pow_pos (Fact.out : p.Prime).pos n) hd v)

end RML.ExpSum.Stepanov
end

-- rml.stepanov.parameters
section
/-
# Uniform Stepanov parameters

The variable-and-constraint estimates following Harcos (2015), equation (22), with
parameters uniform in the extension degree; see Stepanov (1972).
-/

open scoped BigOperators

namespace RML.ExpSum.Stepanov

open Polynomial

/-- Closed form for the number of scalar equations contributed by the first
`l` Hasse-derivative rows. -/
theorem stepanov_constraint_sum_eq (l d m J : ℕ) :
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      l * (d + J) + (m - 1) * (l * (l - 1) / 2) := by
  have hconv : (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k ∈ Finset.range l, (d + k * (m - 1) + J) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hconv]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, Finset.sum_range_id]
  rw [Nat.mul_add]
  simp [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
/-- A concrete integer parameter choice satisfying the strict homogeneous
dimension inequality after (22).  Here `d = ceil((q-m)/2)` is exactly the
source coefficient cutoff, while `J` is a uniform integral enlargement of
the source optimizing choice. -/
theorem stepanov_constraint_dimension_bound
    {q m l : ℕ} (hm : 3 < m) (hl : 0 < l)
    (hlsq : l * l ≤ q + 2 * l + 1)
    (hq : 100 * (m + 1) * l < q) :
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  rw [stepanov_constraint_sum_eq]
  have hqm : m < q := by nlinarith
  have hqmsub : q - m + m = q := by omega
  have hdlo : q - m ≤ 2 * ((q - m) ⌈/⌉ 2) := by
    exact (ceilDiv_le_iff_le_mul (by omega)).1 le_rfl
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJlo : l + 20 * (m + 1) ≤
      2 * ((l + 1) / 2 + 10 * (m + 1)) := by omega
  have hJhi : 2 * ((l + 1) / 2 + 10 * (m + 1)) ≤
      l + 1 + 20 * (m + 1) := by omega
  have hmone : m - 1 + 1 = m := by omega
  have hlone : l - 1 + 1 = l := by omega
  have hMpos : 0 < m + 1 := by omega
  have hqM := Nat.mul_lt_mul_of_pos_left hq hMpos
  have hlsqM := Nat.mul_le_mul_left (m + 1) hlsq
  have hlsqm := Nat.mul_le_mul_left (m - 1) hlsq
  have hMMl : (m + 1) * (m + 1) ≤
      (m + 1) * (m + 1) * l := by
    nlinarith
  have hbasele : 100 * (m + 1) ≤ 100 * (m + 1) * l := by
    nlinarith
  have hqbase : 100 * (m + 1) < q := hbasele.trans_lt hq
  have hqsmall : 25 * (m + 1) * l < q := by nlinarith
  have hqscaled := Nat.mul_lt_mul_of_pos_left hqbase
    (by positivity : 0 < 19 * m)
  have hmsmall : 20 * m * (m + 1) + (m - 1) < 19 * m * q := by
    nlinarith
  have hbudget :
      20 * m * (m + 1) + 25 * (m + 1) * l + m <
        (19 * m + 20) * q := by
    nlinarith
  have htri : 2 * (l * (l - 1) / 2) ≤ l * (l - 1) :=
    Nat.mul_div_le _ _
  have hprodLower :
      (l + 20 * (m + 1)) * (q - m) ≤
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) :=
    Nat.mul_le_mul hJlo hdlo
  have hdterm :
      2 * (l * ((q - m) ⌈/⌉ 2)) ≤ l * (q - m + 1) := by
    nlinarith
  have hJterm :
      2 * (l * ((l + 1) / 2 + 10 * (m + 1))) ≤
        l * (l + 1 + 20 * (m + 1)) := by
    nlinarith
  have hmterm :
      2 * ((m - 1) * (l * (l - 1) / 2)) ≤
        (m - 1) * (l * (l - 1)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_left (m - 1) htri)
  have hpoly :
      l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
          (m - 1) * (l * (l - 1)) <
        (l + 20 * (m + 1)) * (q - m) := by
    have hUsimp :
        l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
            (m - 1) * (l * (l - 1)) =
          l * q + m * (l * l) + 18 * m * l + 23 * l := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [Nat.cast_sub hqm.le, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ l)]
      ring
    have hmlsq := Nat.mul_le_mul_left m hlsq
    have hUupper :
        l * q + m * (l * l) + 18 * m * l + 23 * l ≤
          l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l := by
      omega
    rw [hUsimp]
    have hPalgebra :
        (l + 20 * (m + 1)) * (q - m) +
            (l * m + 20 * (m + 1) * m) =
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hqmsub]
    have hstrict :
        (l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l) +
            (l * m + 20 * (m + 1) * m) <
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hbudget]
    omega
  have hdouble :
      2 * (l * (((q - m) ⌈/⌉ 2) +
            ((l + 1) / 2 + 10 * (m + 1))) +
          (m - 1) * (l * (l - 1) / 2)) <
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) := by
    nlinarith only [hdterm, hJterm, hmterm, hpoly, hprodLower]
  nlinarith only [hdouble]

/-- All elementary side conditions for the square-root-scale choice of the
Stepanov parameters. -/
theorem stepanov_sqrt_parameters
    {q m : ℕ} (hm : 3 < m)
    (hq : 100 * (m + 1) * (Nat.sqrt q + 1) < q) :
    let l := Nat.sqrt q + 1
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    0 < d ∧ 0 < l ∧ l ≤ q ∧
      2 * (d - 1) + m < q ∧
      (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  have hqm : m < q := by nlinarith
  have hspos : 0 < Nat.sqrt q + 1 := by omega
  have hsle : Nat.sqrt q + 1 ≤ q := by
    have hscale : Nat.sqrt q + 1 ≤
        100 * (m + 1) * (Nat.sqrt q + 1) := by
      nlinarith
    exact hscale.trans (Nat.le_of_lt hq)
  have hlsq : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤
      q + 2 * (Nat.sqrt q + 1) + 1 := by
    have hs := Nat.sqrt_le q
    nlinarith
  have hdpos : 0 < (q - m) ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have : 2 ≤ q - m + 1 := by omega
    omega
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  refine ⟨hdpos, hspos, hsle, ?_, ?_⟩
  · omega
  · exact stepanov_constraint_dimension_bound hm hspos hlsq hq

/-- Equation (14) with every parameter instantiated at square-root scale.
This is the high-extension-degree estimate used in the
subsequent point-count argument. -/
theorem stepanov_point_set_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hqodd : Odd (p ^ n))
    (hlarge : 100 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((q - 1) / 2) = a).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  obtain ⟨hd, hl, hlq, hsize, hdim⟩ :=
    stepanov_sqrt_parameters hm hlarge
  exact stepanov_point_set_cardinality_bound hcard f a hf (by omega)
    hd hl hlq hqodd hsize hf0 hnsq hdim

/-- The elementary final simplification of the instantiated degree bound:
the raw equation-(14) right side gives a uniform square-root error. -/
theorem stepanov_raw_bound_to_sqrt
    {q m S : ℕ}
    (hm : 3 < m)
    (hlarge : 100 * (m + 1) * (Nat.sqrt q + 1) < q)
    (hraw : (Nat.sqrt q + 1) * S <
      m * ((Nat.sqrt q + 1) + ((q - 1) / 2)) +
        ((q - m) ⌈/⌉ 2) +
          (((Nat.sqrt q + 2) / 2 + 10 * (m + 1)) * q)) :
    S < (q + 1) / 2 + 40 * (m + 1) * (Nat.sqrt q + 1) := by
  let l := Nat.sqrt q + 1
  let d := (q - m) ⌈/⌉ 2
  let J := (l + 1) / 2 + 10 * (m + 1)
  have hqpos : 0 < q := by nlinarith
  have hlpos : 0 < l := by dsimp [l]; omega
  have hqm : m < q := by nlinarith
  have hsqrt : q < l * l := by
    dsimp [l]
    exact Nat.lt_succ_sqrt q
  have hdhi : 2 * d ≤ q - m + 1 := by
    dsimp [d]
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJhi : 2 * J ≤ l + 1 + 20 * (m + 1) := by
    dsimp [J]
    omega
  have hhalfm : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le _ _
  have hhalfLower : q ≤ 2 * ((q + 1) / 2) := by omega
  have hhalfLowerL := Nat.mul_le_mul_left l hhalfLower
  have hJhiq := Nat.mul_le_mul_right q hJhi
  have hsqrtM := Nat.mul_lt_mul_of_pos_left hsqrt
    (by positivity : 0 < 80 * (m + 1))
  have hRdouble :
      2 * (m * (l + ((q - 1) / 2)) + d + J * q) ≤
        2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q := by
    nlinarith only [hdhi, hJhiq, hhalfm]
  have hBdouble :
      l * q + 80 * (m + 1) * q ≤
        2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by
    have hleft : l * q ≤ 2 * l * ((q + 1) / 2) := by
      calc
        l * q ≤ l * (2 * ((q + 1) / 2)) := hhalfLowerL
        _ = 2 * l * ((q + 1) / 2) := by ring
    have hright : 80 * (m + 1) * q ≤
        80 * (m + 1) * (l * l) := hsqrtM.le
    calc
      l * q + 80 * (m + 1) * q ≤
          2 * l * ((q + 1) / 2) + 80 * (m + 1) * (l * l) :=
        Nat.add_le_add hleft hright
      _ = 2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by ring
  have hRtoB :
      2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q <
        l * q + 80 * (m + 1) * q := by
    have hlq : l ≤ q := by
      dsimp [l] at hlarge ⊢
      have : Nat.sqrt q + 1 ≤
          100 * (m + 1) * (Nat.sqrt q + 1) := by nlinarith
      exact this.trans (Nat.le_of_lt hlarge)
    have hmlq := Nat.mul_le_mul_left (2 * m) hlq
    have hmhalf : m * (q - 1) ≤ m * q :=
      Nat.mul_le_mul_left m (Nat.sub_le q 1)
    have hqsub : q - m + 1 ≤ q := by omega
    have hexpand :
        (l + 1 + 20 * (m + 1)) * q =
          l * q + (20 * m + 21) * q := by ring
    rw [hexpand]
    nlinarith only [hmlq, hmhalf, hqsub, hm]
  have htarget :
      m * (l + ((q - 1) / 2)) + d + J * q ≤
        l * ((q + 1) / 2 + 40 * (m + 1) * l) := by
    have hlarge' : 50 * (m + 1) * l < q := by
      dsimp [l] at hlarge ⊢
      nlinarith
    nlinarith only [hRdouble, hBdouble, hRtoB]
  exact (Nat.mul_lt_mul_left hlpos).mp (hraw.trans_le htarget)

end RML.ExpSum.Stepanov
end

-- rml.stepanov.curve_count
section
/-
# Counting points on a hyperelliptic curve

Relates points on `y² = f(x)` to quadratic-character sums and square/nonsquare fibers.
Compare Harcos (2015), equations (11)–(12), and Stepanov (1972).
-/

open scoped BigOperators
open Classical

namespace RML.ExpSum.Stepanov

open Polynomial

/-- The finite set of affine points on `y² = f(x)`. -/
noncomputable def hyperellipticAffinePointFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) : Finset (F × F) :=
  Finset.univ.filter fun z => z.2 ^ 2 = f.eval z.1

/-- Fiber decomposition of the affine point count. -/
theorem hyperellipticAffinePointFinset_card_fiber {F : Type*}
    [Field F] [Fintype F] (f : F[X]) :
    (hyperellipticAffinePointFinset f).card =
      ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card := by
  classical
  simp only [hyperellipticAffinePointFinset, Finset.card_filter,
    Fintype.sum_prod_type]

/-- The affine point count is `q + ∑ χ(f(x))`. -/
theorem hyperellipticAffinePoints_card {F : Type*}
    [Field F] [Fintype F] (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f.eval x) := by
  rw [hyperellipticAffinePointFinset_card_fiber]
  push_cast
  have hsqrt (x : F) :
      ((Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card : ℤ) =
        quadraticChar F (f.eval x) + 1 := by
    simpa only [Set.toFinset_setOf] using
      quadraticChar_card_sqrts hF (f.eval x)
  simp_rw [hsqrt]
  simp [Finset.sum_add_distrib, add_comm]

/-- Inputs on which the quadratic character has the specified integer value. -/
noncomputable def quadraticValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F :=
  Finset.univ.filter fun x => quadraticChar F (f.eval x) = a

/-- A quadratic-character sum is the number of square inputs minus the number
of nonsquare inputs. -/
theorem sum_quadraticChar_eq_card_one_sub_card_neg_one
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    ∑ x : F, quadraticChar F (f.eval x) =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  classical
  calc
    ∑ x : F, quadraticChar F (f.eval x) =
        ∑ x : F, (
          (if quadraticChar F (f.eval x) = 1 then (1 : ℤ) else 0) -
            (if quadraticChar F (f.eval x) = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rcases quadraticChar_isQuadratic F (f.eval x) with hzero | hsquare
      · simp [hzero]
      · rcases hsquare with hone | hneg
        · simp [hone]
        · simp [hneg]
    _ = (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
      have hind (a : ℤ) :
          (∑ x : F, if quadraticChar F (f.eval x) = a then (1 : ℤ) else 0) =
            ((quadraticValueFinset f a).card : ℤ) := by
        simpa only [quadraticValueFinset] using
          (Finset.sum_boole (R := ℤ)
            (fun x : F => quadraticChar F (f.eval x) = a) Finset.univ)
      rw [Finset.sum_sub_distrib, hind 1, hind (-1)]

/-- Exact square-versus-nonsquare form of the affine point-count defect,
equation (12) in the Stepanov proof. -/
theorem hyperellipticAffinePoint_defect_eq
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) - Fintype.card F =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  rw [hyperellipticAffinePoints_card hF f,
    sum_quadraticChar_eq_card_one_sub_card_neg_one f]
  ring

/-- Euler's criterion in the exact exponent convention used by the
Stepanov auxiliary polynomial. -/
theorem quadraticChar_eq_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = 1 ↔
      z ^ ((Fintype.card F - 1) / 2) = 1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp]
    · simp [hp]

/-- The nonsquare half of Euler's criterion in the Stepanov exponent
convention. -/
theorem quadraticChar_eq_neg_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = -1 ↔
      z ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    have hone : (1 : F) ≠ -1 :=
      (Ring.neg_one_ne_one_of_char_ne_two hF).symm
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp, hone]
    · have hn := Or.resolve_left (FiniteField.pow_dichotomy hF hz) hp
      simp [hn, Ring.neg_one_ne_one_of_char_ne_two hF]

/-- The union of the zero-character fiber and one prescribed character
fiber, denoted `N₀ + Nₐ` in the source. -/
noncomputable def quadraticZeroOrValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    quadraticChar F (f.eval x) = 0 ∨ quadraticChar F (f.eval x) = a

/-- The same source fiber in the power-value convention consumed by the
Stepanov auxiliary polynomial. -/
noncomputable def stepanovValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : F) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    f.eval x = 0 ∨ (f.eval x) ^ ((Fintype.card F - 1) / 2) = a

/-- The exact disjoint-cardinality decomposition `#(N₀ ∪ Nₐ)=N₀+Nₐ`. -/
theorem quadraticZeroOrValueFinset_card
    {F : Type*} [Field F] [Fintype F]
    (f : F[X]) {a : ℤ} (ha : a ≠ 0) :
    (quadraticZeroOrValueFinset f a).card =
      (quadraticValueFinset f 0).card +
        (quadraticValueFinset f a).card := by
  classical
  have hunion : quadraticZeroOrValueFinset f a =
      quadraticValueFinset f 0 ∪ quadraticValueFinset f a := by
    ext x
    simp only [quadraticZeroOrValueFinset, quadraticValueFinset,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  · intro x hx0 hxa
    simp only [quadraticValueFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx0 hxa
    exact ha (hxa.symm.trans hx0)

/-- Euler's criterion identifies the source `N₀+N₁` fiber with the
power-value set used in equation (14). -/
theorem quadraticZeroOrOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f 1 = stepanovValueFinset f 1 := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl (quadraticChar_eq_one_iff_pow_half hF hqodd _)

/-- The analogous Euler-criterion bridge for the `N₀+N₋₁` fiber. -/
theorem quadraticZeroOrNegOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f (-1) = stepanovValueFinset f (-1) := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl
    (quadraticChar_eq_neg_one_iff_pow_half hF hqodd _)

/-- The three quadratic-character fibers partition the finite field. -/
theorem quadraticValueFinset_card_partition
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    (quadraticValueFinset f 0).card +
      (quadraticValueFinset f 1).card +
        (quadraticValueFinset f (-1)).card = Fintype.card F := by
  classical
  let S0 := quadraticValueFinset f 0
  let S1 := quadraticValueFinset f 1
  let Sm := quadraticValueFinset f (-1)
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx0 hx1
    omega
  have h01m : Disjoint (S0 ∪ S1) Sm := by
    rw [Finset.disjoint_left]
    intro x hx01 hxm
    simp only [Finset.mem_union] at hx01
    simp only [S0, S1, Sm, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx01 hxm
    rcases hx01 with hx0 | hx1 <;> omega
  have hall : S0 ∪ S1 ∪ Sm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases quadraticChar_isQuadratic F (f.eval x) with h0 | hpm
    · left
      left
      simpa [S0, quadraticValueFinset] using h0
    · rcases hpm with h1 | hm
      · left
        right
        simpa [S1, quadraticValueFinset] using h1
      · right
        simpa [Sm, quadraticValueFinset] using hm
  rw [← Finset.card_univ, ← hall, Finset.card_union_of_disjoint h01m,
    Finset.card_union_of_disjoint h01]

end RML.ExpSum.Stepanov
end

-- rml.stepanov.defect
section
/-
# Square-root point-count estimates

Combines the auxiliary polynomial with Euler’s criterion to bound two combinations of
the curve’s point-count fibers. Reference: Harcos (2015), §5, equations (11)–(14);
Stepanov (1972).
-/

open Polynomial

namespace RML.ExpSum.Stepanov

/-- A polynomial of the form `h²-k` with `h'=-1`, nonzero `k`, and odd
characteristic is separable.  The proof supplies the Bézout identity
explicitly. -/
theorem separable_sq_sub_C_of_derivative_eq_neg_one
    {F : Type*} [Field F] (h : F[X]) (k : F)
    (hh : derivative h = -1) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) : (h ^ 2 - C k).Separable := by
  rw [separable_def']
  let A : F[X] := C (-k⁻¹)
  let B : F[X] := C (-(2 * k)⁻¹) * h
  refine ⟨A, B, ?_⟩
  have hk2 : (2 : F) * k ≠ 0 := mul_ne_zero h2 hk
  have hder : derivative (h ^ 2 - C k) = C (-2) * h := by
    rw [derivative_sub, derivative_pow, derivative_C, hh]
    simp only [Nat.cast_ofNat, pow_succ, pow_zero, sub_zero]
    simp [C_neg]
  rw [hder]
  dsimp [A, B]
  have hkinv : k⁻¹ * k = 1 := inv_mul_cancel₀ hk
  have hcoef : (-(2 * k)⁻¹) * (-2) = k⁻¹ := by
    field_simp
  have hneg : (-k⁻¹) * k = -1 := by rw [neg_mul, hkinv]
  calc
    C (-k⁻¹) * (h ^ 2 - C k) +
        C (-(2 * k)⁻¹) * h * (C (-2) * h) =
      C (-k⁻¹) * h ^ 2 - C ((-k⁻¹) * k) +
        C ((-(2 * k)⁻¹) * (-2)) * h ^ 2 := by
          rw [C_mul, C_mul]
          ring
    _ = C (-k⁻¹) * h ^ 2 - C (-1) + C k⁻¹ * h ^ 2 := by
      rw [hcoef, hneg]
    _ = 1 := by
      simp [C_neg]

/-- A separable polynomial of positive degree cannot be a nonzero scalar
times a square. -/
theorem not_isScalarSquare_of_separable
    {F : Type*} [Field F] (f : F[X])
    (hsep : f.Separable) (hdeg : 0 < f.natDegree) :
    ¬ IsScalarSquare f := by
  intro hs
  obtain ⟨c, hc, g, rfl⟩ := hs
  have hgunit : IsUnit g := by
    apply isUnit_of_self_mul_dvd_separable hsep
    refine ⟨C c, ?_⟩
    ring
  have hfun : IsUnit (C c * g ^ 2) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).mul
      (hgunit.pow 2)
  have hndeg := natDegree_eq_zero_of_isUnit hfun
  omega

/-- The raw one-sided Stepanov bound for `N₀+N₁`. -/
theorem stepanov_zero_or_one_raw_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f 1).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- The raw one-sided Stepanov bound for `N₀+N₋₁`. -/
theorem stepanov_zero_or_neg_one_raw_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f (-1)).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrNegOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (-1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₁` estimate. -/
theorem stepanov_zero_or_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f 1).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₋₁` estimate. -/
theorem stepanov_zero_or_neg_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f (-1)).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_neg_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Pure arithmetic form of the passage from the two one-sided estimates to
the square-versus-nonsquare defect. -/
theorem abs_character_fiber_defect_lt
    {q A B N0 N1 Nm E : ℕ}
    (hqodd : Odd q)
    (hpart : N0 + N1 + Nm = q)
    (hAeq : A = N0 + N1) (hBeq : B = N0 + Nm)
    (hA : A < (q + 1) / 2 + E)
    (hB : B < (q + 1) / 2 + E) :
    |(N1 : ℤ) - (Nm : ℤ)| < (2 * E + 1 : ℕ) := by
  obtain ⟨k, hk⟩ := hqodd
  by_cases hle : N1 ≤ Nm
  · rw [abs_of_nonpos]
    · push_cast
      omega
    · exact sub_nonpos.mpr (by exact_mod_cast hle)
  · rw [abs_of_pos]
    · push_cast
      omega
    · exact sub_pos.mpr (by exact_mod_cast (Nat.lt_of_not_ge hle))

/-- Uniform high-extension-field point-count estimate obtained from the two
Stepanov fibers.  Its constant is independent of the extension degree. -/
theorem stepanov_hyperelliptic_defect_high_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    |((hyperellipticAffinePointFinset f).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hcardZ : ((p ^ n : ℕ) : ℤ) = (Fintype.card F : ℤ) := by
    exact_mod_cast hcard.symm
  rw [hcardZ, hyperellipticAffinePoint_defect_eq hF]
  have hpart := quadraticValueFinset_card_partition f
  rw [hcard] at hpart
  have hAeq := quadraticZeroOrValueFinset_card f (by norm_num : (1 : ℤ) ≠ 0)
  have hBeq := quadraticZeroOrValueFinset_card f (by norm_num : (-1 : ℤ) ≠ 0)
  have hA := stepanov_zero_or_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have hB := stepanov_zero_or_neg_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have h := abs_character_fiber_defect_lt hqodd hpart hAeq hBeq hA hB
  have herr : 2 * (40 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1)) + 1 =
      80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 := by
    ring
  rw [herr] at h
  exact h

end RML.ExpSum.Stepanov
end

-- rml.stepanov.specialized_curve
section
/-
# The Artin–Schreier Kloosterman curve

Specializes the point-count argument to `y² = (x^p-x)²-4c` over finite extensions,
following Harcos (2015), equation (3).
-/

open Polynomial

namespace RML.ExpSum.Stepanov

/-- The additive Artin–Schreier polynomial `X^p-X`. -/
noncomputable def kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (GaloisField p n)[X] := X ^ p - X

/-- The affine curve polynomial occurring in Harcos equation (3). -/
noncomputable def kloostermanCurvePolynomial (p n : ℕ) [Fact p.Prime]
    (c : ZMod p) : (GaloisField p n)[X] :=
  (kloostermanArtinSchreier p n) ^ 2 -
    C (algebraMap (ZMod p) (GaloisField p n) (4 * c))

/-- The Artin–Schreier polynomial has derivative `-1`. -/
theorem derivative_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    derivative (kloostermanArtinSchreier p n) = -1 := by
  unfold kloostermanArtinSchreier
  rw [derivative_sub, derivative_X_pow, derivative_X]
  have hpzero : (p : GaloisField p n) = 0 := CharP.cast_eq_zero _ p
  rw [hpzero]
  simp

/-- The exact degree of `X^p-X`. -/
theorem natDegree_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (kloostermanArtinSchreier p n).natDegree = p := by
  unfold kloostermanArtinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow, natDegree_X]
    exact (show p.Prime from Fact.out).one_lt

/-- Harcos's curve polynomial has degree exactly `2p`. -/
theorem natDegree_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    (kloostermanCurvePolynomial p n c).natDegree = 2 * p := by
  unfold kloostermanCurvePolynomial
  rw [natDegree_sub_C, natDegree_pow,
    natDegree_kloostermanArtinSchreier]

/-- In odd prime characteristic, the scalar `4c` stays nonzero in every
finite extension whenever `c` is nonzero. -/
theorem map_four_mul_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    algebraMap (ZMod p) (GaloisField p n) (4 * c) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
  have hpne2 : p ≠ 2 := by omega
  have h4p : ¬ p ∣ 4 := by
    intro hd
    have hp2 : p ∣ 2 := by
      have hpow : p ∣ 2 ^ 2 := by
        simpa [pow_two] using hd
      exact hp.dvd_of_dvd_pow hpow
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  have h4z : (4 : ZMod p) ≠ 0 := by
    exact fun h => h4p ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp h)
  have h4c : (4 : ZMod p) * c ≠ 0 := mul_ne_zero h4z hc
  intro hz
  apply h4c
  apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
  simpa using hz

/-- The constant coefficient needed by the Stepanov construction is
nonzero. -/
theorem coeff_zero_kloostermanCurvePolynomial_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).coeff 0 ≠ 0 := by
  have hmap := map_four_mul_ne_zero p n hpodd c hc
  have hp0 : p ≠ 0 := (show p.Prime from Fact.out).ne_zero
  simpa [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    coeff_zero_eq_eval_zero, hp0] using neg_ne_zero.mpr hmap

/-- The curve polynomial is separable. -/
theorem separable_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).Separable := by
  apply separable_sq_sub_C_of_derivative_eq_neg_one
  · exact derivative_kloostermanArtinSchreier p n
  · exact map_four_mul_ne_zero p n hpodd c hc
  · intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq

/-- The separable positive-degree curve polynomial is not a scalar square,
which is the exact nondegeneracy hypothesis in Stepanov's theorem. -/
theorem not_isScalarSquare_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ¬ IsScalarSquare (kloostermanCurvePolynomial p n c) := by
  apply not_isScalarSquare_of_separable _
    (separable_kloostermanCurvePolynomial p n hpodd c hc)
  rw [natDegree_kloostermanCurvePolynomial]
  have hp : 0 < p := (show p.Prime from Fact.out).pos
  omega

/-- Uniform high-extension estimate for the exact curve in Harcos equation
(3).  The constant depends on `p` but not on the extension degree `n`. -/
theorem kloostermanCurve_defect_high_extension
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0)
    (hlarge : 100 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n) :
    letI := Fintype.ofFinite (GaloisField p n)
    |((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  let f := kloostermanCurvePolynomial p n c
  have hdeg : f.natDegree = 2 * p :=
    natDegree_kloostermanCurvePolynomial p n c
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    have hp : 0 < p := (show p.Prime from Fact.out).pos
    omega
  have hm : 3 < f.natDegree := by
    rw [hdeg]
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    omega
  have h := stepanov_hyperelliptic_defect_high_field hcard hpodd f hf hm
    (by simpa [hdeg] using hlarge)
    (coeff_zero_kloostermanCurvePolynomial_ne_zero p n hpodd c hc)
    (not_isScalarSquare_kloostermanCurvePolynomial p n hpodd c hc)
  simpa [f, hdeg] using h

end RML.ExpSum.Stepanov
end

-- rml.carlitz.dickson_finite_algebra
section
/-
# Finite-field and Dickson-polynomial algebra

The finite-field notation, elementary Kloosterman sums and Dickson-polynomial
identities used in the Carlitz recurrence. See Carlitz (1969) for the method.
-/

namespace RML.ExpSum.Dickson

open Polynomial

abbrev Fp (p : ℕ) := ZMod p
abbrev FpPoly (p : ℕ) := Polynomial (Fp p)

/-- Base-field one-parameter Kloosterman sum, in the the earlier application sign convention. -/
noncomputable def baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ :=
  ∑ x : Fp p,
    if x = 0 then 0 else
      ZMod.stdAddChar (x + t * x⁻¹)

/-- Carlitz's multiplicative polynomial weight, specialized to K(1,t).
It is only used on monic polynomials; the zero-constant case is extended by zero. -/
noncomputable def etaPoly
    (p : ℕ) [Fact p.Prime] (t : Fp p) (f : FpPoly p) : ℂ :=
  if h0 : f.coeff 0 = 0 then 0
  else ZMod.stdAddChar
    (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0))

lemma etaPoly_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    etaPoly p t 1 = 1 := by
  have h0 : (1 : FpPoly p).coeff 0 = 1 := by
    rw [Polynomial.coeff_one]
    norm_num
  have h1 : (1 : FpPoly p).coeff 1 = 0 := by
    rw [Polynomial.coeff_one]
    norm_num
  have hn : (1 : FpPoly p).nextCoeff = 0 := by
    simp [Polynomial.nextCoeff]
  rw [etaPoly, dif_neg (by simpa [h0])]
  rw [hn, h1, h0]
  simp

lemma etaPoly_mul_of_monic
    (p : ℕ) [Fact p.Prime] (t : Fp p)
    {f g : FpPoly p} (hf : f.Monic) (hg : g.Monic) :
    etaPoly p t (f * g) = etaPoly p t f * etaPoly p t g := by
  by_cases hf0 : f.coeff 0 = 0
  · have hfg0 : (f * g).coeff 0 = 0 := by
      rw [mul_coeff_zero, hf0, zero_mul]
    simp [etaPoly, hf0, hfg0]
  · by_cases hg0 : g.coeff 0 = 0
    · have hfg0 : (f * g).coeff 0 = 0 := by
        rw [mul_coeff_zero, hg0, mul_zero]
      simp [etaPoly, hg0, hfg0]
    · have hfg0 : (f * g).coeff 0 ≠ 0 := by
        rw [mul_coeff_zero]
        exact mul_ne_zero hf0 hg0
      rw [etaPoly, dif_neg hfg0,
        etaPoly, dif_neg hf0,
        etaPoly, dif_neg hg0]
      have harg :
          -(f * g).nextCoeff -
              t * ((f * g).coeff 1 / (f * g).coeff 0) =
            (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0)) +
            (-g.nextCoeff - t * (g.coeff 1 / g.coeff 0)) := by
        rw [hf.nextCoeff_mul hg, mul_coeff_zero, mul_coeff_one]
        field_simp [hf0, hg0]
        ring
      rw [harg, AddChar.map_add_eq_mul]

/-- Canonical monic polynomial with prescribed lower coefficients. -/
noncomputable def monicFromCoeffs
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) : FpPoly p :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

lemma monicFromCoeffs_monic
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).Monic := by
  unfold monicFromCoeffs
  apply (monic_X_pow n).add_of_left
  simpa [degree_X_pow] using
    (degree_sum_fin_lt (fun i : Fin n => a i))

/-- The degree-n coefficient sum in the Carlitz L-polynomial. -/
noncomputable def A
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) : ℂ :=
  ∑ a : Fin n → Fp p, etaPoly p t (monicFromCoeffs p n a)

/-- Degree one coefficient is the base Kloosterman sum. -/
theorem A_one_eq_K
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 1 = baseKloosterman p t := by
  unfold A baseKloosterman monicFromCoeffs
  simp only [Fin.sum_univ_one]
  let e1 : (Fin 1 → Fp p) ≃ Fp p := Equiv.funUnique (Fin 1) (Fp p)
  let e : (Fin 1 → Fp p) ≃ Fp p := e1.trans (Equiv.neg (Fp p))
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (X ^ 1 + C (a 0) * X ^ 0) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  simp only [pow_one, pow_zero, mul_one]
  change etaPoly p t (X + C (a 0)) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  change etaPoly p t (X + C (a 0)) =
    if -a 0 = 0 then 0 else ZMod.stdAddChar (-a 0 + t * (-a 0)⁻¹)
  by_cases ha : a 0 = 0
  · simp [etaPoly, ha, Polynomial.nextCoeff]
  · have hna : -a 0 ≠ 0 := neg_ne_zero.mpr ha
    simp [etaPoly, ha, hna, Polynomial.nextCoeff]
    congr 2
    field_simp [ha]
    ring

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

theorem A_zero_eq_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 0 = 1 := by
  unfold A monicFromCoeffs
  simp [etaPoly_one]

noncomputable def monicQuadratic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) : FpPoly p :=
  X ^ 2 + C b * X + C c

lemma monicQuadratic_monic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).Monic := by
  unfold monicQuadratic
  rw [add_assoc]
  apply (monic_X_pow 2).add_of_left
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
  · exact degree_C_le.trans_lt (by norm_num)

lemma monicQuadratic_coeff_zero
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 0 = c := by
  simp [monicQuadratic]

lemma monicQuadratic_coeff_one
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 1 = b := by
  simp [monicQuadratic]

lemma monicQuadratic_nextCoeff
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).nextCoeff = b := by
  have hdegD : (monicQuadratic b c).degree = (2 : WithBot ℕ) := by
    unfold monicQuadratic
    rw [add_assoc, degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
      · exact degree_C_le.trans_lt (by norm_num)
  have hdeg : (monicQuadratic b c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some hdegD
  simp [Polynomial.nextCoeff, hdeg, monicQuadratic_coeff_one]

lemma etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] (t b c : Fp p) :
    etaPoly p t (monicQuadratic b c) =
      if c = 0 then 0
      else ZMod.stdAddChar (-(1 + t / c) * b) := by
  rw [etaPoly]
  rw [monicQuadratic_coeff_zero, monicQuadratic_coeff_one,
    monicQuadratic_nextCoeff]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]
    congr 2
    field_simp [hc]
    ring

lemma sum_etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] {t c : Fp p} (ht : t ≠ 0) :
    (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      if c = -t then (p : ℂ) else 0 := by
  by_cases hc0 : c = 0
  · have hcnt : c ≠ -t := by
      intro h
      apply ht
      exact neg_eq_zero.mp (h.symm.trans hc0)
    rw [if_neg hcnt]
    simp [etaPoly_monicQuadratic, hc0]
  · rw [show (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      ∑ b : Fp p, ZMod.stdAddChar (-(1 + t / c) * b) by
        apply Fintype.sum_congr
        intro b
        rw [etaPoly_monicQuadratic]
        simp [hc0]]
    by_cases hct : c = -t
    · subst c
      have ht0 : (-t : Fp p) ≠ 0 := neg_ne_zero.mpr ht
      have hcoef : -(1 + t / (-t)) = (0 : Fp p) := by
        have hdiv : t / (-t) = (-1 : Fp p) := by
          field_simp [ht]
        rw [hdiv]
        ring
      simp [hcoef, ZMod.card]
    · have hcoef : -(1 + t / c) ≠ (0 : Fp p) := by
        intro hz
        have hz' : 1 + t / c = 0 := neg_eq_zero.mp hz
        have : c = -t := by
          field_simp [hc0] at hz'
          linear_combination hz'
        exact hct this
      have hnontriv :
          ZMod.stdAddChar.mulShift (-(1 + t / c)) ≠ 1 :=
        ZMod.isPrimitive_stdAddChar p hcoef
      have hsum :=
        AddChar.sum_eq_zero_of_ne_one
          (R := Fp p) (R' := ℂ) hnontriv
      rw [if_neg hct]
      simpa [AddChar.mulShift_apply] using hsum

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

noncomputable def finTwoCoeffEquiv
    (p : ℕ) [Fact p.Prime] :
    (Fin 2 → Fp p) ≃ (Fp p × Fp p) :=
  (Fin.consEquiv (fun _ : Fin 2 => Fp p)).symm |>.trans
    (Equiv.prodCongr (Equiv.refl (Fp p)) (Equiv.funUnique (Fin 1) (Fp p)))

lemma finTwoCoeffEquiv_apply
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    finTwoCoeffEquiv p a = (a 0, a 1) := by
  rfl

lemma monicFromCoeffs_two
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    monicFromCoeffs p 2 a = monicQuadratic (a 1) (a 0) := by
  unfold monicFromCoeffs monicQuadratic
  rw [Fin.sum_univ_two]
  norm_num
  ring

theorem A_two_eq_card
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    A p t 2 = (p : ℂ) := by
  unfold A
  let e := finTwoCoeffEquiv p
  calc
    (∑ a : Fin 2 → Fp p, etaPoly p t (monicFromCoeffs p 2 a)) =
        ∑ z : Fp p × Fp p, etaPoly p t (monicQuadratic z.2 z.1) := by
          apply Fintype.sum_equiv e
          intro a
          rw [monicFromCoeffs_two, finTwoCoeffEquiv_apply]
    _ = ∑ c : Fp p, ∑ b : Fp p, etaPoly p t (monicQuadratic b c) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ c : Fp p, if c = -t then (p : ℂ) else 0 := by
          apply Fintype.sum_congr
          intro c
          exact sum_etaPoly_monicQuadratic p ht
    _ = (p : ℂ) := by
          simpa using
            (Fintype.sum_ite_eq' (-t : Fp p) (fun _ : Fp p => (p : ℂ)))

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

lemma coeff_fintype_sum
    {R ι : Type*} [Semiring R] [Fintype ι]
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i : ι, f i).coeff j = ∑ i : ι, (f i).coeff j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma monicFromCoeffs_degree
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).degree = n := by
  unfold monicFromCoeffs
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · rw [degree_X_pow]
    exact degree_sum_fin_lt a

lemma monicFromCoeffs_coeff_lt
    (p n j : ℕ) [Fact p.Prime] (hj : j < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).coeff j = a ⟨j, hj⟩ := by
  unfold monicFromCoeffs
  rw [coeff_add, coeff_X_pow]
  rw [if_neg (Nat.ne_of_lt hj)]
  rw [zero_add, coeff_fintype_sum]
  simp_rw [coeff_C_mul_X_pow]
  let idx : Fin n := ⟨j, hj⟩
  calc
    (∑ x : Fin n, if j = (x : ℕ) then a x else 0) =
        ∑ x : Fin n, if x = idx then a x else 0 := by
          apply Fintype.sum_congr
          intro x
          by_cases h : x = idx
          · subst x
            simp [idx]
          · have hv : j ≠ (x : ℕ) := by
              intro heq
              apply h
              apply Fin.ext
              exact heq.symm
            simp [h, hv]
    _ = a idx := Fintype.sum_ite_eq' idx a
    _ = a ⟨j, hj⟩ := rfl

noncomputable def lastIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn (by norm_num)⟩

lemma monicFromCoeffs_nextCoeff
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).nextCoeff = a (lastIndex n hn) := by
  have hd : (monicFromCoeffs p n a).natDegree = n :=
    natDegree_eq_of_degree_eq_some (monicFromCoeffs_degree p n a)
  rw [Polynomial.nextCoeff, hd, if_neg hn.ne']
  exact monicFromCoeffs_coeff_lt p n (n - 1)
    (Nat.sub_lt hn (by norm_num)) a

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

noncomputable def shiftLastEquiv
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p) :
    (Fin n → Fp p) ≃ (Fin n → Fp p) where
  toFun a i :=
    if i = lastIndex n hn then a i + u else a i
  invFun a i :=
    if i = lastIndex n hn then a i - u else a i
  left_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]
  right_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]

lemma shiftLastEquiv_at_last
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n hn u a (lastIndex n hn) =
      a (lastIndex n hn) + u := by
  simp [shiftLastEquiv]

lemma shiftLastEquiv_at_zero
    (p n : ℕ) [Fact p.Prime] (hn2 : 2 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn2) u a
        ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ =
      a ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have hne :
      (⟨0, hn⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hn, hne]

lemma shiftLastEquiv_at_one
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a
        ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ =
      a ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  have hne :
      (⟨1, by omega⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hn, hne]

lemma etaPoly_shiftLast
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n)
    (t u : Fp p) (a : Fin n → Fp p) :
    etaPoly p t
        (monicFromCoeffs p n
          (shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a)) =
      ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a) := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let sh := shiftLastEquiv p n hn u a
  have h0lt : 0 < n := hn
  have h1lt : 1 < n := by omega
  have hsh0 : sh ⟨0, h0lt⟩ = a ⟨0, h0lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_zero p n (by omega) u a
  have hsh1 : sh ⟨1, h1lt⟩ = a ⟨1, h1lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_one p n hn3 u a
  have hshL :
      sh (lastIndex n hn) = a (lastIndex n hn) + u := by
    dsimp [sh]
    exact shiftLastEquiv_at_last p n hn u a
  have hc0 :
      (monicFromCoeffs p n sh).coeff 0 =
        (monicFromCoeffs p n a).coeff 0 := by
    rw [monicFromCoeffs_coeff_lt p n 0 h0lt,
      monicFromCoeffs_coeff_lt p n 0 h0lt, hsh0]
  have hc1 :
      (monicFromCoeffs p n sh).coeff 1 =
        (monicFromCoeffs p n a).coeff 1 := by
    rw [monicFromCoeffs_coeff_lt p n 1 h1lt,
      monicFromCoeffs_coeff_lt p n 1 h1lt, hsh1]
  have hnxt :
      (monicFromCoeffs p n sh).nextCoeff =
        (monicFromCoeffs p n a).nextCoeff + u := by
    rw [monicFromCoeffs_nextCoeff p n hn sh,
      monicFromCoeffs_nextCoeff p n hn a, hshL]
  change etaPoly p t (monicFromCoeffs p n sh) =
    ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a)
  by_cases hzero : (monicFromCoeffs p n a).coeff 0 = 0
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 = 0 := by
      rwa [hc0]
    simp [etaPoly, hzero, hzero']
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 ≠ 0 := by
      rwa [hc0]
    rw [etaPoly, dif_neg hzero', etaPoly, dif_neg hzero]
    rw [hnxt, hc1, hc0]
    have harg :
        (-( (monicFromCoeffs p n a).nextCoeff + u) -
            t * ((monicFromCoeffs p n a).coeff 1 /
              (monicFromCoeffs p n a).coeff 0)) =
          -u +
            (-(monicFromCoeffs p n a).nextCoeff -
              t * ((monicFromCoeffs p n a).coeff 1 /
                (monicFromCoeffs p n a).coeff 0)) := by
      ring
    rw [harg, AddChar.map_add_eq_mul]

theorem A_eq_zero_of_three_le
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (t : Fp p) :
    A p t n = 0 := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let e := shiftLastEquiv p n hn (1 : Fp p)
  let S : ℂ := A p t n
  have hperm :
      (∑ a : Fin n → Fp p,
        etaPoly p t (monicFromCoeffs p n (e a))) = S := by
    unfold S A
    exact Equiv.sum_comp e
      (fun a : Fin n → Fp p => etaPoly p t (monicFromCoeffs p n a))
  have hphase :
      S = ZMod.stdAddChar (-1 : Fp p) * S := by
    calc
      S = ∑ a : Fin n → Fp p,
          etaPoly p t (monicFromCoeffs p n (e a)) := hperm.symm
      _ = ∑ a : Fin n → Fp p,
          ZMod.stdAddChar (-1 : Fp p) *
            etaPoly p t (monicFromCoeffs p n a) := by
            apply Fintype.sum_congr
            intro a
            exact etaPoly_shiftLast p n hn3 t 1 a
      _ = ZMod.stdAddChar (-1 : Fp p) *
          (∑ a : Fin n → Fp p,
            etaPoly p t (monicFromCoeffs p n a)) := by
            rw [Finset.mul_sum]
      _ = ZMod.stdAddChar (-1 : Fp p) * S := rfl
  have hne : ZMod.stdAddChar (-1 : Fp p) ≠ 1 := by
    intro h
    have hz :
        (-1 : Fp p) = 0 :=
      ((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (-1)).mp h
    simpa using hz
  have hzero :
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S = 0 := by
    calc
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S =
          ZMod.stdAddChar (-1 : Fp p) * S - S := by ring
      _ = 0 := by rw [← hphase, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end RML.ExpSum.Dickson

namespace RML.ExpSum.Dickson

open Polynomial

theorem dickson_one_eval_add_of_mul
    {R : Type*} [CommRing R] (x y a : R) (hxy : x * y = a) :
    ∀ n : ℕ, (Polynomial.dickson 1 a n).eval (x + y) = x ^ n + y ^ n
  | 0 => by norm_num [Polynomial.dickson_zero]
  | 1 => by simp [Polynomial.dickson_one]
  | n + 2 => by
      rw [Polynomial.dickson_add_two, eval_sub, eval_mul, eval_X]
      simp only [eval_mul, eval_C]
      rw [dickson_one_eval_add_of_mul x y a hxy (n + 1),
        dickson_one_eval_add_of_mul x y a hxy n]
      rw [← hxy]
      simp only [pow_succ]
      ring

end RML.ExpSum.Dickson
end

-- rml.carlitz.factor_data
section
/-
# Monic factorization data

Encodes monic polynomial factorizations as finite data for Carlitz-type generating
identities (Carlitz 1969).
-/

namespace RML.ExpSum.Carlitz

open Polynomial
open UniqueFactorizationMonoid

abbrev FpPoly (p : ℕ) := Polynomial (ZMod p)

def MonicDeg (p n : ℕ) [Fact p.Prime] :=
  {f : FpPoly p // f.Monic ∧ f.natDegree = n}

def FactorData (p n : ℕ) [Fact p.Prime] :=
  {s : Multiset (FpPoly p) //
    (∀ q ∈ s, Irreducible q ∧ q.Monic) ∧
    (s.map Polynomial.natDegree).sum = n}

noncomputable def factorDataOf
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → FactorData p n := by
  intro f
  let s := normalizedFactors f.1
  have hfac : ∀ q ∈ s, Irreducible q ∧ q.Monic := by
    intro q hq
    refine ⟨irreducible_of_normalized_factor q hq, ?_⟩
    have hnorm := normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  refine ⟨s, hfac, ?_⟩
  have hprod :
      s.prod = f.1 := by
    dsimp [s]
    rw [prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  calc
    (s.map Polynomial.natDegree).sum =
        s.prod.natDegree := by
          symm
          exact natDegree_multiset_prod_of_monic s
            (fun q hq => (hfac q hq).2)
    _ = f.1.natDegree := by rw [hprod]
    _ = n := f.2.2

noncomputable def monicDegOfFactorData
    (p n : ℕ) [Fact p.Prime] :
    FactorData p n → MonicDeg p n := by
  intro s
  have hmonic : ∀ q ∈ s.1, q.Monic :=
    fun q hq => (s.2.1 q hq).2
  refine ⟨s.1.prod, ?_, ?_⟩
  · simpa using
      (monic_multiset_prod_of_monic s.1 (fun q => q) hmonic)
  · rw [natDegree_multiset_prod_of_monic s.1 hmonic]
    exact s.2.2

theorem factorData_left_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    monicDegOfFactorData p n (factorDataOf p n f) = f := by
  apply Subtype.ext
  change (normalizedFactors f.1).prod = f.1
  rw [prod_normalizedFactors_eq f.2.1.ne_zero,
    f.2.1.normalize_eq_self]

theorem factorData_right_inv
    (p n : ℕ) [Fact p.Prime] (s : FactorData p n) :
    factorDataOf p n (monicDegOfFactorData p n s) = s := by
  apply Subtype.ext
  change normalizedFactors s.1.prod = s.1
  rw [normalizedFactors_prod_eq s.1 (fun q hq => (s.2.1 q hq).1)]
  calc
    s.1.map normalize = s.1.map id := by
      apply Multiset.map_congr rfl
      intro q hq
      exact (s.2.1 q hq).2.normalize_eq_self
    _ = s.1 := Multiset.map_id _

noncomputable def monicFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n ≃ FactorData p n where
  toFun := factorDataOf p n
  invFun := monicDegOfFactorData p n
  left_inv := factorData_left_inv p n
  right_inv := factorData_right_inv p n

end RML.ExpSum.Carlitz
end

-- rml.carlitz.coeff_equiv
section
/-
# Coefficients of monic polynomials

Equivalences between coefficient vectors and monic polynomials used in the Carlitz
factorization. The coefficient algebra is proved here.
-/

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

noncomputable def coeffVectorToMonic
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) → MonicDeg p n := by
  intro a
  refine ⟨monicFromCoeffs p n a, monicFromCoeffs_monic p n a, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (monicFromCoeffs_degree p n a)

noncomputable def monicToCoeffVector
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → (Fin n → ZMod p) :=
  fun f i => f.1.coeff i

theorem coeffVector_left_inv
    (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) :
    monicToCoeffVector p n (coeffVectorToMonic p n a) = a := by
  funext i
  exact monicFromCoeffs_coeff_lt p n i.1 i.2 a

theorem coeffVector_right_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    coeffVectorToMonic p n (monicToCoeffVector p n f) = f := by
  apply Subtype.ext
  let g := monicFromCoeffs p n (monicToCoeffVector p n f)
  have hgMonic : g.Monic := monicFromCoeffs_monic p n _
  have hgDeg : g.natDegree = n :=
    natDegree_eq_of_degree_eq_some
      (monicFromCoeffs_degree p n (monicToCoeffVector p n f))
  change g = f.1
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · change g.coeff k = f.1.coeff k
    simpa [g, monicToCoeffVector] using
      (monicFromCoeffs_coeff_lt p n k hk (monicToCoeffVector p n f))
  · have hnk : n ≤ k := Nat.le_of_not_gt hk
    by_cases hEq : k = n
    · subst k
      have hfTop : f.1.coeff n = 1 := by
        calc
          f.1.coeff n = f.1.leadingCoeff := by
            rw [Polynomial.leadingCoeff, f.2.2]
          _ = 1 := f.2.1
      have hgTop : g.coeff n = 1 := by
        calc
          g.coeff n = g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hgDeg]
          _ = 1 := hgMonic
      exact hgTop.trans hfTop.symm
    · have hlt : n < k := lt_of_le_of_ne hnk (Ne.symm hEq)
      have hf0 : f.1.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [f.2.2] using hlt)
      have hg0 : g.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [hgDeg] using hlt)
      exact hg0.trans hf0.symm

noncomputable def coeffVectorEquivMonicDeg
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ MonicDeg p n where
  toFun := coeffVectorToMonic p n
  invFun := monicToCoeffVector p n
  left_inv := coeffVector_left_inv p n
  right_inv := coeffVector_right_inv p n

end RML.ExpSum.Carlitz
end

-- rml.carlitz.factor_weight
section
/-
# Multiplicative polynomial weights

Relates multiplicative polynomial weights to factorization data in the Carlitz (1969)
extension-sum construction.
-/

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

theorem etaPoly_multiset_prod_of_monic
    (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : Multiset (Polynomial (ZMod p)))
    (hs : ∀ f ∈ s, f.Monic) :
    etaPoly p t s.prod =
      (s.map (etaPoly p t)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [etaPoly_one]
  | @cons f s ih =>
      have hf : f.Monic := hs f (Multiset.mem_cons_self _ _)
      have hs' : ∀ g ∈ s, g.Monic :=
        fun g hg => hs g (Multiset.mem_cons_of_mem hg)
      have hprod : s.prod.Monic := by
        simpa using
          (monic_multiset_prod_of_monic s (fun g => g) hs')
      rw [Multiset.prod_cons, etaPoly_mul_of_monic p t hf hprod,
        Multiset.map_cons, Multiset.prod_cons, ih hs']

noncomputable def factorWeight
    (p : ℕ) [Fact p.Prime] (t : ZMod p) {n : ℕ}
    (s : FactorData p n) : ℂ :=
  (s.1.map (etaPoly p t)).prod

theorem etaPoly_eq_factorWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (f : MonicDeg p n) :
    etaPoly p t f.1 =
      factorWeight p t (factorDataOf p n f) := by
  let s := UniqueFactorizationMonoid.normalizedFactors f.1
  have hmonic : ∀ q ∈ s, q.Monic := by
    intro q hq
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  have hprod : s.prod = f.1 := by
    dsimp [s]
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  unfold factorWeight
  have hval :
      (factorDataOf p n f).1 =
        UniqueFactorizationMonoid.normalizedFactors f.1 := by
    rfl
  rw [hval]
  change etaPoly p t f.1 =
    ((UniqueFactorizationMonoid.normalizedFactors f.1).map
      (etaPoly p t)).prod
  calc
    etaPoly p t f.1 = etaPoly p t s.prod := by
      exact congrArg (etaPoly p t) hprod.symm
    _ = (s.map (etaPoly p t)).prod :=
      etaPoly_multiset_prod_of_monic p t s hmonic
    _ = ((UniqueFactorizationMonoid.normalizedFactors f.1).map
          (etaPoly p t)).prod := by
      rfl

noncomputable def coeffFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ FactorData p n :=
  (coeffVectorEquivMonicDeg p n).trans (monicFactorEquiv p n)

theorem A_eq_factorData_sum
    (p : ℕ) [Fact p.Prime] (t : ZMod p) (n : ℕ) :
    A p t n =
      letI : Fintype (FactorData p n) :=
        Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)
      ∑ s : FactorData p n, factorWeight p t s := by
  classical
  let e := coeffFactorEquiv p n
  letI : Fintype (FactorData p n) :=
    Fintype.ofEquiv (Fin n → ZMod p) e
  unfold A
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (monicFromCoeffs p n a) =
    factorWeight p t
      (factorDataOf p n (coeffVectorToMonic p n a))
  exact etaPoly_eq_factorWeight p n t
    (coeffVectorToMonic p n a)

end RML.ExpSum.Carlitz
end

-- rml.weil.prime_foundation
section
/-
# Prime Kloosterman sums and normalization

Additive-character conventions and elementary identities for the classical prime sums.
References: Weil (1948); Harcos (2015), equation (1).
-/

namespace RML.ExpSum.Weil

noncomputable def kloostermanSumPrime (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then 0 else ZMod.stdAddChar (b * x + a * x⁻¹)

noncomputable def zmodInvEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃ ZMod p where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv

lemma kloostermanSumPrime_zero_left (p : ℕ) [Fact p.Prime]
    (b : ZMod p) (hb : b ≠ 0) :
    kloostermanSumPrime p 0 b = -1 := by
  unfold kloostermanSumPrime
  rw [← gaussSum_one_left (ψ := (ZMod.stdAddChar (N := p)).mulShift b)]
  · rw [gaussSum]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h0 : x = 0
    · subst x
      simp [MulChar.map_zero]
    · have hxunit : IsUnit x := isUnit_iff_ne_zero.mpr h0
      simp [h0, AddChar.mulShift_apply, MulChar.one_apply hxunit]
  · intro h
    have hp : (ZMod.stdAddChar (N := p)).IsPrimitive :=
      ZMod.isPrimitive_stdAddChar p
    exact hp hb h

lemma kloostermanSumPrime_comm (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) :
    kloostermanSumPrime p a b = kloostermanSumPrime p b a := by
  unfold kloostermanSumPrime
  apply Fintype.sum_equiv (zmodInvEquiv p)
  intro x
  by_cases h0 : x = 0
  · subst x
    simp [zmodInvEquiv]
  · have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero h0
    simp [zmodInvEquiv, h0, hinv0, add_comm]

lemma kloostermanSumPrime_zero_right (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    kloostermanSumPrime p a 0 = -1 := by
  rw [kloostermanSumPrime_comm]
  exact kloostermanSumPrime_zero_left p a ha

lemma kloostermanSumPrime_zero_zero (p : ℕ) [Fact p.Prime] :
    kloostermanSumPrime p 0 0 = (p : ℂ) - 1 := by
  unfold kloostermanSumPrime
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one]
  have hone :
      (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) = 1 := by
    exact Fintype.sum_ite_eq' 0 (fun _ : ZMod p => (1 : ℂ))
  calc
    (∑ x : ZMod p, if x = 0 then 0 else (1 : ℂ)) =
        ∑ x : ZMod p, ((1 : ℂ) - if x = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h0 : x = 0 <;> simp [h0]
    _ = (∑ _x : ZMod p, (1 : ℂ)) -
        (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) := by
          rw [Finset.sum_sub_distrib]
    _ = (p : ℂ) - 1 := by
          rw [hone]
          simp

def PrimeNondegenerateWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    a ≠ 0 → b ≠ 0 →
      ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p

/-- Classical prime Kloosterman sum in conventional coefficient order:
    S(m,n;p) = ∑_{x mod p, x ≠ 0} e_p(m x + n x⁻¹).
This matches Weil (1948), up to the standard additive-character notation. -/
noncomputable def weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (m n : ZMod p) : ℂ :=
  ∑ x : ZMod p,
    if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)

/-- Exact normalization bridge: the prime sum agrees with the classical
Kloosterman sum with the two coefficients named in the opposite order. -/
theorem kloostermanSumPrime_eq_weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    kloostermanSumPrime p a b = weilKloostermanPrime p b a := by
  rfl

/-- Classical prime Kloosterman–Weil bound in conventional coefficient order.
This proposition is proved in `rml.weil.prime_kloosterman` using a
Carlitz recurrence and a Stepanov point-count estimate.

Source: André Weil, "On Some Exponential Sums",
Proc. Natl. Acad. Sci. U.S.A. 34 (1948), 204-207,
DOI 10.1073/pnas.34.5.204. -/
def Weil1948PrimeKloostermanBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m n : ZMod p),
    m ≠ 0 → n ≠ 0 →
      ‖weilKloostermanPrime p m n‖ ≤ 2 * Real.sqrt p

/-- The nondegenerate formulation and the classical Weil statement are exactly
equivalent; there is no remaining normalization or convention gap. -/
theorem primeNondegenerateWeil_iff_weil1948 :
    PrimeNondegenerateWeil ↔ Weil1948PrimeKloostermanBound := by
  constructor
  · intro h p _ m n hm hn
    rw [← kloostermanSumPrime_eq_weilKloostermanPrime p n m]
    exact h p n m hn hm
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_eq_weilKloostermanPrime]
    exact h p b a hb ha

/-- Elementary nonzero scaling reduction:
for nonzero m,n mod p, K_p(n,m) = K_p(m*n,1), equivalently in the
source-normalized order S(m,n;p) = S(1,m*n;p). -/
theorem weilKloostermanPrime_scaling
    (p : ℕ) [Fact p.Prime] (m n : ZMod p)
    (hm : m ≠ 0) :
    weilKloostermanPrime p m n =
      weilKloostermanPrime p 1 (m * n) := by
  unfold weilKloostermanPrime
  let e : ZMod p ≃ ZMod p :=
    Equiv.mulLeft₀ m hm
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = 0
  · subst x
    simp [e, Equiv.mulLeft₀]
  · have hmx : m * x ≠ 0 := mul_ne_zero hm hx
    have hminv : m * m⁻¹ = (1 : ZMod p) := mul_inv_cancel₀ hm
    change
      (if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)) =
      (if m * x = 0 then 0
       else ZMod.stdAddChar (1 * (m * x) + (m * n) * (m * x)⁻¹))
    rw [if_neg hx, if_neg hmx, one_mul, mul_inv_rev]
    congr 2
    calc
      n * x⁻¹ = (n * x⁻¹) * 1 := by rw [mul_one]
      _ = (n * x⁻¹) * (m * m⁻¹) := by rw [hminv]
      _ = m * n * (x⁻¹ * m⁻¹) := by ac_rfl

theorem kloostermanSumPrime_scaling
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hb : b ≠ 0) :
    kloostermanSumPrime p a b =
      kloostermanSumPrime p (b * a) 1 := by
  rw [kloostermanSumPrime_eq_weilKloostermanPrime]
  rw [weilKloostermanPrime_scaling p b a hb]
  rfl

def OneParameterPrimeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
    a ≠ 0 →
      ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p

theorem primeNondegenerateWeil_iff_oneParameter :
    PrimeNondegenerateWeil ↔ OneParameterPrimeWeil := by
  constructor
  · intro h p _ a ha
    exact h p a 1 ha one_ne_zero
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_scaling p a b hb]
    exact h p (b * a) (mul_ne_zero hb ha)

end RML.ExpSum.Weil
end

-- rml.carlitz.extension_defs
section
/-
# Extension-field Kloosterman sums

Defines additive characters, trace maps and sums over finite extensions. Compare
Carlitz (1969), equations (2.8)–(2.13); the exact Lean normalization is specified by
the definitions below.
-/

namespace RML.ExpSum.Carlitz

abbrev Fp (p : ℕ) := ZMod p
abbrev Ext (p n : ℕ) [Fact p.Prime] [NeZero n] := GaloisField p n

/-- Canonical additive character on the chosen degree-n extension:
the base standard additive character composed with algebra trace. -/
noncomputable def psiExt
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    AddChar (Ext p n) ℂ where
  toFun x := ZMod.stdAddChar (Algebra.trace (Fp p) (Ext p n) x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, AddChar.map_add_eq_mul]

/-- Carlitz extension-field Kloosterman sum in prime-modulus argument/sign convention. -/
noncomputable def Kext
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  exact ∑ x : Ext p n,
    if x = 0 then 0
    else psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)

/-- Canonical degree-one change of variables from the base field. -/
noncomputable def degreeOneEquiv
    (p : ℕ) [Fact p.Prime] :
    Fp p ≃ₐ[Fp p] Ext p 1 :=
  (GaloisField.equivZmodP p).symm

lemma trace_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    Algebra.trace (Fp p) (Ext p 1) (degreeOneEquiv p x) = x := by
  rw [Algebra.trace_eq_of_algEquiv (degreeOneEquiv p) x]
  exact Algebra.trace_self_apply x

lemma psiExt_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    psiExt p 1 (degreeOneEquiv p x) = ZMod.stdAddChar x := by
  simp [psiExt, trace_degreeOneEquiv]

theorem Kext_one_eq_kloostermanSumPrime
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kext p 1 t = RML.ExpSum.Weil.kloostermanSumPrime p t 1 := by
  classical
  letI := Fintype.ofFinite (Ext p 1)
  let e := degreeOneEquiv p
  unfold Kext RML.ExpSum.Weil.kloostermanSumPrime
  symm
  refine Fintype.sum_equiv e.toEquiv
    (fun x : Fp p =>
      if x = 0 then (0 : ℂ) else
        ZMod.stdAddChar (1 * x + t * x⁻¹))
    (fun y : Ext p 1 =>
      if y = 0 then (0 : ℂ) else
        psiExt p 1 (y + algebraMap (Fp p) (Ext p 1) t * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [e, degreeOneEquiv]
  · have hex : e.toEquiv x ≠ 0 := by
      simpa using ((map_ne_zero e).2 hx)
    simp only [if_neg hx, if_neg hex]
    change ZMod.stdAddChar (1 * x + t * x⁻¹) =
      psiExt p 1
        (e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹)
    have het :
        e t = algebraMap (Fp p) (Ext p 1) t := by
      simpa using e.commutes t
    have harg :
        e (x + t * x⁻¹) =
          e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹ := by
      rw [map_add, map_mul, map_inv₀, het]
    rw [← harg, psiExt_degreeOneEquiv]
    simp

end RML.ExpSum.Carlitz
end

-- rml.carlitz.minpoly_inverse
section
/-
# Minimal polynomials and inverse sums

Minimal-polynomial identities used to express inverse terms in extension-field
Kloosterman sums (Carlitz 1969).
-/

namespace RML.ExpSum.Carlitz

open Polynomial

lemma minpoly_coeff_zero_ne_zero_of_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x).coeff 0 ≠ 0 := by
  intro h0
  have hXd : (X : Polynomial K) ∣ minpoly K x :=
    Polynomial.X_dvd_iff.mpr h0
  have hminIrred : Irreducible (minpoly K x) :=
    minpoly.irreducible (IsIntegral.of_finite K x)
  have hrev : minpoly K x ∣ (X : Polynomial K) :=
    (irreducible_X : Irreducible (X : Polynomial K)).dvd_symm hminIrred hXd
  obtain ⟨g, hg⟩ := hrev
  have heval := congrArg (fun f : Polynomial K => Polynomial.aeval x f) hg
  simp at heval
  exact hx heval

lemma adjoin_inv_eq_adjoin
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : x ≠ 0) :
    IntermediateField.adjoin K ({x⁻¹} : Set L) =
      IntermediateField.adjoin K ({x} : Set L) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (IntermediateField.adjoin K ({x} : Set L)).inv_mem
      (IntermediateField.mem_adjoin_simple_self K x)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    have hxin :
        x⁻¹ ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) :=
      IntermediateField.mem_adjoin_simple_self K x⁻¹
    have hinv :=
      (IntermediateField.adjoin K ({x⁻¹} : Set L)).inv_mem hxin
    simpa [hx] using hinv

lemma minpoly_inv_natDegree_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  have hxint : IsIntegral K x := IsIntegral.of_finite K x
  have hxinvint : IsIntegral K x⁻¹ := IsIntegral.of_finite K x⁻¹
  calc
    (minpoly K x⁻¹).natDegree =
        Module.finrank K
          (IntermediateField.adjoin K ({x⁻¹} : Set L)) := by
      symm
      exact IntermediateField.adjoin.finrank hxinvint
    _ =
        Module.finrank K
          (IntermediateField.adjoin K ({x} : Set L)) := by
      rw [adjoin_inv_eq_adjoin hx]
    _ = (minpoly K x).natDegree :=
      IntermediateField.adjoin.finrank hxint

noncomputable def invMinpolyCandidate
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (x : L) : Polynomial K :=
  C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse

lemma invMinpolyCandidate_monic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).Monic := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 := by
    exact minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have htrail : P.trailingCoeff = P.coeff 0 :=
    Polynomial.trailingCoeff_eq_coeff_zero hc
  unfold invMinpolyCandidate
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.reverse_leadingCoeff, htrail]
  exact inv_mul_cancel₀ hc

lemma invMinpolyCandidate_aeval_inv
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    Polynomial.aeval x⁻¹ (invMinpolyCandidate K L x) = 0 := by
  letI : Invertible x := invertibleOfNonzero hx
  unfold invMinpolyCandidate
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  apply mul_eq_zero_of_right
  change Polynomial.eval₂ (algebraMap K L) x⁻¹ (minpoly K x).reverse = 0
  have h :=
    (Polynomial.eval₂_reverse_eq_zero_iff
      (algebraMap K L) x (minpoly K x)).2
      (by simpa [Polynomial.aeval_def] using minpoly.aeval K x)
  simpa using h

lemma invMinpolyCandidate_natDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).natDegree =
      (minpoly K x).natDegree := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  unfold invMinpolyCandidate
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  exact hrevdeg

theorem minpoly_inv_eq_normalized_reverse
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    minpoly K x⁻¹ =
      invMinpolyCandidate K L x := by
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly
  · exact invMinpolyCandidate_monic hx
  · exact invMinpolyCandidate_aeval_inv hx
  · rw [Polynomial.degree_eq_natDegree
          (invMinpolyCandidate_monic hx).ne_zero,
      invMinpolyCandidate_natDegree hx,
      Polynomial.degree_eq_natDegree
        (minpoly.monic (IsIntegral.of_finite K x⁻¹)).ne_zero,
      minpoly_inv_natDegree_eq hx]

lemma reverse_nextCoeff_eq_coeff_one
    {K : Type*} [Field K] {P : Polynomial K}
    (hdeg : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0) :
    P.reverse.nextCoeff = P.coeff 1 := by
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  rw [Polynomial.nextCoeff_of_natDegree_pos
    (by simpa [hrevdeg] using hdeg)]
  rw [hrevdeg, Polynomial.coeff_reverse]
  rw [Polynomial.revAt_le (Nat.sub_le _ _)]
  have hcalc : P.natDegree - (P.natDegree - 1) = 1 := by omega
  rw [hcalc]

theorem minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).nextCoeff =
      (minpoly K x).coeff 1 / (minpoly K x).coeff 0 := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hdeg : 0 < P.natDegree :=
    minpoly.natDegree_pos (IsIntegral.of_finite K x)
  rw [minpoly_inv_eq_normalized_reverse hx]
  unfold invMinpolyCandidate
  rw [Polynomial.nextCoeff_C_mul,
    reverse_nextCoeff_eq_coeff_one hdeg hc]
  simp [P, div_eq_mul_inv, mul_comm]

end RML.ExpSum.Carlitz
end

-- rml.carlitz.class_value
section
/-
# Trace characters of polynomial classes

Relates extension-field trace characters to values on polynomial classes. The
underlying construction follows Carlitz (1969).
-/

namespace RML.ExpSum.Carlitz

open Polynomial

lemma trace_carlitz_arg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (t : K) {x : L} (hx : x ≠ 0) :
    Algebra.trace K L
        (x + algebraMap K L t * x⁻¹) =
      (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L : K) *
        (-(minpoly K x).nextCoeff -
          t * ((minpoly K x).coeff 1 / (minpoly K x).coeff 0)) := by
  have hxtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x
  have hinvtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x⁻¹
  have hfin :
      Module.finrank (IntermediateField.adjoin K ({x⁻¹} : Set L)) L =
        Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L := by
    rw [adjoin_inv_eq_adjoin hx]
  have hnext :=
    minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
      (K := K) (L := L) hx
  rw [map_add]
  rw [show algebraMap K L t * x⁻¹ = t • x⁻¹ by
    rw [Algebra.smul_def]]
  rw [map_smul]
  rw [hxtrace, hinvtrace, hfin, hnext]
  push_cast
  ring

theorem psiExt_carlitz_arg_eq_etaPoly_pow
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (t : Fp p) {x : Ext p n} (hx : x ≠ 0) :
    psiExt p n
        (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      RML.ExpSum.Dickson.etaPoly p t (minpoly (Fp p) x) ^
        Module.finrank
          (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
          (Ext p n) := by
  have hc :
      (minpoly (Fp p) x).coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  rw [show psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      ZMod.stdAddChar
        (Algebra.trace (Fp p) (Ext p n)
          (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)) by rfl]
  rw [trace_carlitz_arg t hx]
  unfold RML.ExpSum.Dickson.etaPoly
  rw [dif_neg hc]
  simpa [nsmul_eq_mul] using
    (AddChar.map_nsmul_eq_pow
      ZMod.stdAddChar
      (Module.finrank
        (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
        (Ext p n))
      (-(minpoly (Fp p) x).nextCoeff -
        t * ((minpoly (Fp p) x).coeff 1 /
          (minpoly (Fp p) x).coeff 0)))

end RML.ExpSum.Carlitz
end

-- rml.carlitz.conj_decomp
section
/-
# Conjugate decomposition

Decomposes sums into Frobenius-conjugate classes in the extension-field argument of
Carlitz (1969).
-/

namespace RML.ExpSum.Carlitz

open Polynomial

noncomputable def conjSigmaEquiv
    (F L : Type*) [Field F] [Field L] [Algebra F L] :
    (Σ c : ConjRootClass F L, c.carrier) ≃ L where
  toFun z := z.2.1
  invFun x := ⟨ConjRootClass.mk F x, ⟨x, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨c, ⟨x, hx⟩⟩
    have hc : ConjRootClass.mk F x = c :=
      ConjRootClass.mem_carrier.mp hx
    subst c
    rfl
  right_inv x := rfl

theorem sum_eq_sum_conjRootClass
    {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype L] [Fintype (ConjRootClass F L)]
    [∀ c : ConjRootClass F L, Fintype c.carrier]
    [AddCommMonoid M] (f : L → M) :
    (∑ x : L, f x) =
      ∑ c : ConjRootClass F L, ∑ x : c.carrier, f x.1 := by
  classical
  symm
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (conjSigmaEquiv F L)
    (fun z => f z.2.1) f (fun _ => rfl)

end RML.ExpSum.Carlitz
end

-- rml.carlitz.class_ghost
section
/-
# Conjugacy-class ghost sums

Conjugate polynomial classes and ghost sums used in the Carlitz recurrence. The
extension-sum method is from Carlitz (1969); the class decomposition is formalized
here.
-/

namespace RML.ExpSum.Carlitz

open Polynomial

lemma conjCarrier_card_eq_minpoly_natDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n))
    [Fintype c.carrier] :
    Fintype.card c.carrier = c.minpoly.natDegree := by
  let e : c.carrier ≃ c.minpoly.rootSet (Ext p n) := {
    toFun x := ⟨x.1, by
      rw [c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    invFun x := ⟨x.1, by
      rw [← c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    left_inv x := by apply Subtype.ext; rfl
    right_inv x := by apply Subtype.ext; rfl
  }
  calc
    Fintype.card c.carrier =
        Fintype.card (c.minpoly.rootSet (Ext p n)) :=
      Fintype.card_congr e
    _ = c.minpoly.natDegree :=
      Polynomial.card_rootSet_eq_natDegree
        c.separable_minpoly c.splits_minpoly

lemma minpoly_eq_class_minpoly
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    minpoly (Fp p) (y : Ext p n) = c.minpoly := by
  have hy : ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
    ConjRootClass.mem_carrier.mp y.2
  calc
    minpoly (Fp p) (y : Ext p n) =
        (ConjRootClass.mk (Fp p) (y : Ext p n)).minpoly := by
      symm
      exact ConjRootClass.minpoly_mk (K := Fp p) (y : Ext p n)
    _ = c.minpoly := congrArg ConjRootClass.minpoly hy

lemma relative_finrank_eq_total_div_classDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    Module.finrank
        (IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n)))
        (Ext p n) =
      n / c.minpoly.natDegree := by
  let M :=
    IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n))
  have hyint : IsIntegral (Fp p) (y : Ext p n) :=
    IsIntegral.of_finite (Fp p) (y : Ext p n)
  have hbase :
      Module.finrank (Fp p) M = c.minpoly.natDegree := by
    calc
      Module.finrank (Fp p) M =
          (minpoly (Fp p) (y : Ext p n)).natDegree :=
        IntermediateField.adjoin.finrank hyint
      _ = c.minpoly.natDegree := by
        rw [minpoly_eq_class_minpoly p n y]
  have htotal :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdegpos : 0 < c.minpoly.natDegree := by
    rw [← minpoly_eq_class_minpoly p n y]
    exact minpoly.natDegree_pos hyint
  have hbase0 : Module.finrank (Fp p) M ≠ 0 := by
    rw [hbase]
    exact hdegpos.ne'
  have hcancel :=
    Module.finrank_div_finrank_cancel_left
      (Fp p) M (Ext p n) hbase0
  calc
    Module.finrank M (Ext p n) =
        Module.finrank (Fp p) (Ext p n) /
          Module.finrank (Fp p) M := hcancel.symm
    _ = n / c.minpoly.natDegree := by
      rw [htotal, hbase]

noncomputable def classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact ∑ c : ConjRootClass (Fp p) (Ext p n),
    if c = 0 then 0
    else (c.minpoly.natDegree : ℂ) *
      RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
        (n / c.minpoly.natDegree)

theorem Kext_eq_classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = classGhost p n t := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  unfold Kext classGhost
  rw [sum_eq_sum_conjRootClass
    (F := Fp p) (L := Ext p n) (M := ℂ)]
  apply Fintype.sum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl]
    apply Fintype.sum_eq_zero
    intro y
    have hy0 : (y : Ext p n) = 0 :=
      (ConjRootClass.mk_eq_zero_iff (K := Fp p) (y : Ext p n)).mp y.2
    simp [hy0]
  · rw [if_neg hc]
    calc
      (∑ y : c.carrier,
          if (y : Ext p n) = 0 then 0
          else psiExt p n
            ((y : Ext p n) +
              algebraMap (Fp p) (Ext p n) t * (y : Ext p n)⁻¹)) =
        ∑ _y : c.carrier,
          RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          apply Fintype.sum_congr
          intro y
          have hyne : (y : Ext p n) ≠ 0 := by
            intro hy0
            have hyc :
                ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
              ConjRootClass.mem_carrier.mp y.2
            rw [hy0, ConjRootClass.mk_zero] at hyc
            exact hc hyc.symm
          rw [if_neg hyne]
          rw [psiExt_carlitz_arg_eq_etaPoly_pow p n t hyne]
          rw [minpoly_eq_class_minpoly p n y]
          rw [relative_finrank_eq_total_div_classDegree p n y]
      _ =
        (c.minpoly.natDegree : ℂ) *
          RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          rw [← conjCarrier_card_eq_minpoly_natDegree p n c]
          simp [nsmul_eq_mul]

end RML.ExpSum.Carlitz
end

-- rml.carlitz.relevant_irred
section
/-
# Irreducibles in the generating identity

Organizes the irreducible polynomial factors that contribute to the Carlitz (1969)
generating-series construction.
-/

namespace RML.ExpSum.Carlitz

open Polynomial

def RelevantIrred
    (p n : ℕ) [Fact p.Prime] :=
  {P : Polynomial (Fp p) //
    P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n}

noncomputable def classToRelevant
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n)) :
    RelevantIrred p n := by
  refine ⟨c.minpoly, c.monic_minpoly, c.irreducible_minpoly, ?_⟩
  have hd :
      c.minpoly.natDegree ∣
        Module.finrank (Fp p) (Ext p n) := by
    induction c with
    | h x =>
        simpa [ConjRootClass.minpoly_mk] using
          (minpoly.degree_dvd (IsIntegral.of_finite (Fp p) x))
  rw [GaloisField.finrank p (NeZero.ne n)] at hd
  exact hd

lemma classToRelevant_injective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Injective (classToRelevant p n) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg Subtype.val h

lemma classToRelevant_surjective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Surjective (classToRelevant p n) := by
  intro P
  rcases P with ⟨P, hmonic, hirr, hdeg⟩
  letI : Fact (Irreducible P) := ⟨hirr⟩
  let KP := AdjoinRoot P
  have hfinK :
      Module.finrank (Fp p) KP = P.natDegree := by
    exact finrank_quotient_span_eq_natDegree
  have hfinL :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdvd :
      Module.finrank (Fp p) KP ∣
        Module.finrank (Fp p) (Ext p n) := by
    rw [hfinK, hfinL]
    exact hdeg
  obtain ⟨phi⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd
      (F := Fp p) (K := KP) (L := Ext p n) hdvd
  let x : Ext p n := phi (AdjoinRoot.root P)
  have hx : Polynomial.aeval x P = 0 := by
    have htransport :=
      Polynomial.hom_eval₂
        P (AdjoinRoot.of P) phi.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root, map_zero] at htransport
    have hcomp :
        phi.toRingHom.comp (AdjoinRoot.of P) =
          algebraMap (Fp p) (Ext p n) := by
      ext a
      exact phi.commutes a
    rw [hcomp] at htransport
    exact htransport.symm
  let c := ConjRootClass.mk (Fp p) x
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change c.minpoly = P
  rw [ConjRootClass.minpoly_mk]
  exact (minpoly.eq_of_irreducible_of_monic hirr hx hmonic).symm

noncomputable def classRelevantEquiv
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ConjRootClass (Fp p) (Ext p n) ≃ RelevantIrred p n :=
  Equiv.ofBijective (classToRelevant p n)
    ⟨classToRelevant_injective p n,
     classToRelevant_surjective p n⟩

end RML.ExpSum.Carlitz
end

-- rml.carlitz.irred_ghost
section
/-
# Irreducible-class ghost sums

Expresses the extension sum using irreducible polynomial classes, in the Carlitz
(1969) recurrence framework.
-/

namespace RML.ExpSum.Carlitz

open Polynomial

noncomputable def irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n))
      (classRelevantEquiv p n)
  exact ∑ P : RelevantIrred p n,
    (P.1.natDegree : ℂ) *
      RML.ExpSum.Dickson.etaPoly p t P.1 ^
        (n / P.1.natDegree)

lemma minpoly_zero_class_eq_X
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    (0 : ConjRootClass (Fp p) (Ext p n)).minpoly =
      (X : Polynomial (Fp p)) := by
  change minpoly (Fp p) (0 : Ext p n) = X
  simpa using
    (minpoly.eq_X_sub_C (Ext p n) (0 : Fp p))

theorem classGhost_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    classGhost p n t = irredGhost p n t := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  let e := classRelevantEquiv p n
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n)) e
  unfold classGhost irredGhost
  refine Fintype.sum_equiv e
    (fun c : ConjRootClass (Fp p) (Ext p n) =>
      if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree))
    (fun P : RelevantIrred p n =>
      (P.1.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t P.1 ^
          (n / P.1.natDegree)) ?_
  intro c
  change
    (if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)) =
      (c.minpoly.natDegree : ℂ) *
        RML.ExpSum.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl, minpoly_zero_class_eq_X p n]
    simp [RML.ExpSum.Dickson.etaPoly]
    rw [zero_pow (NeZero.ne n)]
  · rw [if_neg hc]

theorem Kext_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = irredGhost p n t := by
  rw [Kext_eq_classGhost, classGhost_eq_irredGhost]

end RML.ExpSum.Carlitz
end

-- rml.carlitz.newton_index
section
/-
# Indexing Newton sums

Finite indexing and coefficient identities for the Newton-sum recurrence associated
with Carlitz (1969).
-/

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

theorem prod_heq_of_heq
    {α α' β β' : Type}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : a ≍ a') (hb : b ≍ b') :
    (a,b) ≍ (a',b') := by
  cases ha
  cases hb
  rfl

theorem nested_sigma_heq
    {α : Type}
    {γ : α → Type}
    {δ : (a : α) → γ a → Type}
    {a a' : α} (ha : a = a')
    {q : γ a} {q' : γ a'}
    (hq : q ≍ q')
    {k : δ a q} {k' : δ a' q'}
    (hk : k ≍ k') :
    (Sigma.mk q k : Σ z : γ a, δ a z) ≍
      (Sigma.mk q' k' : Σ z : γ a', δ a' z) := by
  subst a'
  have hqe : q = q' := eq_of_heq hq
  subst q'
  have hke : k = k' := eq_of_heq hk
  subst k'
  rfl

noncomputable instance factorDataFintype
    (p n : ℕ) [Fact p.Prime] :
    Fintype (FactorData p n) :=
  Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)

noncomputable instance relevantIrredFintype
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Fintype (RelevantIrred p n) := by
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact Fintype.ofEquiv
    (ConjRootClass (Fp p) (Ext p n))
    (classRelevantEquiv p n)

abbrev PointedFactorData
    (p n : ℕ) [Fact p.Prime] :=
  Σ s : FactorData p n,
    Σ q : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset},
      Fin (s.1.count q.1)

abbrev PrimePowerDecomp
    (p n : ℕ) [Fact p.Prime] :=
  Σ j : Fin n,
    RelevantIrred p (j.1 + 1) ×
      FactorData p (n - (j.1 + 1))

noncomputable def primePowerToPointed
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n → PointedFactorData p n := by
  rintro ⟨j, P, u⟩
  let d := P.1.natDegree
  have hdpos : 0 < d := P.2.2.1.natDegree_pos
  have hdvd : d ∣ j.1 + 1 := P.2.2.2
  let r := (j.1 + 1) / d
  have hrpos : 0 < r := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
  have hrd : r * d = j.1 + 1 := by
    dsimp [r]
    exact Nat.div_mul_cancel hdvd
  let sm : Multiset (Polynomial (ZMod p)) :=
    Multiset.replicate r P.1 + u.1
  have hfac :
      ∀ q ∈ sm, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · have hqp : q = P.1 :=
        (Multiset.mem_replicate.mp hq).2
      subst q
      exact ⟨P.2.2.1, P.2.1⟩
    · exact u.2.1 q hq
  have hdeg :
      (sm.map Polynomial.natDegree).sum = n := by
    dsimp [sm]
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate]
    rw [Nat.nsmul_eq_mul, u.2.2, hrd]
    have hjle : j.1 + 1 ≤ n := by omega
    omega
  let s : FactorData p n := ⟨sm, hfac, hdeg⟩
  have hmem : P.1 ∈ s.1.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hrne, rfl⟩)
  let qsub : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset} :=
    ⟨P.1, hmem⟩
  have hcount : r - 1 < s.1.count P.1 := by
    dsimp [s, sm]
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  exact ⟨s, qsub, ⟨r - 1, hcount⟩⟩

noncomputable def pointedToPrimePower
    (p n : ℕ) [Fact p.Prime] :
    PointedFactorData p n → PrimePowerDecomp p n := by
  rintro ⟨s, qsub, k⟩
  let q := qsub.1
  have hq : q ∈ s.1 := by
    exact Multiset.mem_toFinset.mp qsub.2
  have hqfac := s.2.1 q hq
  have hdpos : 0 < q.natDegree := hqfac.1.natDegree_pos
  let r := k.1 + 1
  have hrcount : r ≤ s.1.count q := by
    simpa [r, q] using Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate r q ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  let um : Multiset (Polynomial (ZMod p)) :=
    s.1 - Multiset.replicate r q
  have hadd : Multiset.replicate r q + um = s.1 := by
    dsimp [um]
    exact add_tsub_cancel_of_le hrep
  have hjle : r * q.natDegree ≤ n := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    omega
  have hjpos : 0 < r * q.natDegree := Nat.mul_pos (by
    dsimp [r]; omega) hdpos
  let jval := r * q.natDegree
  let j : Fin n := ⟨jval - 1, by
    dsimp [jval]
    omega⟩
  have hj1 : j.1 + 1 = jval := by
    dsimp [j, jval]
    omega
  let P : RelevantIrred p (j.1 + 1) := by
    refine ⟨q, hqfac.2, hqfac.1, ?_⟩
    rw [hj1]
    exact dvd_mul_left q.natDegree r
  have hufac :
      ∀ a ∈ um, Irreducible a ∧ a.Monic := by
    intro a ha
    have ha' : a ∈ s.1 := by
      rw [← hadd]
      exact Multiset.mem_add.mpr (Or.inr ha)
    exact s.2.1 a ha'
  have hudeg :
      (um.map Polynomial.natDegree).sum =
        n - (j.1 + 1) := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    rw [hj1]
    omega
  let u : FactorData p (n - (j.1 + 1)) :=
    ⟨um, hufac, hudeg⟩
  exact ⟨j, P, u⟩

theorem pointed_primePower_left
    (p n : ℕ) [Fact p.Prime]
    (z : PrimePowerDecomp p n) :
    pointedToPrimePower p n (primePowerToPointed p n z) = z := by
  rcases z with ⟨j, P, u⟩
  let out :=
    pointedToPrimePower p n
      (primePowerToPointed p n ⟨j, (P, u)⟩)
  have hdpos : 0 < P.1.natDegree := P.2.2.1.natDegree_pos
  have hdvd : P.1.natDegree ∣ j.1 + 1 := P.2.2.2
  have hqpos : 0 < (j.1 + 1) / P.1.natDegree := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hqone : 1 ≤ (j.1 + 1) / P.1.natDegree := by omega
  have hmul :
      ((j.1 + 1) / P.1.natDegree) * P.1.natDegree = j.1 + 1 :=
    Nat.div_mul_cancel hdvd
  have hidx :
      (((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1 = j.1 := by
    rw [Nat.sub_add_cancel hqone, hmul]
    omega
  have hidx1 :
      ((((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1) + 1 = j.1 + 1 := by
    rw [hidx]
  have hres :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1) -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 = u.1 := by
    exact add_tsub_cancel_left _ _
  have hrepQ :
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
        P.1 ::ₘ Multiset.replicate
          ((j.1 + 1) / P.1.natDegree - 1) P.1 := by
    calc
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
          Multiset.replicate
            (((j.1 + 1) / P.1.natDegree - 1) + 1) P.1 := by
              rw [Nat.sub_add_cancel hqone]
      _ = _ := Multiset.replicate_succ _ _
  have hres' :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1).erase P.1 -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree - 1) P.1 = u.1 := by
    simpa [hrepQ] using hres
  have hj : out.1 = j := by
    apply Fin.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul] using hidx
  have hPval : out.2.1.1 = P.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1]
  have hUval : out.2.2.1 = u.1 := by
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1] using hres'
  have hjval : out.1.1 = j.1 := congrArg Fin.val hj
  have hpPred :
      ∀ Q : Polynomial (ZMod p),
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ out.1.1 + 1) ↔
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ j.1 + 1) := by
    intro Q
    rw [hjval]
  have huPred :
      ∀ sm : Multiset (Polynomial (ZMod p)),
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (out.1.1 + 1)) ↔
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (j.1 + 1)) := by
    intro sm
    rw [hjval]
  have hP : out.2.1 ≍ P := by
    exact (Subtype.heq_iff_coe_eq hpPred).2 hPval
  have hU : out.2.2 ≍ u := by
    exact (Subtype.heq_iff_coe_eq huPred).2 hUval
  have hsnd : out.2 ≍ (P, u) :=
    prod_heq_of_heq hP hU
  exact Sigma.ext hj hsnd

theorem primePower_pointed_left
    (p n : ℕ) [Fact p.Prime]
    (z : PointedFactorData p n) :
    primePowerToPointed p n (pointedToPrimePower p n z) = z := by
  rcases z with ⟨s, q, k⟩
  let out :=
    primePowerToPointed p n
      (pointedToPrimePower p n ⟨s, ⟨q, k⟩⟩)
  have hqmem : q.1 ∈ s.1 :=
    Multiset.mem_toFinset.mp q.2
  have hdpos : 0 < q.1.natDegree :=
    (s.2.1 q.1 hqmem).1.natDegree_pos
  have hrcount : k.1 + 1 ≤ s.1.count q.1 :=
    Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate (k.1 + 1) q.1 ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  have hcancel :
      Multiset.replicate (k.1 + 1) q.1 +
          (s.1 - Multiset.replicate (k.1 + 1) q.1) = s.1 :=
    add_tsub_cancel_of_le hrep
  have hprodpos : 0 < (k.1 + 1) * q.1.natDegree :=
    Nat.mul_pos (by omega) hdpos
  have hsubadd :
      (k.1 + 1) * q.1.natDegree - 1 + 1 =
        (k.1 + 1) * q.1.natDegree :=
    Nat.sub_add_cancel (by omega)
  have hdiv :
      ((k.1 + 1) * q.1.natDegree) / q.1.natDegree =
        k.1 + 1 := by
    simpa [Nat.mul_comm] using Nat.mul_div_right (k.1 + 1) hdpos
  have hidx :
      (((k.1 + 1) * q.1.natDegree - 1 + 1) /
          q.1.natDegree) - 1 = k.1 := by
    rw [hsubadd, hdiv]
    omega
  have hsval :
      Multiset.replicate
          (((k.1 + 1) * q.1.natDegree - 1 + 1) /
            q.1.natDegree) q.1 +
        (s.1 - q.1 ::ₘ Multiset.replicate k.1 q.1) = s.1 := by
    rw [hsubadd, hdiv]
    simpa [Multiset.replicate_succ] using hcancel
  have hs : out.1 = s := by
    apply Subtype.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx] using hsval
  have hqval : out.2.1.1 = q.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx]
  have hkval : out.2.2.1 = k.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx]
  have hsvalFD : out.1.1 = s.1 := congrArg Subtype.val hs
  have hqPred :
      ∀ a : Polynomial (ZMod p),
        a ∈ out.1.1.toFinset ↔ a ∈ s.1.toFinset := by
    intro a
    rw [hsvalFD]
  have hQ : out.2.1 ≍ q := by
    exact (Subtype.heq_iff_coe_eq hqPred).2 hqval
  have hcount :
      out.1.1.count out.2.1.1 = s.1.count q.1 := by
    rw [hqval, hsvalFD]
  have hkPred :
      ∀ i : ℕ,
        i < out.1.1.count out.2.1.1 ↔
          i < s.1.count q.1 := by
    intro i
    rw [hcount]
  have hK : out.2.2 ≍ k := by
    exact (Fin.heq_ext_iff hcount).2 hkval
  have hsnd : out.2 ≍
      (⟨q, k⟩ :
        Σ q' : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q'.1)) :=
    @nested_sigma_heq
      (FactorData p n)
      (fun ss => {a : Polynomial (ZMod p) // a ∈ ss.1.toFinset})
      (fun ss qq => Fin (ss.1.count qq.1))
      out.1 s hs
      out.2.1 q hQ
      out.2.2 k hK
  exact Sigma.ext hs hsnd

noncomputable def primePowerPointedEquiv
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n ≃ PointedFactorData p n where
  toFun := primePowerToPointed p n
  invFun := pointedToPrimePower p n
  left_inv := pointed_primePower_left p n
  right_inv := primePower_pointed_left p n

end RML.ExpSum.Carlitz
end

-- rml.carlitz.newton_sum
section
/-
# Newton sums for the recurrence

Newton identities connecting polynomial coefficients and power sums. The algebra is
standard; its indexing here serves the Carlitz (1969) construction.
-/

namespace RML.ExpSum.Carlitz

open Polynomial
open RML.ExpSum.Dickson

noncomputable def primePowerWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) : ℂ :=
  let j := z.1
  let P := z.2.1
  let u := z.2.2
  (P.1.natDegree : ℂ) *
    etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
      factorWeight p t u

noncomputable def pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PointedFactorData p n) : ℂ :=
  (z.2.1.1.natDegree : ℂ) * factorWeight p t z.1

theorem pointedWeight_primePowerToPointed
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) :
    pointedWeight p n t (primePowerToPointed p n z) =
      primePowerWeight p n t z := by
  rcases z with ⟨j, P, u⟩
  unfold pointedWeight primePowerWeight
  simp [primePowerToPointed, factorWeight,
    Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate,
    mul_assoc]

open Polynomial
open RML.ExpSum.Dickson

theorem sum_count_natDegree
    {p : ℕ} (s : Multiset (Polynomial (ZMod p))) :
    ∑ q ∈ s.toFinset, s.count q * q.natDegree =
      (s.map Polynomial.natDegree).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a ∈ s
      · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
          ext q
          simp [ha]
        rw [hfin]
        calc
          ∑ q ∈ s.toFinset, (a ::ₘ s).count q * q.natDegree =
              ∑ q ∈ s.toFinset,
                (s.count q + if q = a then 1 else 0) * q.natDegree := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Multiset.count_cons]
          _ = (∑ q ∈ s.toFinset, s.count q * q.natDegree) +
                a.natDegree := by
                  simp only [add_mul]
                  rw [Finset.sum_add_distrib]
                  have hamem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
                  simp [hamem]
          _ = (s.map Polynomial.natDegree).sum + a.natDegree := by
                  rw [ih]
          _ = ((a ::ₘ s).map Polynomial.natDegree).sum := by
                  simp [add_comm]
      · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext q
          simp
        rw [hfin, Finset.sum_insert]
        · have hsum :
              ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x.natDegree =
                ∑ x ∈ s.toFinset, s.count x * x.natDegree := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := by
              intro h
              subst x
              exact ha (Multiset.mem_toFinset.mp hx)
            simp [hxa]
          rw [hsum, ih]
          simp [ha, add_comm]
        · simpa using ha

theorem pointedFiber_sum
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : FactorData p n) :
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      (n : ℂ) * factorWeight p t s := by
  classical
  have hsplit :
      (∑ z :
          (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
            Fin (s.1.count q.1)),
        (z.1.1.natDegree : ℂ) * factorWeight p t s) =
        ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          ∑ _k : Fin (s.1.count q.1),
            (q.1.natDegree : ℂ) * factorWeight p t s := by
    simpa using
      (Fintype.sum_sigma'
        (fun (q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset})
          (_k : Fin (s.1.count q.1)) =>
            (q.1.natDegree : ℂ) * factorWeight p t s))
  have hqsum :
      (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) = (n : ℂ) := by
    let S := s.1.toFinset
    let f : Polynomial (ZMod p) → ℂ :=
      fun q => (s.1.count q : ℂ) * (q.natDegree : ℂ)
    change (∑ q : S, f q.1) = (n : ℂ)
    rw [show (Finset.univ : Finset S) = S.attach from Finset.univ_eq_attach S]
    rw [Finset.sum_attach]
    dsimp [S, f]
    have hdeg := sum_count_natDegree s.1
    rw [s.2.2] at hdeg
    exact_mod_cast hdeg
  calc
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ∑ _k : Fin (s.1.count q.1),
          (q.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ((s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
          factorWeight p t s := by
            apply Fintype.sum_congr
            intro q
            simp [nsmul_eq_mul]
            ring
    _ = (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
        factorWeight p t s := by
          rw [Finset.sum_mul]
    _ = (n : ℂ) * factorWeight p t s := by rw [hqsum]

open Polynomial
open RML.ExpSum.Dickson

theorem sum_primePowerWeight_eq_sum_pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ z : PointedFactorData p n, pointedWeight p n t z := by
  classical
  exact Fintype.sum_equiv
    (primePowerPointedEquiv p n)
    (primePowerWeight p n t)
    (pointedWeight p n t)
    (fun z => (pointedWeight_primePowerToPointed p n t z).symm)

theorem sum_pointedWeight_eq_n_mul_A
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
      (n : ℂ) * A p t n := by
  classical
  have hsplit :
      (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := by
    simpa [pointedWeight] using
      (Fintype.sum_sigma'
        (fun (s : FactorData p n)
          (z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1))) =>
            (z.1.1.natDegree : ℂ) * factorWeight p t s))
  calc
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ = ∑ s : FactorData p n,
          (n : ℂ) * factorWeight p t s := by
          apply Fintype.sum_congr
          intro s
          exact pointedFiber_sum p n t s
    _ = (n : ℂ) *
          (∑ s : FactorData p n, factorWeight p t s) := by
          rw [Finset.mul_sum]
    _ = (n : ℂ) * A p t n := by
          rw [A_eq_factorData_sum]

theorem sum_primePowerWeight_eq_ghost_convolution
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  classical
  have hsplit :
      (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
        ∑ j : Fin n,
          ∑ pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1)),
            primePowerWeight p n t ⟨j, pu⟩ := by
    simpa using
      (Fintype.sum_sigma'
        (fun (j : Fin n)
          (pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1))) =>
            primePowerWeight p n t ⟨j, pu⟩))
  rw [hsplit]
  apply Fintype.sum_congr
  intro j
  rw [Fintype.sum_prod_type]
  change
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1))
  calc
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      ∑ P : RelevantIrred p (j.1 + 1),
        ((P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
          (∑ u : FactorData p (n - (j.1 + 1)),
            factorWeight p t u) := by
              apply Fintype.sum_congr
              intro P
              rw [Finset.mul_sum]
    _ = (∑ P : RelevantIrred p (j.1 + 1),
          (P.1.natDegree : ℂ) *
            etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
        (∑ u : FactorData p (n - (j.1 + 1)),
          factorWeight p t u) := by
            rw [Finset.sum_mul]
    _ = irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1)) := by
          rw [A_eq_factorData_sum]
          rfl

open Polynomial
open RML.ExpSum.Dickson

theorem newton_irredGhost
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  calc
    (n : ℂ) * A p t n =
        ∑ z : PointedFactorData p n, pointedWeight p n t z :=
      (sum_pointedWeight_eq_n_mul_A p n t).symm
    _ = ∑ z : PrimePowerDecomp p n, primePowerWeight p n t z :=
      (sum_primePowerWeight_eq_sum_pointedWeight p n t).symm
    _ = ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) :=
      sum_primePowerWeight_eq_ghost_convolution p n t

theorem newton_Kext
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        Kext p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  rw [newton_irredGhost p n t]
  apply Fintype.sum_congr
  intro j
  rw [Kext_eq_irredGhost]

end RML.ExpSum.Carlitz
end

-- rml.carlitz.formal_algebra
section
/-
# Formal generating-series algebra

Formal power-series and coefficient identities underlying the Carlitz (1969)
generating method. The particular identities are derived in Lean.
-/

namespace RML.ExpSum.Carlitz

open PowerSeries

noncomputable def KSeries (K : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else K n / (n : ℂ)

noncomputable def quadraticL (K1 q : ℂ) : ℂ⟦X⟧ :=
  1 + C K1 * X + C q * X ^ 2

@[simp] theorem constantCoeff_quadraticL (K1 q : ℂ) :
    constantCoeff (quadraticL K1 q) = 1 := by
  simp [quadraticL]

theorem derivative_logOf_mul_self
    {f : ℂ⟦X⟧} (hf : constantCoeff f = 1) :
    d⁄dX ℂ (logOf f) * f = d⁄dX ℂ f := by
  have hg0 : constantCoeff (f - 1) = 0 := by
    simp [hf]
  have hg : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' hg0
  rw [logOf_eq, derivative_subst hg]
  have hgeom : d⁄dX ℂ (log ℂ) * (1 + X) = 1 := by
    rw [deriv_log, mul_add, mul_one]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [map_add, show (X : ℂ⟦X⟧) = X ^ 1 by simp, coeff_mul_X_pow]
      simp [pow_succ]
  have hlog :=
    congrArg (fun s : ℂ⟦X⟧ => substAlgHom hg s)
      hgeom
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hlog
  have hlog' :
      ((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f = 1 := by
    simpa [← coe_substAlgHom hg] using hlog
  rw [Derivation.map_sub, derivative_one, sub_zero]
  calc
    ((d⁄dX ℂ (log ℂ)).subst (f - 1) * d⁄dX ℂ f) * f =
        d⁄dX ℂ f * (((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f) := by
          ring
    _ = d⁄dX ℂ f := by rw [hlog', mul_one]

@[simp] theorem coeff_KSeries_succ (K : ℕ → ℂ) (n : ℕ) :
    coeff (n + 1) (KSeries K) = K (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  simp [KSeries]

theorem coeff_derivative_KSeries (K : ℕ → ℂ) (n : ℕ) :
    coeff n (d⁄dX ℂ (KSeries K)) = K (n + 1) := by
  rw [coeff_derivative, coeff_KSeries_succ]
  have hcast : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by
    norm_num
  rw [hcast]
  field_simp

theorem coeff_quadraticL_of_three_le
    (K1 q : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    coeff n (quadraticL K1 q) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [quadraticL, coeff_X, coeff_X_pow, hn0, hn1, hn2]

theorem coeff_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) (r : ℕ) :
    coeff (r + 2) (D * quadraticL K1 q) =
      coeff (r + 2) D +
        K1 * coeff (r + 1) D +
        q * coeff r D := by
  have h1 :
      coeff (r + 2) (D * (C K1 * X)) =
        coeff (r + 1) D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    rw [show r + 2 = (r + 1) + 1 by omega]
    simpa [coeff_mul_C] using
      (coeff_mul_X_pow (D * C K1) 1 0)
  have h2 :
      coeff (r + 2) (D * (C q * X ^ 2)) =
        coeff r D * q := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow]
    simp [coeff_mul_C]
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem recurrence_shifted_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ r : ℕ,
      K (r + 3) + K 1 * K (r + 2) + q * K (r + 1) = 0 := by
  intro r
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff (r + 2)) hder
  rw [coeff_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries,
    coeff_derivative_KSeries] at hc
  rw [coeff_derivative, coeff_quadraticL_of_three_le (K 1) q (by omega)] at hc
  simp at hc
  simpa [mul_comm, mul_left_comm, mul_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem recurrence_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ n : ℕ, 1 ≤ n →
      K (n + 2) + K 1 * K (n + 1) + q * K n = 0 := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    recurrence_shifted_of_generating_identity K q hgen r

open PowerSeries

theorem coeff_one_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) :
    coeff 1 (D * quadraticL K1 q) =
      coeff 1 D + K1 * coeff 0 D := by
  have h1 :
      coeff 1 (D * (C K1 * X)) =
        coeff 0 D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    simpa [coeff_mul_C] using
      (coeff_mul_X_pow (D * C K1) 1 0)
  have h2 :
      coeff 1 (D * (C q * X ^ 2)) = 0 := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow']
    simp
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem K_two_eq_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    K 2 = 2 * q - K 1 ^ 2 := by
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff 1) hder
  rw [coeff_one_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries] at hc
  rw [coeff_derivative] at hc
  have hq2 : coeff 2 (quadraticL (K 1) q) = q := by
    simp [quadraticL]
  rw [hq2] at hc
  norm_num at hc ⊢
  linear_combination hc

open Polynomial PowerSeries

noncomputable def spectralPoly (K1 q : ℂ) : ℂ[X] :=
  Polynomial.X ^ 2 +
    (Polynomial.C K1 * Polynomial.X +
      Polynomial.C q)

theorem spectralPoly_degree (K1 q : ℂ) :
    (spectralPoly K1 q).degree = 2 := by
  unfold spectralPoly
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 2
  · apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_mul_X_le K1).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)

theorem exists_spectral_roots_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∃ α β : ℂ,
      α + β = -K 1 ∧
      α * β = q ∧
      ∀ n : ℕ, 1 ≤ n →
        K n = -(α ^ n + β ^ n) := by
  have hdeg : 0 < (spectralPoly (K 1) q).degree := by
    rw [spectralPoly_degree]
    norm_num
  obtain ⟨α, hαroot⟩ := Complex.exists_root hdeg
  have hα' :
      α ^ 2 + (K 1 * α + q) = 0 := by
    simpa [spectralPoly, Polynomial.IsRoot] using hαroot
  have hα :
      α ^ 2 + K 1 * α + q = 0 := by
    linear_combination hα'
  let β : ℂ := -K 1 - α
  have hsum : α + β = -K 1 := by
    dsimp [β]
    ring
  have hprod : α * β = q := by
    dsimp [β]
    linear_combination -hα
  have hβ :
      β ^ 2 + K 1 * β + q = 0 := by
    dsimp [β]
    linear_combination hα
  have hK2 := K_two_eq_of_generating_identity K q hgen
  have hrec := recurrence_of_generating_identity K q hgen
  have hSrec :
      ∀ n : ℕ,
        (-(α ^ (n + 2) + β ^ (n + 2))) +
            K 1 * (-(α ^ (n + 1) + β ^ (n + 1))) +
            q * (-(α ^ n + β ^ n)) = 0 := by
    intro n
    rw [show n + 2 = n + 2 by rfl, show n + 1 = n + 1 by rfl]
    rw [pow_add, pow_add, pow_add, pow_add]
    norm_num
    linear_combination
      -(α ^ n) * hα - (β ^ n) * hβ
  have hshift :
      ∀ r : ℕ,
        K (r + 1) = -(α ^ (r + 1) + β ^ (r + 1)) := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero =>
        simpa [hsum]
    | one =>
        rw [hK2]
        have hsquare :
            α ^ 2 + β ^ 2 = (K 1) ^ 2 - 2 * q := by
          calc
            α ^ 2 + β ^ 2 =
                (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = (K 1) ^ 2 - 2 * q := by rw [hsum, hprod]; ring
        rw [hsquare]
        ring
    | more n ih0 ih1 =>
        have hk :=
          hrec (n + 1) (by omega)
        have hs := hSrec (n + 1)
        rw [ih1, ih0] at hk
        linear_combination hk - hs
  refine ⟨α, β, hsum, hprod, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift r

end RML.ExpSum.Carlitz
end

-- rml.carlitz.generating_identity
section
/-
# Extension-field generating identity

Derives the generating-series identity from the formal algebra and Newton sums,
following Carlitz (1969). The exact sign and trace normalization has not yet been
compared equation by equation with the original article.
-/

namespace RML.ExpSum.Carlitz

open PowerSeries
open RML.ExpSum.Dickson

/-- Total sequence wrapper: Carlitz sums live only in positive extension degree. -/
noncomputable def Kseq
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      Kext p (n + 1) t

@[simp] theorem Kseq_zero
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 0 = 0 := rfl

@[simp] theorem Kseq_succ
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    Kseq p t (n + 1) = Kext p (n + 1) t := by
  rfl

noncomputable def LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => A p t n

@[simp] theorem coeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    coeff n (LSeriesA p t) = A p t n := by
  simp [LSeriesA]

@[simp] theorem constantCoeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    constantCoeff (LSeriesA p t) = 1 := by
  change A p t 0 = 1
  exact A_zero_eq_one p t

theorem Kseq_one_eq_baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = baseKloosterman p t := by
  rw [Kseq_succ]
  rw [Kext_one_eq_kloostermanSumPrime]
  simp [baseKloosterman, RML.ExpSum.Weil.kloostermanSumPrime]

theorem LSeriesA_eq_quadratic
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    LSeriesA p t =
      quadraticL (Kseq p t 1) (p : ℂ) := by
  ext n
  rcases n with _ | _ | n
  · simp [LSeriesA, quadraticL, A_zero_eq_one]
  · rw [coeff_LSeriesA, A_one_eq_K]
    simp only [quadraticL, map_add, coeff_one, coeff_C_mul,
      coeff_X, coeff_X_pow]
    simpa using (Kseq_one_eq_baseKloosterman p t).symm
  · rcases n with _ | n
    · rw [coeff_LSeriesA, A_two_eq_card p ht]
      simp only [quadraticL, map_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
      norm_num
    · have hn3 : 3 ≤ n + 3 := by omega
      rw [show n + 1 + 1 + 1 = n + 3 by omega]
      rw [coeff_LSeriesA, A_eq_zero_of_three_le p (n + 3) hn3 t]
      exact (coeff_quadraticL_of_three_le _ _ hn3).symm

theorem derivative_KSeries_mul_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    d⁄dX ℂ (KSeries (Kseq p t)) * LSeriesA p t =
      d⁄dX ℂ (LSeriesA p t) := by
  ext n
  rw [coeff_mul]
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 (d⁄dX ℂ (KSeries (Kseq p t))) *
        coeff ij.2 (LSeriesA p t)) =
      ∑ k ∈ Finset.range n.succ,
        coeff k (d⁄dX ℂ (KSeries (Kseq p t))) *
          coeff (n - k) (LSeriesA p t) := by
            exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j =>
                coeff i (d⁄dX ℂ (KSeries (Kseq p t))) *
                  coeff j (LSeriesA p t)) n
    _ = coeff n (d⁄dX ℂ (LSeriesA p t)) := by
      simp only [coeff_derivative_KSeries, coeff_LSeriesA]
      rw [coeff_derivative, coeff_LSeriesA]
      have hnewton := newton_Kext p (n + 1) t
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Kseq_succ, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm, mul_comm] using hnewton.symm

theorem generating_identity_with_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    KSeries (Kseq p t) = logOf (LSeriesA p t) := by
  have hK :=
    derivative_KSeries_mul_LSeriesA p t
  have hlog :
      d⁄dX ℂ (logOf (LSeriesA p t)) * LSeriesA p t =
        d⁄dX ℂ (LSeriesA p t) :=
    derivative_logOf_mul_self (constantCoeff_LSeriesA p t)
  have hunit : IsUnit (LSeriesA p t) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hder :
      d⁄dX ℂ (KSeries (Kseq p t)) =
        d⁄dX ℂ (logOf (LSeriesA p t)) :=
    hunit.mul_right_cancel (hK.trans hlog.symm)
  ext n
  rcases n with _ | n
  · simp [KSeries, constantCoeff_logOf (constantCoeff_LSeriesA p t)]
  · have hc := congrArg (coeff n) hder
    rw [coeff_derivative, coeff_derivative] at hc
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by
      simpa using hn0
    exact mul_right_cancel₀ hn hc

/-- Carlitz generating-series identity in the exact prime-modulus Kloosterman
normalization. -/
theorem carlitz_generating_identity
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    KSeries (Kseq p t) =
      logOf (quadraticL (Kseq p t 1) (p : ℂ)) := by
  rw [generating_identity_with_LSeriesA p t,
    LSeriesA_eq_quadratic p ht]

end RML.ExpSum.Carlitz
end

-- rml.carlitz.recurrence_package
section
/-
# The Carlitz spectral recurrence

Derives the quadratic recurrence and its first terms. See Carlitz (1969) and the
two-root formulation in Harcos (2015), introduction (2).
-/

namespace RML.ExpSum.Carlitz

open PowerSeries
open RML.ExpSum.Dickson

/-- Normalization of the degree-one Carlitz sum. -/
theorem carlitzK1_eq_primeKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = RML.ExpSum.Weil.kloostermanSumPrime p t 1 := by
  rw [Kseq_succ, Kext_one_eq_kloostermanSumPrime]

/-- Carlitz three-term recurrence in prime-modulus normalization. -/
theorem carlitz_recurrence
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      Kseq p t (n + 2) +
        Kseq p t 1 * Kseq p t (n + 1) +
        (p : ℂ) * Kseq p t n = 0 := by
  exact recurrence_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

/-- Spectral-root representation of the Carlitz recurrence. -/
theorem carlitz_spectral_roots
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kseq p t 1 ∧
      α * β = (p : ℂ) ∧
      ∀ n : ℕ, 1 ≤ n →
        Kseq p t n = -(α ^ n + β ^ n) := by
  exact exists_spectral_roots_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

/-- Recurrence expressed in strictly positive extension degrees. -/
theorem carlitz_recurrence_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) (r : ℕ) :
    Kext p (r + 3) t +
      Kext p 1 t * Kext p (r + 2) t +
      (p : ℂ) * Kext p (r + 1) t = 0 := by
  have h := carlitz_recurrence p ht (r + 1) (by omega)
  simpa [Kseq_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Spectral-root representation in positive extension degrees. -/
theorem carlitz_spectral_roots_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kext p 1 t ∧
      α * β = (p : ℂ) ∧
      ∀ r : ℕ,
        Kext p (r + 1) t = -(α ^ (r + 1) + β ^ (r + 1)) := by
  obtain ⟨α, β, hsum, hprod, hpow⟩ :=
    carlitz_spectral_roots p ht
  refine ⟨α, β, ?_, hprod, ?_⟩
  · simpa [Kseq_succ] using hsum
  · intro r
    simpa [Kseq_succ] using hpow (r + 1) (by omega)

end RML.ExpSum.Carlitz
end

-- rml.stepanov.finite_sum
section
/-
# Finite spectral aggregates

Defines the finite sums linking spectral power sums and curve-point data. Reference:
Harcos (2015), equation (3).
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

/-- Finite aggregate appearing in the Stepanov point-count argument.
For the specialized curve, this is identified with
`#C_n - p^n` exactly, with no asymptotic notation. -/
noncomputable def errorAggregate
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ := by
  classical
  exact -1 +
    ∑ m : {m : ZMod p // m ≠ 0},
      Kseq p (m.1 ^ 2 * c) n

end RML.ExpSum.Stepanov
end

-- rml.stepanov.artin_schreier
section
/-
# Trace fibers for the Kloosterman curve

Proves that the map `x ↦ x^p-x` has the prime field as kernel and the trace-zero
hyperplane as image. Each trace-zero fiber has exactly `p` points. Compare Harcos
(2015), equation (3).
-/

open scoped BigOperators

namespace RML.ExpSum.Stepanov

/-- The linear map `x ↦ x^p - x` on the degree-`n` finite field. -/
noncomputable def artinSchreierLinear (p n : ℕ) [Fact p.Prime] :
    GaloisField p n →ₗ[ZMod p] GaloisField p n :=
  (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)).toLinearMap -
    LinearMap.id

theorem artinSchreierLinear_apply (p n : ℕ) [Fact p.Prime]
    (x : GaloisField p n) : artinSchreierLinear p n x = x ^ p - x := by
  simp [artinSchreierLinear]

theorem artin_trace_zero (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (x : GaloisField p n) :
    Algebra.trace (ZMod p) (GaloisField p n) (x ^ p - x) = 0 := by
  apply (FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n))
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
  rw [GaloisField.finrank p hn, Nat.card_zmod]
  have hterm (i : ℕ) :
      (x ^ p - x) ^ (p ^ i) =
        x ^ (p ^ (i + 1)) - x ^ (p ^ i) := by
    change iterateFrobenius (GaloisField p n) p i (x ^ p - x) = _
    rw [map_sub]
    simp only [iterateFrobenius_def]
    congr 1
    rw [← pow_mul]
    congr 1
    simp [pow_succ, mul_comm]
  have hxp : x ^ p ^ n = x := by
    haveI := Fintype.ofFinite (GaloisField p n)
    have hc : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p n hn
    rw [← hc]
    exact FiniteField.pow_card x
  simp_rw [hterm]
  calc
    (∑ i ∈ Finset.range n,
        (x ^ (p ^ (i + 1)) - x ^ (p ^ i))) =
        x ^ (p ^ n) - x ^ (p ^ 0) :=
      Finset.sum_range_sub (fun i => x ^ (p ^ i)) n
    _ = 0 := by rw [hxp]; simp

/-- The inclusion of the prime field into the kernel of `x ↦ x^p - x`. -/
noncomputable def artinKernelMap (p n : ℕ) [Fact p.Prime] :
    ZMod p →ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearMap.codRestrict (artinSchreierLinear p n).ker
    (Algebra.linearMap (ZMod p) (GaloisField p n)) (by
      intro r
      rw [LinearMap.mem_ker, artinSchreierLinear_apply,
        show (Algebra.linearMap (ZMod p) (GaloisField p n)) r =
          algebraMap (ZMod p) (GaloisField p n) r from rfl,
        ← (algebraMap (ZMod p) (GaloisField p n)).map_pow]
      simp)

theorem artinKernelMap_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (artinKernelMap p n) := by
  constructor
  · intro a b hab
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    exact congrArg Subtype.val hab
  · intro x
    have hxpow : (x : GaloisField p n) ^ p = x := by
      have hx := x.property
      rw [LinearMap.mem_ker, artinSchreierLinear_apply, sub_eq_zero] at hx
      exact hx
    have hxbot : (x : GaloisField p n) ∈ (⊥ : Subfield (GaloisField p n)) :=
      (Subfield.mem_bot_iff_pow_eq_self (GaloisField p n) p).mpr hxpow
    obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p (GaloisField p n)).mp hxbot
    refine ⟨(z : ZMod p), ?_⟩
    apply Subtype.ext
    change algebraMap (ZMod p) (GaloisField p n) (z : ZMod p) = x
    simpa using hz

/-- The prime field is linearly equivalent to the Artin–Schreier kernel. -/
noncomputable def artinKernelEquiv (p n : ℕ) [Fact p.Prime] :
    ZMod p ≃ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearEquiv.ofBijective (artinKernelMap p n)
    (artinKernelMap_bijective p n)

theorem finrank_artin_ker (p n : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (artinSchreierLinear p n).ker = 1 := by
  rw [← (artinKernelEquiv p n).finrank_eq]
  exact Module.finrank_self (ZMod p)

theorem artin_range_eq_trace_ker (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) :
    (artinSchreierLinear p n).range =
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
  have hle : (artinSchreierLinear p n).range ≤
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, artinSchreierLinear_apply]
    exact artin_trace_zero p n hn x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hart := LinearMap.finrank_range_add_finrank_ker
    (artinSchreierLinear p n)
  rw [finrank_artin_ker, GaloisField.finrank p hn] at hart
  have htrange : (Algebra.trace (ZMod p) (GaloisField p n)).range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Algebra.trace_surjective (ZMod p) (GaloisField p n))
  have htr := LinearMap.finrank_range_add_finrank_ker
    (Algebra.trace (ZMod p) (GaloisField p n))
  rw [htrange, finrank_top, Module.finrank_self,
    GaloisField.finrank p hn] at htr
  omega

/-- The fiber of the Artin–Schreier linear map over `b`. -/
abbrev ArtinSchreierFiber (p n : ℕ) [Fact p.Prime]
    (b : GaloisField p n) :=
  {x : GaloisField p n // artinSchreierLinear p n x = b}

/-- Translation by a chosen preimage identifies a fiber with the kernel. -/
noncomputable def artinFiberEquivKernel (p n : ℕ) [Fact p.Prime]
    (b x₀ : GaloisField p n) (hx₀ : artinSchreierLinear p n x₀ = b) :
    (artinSchreierLinear p n).ker ≃ ArtinSchreierFiber p n b where
  toFun k := ⟨x₀ + k, by
    rw [map_add, hx₀, k.property, add_zero]⟩
  invFun y := ⟨y - x₀, by
    rw [LinearMap.mem_ker, map_sub, y.property, hx₀, sub_self]⟩
  left_inv k := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

theorem card_artinSchreierFiber_of_trace_eq_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n)
    (hb : Algebra.trace (ZMod p) (GaloisField p n) b = 0) :
    Nat.card (ArtinSchreierFiber p n b) = p := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  have hmem : b ∈ (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    exact (LinearMap.mem_ker).mpr hb
  rw [← artin_range_eq_trace_ker p n hn] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  calc
    Fintype.card (ArtinSchreierFiber p n b) =
      Fintype.card (artinSchreierLinear p n).ker :=
      Fintype.card_congr (artinFiberEquivKernel p n b x₀ hx₀).symm
    _ = Fintype.card (ZMod p) :=
      Fintype.card_congr (artinKernelEquiv p n).toEquiv.symm
    _ = p := ZMod.card p

end RML.ExpSum.Stepanov
end

-- rml.stepanov.curve_trace
section
/-
# Trace parametrization of the Kloosterman curve

Relates the curve `y² = (x^p-x)²-4c` to the unit parametrization `x^p-x = t+c/t` in
odd characteristic. Reference: Harcos (2015), equation (3).
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open Classical
open Polynomial

/-- Affine points on the quadratic Artin–Schreier curve. -/
abbrev QuadraticArtinCurvePoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × F // z.2 ^ 2 = (z.1 ^ p - z.1) ^ 2 - 4 * c}

/-- Unit-parameter points satisfying the Artin–Schreier equation. -/
abbrev ArtinUnitPoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × Fˣ // z.1 ^ p - z.1 = (z.2 : F) + c / (z.2 : F)}

/-- A change of variables between curve points and unit-parameter points. -/
noncomputable def quadraticArtinCurveEquivUnitPoints
    {F : Type*} [Field F] (p : ℕ) (c : F) (hc : c ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    QuadraticArtinCurvePoints p c ≃ ArtinUnitPoints p c where
  toFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := (u + z.1.2) / 2
    have ht : t ≠ 0 := by
      intro htz
      have hsum : u + z.1.2 = 0 := (div_eq_zero_iff).mp htz |>.resolve_right h2
      have hy : z.1.2 = -u := by linear_combination hsum
      have hz := z.2
      dsimp [u] at hy ⊢
      rw [hy] at hz
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      apply hc
      apply (mul_eq_zero.mp ?_).resolve_left h4
      linear_combination hz
    refine ⟨(z.1.1, Units.mk0 t ht), ?_⟩
    change u = t + c / t
    have hz := z.2
    have hprod : (u + z.1.2) * (u - z.1.2) = 4 * c := by
      dsimp [u] at hz ⊢
      linear_combination -hz
    have hquot : c / t = (u - z.1.2) / 2 := by
      apply (div_eq_iff ht).2
      dsimp [t]
      field_simp [h2]
      dsimp [u] at hprod
      linear_combination -hprod
    rw [hquot]
    dsimp [t]
    field_simp [h2]
    ring
  invFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := z.1.2
    refine ⟨(z.1.1, 2 * t - u), ?_⟩
    change (2 * t - u) ^ 2 = u ^ 2 - 4 * c
    have hz := z.2
    change u = t + c / t at hz
    have ht : t ≠ 0 := z.1.2.ne_zero
    field_simp at hz
    linear_combination -4 * hz
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [h2]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Units.ext
      dsimp
      field_simp [h2]
      ring

/-- Decompose unit-parameter points into Artin–Schreier fibers. -/
noncomputable def artinUnitEquivSigmaFiber
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) :
    ArtinUnitPoints p c ≃
      (t : (GaloisField p n)ˣ) ×
        ArtinSchreierFiber p n ((t : GaloisField p n) + c / (t : GaloisField p n)) where
  toFun z := ⟨z.1.2, ⟨z.1.1, by
    rw [artinSchreierLinear_apply]
    exact z.2⟩⟩
  invFun z := ⟨(z.2.1, z.1), by
    rw [← artinSchreierLinear_apply]
    exact z.2.2⟩
  left_inv z := by rfl
  right_inv z := by rfl

theorem card_artinSchreierFiber
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n) :
    Nat.card (ArtinSchreierFiber p n b) =
      if Algebra.trace (ZMod p) (GaloisField p n) b = 0 then p else 0 := by
  split_ifs with hb
  · exact card_artinSchreierFiber_of_trace_eq_zero p n hn b hb
  · haveI : IsEmpty (ArtinSchreierFiber p n b) := ⟨by
      intro x
      have hmem : b ∈ (artinSchreierLinear p n).range := ⟨x, x.2⟩
      rw [artin_range_eq_trace_ker p n hn, LinearMap.mem_ker] at hmem
      exact hb hmem⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem sum_stdAddChar_mul (p : ℕ) [NeZero p] [Fact p.Prime]
    (A : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (m * A)) =
      if A = 0 then (p : ℂ) else 0 := by
  by_cases hA : A = 0
  · subst A
    simp [ZMod.card p]
  · rw [if_neg hA]
    simpa [mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hA))

/-- An extension-field character sum indexed by a prime-field scalar. -/
noncomputable def extensionKloostermanScalarSum
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) (m : ZMod p) : ℂ :=
  by
    letI := Fintype.ofFinite (GaloisField p n)
    exact ∑ t : (GaloisField p n)ˣ,
      ZMod.stdAddChar
        (m * Algebra.trace (ZMod p) (GaloisField p n)
          ((t : GaloisField p n) + c / (t : GaloisField p n)))

theorem card_quadraticArtinCurve_eq_scalarSums
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p) (hn : n ≠ 0)
    (c : GaloisField p n) (hc : c ≠ 0) :
    (Nat.card (QuadraticArtinCurvePoints p c) : ℂ) =
      ∑ m : ZMod p, extensionKloostermanScalarSum p n c m := by
  letI := Fintype.ofFinite (GaloisField p n)
  letI : NeZero p := ⟨(show p.Prime from Fact.out).ne_zero⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  rw [Nat.card_congr (quadraticArtinCurveEquivUnitPoints p c hc h2)]
  rw [Nat.card_congr (artinUnitEquivSigmaFiber p n c)]
  rw [Nat.card_sigma]
  simp_rw [card_artinSchreierFiber p n hn]
  push_cast
  simp_rw [← sum_stdAddChar_mul p]
  rw [Finset.sum_comm]
  simp [extensionKloostermanScalarSum]

theorem eval_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (x : GaloisField p n) :
    (kloostermanCurvePolynomial p n c).eval x =
      (x ^ p - x) ^ 2 - 4 * algebraMap (ZMod p) (GaloisField p n) c := by
  simp only [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    eval_sub, eval_pow, eval_X, eval_C]
  rw [map_mul]
  rw [map_ofNat]

theorem card_quadraticArtinCurve_eq_hyperelliptic
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    letI := Fintype.ofFinite (GaloisField p n)
    Nat.card (QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c)) =
      (hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  let s := hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p n c)
  let e : QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c) ≃ ↑s :=
    { toFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      invFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      left_inv := fun z => by rfl
      right_inv := fun z => by rfl }
  calc
    Fintype.card (QuadraticArtinCurvePoints p
        (algebraMap (ZMod p) (GaloisField p n) c)) = Fintype.card ↑s :=
      Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

end RML.ExpSum.Stepanov
end

-- rml.stepanov.scalar_kext
section
/-
# Extension-field sums and trace scaling

Connects Carlitz’s extension sums (1969) to the trace formulation used in Harcos
(2015), §3.
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

noncomputable def extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ u : (GaloisField p n)ˣ,
    psiExt p n
      (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹)

theorem scalarTraceSum_eq_extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) (m : ZMod p) :
    extensionKloostermanScalarSum p n c m =
      extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m * c) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum extensionKloostermanAB
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg ZMod.stdAddChar
  change m • (Algebra.trace (ZMod p) (GaloisField p n))
      ((u : GaloisField p n) + c / (u : GaloisField p n)) = _
  rw [← LinearMap.map_smul]
  congr 1
  simp only [Algebra.smul_def]
  field_simp

theorem Kext_eq_extensionKloostermanAB_one
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (x + algebraMap (ZMod p) (GaloisField p n) t * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  refine Fintype.sum_equiv unitsEquivNeZero.symm
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n
        (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹))
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (1 * (u : GaloisField p n) +
          algebraMap (ZMod p) (GaloisField p n) t *
            (u : GaloisField p n)⁻¹)) ?_
  intro x
  simp

theorem scale_arg
    {F : Type*} [Field F] (M C U : F) (hM : M ≠ 0) :
    M * U + (M * C) * U⁻¹ =
      M * U + (M ^ 2 * C) * (M * U)⁻¹ := by
  rw [mul_inv_rev]
  have htail :
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
        (M * C) * U⁻¹ := by
    calc
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
          (M * M⁻¹) * ((M * C) * U⁻¹) := by
            ring
      _ = (M * C) * U⁻¹ := by
        rw [mul_inv_cancel₀ hM, one_mul]
  rw [htail]

noncomputable def extensionKloostermanAB0
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ x : GaloisField p n,
    if x = 0 then 0
    else psiExt p n (A * x + B * x⁻¹)

theorem extensionKloostermanAB_eq_AB0
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (A B : GaloisField p n) :
    extensionKloostermanAB p n A B =
      extensionKloostermanAB0 p n A B := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanAB extensionKloostermanAB0
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ) else psiExt p n (A * x + B * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n (A * x.1 + B * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n (A * x.1 + B * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  exact Fintype.sum_equiv unitsEquivNeZero
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹))
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n (A * x.1 + B * x.1⁻¹))
    (fun _ => rfl)

theorem Kext_eq_AB0_one
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB0
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h0]

theorem extensionKloostermanAB0_scaling
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB0 p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c)) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  let M0 : GaloisField p n :=
    algebraMap (ZMod p) (GaloisField p n) m
  have hM0 : M0 ≠ 0 := by
    intro hzero
    apply hm
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    simpa [M0] using hzero
  let M : (GaloisField p n)ˣ := Units.mk0 M0 hM0
  unfold extensionKloostermanAB0
  refine Fintype.sum_equiv (Units.mulLeft M)
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (algebraMap (ZMod p) (GaloisField p n) m * x +
          (algebraMap (ZMod p) (GaloisField p n) m *
            algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹))
    (fun y : GaloisField p n =>
      if y = 0 then (0 : ℂ)
      else psiExt p n
        (1 * y +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst x
    simp [M, M0]
  · have hMx : M0 * x ≠ 0 := mul_ne_zero hM0 hx
    simp only [if_neg hx]
    have hcoe : ((Units.mulLeft M) x : GaloisField p n) = M0 * x := by
      rfl
    rw [if_neg (by simpa [hcoe] using hMx)]
    apply congrArg (psiExt p n)
    change
      M0 * x +
          (M0 * algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹ =
        1 * (M0 * x) +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) *
            (M0 * x)⁻¹
    rw [one_mul, map_mul, map_pow]
    exact scale_arg M0
      (algebraMap (ZMod p) (GaloisField p n) c) x hM0

theorem extensionKloostermanAB_scaling
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      Kext p n (m ^ 2 * c) := by
  rw [extensionKloostermanAB_eq_AB0]
  rw [Kext_eq_AB0_one]
  exact extensionKloostermanAB0_scaling p n c m hm

theorem scalarTraceSum_eq_Kext_sq
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanScalarSum p n
        (algebraMap (ZMod p) (GaloisField p n) c) m =
      Kext p n (m ^ 2 * c) := by
  rw [scalarTraceSum_eq_extensionKloostermanAB]
  exact extensionKloostermanAB_scaling p n c m hm

end RML.ExpSum.Stepanov
end

-- rml.stepanov.point_count_bridge
section
/-
# From point counts to spectral sums

Connects extension Kloosterman sums and the point-count discrepancy in Harcos (2015),
equation (3).
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

theorem Kseq_eq_Kext_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) (hn : n ≠ 0) :
    Kseq p t n = by
      letI : NeZero n := ⟨hn⟩
      exact Kext p n t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

theorem scalarTraceSum_zero
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) :
    extensionKloostermanScalarSum p n c 0 =
      ((p ^ n - 1 : ℕ) : ℂ) := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum
  simp
  rw [Fintype.card_units]
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (NeZero.ne n)
  rw [hcard]

theorem errorAggregate_eq_Kext_sum
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hn : n ≠ 0) :
    errorAggregate p n c =
      -1 +
      ∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c)) := by
  classical
  unfold errorAggregate
  apply congrArg (fun z : ℂ => -1 + z)
  apply Finset.sum_congr rfl
  intro m hm
  exact Kseq_eq_Kext_of_ne_zero p n (m.1 ^ 2 * c) hn

/-- Exact point-count bridge:
the specialized affine curve defect is literally the finite aggregate consumed
in the Stepanov argument. -/
theorem pointCountError_eq_errorAggregate
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    letI := Fintype.ofFinite (GaloisField p n)
    (((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) -
        (p ^ n : ℕ) =
      errorAggregate p n c := by
  classical
  letI : NeZero n := ⟨hn⟩
  letI := Fintype.ofFinite (GaloisField p n)
  have hcurve :=
    card_quadraticArtinCurve_eq_scalarSums
      p n hpodd hn
      (algebraMap (ZMod p) (GaloisField p n) c)
      (by
        intro hzero
        apply hc
        apply FaithfulSMul.algebraMap_injective
          (ZMod p) (GaloisField p n)
        simpa using hzero)
  have hcard :=
    card_quadraticArtinCurve_eq_hyperelliptic p n c
  have hsplit :
      (∑ m : ZMod p,
          extensionKloostermanScalarSum p n
            (algebraMap (ZMod p) (GaloisField p n) c) m) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun m : ZMod p =>
        extensionKloostermanScalarSum p n
          (algebraMap (ZMod p) (GaloisField p n) c) m) 0]
    rw [scalarTraceSum_zero]
    apply congrArg (fun z : ℂ => ((p ^ n - 1 : ℕ) : ℂ) + z)
    apply Finset.sum_congr rfl
    intro m hm
    exact scalarTraceSum_eq_Kext_sq p n c m.1 m.2
  have hcurveC :
      (((hyperellipticAffinePointFinset
          (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [← hsplit]
    rw [← hcurve]
    exact_mod_cast hcard.symm
  rw [errorAggregate_eq_Kext_sum p n c hn]
  rw [hcurveC]
  have hp_pos : 0 < p ^ n :=
    pow_pos (show 0 < p from (show p.Prime from Fact.out).pos) _
  have hp1 : 1 ≤ p ^ n := by omega
  rw [Nat.cast_sub hp1]
  have hsum :
      (∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c)) =
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (c * m.1 ^ 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_comm]
  rw [hsum]
  push_cast
  ring

end RML.ExpSum.Stepanov
end

-- rml.stepanov.carlitz_roots
section
/-
# Carlitz spectral roots

Connects the two spectral roots of the Carlitz recurrence to the formulation in Harcos
(2015), equation (2).
-/

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Carlitz

noncomputable def carlitzAlpha
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (carlitz_spectral_roots_Kext p ht)

noncomputable def carlitzBeta
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))

theorem carlitzAlpha_add_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t + carlitzBeta p t = -Kext p 1 t := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).1

theorem carlitzAlpha_mul_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t * carlitzBeta p t = (p : ℂ) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.1

theorem Kext_eq_neg_root_power_sum
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (r : ℕ) :
    Kext p (r + 1) t =
      -(carlitzAlpha p t ^ (r + 1) +
        carlitzBeta p t ^ (r + 1)) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.2 r

theorem Kext_eq_neg_root_power_sum_pos
    (p n : ℕ) [Fact p.Prime] {t : ZMod p}
    (ht : t ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    RML.ExpSum.Carlitz.Kext p n t =
      -(carlitzAlpha p t ^ n + carlitzBeta p t ^ n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa [Nat.succ_eq_add_one] using
    Kext_eq_neg_root_power_sum p ht r

end RML.ExpSum.Stepanov
end

-- rml.stepanov.power_sum_spectral
section
/-
# Spectral estimates from power sums

Bounds spectral roots through Newton identities and Cauchy’s root bound, following
Harcos (2015), §3 and equations (2)–(3).
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators

open Finset

noncomputable section

theorem aeval_psum_complex {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    MvPolynomial.aeval z (MvPolynomial.psum ι ℂ k) = ∑ i, z i ^ k := by
  simp [MvPolynomial.psum]

theorem evaluated_newton_identity {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map z).esymm k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * (Finset.univ.val.map z).esymm a.1 *
            ∑ i, z i ^ a.2 := by
  have h := congrArg (MvPolynomial.eval z)
    (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
  simpa [MvPolynomial.esymm, MvPolynomial.psum,
    Finset.esymm_map_val] using h

theorem card_newton_antidiagonal (k : ℕ) :
    #{a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} = k := by
  have heq : {a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} =
      (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hak⟩
      exact ⟨by
        intro hae
        subst a
        simp at hak, ha⟩
    · rintro ⟨hane, ha⟩
      refine ⟨ha, ?_⟩
      have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      have hale : a.1 ≤ k := by omega
      exact lt_of_le_of_ne hale (by
        intro hae
        apply hane
        apply Prod.ext
        · exact hae
        · omega)
  rw [heq, Finset.card_erase_of_mem]
  · simp
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)

/-- Newton's identities bound every elementary symmetric function of the
powered family uniformly in the outer power. -/
theorem norm_esymm_power_le {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (N k : ℕ) (hN : 0 < N) :
    ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤ C ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : k = 0
      · subst k
        rw [Finset.esymm_map_val]
        simp
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hnewton := evaluated_newton_identity (fun i => z i ^ N) k
      have hterm : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal k, a.1 < k →
          ‖(-1 : ℂ) ^ a.1 *
              (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                ∑ i, (z i ^ N) ^ a.2‖ ≤ C ^ k := by
        intro a ha hak
        have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have ha2 : 0 < a.2 := by omega
        have hpow : ‖∑ i, z i ^ (N * a.2)‖ ≤ C :=
          hpower (N * a.2) (Nat.mul_pos hN ha2)
        have hesymm := ih a.1 hak
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [show (∑ i, (z i ^ N) ^ a.2) = ∑ i, z i ^ (N * a.2) by
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul]]
        calc
          ‖(Finset.univ.val.map fun i => z i ^ N).esymm a.1‖ *
              ‖∑ i, z i ^ (N * a.2)‖
              ≤ C ^ a.1 * C := mul_le_mul hesymm hpow (norm_nonneg _) (by positivity)
          _ = C ^ (a.1 + 1) := by rw [pow_succ]
          _ ≤ C ^ k := by
            exact pow_le_pow_right₀ hC (by omega)
      have hsum :
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖ ≤ k * C ^ k := by
        calc
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖
              ≤ ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  ‖(-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by
                exact norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal k with _a.1 < k, C ^ k := by
                exact Finset.sum_le_sum fun a ha => hterm a
                  (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          _ = k * C ^ k := by
                simp [card_newton_antidiagonal]
      have hleft :
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤
            k * C ^ k := by
        calc
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ =
              ‖(k : ℂ) * (Finset.univ.val.map fun i => z i ^ N).esymm k‖ := by
                simp
          _ = ‖(-1 : ℂ) ^ (k + 1) *
                ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by rw [hnewton]
          _ = ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by simp
          _ ≤ k * C ^ k := hsum
      have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      nlinarith

/-- A finite complex family with uniformly bounded positive power sums lies
in the closed unit disk. -/
theorem norm_le_one_of_power_sums_bounded {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let d := Fintype.card ι
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hpowered : ∀ N : ℕ, 0 < N → ‖z i‖ ^ N < C ^ d + 1 := by
    intro N hN
    let pN : Polynomial ℂ :=
      ∏ j : ι, (Polynomial.X - Polynomial.C (z j ^ N))
    have hpNmonic : pN.Monic := by
      simpa [pN] using
        Polynomial.monic_prod_X_sub_C (fun j => z j ^ N) Finset.univ
    have hpNne : pN ≠ 0 := hpNmonic.ne_zero
    have hpNdegree : pN.natDegree = d := by
      simpa [pN, d] using
        (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
          (R := ℂ) Finset.univ (fun j : ι => z j ^ N))
    have hroot : pN.IsRoot (z i ^ N) := by
      rw [Polynomial.IsRoot.def]
      rw [show pN = ∏ j : ι,
        (Polynomial.X - Polynomial.C (z j ^ N)) by rfl]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hcoeff : ∀ k ∈ Finset.range pN.natDegree,
        ‖pN.coeff k‖₊ ≤ ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      intro k hk
      have hkd : k < d := by simpa [hpNdegree] using hk
      have hkcard : k ≤
          (Finset.univ.val.map fun j : ι => z j ^ N).card := by
        simpa using hkd.le
      have hvieta : pN.coeff k =
          (-1 : ℂ) ^ (Fintype.card ι - k) *
            (Finset.univ.val.map fun j => z j ^ N).esymm
              (Fintype.card ι - k) := by
        simpa [pN] using
          (Multiset.prod_X_sub_C_coeff
            (Finset.univ.val.map fun j => z j ^ N) hkcard)
      rw [hvieta]
      simp only [nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
      exact_mod_cast (calc
          ‖(Finset.univ.val.map fun j => z j ^ N).esymm
                (Fintype.card ι - k)‖
              ≤ C ^ (Fintype.card ι - k) :=
                norm_esymm_power_le z C hC hpower N _ hN
          _ ≤ C ^ d := pow_le_pow_right₀ hC (by simp [d]))
    have hcauchy : pN.cauchyBound ≤
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      rw [Polynomial.cauchyBound, hpNmonic.leadingCoeff, nnnorm_one, div_one]
      simpa [add_comm] using add_le_add_right (Finset.sup_le hcoeff) 1
    have hrootBound := Polynomial.IsRoot.norm_lt_cauchyBound hpNne hroot
    have hnormpow : ‖z i ^ N‖₊ <
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := hrootBound.trans_le hcauchy
    have hnormpowR :
        (‖z i ^ N‖₊ : ℝ) <
          ((1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ : NNReal) : ℝ) :=
      (NNReal.coe_lt_coe).2 hnormpow
    change ‖z i ^ N‖ < 1 + C ^ d at hnormpowR
    simpa [norm_pow, add_comm] using hnormpowR
  by_contra hi
  have hi1 : 1 < ‖z i‖ := lt_of_not_ge hi
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C ^ d + 1) hi1
  have hNpos : 0 < N := by
    by_contra hNzero
    have : N = 0 := Nat.eq_zero_of_not_pos hNzero
    subst N
    simp only [pow_zero] at hN
    nlinarith [pow_nonneg hCnonneg d]
  exact (hpowered N hNpos).asymm hN

/-- It is enough that the power-sum bound hold from one exponent onward. -/
theorem norm_le_one_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let K := n₀ + 1
  have hK : 0 < K := by simp [K]
  have hpowK : ‖z i ^ K‖ ≤ 1 :=
    norm_le_one_of_power_sums_bounded (fun j => z j ^ K) C hC (by
      intro n hn
      rw [show (∑ j, (z j ^ K) ^ n) = ∑ j, z j ^ (K * n) by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul]]
      apply hpower
      have : K ≤ K * n := by
        nth_rewrite 1 [← mul_one K]
        exact Nat.mul_le_mul_left K hn
      exact n₀.le_succ.trans this) i
  rw [norm_pow] at hpowK
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hK.ne').mp hpowK

/-- Radius-scaled version of the eventual finite power-sum criterion. -/
theorem norm_le_radius_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (r C : ℝ) (hr : 0 < r) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C * r ^ n)
    (i : ι) : ‖z i‖ ≤ r := by
  let w : ι → ℂ := fun j => z j / (r : ℂ)
  have hw : ‖w i‖ ≤ 1 := norm_le_one_of_power_sums_eventually w C hC n₀ (by
    intro n hn
    have hrpow : 0 < r ^ n := pow_pos hr n
    rw [show (∑ j, w j ^ n) = (∑ j, z j ^ n) / (r : ℂ) ^ n by
      simp only [w, div_pow, Finset.sum_div]]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_iff₀ hrpow).2 (hpower n hn)) i
  rw [show w i = z i / (r : ℂ) by rfl, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hw
  exact (div_le_one hr).mp hw

end

end RML.ExpSum.Stepanov
end

-- rml.stepanov.spectral_bound
section
/-
# From point counts to the spectral circle

Combines the Carlitz recurrence with Stepanov point-count estimates to bound the two
spectral roots; compare Harcos (2015), §3, equations (2)–(3).
-/

namespace RML.ExpSum.Stepanov

open scoped BigOperators
open RML.ExpSum.Carlitz

abbrev CarlitzRootIndex (p : ℕ) :=
  {m : ZMod p // m ≠ 0} × Bool

noncomputable def normalizedCarlitzSquaredRoot
    (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (x : CarlitzRootIndex p) : ℂ :=
  let t := x.1.1 ^ 2 * c
  let root := if x.2 then carlitzAlpha p t else carlitzBeta p t
  root ^ 2 / (p : ℂ)

theorem natSqrt_even_primePower (p n : ℕ) :
    Nat.sqrt (p ^ (2 * n)) = p ^ n := by
  rw [show p ^ (2 * n) = (p ^ n) ^ 2 by
    rw [← pow_mul]
    congr 1
    omega]
  exact Nat.sqrt_eq' _

theorem eventually_kloostermanCurve_large
    (p : ℕ) [Fact p.Prime] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      100 * (2 * p + 1) * (Nat.sqrt (p ^ (2 * n)) + 1) <
        p ^ (2 * n) := by
  have hp1 : 1 < p := (show p.Prime from Fact.out).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (200 * (2 * p + 1)) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  rw [natSqrt_even_primePower]
  have hpowmono : p ^ n₀ ≤ p ^ n := Nat.pow_le_pow_right
    (show 0 < p from (show p.Prime from Fact.out).pos) hn
  have hconst : 200 * (2 * p + 1) < p ^ n := hn₀.trans_le hpowmono
  have hpownz : 0 < p ^ n := pow_pos
    (show 0 < p from (show p.Prime from Fact.out).pos) n
  have hone : 1 ≤ p ^ n := hpownz
  calc
    100 * (2 * p + 1) * (p ^ n + 1)
        ≤ 200 * (2 * p + 1) * p ^ n := by nlinarith
    _ < p ^ n * p ^ n := Nat.mul_lt_mul_of_pos_right hconst hpownz
    _ = p ^ (2 * n) := by rw [← pow_add]; congr 1; omega

theorem sum_normalizedCarlitzSquaredRoot_pow
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ x : CarlitzRootIndex p,
        normalizedCarlitzSquaredRoot p c x ^ n =
      (∑ m : {m : ZMod p // m ≠ 0},
        (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
          carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))) /
        (p : ℂ) ^ n := by
  rw [Fintype.sum_prod_type]
  simp only [normalizedCarlitzSquaredRoot, Fintype.sum_bool,
    if_pos, Bool.false_eq_true, if_false, div_pow, ← pow_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_div]

theorem rootPowerSum_eq_neg_errorAggregate_sub_one
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0)
    (hn : n ≠ 0) :
    (∑ m : {m : ZMod p // m ≠ 0},
      (carlitzAlpha p (m.1 ^ 2 * c) ^ n +
        carlitzBeta p (m.1 ^ 2 * c) ^ n)) =
      - errorAggregate p n c - 1 := by
  rw [errorAggregate_eq_Kext_sum p n c hn]
  have hs :
      (∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c))) =
      ∑ m : {m : ZMod p // m ≠ 0},
        -(carlitzAlpha p (m.1 ^ 2 * c) ^ n +
          carlitzBeta p (m.1 ^ 2 * c) ^ n) := by
    apply Finset.sum_congr rfl
    intro m hm
    have ht : m.1 ^ 2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 m.2) hc
    exact Kext_eq_neg_root_power_sum_pos p n ht hn
  rw [hs]
  rw [Finset.sum_neg_distrib]
  ring

theorem norm_natCast_sub_natCast_eq_intAbs (a b : ℕ) :
    ‖(a : ℂ) - (b : ℂ)‖ =
      ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by
  change ‖((a : ℤ) : ℂ) - ((b : ℤ) : ℂ)‖ = _
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]

theorem normalizedCarlitzSquaredRoot_powerSum_eventually
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ‖∑ x : CarlitzRootIndex p,
          normalizedCarlitzSquaredRoot p c x ^ n‖ ≤
        (160 * (2 * p + 1) + 2 : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_kloostermanCurve_large p
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₁ 1).trans hn
  have hlarge := hn₁ n hn1
  letI := Fintype.ofFinite (GaloisField p (2 * n))
  have hcurve := kloostermanCurve_defect_high_extension
    p (2 * n) hpodd c hc (by omega) hlarge
  have hpoint := pointCountError_eq_errorAggregate
    p (2 * n) hpodd c hc (by omega)
  let q := p ^ (2 * n)
  let card := (hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p (2 * n) c)).card
  let S : ℂ := ∑ m : {m : ZMod p // m ≠ 0},
    (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
      carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))
  have hS : S = (q : ℂ) - (card : ℂ) - 1 := by
    have hroot :=
      rootPowerSum_eq_neg_errorAggregate_sub_one p (2 * n) c hc (by omega)
    dsimp [S, q, card] at hroot ⊢
    rw [← hpoint] at hroot
    linear_combination hroot
  have hcurve' : |(card : ℤ) - (q : ℤ)| <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    simpa [card, q, natSqrt_even_primePower] using hcurve
  have hcurveR : ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    exact_mod_cast hcurve'
  rw [Int.cast_abs, Int.cast_sub] at hcurveR
  push_cast at hcurveR
  have hSnorm : ‖S‖ ≤
      (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
    rw [hS]
    apply le_of_lt
    calc
      ‖(q : ℂ) - (card : ℂ) - 1‖
          ≤ ‖(q : ℂ) - (card : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ((|(q : ℤ) - (card : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [norm_natCast_sub_natCast_eq_intAbs]
        simp
      _ = ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [abs_sub_comm]
      _ < (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) + 1 := by
        push_cast
        nlinarith [hcurveR]
      _ ≤ (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
        have hpown : (1 : ℝ) ≤ p ^ n := by
          exact_mod_cast (show 1 ≤ p ^ n from
            Nat.one_le_pow n p (show 0 < p from
              (show p.Prime from Fact.out).pos))
        push_cast
        nlinarith
  rw [sum_normalizedCarlitzSquaredRoot_pow]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpownpos : (0 : ℝ) < (p : ℝ) ^ n := by
    exact pow_pos (by exact_mod_cast
      (show 0 < p from (show p.Prime from Fact.out).pos)) n
  exact (div_le_iff₀ hpownpos).2 hSnorm

theorem normalizedCarlitzSquaredRoot_norm_le_one
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (x : CarlitzRootIndex p) :
    ‖normalizedCarlitzSquaredRoot p c x‖ ≤ 1 := by
  obtain ⟨n₀, hpower⟩ :=
    normalizedCarlitzSquaredRoot_powerSum_eventually p hpodd c hc
  apply norm_le_one_of_power_sums_eventually
    (normalizedCarlitzSquaredRoot p c)
    (160 * (2 * p + 1) + 2 : ℝ)
    (by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith)
    n₀ hpower x

theorem carlitzAlpha_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, true)
  change ‖carlitzAlpha p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

theorem carlitzBeta_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, false)
  change ‖carlitzBeta p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

end RML.ExpSum.Stepanov
end

-- rml.stepanov.prime_weil
section
/-
# The prime Kloosterman bound

Combines the spectral and point-count arguments to prove Weil’s bound (1948),
following Harcos (2015), Theorem 1, for odd primes. The case `p=2` is proved
separately.
-/

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Carlitz
open RML.ExpSum.Weil

theorem carlitzAlpha_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hAsq : ‖A‖ ^ 2 ≤ (p : ℝ) :=
    carlitzAlpha_norm_sq_le_prime p hpodd c hc m
  have hBsq : ‖B‖ ^ 2 ≤ (p : ℝ) :=
    carlitzBeta_norm_sq_le_prime p hpodd c hc m
  have hpR : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos)
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = p :=
    Real.sq_sqrt hpR.le
  have hA : ‖A‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hAsq)
  have hB : ‖B‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg B) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hBsq)
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hp_le : (p : ℝ) ≤ ‖A‖ * Real.sqrt p := by
    calc
      (p : ℝ) = ‖A‖ * ‖B‖ := hAB.symm
      _ ≤ ‖A‖ * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg A)
  have hsqrt_le : Real.sqrt p ≤ ‖A‖ := by
    have hmul :
        Real.sqrt p * Real.sqrt p ≤ ‖A‖ * Real.sqrt p := by
      rw [show Real.sqrt p * Real.sqrt p = (p : ℝ) by
        rw [← pow_two]
        exact hsqrtSq]
      exact hp_le
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hpR)
  exact le_antisymm hA hsqrt_le

theorem carlitzBeta_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd c hc m
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos))
  rw [show ‖A‖ = Real.sqrt p by simpa [A] using hA] at hAB
  have hsqrtSq : Real.sqrt (p : ℝ) * Real.sqrt p = p := by
    rw [← pow_two]
    exact Real.sq_sqrt (by
      exact_mod_cast (show 0 ≤ p from Nat.zero_le p))
  apply (mul_left_cancel₀ hsqrtpos.ne')
  rw [hAB, hsqrtSq]

theorem oneParameterPrimeWeil_odd
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p := by
  let m : {m : ZMod p // m ≠ 0} := ⟨1, one_ne_zero⟩
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd a ha m
  have hB := carlitzBeta_norm_eq_sqrt_prime p hpodd a ha m
  have hadd := carlitzAlpha_add_beta p ha
  have hk : Kext p 1 a =
      -(carlitzAlpha p a + carlitzBeta p a) := by
    have hneg := congrArg Neg.neg hadd
    simpa using hneg.symm
  rw [← Kext_one_eq_kloostermanSumPrime] 
  rw [hk]
  rw [norm_neg]
  calc
    ‖carlitzAlpha p a + carlitzBeta p a‖
        ≤ ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p := by
      have hsum :
          ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ =
            Real.sqrt p + Real.sqrt p := by
        simpa [m] using congrArg₂ (fun x y : ℝ => x + y) hA hB
      rw [hsum]
      ring

theorem oneParameterPrimeWeil_two
    (a : ZMod 2) :
    ‖kloostermanSumPrime 2 a 1‖ ≤ 2 * Real.sqrt 2 := by
  unfold kloostermanSumPrime
  calc
    ‖∑ x : ZMod 2,
        if x = 0 then 0 else
          ZMod.stdAddChar (1 * x + a * x⁻¹)‖
        ≤ ∑ x : ZMod 2,
            ‖if x = 0 then (0 : ℂ) else
              ZMod.stdAddChar (1 * x + a * x⁻¹)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod 2, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      · simp [h0]
    _ = 2 := by norm_num [ZMod.card]
    _ ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]

/-- One-parameter prime Kloosterman–Weil bound, including characteristic two. -/
theorem oneParameterPrimeWeil_proved :
    OneParameterPrimeWeil := by
  intro p hp a ha
  rcases (show p.Prime from Fact.out).eq_two_or_odd' with rfl | hpodd
  · exact oneParameterPrimeWeil_two a
  · exact oneParameterPrimeWeil_odd p hpodd a ha

end RML.ExpSum.Stepanov
end

-- rml.stepanov.prime_weil_bridge
section
/-
# Prime-bound normalization

Transfers the proved prime estimate to the coefficient convention of Harcos (2015),
equation (1), and Weil’s classical statement.
-/

namespace RML.ExpSum.Stepanov

open RML.ExpSum.Weil

/-- Prime nondegenerate Weil bound proved using the Stepanov–Carlitz route. -/
theorem primeNondegenerateWeil_proved :
    PrimeNondegenerateWeil :=
  (primeNondegenerateWeil_iff_oneParameter).2
    oneParameterPrimeWeil_proved

/-- The classical Weil statement follows from the normalization equivalence. -/
theorem weil1948PrimeKloostermanBound_proved :
    Weil1948PrimeKloostermanBound :=
  (primeNondegenerateWeil_iff_weil1948).1
    primeNondegenerateWeil_proved

end RML.ExpSum.Stepanov
end

-- rml.weil.prime_kloosterman
section
/-
# The public prime estimate

Exports Weil’s classical bound and the equivalent coefficient ordering used in Harcos
(2015), Theorem 1.
-/

namespace RML.ExpSum.Weil

/-- Fully proved prime nondegenerate Kloosterman-Weil bound, using the Stepanov–Carlitz development. -/
theorem prime_bound : PrimeNondegenerateWeil :=
  RML.ExpSum.Stepanov.primeNondegenerateWeil_proved

/-- Conventional Weil (1948) coefficient order and normalization. -/
theorem weil1948_bound : Weil1948PrimeKloostermanBound :=
  primeNondegenerateWeil_iff_weil1948.mp prime_bound

end RML.ExpSum.Weil
end

-- rml.weil.crt_and_completion
section
/-
# CRT factorization and Fourier completion

Exact Bézout/CRT factorization, reduced-modulus bounds, sharp centered Fourier
completion and weighted partial summation. The underlying techniques are standard; see
Iwaniec–Kowalski (2004), Ch. 12 §12.2, for completion methods. The declared hypotheses
govern each estimate.
-/

namespace RML.ExpSum.Weil

theorem kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    (hWeil : PrimeNondegenerateWeil)
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hnot : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p := by
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := (Real.one_le_sqrt).2 hp1
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hnot.resolve_left (by simp)
    rw [kloostermanSumPrime_zero_left p b hb]
    norm_num
    nlinarith
  · by_cases hb : b = 0
    · subst b
      rw [kloostermanSumPrime_zero_right p a ha]
      norm_num
      nlinarith
    · exact hWeil p a b ha hb

/- **CRT region**: exact unit-sum splitting via the chosen Bézout coefficients;
standard CRT, locally proved. No additional analytic hypothesis is hidden here. -/

def crtLeftCoeff (m n : ℕ) : ℤ := n.gcdA m

def crtRightCoeff (m n : ℕ) : ℤ := n.gcdB m

lemma crt_bezout
    {m n : ℕ} (hcop : m.Coprime n) :
    (n : ℤ) * crtLeftCoeff m n + (m : ℤ) * crtRightCoeff m n = 1 := by
  unfold crtLeftCoeff crtRightCoeff
  have h := Nat.gcd_eq_gcd_ab n m
  rw [Nat.Coprime.gcd_eq_one hcop.symm] at h
  simpa [add_comm] using h.symm

lemma stdAddChar_mul_eq_crt
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (t : ℤ) :
    ZMod.stdAddChar
        (((crtLeftCoeff m n) * t : ℤ) : ZMod m) *
      ZMod.stdAddChar
        (((crtRightCoeff m n) * t : ℤ) : ZMod n) =
      ZMod.stdAddChar ((t : ℤ) : ZMod (m * n)) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hbez := crt_bezout hcop
  have hbezC :
      (n : ℂ) * (crtLeftCoeff m n : ℂ) +
          (m : ℂ) * (crtRightCoeff m n : ℂ) = 1 := by
    exact_mod_cast hbez
  have hfrac :
      (crtLeftCoeff m n : ℂ) / (m : ℂ) +
          (crtRightCoeff m n : ℂ) / (n : ℂ) =
        1 / ((m : ℂ) * (n : ℂ)) := by
    field_simp [hm0, hn0]
    linear_combination hbezC
  push_cast
  calc
    2 * ↑Real.pi * Complex.I * (↑(crtLeftCoeff m n) * ↑t) / ↑m +
          2 * ↑Real.pi * Complex.I * (↑(crtRightCoeff m n) * ↑t) / ↑n =
        (2 * ↑Real.pi * Complex.I * ↑t) *
          (↑(crtLeftCoeff m n) / ↑m + ↑(crtRightCoeff m n) / ↑n) := by ring
    _ = (2 * ↑Real.pi * Complex.I * ↑t) *
          (1 / ((m : ℂ) * (n : ℂ))) := by rw [hfrac]
    _ = 2 * ↑Real.pi * Complex.I * ↑t / (↑m * ↑n) := by ring

noncomputable def kloostermanUnitSum
    (N : ℕ) [NeZero N] (a b : ZMod N) : ℂ :=
  ∑ x : (ZMod N)ˣ,
    ZMod.stdAddChar
      (b * (x : ZMod N) + a * ((x⁻¹ : (ZMod N)ˣ) : ZMod N))

lemma stdAddChar_mul_eq_crt_zmod
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (z : ZMod (m * n)) :
    ZMod.stdAddChar
        (((crtLeftCoeff m n : ℤ) : ZMod m) *
          (ZMod.chineseRemainder hcop z).1) *
      ZMod.stdAddChar
        (((crtRightCoeff m n : ℤ) : ZMod n) *
          (ZMod.chineseRemainder hcop z).2) =
      ZMod.stdAddChar z := by
  rw [← ZMod.natCast_zmod_val z]
  have hleft :
      (ZMod.chineseRemainder hcop ((z.val : ℕ) : ZMod (m * n))).1 =
        (z.val : ZMod m) := by
    simp [ZMod.chineseRemainder]
  have hright :
      (ZMod.chineseRemainder hcop ((z.val : ℕ) : ZMod (m * n))).2 =
        (z.val : ZMod n) := by
    simp [ZMod.chineseRemainder]
  rw [hleft, hright]
  simpa using (stdAddChar_mul_eq_crt hcop (z.val : ℤ))

noncomputable def crtUnitsEquiv
    {m n : ℕ} (hcop : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans
    MulEquiv.prodUnits

theorem kloostermanUnitSum_crt
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (a b : ZMod (m * n)) :
    kloostermanUnitSum (m * n) a b =
      kloostermanUnitSum m
          (((crtLeftCoeff m n : ℤ) : ZMod m) *
            (ZMod.chineseRemainder hcop a).1)
          (((crtLeftCoeff m n : ℤ) : ZMod m) *
            (ZMod.chineseRemainder hcop b).1) *
        kloostermanUnitSum n
          (((crtRightCoeff m n : ℤ) : ZMod n) *
            (ZMod.chineseRemainder hcop a).2)
          (((crtRightCoeff m n : ℤ) : ZMod n) *
            (ZMod.chineseRemainder hcop b).2) := by
  let e := crtUnitsEquiv hcop
  let α : ZMod m := ((crtLeftCoeff m n : ℤ) : ZMod m)
  let β : ZMod n := ((crtRightCoeff m n : ℤ) : ZMod n)
  let am : ZMod m := α * (ZMod.chineseRemainder hcop a).1
  let bm : ZMod m := α * (ZMod.chineseRemainder hcop b).1
  let an : ZMod n := β * (ZMod.chineseRemainder hcop a).2
  let bn : ZMod n := β * (ZMod.chineseRemainder hcop b).2
  let f : (ZMod m)ˣ → ℂ := fun x =>
    ZMod.stdAddChar (bm * (x : ZMod m) + am * ((x⁻¹ : (ZMod m)ˣ) : ZMod m))
  let g : (ZMod n)ˣ → ℂ := fun x =>
    ZMod.stdAddChar (bn * (x : ZMod n) + an * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))
  change
    (∑ x : (ZMod (m * n))ˣ,
      ZMod.stdAddChar
        (b * (x : ZMod (m * n)) + a * ((x⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n)))) =
      (∑ x : (ZMod m)ˣ, f x) * (∑ y : (ZMod n)ˣ, g y)
  calc
    (∑ x : (ZMod (m * n))ˣ,
      ZMod.stdAddChar
        (b * (x : ZMod (m * n)) + a * ((x⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n)))) =
        ∑ y : (ZMod m)ˣ × (ZMod n)ˣ, f y.1 * g y.2 := by
          apply Fintype.sum_equiv e.toEquiv
          intro x
          have hx1 :
              (((e x).1 : (ZMod m)ˣ) : ZMod m) =
                (ZMod.chineseRemainder hcop (x : ZMod (m * n))).1 := by
            rfl
          have hx2 :
              (((e x).2 : (ZMod n)ˣ) : ZMod n) =
                (ZMod.chineseRemainder hcop (x : ZMod (m * n))).2 := by
            rfl
          have heinv : e (x⁻¹) = (e x)⁻¹ := map_inv e x
          have h1u : (e (x⁻¹)).1 = (e x).1⁻¹ :=
            congrArg Prod.fst heinv
          have h2u : (e (x⁻¹)).2 = (e x).2⁻¹ :=
            congrArg Prod.snd heinv
          have hxinv1 :
              ((((e x).1)⁻¹ : (ZMod m)ˣ) : ZMod m) =
                (ZMod.chineseRemainder hcop
                  ((x⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n))).1 := by
            rw [← h1u]
            rfl
          have hxinv2 :
              ((((e x).2)⁻¹ : (ZMod n)ˣ) : ZMod n) =
                (ZMod.chineseRemainder hcop
                  ((x⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n))).2 := by
            rw [← h2u]
            rfl
          have hchar := stdAddChar_mul_eq_crt_zmod hcop
            (b * (x : ZMod (m * n)) +
              a * ((x⁻¹ : (ZMod (m * n))ˣ) : ZMod (m * n)))
          rw [← hchar]
          dsimp [f, g, am, bm, an, bn, α, β]
          rw [hx1, hx2, hxinv1, hxinv2]
          simp
          apply congrArg₂ (· * ·)
          · congr 1
            ring
          · congr 1
            ring
    _ = ∑ x : (ZMod m)ˣ, ∑ y : (ZMod n)ˣ, f x * g y := by
          rw [Fintype.sum_prod_type]
    _ = (∑ x : (ZMod m)ˣ, f x) * (∑ y : (ZMod n)ˣ, g y) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]

theorem kloostermanUnitSum_prime_eq
    (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    kloostermanUnitSum p a b = kloostermanSumPrime p a b := by
  unfold kloostermanUnitSum kloostermanSumPrime
  calc
    (∑ x : (ZMod p)ˣ,
      ZMod.stdAddChar
        (b * (x : ZMod p) + a * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      ∑ y : {x : ZMod p // x ≠ 0},
        ZMod.stdAddChar (b * y.1 + a * y.1⁻¹) := by
          apply Fintype.sum_equiv unitsEquivNeZero
          intro x
          rw [unitsEquivNeZero_apply_coe, ZMod.inv_coe_unit]
    _ = ∑ x : ZMod p,
        if x = 0 then 0 else ZMod.stdAddChar (b * x + a * x⁻¹) := by
          rw [show (∑ y : {x : ZMod p // x ≠ 0},
              ZMod.stdAddChar (b * y.1 + a * y.1⁻¹)) =
              ∑ x ∈ (Finset.univ.filter fun x : ZMod p => x ≠ 0),
                ZMod.stdAddChar (b * x + a * x⁻¹) by
                simpa using
                  (Finset.sum_subtype_eq_sum_filter
                    (s := (Finset.univ : Finset (ZMod p)))
                    (f := fun x : ZMod p =>
                      ZMod.stdAddChar (b * x + a * x⁻¹))
                    (p := fun x : ZMod p => x ≠ 0))]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h0 : x = 0 <;> simp [h0]

theorem norm_kloostermanUnitSum_crt
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (a b : ZMod (m * n)) :
    ‖kloostermanUnitSum (m * n) a b‖ =
      ‖kloostermanUnitSum m
          (((crtLeftCoeff m n : ℤ) : ZMod m) *
            (ZMod.chineseRemainder hcop a).1)
          (((crtLeftCoeff m n : ℤ) : ZMod m) *
            (ZMod.chineseRemainder hcop b).1)‖ *
        ‖kloostermanUnitSum n
          (((crtRightCoeff m n : ℤ) : ZMod n) *
            (ZMod.chineseRemainder hcop a).2)
          (((crtRightCoeff m n : ℤ) : ZMod n) *
            (ZMod.chineseRemainder hcop b).2)‖ := by
  rw [kloostermanUnitSum_crt hcop]
  exact norm_mul _ _

theorem kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero
    (hWeil : PrimeNondegenerateWeil)
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hnot : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanUnitSum p a b‖ ≤ 2 * Real.sqrt p := by
  rw [kloostermanUnitSum_prime_eq]
  exact kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    hWeil p a b hnot

lemma crtLeftCoeff_isUnit
    {m n : ℕ} [NeZero m] (hcop : m.Coprime n) :
    IsUnit (((crtLeftCoeff m n : ℤ) : ZMod m)) := by
  have hmul :
      (n : ZMod m) * (((crtLeftCoeff m n : ℤ) : ZMod m)) = 1 := by
    unfold crtLeftCoeff
    rw [CharP.intCast_mul_natCast_gcdA_eq_gcd]
    simp [Nat.Coprime.gcd_eq_one hcop.symm]
  exact IsUnit.of_mul_eq_one (n : ZMod m) (by simpa [mul_comm] using hmul)

lemma crtRightCoeff_isUnit
    {m n : ℕ} [NeZero n] (hcop : m.Coprime n) :
    IsUnit (((crtRightCoeff m n : ℤ) : ZMod n)) := by
  have hbez := crt_bezout hcop
  have hbezZ :
      (n : ZMod n) * (((crtLeftCoeff m n : ℤ) : ZMod n)) +
          (m : ZMod n) * (((crtRightCoeff m n : ℤ) : ZMod n)) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod n)) hbez
    simpa using h
  have hmul :
      (m : ZMod n) * (((crtRightCoeff m n : ℤ) : ZMod n)) = 1 := by
    simpa using hbezZ
  exact IsUnit.of_mul_eq_one (m : ZMod n) (by simpa [mul_comm] using hmul)

lemma crt_local_left_isUnit
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) {a : ZMod (m * n)} (ha : IsUnit a) :
    IsUnit
      ((((crtLeftCoeff m n : ℤ) : ZMod m) *
        (ZMod.chineseRemainder hcop a).1)) := by
  have hpair : IsUnit (ZMod.chineseRemainder hcop a) :=
    ha.map (ZMod.chineseRemainder hcop).toMonoidHom
  have hproj : IsUnit (ZMod.chineseRemainder hcop a).1 :=
    (Prod.isUnit_iff.mp hpair).1
  exact (crtLeftCoeff_isUnit hcop).mul hproj

lemma crt_local_right_isUnit
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) {a : ZMod (m * n)} (ha : IsUnit a) :
    IsUnit
      ((((crtRightCoeff m n : ℤ) : ZMod n) *
        (ZMod.chineseRemainder hcop a).2)) := by
  have hpair : IsUnit (ZMod.chineseRemainder hcop a) :=
    ha.map (ZMod.chineseRemainder hcop).toMonoidHom
  have hproj : IsUnit (ZMod.chineseRemainder hcop a).2 :=
    (Prod.isUnit_iff.mp hpair).2
  exact (crtRightCoeff_isUnit hcop).mul hproj

theorem kloostermanUnitSum_prod_primes_le
    (hWeil : PrimeNondegenerateWeil) :
    ∀ (s : Finset ℕ) (Q : ℕ)
      (hQ : Q = ∏ p ∈ s, p) (hQ0 : Q ≠ 0)
      (hsprime : ∀ p ∈ s, p.Prime)
      (a b : ZMod Q), IsUnit a →
        ‖@kloostermanUnitSum Q ⟨hQ0⟩ a b‖ ≤
          (2 : ℝ) ^ s.card * Real.sqrt Q := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro Q hQ hQ0 hsprime a b ha
      subst Q
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero,
        Nat.cast_one, Real.sqrt_one, one_mul] at a b ha ⊢
      simpa [kloostermanUnitSum, Subsingleton.elim a 0,
        Subsingleton.elim b 0]
  | @insert p s hpnot ih =>
      intro Q hQ hQ0 hsprime a b ha
      have hpP : p.Prime := hsprime p (by simp)
      have hsP : ∀ r ∈ s, r.Prime := by
        intro r hr
        exact hsprime r (by simp [hr])
      let M : ℕ := ∏ r ∈ s, r
      have hM0 : M ≠ 0 := by
        dsimp [M]
        exact Finset.prod_ne_zero_iff.mpr fun r hr => (hsP r hr).ne_zero
      have hQeq : Q = p * M := by
        calc
          Q = ∏ r ∈ insert p s, r := hQ
          _ = p * M := by simp [M, hpnot]
      clear hQ
      subst Q
      letI : NeZero M := ⟨hM0⟩
      letI : Fact p.Prime := ⟨hpP⟩
      letI : NeZero (p * M) := ⟨mul_ne_zero hpP.ne_zero hM0⟩
      have hcop : p.Coprime M := by
        apply hpP.coprime_iff_not_dvd.mpr
        intro hpd
        have hex := (hpP.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hpd
        rcases hex with ⟨r, hr, hpr⟩
        have hrP := hsP r hr
        have hrpeq : r = p := (hrP.dvd_iff_eq hpP.ne_one).mp hpr
        exact hpnot (hrpeq ▸ hr)
      have haP :
          IsUnit
            ((((crtLeftCoeff p M : ℤ) : ZMod p) *
              (ZMod.chineseRemainder hcop a).1)) :=
        crt_local_left_isUnit hcop ha
      have haM :
          IsUnit
            ((((crtRightCoeff p M : ℤ) : ZMod M) *
              (ZMod.chineseRemainder hcop a).2)) :=
        crt_local_right_isUnit hcop ha
      have hprime :
          ‖kloostermanUnitSum p
              (((crtLeftCoeff p M : ℤ) : ZMod p) *
                (ZMod.chineseRemainder hcop a).1)
              (((crtLeftCoeff p M : ℤ) : ZMod p) *
                (ZMod.chineseRemainder hcop b).1)‖ ≤
            2 * Real.sqrt p := by
        apply kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero
          hWeil p
        exact Or.inl haP.ne_zero
      have hrec :
          ‖kloostermanUnitSum M
              (((crtRightCoeff p M : ℤ) : ZMod M) *
                (ZMod.chineseRemainder hcop a).2)
              (((crtRightCoeff p M : ℤ) : ZMod M) *
                (ZMod.chineseRemainder hcop b).2)‖ ≤
            (2 : ℝ) ^ s.card * Real.sqrt M := by
        exact ih M rfl hM0 hsP _ _ haM
      rw [norm_kloostermanUnitSum_crt hcop]
      calc
        _ ≤ (2 * Real.sqrt p) *
              ((2 : ℝ) ^ s.card * Real.sqrt M) :=
          mul_le_mul hprime hrec (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (insert p s).card *
              Real.sqrt ((p : ℝ) * (M : ℝ)) := by
          rw [Finset.card_insert_of_notMem hpnot, pow_succ]
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ p)]
          ring
        _ = (2 : ℝ) ^ (insert p s).card *
              Real.sqrt (((p * M : ℕ) : ℝ)) := by
          rw [Nat.cast_mul]

theorem kloostermanUnitSum_squarefree_unit_le
    (hWeil : PrimeNondegenerateWeil)
    {q : ℕ} [NeZero q] (hsq : Squarefree q)
    (a b : ZMod q) (ha : IsUnit a) :
    ‖kloostermanUnitSum q a b‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * Real.sqrt q := by
  exact kloostermanUnitSum_prod_primes_le hWeil
    q.primeFactors q
    (Nat.prod_primeFactors_of_squarefree hsq).symm
    (NeZero.ne q)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    a b ha

/- **Reduction region**: bound for a source-defined reduced modulus/sum.
No theorem here identifies that reduced sum with a full-modulus sum. -/

def reducedDivisor (A q : ℕ) : ℕ := Nat.gcd A q

def reducedModulus (A q : ℕ) : ℕ := q / reducedDivisor A q

def reducedNumerator (A q : ℕ) : ℕ := A / reducedDivisor A q

lemma reducedNumerator_coprime_reducedModulus
    {A q : ℕ} (hq : 0 < q) :
    (reducedNumerator A q).Coprime (reducedModulus A q) := by
  unfold reducedNumerator reducedModulus reducedDivisor
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right A hq)

lemma reducedModulus_dvd
    {A q : ℕ} :
    reducedModulus A q ∣ q := by
  unfold reducedModulus reducedDivisor
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A q)

lemma reducedModulus_pos
    {A q : ℕ} (hq : 0 < q) :
    0 < reducedModulus A q := by
  unfold reducedModulus reducedDivisor
  apply Nat.div_pos
  · exact Nat.gcd_le_right A hq
  · exact Nat.gcd_pos_of_pos_right A hq

lemma reducedModulus_squarefree
    {A q : ℕ} (hsq : Squarefree q) :
    Squarefree (reducedModulus A q) :=
  hsq.squarefree_of_dvd reducedModulus_dvd

lemma reducedNumerator_isUnit
    {A q : ℕ} (hq : 0 < q) :
    IsUnit ((reducedNumerator A q : ℕ) : ZMod (reducedModulus A q)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact reducedNumerator_coprime_reducedModulus hq

theorem kloostermanUnitSum_reduced_le
    (hWeil : PrimeNondegenerateWeil)
    {A q : ℕ} (hq : 0 < q) (hsq : Squarefree q)
    (b : ZMod (reducedModulus A q)) :
    letI : NeZero (reducedModulus A q) :=
      ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
    ‖kloostermanUnitSum (reducedModulus A q)
        (reducedNumerator A q : ZMod (reducedModulus A q)) b‖ ≤
      (2 : ℝ) ^ (reducedModulus A q).primeFactors.card *
        Real.sqrt (reducedModulus A q) := by
  letI : NeZero (reducedModulus A q) :=
    ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
  exact kloostermanUnitSum_squarefree_unit_le hWeil
    (reducedModulus_squarefree hsq)
    (reducedNumerator A q : ZMod (reducedModulus A q)) b
    (reducedNumerator_isUnit hq)

/- **Completion region**: character orthogonality, full finite DFT and
sharp interval Fourier completion; method context [IwaniecKowalski2004]. -/

def zmodFrequencyDistance {N : ℕ} [NeZero N] (h : ZMod N) : ℕ :=
  min h.val (N - h.val)

lemma zmodFrequencyDistance_pos
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) :
    0 < zmodFrequencyDistance h := by
  unfold zmodFrequencyDistance
  have hv0 : 0 < h.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).2 hh)
  have hvlt : h.val < N := ZMod.val_lt h
  exact lt_min hv0 (Nat.sub_pos_of_lt hvlt)

lemma two_mul_zmodFrequencyDistance_le
    {N : ℕ} [NeZero N] (h : ZMod N) :
    2 * zmodFrequencyDistance h ≤ N := by
  unfold zmodFrequencyDistance
  have h1 : min h.val (N - h.val) ≤ h.val := min_le_left _ _
  have h2 : min h.val (N - h.val) ≤ N - h.val := min_le_right _ _
  have hvlt : h.val < N := ZMod.val_lt h
  omega

lemma stdAddChar_chord_lower
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) :
    (4 : ℝ) * zmodFrequencyDistance h / N ≤
      ‖ZMod.stdAddChar h - 1‖ := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (NeZero.pos N)
  have hkpos : (0 : ℝ) < zmodFrequencyDistance h := by
    exact_mod_cast zmodFrequencyDistance_pos hh
  have h2k : (2 : ℝ) * zmodFrequencyDistance h ≤ N := by
    exact_mod_cast two_mul_zmodFrequencyDistance_le h
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let x : ℝ := Real.pi * (h.val : ℝ) / N
  let k : ℕ := zmodFrequencyDistance h
  have hsin :
      (2 : ℝ) * k / N ≤ |Real.sin x| := by
    by_cases hsmall : h.val ≤ N - h.val
    · have hk : k = h.val := by
        dsimp [k, zmodFrequencyDistance]
        exact min_eq_left hsmall
      have hx0 : 0 ≤ x := by
        dsimp [x]
        positivity
      have hxhalf : x ≤ Real.pi / 2 := by
        dsimp [x]
        have hv : (2 : ℝ) * h.val ≤ N := by
          exact_mod_cast (by omega : 2 * h.val ≤ N)
        apply (div_le_iff₀ hNpos).2
        nlinarith
      have hs := Real.mul_le_sin hx0 hxhalf
      have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0
        (hxhalf.trans (by linarith [Real.pi_pos]))
      rw [abs_of_nonneg hsin0, hk]
      calc
        (2 : ℝ) * h.val / N =
            (2 / Real.pi) * x := by
              dsimp [x]
              field_simp [hNpos.ne', Real.pi_ne_zero]
        _ ≤ Real.sin x := hs
    · have hbig : N - h.val ≤ h.val := by omega
      have hk : k = N - h.val := by
        dsimp [k, zmodFrequencyDistance]
        exact min_eq_right hbig
      let y : ℝ := Real.pi * ((N - h.val : ℕ) : ℝ) / N
      have hy0 : 0 ≤ y := by
        dsimp [y]
        positivity
      have hyhalf : y ≤ Real.pi / 2 := by
        dsimp [y]
        have hv : (2 : ℝ) * (N - h.val : ℕ) ≤ N := by
          exact_mod_cast (by omega : 2 * (N - h.val) ≤ N)
        apply (div_le_iff₀ hNpos).2
        nlinarith
      have hxy : y = Real.pi - x := by
        dsimp [x, y]
        have hvlt : h.val < N := ZMod.val_lt h
        rw [Nat.cast_sub (Nat.le_of_lt hvlt)]
        field_simp [hNpos.ne']
      have hs := Real.mul_le_sin hy0 hyhalf
      have hsin0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0
        (hyhalf.trans (by linarith [Real.pi_pos]))
      have hsineq : Real.sin y = Real.sin x := by
        rw [hxy, Real.sin_pi_sub]
      rw [← hsineq, abs_of_nonneg hsin0, hk]
      calc
        (2 : ℝ) * (N - h.val : ℕ) / N =
            (2 / Real.pi) * y := by
              dsimp [y]
              field_simp [hNpos.ne', Real.pi_ne_zero]
        _ ≤ Real.sin y := hs
  have hnorm :
      ‖ZMod.stdAddChar h - 1‖ =
        2 * |Real.sin x| := by
    rw [← ZMod.natCast_zmod_val h]
    have hcast :
        ((h.val : ℕ) : ZMod N) = ((h.val : ℤ) : ZMod N) := by
      norm_cast
    rw [hcast, ZMod.stdAddChar_coe]
    have hexp :
        Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ((h.val : ℤ) : ℂ) / (N : ℂ)) =
          Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) := by
      congr 1
      dsimp [x]
      push_cast
      ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp [Real.norm_eq_abs]
  rw [hnorm]
  calc
    (4 : ℝ) * zmodFrequencyDistance h / N =
        2 * ((2 : ℝ) * k / N) := by
          dsimp [k]
          ring
    _ ≤ 2 * |Real.sin x| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)

noncomputable def unitsEquivIsUnitSubtype (M : Type*) [Monoid M] :
    Mˣ ≃ {x : M // IsUnit x} where
  toFun u := ⟨u, u.isUnit⟩
  invFun x := x.2.unit
  left_inv u := by
    apply Units.ext
    simp [IsUnit.unit_of_val_units]
  right_inv x := by
    apply Subtype.ext
    exact x.2.unit_spec

noncomputable def reciprocalPhase
    (N : ℕ) [NeZero N] (a x : ZMod N) : ℂ :=
  if IsUnit x then ZMod.stdAddChar (a * x⁻¹) else 0

noncomputable def reciprocalMean
    (N : ℕ) [NeZero N] (a : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ x : ZMod N, reciprocalPhase N a x

noncomputable def centeredReciprocalPhase
    (N : ℕ) [NeZero N] (a x : ZMod N) : ℂ :=
  reciprocalPhase N a x - reciprocalMean N a

lemma sum_centeredReciprocalPhase_eq_zero
    (N : ℕ) [NeZero N] (a : ZMod N) :
    ∑ x : ZMod N, centeredReciprocalPhase N a x = 0 := by
  unfold centeredReciprocalPhase reciprocalMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp [nsmul_eq_mul, hN]

lemma sum_reciprocalPhase_eq_kloostermanUnitSum
    (N : ℕ) [NeZero N] (a b : ZMod N) :
    (∑ x : ZMod N,
      ZMod.stdAddChar (b * x) * reciprocalPhase N a x) =
      kloostermanUnitSum N a b := by
  unfold reciprocalPhase kloostermanUnitSum
  calc
    (∑ x : ZMod N,
      ZMod.stdAddChar (b * x) *
        (if IsUnit x then ZMod.stdAddChar (a * x⁻¹) else 0)) =
      ∑ x ∈ (Finset.univ.filter fun x : ZMod N => IsUnit x),
        ZMod.stdAddChar (b * x + a * x⁻¹) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hu : IsUnit x
          · simp [hu, AddChar.map_add_eq_mul]
          · simp [hu]
    _ = ∑ y : {x : ZMod N // IsUnit x},
        ZMod.stdAddChar (b * y.1 + a * y.1⁻¹) := by
          symm
          simpa using
            (Finset.sum_subtype_eq_sum_filter
              (s := (Finset.univ : Finset (ZMod N)))
              (f := fun x : ZMod N =>
                ZMod.stdAddChar (b * x + a * x⁻¹))
              (p := fun x : ZMod N => IsUnit x))
    _ = ∑ u : (ZMod N)ˣ,
        ZMod.stdAddChar
          (b * (u : ZMod N) +
            a * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
          symm
          apply Fintype.sum_equiv (unitsEquivIsUnitSubtype (ZMod N))
          intro u
          simp [unitsEquivIsUnitSubtype, ZMod.inv_coe_unit]

lemma dft_centeredReciprocalPhase_nonzero
    (N : ℕ) [NeZero N] (a : ZMod N) {h : ZMod N} (hh : h ≠ 0) :
    ZMod.dft (centeredReciprocalPhase N a) h =
      kloostermanUnitSum N a (-h) := by
  rw [ZMod.dft_apply]
  unfold centeredReciprocalPhase
  simp only [smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hchar :
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * h))) = 0 := by
    have hprim : (ZMod.stdAddChar (N := N)).IsPrimitive :=
      ZMod.isPrimitive_stdAddChar N
    have hne :
        (ZMod.stdAddChar (N := N)).mulShift (-h) ≠ 1 :=
      hprim (neg_ne_zero.mpr hh)
    have hz := AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply, mul_comm] using hz
  calc
    (∑ j : ZMod N,
      ZMod.stdAddChar (-(j * h)) *
        reciprocalPhase N a j) -
        ∑ j : ZMod N,
          ZMod.stdAddChar (-(j * h)) *
            reciprocalMean N a =
      ∑ j : ZMod N,
        ZMod.stdAddChar ((-h) * j) *
          reciprocalPhase N a j := by
            have hconst :
                (∑ j : ZMod N,
                  ZMod.stdAddChar (-(j * h)) *
                    reciprocalMean N a) = 0 := by
              rw [← Finset.sum_mul, hchar, zero_mul]
            rw [hconst, sub_zero]
            apply Finset.sum_congr rfl
            intro j hj
            congr 2
            ring
    _ = kloostermanUnitSum N a (-h) := by
          simpa [neg_mul, mul_comm] using
            sum_reciprocalPhase_eq_kloostermanUnitSum N a (-h)

/-- Bézout/CRT factorization of the standard additive character on a coprime
product modulus. The local shifts are units modulo the opposite factors. -/
theorem stdAddChar_crt_bezout
    {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : m.Coprime n) (y : ℤ) :
    ZMod.stdAddChar (y : ZMod (m * n)) =
      ZMod.stdAddChar ((n.gcdA m * y : ℤ) : ZMod m) *
      ZMod.stdAddChar ((n.gcdB m * y : ℤ) : ZMod n) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hbez : (1 : ℤ) =
      (n : ℤ) * n.gcdA m + (m : ℤ) * n.gcdB m := by
    simpa [hcop.symm.gcd_eq_one] using (Nat.gcd_eq_gcd_ab n m)
  have hbezC : (1 : ℂ) =
      (n : ℂ) * (n.gcdA m : ℂ) + (m : ℂ) * (n.gcdB m : ℂ) := by
    exact_mod_cast hbez
  push_cast
  field_simp [hm0, hn0]
  rw [← hbezC]
  ring

lemma norm_stdAddChar_eq_one
    (N : ℕ) [NeZero N] (h : ZMod N) :
    ‖ZMod.stdAddChar h‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Geometric kernel bound for a nonzero Fourier frequency. This is the
finite-completion denominator estimate used after centering. -/
theorem geometricKernel_norm_le
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, (ZMod.stdAddChar h) ^ j‖ ≤
      (N : ℝ) / (2 * zmodFrequencyDistance h) := by
  let z : ℂ := ZMod.stdAddChar h
  let S : ℂ := ∑ j ∈ Finset.range L, z ^ j
  have hz1 : ‖z‖ = 1 := by
    dsimp [z]
    exact norm_stdAddChar_eq_one N h
  have hnum : ‖z ^ L - 1‖ ≤ 2 := by
    calc
      ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz1]
  have hgeom : S * (z - 1) = z ^ L - 1 := by
    dsimp [S]
    exact geom_sum_mul z L
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hnum
  have hchord :
      (4 : ℝ) * zmodFrequencyDistance h / N ≤ ‖z - 1‖ := by
    dsimp [z]
    exact stdAddChar_chord_lower hh
  have hS : 0 ≤ ‖S‖ := norm_nonneg _
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hd : (0 : ℝ) < zmodFrequencyDistance h := by
    exact_mod_cast zmodFrequencyDistance_pos hh
  have haux :
      ‖S‖ * ((4 : ℝ) * zmodFrequencyDistance h / N) ≤ 2 := by
    calc
      ‖S‖ * ((4 : ℝ) * zmodFrequencyDistance h / N) ≤
          ‖S‖ * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_left hchord hS
      _ ≤ 2 := hprod
  apply (le_div_iff₀ (show 0 < (2 : ℝ) * zmodFrequencyDistance h by positivity)).2
  have hscaled := mul_le_mul_of_nonneg_left haux hN.le
  field_simp [hN.ne'] at hscaled
  nlinarith

lemma sum_Ico_one_inv_le_harmonic (N : ℕ) :
    (∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹)) ≤ (harmonic N : ℝ) := by
  have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.le⟩
  calc
    (∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹)) ≤
        ∑ i ∈ Finset.Icc 1 N, ((i : ℝ)⁻¹) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i hi hin
          positivity
    _ = (harmonic N : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
            Rat.cast_natCast]

lemma sum_Ico_reflected_inv_eq (N : ℕ) :
    (∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹)) =
      ∑ i ∈ Finset.Ico 1 N, ((i : ℝ)⁻¹) := by
  apply Finset.sum_bij (fun i hi => N - i)
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_Ico] at hi hj
    omega
  · intro j hj
    refine ⟨N - j, ?_, ?_⟩
    · simp only [Finset.mem_Ico] at hj ⊢
      omega
    · simp only [Finset.mem_Ico] at hj
      omega
  · intro i hi
    rfl

lemma zmod_finEquiv_val
    {N : ℕ} [NeZero N] (i : Fin N) :
    ((ZMod.finEquiv N) i).val = i.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

lemma zmod_finEquiv_eq_zero_iff
    {N : ℕ} [NeZero N] (i : Fin N) :
    (ZMod.finEquiv N) i = 0 ↔ i.val = 0 := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [zmod_finEquiv_val] using hv
  · intro h
    have hi : i = 0 := by
      apply Fin.ext
      simpa using h
    subst i
    simp

lemma fin_sum_inv_val_eq_Ico (N : ℕ) :
    (∑ i : Fin N, if i.val = 0 then (0 : ℝ) else (i.val : ℝ)⁻¹) =
      ∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹ := by
  calc
    (∑ i : Fin N, if i.val = 0 then (0 : ℝ) else (i.val : ℝ)⁻¹) =
        ∑ i ∈ Finset.range N, if i = 0 then (0 : ℝ) else (i : ℝ)⁻¹ := by
          simpa using
            (Fin.sum_univ_eq_sum_range
              (fun i : ℕ => if i = 0 then (0 : ℝ) else (i : ℝ)⁻¹) N)
    _ = ∑ i ∈ (Finset.range N).filter (fun i => i ≠ 0), (i : ℝ)⁻¹ := by
          symm
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h0 : i = 0 <;> simp [h0]
    _ = ∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹ := by
          congr 1
          ext i
          simp
          omega

lemma fin_sum_inv_complement_eq_Ico_reflected (N : ℕ) :
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ) else (((N - i.val : ℕ) : ℝ)⁻¹)) =
      ∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹) := by
  calc
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ) else (((N - i.val : ℕ) : ℝ)⁻¹)) =
        ∑ i ∈ Finset.range N,
          if i = 0 then (0 : ℝ) else (((N - i : ℕ) : ℝ)⁻¹) := by
            simpa using
              (Fin.sum_univ_eq_sum_range
                (fun i : ℕ =>
                  if i = 0 then (0 : ℝ)
                  else (((N - i : ℕ) : ℝ)⁻¹)) N)
    _ = ∑ i ∈ (Finset.range N).filter (fun i => i ≠ 0),
          (((N - i : ℕ) : ℝ)⁻¹) := by
            symm
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h0 : i = 0 <;> simp [h0]
    _ = ∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹) := by
            congr 1
            ext i
            simp
            omega

/-- Harmonic mass of all nonzero Fourier frequencies, in the symmetric
distance normalization used by the geometric kernel. -/
theorem frequencyReciprocalMass_le_two_harmonic
    (N : ℕ) [NeZero N] :
    (∑ h : ZMod N,
      if h = 0 then (0 : ℝ)
      else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) ≤
      2 * (harmonic N : ℝ) := by
  have hfin :
      (∑ h : ZMod N,
        if h = 0 then (0 : ℝ)
        else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) =
      ∑ i : Fin N,
        if i.val = 0 then (0 : ℝ)
        else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹ := by
    symm
    apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    intro i
    change
      (if i.val = 0 then (0 : ℝ)
       else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) =
      (if (ZMod.finEquiv N) i = 0 then (0 : ℝ)
       else ((zmodFrequencyDistance ((ZMod.finEquiv N) i) : ℕ) : ℝ)⁻¹)
    by_cases h0 : i.val = 0
    · have hz : (ZMod.finEquiv N) i = 0 :=
        (zmod_finEquiv_eq_zero_iff i).2 h0
      simp [h0, hz]
    · have hz : (ZMod.finEquiv N) i ≠ 0 := by
        intro hz
        exact h0 ((zmod_finEquiv_eq_zero_iff i).1 hz)
      simp [h0, hz, zmodFrequencyDistance, zmod_finEquiv_val]
  rw [hfin]
  have hterm : ∀ i : Fin N,
      (if i.val = 0 then (0 : ℝ)
        else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) ≤
      (if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
      (if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹)) := by
    intro i
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [h0, if_false]
      have hiv : 0 < i.val := Nat.pos_of_ne_zero h0
      have hic : 0 < N - i.val := Nat.sub_pos_of_lt i.isLt
      by_cases hle : i.val ≤ N - i.val
      · rw [min_eq_left hle]
        have hnon : 0 ≤ (((N - i.val : ℕ) : ℝ)⁻¹) := by positivity
        linarith
      · have hge : N - i.val ≤ i.val := Nat.le_of_not_ge hle
        rw [min_eq_right hge]
        have hnon : 0 ≤ ((i.val : ℝ)⁻¹) := by positivity
        linarith
  calc
    (∑ i : Fin N,
      if i.val = 0 then (0 : ℝ)
      else ((min i.val (N - i.val) : ℕ) : ℝ)⁻¹) ≤
        ∑ i : Fin N,
          ((if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
           (if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹))) := by
            exact Finset.sum_le_sum fun i hi => hterm i
    _ = (∑ i : Fin N, if i.val = 0 then 0 else (i.val : ℝ)⁻¹) +
        (∑ i : Fin N,
          if i.val = 0 then 0 else (((N - i.val : ℕ) : ℝ)⁻¹)) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹) +
        (∑ i ∈ Finset.Ico 1 N, (((N - i : ℕ) : ℝ)⁻¹)) := by
          rw [fin_sum_inv_val_eq_Ico, fin_sum_inv_complement_eq_Ico_reflected]
    _ = 2 * (∑ i ∈ Finset.Ico 1 N, (i : ℝ)⁻¹) := by
          rw [sum_Ico_reflected_inv_eq]
          ring
    _ ≤ 2 * (harmonic N : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (sum_Ico_one_inv_le_harmonic N) (by norm_num)

theorem frequencyReciprocalMass_le_log
    (N : ℕ) [NeZero N] :
    (∑ h : ZMod N,
      if h = 0 then (0 : ℝ)
      else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) ≤
      2 * (1 + Real.log N) := by
  calc
    _ ≤ 2 * (harmonic N : ℝ) :=
      frequencyReciprocalMass_le_two_harmonic N
    _ ≤ 2 * (1 + Real.log N) := by
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by norm_num)

noncomputable def intervalCharacterKernel
    (N : ℕ) [NeZero N] (h x : ZMod N) (L : ℕ) : ℂ :=
  ∑ j ∈ Finset.range L,
    ZMod.stdAddChar (h * (x + (j : ZMod N)))

lemma intervalCharacterKernel_eq
    (N : ℕ) [NeZero N] (h x : ZMod N) (L : ℕ) :
    intervalCharacterKernel N h x L =
      ZMod.stdAddChar (h * x) *
        (∑ j ∈ Finset.range L, (ZMod.stdAddChar h) ^ j) := by
  unfold intervalCharacterKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_add, AddChar.map_add_eq_mul]
  congr 1
  have hpow :
      ZMod.stdAddChar (h * (j : ZMod N)) =
        (ZMod.stdAddChar h) ^ j := by
    rw [mul_comm]
    simpa [nsmul_eq_mul] using
      (AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N := N)) j h)
  exact hpow

theorem intervalCharacterKernel_norm_le
    {N : ℕ} [NeZero N] {h : ZMod N} (hh : h ≠ 0)
    (x : ZMod N) (L : ℕ) :
    ‖intervalCharacterKernel N h x L‖ ≤
      (N : ℝ) / (2 * zmodFrequencyDistance h) := by
  rw [intervalCharacterKernel_eq, norm_mul, norm_stdAddChar_eq_one, one_mul]
  exact geometricKernel_norm_le hh L

noncomputable def centeredIntervalSum
    (N : ℕ) [NeZero N] (a x : ZMod N) (L : ℕ) : ℂ :=
  ∑ j ∈ Finset.range L,
    centeredReciprocalPhase N a (x + (j : ZMod N))

lemma centeredReciprocalPhase_fourier_inversion
    (N : ℕ) [NeZero N] (a y : ZMod N) :
    centeredReciprocalPhase N a y =
      (N : ℂ)⁻¹ *
        ∑ h : ZMod N,
          ZMod.stdAddChar (h * y) *
            ZMod.dft (centeredReciprocalPhase N a) h := by
  have hInv := congrFun
    (ZMod.dft.symm_apply_apply (centeredReciprocalPhase N a)) y
  rw [ZMod.invDFT_apply] at hInv
  simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hInv.symm

lemma centeredIntervalSum_fourier
    (N : ℕ) [NeZero N] (a x : ZMod N) (L : ℕ) :
    centeredIntervalSum N a x L =
      (N : ℂ)⁻¹ *
        ∑ h : ZMod N,
          ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L := by
  unfold centeredIntervalSum
  calc
    (∑ j ∈ Finset.range L,
      centeredReciprocalPhase N a (x + (j : ZMod N))) =
        ∑ j ∈ Finset.range L,
          ((N : ℂ)⁻¹ *
            ∑ h : ZMod N,
              ZMod.stdAddChar (h * (x + (j : ZMod N))) *
                ZMod.dft (centeredReciprocalPhase N a) h) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [centeredReciprocalPhase_fourier_inversion]
    _ = (N : ℂ)⁻¹ *
        ∑ j ∈ Finset.range L,
          ∑ h : ZMod N,
            ZMod.stdAddChar (h * (x + (j : ZMod N))) *
              ZMod.dft (centeredReciprocalPhase N a) h := by
          rw [Finset.mul_sum]
    _ = (N : ℂ)⁻¹ *
        ∑ h : ZMod N,
          ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro h hh
          unfold intervalCharacterKernel
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

/-- Generic centered finite Fourier completion. The analytic input is only a
uniform bound on nonzero Fourier coefficients. -/
theorem centeredIntervalSum_norm_le_of_dft_bound
    {N : ℕ} [NeZero N] (a x : ZMod N) (L : ℕ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ h : ZMod N, h ≠ 0 →
      ‖ZMod.dft (centeredReciprocalPhase N a) h‖ ≤ B) :
    ‖centeredIntervalSum N a x L‖ ≤
      B * (1 + Real.log N) := by
  have hzero :
      ZMod.dft (centeredReciprocalPhase N a) 0 = 0 := by
    rw [ZMod.dft_apply_zero, sum_centeredReciprocalPhase_eq_zero]
  have hsum :
      ‖∑ h : ZMod N,
          ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L‖ ≤
        ∑ h : ZMod N,
          if h = 0 then 0
          else B * ((N : ℝ) / (2 * zmodFrequencyDistance h)) := by
    calc
      ‖∑ h : ZMod N,
          ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L‖ ≤
        ∑ h : ZMod N,
          ‖ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L‖ := by
              exact norm_sum_le _ _
      _ ≤ ∑ h : ZMod N,
          if h = 0 then 0
          else B * ((N : ℝ) / (2 * zmodFrequencyDistance h)) := by
            apply Finset.sum_le_sum
            intro h hhmem
            by_cases hh : h = 0
            · subst h
              simp [hzero]
            · rw [if_neg hh, norm_mul]
              exact mul_le_mul
                (hB h hh)
                (intervalCharacterKernel_norm_le hh x L)
                (norm_nonneg _)
                hB0
  have hmass :
      (∑ h : ZMod N,
          if h = 0 then 0
          else B * ((N : ℝ) / (2 * zmodFrequencyDistance h))) ≤
        B * ((N : ℝ) / 2) * (2 * (1 + Real.log N)) := by
    calc
      (∑ h : ZMod N,
          if h = 0 then 0
          else B * ((N : ℝ) / (2 * zmodFrequencyDistance h))) =
        B * ((N : ℝ) / 2) *
          (∑ h : ZMod N,
            if h = 0 then 0
            else ((zmodFrequencyDistance h : ℕ) : ℝ)⁻¹) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro h hhmem
              by_cases hh : h = 0
              · simp [hh]
              · simp only [hh, ite_false]
                have hd : (0 : ℝ) < zmodFrequencyDistance h := by
                  exact_mod_cast zmodFrequencyDistance_pos hh
                field_simp [hd.ne']
      _ ≤ B * ((N : ℝ) / 2) * (2 * (1 + Real.log N)) := by
            apply mul_le_mul_of_nonneg_left
              (frequencyReciprocalMass_le_log N)
            positivity
  rw [centeredIntervalSum_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ *
        ‖∑ h : ZMod N,
          ZMod.dft (centeredReciprocalPhase N a) h *
            intervalCharacterKernel N h x L‖ ≤
      (N : ℝ)⁻¹ *
        (B * ((N : ℝ) / 2) * (2 * (1 + Real.log N))) := by
          exact mul_le_mul_of_nonneg_left (hsum.trans hmass) (by positivity)
    _ = B * (1 + Real.log N) := by
          have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
          field_simp [hN]

/-- Centered incomplete reciprocal-phase completion on the reduced squarefree
modulus. There is no interval-length restriction. This theorem is formulated using `PrimeNondegenerateWeil`,
which is proved in `rml.weil.prime_kloosterman`. -/
theorem centeredReducedIntervalSum_le
    (hWeil : PrimeNondegenerateWeil)
    {A q : ℕ} (hq : 0 < q) (hsq : Squarefree q)
    (x : ZMod (reducedModulus A q)) (L : ℕ) :
    letI : NeZero (reducedModulus A q) :=
      ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
    ‖centeredIntervalSum
        (reducedModulus A q)
        (reducedNumerator A q : ZMod (reducedModulus A q))
        x L‖ ≤
      ((2 : ℝ) ^ (reducedModulus A q).primeFactors.card *
          Real.sqrt (reducedModulus A q)) *
        (1 + Real.log (reducedModulus A q)) := by
  letI : NeZero (reducedModulus A q) :=
    ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
  apply centeredIntervalSum_norm_le_of_dft_bound
    (a := (reducedNumerator A q : ZMod (reducedModulus A q)))
    (x := x) (L := L)
  · positivity
  · intro h hh
    rw [dft_centeredReciprocalPhase_nonzero
      (reducedModulus A q)
      (reducedNumerator A q : ZMod (reducedModulus A q)) hh]
    exact kloostermanUnitSum_reduced_le hWeil hq hsq (-h)

end RML.ExpSum.Weil
end

-- rml.weil
section

end

-- rml.weil.contracts
section
/-
# Unconditional bounds derived from the prime theorem

The underlying general lemmas in `rml.weil.crt_and_completion` accept a
`PrimeNondegenerateWeil` proof explicitly. Here they are instantiated with
`prime_bound`; callers do not need to supply that argument.
-/

namespace RML.ExpSum.Weil

/-- Squarefree-modulus estimate for a unit numerator. -/
theorem squarefreeUnitNumerator_bound
    {q : ℕ} [NeZero q] (hsq : Squarefree q)
    (a b : ZMod q) (ha : IsUnit a) :
    ‖kloostermanUnitSum q a b‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * Real.sqrt q :=
  kloostermanUnitSum_squarefree_unit_le prime_bound hsq a b ha

/-- Bound on the sum at the reduced modulus, with no lifting assertion. -/
theorem reducedModulusSum_bound
    {A q : ℕ} (hq : 0 < q) (hsq : Squarefree q)
    (b : ZMod (reducedModulus A q)) :
    letI : NeZero (reducedModulus A q) :=
      ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
    ‖kloostermanUnitSum (reducedModulus A q)
       (reducedNumerator A q : ZMod (reducedModulus A q)) b‖ ≤
       (2 : ℝ) ^ (reducedModulus A q).primeFactors.card *
       Real.sqrt (reducedModulus A q) :=
  kloostermanUnitSum_reduced_le prime_bound hq hsq b

/-- Centered completion on the reduced squarefree modulus. -/
theorem centeredReducedIntervalSum_bound
    {A q : ℕ} (hq : 0 < q) (hsq : Squarefree q)
    (x : ZMod (reducedModulus A q)) (L : ℕ) :
    letI : NeZero (reducedModulus A q) :=
      ⟨Nat.ne_of_gt (reducedModulus_pos hq)⟩
    ‖centeredIntervalSum
        (reducedModulus A q)
        (reducedNumerator A q : ZMod (reducedModulus A q))
        x L‖ ≤
      ((2 : ℝ) ^ (reducedModulus A q).primeFactors.card *
          Real.sqrt (reducedModulus A q)) *
        (1 + Real.log (reducedModulus A q)) :=
  centeredReducedIntervalSum_le prime_bound hq hsq x L

end RML.ExpSum.Weil
end

namespace BalogWork

open RML.ExpSum.Weil

/-- 整段倒数相位的估计，补回零频项。 -/
theorem reciprocal_interval {q : ℕ} [NeZero q] (hsq : Squarefree q) (a x : ZMod q)
    (ha : IsUnit a) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, reciprocalPhase q a (x + j)‖ ≤
      (2:ℝ)^q.primeFactors.card * Real.sqrt q * (1 + Real.log q + L / (q:ℝ)) := by
  let B := (2:ℝ)^q.primeFactors.card * Real.sqrt q
  have hc : ‖centeredIntervalSum q a x L‖ ≤ B * (1 + Real.log q) := by
    apply centeredIntervalSum_norm_le_of_dft_bound _ _ _ (by dsimp [B]; positivity)
    intro h hh
    rw [dft_centeredReciprocalPhase_nonzero q a hh]
    exact squarefreeUnitNumerator_bound hsq a _ ha
  have hk : (∑ y : ZMod q, reciprocalPhase q a y) = kloostermanUnitSum q a 0 := by
    simpa using sum_reciprocalPhase_eq_kloostermanUnitSum q a 0
  have hm : ‖reciprocalMean q a‖ ≤ (q:ℝ)⁻¹ * B := by
    rw [reciprocalMean,hk,norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (squarefreeUnitNumerator_bound hsq a 0 ha) (by positivity)
  have he : (∑ j ∈ Finset.range L, reciprocalPhase q a (x + j)) =
      centeredIntervalSum q a x L + (L:ℂ) * reciprocalMean q a := by
    simp only [centeredIntervalSum,centeredReciprocalPhase,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))).trans_eq ?_
  dsimp [B]
  ring

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil
open scoped ComplexConjugate

/-- 将分母 m 的加性特征提升到共同分母 m k。 -/
lemma lift_character {m k Q : ℕ} [NeZero m] [NeZero Q] (e : m*k = Q)
    (z : ZMod Q) :
    ZMod.stdAddChar (ZMod.castHom (show m ∣ Q from ⟨k,e.symm⟩) (ZMod m) z) =
    ZMod.stdAddChar ((k : ZMod Q) * z) := by
  subst Q
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, ← Int.cast_natCast (R := ZMod (m*k)) k, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hk : (k:ℂ) ≠ 0 := by
    exact_mod_cast (right_ne_zero_of_mul (NeZero.ne (m*k)))
  congr 1
  push_cast
  field_simp

lemma lift_reciprocal {m k Q : ℕ} [NeZero m] [NeZero Q] (e : m*k = Q)
    (a x : ℕ) (hx : x.Coprime Q) :
    reciprocalPhase m a x =
      ZMod.stdAddChar ((k : ZMod Q) * ((a : ZMod Q) * (x : ZMod Q)⁻¹)) := by
  let f := ZMod.castHom (show m ∣ Q from ⟨k,e.symm⟩) (ZMod m)
  have he : (x:ZMod m) * f (x:ZMod Q)⁻¹ = 1 := by
    simpa only [map_one,map_mul,map_natCast] using
      congrArg f (ZMod.coe_mul_inv_eq_one x hx)
  rw [reciprocalPhase, if_pos ((ZMod.isUnit_iff_coprime ..).mpr
    (hx.of_dvd_right (show m ∣ Q from ⟨k,e.symm⟩))),
    ZMod.inv_eq_of_mul_eq_one _ _ _ he, ← lift_character e]
  simp only [map_mul,map_natCast,f]

/-- 共享因子 r 的两个相位合并后，分子为 A (h s - k p)。 -/
lemma pair_phase {r p s : ℕ} [NeZero r] [NeZero p] [NeZero s] (A h k x : ℕ) :
    reciprocalPhase (r*p) (A*h : ℕ) x * conj (reciprocalPhase (r*s) (A*k : ℕ) x) =
    reciprocalPhase (r*p*s) ((A : ZMod (r*p*s)) * (h*s - k*p)) x := by
  by_cases hx : x.Coprime (r*p*s)
  · rw [lift_reciprocal (rfl : (r*p)*s = r*p*s) _ _ hx,
      lift_reciprocal (show (r*s)*p = r*p*s by ac_rfl) _ _ hx,
      ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,reciprocalPhase,
      if_pos ((ZMod.isUnit_iff_coprime ..).mpr hx)]
    push_cast
    congr 1
    ring
  · rw [reciprocalPhase,reciprocalPhase,reciprocalPhase,
      if_neg (mt (ZMod.isUnit_iff_coprime x _).mp hx)]
    simp only [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right] at *
    split_ifs <;> simp_all

lemma cross_coprime {r p s h k : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s)
    (hh : 0 < h) (hhp : h < p) (hk : 0 < k) (hks : k < s)
    (hm : h*s < r.minFac) (hlt : k*p < h*s) :
    (h*s-k*p).Coprime (r*p*s) := by
  have h₁ := (Nat.coprime_of_lt_prime hh.ne' hhp hp).mul_right ((Nat.coprime_primes hp hs).mpr hps)
  have h₂ := (Nat.coprime_of_lt_prime hk.ne' hks hs).mul_right ((Nat.coprime_primes hs hp).mpr (Ne.symm hps))
  refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,?_⟩
  · exact (Nat.coprime_of_lt_minFac (by omega) ((Nat.sub_le _ _).trans_lt hm)).symm
  · apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' := dvd_add hd (dvd_mul_left p k)
    rw [Nat.sub_add_cancel hlt.le] at hd'
    exact hp.coprime_iff_not_dvd.mp h₁ hd'
  · apply (hs.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hd' := Nat.dvd_sub (dvd_mul_left s h) hd
    rw [Nat.sub_sub_self hlt.le] at hd'
    exact hs.coprime_iff_not_dvd.mp h₂ hd'

theorem cross_unit {r p s h k : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s)
    (hh : 0 < h) (hhp : h < p) (hk : 0 < k) (hks : k < s)
    (hm : h*s < r.minFac) (hm' : k*p < r.minFac) :
    IsUnit ((h : ZMod (r*p*s))*s - k*p) := by
  rcases lt_trichotomy (k*p) (h*s) with hlt|he|hlt
  · have hc := (ZMod.isUnit_iff_coprime ..).mpr (cross_coprime hp hs hps hh hhp hk hks hm hlt)
    rwa [Nat.cast_sub hlt.le, Nat.cast_mul,Nat.cast_mul] at hc
  · have hd : p ∣ h*s := he ▸ dvd_mul_left p k
    exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_of_lt_prime hh.ne' hhp hp).mul_right
      ((Nat.coprime_primes hp hs).mpr hps)) hd).elim
  · have hc := cross_coprime hs hp (Ne.symm hps) hk hks hh hhp hm' hlt
    rw [mul_right_comm r s p] at hc
    have hu := (ZMod.isUnit_iff_coprime ..).mpr hc
    rw [Nat.cast_sub hlt.le, Nat.cast_mul,Nat.cast_mul] at hu
    simpa only [neg_sub] using hu.neg

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil
open scoped ComplexConjugate

noncomputable def completionBound (q L : ℕ) : ℝ :=
  (2:ℝ)^q.primeFactors.card * Real.sqrt q * (1 + Real.log q + L / (q:ℝ))

theorem different_primes {r p s h k A : ℕ} [NeZero r] [NeZero p] [NeZero s]
    (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s)
    (hh : 0 < h) (hhp : h < p) (hk : 0 < k) (hks : k < s)
    (hm : h*s < r.minFac) (hm' : k*p < r.minFac)
    (hsq : Squarefree (r*p*s)) (hA : A.Coprime (r*p*s)) (x L : ℕ) :
    ‖∑ j ∈ Finset.range L, reciprocalPhase (r*p) (A*h : ℕ) (↑(x+j : ℕ)) *
          conj (reciprocalPhase (r*s) (A*k : ℕ) (↑(x+j : ℕ)))‖ ≤ completionBound (r*p*s) L := by
  simp_rw [pair_phase, Nat.cast_add]
  exact reciprocal_interval hsq _ _ (((ZMod.isUnit_iff_coprime ..).mpr hA).mul
    (cross_unit hp hs hps hh hhp hk hks hm hm')) L

lemma same_phase {m : ℕ} [NeZero m] (A h k x : ℕ) :
    reciprocalPhase m (A*h : ℕ) x * conj (reciprocalPhase m (A*k : ℕ) x) =
    reciprocalPhase m ((A : ZMod m) * (h-k)) x := by
  unfold reciprocalPhase
  by_cases hx : IsUnit (x : ZMod m)
  · rw [if_pos hx,if_pos hx,if_pos hx, ← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    push_cast
    congr 1
    ring
  · simp [hx]

lemma short_difference {m h k : ℕ} (hne : h ≠ k) (hh : h < m.minFac) (hk : k < m.minFac) :
    IsUnit ((h:ZMod m) - k) := by
  have one (a b : ℕ) (ha : a < m.minFac) (hb : b < a) : IsUnit ((a:ZMod m)-b) := by
    rw [← Nat.cast_sub hb.le, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_of_lt_minFac (by omega) ((Nat.sub_le _ _).trans_lt ha)).symm
  rcases lt_or_gt_of_ne hne with h|h
  · simpa only [neg_sub] using (one _ _ hk h).neg
  · exact one _ _ hh h

theorem different_frequencies {m h k A : ℕ} [NeZero m] (hne : h ≠ k)
    (hh : h < m.minFac) (hk : k < m.minFac) (hsq : Squarefree m) (hA : A.Coprime m) (x L : ℕ) :
    ‖∑ j ∈ Finset.range L, reciprocalPhase m (A*h : ℕ) (↑(x+j : ℕ)) *
          conj (reciprocalPhase m (A*k : ℕ) (↑(x+j : ℕ)))‖ ≤ completionBound m L := by
  simp_rw [same_phase,Nat.cast_add]
  exact reciprocal_interval hsq _ _ (((ZMod.isUnit_iff_coprime ..).mpr hA).mul
    (short_difference hne hh hk)) L

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil Finset
open scoped ComplexConjugate Classical

/-- 用对角项的平凡界和非对角项的区间和界控制加权二次矩。 -/
theorem gram_bound {ι : Type*} (S : Finset ι) (J : Finset ℕ) (T : ι → ℕ → ℂ)
    (b : ι → ℂ) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1)
    (ht : ∀ i ∈ S, ∀ j ∈ J, ‖T i j‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hoff : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ‖∑ j ∈ J, T i j * conj (T k j)‖ ≤ B) :
    ∑ j ∈ J, ‖∑ i ∈ S, b i * T i j‖ ^ 2 ≤
      (S.card:ℝ) * (J.card + S.card * B) := by
  let K := fun i k => ∑ j ∈ J, T i j * conj (T k j)
  have hk (i : ι) (hi : i ∈ S) (k : ι) (hk : k ∈ S) :
      ‖K i k‖ ≤ (if k = i then (J.card:ℝ) else 0) + B := by
    by_cases he : k = i
    · subst k
      rw [if_pos rfl]
      refine (norm_sum_le _ _).trans ?_
      have hl : ∑ j ∈ J, ‖T i j * conj (T i j)‖ ≤ ∑ _j ∈ J, (1:ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one₀ (ht i hi j hj) (norm_nonneg _) (ht i hi j hj)
      simpa using hl.trans (le_add_of_le_of_nonneg le_rfl hB)
    · rw [if_neg he,zero_add]
      exact hoff i hi k hk (Ne.symm he)
  let v := fun j => ∑ i ∈ S, b i * T i j
  have he : ((∑ j ∈ J, ‖v j‖^2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, b i * conj (b k) * K i k := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    simp only [v,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [K]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hn : 0 ≤ ∑ j ∈ J, ‖v j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  change ∑ j ∈ J, ‖v j‖^2 ≤ _
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ S, ((if k = i then (J.card:ℝ) else 0) + B) := by
      refine sum_le_sum fun k hks => ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ (hb i hi) (norm_nonneg _) (hb k hks))).trans (hk i hi k hks)
    _ = _ := by rw [sum_add_distrib]; simp [hi]

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil Finset
open scoped ComplexConjugate Classical

noncomputable def phaseFamily (r A x : ℕ) (i : ℕ × ℕ) (j : ℕ) : ℂ :=
  if h : r*i.1 = 0 then 0 else
    let _ : NeZero (r*i.1) := ⟨h⟩
    reciprocalPhase (r*i.1) (A*i.2 : ℕ) (↑(x+j : ℕ))

lemma phaseFamily_eq {r p : ℕ} [NeZero r] [NeZero p] (A x k j : ℕ) :
    phaseFamily r A x (p,k) j = reciprocalPhase (r*p) (A*k : ℕ) (↑(x+j : ℕ)) := by
  simp only [phaseFamily, dif_neg (NeZero.ne (r*p))]

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil
open scoped ComplexConjugate

lemma additive_reciprocity {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ℕ) :
    ZMod.stdAddChar ((a : ZMod m) * (n : ZMod m)⁻¹) *
    ZMod.stdAddChar ((a : ZMod n) * (m : ZMod n)⁻¹) =
    ZMod.stdAddChar (a : ZMod (m*n)) := by
  have hl : (n:ZMod m) * (crtLeftCoeff m n : ZMod m) = 1 := by
    unfold crtLeftCoeff
    rw [CharP.intCast_mul_natCast_gcdA_eq_gcd]
    simp [hc.symm.gcd_eq_one]
  have hr : (m:ZMod n) * (crtRightCoeff m n : ZMod n) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod n)) (crt_bezout hc)
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ hl, ZMod.inv_eq_of_mul_eq_one _ _ _ hr]
  simpa only [Int.cast_mul,Int.cast_natCast,mul_comm (a:ZMod m),mul_comm (a:ZMod n)] using
    stdAddChar_mul_eq_crt hc (a:ℤ)

lemma reciprocal_switch {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ℕ) :
    reciprocalPhase m a n = ZMod.stdAddChar (a : ZMod (m*n)) *
      ZMod.stdAddChar (-(a : ZMod n) * (m:ZMod n)⁻¹) := by
  rw [reciprocalPhase,if_pos ((ZMod.isUnit_iff_coprime ..).mpr hc.symm),
    ← additive_reciprocity hc, mul_assoc, ← AddChar.map_add_eq_mul,neg_mul,add_neg_cancel]
  simp

lemma inv_project {m n : ℕ} (hd : m ∣ n) (q : ℕ) (hq : q.Coprime n) :
    ZMod.castHom hd (ZMod m) (q:ZMod n)⁻¹ = (q:ZMod m)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_one,map_mul,map_natCast] using
    congrArg (ZMod.castHom hd (ZMod m)) (ZMod.coe_mul_inv_eq_one q hq)

lemma char_product {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ZMod (m*n)) :
    ZMod.stdAddChar a =
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_right m n) (ZMod m) a * (n:ZMod m)⁻¹) *
      ZMod.stdAddChar (ZMod.castHom (dvd_mul_left n m) (ZMod n) a * (m:ZMod n)⁻¹) := by
  rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)),
    map_natCast (ZMod.castHom (dvd_mul_left n m) (ZMod n))]
  exact (additive_reciprocity hc a.val).symm

lemma switch_factor {m t q x a : ℕ} [NeZero m] [NeZero t] [NeZero q]
    (hmt : m.Coprime t) (hq : q.Coprime (m*t)) (hx : x.Coprime m)
    (he : (q:ZMod m) = -(t:ZMod m) * x) :
    reciprocalPhase q a (↑(m*t : ℕ)) =
      ZMod.stdAddChar (a:ZMod (q*(m*t))) *
      (reciprocalPhase m ((a:ZMod m) * ((t:ZMod m)⁻¹)^2) x *
      ZMod.stdAddChar (-(a:ZMod t) * (q:ZMod t)⁻¹ * (m:ZMod t)⁻¹)) := by
  rw [reciprocal_switch hq, char_product hmt,reciprocalPhase,
      if_pos ((ZMod.isUnit_iff_coprime ..).mpr hx)]
  simp only [map_mul,map_neg,map_natCast,inv_project _ q hq]
  have hinv : (q:ZMod m)⁻¹ = -(x:ZMod m)⁻¹ * (t:ZMod m)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [he]
    calc
      _ = ((x:ZMod m) * (x:ZMod m)⁻¹) * ((t:ZMod m)*(t:ZMod m)⁻¹) := by ring
      _ = _ := by rw [ZMod.coe_mul_inv_eq_one x hx, ZMod.coe_mul_inv_eq_one t hmt.symm, one_mul]
  rw [hinv]
  congr 3
  ring

end BalogWork

namespace BalogWork

open RML.ExpSum.Weil Finset
open scoped ComplexConjugate Classical

/-- 从 v + d q = m t 得到 q 的模 m 表示。
在 v 按步长 d t 递增时，变换后的自变量按步长 1 递增。 -/
lemma switch_argument {m t d q v x j : ℕ} (hd : d.Coprime m)
    (he : v+d*t*j+d*q=m*t) (hx : (x:ZMod m)*(d*t) = v) :
    (q:ZMod m) = -(t:ZMod m) * (↑(x+j : ℕ)) := by
  have h0 := congrArg (fun z : ℕ => (z:ZMod m)) he
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul] at h0
  apply ((ZMod.isUnit_iff_coprime ..).mpr hd).mul_right_inj.mp
  rw [Nat.cast_add]
  linear_combination h0 + hx

lemma switch_factor_general {m t q x a : ℕ} [NeZero m] [NeZero t] [NeZero q]
    (hmt : m.Coprime t) (hqt : q.Coprime t) (he : (q:ZMod m) = -(t:ZMod m) * x) :
    reciprocalPhase q a (↑(m*t : ℕ)) =
      ZMod.stdAddChar (a:ZMod (q*(m*t))) *
      (reciprocalPhase m ((a:ZMod m) * ((t:ZMod m)⁻¹)^2) x *
      ZMod.stdAddChar (-(a:ZMod t) * (q:ZMod t)⁻¹ * (m:ZMod t)⁻¹)) := by
  by_cases hx : x.Coprime m
  · have hq : q.Coprime m := by
      rw [← ZMod.isUnit_iff_coprime,he]
      exact ((ZMod.isUnit_iff_coprime ..).mpr hmt.symm).neg.mul ((ZMod.isUnit_iff_coprime ..).mpr hx)
    exact switch_factor hmt (hq.mul_right hqt) hx he
  · have hq : ¬ (m*t).Coprime q := by
      intro hc
      have hu := (ZMod.isUnit_iff_coprime ..).mpr (hc.symm.of_dvd_right (dvd_mul_right m t))
      rw [he] at hu
      exact hx ((ZMod.isUnit_iff_coprime ..).mp ((Commute.all _ _).isUnit_mul_iff.mp hu).2)
    simp only [reciprocalPhase, ZMod.isUnit_iff_coprime, if_neg hx,if_neg hq,zero_mul,mul_zero]

/-- 在共同模数上选取使所有局部相位同时成立的自变量和分子。 -/
theorem common_parameters {P d t N : ℕ} [NeZero P] (v : ℕ)
    (hd : d.Coprime P) (ht : t.Coprime P) (hn : N.Coprime P) :
    ∃ x A : ℕ, A.Coprime P ∧ ∀ m : ℕ, m ∣ P → (x:ZMod m)*(d*t) = v ∧
      ∀ h : ℕ, (↑(A*h : ℕ) : ZMod m) = (↑(N*h : ℕ) : ZMod m) * ((t:ZMod m)⁻¹)^2 := by
  let z : ZMod P := (v : ZMod P) * ((d*t:ℕ) : ZMod P)⁻¹
  let a : ZMod P := (N : ZMod P) * ((t:ZMod P)⁻¹)^2
  have ht' : IsUnit ((t:ZMod P)⁻¹) := by
    exact IsUnit.of_mul_eq_one (t:ZMod P) (by rw [mul_comm,ZMod.coe_mul_inv_eq_one _ ht])
  refine ⟨z.val,a.val,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact ((ZMod.isUnit_iff_coprime ..).mpr hn).mul (ht'.pow _)
  · intro m hm
    let f := ZMod.castHom hm (ZMod m)
    have hx : (z.val : ZMod P) * (d*t : ℕ) = v := by
      rw [ZMod.natCast_zmod_val]
      dsimp [z]
      rw [mul_assoc,ZMod.inv_mul_of_unit _
        ((ZMod.isUnit_iff_coprime ..).mpr (hd.mul_left ht)),mul_one]
    have ha : (a.val:ZMod P) = (N:ZMod P) * ((t:ZMod P)⁻¹)^2 := ZMod.natCast_zmod_val a
    constructor
    · simpa only [map_mul,map_natCast,Nat.cast_mul] using congrArg f hx
    · have ha' := congrArg f ha
      simp only [f,map_pow,map_mul,map_natCast,inv_project hm t ht] at ha'
      intro h
      rw [Nat.cast_mul,ha',Nat.cast_mul]
      ring

/-- 离散分部求和允许在倒数和中加上有界变差的权重。 -/
lemma sum_variation (f g : ℕ → ℂ) (L : ℕ) {B : ℝ}
    (hg : ∀ l ≤ L, ‖∑ i ∈ range l, g i‖ ≤ B) :
    ‖∑ i ∈ range L, f i * g i‖ ≤
      (‖f (L-1)‖ + ∑ i ∈ range (L-1), ‖f (i+1)-f i‖) * B := by
  have he := sum_range_by_parts f g L
  simp only [smul_eq_mul] at he
  rw [he,add_mul,sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg L le_rfl) (norm_nonneg _)
  · refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg (i+1) (by have := mem_range.mp hi; omega)) (norm_nonneg _)

end BalogWork

namespace BalogWork
open Finset RML.ExpSum.Weil
open scoped ComplexConjugate Classical

lemma variation_product (L : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ j < L, ‖f j‖ ≤ 1) (hg : ∀ j < L, ‖g j‖ ≤ 1) :
    (∑ j ∈ range (L-1), ‖f (j+1)*conj (g (j+1)) - f j*conj (g j)‖) ≤
    (∑ j ∈ range (L-1), ‖f (j+1)-f j‖) + ∑ j ∈ range (L-1), ‖g (j+1)-g j‖ := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show f (j+1)*conj (g (j+1)) - f j*conj (g j) =
      (f (j+1)-f j)*conj (g (j+1)) + f j * conj (g (j+1)-g j) by rw [map_sub];ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hg _ (by omega)))
    (mul_le_of_le_one_left (norm_nonneg _) (hf _ (by omega)))

lemma weighted_energy {ι : Type*} (S : Finset ι) (T f : ι → ℕ → ℂ) (L : ℕ)
    {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ S, ∀ j < L, ‖f i j‖ ≤ 1)
    (hv : ∀ i ∈ S, ∑ j ∈ range (L-1), ‖f i (j+1)-f i j‖ ≤ V)
    (ht : ∀ i ∈ S, ∀ j < L, ‖T i j‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ l ≤ L,
       ‖∑ j ∈ range l, T i j * conj (T k j)‖ ≤ B) :
    ∑ j ∈ range L, ‖∑ i ∈ S, f i j * T i j‖^2 ≤
      (S.card:ℝ) * (L + S.card * ((1+2*V)*B)) := by
  by_cases hL : L = 0
  · subst L
    simp only [range_zero,sum_empty]
    positivity
  have h := gram_bound S (range L) (fun i j => f i j * T i j) (fun _ => 1)
    (fun i _ => by simp) (fun i hi j hj => by
      rw [norm_mul]
      exact mul_le_one₀ (hf i hi j (mem_range.mp hj)) (norm_nonneg _) (ht i hi j (mem_range.mp hj)))
    (show 0 ≤ (1+2*V)*B by positivity)
  simp only [one_mul,card_range] at h
  apply h
  intro i hi k hk hne
  have he : ∀ j, f i j*T i j*conj (f k j*T k j) =
      f i j * conj (f k j) * (T i j * conj (T k j)) := by
    intro j
    rw [map_mul]
    ring
  simp_rw [he]
  refine (sum_variation (fun j => f i j * conj (f k j))
    (fun j => T i j * conj (T k j)) L (hc i hi k hk hne)).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hB
  · rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hf i hi _ (by omega)) (norm_nonneg _) (hf k hk _ (by omega))
  · rw [two_mul]
    exact (variation_product L (f i) (f k) (hf i hi) (hf k hk)).trans
      (add_le_add (hv i hi) (hv k hk))

theorem weighted_bilinear {ι : Type*} (S : Finset ι) (T f : ι → ℕ → ℂ) (L : ℕ)
    {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ S, ∀ j < L, ‖f i j‖ ≤ 1)
    (hv : ∀ i ∈ S, ∑ j ∈ range (L-1), ‖f i (j+1)-f i j‖ ≤ V)
    (ht : ∀ i ∈ S, ∀ j < L, ‖T i j‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ l ≤ L,
       ‖∑ j ∈ range l, T i j * conj (T k j)‖ ≤ B)
    (α : ℕ → ℂ) :
    ‖∑ j ∈ range L, α j * ∑ i ∈ S, f i j * T i j‖ ^ 2 ≤
      (∑ j ∈ range L, ‖α j‖ ^ 2) * ((S.card:ℝ) * (L + S.card * ((1+2*V)*B))) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun j => ‖α j‖)
    (fun j => ‖∑ i ∈ S, f i j * T i j‖)).trans ?_
  exact mul_le_mul_of_nonneg_left (weighted_energy S T f L hB hV hf hv ht hc)
    (sum_nonneg fun _ _ => sq_nonneg _)

end BalogWork

namespace BalogWork
open RML.ExpSum.Weil Finset
open scoped ComplexConjugate Classical

lemma completion_mono {m l L : ℕ} (hl : l ≤ L) : completionBound m l ≤ completionBound m L := by
  unfold completionBound
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)))
    (by positivity)

lemma phaseFamily_norm (r A x : ℕ) (i : ℕ × ℕ) (j : ℕ) : ‖phaseFamily r A x i j‖ ≤ 1 := by
  unfold phaseFamily
  split
  · simp
  · dsimp only [reciprocalPhase]
    split <;> simp [norm_stdAddChar_eq_one]

theorem phaseFamily_correlation {r A L : ℕ} [NeZero r] (x : ℕ) (S : Finset (ℕ × ℕ))
    {B : ℝ}
    (hs : ∀ i ∈ S, i.1.Prime ∧ 0 < i.2 ∧ i.2 < i.1 ∧ i.2 < (r*i.1).minFac ∧
      Squarefree (r*i.1) ∧ A.Coprime (r*i.1) ∧ completionBound (r*i.1) L ≤ B)
    (hp : ∀ i ∈ S, ∀ k ∈ S, i.1 ≠ k.1 →
      i.2*k.1 < r.minFac ∧ Squarefree (r*i.1*k.1) ∧ A.Coprime (r*i.1*k.1) ∧
      completionBound (r*i.1*k.1) L ≤ B) :
    ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ l ≤ L,
      ‖∑ j ∈ range l, phaseFamily r A x i j * conj (phaseFamily r A x k j)‖ ≤ B := by
  rintro ⟨p,h⟩ hi ⟨s,k⟩ hk hne l hl
  obtain ⟨hp₁,hh,hhp,hhm,hsq,hA,hle⟩ := hs _ hi
  obtain ⟨hs₁,hk₀,hks,hkm,_⟩ := hs _ hk
  let : NeZero p := ⟨hp₁.ne_zero⟩
  let : NeZero s := ⟨hs₁.ne_zero⟩
  simp only [phaseFamily_eq]
  by_cases he : p = s
  · subst s
    have hhk : h ≠ k := fun e => hne (by rw [e])
    exact (different_frequencies hhk hhm hkm hsq hA x l).trans
      ((completion_mono hl).trans hle)
  · obtain ⟨hm,hsq',hA',hle'⟩ := hp _ hi _ hk he
    exact (different_primes hp₁ hs₁ he hh hhp hk₀ hks hm
      (hp _ hk _ hi (Ne.symm he)).1 hsq' hA' x l).trans ((completion_mono hl).trans hle')

noncomputable def originalPhase (q w a : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    let _ : NeZero q := ⟨h⟩
    reciprocalPhase q a w

noncomputable def slowPhase (q w a : ℕ) : ℂ :=
  if h : q*w = 0 then 0 else
    let _ : NeZero (q*w) := ⟨h⟩
    ZMod.stdAddChar (a:ZMod (q*w))

/-- q 沿着步长 t 的等差数列变化时，互反公式的小模数因子保持不变。 -/
noncomputable def smallPhase (m t q a : ℕ) [NeZero t] : ℂ :=
  ZMod.stdAddChar (-(a:ZMod t) * (q:ZMod t)⁻¹ * (m:ZMod t)⁻¹)

theorem phase_bridge {r t d p q N x A j v h : ℕ} [NeZero r] [NeZero t] [NeZero p]
    (hq : 0 < q) (hd : d.Coprime (r*p)) (ht : (r*p).Coprime t) (hqt : q.Coprime t)
    (he : v+d*t*j+d*q=r*p*t)
    (hx : (x:ZMod (r*p))*(d*t) = v)
    (ha : (↑(A*h : ℕ) : ZMod (r*p)) = (↑(N*h : ℕ) : ZMod (r*p)) * ((t:ZMod (r*p))⁻¹)^2) :
    originalPhase q (r*p*t) (N*h) =
      slowPhase q (r*p*t) (N*h) * smallPhase (r*p) t (q+t*j) (N*h) *
      phaseFamily r A x (p,h) j := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [originalPhase,dif_neg hq.ne',slowPhase,dif_neg (NeZero.ne (q*(r*p*t))),
    phaseFamily_eq,ha,switch_factor_general ht hqt (switch_argument hd he hx)]
  unfold smallPhase
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  ring

end BalogWork

/-! 平方差构造、粗糙数归约及 Balog 指数下的素数倒数估计。 -/

open Filter Green59

namespace BalogWork

private lemma small {k m : ℕ} {y : ℝ} (hy : (k : ℝ) ≤ y) (hm : m ≤ k) :
    IsSmooth y m := by
  intro p hp
  exact le_trans (by exact_mod_cast (Nat.le_of_mem_primeFactors hp).trans hm) hy

private lemma mul {y : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (sa : IsSmooth y a) (sb : IsSmooth y b) : IsSmooth y (a * b) := by
  intro p hp
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.mem_union] at hp
  exact hp.elim (sa p) (sb p)

theorem square_split {N k : ℕ} {y : ℝ} (hk : 8 ≤ k) (hy : (k : ℝ) ≤ y)
    (lo : k * k ≤ N) (hi : N ≤ k * k + k + k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ IsSmooth y a ∧ IsSmooth y b := by
  have even_small (d : ℕ) (hd : 0 < d) (hle : d ≤ k + 4) (he : d % 2 = 0) :
      IsSmooth y d := by
    have hd' : d = 2 * (d / 2) := by omega
    rw [hd']
    exact mul (by decide) (by omega) (small hy (by omega)) (small hy (by omega))
  have split (i j : ℕ) (hi' : 0 < i) (hj : 0 < j) (si : i ≤ k) (sj : IsSmooth y j)
      (lt : i * j < N) (le : N ≤ i * j + k) :
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧ IsSmooth y a ∧ IsSmooth y b :=
    ⟨i * j, N - i * j, Nat.mul_pos hi' hj, by omega, by omega,
      mul hi' hj (small hy si) sj, small hy (by omega)⟩
  by_cases heq : N = k * k
  · have h : (k - 1) * k + k = k * k := by
      rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
    exact split (k - 1) k (by omega) (by omega) (by omega) (small hy le_rfl)
      (by omega) (by omega)
  by_cases h : N ≤ k * k + k
  · exact split k k (by omega) (by omega) le_rfl (small hy le_rfl) (by omega) h
  by_cases ho : k % 2 = 1
  · apply split k (k+1) (by omega) (by omega) le_rfl
      (even_small _ (by omega) (by omega) (by omega)) <;> nlinarith
  by_cases ht : N + 2 ≤ k * k + k + k
  · have eq : (k - 1) * (k + 2) + 2 = k * k + k := by
      have hk' : k - 1 + 1 = k := by omega
      nlinarith [congrArg (fun n : ℕ => n * (k+2)) hk']
    exact split (k - 1) (k + 2) (by omega) (by omega) (by omega)
      (even_small _ (by omega) (by omega) (by omega)) (by omega) (by omega)
  · have eq : (k - 2) * (k + 4) + 8 = k * k + k + k := by
      have hk' : k - 2 + 2 = k := by omega
      nlinarith [congrArg (fun n : ℕ => n * (k+4)) hk']
    exact split (k - 2) (k + 4) (by omega) (by omega) (by omega)
      (even_small _ (by omega) (by omega) (by omega)) (by omega) (by omega)

theorem half {c : ℝ} (hc : 1 / 2 ≤ c) :
    ∀ᶠ N : ℕ in atTop, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = N ∧
      IsSmooth ((N : ℝ) ^ c) a ∧ IsSmooth ((N : ℝ) ^ c) b := by
  filter_upwards [eventually_ge_atTop 64] with N hN
  apply square_split (k := N.sqrt) (Nat.le_sqrt.mpr hN) _ (Nat.sqrt_le N) (Nat.sqrt_le_add N)
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hc)
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)

private lemma few_factors {m : ℕ} (hm : 2 ≤ m) (h : m < m.minFac ^ 4) :
    m.primeFactorsList.length ≤ 3 := by
  have bound (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) :
      m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hl p (by simp)) (ih fun q hq => hl q (by simp [hq]))
  have hb := bound m.primeFactorsList fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hb
  by_contra! hn
  exact h.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m) hn).trans hb)

private lemma lift_split {m : ℕ} {y : ℝ} (hm : 2 ≤ m) (hy : 64 ≤ y)
    (rough : ∀ r : ℕ, r ∣ m → y ^ 2 < (r : ℝ) → y < (r.minFac : ℝ) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = r ∧ IsSmooth y a ∧ IsSmooth y b) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = m ∧ IsSmooth y a ∧ IsSmooth y b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases low : m < 64
    · exact ⟨1, m - 1, by decide, by omega, by omega, by simp [IsSmooth],
        small (k := 64) (by simpa using hy) (by omega)⟩
    by_cases mid : (m : ℝ) ≤ y ^ 2
    · have hs : (m.sqrt : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
      exact square_split (Nat.le_sqrt.mpr (le_of_not_gt low)) (by nlinarith)
        (Nat.sqrt_le m) (Nat.sqrt_le_add m)
    by_cases hp : y < (m.minFac : ℝ)
    · exact rough m (dvd_refl _) (lt_of_not_ge mid) hp
    have ht : m.minFac < m := by
      have hm' : (m.minFac : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast hm'
    obtain ⟨q, hq⟩ := Nat.minFac_dvd m
    have hprime := Nat.minFac_prime (show m ≠ 1 by omega)
    have hq2 : 2 ≤ q := by
      by_contra! h
      interval_cases q <;> simp at hq <;> omega
    have lt : q < m := calc
      q = 1 * q := (one_mul _).symm
      _ < m.minFac * q := Nat.mul_lt_mul_of_pos_right hprime.one_lt (by omega)
      _ = m := hq.symm
    have hd : q ∣ m := ⟨m.minFac, by rw [mul_comm]; exact hq⟩
    obtain ⟨a, b, ha, hb, hab, sa, sb⟩ :=
      ih q lt hq2 (fun r hr => rough r (hr.trans hd))
    have sp := small (le_of_not_gt hp) le_rfl
    exact ⟨m.minFac * a, m.minFac * b, Nat.mul_pos hprime.pos ha, Nat.mul_pos hprime.pos hb,
      by rw [← Nat.mul_add, hab, ← hq], mul hprime.pos ha sp sa, mul hprime.pos hb sp sb⟩

private lemma quarter_lt : (1 : ℝ) / 4 < 4 / (9 * Real.sqrt (Real.exp 1)) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (Real.exp_pos 1).le, Real.exp_one_lt_three]

/-- 剩余的假设只涉及最小素因子超过界且素因子总数至多为三的数。 -/
theorem reduce_to_three (core : ∀ c : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < c → c < 1/2 →
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ c < (m.minFac : ℝ) → m.primeFactorsList.length ≤ 3 →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = m ∧
        IsSmooth ((m : ℝ) ^ c) a ∧ IsSmooth ((m : ℝ) ^ c) b) :
    type_of% @Green59.green_59.variants.balog := by
  intro ε hε
  let c := 4 / (9 * Real.sqrt (Real.exp 1)) + ε
  by_cases hhalf : 1 / 2 ≤ c
  · exact half hhalf
  have hcrit : 4 / (9 * Real.sqrt (Real.exp 1)) < c := by dsimp [c]; linarith
  have hquarter : 1 / 4 < c := quarter_lt.trans hcrit
  have hc : 0 < c := by linarith
  obtain ⟨B, hB⟩ := eventually_atTop.1 (core c hcrit (lt_of_not_ge hhalf))
  have grow := (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, grow.eventually_ge_atTop 64,
    grow.eventually_ge_atTop (B : ℝ)] with N hn h64 hB'
  change 64 ≤ (N : ℝ) ^ c at h64
  change (B : ℝ) ≤ (N : ℝ) ^ c at hB'
  apply lift_split hn h64
  intro r hr hr2 hrp
  have hr64 : (64 : ℝ) ≤ r := by nlinarith
  have hrn : 64 ≤ r := by exact_mod_cast hr64
  have hrB : B ≤ r := by
    have : (B : ℝ) ≤ r := by nlinarith
    exact_mod_cast this
  have hmon : (r : ℝ) ^ c ≤ (N : ℝ) ^ c :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) hr) hc.le
  have h4 : r < r.minFac ^ 4 := by
    have hpow : (r : ℝ) < (r.minFac : ℝ) ^ 4 := calc
      (r : ℝ) = ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        norm_num
      _ < (r.minFac : ℝ) ^ 4 := by
        apply pow_lt_pow_left₀ _ (by positivity) (by decide)
        exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by linarith) hquarter.le)
          (hmon.trans_lt hrp)
    exact_mod_cast hpow
  obtain ⟨a,b,ha,hb,hab,sa,sb⟩ := hB r hrB (hmon.trans_lt hrp) (few_factors (by omega) h4)
  exact ⟨a,b,ha,hb,hab,fun p hp => (sa p hp).trans hmon, fun p hp => (sb p hp).trans hmon⟩


end BalogWork


/-
下列 Mertens 定理、素数区间及倍数计数引理改编自 open-math-agents (Apache-2.0)
17d87b5f838670c8ea833a0ea1a7337976779663
Green59.green_59.variants.balog.R1 和 R1.H1、R1.H2.R1、R1.H2.R1.H1。
素数区间估计来自 @yuka30240 的归约，Mertens 引理沿用 OMALib.Mertens。
-/
section MertensLib

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

end OMALib.Mertens

end MertensLib

namespace OMAGreen59

open Filter Topology OMALib.Mertens

noncomputable def K : ℝ := mertens1Const + 1

theorem K_nonneg : 0 ≤ K := by unfold K; linarith [mertens1Const_nonneg]

theorem gen (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    |mertensG N - mertensG M| ≤ K * (1 / Real.log M - 1 / Real.log N) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n (le_trans hM hn)
    calc |mertensG (n + 1) - mertensG M|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG M)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG M| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by unfold K; push_cast; ring

theorem gen' (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    |mertensG N - mertensG M| ≤ K / Real.log M := by
  have h := gen M N hM hMN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_trans hM hMN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hN : 0 ≤ 1 / Real.log N := by positivity
  calc _ ≤ _ := h
    _ ≤ K * (1 / Real.log M) := mul_le_mul_of_nonneg_left (by linarith) K_nonneg
    _ = K / Real.log M := by ring

theorem tendsto_inv_log_nat : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine h.congr fun n => ?_
  simp [one_div]

theorem cauchy : CauchySeq (fun n : ℕ => mertensG (n + 2)) := by
  refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * (K / Real.log ((N + 2 : ℕ) : ℝ))) ?_ ?_
  · intro n m N hn hm
    rw [Real.dist_eq]
    have h1 := gen' (N + 2) (n + 2) (by omega) (by omega)
    have h2 := gen' (N + 2) (m + 2) (by omega) (by omega)
    have h3 := abs_sub_le (mertensG (n + 2)) (mertensG (N + 2)) (mertensG (m + 2))
    rw [abs_sub_comm (mertensG (N + 2))] at h3
    linarith
  · have h := (tendsto_inv_log_nat.comp (tendsto_add_atTop_nat 2)).const_mul (2 * K)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    simp only [Function.comp_apply]
    ring

theorem E_tendsto : Tendsto (fun N : ℕ =>
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N) atTop (𝓝 0) := by
  have h := tendsto_inv_log_nat.const_mul mertens1Const
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hl,
    show mertens1Const * (1 / Real.log N) = mertens1Const / Real.log N by ring]
  exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat N) hl.le

theorem floor_diff (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ∧
      Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ≤
        Real.log 2 * (1 / Real.log ⌊x⌋₊) := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN0 : 0 < Real.log ⌊x⌋₊ := Real.log_pos (by linarith)
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · linarith [Real.log_le_log hlN0 h1]
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ Real.log 2 * (1 / Real.log ⌊x⌋₊) := by
      rw [div_sub_one hlN0.ne', mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hlN0.le
    linarith

theorem D_tendsto : Tendsto (fun x : ℝ =>
    Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊)) atTop (𝓝 0) := by
  have h := (tendsto_inv_log_nat.comp (tendsto_nat_floor_atTop (α := ℝ))).const_mul (Real.log 2)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (floor_diff x hx).1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (floor_diff x hx).2

theorem sum_eq (N : ℕ) :
    ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p := by
  rw [show (Finset.Ioc 0 N).filter Nat.Prime = Nat.primesLE N by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩]
  simp [one_div]

theorem mertens_limit : ∃ C : ℝ, Tendsto (fun x : ℝ =>
    (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
      Real.log (Real.log x)) atTop (nhds C) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cauchy
  have hG : Tendsto mertensG atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 2).mp hL
  have hT : Tendsto (fun N : ℕ =>
      ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)) atTop (𝓝 L) := by
    have h := hG.add E_tendsto
    rw [add_zero] at h
    refine h.congr fun N => ?_
    unfold mertensG
    ring
  have hTx := hT.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h := hTx.sub D_tendsto
  rw [sub_zero] at h
  refine ⟨L, h.congr fun x => ?_⟩
  simp only [Function.comp_apply]
  rw [sum_eq]
  ring

end OMAGreen59

namespace BalogWork

open Finset
open scoped Classical

lemma prime_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcrit : b < a * Real.sqrt (Real.exp 1)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      let primes := (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊2 * (N : ℝ) ^ b⌋₊).filter Nat.Prime
      (∑ p ∈ primes, (p : ℝ)⁻¹) + η < 1 / 2 := by
  obtain ⟨C, hC⟩ := OMAGreen59.mertens_limit
  obtain ⟨d, hbd, hd⟩ := exists_between hcrit
  have hdpos := ha.trans (hab.trans hbd)
  have hlog : Real.log d - Real.log a < 1 / 2 := by
    rw [← Real.log_div hdpos.ne' ha.ne', Real.log_lt_iff_lt_exp (div_pos hdpos ha),
      div_lt_iff₀ ha]
    simpa only [Real.sqrt_eq_rpow, Real.exp_one_rpow, mul_comm a] using hd
  let η := (1 / 2 - (Real.log d - Real.log a)) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨η, hη, ?_⟩
  have grows (t : ℝ) (ht : 0 < t) :=
    (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdiff := (hC.comp (grows d hdpos)).sub (hC.comp (grows a ha))
  have herr := hdiff.eventually_lt_const (show C - C < η by linarith)
  filter_upwards [herr, (grows (d - b) (sub_pos.mpr hbd)).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with N herror hscale hN
  have hbase : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hpositive := zero_lt_one.trans hbase
  have hupper : 2 * (N : ℝ) ^ b ≤ (N : ℝ) ^ d := by
    calc
      _ ≤ (N : ℝ) ^ (d - b) * (N : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hpositive.le _)
      _ = _ := by rw [← Real.rpow_add hpositive, sub_add_cancel]
  have hord : ⌊(N : ℝ) ^ a⌋₊ ≤ ⌊(N : ℝ) ^ d⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hbase.le (hab.trans hbd).le)
  have hcut := Finset.sum_Ioc_consecutive
    (fun p : ℕ => if p.Prime then (p : ℝ)⁻¹ else 0) (Nat.zero_le _) hord
  simp only [← Finset.sum_filter] at hcut
  have hsubset : (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊2 * (N : ℝ) ^ b⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ d⌋₊).filter Nat.Prime := by
    apply Finset.filter_subset_filter
    exact Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono hupper)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
    hsubset (fun _ _ _ => by positivity)
  dsimp [Function.comp_def] at herror
  rw [Real.log_rpow hpositive, Real.log_rpow hpositive,
    Real.log_mul hdpos.ne' (Real.log_pos hbase).ne',
    Real.log_mul ha.ne' (Real.log_pos hbase).ne'] at herror
  dsimp only
  dsimp [η] at herror ⊢
  linarith

namespace Green59BalogH1

lemma count_Ioc (a b p : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter fun m => p ∣ m).card = b / p - a / p := by
  have hu : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab).symm
  have hd : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ioc] at hx hx'
    omega
  have h := Nat.Ioc_filter_dvd_card_eq_div b p
  rw [hu, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
    Nat.Ioc_filter_dvd_card_eq_div a p] at h
  omega

lemma count_le (a b p : ℕ) (hab : a ≤ b) (hp : 0 < p) :
    (((Finset.Ioc a b).filter fun m => p ∣ m).card : ℝ) ≤ ((b : ℝ) - a) / p + 1 := by
  rw [count_Ioc a b p hab]
  have hmono : a / p ≤ b / p := Nat.div_le_div_right hab
  rw [Nat.cast_sub hmono]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ((b / p : ℕ) : ℝ) ≤ (b : ℝ) / p := Nat.cast_div_le
  have h2 : (a : ℝ) / p - 1 ≤ ((a / p : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := a) hp
    have h2 : (a : ℝ) < ((a / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
    rw [div_sub_one hp'.ne', div_le_iff₀ hp']
    linarith
  rw [sub_div]
  linarith

end Green59BalogH1

lemma incidence : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∀ Y : ℝ, 0 ≤ Y →
    let I := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
    let P := (Finset.Ioc ⌊Y⌋₊ ⌊2 * M⌋₊).filter Nat.Prime
    (∑ p ∈ P, ((I.filter fun m => p ∣ m).card : ℝ)) ≤
      ((∑ p ∈ P, (p : ℝ)⁻¹) + ε) * I.card := by
  intro ε hε
  have dens : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (nhds 0) := by
    have top' : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have bound := top'.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
    have zero := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp top')).const_mul
      (Real.log 4 + 1)
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (by simpa using zero)
    filter_upwards [bound, eventually_gt_atTop 0] with n h hn
    simp only [Nat.floor_natCast] at h
    have nr : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ nr).mpr
    exact h.trans_eq (by simp only [div_eq_mul_inv]; ring)
  have small := dens.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have nat_small : ∀ᶠ M : ℝ in atTop, (Nat.primeCounting ⌊2 * M⌋₊ : ℝ) / (⌊2 * M⌋₊ : ℝ) < ε / 4 := by
    have h := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    exact h.eventually small
  filter_upwards [nat_small, eventually_ge_atTop (2 : ℝ)] with M hM hM2 Y hY
  intro I P
  set a := ⌊M⌋₊ with ha
  set b := ⌊2 * M⌋₊ with hb
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have hbR : (b : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hbR' : 2 * M - 1 < (b : ℝ) := by have := Nat.lt_floor_add_one (2 * M); rw [hb]; linarith
  have haR : (a : ℝ) ≤ M := Nat.floor_le (by linarith)
  have haR' : M - 1 < (a : ℝ) := by have := Nat.lt_floor_add_one M; rw [ha]; linarith
  have hcard : (I.card : ℝ) = (b : ℝ) - a := by
    show ((Finset.Ioc a b).card : ℝ) = _
    rw [Nat.card_Ioc, Nat.cast_sub hab]
  have hbpos : (0 : ℝ) < b := by linarith
  have hPcard : (P.card : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hp1).2, hp2⟩
  have hπ : (Nat.primeCounting b : ℝ) < ε / 4 * b := by
    exact (div_lt_iff₀ hbpos).mp hM
  have hIcard : (b : ℝ) ≤ 4 * (I.card : ℝ) := by
    rw [hcard]; linarith
  have step : ∀ p ∈ P, (((I.filter fun m => p ∣ m).card : ℕ) : ℝ) ≤
      (I.card : ℝ) * (p : ℝ)⁻¹ + 1 := by
    intro p hp
    have pr := (Finset.mem_filter.mp hp).2
    have h := Green59BalogH1.count_le a b p hab pr.pos
    rw [hcard]
    calc _ ≤ ((b : ℝ) - a) / p + 1 := h
      _ = _ := by rw [div_eq_mul_inv]
  calc (∑ p ∈ P, (((I.filter fun m => p ∣ m).card : ℕ) : ℝ))
      ≤ ∑ p ∈ P, ((I.card : ℝ) * (p : ℝ)⁻¹ + 1) := Finset.sum_le_sum step
    _ = (I.card : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) + P.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (I.card : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) + ε * I.card := by
        have hIpos : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left hIcard (show (0 : ℝ) ≤ ε / 4 by positivity)
        linarith
    _ = ((∑ p ∈ P, (p : ℝ)⁻¹) + ε) * I.card := by ring

/-- 在所需的幂次区间内，光滑整数的占比严格高于一半，且有与 N 无关的余量。 -/
theorem majority {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcrit : b < a * Real.sqrt (Real.exp 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ b
      let I := Ioc ⌊M⌋₊ ⌊2*M⌋₊
      ((I.filter fun m => ¬ IsSmooth Y m).card : ℝ) ≤ (1/2 - δ) * I.card := by
  obtain ⟨η,hη,hp⟩ := prime_interval ha hab hcrit
  have grow := (tendsto_rpow_atTop (ha.trans hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [hp, grow.eventually (incidence (η/2) (half_pos hη))] with N hs hc
  intro Y M I
  have hy : 0 ≤ Y := by dsimp [Y]; positivity
  let P := (Ioc ⌊Y⌋₊ ⌊2*M⌋₊).filter Nat.Prime
  let F := fun p : ℕ => I.filter fun m => p ∣ m
  have sub : (I.filter fun m => ¬ IsSmooth Y m) ⊆ P.biUnion F := by
    intro m hm
    obtain ⟨hm,bad⟩ := mem_filter.mp hm
    unfold IsSmooth at bad
    push Not at bad
    obtain ⟨p,hp,hgt⟩ := bad
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have hlo : ⌊Y⌋₊ < p := by exact_mod_cast (Nat.floor_le hy).trans_lt hgt
    have hhi := (Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hm).2
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,prime⟩,
      mem_filter.mpr ⟨hm,dvd⟩⟩
  refine le_trans (b := ∑ p ∈ P, ((F p).card : ℝ)) ?_ ?_
  · exact_mod_cast (card_le_card sub).trans card_biUnion_le
  change (∑ p ∈ P, (p : ℝ)⁻¹) + η < 1/2 at hs
  refine (hc Y hy).trans ?_
  exact mul_le_mul_of_nonneg_right (by change (∑ p ∈ P, (p : ℝ)⁻¹) + η/2 ≤ 1/2 - η/2; linarith)
    (Nat.cast_nonneg I.card)

/-- 每个模数 q = ℓm 的出现次数不超过其正因子数。 -/
lemma group_moduli (J I : Finset ℕ) (Q : ℕ) (f : ℕ → ℝ)
    (hf : ∀ q, 0 ≤ f q)
    (hQ : ∀ l ∈ J, ∀ m ∈ I, 0 < l*m ∧ l*m ≤ Q) :
    ∑ l ∈ J, ∑ m ∈ I, f (l*m) ≤ ∑ q ∈ Ioc 0 Q, (q.divisors.card : ℝ) * f q := by
  let g := fun p : ℕ × ℕ => p.1*p.2
  have hmap : ∀ p ∈ J ×ˢ I, g p ∈ Ioc 0 Q := by
    rintro ⟨l,m⟩ hp
    obtain ⟨hl,hm⟩ := mem_product.mp hp
    exact mem_Ioc.mpr (hQ l hl m hm)
  have he : (∑ p ∈ J ×ˢ I, f (g p)) = ∑ l ∈ J, ∑ m ∈ I, f (l*m) :=
    sum_product J I (fun p => f (g p))
  rw [← he, ← sum_fiberwise_of_maps_to' hmap f]
  refine sum_le_sum fun q hq => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hf q)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨l,m⟩ h
    have hmul : l*m = q := (mem_filter.mp h).2
    exact Nat.mem_divisors.mpr ⟨⟨m,hmul.symm⟩,(mem_Ioc.mp hq).1.ne'⟩
  · rintro ⟨l,m⟩ h ⟨k,n⟩ h' hfst
    change l = k at hfst
    subst k
    have h₁ : l*m = q := (mem_filter.mp h).2
    have h₂ : l*n = q := (mem_filter.mp h').2
    have hl : 0 < l := Nat.pos_of_ne_zero (by
      intro hz; rw [hz,zero_mul] at h₁; exact (mem_Ioc.mp hq).1.ne h₁)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hl (h₁.trans h₂.symm))

/-- 用 g 给商加权，第一因子 u 整除余项时才计数。 -/
noncomputable def factorWeight (g : ℕ → ℝ) (u s : ℕ) : ℝ :=
  if u ∣ s then g (s/u) else 0

noncomputable def row (N : ℕ) (I : Finset ℕ) (g : ℕ → ℝ) (q u : ℕ) : ℝ :=
  ∑ n ∈ I, factorWeight g u (N-q*n)

/-- 不带权的行在互素情形只产生一个单位的取整误差。 -/
lemma row_one {N a b q u : ℕ} (hu : 0 < u) (hab : a ≤ b) (hq : q*b ≤ N)
    (hcop : q.Coprime u) :
    |row N (Ioc a b) (fun _ => 1) q u - ((b:ℝ)-a)/u| ≤ 1 := by
  let : NeZero u := ⟨hu.ne'⟩
  let v := ((q : ZMod u)⁻¹ * N).val
  have hv : q*v ≡ N [MOD u] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    dsimp [v]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one q hcop, one_mul]
  have he (n : ℕ) (hn : n ∈ Ioc a b) : u ∣ N-q*n ↔ n ≡ v [MOD u] := by
    have hn' := (Nat.mul_le_mul_left q (mem_Ioc.mp hn).2).trans hq
    rw [← Nat.modEq_iff_dvd' hn']
    exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hcop.symm (h.trans hv.symm),
      fun h => (h.mul_left q).trans hv⟩
  let S := (Ioc a b).filter fun n => n ≡ v [MOD u]
  have hr : row N (Ioc a b) (fun _ => 1) q u = S.card := by
    unfold row
    have heq : (Ioc a b).filter (fun n => u ∣ N-q*n) = S :=
      filter_congr he
    simp only [factorWeight,← sum_filter,heq,sum_const,nsmul_eq_mul,mul_one]
  let A : ℚ := ((a:ℚ)-v)/u
  let B : ℚ := ((b:ℚ)-v)/u
  have hAB : A ≤ B := by
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr hab) _) (by positivity)
  have heq : (S.card : ℤ) = ⌊B⌋ - ⌊A⌋ :=
    (Nat.Ioc_filter_modEq_card a b hu v).trans
      (max_eq_left (sub_nonneg.mpr (Int.floor_mono hAB)))
  have heq' : (S.card : ℚ) = (⌊B⌋ : ℚ) - (⌊A⌋ : ℚ) := by exact_mod_cast heq
  have hq' : |(S.card : ℚ) - ((b:ℚ)-a)/u| ≤ 1 := by
    have ht : ((b:ℚ)-a)/u = B-A := by dsimp [A,B]; ring
    rw [ht,heq',abs_le]
    constructor <;> linarith only [Int.floor_le A, Int.floor_le B, Int.lt_floor_add_one A,
      Int.lt_floor_add_one B]
  rw [hr]
  have hr' := (Rat.cast_le (K := ℝ)).mpr hq'
  push_cast at hr'
  exact hr'

end BalogWork
namespace BalogWork
open Filter Finset

/-- 对所有正指数，因子数均受相应的幂控制。 -/
theorem tau_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2)
  let c := (2:ℝ)^ε - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  let D := 1 + c⁻¹
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have base (p k : ℕ) (hp : p.Prime) : ((k:ℝ)+1) ≤
      (if p < K then D else 1) * ((p:ℝ)^ε)^k := by
    by_cases h : p < K
    · rw [if_pos h]
      have hpk : (2:ℝ)^ε ≤ (p:ℝ)^ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp.two_le) hε.le
      have hb := one_add_mul_le_pow (show -2 ≤ c by linarith) k
      have he : 1+c = (2:ℝ)^ε := by dsimp [c];ring
      rw [he] at hb
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hb.trans (pow_le_pow_left₀ (by positivity) hpk k)) (by linarith : 0 ≤ D))
      have he' : D*c=1+c := by dsimp [D];field_simp;ring
      nlinarith [congrArg (fun x : ℝ => x*k) he',mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hc.le]
    · rw [if_neg h,one_mul]
      have hp' : (2 : ℝ) ≤ (p:ℝ)^ε := hK p (le_of_not_gt h)
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hp' k)
      simpa only [mul_one, add_comm (k:ℝ),show (1:ℝ)+1=2 by norm_num] using
        one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) k
  refine ⟨D^K,one_le_pow₀ hd,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow hε.ne']
  have hpow (S : Finset ℕ) : (∏ p ∈ S, ((p:ℝ)^ε)^(n.factorization p)) =
      (∏ p ∈ S, (p:ℝ)^n.factorization p)^ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp,prod_insert hp,ih,Real.rpow_pow_comm (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
  have hfac : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn,Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  refine le_trans (prod_le_prod (fun _ _ => by positivity)
    (fun p hp => base p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))) ?_
  rw [prod_mul_distrib,hpow,hfac,← prod_filter,prod_const]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd ?_) (by positivity)
  exact (card_le_card (show n.primeFactors.filter (· < K) ⊆ range K from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range K)

end BalogWork

namespace BalogWork
open Finset
open scoped Classical

lemma count_nonunits (x : ℕ) {p s : ℕ} (hp : p.Prime) (hs : s.Prime) {R : ℝ}
    (hR : 0 < R) (hrp : R ≤ p) (hrs : R ≤ s) :
    (((Ioc 0 x).filter fun q => ¬ q.Coprime (p*s)).card : ℝ) ≤ 2*x/R := by
  have hsub : (Ioc 0 x).filter (fun q => ¬ q.Coprime (p*s)) ⊆
      (Ioc 0 x).filter (fun q => p ∣ q) ∪ (Ioc 0 x).filter (fun q => s ∣ q) := by
    intro q hq
    obtain ⟨hmem,hbad⟩ := mem_filter.mp hq
    by_contra hno
    simp only [mem_union,mem_filter,hmem,true_and,not_or] at hno
    exact hbad (((hp.coprime_iff_not_dvd.mpr hno.1).symm).mul_right
      (hs.coprime_iff_not_dvd.mpr hno.2).symm)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have hreal := (Nat.cast_le (α:=ℝ)).mpr hcard
  rw [Nat.cast_add] at hreal
  refine hreal.trans ?_
  rw [two_mul,add_div]
  exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hR hrp))
    (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hR hrs))

end BalogWork

namespace BalogWork
open Finset Green59
open scoped Classical

noncomputable def mass (D : Finset ℕ) : ℝ := ∑ d ∈ D, (d:ℝ)⁻¹

noncomputable def sieveWeight (D : Finset ℕ) (W v : ℕ) : ℝ :=
  if 0 < v ∧ v ≤ W then ((D.filter (· ∣ v)).card : ℝ) / mass D else 0

lemma sieveWeight_nonneg (D : Finset ℕ) (W v : ℕ) : 0 ≤ sieveWeight D W v := by
  have hm : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
  unfold sieveWeight
  split <;> positivity

lemma sieveWeight_smooth {D : Finset ℕ} {W v : ℕ} {Y : ℝ}
    (hs : ∀ d ∈ D, 0 < d ∧ IsSmooth Y d ∧ (W : ℝ) ≤ Y*d)
    (hv : 0 < sieveWeight D W v) : 0 < v ∧ IsSmooth Y v := by
  unfold sieveWeight at hv
  split at hv
  case isFalse => exact (lt_irrefl _ hv).elim
  case isTrue h =>
    have hn : (D.filter (· ∣ v)).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,zero_div] at hv
      exact lt_irrefl _ hv
    obtain ⟨d,hd⟩ := hn
    obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
    obtain ⟨hd0,hsm,hsize⟩ := hs _ hd
    obtain ⟨t,rfl⟩ := hdiv
    have ht : 0 < t := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.1.ne')
    have hl : (t:ℝ) ≤ Y := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by exact_mod_cast hd0)
      rw [mul_comm,← Nat.cast_mul]
      exact (Nat.cast_le.mpr h.2).trans hsize
    exact ⟨h.1,mul hd0 ht hsm (small hl le_rfl)⟩

lemma sieveWeight_le {D : Finset ℕ} {W v : ℕ} (hm : 0 < mass D) :
    sieveWeight D W v ≤ (v.divisors.card:ℝ) / mass D := by
  unfold sieveWeight
  split
  · rename_i h
    apply div_le_div_of_nonneg_right _ hm.le
    exact Nat.cast_le.mpr (card_le_card fun d hd => Nat.mem_divisors.mpr
      ⟨(mem_filter.mp hd).2,h.1.ne'⟩)
  · positivity

end BalogWork

namespace BalogWork
open Finset
open scoped Classical

/-- 小公差下的零频项。每个允许的因子贡献至多 1 的取整误差。 -/
theorem sieveWeight_progression {N W a b q : ℕ} {D : Finset ℕ}
    (hm : 0 < mass D) (hd : ∀ d ∈ D, 0 < d ∧ q.Coprime d)
    (hab : a ≤ b) (hq : q*b < N) (hw : N-q*a ≤ W) :
    |∑ n ∈ Ioc a b, (sieveWeight D W (N-q*n) - 1)| ≤ D.card / mass D := by
  have hen (n : ℕ) (hn : n ∈ Ioc a b) :
      sieveWeight D W (N-q*n) * mass D =
      ∑ d ∈ D, factorWeight (fun _ => 1) d (N-q*n) := by
    have h1 := (Nat.mul_le_mul_left q (mem_Ioc.mp hn).2).trans_lt hq
    have h2 := Nat.mul_le_mul_left q (mem_Ioc.mp hn).1.le
    rw [sieveWeight,if_pos (show 0 < N-q*n ∧ N-q*n ≤ W by omega),div_mul_cancel₀ _ hm.ne']
    simp only [factorWeight,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (∑ n ∈ Ioc a b, (sieveWeight D W (N-q*n) - 1)) * mass D =
      ∑ d ∈ D, (row N (Ioc a b) (fun _ => 1) q d - ((b:ℝ)-a)/d) := by
    rw [sum_sub_distrib,sub_mul,sum_mul,sum_congr rfl hen,sum_comm,sum_sub_distrib,
      sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hab,mul_one]
    unfold mass row
    simp only [div_eq_mul_inv,mul_sum]
  rw [le_div_iff₀ hm,← abs_of_pos hm,← abs_mul,he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle := sum_le_sum (s:=D) (fun d h => row_one (hd d h).1 hab hq.le (hd d h).2)
  simpa using hle

end BalogWork


end

/-! Fejér 核与同余类计数的二次矩。 -/

namespace BalogWork
open Finset
open scoped ComplexConjugate Classical
noncomputable section

def wave (q u h : ℕ) [NeZero q] : ℂ := ZMod.stdAddChar ((h : ZMod q) * (u : ZMod q))

def kernel (q H u : ℕ) [NeZero q] : ℝ :=
  H + 2 * (∑ h ∈ Ioc 0 H, ((H:ℝ) - h) * (wave q u h).re)

lemma wave_norm {q : ℕ} [NeZero q] (u h : ℕ) : ‖wave q u h‖ = 1 := by
  rw [wave,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma wave_sub {q : ℕ} [NeZero q] (u h k : ℕ) (hl : k ≤ h) :
    wave q u h * conj (wave q u k) = wave q u (h-k) := by
  have hn : wave q u k * conj (wave q u k) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
    norm_num
  conv_lhs =>
    lhs
    rw [← Nat.sub_add_cancel hl]
  rw [show wave q u (h-k+k) = wave q u (h-k) * wave q u k by
    simp only [wave,Nat.cast_add,add_mul,AddChar.map_add_eq_mul],mul_assoc,hn,mul_one]

theorem kernel_eq (q H u : ℕ) [NeZero q] :
    kernel q H u = ‖∑ k ∈ range H, wave q u k‖ ^ 2 := by
  induction H with
  | zero => simp [kernel]
  | succ H ih =>
    have step : kernel q (H+1) u = kernel q H u + 1 + 2 *
        (∑ h ∈ Ioc 0 H, (wave q u h).re) := by
      have is : Ioc 0 (H+1) = insert (H+1) (Ioc 0 H) := by
        ext h; simp; omega
      unfold kernel
      rw [is,sum_insert (by simp)]
      push_cast
      simp only [sub_self,zero_mul,zero_add,show ∀ h : ℕ, (H:ℝ) + 1 - h = (H-h)+1
        from fun h => by ring,add_mul,one_mul,sum_add_distrib]
      ring
    have cc : (wave q u H * conj (∑ k ∈ range H, wave q u k)).re =
        ∑ h ∈ Ioc 0 H, (wave q u h).re := by
      rw [map_sum,mul_sum,Complex.re_sum]
      refine sum_nbij' (fun k => H-k) (fun h => H-h) ?_ ?_ ?_ ?_ ?_
      all_goals simp only [mem_range,mem_Ioc]
      · omega
      · omega
      · omega
      · omega
      · intro k hk; rw [wave_sub _ _ _ hk.le]
    rw [step,ih, sum_range_succ,add_comm _ (wave q u H)]
    conv_rhs => rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,wave_norm,cc]
    ring

theorem kernel_nonneg (q H u : ℕ) [NeZero q] : 0 ≤ kernel q H u := by
  rw [kernel_eq]; exact sq_nonneg _

lemma standard_exp {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n:ZMod q) = Complex.exp (Complex.I * (↑(2*Real.pi*n/q:ℝ) : ℂ)) := by
  rw [show (n:ZMod q) = ((n:ℤ):ZMod q) by norm_cast,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma wave_re {q : ℕ} [NeZero q] (u h : ℕ) (hu : 16*h*u ≤ q) :
    1/2 ≤ (wave q u h).re := by
  have hb : ‖wave q u h - 1‖ ≤ 1/2 := by
    have hq : 0 < q := NeZero.pos _
    rw [wave,← Nat.cast_mul,standard_exp]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    push_cast
    have h' : 16 * (h:ℝ) * u ≤ q := by exact_mod_cast hu
    nlinarith only [h',mul_le_mul_of_nonneg_right Real.pi_le_four
      (show 0 ≤ (h:ℝ)*u by positivity)]
  have he := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hb)
  simp only [Complex.sub_re,Complex.one_re] at he
  linarith

theorem kernel_lower {q H u : ℕ} [NeZero q] (hu : 16*H*u ≤ q) :
    ((H:ℝ)/2)^2 ≤ kernel q H u := by
  rw [kernel_eq]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [Complex.re_sum]
  have h := sum_le_sum (s:=range H) (f:=fun _ => (1:ℝ)/2)
    (g:=fun h => (wave q u h).re) (fun h hh =>
      wave_re u h ((Nat.mul_le_mul_right u (Nat.mul_le_mul_left 16
        (mem_range.mp hh).le)).trans hu))
  simpa [div_eq_mul_inv] using h

end
end BalogWork

namespace BalogWork
open Finset
open scoped ComplexConjugate Classical
noncomputable section

variable {q : ℕ} [NeZero q]

def twist (N h : ℕ) (x : ZMod q) : ℂ :=
  if IsUnit x then ZMod.stdAddChar ((↑(N*h : ℕ) : ZMod q) * x⁻¹) else 0

def osc (N H : ℕ) (x : ZMod q) : ℝ :=
  ∑ h ∈ Ioc 0 H, ((H:ℝ)-h) * (twist N h x).re

def test (N H : ℕ) (x : ZMod q) : ℝ := H + 2 * osc N H x

theorem test_eq {N H u : ℕ} {x : ZMod q} (hu : IsUnit x)
    (hx : (u:ZMod q) * x = N) :
    test N H x = kernel q H u := by
  unfold test osc kernel
  congr 2
  refine sum_congr rfl fun h _ => ?_
  rw [twist,if_pos hu,Nat.cast_mul,← hx,show (u:ZMod q)*x*(h:ZMod q)*x⁻¹ = (h:ZMod q)*(u:ZMod q) by
    rw [show (u:ZMod q)*x*(h:ZMod q)*x⁻¹ = (h:ZMod q)*(u:ZMod q)*(x*x⁻¹) by ring,
      ZMod.mul_inv_of_unit _ hu,mul_one]]
  rfl

lemma test_nonneg (N H : ℕ) (x : ZMod q) : 0 ≤ test N H x := by
  by_cases hx : IsUnit x
  · have h : (((↑N : ZMod q) * x⁻¹).val : ZMod q) * x = N := by
      rw [ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit _ hx,mul_one]
    rw [test_eq hx h]
    exact kernel_nonneg ..
  · simp [test,osc,twist,hx]

def packet (D q : ℕ) := Ico (D*q) (2*D*q)

def classSum (D : ℕ) (g : ℕ → ℝ) (x : ZMod q) :=
  ∑ w ∈ (packet D q).filter (fun w : ℕ => (w:ZMod q) = x), g w

lemma packet_param (D : ℕ) (x : ZMod q) (g : ℕ → ℝ) :
    classSum D g x = ∑ j ∈ range D, g ((D+j)*q+x.val) := by
  have hq : 0 < q := NeZero.pos _
  have hval := x.val_lt
  symm
  refine sum_nbij' (fun j => (D+j)*q+x.val) (fun w => w/q-D) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hj' := mem_range.mp hj
    have ha := Nat.mul_le_mul_right q (show D ≤ D+j by omega)
    have hb := Nat.mul_le_mul_right q (show D+j+1 ≤ 2*D by omega)
    rw [Nat.add_mul,one_mul] at hb
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
    simp
  · intro w hw
    have hw' := mem_Ico.mp (mem_filter.mp hw).1
    have hlo := (Nat.le_div_iff_mul_le hq).mpr hw'.1
    have := (Nat.div_lt_iff_lt_mul hq).mpr hw'.2
    exact mem_range.mpr (by omega)
  · intro j hj
    rw [add_comm, Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hval]
    omega
  · intro w hw
    obtain ⟨hw,hx⟩ := mem_filter.mp hw
    have ha := (Nat.le_div_iff_mul_le hq).mpr (mem_Ico.mp hw).1
    rw [Nat.add_sub_of_le ha,← hx,ZMod.val_natCast,mul_comm]
    exact Nat.div_add_mod w q

lemma class_const (D : ℕ) (x : ZMod q) : classSum D (fun _ => 1) x = (D:ℝ) := by
  simp [packet_param]

lemma class_total (D : ℕ) (g : ℕ → ℝ) (f : ZMod q → ℝ) :
    ∑ x : ZMod q, f x * classSum D g x =
    ∑ w ∈ packet D q, f (w:ZMod q) * g w := by
  unfold classSum
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  simp

def energy (N q H D : ℕ) [NeZero q] (g : ℕ → ℝ) :=
  ∑ x : ZMod q, test N H x * (classSum D g x - D)^2

theorem detect {N H D : ℕ} (hn : N.Coprime q) (A : Finset ℕ) (g : ℕ → ℝ)
    (ha : ∀ u ∈ A, u < q ∧ u.Coprime q ∧ 16*H*u ≤ q) :
    ((H:ℝ)/2)^2 * ∑ u ∈ A, (classSum D g ((↑u:ZMod q)⁻¹ * (N:ZMod q)) - D)^2 ≤
      energy N q H D g := by
  let T := fun u : ℕ => (u:ZMod q)⁻¹ * (N:ZMod q)
  have hT (u : ℕ) (hu : u ∈ A) : IsUnit (T u) ∧ (u:ZMod q) * T u = N := by
    have hc := (ha u hu).2.1
    have e : (u:ZMod q) * T u = N := by
      rw [show T u = (u:ZMod q)⁻¹ * (N:ZMod q) from rfl,← mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul]
    have hunit := (ZMod.isUnit_iff_coprime ..).mpr hn
    rw [← e] at hunit
    exact ⟨((Commute.all _ _).isUnit_mul_iff.mp hunit).2,e⟩
  have inj : Set.InjOn T A := by
    intro u hu v hv he
    have h : (u:ZMod q) = v := (hT u hu).1.mul_left_inj.mp (by
      rw [(hT u hu).2,he,(hT v hv).2])
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (ha u hu).1,Nat.mod_eq_of_lt (ha v hv).1]
      using congrArg ZMod.val h
  unfold energy
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (A.image T))
    (fun x _ _ => mul_nonneg (test_nonneg _ _ _) (sq_nonneg _)))
  rw [sum_image inj]
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [test_eq (hT u hu).1 (hT u hu).2]
  exact kernel_lower (ha u hu).2.2

end
end BalogWork

namespace BalogWork
open Finset
lemma ordered_square (V : Finset ℕ) (g : ℕ → ℝ) :
    (∑ v ∈ V, g v)^2 = ∑ v ∈ V, (g v)^2 +
      2 * ∑ v ∈ V, ∑ w ∈ V with v < w, g v * g w := by
  have he : (∑ v ∈ V, ∑ w ∈ V with w < v, g v * g w) =
      ∑ v ∈ V, ∑ w ∈ V with v < w, g v * g w := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [mul_comm (g w)]
  rw [two_mul,← he]
  conv_rhs => rhs; rhs; rw [he]
  rw [← sum_add_distrib,← sum_add_distrib,pow_two,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have hdiag : (g v)^2 = ∑ w ∈ V, if w = v then g v * g w else (0:ℝ) := by
    simp [hv,pow_two]
  rw [hdiag,mul_sum,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> try omega
  all_goals ring

end BalogWork
namespace BalogWork
open Finset
open scoped Classical
noncomputable section

variable {q : ℕ} [NeZero q]

def pairs (D q : ℕ) (g : ℕ → ℝ) (w : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 D, if (D+d)*q ≤ w then g (w-d*q) else 0

lemma pairs_eq (D : ℕ) (g : ℕ → ℝ) {w : ℕ} (hw : w ∈ packet D q) :
    pairs D q g w = ∑ v ∈ (packet D q).filter (fun v : ℕ => (v:ZMod q) = (w:ZMod q) ∧ v < w), g v := by
  have hq := NeZero.pos q
  have hwu := (mem_Ico.mp hw).2
  have hwu0 := hwu
  rw [show 2*D*q = D*q+D*q by ring] at hwu
  unfold pairs
  rw [← sum_filter]
  have h (v : ℕ) (hv : v ∈ (packet D q).filter
      (fun v : ℕ => (v:ZMod q) = (w:ZMod q) ∧ v < w)) :
      v < w ∧ (w-v)/q*q = w-v := by
    obtain ⟨_,he,hv⟩ := mem_filter.mp hv
    exact ⟨hv,Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hv.le).mp
      (ZMod.natCast_eq_natCast_iff .. |>.mp he))⟩
  refine sum_nbij' (fun d => w-d*q) (fun v => (w-v)/q) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hle⟩ := mem_filter.mp hd
    have hp := Nat.mul_pos (mem_Ioc.mp hd).1 hq
    rw [Nat.add_mul] at hle
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_,by omega⟩
    rw [Nat.cast_sub (show d*q ≤ w by omega)]
    simp
  · intro v hv
    obtain ⟨hv',he⟩ := h v hv
    have hvl := (mem_Ico.mp (mem_filter.mp hv).1).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero ?_,?_⟩,?_⟩
    · intro hz; rw [hz,zero_mul] at he; omega
    · exact Nat.le_of_mul_le_mul_right (by omega) hq
    · rw [Nat.add_mul,he]; omega
  · intro d hd
    have he := (mem_filter.mp hd).2
    rw [Nat.add_mul] at he
    rw [Nat.sub_sub_self (show d*q ≤ w by omega),Nat.mul_div_cancel _ hq]
  · intro v hv
    obtain ⟨hv',he⟩ := h v hv
    rw [he,Nat.sub_sub_self hv'.le]
  · intro d hd; rfl

lemma class_square (D : ℕ) (g : ℕ → ℝ) (x : ZMod q) :
    classSum D g x ^ 2 =
      classSum D (fun w => g w ^ 2 + 2 * (g w * pairs D q g w)) x := by
  unfold classSum
  rw [ordered_square]
  have he (w : ℕ) (hw : w ∈ (packet D q).filter (fun v : ℕ => (v:ZMod q) = x)) :
      g w * pairs D q g w =
      ∑ v ∈ ((packet D q).filter (fun v : ℕ => (v:ZMod q) = x)).filter (· < w), g w * g v := by
    rw [pairs_eq D g (mem_filter.mp hw).1,(mem_filter.mp hw).2,filter_filter,mul_sum]
  rw [sum_add_distrib,← mul_sum,sum_congr rfl he]
  have swap (V : Finset ℕ) : (∑ v ∈ V, ∑ w ∈ V with w < v, g v * g w) =
      ∑ v ∈ V, ∑ w ∈ V with v < w, g v * g w := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [mul_comm (g w)]
  rw [swap]

def pairTerm (D : ℕ) (g : ℕ → ℝ) (f : ZMod q → ℝ) :=
  ∑ w ∈ packet D q, f (w:ZMod q) * (g w * pairs D q g w)

lemma weighted_square (D : ℕ) (g : ℕ → ℝ) (f : ZMod q → ℝ) :
    ∑ x : ZMod q, f x * classSum D g x ^ 2 =
      (∑ w ∈ packet D q, f (w:ZMod q) * g w ^ 2) + 2 * pairTerm D g f := by
  simp_rw [class_square]
  rw [class_total,pairTerm,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun w hw => by ring

def center (g : ℕ → ℝ) (v : ℕ) := g v - 1

lemma class_center (D : ℕ) (g : ℕ → ℝ) (x : ZMod q) :
    classSum D (center g) x = classSum D g x - D := by
  have h := class_const D x
  unfold classSum at *
  unfold center
  rw [sum_sub_distrib,h]

theorem energy_formula (N H D : ℕ) (g : ℕ → ℝ) :
    energy N q H D g =
      (H:ℝ) * ((∑ w ∈ packet D q, center g w ^ 2) +
        2 * pairTerm D (center g) (fun _ : ZMod q => 1)) +
      2 * (((∑ w ∈ packet D q, osc N H (w:ZMod q) * g w ^ 2) +
        2 * pairTerm D g (osc N H : ZMod q → ℝ)) -
        2 * D * (∑ w ∈ packet D q, osc N H (w:ZMod q) * g w) +
        (D:ℝ)^2 * ∑ x : ZMod q, osc N H x) := by
  have h := weighted_square D (center g) (fun _ : ZMod q => 1)
  simp only [one_mul,class_center] at h
  rw [← h,← weighted_square,← class_total D g (osc N H : ZMod q → ℝ)]
  simp only [energy,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold test; ring

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical
noncomputable section

def qWindow (X B D d w : ℕ) := Ioc (max X (w/(2*D))) (min B (w/(D+d)))

lemma mem_qWindow {X B D d w q : ℕ} (hD : 0 < D) :
    q ∈ qWindow X B D d w ↔ q ∈ Ioc X B ∧ w ∈ packet D q ∧ (D+d)*q ≤ w := by
  simp only [qWindow,packet,mem_Ioc,mem_Ico,max_lt_iff,le_min_iff,
    Nat.div_lt_iff_lt_mul (show 0 < 2*D by omega),
    Nat.le_div_iff_mul_le (show 0 < D+d by omega)]
  rw [mul_comm q (D+d),mul_comm q (2*D),Nat.add_mul]
  omega

def linkSum (q D : ℕ) (g : ℕ → ℝ) (f : ℕ → ℝ) :=
  ∑ w ∈ packet D q, f w * (g w * pairs D q g w)

lemma switch_links (X B D : ℕ) (hD : 0 < D) (g : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Ioc X B, linkSum q D g (f q)) =
      ∑ w ∈ range (2*D*B), g w * ∑ d ∈ Ioc 0 D,
        ∑ q ∈ qWindow X B D d w, f q w * g (w-d*q) := by
  let J := range (2*D*B)
  have he (q : ℕ) (hq : q ∈ Ioc X B) :
      linkSum q D g (f q) =
        ∑ w ∈ J, g w * ∑ d ∈ Ioc 0 D,
          if q ∈ qWindow X B D d w then f q w * g (w-d*q) else 0 := by
    have hs : packet D q ⊆ J := fun w hw => mem_range.mpr
      ((mem_Ico.mp hw).2.trans_le (Nat.mul_le_mul_left (2*D) (mem_Ioc.mp hq).2))
    rw [← sum_subset hs (f:=fun w => g w * ∑ d ∈ Ioc 0 D,
          if q ∈ qWindow X B D d w then f q w * g (w-d*q) else 0)]
    · refine sum_congr rfl fun w hw => ?_
      simp only [mem_qWindow hD,hq,hw,true_and,pairs,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split <;> ring
    · intro w _ hw
      simp [mem_qWindow hD,hw]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum,sum_comm]
  refine congrArg (g w * ·) (sum_congr rfl fun d _ => ?_)
  rw [← sum_filter,show (Ioc X B).filter (fun q => q ∈ qWindow X B D d w) =
    qWindow X B D d w by
      ext q
      simp only [mem_filter,mem_qWindow hD]
      tauto]

theorem zero_bound (X B D : ℕ) (hD : 0 < D) (g : ℕ → ℝ) {C E : ℝ}
    (hg : ∀ w < 2*D*B, |g w| ≤ C) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hp : ∀ w < 2*D*B, ∀ d ∈ Ioc 0 D, ∀ a b : ℕ, a ≤ b → d*b < w →
      |∑ q ∈ Ioc a b, g (w-d*q)| ≤ E) :
    |∑ q ∈ Ioc X B, linkSum q D g (fun _ => 1)| ≤
      (2*D*(B:ℝ)) * (C * (D*E)) := by
  rw [switch_links X B D hD g (fun _ _ => 1)]
  simp only [one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsize : (∑ _w ∈ range (2*D*B), C * (D*E)) = 2*D*(B:ℝ) * (C * (D*E)) := by
    simp [nsmul_eq_mul]
  rw [← hsize]
  refine sum_le_sum fun w hw => ?_
  rw [abs_mul]
  refine mul_le_mul (hg _ (mem_range.mp hw)) ((abs_sum_le_sum_abs _ _).trans ?_)
    (abs_nonneg _) hc
  have hs : (∑ _d ∈ Ioc 0 D, E) = D*E := by simp [nsmul_eq_mul]
  rw [← hs]
  refine sum_le_sum fun d hd => ?_
  let b := min B (w/(D+d))
  let a := max X (w/(2*D))
  by_cases h : a < b
  · obtain ⟨hq,_,hb⟩ := (mem_qWindow hD (X:=X) (B:=B) (d:=d) (w:=w) (q:=b)).mp
      (mem_Ioc.mpr ⟨h,le_rfl⟩)
    rw [Nat.add_mul] at hb
    exact hp w (mem_range.mp hw) d hd a b h.le (by
      have := Nat.mul_pos hD ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1)
      omega)
  · have hz : qWindow X B D d w = ∅ := Ioc_eq_empty_of_le (le_of_not_gt h)
    rw [hz,sum_empty,abs_zero]; exact he
end
end BalogWork
namespace BalogWork
open Finset
lemma char_orthogonal {q : ℕ} [NeZero q] (t : ZMod q) :
    ∑ h : ZMod q, ZMod.stdAddChar (t*h) = if t = 0 then (q:ℂ) else 0 := by
  split_ifs with ht
  · simp [ht,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)

end BalogWork
namespace BalogWork
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q]

def invertibles (q : ℕ) [NeZero q] : Finset (ZMod q) := univ.filter IsUnit

lemma invertible_mem {x : ZMod q} : x ∈ invertibles q ↔ IsUnit x := by
  simp [invertibles]

lemma star_wave (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  apply mul_left_cancel₀ (show ZMod.stdAddChar x ≠ 0 by
    intro e; simp [e] at hn)
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,← AddChar.map_add_eq_mul]
  simp

lemma mult_fiber {N h : ℕ} (hn : N.Coprime q) (hh : 0 < h) (x : ZMod q) :
    ((invertibles q).filter (fun y => (↑(N*h:ℕ) : ZMod q) * (x-y) = 0)).card ≤ h := by
  refine le_trans ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α:=ZMod q) hh)
  refine card_le_card_of_injOn (fun y => x-y) ?_ (fun _ _ _ _ he => sub_right_injective he)
  intro y hy
  have he := (mem_filter.mp hy).2
  rw [Nat.cast_mul,mul_assoc] at he
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [nsmul_eq_mul]
    exact ((ZMod.isUnit_iff_coprime ..).mpr hn).mul_right_inj.mp
      (he.trans (mul_zero _).symm)⟩

def complete (q : ℕ) [NeZero q] (a : ZMod q) :=
  ∑ x ∈ invertibles q, ZMod.stdAddChar (a*x)

lemma complete_scale (a t : ZMod q) (ht : IsUnit t) :
    complete q (a*t) = complete q a := by
  have hi : IsUnit t⁻¹ := IsUnit.of_mul_eq_one t (ZMod.inv_mul_of_unit t ht)
  unfold complete
  refine sum_nbij' (fun x => t*x) (fun y => t⁻¹*y)
    (fun x hx => invertible_mem.mpr (ht.mul (invertible_mem.mp hx)))
    (fun y hy => invertible_mem.mpr (hi.mul (invertible_mem.mp hy))) ?_ ?_ ?_
  · intro x _; rw [← mul_assoc,ZMod.inv_mul_of_unit _ ht,one_mul]
  · intro x _; rw [← mul_assoc,ZMod.mul_inv_of_unit _ ht,one_mul]
  · intro x _; rw [mul_assoc]

lemma complete_parseval {N h : ℕ} (hn : N.Coprime q) (hh : 0 < h) :
    ∑ t : ZMod q, ‖complete q ((↑(N*h:ℕ) : ZMod q)*t)‖^2 ≤
      (invertibles q).card * ((h:ℝ)*q) := by
  let a : ZMod q := ↑(N*h:ℕ)
  let U := invertibles q
  have he (t : ZMod q) : ‖complete q (a*t)‖^2 =
      ∑ x ∈ U, ∑ y ∈ U, (ZMod.stdAddChar ((a*(x-y))*t)).re := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
    unfold complete
    rw [map_sum,sum_mul,Complex.re_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum,Complex.re_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [star_wave,← AddChar.map_add_eq_mul,show a*t*x + -(a*t*y) = a*(x-y)*t by ring]
  change ∑ t : ZMod q, ‖complete q (a*t)‖^2 ≤ _
  simp_rw [he]
  rw [sum_comm]
  have hr : (U.card:ℝ) * ((h:ℝ)*q) = ∑ _x ∈ U, (h:ℝ)*q := by simp
  rw [hr]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm]
  simp_rw [← Complex.re_sum,char_orthogonal]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Nat.cast_mul,Complex.natCast_re,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mult_fiber hn hh x)) (by positivity)

theorem twist_bound {N h : ℕ} (hn : N.Coprime q) (hh : 0 < h) :
    ‖∑ x : ZMod q, twist N h x‖^2 ≤ (h:ℝ)*q := by
  let a : ZMod q := ↑(N*h:ℕ)
  have he : ∑ x : ZMod q, twist N h x = complete q a := by
    unfold twist complete
    rw [← sum_filter]
    have hh' (x : ZMod q) (hx : x ∈ invertibles q) :
        x⁻¹ ∈ invertibles q ∧ (x⁻¹)⁻¹ = x := by
      have h := ZMod.inv_mul_of_unit _ (invertible_mem.mp hx)
      exact ⟨invertible_mem.mpr (IsUnit.of_mul_eq_one x h),
        ZMod.inv_eq_of_mul_eq_one _ _ _ h⟩
    exact sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹)
      (fun x hx => (hh' x hx).1) (fun x hx => (hh' x hx).1)
      (fun x hx => (hh' x hx).2) (fun x hx => (hh' x hx).2) (fun _ _ => rfl)
  rw [he]
  have hc : 0 < ((invertibles q).card:ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,invertible_mem.mpr isUnit_one⟩)
  apply le_of_mul_le_mul_left _ hc
  refine le_trans ?_ (complete_parseval hn hh)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (invertibles q))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_congr rfl (g:=fun _ => ‖complete q a‖^2) (fun x hx => by
    rw [complete_scale _ _ (invertible_mem.mp hx)])]
  simp

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical ComplexConjugate
noncomputable section

lemma exp_dist (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x:ℂ)) - Complex.exp (Complex.I * (y:ℂ))‖ ≤ |x-y| := by
  have e : Complex.exp (Complex.I * (x:ℂ)) - Complex.exp (Complex.I * (y:ℂ)) =
      Complex.exp (Complex.I * (y:ℂ)) *
        (Complex.exp (Complex.I * (↑(x-y:ℝ) : ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [e,norm_mul,Complex.norm_exp,Complex.mul_re]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y)

def smoothWave (X w a b t j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (↑(2*Real.pi*(a:ℝ) /
    ((max X (b-t*j):ℕ) * (max X w : ℕ)):ℝ) : ℂ))

lemma smoothWave_norm (X w a b t j : ℕ) : ‖smoothWave X w a b t j‖ = 1 := by
  simp only [smoothWave,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero]

lemma smoothWave_step {X w a b t : ℕ} (hX : 0 < X) (j : ℕ) :
    ‖smoothWave X w a b t (j+1) - smoothWave X w a b t j‖ ≤
      8 * (a:ℝ) * t / X ^ 3 := by
  let l := max X (b-t*(j+1))
  let r := max X (b-t*j)
  let m := max X w
  have hl : X ≤ l := le_max_left ..
  have hr : X ≤ r := le_max_left ..
  have hm : X ≤ m := le_max_left ..
  have h₀ : l ≤ r := by dsimp [l,r]; rw [Nat.mul_succ]; omega
  have h₁ : r ≤ l+t := by dsimp [l,r]; rw [Nat.mul_succ]; omega
  refine (exp_dist _ _).trans ?_
  change |2*Real.pi*(a:ℝ)/((l:ℝ)*m)-2*Real.pi*(a:ℝ)/((r:ℝ)*m)| ≤ _
  have hlp := hX.trans_le hl
  have hrp := hX.trans_le hr
  have hmp := hX.trans_le hm
  rw [show 2*Real.pi*(a:ℝ)/(l*m:ℝ)-2*Real.pi*(a:ℝ)/(r*m:ℝ) =
    2*Real.pi*a*((r:ℝ)-l)/(l*r*m:ℝ) by field_simp]
  have hsub : 0 ≤ (r:ℝ)-l := sub_nonneg.mpr (Nat.cast_le.mpr h₀)
  rw [abs_of_nonneg (by positivity)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · refine mul_le_mul ?_ (by exact sub_le_iff_le_add.mpr (by
      rw [add_comm]; exact_mod_cast h₁)) hsub (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (by positivity)
  · rw [pow_succ,sq]
    gcongr

def mask (lo hi b t : ℕ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  if lo < b-t*j ∧ b-t*j ≤ hi then f j else 0

lemma mask_variation (lo hi b t L : ℕ) (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ j, ‖f (j+1)-f j‖ ≤ C) :
    ∑ j ∈ range (L-1), ‖mask lo hi b t f (j+1) - mask lo hi b t f j‖ ≤
      L*C + 2 := by
  let z := fun a j : ℕ => if b-t*j ≤ a then (1:ℝ) else 0
  let F := fun j : ℕ => z lo j + z hi j
  have hs (j : ℕ) :
      ‖mask lo hi b t f (j+1) - mask lo hi b t f j‖ ≤ C + (F (j+1)-F j) := by
    have hm : b - t*(j+1) ≤ b-t*j := by rw [Nat.mul_succ]; omega
    dsimp [mask,F,z]
    split_ifs <;> (try omega) <;> (try simp only [sub_zero,zero_sub,norm_neg,norm_zero]) <;> (linarith [hd j,hf j,hf (j+1)])
  refine (sum_le_sum (s:=range (L-1)) fun j _ => hs j).trans ?_
  rw [sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hc) ?_
  dsimp [F,z]; split_ifs <;> norm_num

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def offset (d w v : ℕ) := (w-v)/d

def strand (d t w v j : ℕ) := offset d w v - t*j

lemma strand_spec {d t w v j : ℕ} (he : w = v + d * offset d w v)
    (hp : 0 < strand d t w v j) :
    v + d*t*j + d * strand d t w v j = w ∧ strand d t w v j + t*j = offset d w v := by
  have hl : t*j ≤ offset d w v := by unfold strand at hp; omega
  have heq := Nat.sub_add_cancel hl
  refine ⟨?_,heq⟩
  rw [show v + d*t*j + d * strand d t w v j =
      v + d * (strand d t w v j + t*j) by ring,show strand d t w v j + t*j = _ from heq]
  exact he.symm

lemma sum_strands {L d t w lo hi : ℕ} (hd : 0 < d) (ht : 0 < t) (hw : w ≤ L)
    (hb : d*hi ≤ w) (f : ℕ → ℕ → ℂ) :
    (∑ q ∈ Ioc lo hi, f (w-d*q) q) =
      ∑ v ∈ range (d*t), ∑ j ∈ range L,
        if w = v+d*offset d w v ∧ lo < strand d t w v j ∧ strand d t w v j ≤ hi
        then f (v+d*t*j) (strand d t w v j) else 0 := by
  let P := fun z : ℕ × ℕ => w = z.1+d*offset d w z.1 ∧
    lo < strand d t w z.1 z.2 ∧ strand d t w z.1 z.2 ≤ hi
  let Z := ((range (d*t)) ×ˢ (range L)).filter P
  let e := fun q : ℕ => ((w-d*q)%(d*t),(w-d*q)/(d*t))
  let i := fun z : ℕ × ℕ => strand d t w z.1 z.2
  have he (q : ℕ) (hq : q ∈ Ioc lo hi) : e q ∈ Z ∧ i (e q) = q ∧
      (e q).1 + d*t*(e q).2 = w-d*q := by
    have hq0 := (Nat.zero_le lo).trans_lt (mem_Ioc.mp hq).1
    have hl := (Nat.mul_le_mul_left d (mem_Ioc.mp hq).2).trans hb
    have heq : (e q).1 + d*t*(e q).2 = w-d*q := Nat.mod_add_div _ _
    have hw' : w = (e q).1 + d * (q+t*(e q).2) := by
      rw [Nat.mul_add,← Nat.mul_assoc]
      omega
    have hx : offset d w (e q).1 = q+t*(e q).2 := by
      unfold offset
      conv_lhs => arg 1; lhs; rw [hw']
      rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
    have eq : i (e q) = q := by dsimp only [i,strand]; rw [hx,Nat.add_sub_cancel]
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd ht)),
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (by have := Nat.mul_pos hd hq0; omega))⟩,?_⟩,
      eq,heq⟩
    exact ⟨by rw [hx]; exact hw',show lo < i (e q) ∧ i (e q) ≤ hi by rw [eq]; exact mem_Ioc.mp hq⟩
  have hi' (z : ℕ × ℕ) (hz : z ∈ Z) : i z ∈ Ioc lo hi ∧ e (i z) = z := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hv := mem_range.mp (mem_product.mp hz).1
    obtain ⟨h₁,h₂⟩ := hz'
    have h₃ := (strand_spec (t:=t) (j:=z.2) h₁ ((Nat.zero_le _).trans_lt h₂.1)).1
    change z.1 + d*t*z.2 + d*i z = w at h₃
    have hs : w-d*i z = z.1+d*t*z.2 := by omega
    refine ⟨mem_Ioc.mpr h₂,?_⟩
    dsimp only [e]
    rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,
      Nat.add_mul_div_left _ _ (Nat.mul_pos hd ht),Nat.div_eq_of_lt hv,zero_add]
  rw [← sum_product',← sum_filter]
  exact sum_nbij' e i (fun q hq => (he _ hq).1) (fun z hz => (hi' _ hz).1)
    (fun q hq => (he _ hq).2.1) (fun z hz => (hi' _ hz).2) (fun q hq => by
      change f (w-d*q) q = f _ (i (e q))
      rw [(he _ hq).2.1,(he _ hq).2.2])

end
end BalogWork
namespace BalogWork
open Finset RML.ExpSum.Weil
open scoped Classical ComplexConjugate
noncomputable section

def coef (N X d t r v : ℕ) [NeZero t] (lo hi : ℕ → ℕ)
    (c : ℕ → ℂ) (i : ℕ × ℕ) (j : ℕ) :=
  let w := r*i.1*t
  let b := offset d w v
  if w = v+d*b ∧ b.Coprime t then
    (c i.2 * smallPhase (r*i.1) t b (N*i.2)) *
    mask (lo i.1) (hi i.1) b t (smoothWave X w (N*i.2) b t) j
  else 0

lemma coef_le {N X d t r v H L : ℕ} [NeZero t] (hX : 0 < X) (lo hi : ℕ → ℕ)
    (c : ℕ → ℂ) (i : ℕ × ℕ) (hc : ‖c i.2‖ ≤ 1) (hh : i.2 ≤ H) :
    (∀ j, ‖coef N X d t r v lo hi c i j‖ ≤ 1) ∧
    ∑ j ∈ range (L-1), ‖coef N X d t r v lo hi c i (j+1) - coef N X d t r v lo hi c i j‖ ≤
      L * (8 * ((N:ℝ)*H) * t / X^3) + 2 := by
  let w := r*i.1*t
  let b := offset d w v
  by_cases h : w = v+d*b ∧ b.Coprime t
  · have ha : ‖c i.2 * smallPhase (r*i.1) t b (N*i.2)‖ ≤ 1 := by
      rw [norm_mul,smallPhase,norm_stdAddChar_eq_one,mul_one]; exact hc
    simp only [coef,show r*i.1*t = w from rfl,show offset d w v = b from rfl,if_pos h]
    constructor
    · intro j
      rw [norm_mul]
      apply mul_le_one₀ ha (norm_nonneg _)
      unfold mask; split <;> simp [smoothWave_norm]
    · rw [norm_mul] at ha
      simp_rw [← mul_sub,norm_mul]
      rw [← mul_sum]
      refine le_trans (mul_le_of_le_one_left ?_ ha) ?_
      · exact sum_nonneg fun _ _ => norm_nonneg _
      refine mask_variation _ _ _ _ _ _ (fun j => (smoothWave_norm ..).le)
        (by positivity) (fun j => (smoothWave_step hX j).trans ?_)
      push_cast
      gcongr
  · simp only [coef,show r*i.1*t = w from rfl,show offset d w v = b from rfl,if_neg h,
      norm_zero,sub_zero,sum_const_zero]
    exact ⟨fun _ => zero_le_one,by positivity⟩

lemma coef_phase {N X d t r v x A p h j : ℕ} [NeZero t] [NeZero r] [NeZero p]
    (hX : 0 < X) (lo hi : ℕ → ℕ) (hlo : X ≤ lo p) (hw0 : d * hi p ≤ r*p*t) (hd0 : 0 < d) (c : ℕ → ℂ)
    (hd : d.Coprime (r*p)) (ht : (r*p).Coprime t)
    (hx : (x:ZMod (r*p))*(d*t) = v)
    (ha : (↑(A*h : ℕ) : ZMod (r*p)) = (↑(N*h : ℕ) : ZMod (r*p)) * ((t:ZMod (r*p))⁻¹)^2) :
    (if r*p*t = v+d*offset d (r*p*t) v ∧ lo p < strand d t (r*p*t) v j ∧
        strand d t (r*p*t) v j ≤ hi p then
       c h * originalPhase (strand d t (r*p*t) v j) (r*p*t) (N*h) else 0) =
      coef N X d t r v lo hi c (p,h) j * phaseFamily r A x (p,h) j := by
  let w := r*p*t
  let b := offset d w v
  let q := strand d t w v j
  change (if w = v+d*b ∧ lo p < q ∧ q ≤ hi p then c h * originalPhase q w (N*h) else 0) =
    (if w = v+d*b ∧ b.Coprime t then (c h * smallPhase (r*p) t b (N*h)) *
      mask (lo p) (hi p) b t (smoothWave X w (N*h) b t) j else 0) * _
  by_cases he : w = v+d*b
  · by_cases hz : lo p < q ∧ q ≤ hi p
    · have hq : X < q := hlo.trans_lt hz.1
      have hp := hX.trans hq
      have hw : X ≤ w := hq.le.trans ((Nat.le_mul_of_pos_left q hd0).trans
        ((Nat.mul_le_mul_left _ hz.2).trans hw0))
      have hspec := strand_spec (t:=t) (j:=j) he hp
      have hc : b.Coprime t ↔ q.Coprime t := by
        rw [← show q+t*j=b from hspec.2,Nat.coprime_add_mul_left_left]
      rw [if_pos ⟨he,hz⟩]
      by_cases hqt : q.Coprime t
      · have hs : smoothWave X w (N*h) b t j = slowPhase q w (N*h) := by
          letI : NeZero (q*w) := ⟨(Nat.mul_pos hp (hX.trans_le hw)).ne'⟩
          rw [slowPhase,dif_neg (NeZero.ne _),standard_exp]
          unfold smoothWave
          rw [show b-t*j=q from rfl,max_eq_right hq.le,max_eq_right hw,Nat.cast_mul q w]
        have heq : v+d*t*j+d*q = r*p*t := hspec.1
        rw [if_pos ⟨he,hc.mpr hqt⟩,mask,show b-t*j=q from rfl,if_pos hz,hs]
        change c h * originalPhase q (r*p*t) (N*h) = _
        rw [phase_bridge hp hd ht hqt heq hx ha,
          show q+t*j=b from hspec.2]
        ring
      · have hn : ¬w.Coprime q := fun e => hqt (e.symm.of_dvd_right (dvd_mul_left _ _))
        simp only [if_neg (show ¬(w = v+d*b ∧ b.Coprime t) from fun s => hqt (hc.mp s.2)),
          originalPhase,dif_neg hp.ne',reciprocalPhase,ZMod.isUnit_iff_coprime,if_neg hn,
          mul_zero,zero_mul]
    · rw [if_neg (show ¬(w=v+d*b ∧ lo p < q ∧ q ≤ hi p) from fun s => hz s.2)]
      rw [mask,show b-t*j=q from rfl,if_neg hz]
      split <;> ring
  · simp [he]

/- 把不同模数的倒数相位转到共同的求和区间。 -/
structure Family (N d t r P H L : ℕ) (S : Finset (ℕ × ℕ)) (B : ℝ) : Prop where
  hd : d.Coprime P
  ht : t.Coprime P
  hn : N.Coprime P
  hs : ∀ i ∈ S, i.1.Prime ∧ 0 < i.2 ∧ i.2 ≤ H ∧ i.2 < i.1 ∧ i.2 < (r*i.1).minFac ∧
      Squarefree (r*i.1) ∧ r*i.1 ∣ P ∧ completionBound (r*i.1) L ≤ B
  hp : ∀ i ∈ S, ∀ k ∈ S, i.1 ≠ k.1 →
      i.2*k.1 < r.minFac ∧ Squarefree (r*i.1*k.1) ∧ r*i.1*k.1 ∣ P ∧
      completionBound (r*i.1*k.1) L ≤ B

def channel (N d t r : ℕ) (lo hi : ℕ → ℕ) (c α : ℕ → ℂ) (i : ℕ × ℕ) :=
  ∑ q ∈ Ioc (lo i.1) (hi i.1), α (r*i.1*t-d*q) *
    (c i.2 * originalPhase q (r*i.1*t) (N*i.2))

theorem family_bound {N X d t r P H L : ℕ} [NeZero r] [NeZero t] [NeZero P]
    {S : Finset (ℕ × ℕ)} {B C R : ℝ} (hX : 0 < X) (hd : 0 < d)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) (F : Family N d t r P H L S B)
    (lo hi : ℕ → ℕ) (c α : ℕ → ℂ)
    (hx : ∀ i ∈ S, X ≤ lo i.1 ∧ d*hi i.1 ≤ r*i.1*t ∧ r*i.1*t ≤ L)
    (hc : ∀ i ∈ S, ‖c i.2‖ ≤ 1) (hα : ∀ j, ‖α j‖ ≤ C)
    (hsize : let V : ℝ := L * (8 * ((N:ℝ)*H) * t / X^3) + 2
             L*C^2 * (S.card * ((L:ℝ) + S.card * ((1+2*V)*B))) ≤ R^2) :
    ‖∑ i ∈ S, channel N d t r lo hi c α i‖ ≤ d*t*R := by
  let V : ℝ := L * (8 * ((N:ℝ)*H) * t / X^3) + 2
  let W := fun (i : ℕ × ℕ) => r*i.1*t
  let K := fun (v j : ℕ) (i : ℕ × ℕ) =>
    if W i = v+d*offset d (W i) v ∧ lo i.1 < strand d t (W i) v j ∧
      strand d t (W i) v j ≤ hi i.1 then
      c i.2 * originalPhase (strand d t (W i) v j) (W i) (N*i.2) else 0
  have eq (i : ℕ × ℕ) (hi' : i ∈ S) : channel N d t r lo hi c α i =
      ∑ v ∈ range (d*t), ∑ j ∈ range L, α (v+d*t*j) * K v j i := by
    have he := sum_strands (lo:=lo i.1) hd (NeZero.pos t) (hx _ hi').2.2 (hx _ hi').2.1
      (fun z q => α z * (c i.2 * originalPhase q (W i) (N*i.2)))
    simp only [channel,K,W,mul_ite,mul_zero] at he ⊢
    exact he
  rw [sum_congr rfl eq,sum_comm,show (d:ℝ)*t*R = ∑ _ ∈ range (d*t), R by simp [nsmul_eq_mul]]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
  obtain ⟨x,A,hA,hxa⟩ := common_parameters v F.hd F.ht F.hn
  have hcorr := phaseFamily_correlation (r:=r) (A:=A) (B:=B) (L:=L) x S
    (fun i hi => by
      obtain ⟨hp,hh,_,h₁,h₂,hsq,hdiv,hb⟩ := F.hs _ hi
      exact ⟨hp,hh,h₁,h₂,hsq,hA.of_dvd_right hdiv,hb⟩)
    (fun i hi k hk hn => by
      obtain ⟨hm,hsq,hdiv,hb⟩ := F.hp _ hi _ hk hn
      exact ⟨hm,hsq,hA.of_dvd_right hdiv,hb⟩)
  have hv' (i : ℕ × ℕ) (hi' : i ∈ S) :=
    coef_le (N:=N) (L:=L) (d:=d) (t:=t) (r:=r) (v:=v) hX lo hi c i (hc i hi') (F.hs i hi').2.2.1
  rw [sum_comm]
  simp_rw [← mul_sum]
  have he (j : ℕ) (i : ℕ × ℕ) (hi' : i ∈ S) : K v j i =
      coef N X d t r v lo hi c i j * phaseFamily r A x i j := by
    letI : NeZero i.1 := ⟨(F.hs _ hi').1.ne_zero⟩
    have hm := (F.hs _ hi').2.2.2.2.2.2.1
    have ha := hxa _ hm
    exact coef_phase hX lo hi (hx _ hi').1 (hx _ hi').2.1 hd c
      (F.hd.of_dvd_right hm) (F.ht.of_dvd_right hm).symm ha.1 (ha.2 i.2)
  simp_rw [fun j => sum_congr rfl (he j)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hR
  refine (weighted_bilinear S (phaseFamily r A x) (coef N X d t r v lo hi c) L hB
    (show 0 ≤ V by unfold V; positivity) (fun i hi j _ => (hv' i hi).1 j)
    (fun i hi => (hv' i hi).2) (fun i _ j _ => phaseFamily_norm ..)
    hcorr (fun j => α (v+d*t*j))).trans (le_trans ?_ hsize)
  refine mul_le_mul_of_nonneg_right ?_ (by dsimp [V]; positivity)
  rw [show (L:ℝ)*C^2 = ∑ _j ∈ range L, C^2 by simp [nsmul_eq_mul]]
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hα _) _

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def freq (N H q w : ℕ) := ∑ h ∈ Ioc 0 H, ((H:ℝ)-h) * (originalPhase q w (N*h)).re

lemma freq_eq (N H q w : ℕ) [NeZero q] :
    freq N H q w = osc N H (w:ZMod q) := by
  simp only [freq,osc,originalPhase,dif_neg (NeZero.ne q)]
  rfl

def mode (H h : ℕ) : ℂ := ((H:ℂ)-h)/H
lemma mode_le {H h : ℕ} (hs : h ∈ Ioc 0 H) : ‖mode H h‖ ≤ 1 := by
  have h₁ : (h:ℝ) ≤ H := Nat.cast_le.mpr (mem_Ioc.mp hs).2
  have h₂ : 0 < H := (mem_Ioc.mp hs).1.trans_le (mem_Ioc.mp hs).2
  rw [mode,norm_div,← Complex.ofReal_natCast H,← Complex.ofReal_natCast h,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) h]

def block (N X B D d e H w : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ qWindow X B D e w, freq N H q w * g (w-d*q)

lemma block_eq (N X B D d e H r t p : ℕ) (g : ℕ → ℝ) (hH : 0 < H) :
    block N X B D d e H (r*p*t) g = (H:ℝ) *
     (∑ h ∈ Ioc 0 H, channel N d t r (fun p => max X (r*p*t/(2*D)))
       (fun p => min B (r*p*t/(D+e))) (mode H) (fun j => (g j:ℂ)) (p,h)).re := by
  simp only [channel,block,qWindow,freq,Complex.re_sum,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun h hh => ?_
  have hc : mode H h = (↑(((H:ℝ)-h)/H):ℂ) := by simp [mode]
  rw [hc,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  field_simp

def groupBound (N X H L T s : ℕ) (C B : ℝ) : ℝ :=
  let V := L * (8 * ((N:ℝ)*H) * T / X^3) + 2
  L*C^2 * (s * ((L:ℝ) + s * ((1+2*V)*B)))

lemma block_sum {N X B D d e H r t P L T : ℕ} [NeZero r] [NeZero t] [NeZero P]
    {S : Finset ℕ} {Z C R : ℝ} (hX : 0 < X) (hd : 0 < d) (hH : 0 < H)
    (ht : t ≤ T) (hde : d ≤ D+e)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (F : Family N d t r P H L (S ×ˢ Ioc 0 H) Z)
    (hl : ∀ p ∈ S, r*p*t ≤ L) (g : ℕ → ℝ) (hg : ∀ j, |g j| ≤ C)
    (hsize : groupBound N X H L T (S.card*H) C Z ≤ R^2) :
    |∑ p ∈ S, block N X B D d e H (r*p*t) g| ≤ H*(d*(t:ℝ)*R) := by
  let lo := fun p => max X (r*p*t/(2*D))
  let hi := fun p => min B (r*p*t/(D+e))
  let W := S ×ˢ Ioc 0 H
  have hs : W.card = S.card * H := by simp [W]
  have hx (i : ℕ × ℕ) (hi' : i ∈ W) :
      X ≤ lo i.1 ∧ d*hi i.1 ≤ r*i.1*t ∧ r*i.1*t ≤ L := by
    refine ⟨le_max_left ..,?_,hl _ (mem_product.mp hi').1⟩
    exact (Nat.mul_le_mul hde (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have hbc : groupBound N X H L t W.card C Z ≤ R^2 := by
    refine le_trans ?_ hsize
    rw [hs]
    dsimp only [groupBound]
    gcongr
  have h := family_bound hX hd hZ hC hR F lo hi (mode H) (fun j => (g j:ℂ)) hx
    (fun i hi => mode_le (mem_product.mp hi).2) (fun j => by
      simpa [Real.norm_eq_abs] using hg j) hbc
  simp_rw [block_eq N X B D d e H r t _ g hH]
  rw [← mul_sum,← Complex.re_sum,← sum_product',abs_mul,abs_of_nonneg (Nat.cast_nonneg H)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (Nat.cast_nonneg _)

lemma block_vanish {N X B D d e H w : ℕ} (hd : 0 < D) (hw : 2*D*B ≤ w)
    (g : ℕ → ℝ) : block N X B D d e H w g = 0 := by
  apply sum_eq_zero
  intro q hq
  obtain ⟨hq,hs,_⟩ := (mem_qWindow hd).mp hq
  have := (mem_Ico.mp hs).2.trans_le (Nat.mul_le_mul_left (2*D) (mem_Ioc.mp hq).2)
  omega

lemma sieve_rearrange (A : Finset ℕ) (W T : ℕ) (f : ℕ → ℝ)
    (hA : ∀ a ∈ A, 0 < a ∧ W ≤ a*T) (hf : ∀ w ≥ W, f w = 0) :
    ∑ w ∈ range W, sieveWeight A W w * f w =
      (∑ a ∈ A, ∑ t ∈ Ioc 0 T, f (a*t)) / mass A := by
  have he (w : ℕ) (hw : w ∈ range W) : sieveWeight A W w * f w =
      (∑ a ∈ A, if 0 < w ∧ a ∣ w then f w else 0) / mass A := by
    by_cases hz : 0 < w
    · simp [sieveWeight,hz,(mem_range.mp hw).le,← sum_filter,nsmul_eq_mul,div_mul_eq_mul_div]
    · simp [sieveWeight,hz]
  rw [sum_congr rfl he,← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha₀,hat⟩ := hA a ha
  have eq : (∑ t ∈ Ioc 0 T with a*t < W, f (a*t)) = ∑ t ∈ Ioc 0 T, f (a*t) := by
    apply sum_subset (filter_subset ..)
    exact fun t ht hn => hf _ (le_of_not_gt fun hl => hn (mem_filter.mpr ⟨ht,hl⟩))
  rw [← sum_filter,← eq]
  symm
  refine sum_nbij' (fun t => a*t) (fun w => w/a) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp ht).2,
      Nat.mul_pos ha₀ (mem_Ioc.mp (mem_filter.mp ht).1).1,dvd_mul_right ..⟩
  · intro w hw
    obtain ⟨hw,hw₀,hdiv⟩ := mem_filter.mp hw
    have he := Nat.mul_div_cancel' hdiv
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero ?_,?_⟩,he.le.trans_lt (mem_range.mp hw)⟩
    · intro h; rw [h,mul_zero] at he; omega
    · exact Nat.le_of_mul_le_mul_left (he.le.trans ((mem_range.mp hw).le.trans hat)) ha₀
  · exact fun _ _ => Nat.mul_div_cancel_left _ ha₀
  · exact fun w hw => Nat.mul_div_cancel' (mem_filter.mp hw).2.2
end
end BalogWork

namespace BalogWork
open Finset
open scoped Classical
noncomputable section

def grid (U S : Finset ℕ) := (U ×ˢ S).image (fun a => a.1*a.2)

structure GridData (N X D H L T P : ℕ) (U S : Finset ℕ) (Z C R : ℝ) : Prop where
  hX : 0 < X
  hD : 0 < D
  hH : 0 < H
  hP : 0 < P
  hU : ∀ r ∈ U, 0 < r
  inj : Set.InjOn (fun a : ℕ × ℕ => a.1*a.2) (↑(U ×ˢ S) : Set (ℕ × ℕ))
  hZ : 0 ≤ Z
  hC : 1 ≤ C
  hR : 0 ≤ R
  hf : ∀ d ∈ Ioc 0 D, ∀ t ∈ Ioc 0 T, ∀ r ∈ U,
    Family N d t r P H L (S ×ˢ Ioc 0 H) Z
  hl : ∀ a ∈ grid U S, 0 < a ∧ a*T ≤ L
  he : groupBound N X H L T (S.card*H) C Z ≤ R^2

def loss (D H T : ℕ) (U S : Finset ℕ) (R : ℝ) : ℝ :=
  (U.card * ((T:ℝ) * (H * (D*(T:ℝ)*R)))) / mass (grid U S)

variable {N X B D H L T P : ℕ} {U S : Finset ℕ} {Z C R : ℝ}

theorem GridData.bound (F : GridData N X D H L T P U S Z C R)
    (htop : ∀ a ∈ grid U S, 2*D*B ≤ a*T)
    {d e : ℕ} (hd : d ∈ Ioc 0 D) (g : ℕ → ℝ) (hg : ∀ j, |g j| ≤ C) :
    |∑ w ∈ range (2*D*B), sieveWeight (grid U S) (2*D*B) w * block N X B D d e H w g| ≤
      loss D H T U S R := by
  letI : NeZero P := ⟨F.hP.ne'⟩
  have hm : 0 ≤ mass (grid U S) := sum_nonneg fun _ _ => by positivity
  have hc := zero_le_one.trans F.hC
  have hr := F.hR
  rw [sieve_rearrange _ _ T _ (fun a ha => ⟨(F.hl _ ha).1,htop _ ha⟩)
    (fun _ hw => block_vanish F.hD hw _),abs_div,abs_of_nonneg hm]
  refine div_le_div_of_nonneg_right ?_ hm
  rw [grid,sum_image F.inj,sum_product,
    show U.card * ((T:ℝ) * (H * (D*(T:ℝ)*R))) =
      ∑ _ ∈ U, (T:ℝ) * (H * (D*(T:ℝ)*R)) by simp [nsmul_eq_mul]]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr' => ?_)
  letI : NeZero r := ⟨(F.hU _ hr').ne'⟩
  rw [sum_comm,show (T:ℝ) * (H * (D*(T:ℝ)*R)) = ∑ _ ∈ Ioc 0 T,
    (H:ℝ) * (D*(T:ℝ)*R) by simp [nsmul_eq_mul]]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  letI : NeZero t := ⟨(mem_Ioc.mp ht).1.ne'⟩
  have hlt (p : ℕ) (hp : p ∈ S) : r*p*t ≤ L :=
    (Nat.mul_le_mul_left _ (mem_Ioc.mp ht).2).trans (F.hl _ (mem_image.mpr
      ⟨(r,p),mem_product.mpr ⟨hr',hp⟩,rfl⟩)).2
  refine (block_sum (e:=e) (B:=B) F.hX (mem_Ioc.mp hd).1 F.hH (mem_Ioc.mp ht).2
    ((mem_Ioc.mp hd).2.trans (Nat.le_add_right D e)) F.hZ hc hr
      (F.hf d hd t ht r hr') hlt g hg F.he).trans ?_
  gcongr
  · exact (mem_Ioc.mp hd).2
  · exact (mem_Ioc.mp ht).2

lemma first_freq (N X B D H : ℕ) (hD : 0 < D) (f : ℕ → ℝ) :
    (∑ q ∈ Ioc X B, ∑ w ∈ packet D q, freq N H q w * f w) =
    ∑ w ∈ range (2*D*B), f w * block N X B D 1 0 H w (fun _ => 1) := by
  have hs (q : ℕ) (hq : q ∈ Ioc X B) : packet D q ⊆ range (2*D*B) :=
    fun w hw => mem_range.mpr ((mem_Ico.mp hw).2.trans_le
      (Nat.mul_le_mul_left _ (mem_Ioc.mp hq).2))
  have he (q : ℕ) (hq : q ∈ Ioc X B) :
      (∑ w ∈ packet D q, freq N H q w * f w) =
      ∑ w ∈ range (2*D*B), if q ∈ qWindow X B D 0 w then freq N H q w * f w else 0 := by
    rw [← sum_filter,show (range (2*D*B)).filter (fun w => q ∈ qWindow X B D 0 w) =
      packet D q by
        ext w
        simp only [mem_filter,mem_qWindow hD,hq,true_and,add_zero]
        exact ⟨fun h => h.2.1,fun h => ⟨hs q hq h,h,(mem_Ico.mp h).1⟩⟩]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter,show (Ioc X B).filter (fun q => q ∈ qWindow X B D 0 w) =
      qWindow X B D 0 w by
        ext q; simp only [mem_filter,mem_qWindow hD]; tauto]
  simp [block, mul_sum, mul_comm]

theorem GridData.freq_bounds (F : GridData N X D H L T P U S Z C R)
    (htop : ∀ a ∈ grid U S, 2*D*B ≤ a*T)
    (hg : ∀ j, |sieveWeight (grid U S) (2*D*B) j| ≤ C) :
    let g := sieveWeight (grid U S) (2*D*B)
    |∑ q ∈ Ioc X B, ∑ w ∈ packet D q, freq N H q w * g w| ≤ loss D H T U S R ∧
    |∑ q ∈ Ioc X B, linkSum q D g (freq N H q)| ≤ D * loss D H T U S R := by
  intro g
  constructor
  · rw [first_freq N X B D H F.hD]
    exact F.bound htop (mem_Ioc.mpr ⟨Nat.one_pos,F.hD⟩) _ (by simpa using F.hC)
  · rw [switch_links X B D F.hD g (freq N H)]
    simp_rw [mul_sum,← show ∀ (w d : ℕ), g w * block N X B D d d H w g =
      ∑ i ∈ qWindow X B D d w, g w * (freq N H i w * g (w-d*i)) from fun w d => by rw [block,mul_sum]]
    rw [sum_comm,show (D:ℝ)*loss D H T U S R =
      ∑ _ ∈ Ioc 0 D, loss D H T U S R by simp [nsmul_eq_mul]]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      F.bound (e:=d) htop hd g hg)

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical
noncomputable section

def totalOsc (N H q : ℕ) : ℝ :=
  if h : q = 0 then 0 else let _ : NeZero q := ⟨h⟩; ∑ x : ZMod q, osc N H x

def varSum (N H D q : ℕ) (g : ℕ → ℝ) : ℝ :=
  if h : q = 0 then 0 else let _ : NeZero q := ⟨h⟩; energy N q H D g

lemma totalOsc_le {N H q : ℕ} [NeZero q] :
    totalOsc N H q ≤ H^2 * (Real.sqrt (H*(q:ℝ)) + if N.Coprime q then 0 else (q:ℝ)) := by
  rw [totalOsc,dif_neg (NeZero.ne q)]
  let K := Real.sqrt (H*(q:ℝ)) + if N.Coprime q then 0 else (q:ℝ)
  have hK : 0 ≤ K := by unfold K; split <;> positivity
  have hbound (h : ℕ) (hh : h ∈ Ioc 0 H) : ‖∑ x : ZMod q, twist N h x‖ ≤ K := by
    unfold K
    split
    · rename_i hc
      rw [add_zero]
      exact Real.le_sqrt_of_sq_le ((twist_bound hc (mem_Ioc.mp hh).1).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp hh).2) (by positivity)))
    · refine (norm_sum_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
      rw [show (q:ℝ) = ∑ _x : ZMod q, (1:ℝ) by simp [ZMod.card]]
      refine sum_le_sum fun x _ => ?_
      unfold twist; split <;> simp [RML.ExpSum.Weil.norm_stdAddChar_eq_one]
  unfold osc
  rw [sum_comm,show (H:ℝ)^2 * K = ∑ _ ∈ Ioc 0 H, (H:ℝ)*K by
    simp [nsmul_eq_mul,sq,mul_assoc]]
  refine sum_le_sum fun h hh => ?_
  rw [← mul_sum,← Complex.re_sum]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (hbound h hh))) (by
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_Ioc.mp hh).2)) |>.trans
        (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hK)

lemma totalOsc_bound (N X B H : ℕ) {E : ℝ}
    (hE : (((Ioc X B).filter fun q => ¬ N.Coprime q).card:ℝ) ≤ E) :
    ∑ q ∈ Ioc X B, totalOsc N H q ≤ H^2 * (B * Real.sqrt (H*(B:ℝ)) + E * B) := by
  calc
    _ ≤ ∑ q ∈ Ioc X B, (H:ℝ)^2 * (Real.sqrt (H*(B:ℝ)) +
        if ¬ N.Coprime q then (B:ℝ) else 0) := by
      refine sum_le_sum fun q hq => ?_
      have hle := (mem_Ioc.mp hq).2
      letI : NeZero q := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1).ne'⟩
      refine totalOsc_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _))
      · gcongr
      · split_ifs <;> first | exact le_rfl | exact Nat.cast_le.mpr hle | contradiction | positivity
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _))) (sq_nonneg _)

/- 将频率估计合成为同余类计数的方差界。 -/
def varianceBound (D B H : ℕ) (C M E F : ℝ) :=
  B*(D*(B:ℝ))*(4*H*C^2) + H*2*(2*D*B*(C*(D*M))) +
    (2*C+8*D)*F + 2*D^2*(H^2*(B * Real.sqrt (H*(B:ℝ)) + E * B))

lemma energy_upper {N D q H : ℕ} [NeZero q] (g : ℕ → ℝ) {C : ℝ}
    (hc : 1 ≤ C) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ C) :
    varSum N H D q g ≤ (D*(q:ℝ))*(4*H*C^2) +
      H*2*linkSum q D (center g) (fun _ => 1) +
      4*linkSum q D g (freq N H q) +
      (2*C-4*D)*(∑ w ∈ packet D q, freq N H q w * g w) +
      2*D^2*totalOsc N H q := by
  have hdiag (w : ℕ) :
      (H:ℝ)*center g w ^ 2 + 2*(osc N H (w:ZMod q) * g w ^ 2) ≤
        4*H*C^2 + 2*C*(osc N H (w:ZMod q)*g w) := by
    have h₁ : g w ^ 2 ≤ C*g w := by nlinarith [(hg w).1,(hg w).2]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (test_nonneg N H (w:ZMod q))
    have h₃ : center g w ^ 2 + C*g w - g w^2 ≤ 4*C^2 := by
      unfold center; nlinarith [(hg w).1,(hg w).2]
    unfold test at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) H)]
  have hs := sum_le_sum (s:=packet D q) (fun w _ => hdiag w)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hs
  have hcard : (packet D q).card = D*q := by
    rw [packet,Nat.card_Ico,show 2*D*q=D*q+D*q by ring];omega
  rw [hcard,Nat.cast_mul] at hs
  rw [varSum,dif_neg (NeZero.ne q),energy_formula,totalOsc,dif_neg (NeZero.ne q)]
  simp only [linkSum,pairTerm,freq_eq]
  linarith only [hs]

theorem variance_bound {N X B D H : ℕ} {C M E F : ℝ} (g : ℕ → ℝ)
    (hc : 1 ≤ C) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ C)
    (hE : (((Ioc X B).filter fun q => ¬ N.Coprime q).card:ℝ) ≤ E)
    (hM : |∑ q ∈ Ioc X B, linkSum q D (center g) (fun _ => 1)| ≤
      (2*D*(B:ℝ)) * (C * (D*M)))
    (hF : |∑ q ∈ Ioc X B, ∑ w ∈ packet D q, freq N H q w * g w| ≤ F ∧
      |∑ q ∈ Ioc X B, linkSum q D g (freq N H q)| ≤ D * F) :
    ∑ q ∈ Ioc X B, varSum N H D q g ≤ varianceBound D B H C M E F := by
  have h₀ (q : ℕ) (hq : q ∈ Ioc X B) :
      varSum N H D q g ≤ (D*(B:ℝ))*(4*H*C^2) +
      H*2*linkSum q D (center g) (fun _ => 1) +
      4*linkSum q D g (freq N H q) +
      (2*C-4*D)*(∑ w ∈ packet D q, freq N H q w * g w) +
      2*D^2*totalOsc N H q := by
    letI : NeZero q := ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1).ne'⟩
    refine (energy_upper g hc hg).trans ?_
    have := (mem_Ioc.mp hq).2
    gcongr
  refine (sum_le_sum h₀).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le B X) : ((B-X:ℕ):ℝ) ≤ B)
    (show 0 ≤ (D*(B:ℝ))*(4*H*C^2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hM).2 (show 0 ≤ (H:ℝ)*2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (totalOsc_bound N X B H hE)
    (show 0 ≤ 2*(D:ℝ)^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hF.1).2 (show 0 ≤ C by linarith)
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp hF.1).1 (Nat.cast_nonneg (α:=ℝ) D)
  unfold varianceBound
  linarith only [h₁,h₂,h₃,h₄,h₅,(abs_le.mp hF.2).2]

end
end BalogWork
namespace BalogWork
open Finset
open scoped Classical
noncomputable section

def baseCount (D N q u : ℕ) (g : ℕ → ℝ) :=
  ∑ w ∈ (packet D q).filter (fun w => u*w ≡ N [MOD q]), g w

def cost (D N q u : ℕ) (g : ℕ → ℝ) :=
  if N.Coprime q ∧ u.Coprime q then |baseCount D N q u g - D| else (D:ℝ)

lemma cost_nonneg (D N q u : ℕ) (g : ℕ → ℝ) : 0 ≤ cost D N q u g := by
  unfold cost; split <;> positivity

lemma baseCount_eq {D N q u : ℕ} [NeZero q] (g : ℕ → ℝ) (hu : u.Coprime q) :
    baseCount D N q u g = classSum D g ((u:ZMod q)⁻¹ * (N:ZMod q)) := by
  unfold baseCount classSum
  refine sum_congr (filter_congr fun w hw => ?_) (fun _ _ => rfl)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  exact ⟨fun h => by rw [← h,← mul_assoc,
      ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hu),one_mul],
    fun h => by rw [h,← mul_assoc,ZMod.coe_mul_inv_eq_one _ hu,one_mul]⟩

lemma detect_cost {D N H q : ℕ} (hq : 0 < q) (A : Finset ℕ) (g : ℕ → ℝ)
    (ha : ∀ u ∈ A, u < q ∧ 16*H*u ≤ q) :
    ((H:ℝ)/2)^2 * (∑ u ∈ A, cost D N q u g ^ 2) ≤ varSum N H D q g +
      ((H:ℝ)/2)^2 * ((D:ℝ)^2 * ((if N.Coprime q then 0 else (A.card:ℝ)) +
          ((A.filter fun u => ¬u.Coprime q).card:ℝ))) := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [varSum,dif_neg hq.ne']
  by_cases hn : N.Coprime q
  · let V := A.filter (fun u => u.Coprime q)
    have he : ∑ u ∈ A, cost D N q u g ^ 2 =
        (∑ u ∈ V, (classSum D g ((↑u:ZMod q)⁻¹ * (N:ZMod q)) - D)^2) +
        (D:ℝ)^2 * ((A.filter fun u => ¬u.Coprime q).card:ℝ) := by
      rw [← sum_filter_add_sum_filter_not A (fun u => u.Coprime q)]
      congr 1
      · refine sum_congr rfl fun u hu => ?_
        have hc := (mem_filter.mp hu).2
        rw [cost,if_pos ⟨hn,hc⟩,baseCount_eq g hc,sq_abs]
      · rw [sum_congr rfl (g:=fun _ => (D:ℝ)^2) (fun u hu => by
          rw [cost,if_neg (fun e => (mem_filter.mp hu).2 e.2)]),sum_const,nsmul_eq_mul,mul_comm]
    rw [he,mul_add,if_pos hn,zero_add]
    exact add_le_add (detect hn V g (fun u hu => by
      obtain ⟨h,c⟩ := mem_filter.mp hu
      exact ⟨(ha u h).1,c,(ha u h).2⟩)) le_rfl
  · have h : 0 ≤ energy N q H D g := sum_nonneg fun x _ =>
      mul_nonneg (test_nonneg _ _ _) (sq_nonneg _)
    simp only [cost,hn,false_and,if_false,sum_const,nsmul_eq_mul]
    rw [mul_comm (A.card:ℝ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)).trans (le_add_of_nonneg_left h)

def varianceCost (H D B : ℕ) (A : Finset ℕ) (E K V : ℝ) :=
  ((B:ℝ)*A.card)*(V+((H:ℝ)/2)^2*((D:ℝ)^2*(E*A.card+A.card*(2*B/K))))

lemma cost_square {D N H X B : ℕ} (A : Finset ℕ) (g : ℕ → ℝ)
    {E K V : ℝ} (hK : 0 < K)
    (ha : ∀ u ∈ A, u ≤ X ∧ 16*H*u ≤ X ∧
      ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ K ≤ p ∧ K ≤ s ∧ u=p*s)
    (hE : (((Ioc X B).filter fun q => ¬ N.Coprime q).card:ℝ) ≤ E)
    (hv : ∑ q ∈ Ioc X B, varSum N H D q g ≤ V) :
    ((H:ℝ)/2)^2 * (∑ q ∈ Ioc X B, ∑ u ∈ A, cost D N q u g)^2 ≤ varianceCost H D B A E K V := by
  let Q := Ioc X B
  have h1 : ∑ q ∈ Q, (if N.Coprime q then (0:ℝ) else A.card) ≤ E * A.card := by
    simp_rw [← ite_not (N.Coprime _) (A.card:ℝ) 0]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _)
  have h2 : ∑ q ∈ Q, ((A.filter fun u => ¬u.Coprime q).card:ℝ) ≤ A.card * (2*B/K) := by
    simp_rw [show ∀ q, ((A.filter fun u => ¬u.Coprime q).card:ℝ) =
      ∑ u ∈ A, if ¬q.Coprime u then (1:ℝ) else 0 from fun q => by
        simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        congr 2; ext u; simp [Nat.coprime_comm]]
    rw [sum_comm,show (A.card:ℝ)*(2*B/K) = ∑ _ ∈ A, 2*B/K by simp [nsmul_eq_mul]]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨p,s,hp,hs,h₁,h₂,rfl⟩ := (ha u hu).2.2
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (Ioc_subset_Ioc (Nat.zero_le X) le_rfl)))) (count_nonunits B hp hs hK h₁ h₂)
  have he := sum_le_sum (s:=Q) fun q hq =>
    detect_cost (D:=D) (N:=N) (H:=H) ((Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1)
      A g (fun u hu => ⟨(ha u hu).1.trans_lt (mem_Ioc.mp hq).1,
        (ha u hu).2.1.trans (mem_Ioc.mp hq).1.le⟩)
  simp only [sum_add_distrib,← mul_sum] at he
  have h3 := he.trans (add_le_add hv (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _)) (sq_nonneg _)))
  have h4 := sq_sum_le_card_mul_sum_sq (s:=Q ×ˢ A) (f:=fun p => cost D N p.1 p.2 g)
  rw [sum_product,sum_product,card_product,Nat.cast_mul] at h4
  have hcard : (Q.card:ℝ) ≤ B := Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)) h3
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (by positivity)

end
end BalogWork
namespace BalogWork
open Finset Green59
open scoped Classical
noncomputable section

def hit (N q u w : ℕ) : Prop := u*w ≡ N [MOD q] ∧ N.Coprime q ∧ u.Coprime q
def middle (D E q w : ℕ) : Prop := (D+E)*q ≤ w ∧ w + E*q < 2*D*q
def tally (D E N q u : ℕ) (g : ℕ → ℝ) :=
  ∑ w ∈ (packet D q).filter (fun w => hit N q u w ∧ middle D E q w), g w

lemma tally_eq {D E N q u : ℕ} [NeZero q] (g : ℕ → ℝ) (hn : N.Coprime q)
    (hu : u.Coprime q) :
    tally D E N q u g =
      ∑ j ∈ range D, let w := (D+j)*q+((u:ZMod q)⁻¹ * (N:ZMod q)).val
                     if middle D E q w then g w else 0 := by
  have he := baseCount_eq (D:=D) (N:=N) (fun w => if middle D E q w then g w else 0) hu
  rw [packet_param] at he
  refine Eq.trans ?_ he
  rw [tally,baseCount,← sum_filter,filter_filter]
  refine sum_congr (filter_congr fun w _ => ?_) fun _ _ => rfl
  exact and_congr (and_iff_left ⟨hn,hu⟩) Iff.rfl

lemma tally_est {D E N q u : ℕ} (hq : 0 < q) {g : ℕ → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ C) :
    D - 2*E*C - cost D N q u g ≤ tally D E N q u g ∧
      tally D 0 N q u g ≤ D + cost D N q u g := by
  letI : NeZero q := ⟨hq.ne'⟩
  have he0 : tally D 0 N q u g = ∑ w ∈ (packet D q).filter (hit N q u), g w := by
    unfold tally
    exact sum_congr (filter_congr fun w hw => and_iff_left (by
      simpa [middle] using mem_Ico.mp hw)) (fun _ _ => rfl)
  rw [he0]
  by_cases hs : N.Coprime q ∧ u.Coprime q
  · have he : (packet D q).filter (hit N q u) =
        (packet D q).filter (fun w => u*w ≡ N [MOD q]) := filter_congr fun w _ => and_iff_left hs
    rw [he,cost,if_pos hs]
    have hh := abs_le.mp (le_refl |baseCount D N q u g - D|)
    refine ⟨?_,by change baseCount D N q u g ≤ _;linarith only [hh]⟩
    have hd : baseCount D N q u g - tally D E N q u g ≤ 2*E*C := by
      rw [tally_eq g hs.1 hs.2,baseCount_eq g hs.2,packet_param,← sum_sub_distrib]
      let Z := (range E) ∪ Ico (D-E) D
      have hcard : Z.card ≤ 2*E :=
        (card_union_le ..).trans (by rw [card_range,Nat.card_Ico]; omega)
      let x := ((u:ZMod q)⁻¹ * (N:ZMod q))
      have h0 (j : ℕ) (hj : j ∈ range D) :
          g ((D+j)*q+x.val) - (if middle D E q ((D+j)*q+x.val)
            then g ((D+j)*q+x.val) else 0) ≤ if j ∈ Z then C else 0 := by
        by_cases h : j ∈ Z
        · rw [if_pos h]; split
          · simpa using hc
          · rw [sub_zero]; exact (hg _).2
        · simp only [Z,mem_union,mem_range,mem_Ico,not_or] at h
          have h' := mem_range.mp hj
          have h₁ := Nat.mul_le_mul_right q (show D+E ≤ D+j by omega)
          have h₂ := Nat.mul_le_mul_right q (show D+j+E+1 ≤ 2*D by omega)
          rw [Nat.add_mul,one_mul,Nat.add_mul (D+j)] at h₂
          have hm : middle D E q ((D+j)*q+x.val) :=
            ⟨by omega,by have := x.val_lt; omega⟩
          rw [if_pos hm,sub_self]
          split <;> first | exact le_rfl | assumption
      refine (sum_le_sum h0).trans ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hc
      exact_mod_cast (card_le_card (show (range D).filter (· ∈ Z) ⊆ Z from
        fun j h => (mem_filter.mp h).2)).trans hcard
    linarith only [hh,hd]
  · rw [cost,if_neg hs]
    have he : (packet D q).filter (hit N q u) = ∅ :=
      eq_empty_of_forall_notMem fun w hw => hs (mem_filter.mp hw).2.2
    rw [he,sum_empty]
    exact ⟨le_trans (by linarith [show 0 ≤ 2*E*C by positivity] : (D:ℝ)-2*E*C-D ≤ 0)
      (sum_nonneg fun _ _ => (hg _).1),by positivity⟩

lemma reciprocal_hit {N l m n u w : ℕ} (he : l*m*n+u*w=N)
    (hc : N.Coprime (u*w)) : hit N (l*n) u w := by
  have eq : N = u*w + l*n*m := by rw [← he];ring
  have hn : N.Coprime (l*n) := by
    rw [eq,Nat.coprime_add_mul_left_left]
    rw [eq,add_comm (u*w),Nat.coprime_add_self_left] at hc
    exact (hc.symm.of_dvd_right (dvd_mul_right _ _))
  have hu : u.Coprime (l*n) := by
    rw [eq,Nat.coprime_add_mul_left_left] at hn
    exact hn.of_dvd_left (dvd_mul_right ..)
  refine ⟨?_,hn,hu⟩
  change u*w % (l*n) = N % (l*n)
  rw [eq,Nat.add_mul_mod_self_left]

def meets (D E N l u w m : ℕ) : Prop :=
  w ∈ packet D (l*m) ∧ hit N (l*m) u w ∧ middle D E (l*m) w

lemma tally_exchange {D E N l u W : ℕ} {g : ℕ → ℝ}
    (S : Finset ℕ) (hg : ∀ w, 0 ≤ g w) (hb : ∀ m ∈ S, 2*D*(l*m) ≤ W) :
    (∑ m ∈ S, tally D E N (l*m) u g) =
      ∑ w ∈ range W, ((S.filter (meets D E N l u w)).card:ℝ)*g w := by
  have he (m : ℕ) (hm : m ∈ S) : tally D E N (l*m) u g =
      ∑ w ∈ range W, if meets D E N l u w m then g w else 0 := by
    rw [← sum_filter]
    unfold tally
    refine sum_congr ?_ fun _ _ => rfl
    apply Finset.ext; intro w
    rw [mem_filter,mem_filter,mem_range]
    unfold meets
    exact ⟨fun h => ⟨(mem_Ico.mp h.1).2.trans_le (hb _ hm),h⟩,And.right⟩
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]

end
end BalogWork

namespace BalogWork
open Finset Green59
open scoped Classical
noncomputable section

/- 若分拆不存在，交换两个因子会把光滑数的贡献送入非光滑数一侧。 -/
def splitAt (N : ℕ) (Y : ℝ) := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b=N ∧
  IsSmooth Y a ∧ IsSmooth Y b

lemma smooth_mul {Y : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : IsSmooth Y a) (k : IsSmooth Y b) : IsSmooth Y (a*b) := by
  intro p hp
  rw [Nat.primeFactors_mul ha.ne' hb.ne',mem_union] at hp
  exact hp.elim (h p) (k p)

lemma smooth_coprime {N m : ℕ} {Y : ℝ} (hn : Y < (N.minFac:ℝ)) (hm : 0 < m)
    (h : IsSmooth Y m) : N.Coprime m := by
  refine Nat.coprime_of_dvd fun p hp hpn hpm => ?_
  have he : (N.minFac:ℝ) ≤ p := by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpn
  exact (hn.trans_le he).not_ge (h p (hp.mem_primeFactors hpm hm.ne'))

def geometry (N D E l u : ℕ) (I G : Finset ℕ) : Prop :=
  ∀ m ∈ G, ∀ w ∈ packet D (l*m), middle D E (l*m) w →
    u*w ≤ N ∧ ∀ n, l*m*n + u*w = N → n ∈ I ∧ w ∈ packet D (l*n)

theorem compare_tallies {Y : ℝ} {N D E l u : ℕ} {I G : Finset ℕ} {g : ℕ → ℝ}
    (hn : Y < (N.minFac:ℝ)) (hnos : ¬ splitAt N Y)
    (hl : 0 < l) (sl : IsSmooth Y l) (hu : 0 < u) (su : IsSmooth Y u)
    (hi : ∀ n ∈ I, 0 < n) (hG : ∀ m ∈ G, m ∈ I ∧ IsSmooth Y m)
    (hg : ∀ w, 0 ≤ g w) (sg : ∀ w, 0 < g w → 0 < w ∧ IsSmooth Y w)
    (hgeo : geometry N D E l u I G) :
    (∑ m ∈ G, tally D E N (l*m) u g) ≤
    (∑ n ∈ I.filter (fun n => ¬IsSmooth Y n), tally D 0 N (l*n) u g) := by
  let B := I.filter (fun n => ¬IsSmooth Y n)
  let W := I.sup fun m => 2*D*(l*m)
  have hb (m : ℕ) (hm : m ∈ I) : 2*D*(l*m) ≤ W := le_sup (f:=fun m => 2*D*(l*m)) hm
  rw [tally_exchange (W:=W) G hg (fun m hm => hb _ (hG m hm).1),
      tally_exchange (W:=W) B hg (fun n hn => hb _ (mem_filter.mp hn).1)]
  refine sum_le_sum fun w hw => ?_
  by_cases h : 0 < g w
  · obtain ⟨hw₀,sw⟩ := sg w h
    have hpos := Nat.mul_pos hu hw₀
    have ss := smooth_mul hu hw₀ su sw
    let f := fun m => (N-u*w)/(l*m)
    let S := G.filter (meets D E N l u w)
    have hh (m : ℕ) (hm : m ∈ S) : l*m*f m + u*w = N ∧
        f m ∈ B.filter (meets D 0 N l u w) := by
      obtain ⟨hm,hp,hq,he⟩ := mem_filter.mp hm
      obtain ⟨hle,hpos'⟩ := hgeo m hm w hp he
      have hd := (Nat.modEq_iff_dvd' hle).mp hq.1
      have eq : l*m*f m + u*w = N := by
        dsimp [f]; rw [Nat.mul_div_cancel' hd,Nat.sub_add_cancel hle]
      obtain ⟨hi',hw'⟩ := hpos' _ eq
      have hbad : ¬ IsSmooth Y (f m) := by
        intro sm
        have hm₀ := hi m (hG m hm).1
        exact hnos ⟨l*m*f m,u*w,Nat.mul_pos (Nat.mul_pos hl hm₀) (hi _ hi'),hpos,eq,
          smooth_mul (Nat.mul_pos hl hm₀) (hi _ hi')
            (smooth_mul hl hm₀ sl (hG m hm).2) sm,ss⟩
      exact ⟨eq,mem_filter.mpr ⟨mem_filter.mpr ⟨hi',hbad⟩,hw',
        reciprocal_hit eq (smooth_coprime hn hpos ss),by simpa [middle] using mem_Ico.mp hw'⟩⟩
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card_of_injOn f (fun m hm => (hh m hm).2) ?_)) h.le
    intro m hm n hn' he
    have h₁ := (hh m hm).1
    have h₂ := (hh n hn').1
    have hf := hi _ (mem_filter.mp (mem_filter.mp (hh n hn').2).1).1
    rw [he] at h₁
    exact Nat.eq_of_mul_eq_mul_left hl (Nat.eq_of_mul_eq_mul_right hf (by omega))
  · rw [le_antisymm (le_of_not_gt h) (hg w),mul_zero,mul_zero]

end
end BalogWork

namespace BalogWork
open Finset Green59
open scoped Classical
noncomputable section

theorem sum_cost_moduli {X B : ℕ} (J I : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ q, 0 ≤ f q) (hq : ∀ l ∈ J, ∀ m ∈ I, l*m ∈ Ioc X B)
    {T : ℝ} (ht : ∀ q ∈ Ioc X B, (q.divisors.card:ℝ) ≤ T) :
    ∑ l ∈ J, ∑ m ∈ I, f (l*m) ≤ T * ∑ q ∈ Ioc X B, f q := by
  let g := fun q => if q ∈ Ioc X B then f q else 0
  have h := group_moduli J I B g (fun q => by dsimp [g]; split;exact hf _;exact le_rfl)
    (fun l hl m hm => ⟨(Nat.zero_le X).trans_lt (mem_Ioc.mp (hq l hl m hm)).1,
      (mem_Ioc.mp (hq l hl m hm)).2⟩)
  refine (le_of_eq (sum_congr rfl fun l hl => sum_congr rfl fun m hm =>
    (if_pos (hq l hl m hm)).symm)).trans (h.trans ?_)
  simp only [g,mul_ite,mul_zero]
  rw [← sum_filter,show (Ioc 0 B).filter (fun q => q ∈ Ioc X B) = Ioc X B by
    ext q;simp;omega,mul_sum]
  exact sum_le_sum fun q h => mul_le_mul_of_nonneg_right (ht q h) (hf _)

theorem match_result {N D E X B : ℕ} {Y C T δ : ℝ} {A I J G : Finset ℕ} {g : ℕ → ℝ}
    (hn : Y < (N.minFac:ℝ)) (hD : 0 < D)
    (hI : ∀ n ∈ I, 0 < n) (hJ : ∀ l ∈ J, 0 < l ∧ IsSmooth Y l)
    (hA : ∀ u ∈ A, 0 < u ∧ IsSmooth Y u)
    (hG : ∀ m ∈ G, m ∈ I ∧ IsSmooth Y m)
    (hg : ∀ w, 0 ≤ g w ∧ g w ≤ C) (hc : 0 ≤ C)
    (sg : ∀ w, 0 < g w → 0 < w ∧ IsSmooth Y w)
    (hq : ∀ l ∈ J, ∀ m ∈ I, l*m ∈ Ioc X B)
    (hgeo : ∀ l ∈ J, ∀ u ∈ A, geometry N D E l u I G)
    (ht : ∀ q ∈ Ioc X B, (q.divisors.card:ℝ) ≤ T)
    (hgap : ((I.filter (fun n => ¬IsSmooth Y n)).card:ℝ) + 2*δ*I.card ≤ G.card)
    (hcut : 2*E*C ≤ δ*D)
    (he : 2*T*(∑ q ∈ Ioc X B, ∑ u ∈ A, cost D N q u g) <
      J.card*(A.card*(δ*I.card*D))) :
    splitAt N Y := by
  by_contra hno
  let S := I.filter (fun n => ¬IsSmooth Y n)
  let f := fun l m u => cost D N (l*m) u g
  have hsub : G ⊆ I := fun m h => (hG m h).1
  have hle (l : ℕ) (hl : l ∈ J) (u : ℕ) (hu : u ∈ A) :
      δ*I.card*D ≤ 2 * ∑ m ∈ I, f l m u := by
    have h := compare_tallies hn hno (hJ l hl).1 (hJ l hl).2 (hA u hu).1 (hA u hu).2
      hI hG (fun w => (hg w).1) sg (hgeo _ hl _ hu)
    have hq' (m : ℕ) (hm : m ∈ I) := Nat.mul_pos (hJ l hl).1 (hI m hm)
    have h₁ : (∑ m ∈ G, ((D:ℝ)-2*E*C - f l m u)) ≤
        ∑ m ∈ S, ((D:ℝ)+f l m u) :=
      (sum_le_sum fun m hm => (tally_est (D:=D) (E:=E) (N:=N) (u:=u)
        (hq' m (hsub hm)) hc hg).1).trans (h.trans
        (sum_le_sum fun m hm => (tally_est (D:=D) (E:=E) (N:=N) (u:=u)
        (hq' m (mem_filter.mp hm).1) hc hg).2))
    rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₁
    have h₂ (V : Finset ℕ) (hV : V ⊆ I) : ∑ m ∈ V, f l m u ≤ ∑ m ∈ I, f l m u :=
      sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => cost_nonneg ..)
    have h₃ := mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) hcut (by positivity)
      (Nat.cast_nonneg _)
    change (S.card:ℝ) + 2*δ*I.card ≤ G.card at hgap
    linarith only [h₁,h₂ G hsub,h₂ S (filter_subset ..),h₃,
      mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg (α:=ℝ) D)]
  have h := sum_le_sum (s:=J) (fun l hl => sum_le_sum (s:=A) (fun u hu => hle l hl u hu))
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at h
  have heq (l : ℕ) : (∑ u ∈ A, ∑ m ∈ I, f l m u) = ∑ m ∈ I, ∑ u ∈ A, f l m u := sum_comm
  simp_rw [heq] at h
  have hb := sum_cost_moduli J I (fun q => ∑ u ∈ A, cost D N q u g)
    (fun _ => sum_nonneg fun _ _ => cost_nonneg ..) hq ht
  apply he.not_ge
  rw [mul_assoc 2 T]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

end
end BalogWork
namespace BalogWork
open Finset Green59
open scoped Classical
noncomputable section

lemma choose_piece {a b h : ℕ} (P : ℕ → Prop) [DecidablePred P] (hh : 0 < h) {δ : ℝ}
    (hd : 0 < δ) (hsize : (h:ℝ) < δ * (Ioc a b).card)
    (hb : ((Ioc a b |>.filter P).card:ℝ) ≤ (1/2-4*δ)*(Ioc a b).card) :
    ∃ i : ℕ, a ≤ i ∧ i+h ≤ b ∧ (((Ioc i (i+h)).filter P).card:ℝ) ≤ (1/2-2*δ)*h := by
  by_contra! hn
  have hs (k i : ℕ) (hi : a ≤ i) (hk : b-i ≤ k) :
      (1/2-2*δ)*((Ioc i b).card:ℝ) ≤ ((Ioc i b |>.filter P).card:ℝ)+h := by
    induction k generalizing i with
    | zero =>
      rw [Ioc_eq_empty_of_le (show b ≤ i by omega)]
      simp
    | succ k ih =>
      by_cases he : i+h ≤ b
      · have hrec := ih (i+h) (by omega) (by omega)
        have hu := Ioc_union_Ioc_eq_Ioc (show i ≤ i+h by omega) he
        have hdis : Disjoint (Ioc i (i+h)) (Ioc (i+h) b) := by
          rw [disjoint_left]; intro x hx hy
          have := (mem_Ioc.mp hx).2.not_gt (mem_Ioc.mp hy).1
          contradiction
        have hc : (Ioc i b).card = h + (Ioc (i+h) b).card := by
          rw [Nat.card_Ioc,Nat.card_Ioc]; omega
        rw [hc,← hu,filter_union,card_union_of_disjoint (disjoint_filter_filter hdis),
          Nat.cast_add,Nat.cast_add]
        linarith only [hrec,hn i hi he]
      · have hle : ((Ioc i b).card:ℝ) ≤ h := by
          rw [Nat.card_Ioc];exact_mod_cast (show b-i ≤ h by omega)
        exact le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
          (hle.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  linarith [hs b a le_rfl (Nat.sub_le _ _), show 0 < (h:ℝ) by positivity]

lemma good_interior {a h z : ℕ} {P : ℕ → Prop} {δ : ℝ}
    (hz : (z:ℝ) ≤ δ*h)
    (hb : (((Ioc a (a+h)).filter fun n => ¬P n).card:ℝ) ≤ (1/2-2*δ)*h) :
    let I := Ioc a (a+h)
    let G := I.filter fun m => P m ∧ a+z < m ∧ m ≤ a+h-z
    ((I.filter (fun n => ¬P n)).card:ℝ) + 2*δ*I.card ≤ G.card := by
  intro I G
  let L := Ioc a (a+z)
  let R := Ioc (a+h-z) (a+h)
  have hsub : I.filter P ⊆ G ∪ L ∪ R := by
    intro m hm
    simp only [mem_filter,mem_Ioc,I] at hm
    simp only [G,I,L,R,mem_union,mem_filter,mem_Ioc,hm.2,true_and]
    omega
  have he := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have hl : L.card ≤ z := by rw [Nat.card_Ioc]; omega
  have hr : R.card ≤ z := by rw [Nat.card_Ioc]; omega
  have hi : I.card = h := by rw [Nat.card_Ioc]; omega
  have hb' : (h:ℝ) ≤ (G.card:ℝ)+z+z+((I.filter (fun n => ¬P n)).card:ℝ) := by
    have hs := card_filter_add_card_filter_not (s:=I) P
    exact_mod_cast (show h ≤ G.card+z+z+(I.filter (fun n => ¬P n)).card by omega)
  change ((I.filter (fun n => ¬P n)).card:ℝ) ≤ _ at hb
  rw [hi]
  linarith

lemma packet_transfer {a h m n D E w l : ℕ} (hm : m ∈ Ioc a (a+h))
    (hn : n ∈ Ioc a (a+h)) (hcut : 2*D*h ≤ E*a)
    (hw : middle D E (l*m) w) : w ∈ packet D (l*n) := by
  obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have h₁ : D*n ≤ (D+E)*m := by
    nlinarith only [Nat.mul_le_mul_left D (show n ≤ m+h by omega),hcut,
      Nat.mul_le_mul_left E hm₁.le,Nat.zero_le (D*h)]
  have h₂ : 2*D*m ≤ 2*D*n+E*m := by
    nlinarith only [Nat.mul_le_mul_left (2*D) (show m ≤ n+h by omega),hcut,
      Nat.mul_le_mul_left E hm₁.le]
  have he₁ : D*(l*n) ≤ (D+E)*(l*m) := by nlinarith only [Nat.mul_le_mul_left l h₁]
  have he₂ : 2*D*(l*m) ≤ 2*D*(l*n)+E*(l*m) := by nlinarith only [Nat.mul_le_mul_left l h₂]
  exact mem_Ico.mpr ⟨he₁.trans hw.1,by have := hw.2; omega⟩

theorem geometry_of_bounds {N D E a h z l u : ℕ} (G : Finset ℕ)
    (hG : ∀ m ∈ G, m ∈ Ioc a (a+h) ∧ a+z < m ∧ m ≤ a+h-z)
    (hl : 0 < l) (hu : 0 < u) (hcut : 2*D*h ≤ E*a)
    (hsmall : 2*D*u*(a+h) ≤ z*a)
    (hlo : l*(a+h)*a ≤ N) (hhi : N ≤ l*(a+z)*(a+h)) :
    geometry N D E l u (Ioc a (a+h)) G := by
  intro m hm w hw hmid
  obtain ⟨hm₀,hm₁,hm₂⟩ := hG _ hm
  have hlow : l*m*a+u*w < N := by
    have hw' := Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hw).2 hu
    have hws : u*w < l*z*a := by
      have h₂ := Nat.mul_le_mul_left (2*D*u) (mem_Ioc.mp hm₀).2
      nlinarith only [hw',Nat.mul_le_mul_left l (h₂.trans hsmall)]
    have hle : m+z ≤ a+h := by omega
    have := Nat.mul_le_mul_right a (Nat.mul_le_mul_left l hle)
    nlinarith only [this,hws,hlo]
  refine ⟨by omega,fun n he => ?_⟩
  have hp := Nat.mul_pos hl ((Nat.zero_le _).trans_lt hm₁)
  have hn : n ∈ Ioc a (a+h) := by
    refine mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left (show l*m*a < l*m*n by omega),
      Nat.le_of_mul_le_mul_left ?_ hp⟩
    have he' := Nat.mul_le_mul_right (a+h) (Nat.mul_le_mul_left l hm₁.le)
    omega
  exact ⟨hn,packet_transfer hm₀ hn hcut hmid⟩

lemma param_l {a h z j L R N l : ℕ} (ha : 0 < a) (hL : (L+j)*(a+h)*a ≤ N)
    (hR : N ≤ R*((a+h)*a)) (hsmall : (j+1)*a ≤ L*z)
    (hl : l ∈ Ioc (N/((a+h)*a)-j) (N/((a+h)*a))) :
    L ≤ l ∧ l ≤ R ∧ l*(a+h)*a ≤ N ∧ N ≤ l*(a+z)*(a+h) := by
  have hp := Nat.mul_pos (show 0 < a+h by omega) ha
  obtain ⟨hl₁,hl₂⟩ := mem_Ioc.mp hl
  have hL' := (Nat.le_div_iff_mul_le hp).mpr (show (L+j)*((a+h)*a) ≤ N by
    rw [← mul_assoc];exact hL)
  have hLl : L ≤ l := by omega
  have hn := (Nat.le_div_iff_mul_le hp).mp hl₂
  refine ⟨hLl,Nat.le_of_mul_le_mul_right (hn.trans hR) hp,by rw [mul_assoc];exact hn,?_⟩
  have hz := hsmall.trans (Nat.mul_le_mul_right z hLl)
  have hh : N ≤ (l+j+1)*((a+h)*a) := by
    have hb := Nat.lt_div_mul_add (a:=N) hp
    refine hb.le.trans ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : (l+j+1)*a ≤ l*(a+z) := by nlinarith only [hz]
  nlinarith only [hh,Nat.mul_le_mul_right (a+h) h']

end
end BalogWork
namespace BalogWork
open Finset Green59
open scoped Classical
noncomputable section

structure Boxes (N M M' h z j L R D E X B : ℕ) (A : Finset ℕ) (Y δ : ℝ) : Prop where
  pos : 0 < M ∧ 0 < h ∧ 0 < j ∧ 0 < L
  short : (h:ℝ) < δ * (Ioc M M').card
  trim : (z:ℝ) ≤ δ*h
  low : (L+j)*M'*M' ≤ N
  high : N ≤ R*(M*M)
  move : (j+1)*M' ≤ L*z
  mul : (R:ℝ) ≤ Y
  min : X < L*M
  max : R*M' ≤ B
  cut : 2*D*h ≤ E*M
  small : ∀ u ∈ A, 2*D*u*M' ≤ z*M

set_option maxHeartbeats 1500000 in
theorem box_result {N M M' h z j L R D E X B : ℕ} {A : Finset ℕ}
    {Y δ C T : ℝ} {g : ℕ → ℝ}
    (hn : Y < (N.minFac:ℝ)) (hD : 0 < D) (hd : 0 < δ)
    (hb : (((Ioc M M').filter fun n => ¬IsSmooth Y n).card:ℝ) ≤ (1/2-4*δ)*(Ioc M M').card)
    (F : Boxes N M M' h z j L R D E X B A Y δ)
    (hA : ∀ u ∈ A, 0 < u ∧ IsSmooth Y u)
    (hg : ∀ w, 0 ≤ g w ∧ g w ≤ C) (hc : 0 ≤ C)
    (sg : ∀ w, 0 < g w → 0 < w ∧ IsSmooth Y w)
    (ht : ∀ q ∈ Ioc X B, (q.divisors.card : ℝ) ≤ T)
    (hcut : 2*E*C ≤ δ*D)
    (he : 2*T*(∑ q ∈ Ioc X B, ∑ u ∈ A, cost D N q u g) <
      j*(A.card*(δ*h*D))) : splitAt N Y := by
  obtain ⟨hm,hh,hj,hl⟩ := F.pos
  obtain ⟨a,ha,hb',hbad⟩ := choose_piece (fun n => ¬IsSmooth Y n) hh hd F.short hb
  let I := Ioc a (a+h)
  let G := I.filter fun m => IsSmooth Y m ∧ a+z < m ∧ m ≤ a+h-z
  let J := Ioc (N/((a+h)*a)-j) (N/((a+h)*a))
  have hlo : (L+j)*(a+h)*a ≤ N :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb') (show a ≤ M' by omega)) F.low
  have hi : N ≤ R*((a+h)*a) := F.high.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show M ≤ a+h by omega) ha))
  have hp : 0 < a := hm.trans_le ha
  have hj' : J.card = j := by
    have hle := (Nat.le_div_iff_mul_le (Nat.mul_pos (show 0<a+h by omega) hp)).mpr
      (show (L+j)*((a+h)*a) ≤ N by rwa [← mul_assoc])
    unfold J; rw [Nat.card_Ioc];omega
  have par (l : ℕ) (hl' : l ∈ J) := param_l hp hlo hi
    ((Nat.mul_le_mul_left _ (show a ≤ M' by omega)).trans F.move) hl'
  have hA' (m : ℕ) (hm : m ∈ I) : 0 < m := hp.trans (mem_Ioc.mp hm).1
  have hJ (l : ℕ) (hl' : l ∈ J) : 0 < l ∧ IsSmooth Y l := by
    refine ⟨hl.trans_le (par l hl').1,fun p h => ?_⟩
    exact (Nat.cast_le.mpr ((Nat.le_of_mem_primeFactors h).trans (par _ hl').2.1)).trans F.mul
  refine match_result (G:=G) hn hD hA' hJ hA
    (fun m hm => ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩)
    hg hc sg ?_ ?_ ht (good_interior (P:=IsSmooth Y) F.trim hbad) hcut ?_
  · intro l hl' m hm'
    have hh' := mem_Ioc.mp hm'
    exact mem_Ioc.mpr ⟨F.min.trans_le (Nat.mul_le_mul (par _ hl').1 (ha.trans hh'.1.le)),
      (Nat.mul_le_mul (par _ hl').2.1 (hh'.2.trans hb')).trans F.max⟩
  · intro l hl' u hu
    refine geometry_of_bounds (a:=a) (z:=z) (h:=h) G (fun m hm => ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.2⟩)
      (hJ _ hl').1 (hA _ hu).1 (F.cut.trans (Nat.mul_le_mul_left _ ha)) ?_
      (par _ hl').2.2.1 (par _ hl').2.2.2
    exact (Nat.mul_le_mul_left _ hb').trans ((F.small u hu).trans (Nat.mul_le_mul_left _ ha))
  · rwa [hj',show I.card=h by unfold I; rw [Nat.card_Ioc];omega]

lemma count_noncoprime {N X B : ℕ} {Y : ℝ} (hn : Y < (N.minFac:ℝ)) (hn₀ : N ≠ 0)
    (hy : 0 < Y) (hf : N.primeFactorsList.length ≤ 3) :
    (((Ioc X B).filter fun q => ¬N.Coprime q).card:ℝ) ≤ 3*B/Y := by
  let W := fun p : ℕ => (Ioc 0 B).filter (fun q => p ∣ q)
  have hs : (Ioc X B).filter (fun q => ¬N.Coprime q) ⊆ N.primeFactors.biUnion W := by
    intro q hq
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    by_contra hn'
    apply hc
    refine Nat.coprime_of_dvd fun p hp hpn hpq => hn' ?_
    exact mem_biUnion.mpr ⟨p,hp.mem_primeFactors hpn hn₀,mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2⟩,hpq⟩⟩
  have hcard : N.primeFactors.card ≤ 3 := by
    rw [← Nat.toFinset_factors]
    exact (List.toFinset_card_le _).trans hf
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ N.primeFactors, (B:ℝ)/Y := by
      refine sum_le_sum fun p hp => ?_
      rw [show (W p).card = B/p from Nat.Ioc_filter_dvd_card_eq_div ..]
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hy
        (hn.le.trans (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hd))))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end
end BalogWork
namespace BalogWork
open Finset Filter
open scoped Classical
noncomputable section

/- 用上下幂界核对参数。小量 s 吸收常数、对数、除数个数及取整误差。 -/
structure Hi (n x a : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ n^a

structure Lo (n x a : ℝ) : Prop where
  le : n^a ≤ x

structure Large (n s : ℝ) : Prop where
  one : 1 < n
  big : 100 ≤ n^s
  small : 0 < s
  tiny : s < 1/100000000

variable {n s a b x y : ℝ}

lemma Large.pos (h : Large n s) : 0 < n := zero_lt_one.trans h.one
lemma Lo.pos (h : Lo n x a) (hn : 0 < n) : 0 < x := (Real.rpow_pos_of_pos hn a).trans_le h.le

lemma Hi.lt (h : Hi n x a) (k : Lo n y b) (hn : 1 < n) (e : a < b) : x < y :=
  h.le.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hn e).trans_le k.le)

lemma Hi.mul (hn : 0 < n) (h : Hi n x a) (k : Hi n y b) : Hi n (x*y) (a+b) :=
  ⟨mul_nonneg h.nn k.nn,by rw [Real.rpow_add hn];exact mul_le_mul h.le k.le k.nn (Real.rpow_nonneg hn.le _)⟩
lemma Lo.mul (hn : 0 < n) (h : Lo n x a) (k : Lo n y b) : Lo n (x*y) (a+b) :=
  ⟨by rw [Real.rpow_add hn]; exact mul_le_mul h.le k.le (Real.rpow_nonneg hn.le _) (h.pos hn).le⟩
lemma Hi.div (hn : 0 < n) (h : Hi n x a) (k : Lo n y b) : Hi n (x/y) (a-b) :=
  ⟨div_nonneg h.nn (k.pos hn).le,by rw [Real.rpow_sub hn]; exact div_le_div₀ (Real.rpow_nonneg hn.le _) h.le (Real.rpow_pos_of_pos hn _) k.le⟩
lemma Lo.div (hn : 0 < n) (h : Lo n x a) (k : Hi n y b) (hy : 0 < y) : Lo n (x/y) (a-b) :=
  ⟨by rw [Real.rpow_sub hn]; exact div_le_div₀ (h.pos hn).le h.le hy k.le⟩
lemma Hi.add (hn : Large n s) (h : Hi n x a) (k : Hi n y b) : Hi n (x+y) (max a b+s) := by
  have h₁ := h.le.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le (le_max_left a b))
  have h₂ := k.le.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le (le_max_right a b))
  refine ⟨add_nonneg h.nn k.nn,?_⟩
  rw [Real.rpow_add hn.pos]
  exact (show x+y ≤ n^max a b * 2 by linarith only [h₁,h₂]).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hn.big]) (Real.rpow_nonneg hn.pos.le _))
lemma Hi.sq (hn : 0 < n) (h : Hi n x a) : Hi n (x^2) (a+a) := by
  rw [pow_two]; exact Hi.mul hn h h
lemma Lo.sq (hn : 0 < n) (h : Lo n x a) : Lo n (x^2) (a+a) := by
  rw [pow_two]; exact Lo.mul hn h h
lemma Lo.cube (hn : 0 < n) (h : Lo n x a) : Lo n (x^3) (a+a+a) := by
  rw [pow_succ]; exact Lo.mul hn (Lo.sq hn h) h
lemma Hi.sqrt (hn : 0 < n) (h : Hi n x a) : Hi n (Real.sqrt x) (a/2) := by
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt h.le).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn.le];congr 1;ring
lemma Hi.const (hn : Large n s) (hx : 0 ≤ x) (hx' : x ≤ 100) : Hi n x s :=
  ⟨hx,hx'.trans hn.big⟩
lemma Lo.const (hn : Large n s) (hx : 1 ≤ x) : Lo n x 0 := ⟨by simpa using hx⟩
lemma Hi.rpow (hn : 0 < n) (a : ℝ) : Hi n (n^a) a := ⟨Real.rpow_nonneg hn.le _,le_rfl⟩
lemma Lo.rpow (n a : ℝ) : Lo n (n^a) a := ⟨le_rfl⟩

lemma Large.floor (hn : Large n s) (ha : s ≤ a) :
    Hi n (⌊n^a⌋₊:ℝ) a ∧ Lo n (⌊n^a⌋₊:ℝ) (a-s) := by
  refine ⟨⟨Nat.cast_nonneg _,Nat.floor_le (Real.rpow_nonneg hn.pos.le _)⟩,⟨?_⟩⟩
  have h₂ := hn.big.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le ha)
  rw [Real.rpow_sub hn.pos]
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hn.pos.le _)
    (show 0 < (100:ℝ) by norm_num) hn.big).trans ?_
  linarith only [h₂,Nat.lt_floor_add_one (n^a)]


lemma Hi.relax (hn : Large n s) (h : Hi n x a) (e : a ≤ b) : Hi n x b :=
  ⟨h.nn,h.le.trans (Real.rpow_le_rpow_of_exponent_le hn.one.le e)⟩
lemma Lo.relax (hn : Large n s) (h : Lo n x a) (e : b ≤ a) : Lo n x b :=
  ⟨(Real.rpow_le_rpow_of_exponent_le hn.one.le e).trans h.le⟩
lemma Hi.addTo {c : ℝ} (hn : Large n s) (h : Hi n x a) (k : Hi n y b)
    (e : a ≤ c) (e' : b ≤ c) : Hi n (x+y) (c+s) :=
  (Hi.add hn h k).relax hn (add_le_add (max_le e e') le_rfl)
lemma Lo.natpos {m : ℕ} (h : Lo n m a) (hn : 0 < n) : 0 < m :=
  Nat.cast_pos.mp (h.pos hn)

def freqRange (n a b : ℝ) := (Ioc ⌊n^a⌋₊ ⌊n^b⌋₊).filter Nat.Prime

structure Pool (n s a b : ℝ) (U : Finset ℕ) : Prop where
  mem : ∀ p ∈ U, p.Prime ∧ Lo n p a ∧ Hi n p b
  count : Lo n U.card (a-s) ∧ Hi n U.card b

theorem abundant {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, Pool N s a b (freqRange N a b) := by
  obtain ⟨C, hC⟩ := OMAGreen59.mertens_limit
  have hg (t : ℝ) (ht : 0 < t) :=
    (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := ha.trans hab
  let η := (Real.log b - Real.log a)/2
  have he : 0 < η := half_pos (sub_pos.mpr (Real.log_lt_log ha hab))
  have hdiff := (hC.comp (hg b hb)).sub (hC.comp (hg a ha))
  filter_upwards [hdiff.eventually_const_lt (show -η < C-C by linarith),
    (hg s hs).eventually_ge_atTop (1/η),eventually_ge_atTop 2] with N h₁ h₂ hN
  let n := (N:ℝ)
  have hn : 1 < n := by dsimp [n];exact_mod_cast (show 1 < N by omega)
  have hp := zero_lt_one.trans hn
  have hord := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn.le hab.le)
  have hcut := sum_Ioc_consecutive
    (fun p : ℕ => if p.Prime then (p:ℝ)⁻¹ else 0) (Nat.zero_le _) hord
  simp only [← sum_filter] at hcut
  dsimp [Function.comp_def] at h₁ h₂
  rw [Real.log_rpow hp,Real.log_rpow hp,Real.log_mul hb.ne' (Real.log_pos hn).ne',
      Real.log_mul ha.ne' (Real.log_pos hn).ne'] at h₁
  let U := freqRange n a b
  have hm : η ≤ ∑ p ∈ U, (p:ℝ)⁻¹ := by
    simp only [U,freqRange,n,η] at h₁ hcut ⊢
    linarith only [h₁,hcut]
  have mem (p : ℕ) (h : p ∈ U) : p.Prime ∧ Lo n p a ∧ Hi n p b := by
    obtain ⟨hw,hp⟩ := mem_filter.mp h
    have hl := Nat.lt_floor_add_one (n^a)
    exact ⟨hp,⟨hl.le.trans (by exact_mod_cast (mem_Ioc.mp hw).1)⟩,
      ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Ioc.mp hw).2).trans
        (Nat.floor_le (by positivity))⟩⟩
  change Pool n s a b U
  refine ⟨mem,⟨?_⟩,⟨Nat.cast_nonneg _,?_⟩⟩
  · have h₃ : η ≤ U.card * (n^a)⁻¹ := by
      refine hm.trans ?_
      rw [show U.card * (n^a)⁻¹ = ∑ _ ∈ U, (n^a)⁻¹ by simp [nsmul_eq_mul]]
      exact sum_le_sum fun p h => inv_anti₀ (Real.rpow_pos_of_pos hp a) (mem p h).2.1.le
    rw [← div_eq_mul_inv] at h₃
    rw [Real.rpow_sub hp,div_eq_mul_inv,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _))
      ((le_div_iff₀ (Real.rpow_pos_of_pos hp a)).mp h₃)
    rw [← one_div,div_le_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm]
    exact (div_le_iff₀ he).mp h₂
  · refine (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans ?_
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

end
end BalogWork
namespace BalogWork
open Finset Filter Green59
open scoped Classical
noncomputable section

variable {s n a b c e : ℝ} {U S : Finset ℕ}

lemma grid_inj (hm : ∀ r ∈ U, ∀ p ∈ S, r.Coprime p)
    (hs : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun i : ℕ × ℕ => i.1*i.2) (↑(U ×ˢ S) : Set (ℕ × ℕ)) := by
  rintro ⟨r,p⟩ h ⟨v,t⟩ k he
  obtain ⟨hr,hp⟩ := mem_product.mp h
  obtain ⟨hv,ht⟩ := mem_product.mp k
  change r*p=v*t at he
  have hd : p ∣ v*t := he ▸ dvd_mul_left p r
  have hpt := (Nat.prime_dvd_prime_iff_eq (hs _ hp) (hs _ ht)).mp
    ((hm _ hv _ hp).symm.dvd_of_dvd_mul_left hd)
  change p = t at hpt
  subst t
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hs _ hp).pos he) rfl

lemma grid_card (hm : ∀ r ∈ U, ∀ p ∈ S, r.Coprime p)
    (hs : ∀ p ∈ S, p.Prime) : (grid U S).card = U.card*S.card := by
  rw [grid,card_image_of_injOn (grid_inj hm hs),card_product]

lemma pool_coprime (hn : Large n s) (hu : Pool n s a b U) (hs : Pool n s c e S) (h : b < c) :
    ∀ r ∈ U, ∀ p ∈ S, r.Coprime p := by
  intro r hr p hp
  obtain ⟨hr₁,_,hr₂⟩ := hu.mem _ hr
  obtain ⟨hp₁,hp₂,_⟩ := hs.mem _ hp
  exact (Nat.coprime_primes hr₁ hp₁).mpr
    (Nat.cast_lt.mp (hr₂.lt hp₂ hn.one h)).ne

lemma pool_card (hn : Large n s) (hu : Pool n s a b U) (hs : Pool n s c e S) (h : b < c) :
    Lo n (grid U S).card (a-s+(c-s)) ∧ Hi n (grid U S).card (b+e) := by
  rw [grid_card (pool_coprime hn hu hs h) (fun p hp => (hs.mem _ hp).1),Nat.cast_mul]
  exact ⟨Lo.mul hn.pos hu.count.1 hs.count.1,Hi.mul hn.pos hu.count.2 hs.count.2⟩

lemma pool_mem (hn : Large n s) (hu : Pool n s a b U) (hs : Pool n s c e S)
    (h : b < c) {r : ℕ} (hr : r ∈ grid U S) :
    Lo n r (a+c) ∧ Hi n r (b+e) ∧ Squarefree r ∧ 0 < r ∧ r.primeFactors.card ≤ 2 ∧
      (∀ p ∈ r.primeFactors, Lo n p a ∧ Hi n p e) := by
  obtain ⟨⟨u,v⟩,hmem,rfl⟩ := mem_image.mp hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
  obtain ⟨hp,hpl,hpu⟩ := hu.mem _ h₁
  obtain ⟨hq,hql,hqu⟩ := hs.mem _ h₂
  have hc := pool_coprime hn hu hs h _ h₁ _ h₂
  change Lo n (↑(u*v:ℕ)) _ ∧ Hi n (↑(u*v:ℕ)) _ ∧ Squarefree (u*v) ∧ 0 < u*v ∧
    ((u*v):ℕ).primeFactors.card ≤ 2 ∧ ∀ p ∈ (u*v).primeFactors, _
  rw [Nat.cast_mul,Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
  refine ⟨Lo.mul hn.pos hpl hql,Hi.mul hn.pos hpu hqu,
    (Nat.squarefree_mul hc).mpr ⟨hp.squarefree,hq.squarefree⟩,Nat.mul_pos hp.pos hq.pos,
    (card_union_le ..).trans (by simp),?_⟩
  intro p hpm
  simp only [mem_union,mem_singleton] at hpm
  have lt := hpu.lt hql hn.one h
  rcases hpm with rfl | rfl
  · exact ⟨hpl,⟨Nat.cast_nonneg _,lt.le.trans hqu.le⟩⟩
  · exact ⟨⟨hpl.le.trans lt.le⟩,hqu⟩

lemma mass_lower (A : Finset ℕ) (hn : Large n s)
    (h : ∀ p ∈ A, 0 < p ∧ Hi n p b) (hc : Lo n A.card a) : Lo n (mass A) (a-b) := by
  have he : Lo n ((A.card:ℝ)/n^b) (a-b) :=
    Lo.div hn.pos hc (Hi.rpow hn.pos _) (Real.rpow_pos_of_pos hn.pos _)
  refine ⟨he.le.trans ?_⟩
  rw [div_eq_mul_inv,show (A.card:ℝ)*(n^b)⁻¹ = ∑ _ ∈ A, (n^b)⁻¹ by simp [nsmul_eq_mul]]
  exact sum_le_sum fun p hp => inv_anti₀ (Nat.cast_pos.mpr (h p hp).1) (h p hp).2.le

lemma comp_small {q L : ℕ} (hn : Large n s) (hlog : Real.log n ≤ n^s)
    (h₁ : Lo n q (5/9-101990*s)) (h₂ : Hi n q (6/9-241970*s)) (hc : q.primeFactors.card ≤ 4)
    (hl : Hi n L (5/9-98950*s)) :
    completionBound q L ≤ n^(1/3-117000*s) := by
  have hp := h₁.pos hn.pos
  have hq : (q:ℝ) ≤ n := h₂.le.trans ((Real.rpow_le_rpow_of_exponent_le hn.one.le
    (show 6/9-241970*s ≤ 1 by linarith [hn.small])).trans_eq (Real.rpow_one _))
  have hll : Hi n (Real.log q) s :=
    ⟨Real.log_nonneg (by exact_mod_cast h₁.natpos hn.pos),(Real.log_le_log hp hq).trans hlog⟩
  have hpow : Hi n ((2:ℝ)^q.primeFactors.card) s :=
    Hi.const hn (by positivity) ((pow_le_pow_right₀ (by norm_num) hc).trans (by norm_num))
  have hsum := Hi.addTo hn (Hi.const hn (x:=1) (by norm_num) (by norm_num)) hll
    (c:=s) le_rfl le_rfl
  have hadd := Hi.addTo hn hsum (Hi.div hn.pos hl h₁) (c:=3040*s)
    (by linarith [hn.small]) (by linarith)
  exact (Hi.mul hn.pos (Hi.mul hn.pos hpow (Hi.sqrt hn.pos h₂)) hadd).le.trans
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by linarith [hn.small]))

lemma card_factors_mul_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    ((a*p):ℕ).primeFactors.card ≤ a.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul ha.ne' hp.ne_zero,hp.primeFactors]
  simpa using card_union_le a.primeFactors {p}

end
end BalogWork
namespace BalogWork
open Finset Green59 Filter
open scoped Classical
noncomputable section

/- 各区间和权函数的尺度。每个指数不等式均在实数上验证。 -/
structure Sizes (N : ℕ) (s δ : ℝ) (M Mp h z j L R X B D E H T Q : ℕ) (A U S : Finset ℕ) (Y τ K C Z F V : ℝ) : Prop where
  hn : Large N s
  hNu : Hi N N 1
  hNl : Lo N N 1
  hMu : Hi N (M) (4/9+100000*s)
  hMl : Lo N (M) (4/9+99999*s)
  hMpu : Hi N (Mp) (4/9+100002*s)
  hhu : Hi N (h) (4/9+99900*s)
  hhl : Lo N (h) (4/9+99899*s)
  hzu : Hi N (z) (4/9+99880*s)
  hzl : Lo N (z) (4/9+99879*s)
  hju : Hi N (j) (1/9-200150*s)
  hjl : Lo N (j) (1/9-200151*s)
  hLu : Hi N (L) (1/9-200006*s)
  hLl : Lo N (L) (1/9-200007*s)
  hRu : Hi N (R) (1/9-199995*s)
  hRl : Lo N (R) (1/9-199996*s)
  hXu : Hi N (X) (5/9-100010*s)
  hXl : Lo N (X) (5/9-100011*s)
  hBu : Hi N (B) (5/9-99990*s)
  hBl : Lo N (B) (5/9-99991*s)
  hDu : Hi N (D) (1000*s)
  hDl : Lo N (D) (999*s)
  hEu : Hi N (E) (950*s)
  hEl : Lo N (E) (949*s)
  hHu : Hi N (H) (1/9-198020*s)
  hHl : Lo N (H) (1/9-198021*s)
  hTu : Hi N (T) (3000*s)
  hTl : Lo N (T) (2999*s)
  hQu : Hi N (Q) (5/9-98950*s)
  hQl : Lo N (Q) (5/9-98951*s)
  hdeltau : Hi N (δ) (s)
  hdeltal : Lo N (δ) (-1*s)
  hAu : Hi N (A.card) (4/9+97984*s)
  hAl : Lo N (A.card) (4/9+97978*s)
  hUu : Hi N (U.card) (4/9+38024*s)
  hUl : Lo N (U.card) (4/9+38018*s)
  hSu : Hi N (S.card) (1/9-139998*s)
  hSl : Lo N (S.card) (1/9-140001*s)
  hYl : Lo N (Y) (2/9+200000*s)
  htauu : Hi N (τ) (s)
  hKl : Lo N (K) (1/9)
  hKu : Hi N (K) (1/9)
  hCl : Lo N (C) (20*s)
  hCu : Hi N (C) (20*s)
  hZl : Lo N (Z) (1/3-117000*s)
  hZu : Hi N (Z) (1/3-117000*s)
  hFl : Lo N (F) (2/3-265000*s)
  hFu : Hi N (F) (2/3-265000*s)
  hVl : Lo N (V) (11/9-396900*s)
  hVu : Hi N (V) (11/9-396900*s)
  hWu : Hi N ((grid U S).card) (5/9-101974*s)
  hml : Lo N (mass (grid U S)) (-10*s)

variable {N : ℕ} {s δ : ℝ} {M Mp h z j L R X B D E H T Q : ℕ} {A U S : Finset ℕ} {Y τ K C Z F V : ℝ}

set_option maxHeartbeats 1600000 in
lemma Sizes.box (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V)
    (hu : ∀ u ∈ A, Hi N u (4/9+97984*s))
    (hc : M ≤ (Ioc M Mp).card) : Boxes N M Mp h z j L R D E X B A Y δ := by
  have hn := b.hn
  refine ⟨⟨b.hMl.natpos hn.pos,b.hhl.natpos hn.pos,b.hjl.natpos hn.pos,b.hLl.natpos hn.pos⟩,
    (Hi.lt b.hhu (Lo.mul hn.pos b.hdeltal b.hMl) hn.one (by linarith only [hn.small,hn.tiny])).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc)
      (b.hdeltal.pos hn.pos).le),
    (Hi.lt b.hzu (Lo.mul hn.pos b.hdeltal b.hhl) hn.one (by linarith only [hn.small,hn.tiny])).le,
    (by exact_mod_cast (Hi.lt (Hi.mul hn.pos (Hi.mul hn.pos (Hi.addTo hn b.hLu b.hju (c:=(1/9-200006*s)) (by linarith only [hn.small,hn.tiny]) (by linarith only [hn.small,hn.tiny])) b.hMpu) b.hMpu) b.hNl hn.one (by linarith only [hn.small,hn.tiny])).le),
    (by exact_mod_cast (Hi.lt b.hNu (Lo.mul hn.pos b.hRl (Lo.mul hn.pos b.hMl b.hMl)) hn.one (by linarith only [hn.small,hn.tiny])).le),
    (by exact_mod_cast (Hi.lt (Hi.mul hn.pos (Hi.addTo hn b.hju (Hi.const hn (x:=1) (by norm_num) (by norm_num)) (c:=(1/9-200150*s)) (by linarith only [hn.small,hn.tiny]) (by linarith only [hn.small,hn.tiny])) b.hMpu) (Lo.mul hn.pos b.hLl b.hzl) hn.one (by linarith only [hn.small,hn.tiny])).le),
    (Hi.lt b.hRu b.hYl hn.one (by linarith only [hn.small,hn.tiny])).le,
    (by exact_mod_cast (Hi.lt b.hXu (Lo.mul hn.pos b.hLl b.hMl) hn.one (by linarith only [hn.small,hn.tiny]))),
    (by exact_mod_cast (Hi.lt (Hi.mul hn.pos b.hRu b.hMpu) b.hBl hn.one (by linarith only [hn.small,hn.tiny])).le),
    (by exact_mod_cast (Hi.lt (Hi.mul hn.pos (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.hDu) b.hhu) (Lo.mul hn.pos b.hEl b.hMl) hn.one (by linarith only [hn.small,hn.tiny])).le),?_⟩
  intro u ha
  have huu := hu _ ha
  exact (by exact_mod_cast (Hi.lt (Hi.mul hn.pos (Hi.mul hn.pos (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.hDu) (huu)) b.hMpu) (Lo.mul hn.pos b.hzl b.hMl) hn.one (by linarith only [hn.small,hn.tiny])).le)

set_option maxHeartbeats 1600000 in
lemma Sizes.groupBound (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V) : BalogWork.groupBound N X H Q T (S.card*H) C Z ≤ F^2 := by
  have hn := b.hn
  unfold BalogWork.groupBound
  rw [Nat.cast_mul]
  exact (Hi.lt
          (Hi.mul hn.pos
            (Hi.mul hn.pos b.hQu (Hi.sq hn.pos b.hCu))
            (Hi.mul hn.pos
              (Hi.mul hn.pos b.hSu b.hHu)
              (Hi.addTo hn
                b.hQu
                (Hi.mul hn.pos
                  (Hi.mul hn.pos b.hSu b.hHu)
                  (Hi.mul hn.pos
                    (Hi.addTo hn
                      (Hi.const hn (x:=1) (by norm_num) (by norm_num))
                      (Hi.mul hn.pos
                        (Hi.const hn (x:=2) (by norm_num) (by norm_num))
                        (Hi.addTo hn
                          (Hi.mul hn.pos
                            b.hQu
                            (Hi.div hn.pos
                              (Hi.mul hn.pos
                                (Hi.mul hn.pos
                                  (Hi.const hn (x:=8) (by norm_num) (by norm_num))
                                  (Hi.mul hn.pos b.hNu b.hHu))
                                b.hTu)
                              (Lo.cube hn.pos b.hXl)))
                          (Hi.const hn (x:=2) (by norm_num) (by norm_num))
                          (c:=(6064*s)) (by linarith only [hn.small,hn.tiny])
                          (by linarith only [hn.small,hn.tiny])))
                      (c:=(6066*s)) (by linarith only [hn.small,hn.tiny])
                      (by linarith only [hn.small,hn.tiny]))
                    b.hZu))
                (c:=(5/9-98950*s)) (by linarith only [hn.small,hn.tiny])
                (by linarith only [hn.small,hn.tiny]))))
          (Lo.sq hn.pos b.hFl) hn.one (by linarith only [hn.small,hn.tiny])).le

set_option maxHeartbeats 3000000 in
lemma Sizes.variance (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V) : varianceBound D B H C
    ((grid U S).card / mass (grid U S)) (3*B/Y) (loss D H T U S F) ≤ V := by
  have hn := b.hn
  exact (Hi.lt
          (Hi.addTo hn
            (Hi.addTo hn
              (Hi.addTo hn
                (Hi.mul hn.pos
                  (Hi.mul hn.pos b.hBu (Hi.mul hn.pos b.hDu b.hBu))
                  (Hi.mul hn.pos
                    (Hi.mul hn.pos (Hi.const hn (x:=4) (by norm_num) (by norm_num)) b.hHu)
                    (Hi.sq hn.pos b.hCu)))
                (Hi.mul hn.pos
                  (Hi.mul hn.pos b.hHu (Hi.const hn (x:=2) (by norm_num) (by norm_num)))
                  (Hi.mul hn.pos
                    (Hi.mul hn.pos
                      (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.hDu) b.hBu)
                    (Hi.mul hn.pos b.hCu (Hi.mul hn.pos b.hDu (Hi.div hn.pos b.hWu b.hml)))))
                (c:=(11/9-396959*s)) (by linarith only [hn.small,hn.tiny])
                (by linarith only [hn.small,hn.tiny]))
              (Hi.mul hn.pos
                (Hi.addTo hn
                  (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.hCu)
                  (Hi.mul hn.pos (Hi.const hn (x:=8) (by norm_num) (by norm_num)) b.hDu)
                  (c:=(1001*s)) (by linarith only [hn.small,hn.tiny])
                  (by linarith only [hn.small,hn.tiny]))
                (Hi.div hn.pos
                  (Hi.mul hn.pos
                    b.hUu
                    (Hi.mul hn.pos
                      b.hTu
                      (Hi.mul hn.pos b.hHu (Hi.mul hn.pos (Hi.mul hn.pos b.hDu b.hTu) b.hFu))))
                  b.hml))
              (c:=(11/9-396958*s)) (by linarith only [hn.small,hn.tiny])
              (by linarith only [hn.small,hn.tiny]))
            (Hi.mul hn.pos
              (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) (Hi.sq hn.pos b.hDu))
              (Hi.mul hn.pos
                (Hi.sq hn.pos b.hHu)
                (Hi.addTo hn
                  (Hi.mul hn.pos b.hBu (Hi.sqrt hn.pos (Hi.mul hn.pos b.hHu b.hBu)))
                  (Hi.mul hn.pos
                    (Hi.div hn.pos
                      (Hi.mul hn.pos (Hi.const hn (x:=3) (by norm_num) (by norm_num)) b.hBu) b.hYl)
                    b.hBu)
                  (c:=(8/9-248995*s)) (by linarith only [hn.small,hn.tiny])
                  (by linarith only [hn.small,hn.tiny]))))
            (c:=(11/9-396957*s)) (by linarith only [hn.small,hn.tiny])
            (by linarith only [hn.small,hn.tiny]))
          b.hVl hn.one (by linarith only [hn.small,hn.tiny])).le

set_option maxHeartbeats 2000000 in
lemma Sizes.final_est (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V) (y : ℝ)
    (hy : ((H:ℝ)/2)^2 * y^2 ≤ varianceCost H D B A (3*B/Y) K V) :
    2*τ*y < j*(A.card*(δ*h*D)) := by
  have hn := b.hn
  have ht : 0 < ((H:ℝ)/2)^2 := by have := b.hHl.pos hn.pos; positivity
  have hδ := b.hdeltal.pos hn.pos
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [mul_pow (2*τ),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans_lt ?_
  exact (Hi.lt
          (Hi.mul hn.pos
            (Hi.sq hn.pos (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.htauu))
            (Hi.mul hn.pos
              (Hi.mul hn.pos b.hBu b.hAu)
              (Hi.addTo hn
                b.hVu
                (Hi.mul hn.pos
                  (Hi.sq hn.pos (Hi.div hn.pos b.hHu (Lo.const hn (x:=2) (by norm_num))))
                  (Hi.mul hn.pos
                    (Hi.sq hn.pos b.hDu)
                    (Hi.addTo hn
                      (Hi.mul hn.pos
                        (Hi.div hn.pos
                          (Hi.mul hn.pos (Hi.const hn (x:=3) (by norm_num) (by norm_num)) b.hBu) b.hYl)
                        b.hAu)
                      (Hi.mul hn.pos
                        b.hAu
                        (Hi.div hn.pos
                          (Hi.mul hn.pos (Hi.const hn (x:=2) (by norm_num) (by norm_num)) b.hBu) b.hKl))
                      (c:=(8/9-2005*s)) (by linarith only [hn.small,hn.tiny])
                      (by linarith only [hn.small,hn.tiny]))))
                (c:=(11/9-396900*s)) (by linarith only [hn.small,hn.tiny])
                (by linarith only [hn.small,hn.tiny]))))
          (Lo.mul hn.pos
            (Lo.sq hn.pos
              (Lo.div hn.pos b.hHl (Hi.const hn (x:=2) (by norm_num) (by norm_num)) (by positivity)))
            (Lo.sq hn.pos
              (Lo.mul hn.pos
                b.hjl
                (Lo.mul hn.pos b.hAl (Lo.mul hn.pos (Lo.mul hn.pos b.hdeltal b.hhl) b.hDl)))))
          hn.one (by linarith only [hn.small,hn.tiny]))


end
end BalogWork
namespace BalogWork
open Finset Filter Green59
open scoped Classical
noncomputable section

structure Primes (N : ℕ) (s : ℝ) (U S : Finset ℕ) : Prop where
  right : Pool N s (1/9-140000*s) (1/9-139998*s) S
  left : ∀ r ∈ U, Lo N r (4/9+38020*s) ∧ Hi N r (4/9+38024*s) ∧
    Squarefree r ∧ 0 < r ∧ r.primeFactors.card ≤ 2 ∧
      ∀ p ∈ r.primeFactors, Lo N p (2/9+19004*s) ∧ Hi N p (2/9+19018*s)

variable {N : ℕ} {s δ : ℝ} {M Mp h z j L R X B D E H T Q : ℕ}
  {A U S : Finset ℕ} {Y τ K C Z F V : ℝ}

lemma Primes.cop (g : Primes N s U S) (hn : Large N s) :
    ∀ r ∈ U, ∀ p ∈ S, r.Coprime p := by
  intro r hr p hp
  obtain ⟨_,_,_,hr₀,_,hm⟩ := g.left _ hr
  obtain ⟨hp₁,_,hp₂⟩ := g.right.mem _ hp
  refine (hp₁.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have h := (hm p (hp₁.mem_primeFactors hd hr₀.ne')).1
  exact lt_irrefl _ (hp₂.lt h hn.one (by linarith only [hn.small]))

lemma Primes.bounds (g : Primes N s U S) (hn : Large N s) {w : ℕ} (hw : w ∈ grid U S) :
    0 < w ∧ Lo N w (5/9-101980*s) ∧ Hi N w (5/9-101974*s) ∧
      (∀ p ∈ w.primeFactors, Lo N p (1/9-140000*s) ∧ Hi N p (2/9+19018*s)) := by
  obtain ⟨⟨r,p⟩,hmem,he⟩ := mem_image.mp hw
  change r*p=w at he
  subst w
  obtain ⟨hr,hp⟩ := mem_product.mp hmem
  obtain ⟨hl,hh,_,hr₀,_,hm⟩ := g.left r hr
  obtain ⟨hp₁,hp₂,hp₃⟩ := g.right.mem p hp
  rw [Nat.cast_mul,Nat.primeFactors_mul hr₀.ne' hp₁.ne_zero,hp₁.primeFactors]
  refine ⟨Nat.mul_pos hr₀ hp₁.pos,(Lo.mul hn.pos hl hp₂).relax hn (by linarith only),
    (Hi.mul hn.pos hh hp₃).relax hn (by linarith only),?_⟩
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact ⟨(hm _ hv).1.relax hn (by linarith only [hn.small]),(hm _ hv).2⟩
  · rw [mem_singleton.mp hv]
    exact ⟨hp₂,hp₃.relax hn (by linarith only [hn.small])⟩

def master (U S : Finset ℕ) := (∏ w ∈ grid U S, w)^2

lemma Primes.master_pos (g : Primes N s U S) (hn : Large N s) : 0 < master U S :=
  pow_pos (prod_pos fun _ hw => (g.bounds hn hw).1) _

lemma Primes.tiny (g : Primes N s U S) (hn : Large N s) {d : ℕ} (hd : 0 < d)
    (hu : Hi N d (3000*s)) : d.Coprime (master U S) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_prod_right_iff.mpr
  intro w hw
  obtain ⟨hw₀,_,_,hm⟩ := g.bounds hn hw
  refine Nat.coprime_of_dvd fun p hp hpd hpw => ?_
  have h := (hm p (hp.mem_primeFactors hpw hw₀.ne')).1
  exact (hu.lt h hn.one (by linarith only [hn.tiny])).not_ge
    (Nat.cast_le.mpr (Nat.le_of_dvd hd hpd))

lemma Primes.smooth (g : Primes N s U S) (hn : Large N s)
    (hy : Lo N Y (2/9+200000*s)) {w : ℕ} (hw : w ∈ grid U S) : IsSmooth Y w := by
  intro p hp
  have h := ((g.bounds hn hw).2.2.2 _ hp).2
  exact (h.lt hy hn.one (by linarith only [hn.small])).le

lemma Primes.rough (g : Primes N s U S) (hn : Large N s)
    (hy : Lo N Y (2/9+200000*s)) (hr : Y < (N.minFac:ℝ)) : N.Coprime (master U S) := by
  apply Nat.Coprime.pow_right
  exact Nat.coprime_prod_right_iff.mpr fun w hw =>
    smooth_coprime hr (g.bounds hn hw).1 (g.smooth hn hy hw)

set_option maxHeartbeats 2000000 in
theorem Sizes.family (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V)
    (g : Primes N s U S) (hnr : Y < (N.minFac:ℝ)) (hlog : Real.log N ≤ (N:ℝ)^s)
    (d : ℕ) (hd : d ∈ Ioc 0 D) (t : ℕ) (ht : t ∈ Ioc 0 T) (r : ℕ) (hr : r ∈ U) :
    Family N d t r (master U S) H Q (S ×ˢ Ioc 0 H) Z := by
  have hn := b.hn
  have hy := b.hYl
  have hsm := hn.small
  have hti := hn.tiny
  obtain ⟨rl,ru,rs,rp,rc,rf⟩ := g.left r hr
  have hnp : 1 < r := by
    have he : (1:ℝ) < r := by
      exact (Real.one_lt_rpow hn.one (show 0 < 4/9+38020*s by positivity)).trans_le rl.le
    exact_mod_cast he
  have hm (p : ℕ) (hp : p ∈ S) : r*p ∈ grid U S :=
    mem_image.mpr ⟨(r,p),mem_product.mpr ⟨hr,hp⟩,rfl⟩
  let P := ∏ w ∈ grid U S, w
  have hrp (p : ℕ) (hp : p ∈ S) : r*p ∣ P := dvd_prod_of_mem _ (hm _ hp)
  have sqp (p : ℕ) (hp : p ∈ S) : Squarefree (r*p) :=
    (Nat.squarefree_mul (g.cop hn _ hr _ hp)).mpr ⟨rs,(g.right.mem _ hp).1.squarefree⟩
  have hdp : Hi N d (1000*s) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Ioc.mp hd).2).trans b.hDu.le⟩
  refine ⟨g.tiny hn (mem_Ioc.mp hd).1 (hdp.relax hn (by linarith only [hsm])),
    g.tiny hn (mem_Ioc.mp ht).1 ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Ioc.mp ht).2).trans b.hTu.le⟩,
    g.rough hn hy hnr,?_,?_⟩
  · rintro ⟨p,k⟩ h
    obtain ⟨hp,hk⟩ := mem_product.mp h
    obtain ⟨hpp,pl,pu⟩ := g.right.mem p hp
    obtain ⟨wp,wl,wu,wf⟩ := g.bounds hn (hm _ hp)
    have hw : 1 < r*p := hnp.trans_le (Nat.le_mul_of_pos_right _ hpp.pos)
    have hw' := (Nat.minFac_prime hw.ne').mem_primeFactors (Nat.minFac_dvd (r*p)) wp.ne'
    have hH := (mem_Ioc.mp hk).2
    refine ⟨hpp,(mem_Ioc.mp hk).1,hH,hH.trans_lt (Nat.cast_lt.mp
      (b.hHu.lt pl hn.one (by linarith only [hsm]))),
      hH.trans_lt (Nat.cast_lt.mp (b.hHu.lt (wf _ hw').1 hn.one (by linarith only [hsm]))),
      sqp p hp,(hrp p hp).trans (by rw [master,pow_two];exact dvd_mul_right ..),?_⟩
    exact (comp_small hn hlog (wl.relax hn (by linarith only [hsm]))
      (wu.relax hn (by linarith only [hti]))
      ((card_factors_mul_prime rp hpp).trans (by omega)) b.hQu).trans b.hZl.le
  · rintro ⟨p,k⟩ hi ⟨v,l⟩ hj hne
    obtain ⟨hp,hk⟩ := mem_product.mp hi
    obtain ⟨hv,hl⟩ := mem_product.mp hj
    obtain ⟨hpp,_,_⟩ := g.right.mem p hp
    obtain ⟨hvp,_,vu⟩ := g.right.mem v hv
    have hpc : (r*p : ℕ).Coprime v :=
      (g.cop hn r hr v hv).mul_left ((Nat.coprime_primes hpp hvp).mpr hne)
    have hmf := (rf _ ((Nat.minFac_prime hnp.ne').mem_primeFactors (Nat.minFac_dvd r) rp.ne')).1
    have hkv := (Hi.mul hn.pos b.hHu vu).lt hmf hn.one (by linarith only [hsm])
    have hvp' : v ∣ P := (dvd_mul_left v r).trans (hrp v hv)
    obtain ⟨wp,wl,wu,_⟩ := g.bounds hn (hm p hp)
    have hl' : Lo N (↑(r*p*v:ℕ)) (5/9-101990*s) := by
      refine ⟨(wl.relax hn (show 5/9-101990*s ≤ 5/9-101980*s by linarith only [hsm])).le.trans ?_⟩
      exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hvp.pos)
    have hu' : Hi N (↑(r*p*v:ℕ)) (6/9-241970*s) := by
      rw [Nat.cast_mul];exact (Hi.mul hn.pos wu vu).relax hn (by linarith only [hsm])
    have hc := (card_factors_mul_prime wp hvp).trans
      (Nat.add_le_add_right (card_factors_mul_prime rp hpp) _)
    refine ⟨(Nat.mul_le_mul_right v (mem_Ioc.mp hk).2).trans_lt (by exact_mod_cast hkv),
      (Nat.squarefree_mul hpc).mpr ⟨sqp p hp,hvp.squarefree⟩,?_,?_⟩
    · rw [master,pow_two];exact Nat.mul_dvd_mul (hrp p hp) hvp'
    · exact (comp_small hn hlog hl' hu' (hc.trans (by omega)) b.hQu).trans b.hZl.le

end
end BalogWork
namespace BalogWork
open Finset Filter Green59
open scoped Classical
noncomputable section

variable {N : ℕ} {s δ : ℝ} {M Mp h z j L R X B D E H T Q : ℕ}
  {A U S : Finset ℕ} {Y τ K C Z F V : ℝ}

set_option maxHeartbeats 1200000 in
lemma Sizes.data (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V)
    (g : Primes N s U S) (hnr : Y < (N.minFac:ℝ)) (hlog : Real.log N ≤ (N:ℝ)^s)
    (hc : 1 ≤ C) :
    GridData N X D H Q T (master U S) U S Z C F ∧
    ∀ w ∈ grid U S, 2*D*B ≤ w*T := by
  have hn := b.hn
  refine ⟨⟨b.hXl.natpos hn.pos,b.hDl.natpos hn.pos,b.hHl.natpos hn.pos,
    g.master_pos hn,fun r hr => (g.left r hr).2.2.2.1,
    grid_inj (g.cop hn) (fun p hp => (g.right.mem p hp).1),
    (b.hZl.pos hn.pos).le,hc,(b.hFl.pos hn.pos).le,b.family g hnr hlog,?_,b.groupBound⟩,?_⟩
  · intro w hw
    obtain ⟨wp,_,wu,_⟩ := g.bounds hn hw
    exact ⟨wp,by exact_mod_cast ((Hi.mul hn.pos wu b.hTu).lt b.hQl hn.one
      (by linarith only [hn.small])).le⟩
  · intro w hw
    have hl := (g.bounds hn hw).2.1
    have h₂ := Hi.const hn (x:=2) (by norm_num) (by norm_num)
    exact_mod_cast ((Hi.mul hn.pos (Hi.mul hn.pos h₂ b.hDu) b.hBu).lt
      (Lo.mul hn.pos hl b.hTl) hn.one (by linarith only [hn.small])).le

set_option maxHeartbeats 2400000 in
theorem Sizes.conclude (b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V)
    (G : Primes N s U S) (hnr : Y < (N.minFac:ℝ)) (hf : N.primeFactorsList.length ≤ 3)
    (hlog : Real.log N ≤ (N:ℝ)^s) (hC : 1 ≤ C) (htau : ∀ q ≤ N, (q.divisors.card:ℝ) ≤ τ)
    (hA : ∀ u ∈ A, Hi N u (4/9+97984*s) ∧ 0 < u ∧ IsSmooth Y u ∧
      ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ K ≤ p ∧ K ≤ t ∧ u=p*t)
    (hc : M ≤ (Ioc M Mp).card)
    (hb : (((Ioc M Mp).filter fun n => ¬IsSmooth Y n).card:ℝ) ≤ (1/2-4*δ)*(Ioc M Mp).card) :
    splitAt N Y := by
  have hn := b.hn
  have hs := hn.small
  have ht := hn.tiny
  have hy := b.hYl.pos hn.pos
  have hmp := b.hml.pos hn.pos
  have hnn : 0 < N := Nat.cast_pos.mp hn.pos
  have hδ := b.hdeltal.pos hn.pos
  have hC0 := zero_le_one.trans hC
  let W := 2*D*B
  let g := sieveWeight (grid U S) W
  have h₂ := Hi.const hn (x:=2) (by norm_num) (by norm_num)
  have hwN : W ≤ N := by
    unfold W
    exact_mod_cast ((Hi.mul hn.pos (Hi.mul hn.pos h₂ b.hDu) b.hBu).lt b.hNl hn.one
      (by linarith only [hs,ht])).le
  have hBN : B ≤ N := by exact_mod_cast (b.hBu.lt b.hNl hn.one (by linarith only [hs])).le
  have hbound (w : ℕ) : 0 ≤ g w ∧ g w ≤ C := by
    refine ⟨sieveWeight_nonneg ..,?_⟩
    by_cases h : w ≤ W
    · exact (sieveWeight_le (W:=W) (v:=w) hmp).trans
        ((div_le_div_of_nonneg_right (htau w (h.trans hwN)) hmp.le).trans
          (show τ/mass (grid U S) ≤ C from by
            have h₃ := Hi.div hn.pos b.htauu b.hml
            exact h₃.le.trans (by
              have h' : (N:ℝ)^(20*s) ≤ C := by
                exact b.hCl.le
              exact (Real.rpow_le_rpow_of_exponent_le hn.one.le
                (by linarith only [hs])).trans h')))
    · simpa [g,sieveWeight,h] using hC0
  obtain ⟨hg,htop⟩ := b.data G hnr hlog hC
  have hsupp (w : ℕ) (hp : 0 < g w) : 0 < w ∧ IsSmooth Y w := by
    apply sieveWeight_smooth _ hp
    intro d hd
    have hT := (b.hTu.lt b.hYl hn.one (by linarith only [hs,ht])).le
    refine ⟨(G.bounds hn hd).1,G.smooth hn b.hYl hd,?_⟩
    rw [mul_comm]
    exact (show (W:ℝ) ≤ (d:ℝ)*T by exact_mod_cast htop d hd).trans
      (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))
  have hE := count_noncoprime (X:=X) (B:=B) hnr hnn.ne' hy hf
  have hzero : |∑ q ∈ Ioc X B, linkSum q D (center g) (fun _ => 1)| ≤
      2*D*(B:ℝ)*(C*(D*((grid U S).card / mass (grid U S)))) := by
    refine zero_bound X B D hg.hD _ (fun w _ => ?_) hC0 (by positivity) ?_
    · have := hbound w
      unfold center; rw [abs_le]; constructor <;> linarith
    · intro w hw d hd a c ha he
      have hdc := G.tiny hn (mem_Ioc.mp hd).1
        (show Hi N d (3000*s) from
          Hi.relax hn (show Hi N d (1000*s) from
            ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (mem_Ioc.mp hd).2).trans b.hDu.le⟩)
            (by linarith only [hs]))
      exact sieveWeight_progression hmp (fun r hr => ⟨(G.bounds hn hr).1,
        hdc.of_dvd_right ((dvd_prod_of_mem (fun x : ℕ => x) hr).trans
          (by rw [master,pow_two];exact dvd_mul_right ..))⟩) ha he
          ((Nat.sub_le _ _).trans hw.le)
  have hv := variance_bound g hC hbound hE hzero (hg.freq_bounds htop (fun w =>
    (abs_of_nonneg (hbound w).1).le.trans (hbound w).2))
  have hazard := cost_square A g (b.hKl.pos hn.pos) (fun u hu => by
    obtain ⟨h,_,_,hh⟩ := hA _ hu
    refine ⟨?_,?_,hh⟩
    · exact_mod_cast (h.lt b.hXl hn.one (by linarith only [hs,ht])).le
    · have h₁ := Hi.const hn (x:=16) (by norm_num) (by norm_num)
      exact_mod_cast ((Hi.mul hn.pos (Hi.mul hn.pos h₁ b.hHu) h).lt b.hXl hn.one
        (by linarith only [hs])).le) hE (hv.trans b.variance)
  exact box_result hnr hg.hD hδ hb (b.box (fun u hu => (hA _ hu).1) hc)
    (fun u hu => ⟨(hA _ hu).2.1,(hA _ hu).2.2.1⟩) hbound hC0 hsupp
    (fun q hq => htau q ((mem_Ioc.mp hq).2.trans hBN))
    ((Hi.mul hn.pos (Hi.mul hn.pos h₂ b.hEu) b.hCu).lt (Lo.mul hn.pos b.hdeltal b.hDl)
      hn.one (by linarith only [hs])).le (b.final_est _ hazard)

end
end BalogWork
namespace BalogWork
open Finset Filter Green59
open scoped Classical
noncomputable section

lemma eventual_aux {s δ : ℝ} (hs : 0 < s) (ht : s < 1/100000000) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Large N s ∧ Hi N δ s ∧ Lo N δ (-1*s) ∧
      Real.log N ≤ (N:ℝ)^s ∧ ∀ m ≤ N, (m.divisors.card:ℝ) ≤ (N:ℝ)^s := by
  obtain ⟨C,hC,hτ⟩ := tau_bound (half_pos hs)
  have hg (a : ℝ) (ha : 0 < a) :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := (isLittleO_log_rpow_atTop hs).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop 2,(hg s hs).eventually_ge_atTop 100,
      (hg s hs).eventually_ge_atTop δ,(hg s hs).eventually_ge_atTop (1/δ),
      (hg _ (half_pos hs)).eventually_ge_atTop C,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl] with N hN h₁ h₂ h₃ h₄ h₅
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp := zero_lt_one.trans hn
  change C ≤ (N:ℝ)^(s/2) at h₄
  change 1/δ ≤ (N:ℝ)^s at h₃
  refine ⟨⟨hn,h₁,hs,ht⟩,⟨hd.le,h₂⟩,⟨?_⟩,?_,?_⟩
  · rw [neg_one_mul,Real.rpow_neg hp.le,← one_div,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp h₃
  · simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn.le),
      abs_of_nonneg (Real.rpow_nonneg hp.le s)] using h₅
  · intro m hm
    refine (hτ m).trans ?_
    calc
      _ ≤ (N:ℝ)^(s/2) * (N:ℝ)^(s/2) := mul_le_mul h₄
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (half_pos hs).le)
        (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hp,add_halves]

lemma grid_setup {N : ℕ} {s : ℝ} {P R S : Finset ℕ} (hn : Large N s)
    (hp : Pool N s (2/9+19004*s) (2/9+19006*s) P)
    (hr : Pool N s (2/9+19016*s) (2/9+19018*s) R)
    (hs : Pool N s (1/9-140000*s) (1/9-139998*s) S) :
    let U := grid P R
    Primes N s U S ∧ Hi N U.card (4/9+38024*s) ∧ Lo N U.card (4/9+38018*s) ∧
    Hi N (grid U S).card (5/9-101974*s) ∧ Lo N (mass (grid U S)) (-10*s) := by
  intro U
  have hlt : 2/9+19006*s < 2/9+19016*s := by linarith only [hn.small]
  have hg : Primes N s U S := by
    refine ⟨hs,fun r h => ?_⟩
    obtain ⟨hl,hu,hw⟩ := pool_mem hn hp hr hlt h
    exact ⟨hl.relax hn (by linarith only),hu.relax hn (by linarith only),hw⟩
  obtain ⟨hl,hu⟩ := pool_card hn hp hr hlt
  have he := grid_card (hg.cop hn) (fun p h => (hs.mem p h).1)
  have hc : Lo N (grid U S).card (5/9-101983*s) := by
    rw [he,Nat.cast_mul]
    exact (Lo.mul hn.pos hl hs.count.1).relax hn (by linarith only)
  refine ⟨hg,hu.relax hn (by linarith only),hl.relax hn (by linarith only),?_,?_⟩
  · rw [he,Nat.cast_mul]
    exact (Hi.mul hn.pos hu hs.count.2).relax hn (by linarith only)
  · have h := mass_lower (grid U S) hn (b:=5/9-101974*s)
      (fun w hw => ⟨(hg.bounds hn hw).1,(hg.bounds hn hw).2.2.1⟩) hc
    exact h.relax hn (by linarith only [hn.small])

lemma first_grid {N : ℕ} {s Y : ℝ} {P R : Finset ℕ} (hn : Large N s)
    (hy : Lo N Y (2/9+200000*s))
    (hp : Pool N s (2/9+48984*s) (2/9+48986*s) P)
    (hr : Pool N s (2/9+48996*s) (2/9+48998*s) R) :
    let A := grid P R
    Hi N A.card (4/9+97984*s) ∧ Lo N A.card (4/9+97978*s) ∧
    ∀ u ∈ A, Hi N u (4/9+97984*s) ∧ 0 < u ∧ IsSmooth Y u ∧
      ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ (N:ℝ)^(1/9:ℝ) ≤ p ∧ (N:ℝ)^(1/9:ℝ) ≤ t ∧ u=p*t := by
  intro A
  have he : 2/9+48986*s < 2/9+48996*s := by linarith only [hn.small]
  obtain ⟨hl,hu⟩ := pool_card hn hp hr he
  refine ⟨hu.relax hn (by linarith only),hl.relax hn (by linarith only),?_⟩
  intro u h
  obtain ⟨_,h₁,_,h₂,_,h₃⟩ := pool_mem hn hp hr he h
  refine ⟨h₁.relax hn (by linarith only),h₂,fun p h =>
    (((h₃ _ h).2).lt hy hn.one (by linarith only [hn.small])).le,?_⟩
  obtain ⟨⟨p,t⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  obtain ⟨hp',hpl,_⟩ := hp.mem p ha
  obtain ⟨ht',htl,_⟩ := hr.mem t hb
  exact ⟨p,t,hp',ht',(hpl.relax hn (b:=1/9) (by linarith only [hn.small])).le,
    (htl.relax hn (b:=1/9) (by linarith only [hn.small])).le,rfl⟩

end
end BalogWork
namespace BalogWork
open Finset Green59 Filter
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
lemma finish {N : ℕ} {s δ Y : ℝ} (hn : Large N s)
    (hδ : Hi N δ s) (hd : Lo N δ (-1*s)) (hy : Lo N Y (2/9+200000*s))
    (hlog : Real.log N ≤ (N:ℝ)^s) (htau : ∀ m ≤ N, (m.divisors.card:ℝ) ≤ (N:ℝ)^s)
    (hnr : Y < (N.minFac:ℝ)) (hf : N.primeFactorsList.length ≤ 3)
    (hbad : let I := Ioc ⌊(N:ℝ)^(4/9+100000*s)⌋₊ ⌊2*(N:ℝ)^(4/9+100000*s)⌋₊
            ((I.filter fun m => ¬IsSmooth Y m).card:ℝ) ≤ (1/2-4*δ)*I.card)
    (hpa : Pool N s (2/9+48984*s) (2/9+48986*s) (freqRange N (2/9+48984*s) (2/9+48986*s)))
    (hpb : Pool N s (2/9+48996*s) (2/9+48998*s) (freqRange N (2/9+48996*s) (2/9+48998*s)))
    (hpr : Pool N s (2/9+19004*s) (2/9+19006*s) (freqRange N (2/9+19004*s) (2/9+19006*s)))
    (hps : Pool N s (2/9+19016*s) (2/9+19018*s) (freqRange N (2/9+19016*s) (2/9+19018*s)))
    (hpt : Pool N s (1/9-140000*s) (1/9-139998*s) (freqRange N (1/9-140000*s) (1/9-139998*s)))
    : splitAt N Y := by
  have hs := hn.small
  have ht := hn.tiny
  have hp := hn.pos
  let pa := freqRange N (2/9+48984*s) (2/9+48986*s)
  let pb := freqRange N (2/9+48996*s) (2/9+48998*s)
  let pr := freqRange N (2/9+19004*s) (2/9+19006*s)
  let ps := freqRange N (2/9+19016*s) (2/9+19018*s)
  let pt := freqRange N (1/9-140000*s) (1/9-139998*s)
  let A := grid pa pb
  let U := grid pr ps
  let S := pt
  obtain ⟨huA,hlA,hA⟩ := first_grid hn hy hpa hpb
  obtain ⟨g,hUu,hUl,hWu,hm⟩ := grid_setup hn hpr hps hpt
  let M := ⌊(N:ℝ)^(4/9+100000*s)⌋₊
  have hM := hn.floor (a:=(4/9+100000*s)) (by linarith only [hs,ht])
  let Mp := ⌊2*(N:ℝ)^(4/9+100000*s)⌋₊
  let h := ⌊(N:ℝ)^(4/9+99900*s)⌋₊
  have hh := hn.floor (a:=(4/9+99900*s)) (by linarith only [hs,ht])
  let z := ⌊(N:ℝ)^(4/9+99880*s)⌋₊
  have hz := hn.floor (a:=(4/9+99880*s)) (by linarith only [hs,ht])
  let j := ⌊(N:ℝ)^(1/9-200150*s)⌋₊
  have hj := hn.floor (a:=(1/9-200150*s)) (by linarith only [hs,ht])
  let L := ⌊(N:ℝ)^(1/9-200006*s)⌋₊
  have hL := hn.floor (a:=(1/9-200006*s)) (by linarith only [hs,ht])
  let R := ⌊(N:ℝ)^(1/9-199995*s)⌋₊
  have hR := hn.floor (a:=(1/9-199995*s)) (by linarith only [hs,ht])
  let X := ⌊(N:ℝ)^(5/9-100010*s)⌋₊
  have hX := hn.floor (a:=(5/9-100010*s)) (by linarith only [hs,ht])
  let B := ⌊(N:ℝ)^(5/9-99990*s)⌋₊
  have hB := hn.floor (a:=(5/9-99990*s)) (by linarith only [hs,ht])
  let D := ⌊(N:ℝ)^(1000*s)⌋₊
  have hD := hn.floor (a:=(1000*s)) (by linarith only [hs,ht])
  let E := ⌊(N:ℝ)^(950*s)⌋₊
  have hE := hn.floor (a:=(950*s)) (by linarith only [hs,ht])
  let H := ⌊(N:ℝ)^(1/9-198020*s)⌋₊
  have hH := hn.floor (a:=(1/9-198020*s)) (by linarith only [hs,ht])
  let T := ⌊(N:ℝ)^(3000*s)⌋₊
  have hT := hn.floor (a:=(3000*s)) (by linarith only [hs,ht])
  let Q := ⌊(N:ℝ)^(5/9-98950*s)⌋₊
  have hQ := hn.floor (a:=(5/9-98950*s)) (by linarith only [hs,ht])
  let τ := (N:ℝ)^(s)
  let K := (N:ℝ)^(1/9:ℝ)
  let C := (N:ℝ)^(20*s)
  let Z := (N:ℝ)^(1/3-117000*s)
  let F := (N:ℝ)^(2/3-265000*s)
  let V := (N:ℝ)^(11/9-396900*s)
  have hc : M ≤ (Ioc M Mp).card := by
    rw [Nat.card_Ioc]
    have h2 : M+M ≤ Mp := by
      unfold Mp; rw [two_mul]
      apply Nat.le_floor
      rw [Nat.cast_add]
      exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    omega
  have hMp : Hi N Mp (4/9+100002*s) := by
    refine ⟨Nat.cast_nonneg _,(Nat.floor_le (by positivity)).trans ?_⟩
    exact ((Hi.mul hp (Hi.const hn (x:=2) (by norm_num) (by norm_num)) (Hi.rpow hp (4/9+100000*s))).relax hn
      (b:=4/9+100002*s) (by linarith only [hs])).le
  have b : Sizes N s δ M Mp h z j L R X B D E H T Q A U S Y τ K C Z F V := by
    refine ⟨hn,⟨Nat.cast_nonneg _,by rw [Real.rpow_one]⟩,⟨by rw [Real.rpow_one]⟩,
      hM.1,hM.2.relax hn (by linarith only),
      hMp,
      hh.1,hh.2.relax hn (by linarith only),
      hz.1,hz.2.relax hn (by linarith only),
      hj.1,hj.2.relax hn (by linarith only),
      hL.1,hL.2.relax hn (by linarith only),
      hR.1,hR.2.relax hn (by linarith only),
      hX.1,hX.2.relax hn (by linarith only),
      hB.1,hB.2.relax hn (by linarith only),
      hD.1,hD.2.relax hn (by linarith only),
      hE.1,hE.2.relax hn (by linarith only),
      hH.1,hH.2.relax hn (by linarith only),
      hT.1,hT.2.relax hn (by linarith only),
      hQ.1,hQ.2.relax hn (by linarith only),
      hδ,hd,huA,hlA,hUu,hUl,hpt.count.2,hpt.count.1.relax hn (by linarith only),
      hy,Hi.rpow hp _,Lo.rpow _ _,Hi.rpow hp _,Lo.rpow _ _,Hi.rpow hp _,
      Lo.rpow _ _,Hi.rpow hp _,Lo.rpow _ _,Hi.rpow hp _,Lo.rpow _ _,Hi.rpow hp _,hWu,hm⟩
  exact b.conclude g hnr hf hlog (Real.one_le_rpow hn.one.le (by positivity))
    htau hA hc hbad

set_option maxHeartbeats 2000000 in
theorem core {a : ℝ} (ha : 4/(9*Real.sqrt (Real.exp 1)) < a) (ha' : a < 2/5) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^a < (N.minFac:ℝ) → N.primeFactorsList.length ≤ 3 →
      splitAt N ((N:ℝ)^a) := by
  have hquarter : 1/4 < a := by
    refine lt_trans ?_ ha
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (Real.exp_pos 1).le,Real.exp_one_lt_three]
  have hcrit : 4/9 < a * Real.sqrt (Real.exp 1) := by
    rw [div_mul_eq_div_div, div_lt_iff₀ (by positivity)] at ha
    exact ha
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min
    (show 0 < (1:ℝ)/100000000 by norm_num)
    (show 0 < (a*Real.sqrt (Real.exp 1)-4/9)/100000 by linarith))
  obtain ⟨ht,hc⟩ := lt_min_iff.mp hs'
  obtain ⟨η,hη,hb⟩ := majority (a:=a) (b:=4/9+100000*s) (by linarith)
    (by linarith) (by linarith)
  filter_upwards [eventual_aux hs ht (show 0 < η/4 by positivity),hb,
    abundant (a:=(2/9+48984*s)) (b:=(2/9+48986*s)) (by linarith only [hs,ht]) (by linarith only [hs]) hs,
    abundant (a:=(2/9+48996*s)) (b:=(2/9+48998*s)) (by linarith only [hs,ht]) (by linarith only [hs]) hs,
    abundant (a:=(2/9+19004*s)) (b:=(2/9+19006*s)) (by linarith only [hs,ht]) (by linarith only [hs]) hs,
    abundant (a:=(2/9+19016*s)) (b:=(2/9+19018*s)) (by linarith only [hs,ht]) (by linarith only [hs]) hs,
    abundant (a:=(1/9-140000*s)) (b:=(1/9-139998*s)) (by linarith only [hs,ht]) (by linarith only [hs]) hs]
    with N hn hbad hpa hpb hpr hps hpt
  obtain ⟨hn,hδ,hd,hlog,htau⟩ := hn
  intro hnr hf
  refine finish hn hδ hd ((Lo.rpow _ a).relax hn (by linarith only [ht,hquarter]))
    hlog htau hnr hf ?_ hpa hpb hpr hps hpt
  rw [show 4*(η/4) = η by ring]
  exact hbad

end
end BalogWork

open Filter Green59 in
theorem OMA.solution : type_of% @Green59.green_59.variants.balog := by
  apply BalogWork.reduce_to_three
  intro c hc _
  have h₀ : 4/(9*Real.sqrt (Real.exp 1)) < (2:ℝ)/5 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (Real.exp_pos 1).le,Real.add_one_le_exp 1,Real.sqrt_nonneg (Real.exp 1)]
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hc h₀)
  obtain ⟨hac,ha'⟩ := lt_min_iff.mp ha'
  filter_upwards [BalogWork.core ha ha',eventually_ge_atTop 1] with N h hN
  intro hnr hf
  have hm := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (N:ℝ) by exact_mod_cast hN) hac.le
  obtain ⟨u,v,hu,hv,he,h₁,h₂⟩ := h (hm.trans_lt hnr) hf
  exact ⟨u,v,hu,hv,he,fun p hp => (h₁ p hp).trans hm,fun p hp => (h₂ p hp).trans hm⟩
