import OMAStatements.S_trinomial_closure_of_real_solvable_numbers

-- Reduction trinomial-closure-of-real-solvable-numbers.R1 of Is the closure of the real solvable numbers under real roots of trinomials real closed?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_trinomial_closure_of_real_solvable_numbers_R1

open Function Polynomial OMA.S_trinomial_closure_of_real_solvable_numbers

/-- A condition only on commutators in the group fixing M(i). For each
commutator and each prime p, some pure p-power cycle length is missing
on totally real algebraic numbers. The bound need not be uniform. -/
def H1 : Prop :=
  let A := algebraicClosure ℚ ℂ
  ∀ σ τ : A ≃ₐ[ℚ] A,
    (∀ z : A, z.val.re ∈ M → z.val.im ∈ M → σ z = z) →
    (∀ z : A, z.val.re ∈ M → z.val.im ∈ M → τ z = z) →
    let c := (τ * σ)⁻¹ * (σ * τ)
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ z : A, (∀ f : A →ₐ[ℚ] ℂ, (f z).im = 0) →
      (c ^ (p ^ (k + 1))) z = z → (c ^ (p ^ k)) z = z

/-- Prime angle division on the unit circle. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ z : ℂ, ‖z‖ = 1 →
    (z^p).re ∈ M → (z^p).im ∈ M → z.re ∈ M ∧ z.im ∈ M

/-- A problem over the totally real numbers T, independent of the closure M.
For the indicated signature the real roots can be matched to those of
X^d + X - t with 0 < t < 1. The issue is interpolation over T.
A possible route is the curve of such matchings, symmetric monodromy
of X^d + X, and the totally real point theorem of Moret-Bailly. -/
def H3 : Prop :=
  let A := algebraicClosure ℚ ℂ
  let T : Set ℝ := {r | ∃ z : A, (r : ℂ) = z.val ∧ ∀ f : A →ₐ[ℚ] ℂ, (f z).im = 0}
  ∀ P : ℚ[X], P.Monic → Irreducible P → 5 ≤ P.natDegree →
    (∃ y : ℝ, 0 < y ∧ aeval y P = 0 ∧ ∀ z : ℝ, aeval z P = 0 → z^2 = y^2) →
    ∃ t ∈ T, 0 < t ∧ t < 1 ∧ ∃ g : ℝ[X], (∀ i, g.coeff i ∈ T) ∧
      X ^ P.natDegree + X - C t ∣ (P.map (algebraMap ℚ ℝ)).comp g

/-- The easy inclusion uses algebraicity over the relative algebraic closure. -/
lemma tc_alg {x : ℝ} (hx : x ∈ M) : IsAlgebraic ℚ x := by
  let K := algebraicClosure ℚ ℝ
  have hK : M ≤ K.toSubfield := by
    refine sInf_le (show L ⊆ K.toSubfield ∧ TrinomialClosed K.toSubfield from ⟨?_, ?_⟩)
    · exact fun _ hu => mem_algebraicClosure_iff.mpr hu.1
    intro a ha b hb n hn y hy
    have h : IsAlgebraic K y := by
      refine ⟨X ^ n + C (⟨a, ha⟩ : K) * X + C (⟨b, hb⟩ : K), ?_, ?_⟩
      · intro he
        have hne : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        have hh := congrArg (fun p : K[X] => p.coeff n) he
        simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, hne, Ne.symm hn1] at hh
      · simpa using hy
    let : Algebra.IsAlgebraic ℚ K :=
      ⟨fun z => (isAlgebraic_algebraMap_iff (algebraMap K ℝ).injective).mp
        (mem_algebraicClosure_iff.mp z.property)⟩
    exact mem_algebraicClosure_iff.mpr (h.isIntegral.trans_isAlgebraic (R := ℚ))
  exact mem_algebraicClosure_iff.mp (hK hx)

lemma tc_closed : TrinomialClosed M := by
  intro a ha b hb n hn x hx
  refine Subfield.mem_sInf.mpr ?_
  intro K hK
  exact hK.2 a (Subfield.mem_sInf.mp ha K hK) b (Subfield.mem_sInf.mp hb K hK) n hn x hx

lemma tc_sq {x : ℝ} (h : x ^ 2 ∈ M) : x ∈ M :=
  tc_closed 0 (M.zero_mem) _ (M.neg_mem h) 2 le_rfl x (by ring)

/-- Translate the variable by a third of the quadratic coefficient. -/
lemma tc_cubic {a b c x : ℝ} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hx : x ^ 3 + a * x ^ 2 + b * x + c = 0) : x ∈ M := by
  have h3 : (3 : ℝ) ∈ M := by exact_mod_cast natCast_mem M 3
  have h27 : (27 : ℝ) ∈ M := by exact_mod_cast natCast_mem M 27
  have h2 : (2 : ℝ) ∈ M := by exact_mod_cast natCast_mem M 2
  have h := tc_closed (b - a^2 / 3) (M.sub_mem hb (M.div_mem (M.pow_mem ha _) h3))
    (c - a * b / 3 + 2 * a^3 / 27)
    (M.add_mem (M.sub_mem hc (M.div_mem (M.mul_mem ha hb) h3))
      (M.div_mem (M.mul_mem h2 (M.pow_mem ha _)) h27))
    3 (by decide) (x + a / 3) (by linear_combination hx)
  simpa using M.sub_mem h (M.div_mem ha h3)

lemma tc_positive {a b c : ℝ} (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ w^3 + a*w^2 + b*w + -c = 0 := by
  let f := fun w : ℝ => w^3 + a*w^2 + b*w + -c
  let t := 1 + |a| + |b| + c
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg a,abs_nonneg b]
  have ht0 : 0 ≤ t := by linarith
  have h0 : f 0 < 0 := by simpa [f] using hc
  have h1 : 0 ≤ f t := by
    have h : |b| + c ≤ t + a := by
      dsimp [t]
      linarith [neg_le_abs a]
    have ht2 : t ≤ t^2 := by nlinarith
    have ha := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    have hb := mul_le_mul_of_nonneg_left ht2 (abs_nonneg b)
    have hc' := mul_le_mul_of_nonneg_left (ht.trans ht2) hc.le
    have hbb := mul_le_mul_of_nonneg_right (neg_le_abs b) ht0
    dsimp [f]
    linarith
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc ht0
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show 0 ∈ Set.Icc (f 0) (f t) from ⟨h0.le,h1⟩)
  exact ⟨w, lt_of_le_of_ne hw.1 (fun hh => h0.ne (hh.symm ▸ he)), he⟩

lemma tc_quad {a b x : ℝ} (ha : a ∈ M) (hb : b ∈ M)
    (hx : x^2 + a*x + b = 0) : x ∈ M := tc_closed a ha b hb 2 le_rfl x hx

/-- Ferrari factorization. The positive resolvent root lets us complete two real squares. -/
lemma tc_depressed {a b c x : ℝ} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hx : x^4 + a*x^2 + b*x + c = 0) : x ∈ M := by
  by_cases h : b = 0
  · subst b
    exact tc_sq (tc_quad ha hc (by linear_combination hx))
  have h2 : (2 : ℝ) ∈ M := ofNat_mem M 2
  have h4 : (4 : ℝ) ∈ M := ofNat_mem M 4
  obtain ⟨w,hw,he⟩ := tc_positive (a := 2*a) (b := a^2-4*c) (sq_pos_of_ne_zero h)
  have hm := tc_cubic (M.mul_mem h2 ha) (M.sub_mem (M.pow_mem ha 2) (M.mul_mem h4 hc))
    (M.neg_mem (M.pow_mem hb 2)) he
  let s := Real.sqrt w
  have hs : s^2 = w := Real.sq_sqrt hw.le
  have hsp : 0 < s := Real.sqrt_pos.mpr hw
  have sm : s ∈ M := tc_sq (hs.symm ▸ hm)
  let u := (w+a)/2
  let v := -b/(2*s)
  have um : u ∈ M := M.div_mem (M.add_mem hm ha) h2
  have vm : v ∈ M := M.div_mem (M.neg_mem hb) (M.mul_mem h2 sm)
  have hvs : v * (2*s) = -b := div_mul_cancel₀ _ (by positivity)
  have huv : u^2 - v^2 = c := by
    apply mul_left_cancel₀ (show 4*w ≠ 0 by positivity)
    have hv : 4*w*v^2 = b^2 := by
      rw [← hs]
      linear_combination (v * (2*s) - b) * hvs
    dsimp [u]
    linear_combination he - hv
  have hh : (x^2 + u)^2 = (s*x + v)^2 := by
    have hu : 2*u = w+a := by dsimp [u]; ring
    linear_combination hx + huv + x^2 * hu - x^2 * hs - x * hvs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh | hh
  · exact tc_quad (M.neg_mem sm) (M.sub_mem um vm) (by linear_combination hh)
  · exact tc_quad sm (M.add_mem um vm) (by linear_combination hh)

lemma tc_quartic {a b c d x : ℝ} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M)
    (hx : x^4 + a*x^3 + b*x^2 + c*x + d = 0) : x ∈ M := by
  have h : x + a/4 ∈ M := by
    refine tc_depressed (a := b - 3*a^2/8) (b := c - a*b/2 + a^3/8)
      (c := d - a*c/4 + a^2*b/16 - 3*a^4/256) ?_ ?_ ?_ (by linear_combination hx)
    all_goals
      repeat'
        first
        | assumption
        | exact ofNat_mem M _
        | apply M.sub_mem
        | apply M.add_mem
        | apply M.neg_mem
        | apply M.div_mem
        | apply M.mul_mem
        | apply M.pow_mem
  simpa using M.sub_mem h (M.div_mem ha (ofNat_mem M 4))

lemma tc_low {y : ℝ} (hy : IsAlgebraic ℚ y) (hd : (minpoly ℚ y).natDegree < 5) :
    y ∈ M := by
  let f := minpoly ℚ y
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hy.isIntegral
  change f.natDegree < 5 at hd
  have h := minpoly.aeval ℚ y
  change aeval y f = 0 at h
  rw [aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hy.isIntegral).coeff_natDegree] at h
  have hm : ∀ i, (f.coeff i : ℝ) ∈ M := fun i => SubfieldClass.ratCast_mem M _
  interval_cases hdeg : f.natDegree
  · simp [Rat.smul_def] at h
    have hh : y = -(f.coeff 0 : ℝ) := by linarith
    exact hh.symm ▸ M.neg_mem (hm 0)
  · simp [Finset.sum_range_succ, Rat.smul_def] at h
    exact tc_quad (hm 1) (hm 0) (by linarith)
  · simp [Finset.sum_range_succ, Rat.smul_def] at h
    exact tc_cubic (hm 2) (hm 1) (hm 0) (by linarith)
  · simp [Finset.sum_range_succ, Rat.smul_def] at h
    exact tc_quartic (hm 3) (hm 2) (hm 1) (hm 0) (by linarith)

lemma tc_galois : IsGalois ℚ (algebraicClosure ℚ ℂ) := by
  let : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  let : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  let : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  let : Normal ℚ (algebraicClosure ℚ ℂ) := ⟨fun _ => IsAlgClosed.splits _⟩
  exact IsGalois.mk

/-- Point stabilizers are clopen in the Krull topology. -/
lemma tc_clopen {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A] (x : A) :
    IsClopen {σ : A ≃ₐ[ℚ] A | σ x = x} := by
  let F := IntermediateField.adjoin ℚ ({x} : Set A)
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  have h : {σ : A ≃ₐ[ℚ] A | σ x = x} = (F.fixingSubgroup : Set (A ≃ₐ[ℚ] A)) := by
    ext σ
    change σ x = x ↔ σ ∈ F.fixingSubgroup
    rw [F.mem_fixingSubgroup_iff]
    refine ⟨fun hx y hy => ?_, fun h => h x (IntermediateField.mem_adjoin_simple_self ℚ x)⟩
    refine IntermediateField.adjoin_induction ℚ (p := fun a _ => σ a = a)
      ?_ σ.commutes ?_ ?_ ?_ hy
    · simpa using hx
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
    · intro a _ ha
      rw [map_inv₀, ha]
    · intro a b _ _ ha hb
      rw [map_mul, ha, hb]
  rw [h]
  exact ⟨F.fixingSubgroup_isClosed, F.fixingSubgroup_isOpen⟩

/-- If the p-parts of all periods are bounded, lower the bound by one.
A failure gives a point moved by every permissible power. For any finite
set, multiply the prime-to-p periods and take the corresponding power.
Compactness would then give a nontrivial action of order p. -/
lemma tc_descent {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (S : Set A) (σ : A ≃ₐ[ℚ] A) (p : ℕ) (hp : p.Prime)
    (ht : ∀ τ : A ≃ₐ[ℚ] A, (∀ x ∈ S, (τ ^ p) x = x) → ∀ x ∈ S, τ x = x)
    (k : ℕ) (hk : ∀ x ∈ S, ∃ n : ℕ, ¬p ∣ n ∧ (σ ^ (p ^ k * n)) x = x) :
    ∀ x ∈ S, ∃ n : ℕ, ¬p ∣ n ∧ (σ ^ n) x = x := by
  classical
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    by_contra! bad
    obtain ⟨z, hz, hbad⟩ := bad
    let t : S → Set (A ≃ₐ[ℚ] A) := fun x => {τ | (τ ^ p) x.val = x.val}
    have hclosed : ∀ x, IsClosed (t x) := fun x =>
      (tc_clopen x.val).1.preimage (continuous_pow p)
    have hc : IsCompact {τ : A ≃ₐ[ℚ] A | τ z ≠ z} :=
      (tc_clopen z).2.isClosed_compl.isCompact
    obtain ⟨τ, hτ, hτp⟩ := hc.inter_iInter_nonempty t hclosed (by
      intro u
      choose n hn hfix using fun x : S => hk x.val x.property
      let N := ∏ x ∈ u, n x
      have hN : ¬p ∣ N := by
        exact fun hd => ((hp.prime.dvd_finsetProd_iff n).mp hd).elim fun x h => hn x h.2
      refine ⟨σ ^ (p ^ k * N), hbad N hN, ?_⟩
      refine Set.mem_iInter₂.mpr fun x hx => ?_
      change ((σ ^ (p ^ k * N)) ^ p) x.val = x.val
      obtain ⟨m, hm⟩ := (show n x ∣ N from Finset.dvd_prod_of_mem n hx)
      rw [← pow_mul, hm, show p ^ k * (n x * m) * p = p ^ (k + 1) * n x * m by ring,
        pow_mul, AlgEquiv.coe_pow]
      exact Function.iterate_fixed (hfix x) m)
    exact hτ (ht τ (fun x hx => Set.mem_iInter.mp hτp ⟨x,hx⟩) z hz)

lemma tc_rigid {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (S : Set A) (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ p : ℕ, p.Prime → ∀ τ : A ≃ₐ[ℚ] A, (∀ x ∈ S, (τ ^ p) x = x) → ∀ x ∈ S, τ x = x)
    (hb : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x ∈ S, ∃ n : ℕ, ¬p ∣ n ∧ (σ ^ (p ^ k * n)) x = x)
    (x : A) (hx : x ∈ S) : σ x = x := by
  have hper : Function.minimalPeriod σ x = 1 := by
    by_contra bad
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd bad
    obtain ⟨k,hk⟩ := hb p hp
    obtain ⟨n, hn, hn'⟩ := tc_descent S σ p hp (ht p hp) k hk x hx
    rw [AlgEquiv.coe_pow] at hn'
    exact hn (dvd_trans hd (Function.IsPeriodicPt.minimalPeriod_dvd
      (show Function.IsPeriodicPt σ n x from hn')))
  have hh := Function.isPeriodicPt_minimalPeriod σ x
  rw [hper] at hh
  exact hh

lemma tc_period {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (σ : A ≃ₐ[ℚ] A) (y : A) : ∃ d : ℕ, 0 < d ∧ (σ ^ d) y = y := by
  let p := minpoly ℚ y
  have hp : p ≠ 0 :=
    minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral
  have h : ∀ n : ℕ, (σ ^ n) y ∈ p.rootSet A := by
    intro n
    refine mem_rootSet.mpr ⟨hp, ?_⟩
    change aeval ((σ ^ n).toAlgHom y) p = 0
    rw [aeval_algHom_apply, show aeval y p = 0 from minpoly.aeval ℚ y, map_zero]
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(σ ^ n) y, h n⟩ : p.rootSet A))
  have H : ∀ i j : ℕ, i < j → (σ ^ i) y = (σ ^ j) y →
      ∃ d : ℕ, 0 < d ∧ (σ ^ d) y = y := by
    intro a b hab heq
    refine ⟨b-a, by omega, (σ ^ a).injective ?_⟩
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, heq]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact H i j hlt (congrArg Subtype.val he)
  · exact H j i hgt (congrArg Subtype.val he.symm)

/-- From a gap at p, obtain a period prime to p. The polynomial of the
orbit under the p-th power has totally real coefficients. Fixing them
forces the original map to send the point somewhere in that orbit. -/
lemma tc_cycle {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (τ : A ≃ₐ[ℚ] A) {p : ℕ} (hp : p.Prime)
    (hgap : ∀ a : A, (∀ f : A →ₐ[ℚ] ℂ, (f a).im = 0) → (τ ^ p) a = a → τ a = a)
    (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) :
    ∃ n : ℕ, ¬p ∣ n ∧ (τ ^ n) x = x := by
  let w := τ ^ p
  obtain ⟨d,hd,he⟩ := tc_period w x
  let g : ℕ → A[X] := fun i => X - C ((w ^ i) x)
  let q := ∏ i ∈ Finset.range d, g i
  have hq : q.map w.toRingEquiv.toRingHom = q := by
    have shift : (∏ i ∈ Finset.range d, g (i+1)) * g 0 = q * g d :=
      (Finset.prod_range_succ' g d).symm.trans (Finset.prod_range_succ g d)
    have h0 : g d = g 0 := by simp only [g, he, pow_zero, AlgEquiv.one_apply]
    rw [h0] at shift
    have hn : g 0 ≠ 0 := X_sub_C_ne_zero _
    refine Eq.trans (Polynomial.map_prod _ _ _) (Eq.trans ?_ (mul_right_cancel₀ hn shift))
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [g]
    rw [Polynomial.map_sub, map_X, map_C, pow_succ', AlgEquiv.mul_apply]
    rfl
  have ht : ∀ j : ℕ, ∀ f : A →ₐ[ℚ] ℂ, (f (q.coeff j)).im = 0 := by
    intro j f
    let e := f.toRingHom
    have hc : (q.map e).map (starRingEnd ℂ) = q.map e := by
      dsimp [q]
      rw [Polynomial.map_prod, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [g]
      rw [Polynomial.map_sub, map_X, map_C, Polynomial.map_sub, map_X, map_C]
      have hi : starRingEnd ℂ (e ((w ^ i) x)) = e ((w ^ i) x) :=
        Complex.conj_eq_iff_im.mpr (hx (f.comp (w ^ i).toAlgHom))
      rw [hi]
    apply Complex.conj_eq_iff_im.mp
    change starRingEnd ℂ (e (q.coeff j)) = e (q.coeff j)
    rw [← coeff_map, ← coeff_map, hc]
  have hτ : q.map τ.toRingEquiv.toRingHom = q := by
    ext j
    rw [coeff_map]
    apply hgap _ (ht j)
    exact (coeff_map (p := q) w.toRingEquiv.toRingHom j).symm.trans
      (congrArg (fun r : A[X] => r.coeff j) hq)
  have hxq : q.eval x = 0 := by
    dsimp [q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hd) (by simp [g])
  have hyq : q.eval (τ x) = 0 := by
    have h := Polynomial.eval_map_apply (p := q) τ.toRingEquiv.toRingHom x
    rw [hτ, hxq, map_zero] at h
    exact h
  dsimp [q] at hyq
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hyq
  obtain ⟨i,_,hi⟩ := hyq
  simp only [g, eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  change τ x = ((τ ^ p) ^ i) x at hi
  rw [← pow_mul] at hi
  by_cases h : p*i = 0
  · rw [h, pow_zero, AlgEquiv.one_apply] at hi
    exact ⟨1, hp.not_dvd_one, by simpa using hi⟩
  have hev : p*i - 1 + 1 = p*i := by omega
  refine ⟨p*i-1, ?_, τ.injective ?_⟩
  · intro hdiv
    have hsum : p ∣ p*i - 1 + 1 := hev.symm ▸ dvd_mul_right p i
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdiv).mpr hsum)
  · rw [← AlgEquiv.mul_apply, ← pow_succ', hev, hi]

lemma tc_nontrivial_q {G : Type} [Group G] (H : Subgroup G) [H.Normal] (h : H ≠ ⊤) :
    Nontrivial (G ⧸ H) := by
  have h' : ∃ g : G, g ∉ H := by
    by_contra! he
    exact h (top_unique fun g _ => he g)
  obtain ⟨g,hg⟩ := h'
  exact ⟨⟨↑g,1,fun e => hg ((QuotientGroup.eq_one_iff g).mp e)⟩⟩

/-- A nontrivial finite abelian quotient has a quotient of prime order. -/
lemma tc_quotient {G : Type} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] (h : H ≠ ⊤)
    (hc : ∀ a b : G, (b*a)⁻¹ * (a*b) ∈ H) :
    ∃ U : Subgroup G, H ≤ U ∧ U.Normal ∧ U.index.Prime := by
  have hn : H.Normal := by
    refine ⟨fun n hmem g => ?_⟩
    have he := H.mul_mem hmem (hc n g⁻¹)
    convert he using 1
    group
  have hcomm : ∀ x y : G ⧸ H, x*y = y*x := by
    intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective H y
    rw [← map_mul, ← map_mul]
    exact (QuotientGroup.eq.mpr (hc a b)).symm
  let : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hcomm }
  have : Nontrivial (G ⧸ H) := tc_nontrivial_q H h
  obtain ⟨V,hV⟩ := IsCoatomic.exists_coatom (Subgroup (G ⧸ H))
  have : Nontrivial ((G ⧸ H) ⧸ V) := tc_nontrivial_q V hV.1
  have hsimple : IsSimpleGroup ((G ⧸ H) ⧸ V) := by
    refine ⟨fun W _ => ?_⟩
    let f := QuotientGroup.mk' V
    have hj := Subgroup.comap_injective (QuotientGroup.mk'_surjective V)
    have hl : V ≤ W.comap f := (QuotientGroup.ker_mk' V).symm.le.trans (f.ker_le_comap W)
    rcases hl.eq_or_lt with hh|hh
    · left
      apply hj
      exact hh.symm.trans (QuotientGroup.ker_mk' V).symm
    · right
      apply hj
      rw [Subgroup.comap_top]
      exact hV.2 _ hh
  let f := QuotientGroup.mk' H
  refine ⟨V.comap f, ?_, inferInstance, ?_⟩
  · exact (QuotientGroup.ker_mk' H).symm.le.trans (f.ker_le_comap V)
  · rw [V.index_comap_of_surjective (QuotientGroup.mk'_surjective H), Subgroup.index_eq_card]
    exact IsSimpleGroup.prime_card

lemma tc_orb_finite {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (G : Subgroup (A ≃ₐ[ℚ] A)) (x : A) : (MulAction.orbit G x).Finite := by
  have hy := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  refine ((minpoly ℚ x).rootSet_finite A).subset ?_
  rintro y ⟨g,rfl⟩
  refine mem_rootSet.mpr ⟨minpoly.ne_zero hy, ?_⟩
  change aeval (g.val.toAlgHom x) (minpoly ℚ x) = 0
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

/-- Form the polynomial of the orbit under U. Some coefficient is moved
by any chosen element outside U, since the translated orbit is disjoint. -/
lemma tc_orb_coeff {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (G : Subgroup (A ≃ₐ[ℚ] A)) (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0)
    (U : Subgroup G) (hle : MulAction.stabilizer G x ≤ U)
    (τ : G) (hτ : τ ∉ U) :
    ∃ y : A, (∀ f : A →ₐ[ℚ] ℂ, (f y).im = 0) ∧ τ.val y ≠ y ∧
      ∀ g ∈ U, g.val y = y := by
  classical
  have hf : (MulAction.orbit U x).Finite :=
    (tc_orb_finite G x).subset (by rintro y ⟨g,rfl⟩; exact ⟨g.val,rfl⟩)
  let S := hf.toFinset
  let q : A[X] := ∏ a ∈ S, (X - C a)
  have hperm (g : G) (hg : g ∈ U) (a : A) (ha : a ∈ S) : g.val a ∈ S := by
    obtain ⟨u,rfl⟩ := MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp ha)
    exact hf.mem_toFinset.mpr ⟨(⟨g,hg⟩ : U) * u,rfl⟩
  have hq (g : G) (hg : g ∈ U) : q.map g.val.toRingEquiv.toRingHom = q := by
    rw [show q = ∏ a ∈ S, (X - C a) from rfl, Polynomial.map_prod]
    refine Finset.prod_bij (fun a _ => g.val a) (hperm g hg)
      (fun a _ b _ h => g.val.injective h) ?_ ?_
    · intro b hb
      exact ⟨_, hperm g⁻¹ (U.inv_mem hg) b hb, g.val.apply_symm_apply b⟩
    · intro a _
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
  have ht : ∀ j : ℕ, ∀ f : A →ₐ[ℚ] ℂ, (f (q.coeff j)).im = 0 := by
    intro j f
    let e := f.toRingHom
    have hc : (q.map e).map (starRingEnd ℂ) = q.map e := by
      dsimp [q]
      rw [Polynomial.map_prod, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun a ha => ?_
      obtain ⟨u,rfl⟩ := MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp ha)
      rw [Polynomial.map_sub, map_X, map_C, Polynomial.map_sub, map_X, map_C]
      have hi : starRingEnd ℂ (e (u • x)) = e (u • x) :=
        Complex.conj_eq_iff_im.mpr (hx (f.comp u.val.val.toAlgHom))
      rw [hi]
    apply Complex.conj_eq_iff_im.mp
    change starRingEnd ℂ (e (q.coeff j)) = e (q.coeff j)
    rw [← coeff_map, ← coeff_map, hc]
  have hne : ∃ i : ℕ, τ.val (q.coeff i) ≠ q.coeff i := by
    by_contra! h
    have hh : q.map τ.val.toRingEquiv.toRingHom = q := by
      ext i
      rw [coeff_map]
      exact h i
    have hxq : q.eval x = 0 := by
      dsimp [q]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (hf.mem_toFinset.mpr (MulAction.mem_orbit_self x))
        (by simp)
    have hyq := Polynomial.eval_map_apply (p := q) τ.val.toRingEquiv.toRingHom x
    rw [hh,hxq,map_zero] at hyq
    dsimp [q] at hyq
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hyq
    obtain ⟨a,ha,he⟩ := hyq
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at he
    obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp ha)
    have heq : u.val • x = τ • x := hu.trans he.symm
    have hs : u.val⁻¹ * τ ∈ MulAction.stabilizer G x :=
      MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, ← heq, inv_smul_smul])
    exact hτ (by simpa using U.mul_mem u.property (hle hs))
  obtain ⟨i,hi⟩ := hne
  refine ⟨q.coeff i, ht i, hi, fun g hg => ?_⟩
  exact (coeff_map (p := q) g.val.toRingEquiv.toRingHom i).symm.trans
    (congrArg (fun r : A[X] => r.coeff i) (hq g hg))

/-- Once commutators act trivially on a totally real element, a nontrivial
orbit would yield a totally real prime cycle on which every group element
acts by a translation. -/
lemma tc_prime_action {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (G : Subgroup (A ≃ₐ[ℚ] A)) (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0)
    (hc : ∀ a b : G, ((b * a)⁻¹ * (a * b)).val x = x)
    (hne : ∃ g : G, g.val x ≠ x) :
    ∃ (p : ℕ) (τ : G) (y : A), p.Prime ∧ (∀ f : A →ₐ[ℚ] ℂ, (f y).im = 0) ∧
      τ.val y ≠ y ∧ (τ.val ^ p) y = y ∧
      ∀ g : G, ∃ n : ℕ, ∀ j : ℕ, g.val ((τ.val ^ j) y) = (τ.val ^ n) ((τ.val ^ j) y) := by
  let H := MulAction.stabilizer G x
  have hnt : H ≠ ⊤ := by
    obtain ⟨g,hg⟩ := hne
    exact fun h => hg (show g ∈ H by rw [h]; trivial)
  have : Finite (G ⧸ H) := by
    have : Finite (MulAction.orbit G x) := tc_orb_finite G x
    exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G x)
  obtain ⟨U,hle,hn,hp⟩ := tc_quotient H hnt hc
  let p := U.index
  have hcard : Nat.card (G ⧸ U) = p := rfl
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (G ⧸ U) := Nat.finite_of_card_ne_zero (hcard.symm ▸ hp.ne_zero)
  have : IsCyclic (G ⧸ U) := isCyclic_of_prime_card hcard
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α := G ⧸ U)
  obtain ⟨τ,rfl⟩ := QuotientGroup.mk'_surjective U u
  let f := QuotientGroup.mk' U
  have hs : ∀ g : G, ∃ n : ℕ, (f τ)^n = f g := fun g =>
    (Submonoid.mem_powers_iff _ _).mp (hu (f g))
  have hτ : τ ∉ U := by
    intro h
    have e : f τ = 1 := (QuotientGroup.eq_one_iff _).mpr h
    apply hp.ne_one
    refine Subgroup.index_eq_one.mpr (top_unique fun g _ => ?_)
    obtain ⟨n,he⟩ := hs g
    rw [e,one_pow] at he
    exact (QuotientGroup.eq_one_iff _).mp he.symm
  obtain ⟨y,hy,hyne,hyfix⟩ := tc_orb_coeff G x hx U hle τ hτ
  refine ⟨p,τ,y,hp,hy,hyne,?_,?_⟩
  · have htp : τ ^ p ∈ U := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f (τ^p) = 1
      rw [map_pow, ← hcard, pow_card_eq_one']
    exact (G.coe_pow τ p) ▸ hyfix _ htp
  intro g
  obtain ⟨n,he⟩ := hs g
  refine ⟨n, fun j => ?_⟩
  have heq : f (τ^n * τ^j) = f (g * τ^j) := by rw [map_mul, map_pow, he, map_mul]
  have he' := hyfix _ (QuotientGroup.eq.mp heq)
  have hact : (τ^n * τ^j) • y = (g * τ^j) • y := by
    apply (MulAction.injective ((τ^n * τ^j)⁻¹))
    dsimp only
    rw [inv_smul_smul, ← mul_smul]
    exact he'.symm
  change (τ^n * τ^j).val y = (g * τ^j).val y at hact
  simpa only [Subgroup.coe_mul, Subgroup.coe_pow, AlgEquiv.mul_apply] using hact.symm

lemma tc_cube_circle {z : ℂ} (hu : ‖z‖ = 1)
    (hr : (z^3).re ∈ M) (hi : (z^3).im ∈ M) : z.re ∈ M ∧ z.im ∈ M := by
  have h := Complex.sq_norm z
  rw [hu, one_pow, Complex.normSq_apply] at h
  have h3 : (3 : ℝ) ∈ M := ofNat_mem M 3
  have h4 : (4 : ℝ) ∈ M := ofNat_mem M 4
  constructor
  · refine tc_cubic M.zero_mem (M.div_mem (M.neg_mem h3) h4)
      (M.div_mem (M.neg_mem hr) h4) ?_
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination -3/4 * z.re * h
  · refine tc_cubic M.zero_mem (M.div_mem (M.neg_mem h3) h4) (M.div_mem hi h4) ?_
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination -3/4 * z.im * h

lemma tc_complex_field :
    ∃ F : IntermediateField ℚ (algebraicClosure ℚ ℂ),
      ∀ z : algebraicClosure ℚ ℂ, z ∈ F ↔ z.val.re ∈ M ∧ z.val.im ∈ M := by
  let K : Subfield ℂ := {
    carrier := {z | z.re ∈ M ∧ z.im ∈ M}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by
      rintro z w ⟨hz,hi⟩ ⟨hw,hj⟩
      exact ⟨M.add_mem hz hw, M.add_mem hi hj⟩
    neg_mem' := by
      rintro z ⟨hz,hi⟩
      exact ⟨M.neg_mem hz, M.neg_mem hi⟩
    mul_mem' := by
      rintro z w ⟨hz,hi⟩ ⟨hw,hj⟩
      exact ⟨M.sub_mem (M.mul_mem hz hw) (M.mul_mem hi hj),
        M.add_mem (M.mul_mem hz hj) (M.mul_mem hi hw)⟩
    inv_mem' := by
      rintro z ⟨hz,hi⟩
      have h : Complex.normSq z ∈ M := M.add_mem (M.mul_mem hz hz) (M.mul_mem hi hi)
      change z⁻¹.re ∈ M ∧ z⁻¹.im ∈ M
      rw [Complex.inv_re, Complex.inv_im]
      exact ⟨M.div_mem hz h, M.div_mem (M.neg_mem hi) h⟩
  }
  exact ⟨(K.comap (algebraicClosure ℚ ℂ).val.toRingHom).toIntermediateField
    (fun q => by simp [SubfieldClass.ratCast_mem]), fun _ => Iff.rfl⟩

lemma tc_fixed {A : Type} [Field A] [Algebra ℚ A] [IsGalois ℚ A]
    (F : IntermediateField ℚ A) (x : A) (hx : ∀ g : F.fixingSubgroup, g.val x = x) :
    x ∈ F := by
  have h : x ∈ (⊥ : IntermediateField F A) := by
    refine (InfiniteGalois.mem_bot_iff_fixed x).mpr fun φ => ?_
    exact hx ⟨φ.restrictScalars ℚ, (F.mem_fixingSubgroup_iff _).mpr
      (fun y hy => φ.commutes (⟨y,hy⟩ : F))⟩
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp h
  exact hy ▸ y.property

lemma tc_angle (h2 : H2) (F : IntermediateField ℚ (algebraicClosure ℚ ℂ))
    (hF : ∀ z, z ∈ F ↔ z.val.re ∈ M ∧ z.val.im ∈ M)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (z : algebraicClosure ℚ ℂ) (hz : ‖z.val‖ = 1) (hf : z^p ∈ F) : z ∈ F := by
  have he := (hF _).mp hf
  change (((z.val)^p).re ∈ M ∧ ((z.val)^p).im ∈ M) at he
  apply (hF _).mpr
  by_cases h : 5 ≤ p
  · exact h2 p hp h _ hz he.1 he.2
  have h4 : p ≠ 4 := by intro e; subst p; norm_num at hp
  have h3 : p = 3 := by omega
  subst p
  exact tc_cube_circle hz he.1 he.2

lemma tc_norm {z : ℂ} (h : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ := by
  have hn : z ≠ 0 := by intro e; simp [e] at h
  apply (mul_eq_one_iff_eq_inv₀ hn).mp
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma tc_on_circle {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    (τ : A ≃ₐ[ℚ] A) {p : ℕ}
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (τ ^ p) x = x)
    (hi : ∀ i : A, i^2 = -1 → τ i = i)
    (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, ‖f x‖ = 1) : (τ ^ p) x = x := by
  obtain ⟨i,he⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (show 0 < 2 by decide)
  have hn : i ≠ 0 := by intro e; simp [e] at he
  have hra := ht (x+x⁻¹) (by
    intro f
    apply Complex.conj_eq_iff_im.mp
    rw [map_add, map_inv₀, map_add, map_inv₀, tc_norm (hx f), inv_inv, add_comm])
  have him := ht ((x-x⁻¹)/i) (by
    intro f
    have hc : starRingEnd ℂ (f i) = -(f i) := by
      have hz : (f i)^2 = -1 := by rw [← map_pow, he, map_neg, map_one]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans Complex.I_sq.symm) with e|e <;> simp [e]
    apply Complex.conj_eq_iff_im.mp
    rw [map_div₀, map_sub, map_inv₀, map_div₀, map_sub, map_inv₀, tc_norm (hx f),
      inv_inv, hc, div_neg_eq_neg_div, ← neg_div, neg_sub])
  have hei : (τ ^ p) i = i := by rw [AlgEquiv.coe_pow]; exact iterate_fixed (hi i he) p
  rw [map_div₀, hei, div_left_inj' hn, map_sub] at him
  rw [map_add] at hra
  apply mul_left_cancel₀ (two_ne_zero (α := A))
  linear_combination hra + him

lemma tc_fix_mu {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    {p : ℕ} (hp : p.Prime) (τ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, ‖f x‖ = 1) → (τ ^ p) x = x)
    (z : A) (hz : z^p = 1) : τ z = z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A p
  obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one (show (τ ζ)^p = 1 by
    rw [← map_pow, hζ.pow_eq_one, map_one])
  have hpow : ∀ n : ℕ, (τ ^ n) ζ = ζ^(a^n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ← ha, ← pow_mul, pow_succ']
  have hc : (τ ^ p) ζ = ζ := ht ζ fun f =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.pow_eq_one, map_one]) hp.ne_zero
  have hmod : a ^ p % p = a % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp
    (by rw [Nat.cast_pow, ZMod.pow_card])
  have red : ∀ n, ζ^(n % p) = ζ^n := fun n => by rw [hζ.eq_orderOf, pow_mod_orderOf]
  rw [hpow, ← red (a^p), hmod, red, ha] at hc
  obtain ⟨j,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow,hc]

/-- A unit circle eigenvector with a nontrivial p-th root eigenvalue would
have a p-th root on which the action fails to have order dividing p. -/
lemma tc_eigen {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (τ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, ‖f x‖ = 1) → (τ ^ p) x = x)
    {x z : A} (hx : x ≠ 0) (hu : ∀ f : A →ₐ[ℚ] ℂ, ‖f x‖ = 1)
    (he : τ x = z*x) (hz : z^p = 1) : z = 1 := by
  obtain ⟨t, htp⟩ := IsAlgClosed.exists_pow_nat_eq x hp.pos
  have htn : t ≠ 0 := by intro e; rw [← htp, e, zero_pow hp.ne_zero] at hx; exact hx rfl
  have htfix : (τ ^ p) t = t := ht t fun f => by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp
    rw [← norm_pow, ← map_pow, htp, hu, one_pow]
  let a := τ t / t
  have ha : a^p = z := by
    dsimp [a]
    rw [div_pow, ← map_pow, htp, he, mul_div_cancel_right₀ _ hx]
  have han : a ≠ 0 := div_ne_zero ((_root_.map_ne_zero τ).mpr htn) htn
  let b := τ a / a
  have hb : b^p = 1 := by
    dsimp [b]
    rw [div_pow, ← map_pow, ha, tc_fix_mu hp τ ht z hz, div_self]
    exact fun e => han (pow_eq_zero_iff hp.ne_zero |>.mp (ha.trans e))
  have hbfix := tc_fix_mu hp τ ht b hb
  have hat : τ a = b*a := (div_mul_cancel₀ _ han).symm
  have htt : τ t = a*t := (div_mul_cancel₀ _ htn).symm
  have hpow : ∀ n : ℕ, (τ ^ n) t = t * a^n * b^(n.choose 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_mul, map_pow, map_pow, htt, hat,
        hbfix, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_pow, pow_succ]
      ring
  obtain ⟨m,hm⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) hp2
  rw [hpow, ha, hm, pow_mul, hb, one_pow, mul_one] at htfix
  exact mul_left_cancel₀ htn (htfix.trans (mul_one t).symm)

/-- Fourier inversion on a prime cycle detects a nonconstant orbit. -/
lemma tc_fourier {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    {p : ℕ} (hp : p.Prime) (τ : A ≃ₐ[ℚ] A) {x : A} (hx : τ x ≠ x) :
    ∃ z : A, z^p = 1 ∧ z ≠ 1 ∧
      (∑ j ∈ Finset.range p, (τ ^ j) x * z^j) ≠ 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A p
  let F := fun i : ℕ => ∑ j ∈ Finset.range p, (τ ^ j) x * (ζ^i)^j
  have inv : ∀ k < p, (∑ i ∈ Finset.range p, F i * ((ζ^i)^k)⁻¹) = (τ ^ k) x * p := by
    intro k hk
    simp only [F, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hi (j : ℕ) : (∑ i ∈ Finset.range p, (τ ^ j) x * (ζ^i)^j * ((ζ^i)^k)⁻¹) =
        (τ ^ j) x * ∑ i ∈ Finset.range p, (ζ^j / ζ^k)^i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, div_eq_mul_inv, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm j i, Nat.mul_comm k i]
    simp_rw [hi]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · have hn := pow_ne_zero k (hζ.ne_zero hp.ne_zero)
      simp [div_self hn]
    · intro j hj hjk
      have hne : ζ^j / ζ^k ≠ 1 :=
        fun h => hjk (hζ.pow_inj (Finset.mem_range.mp hj) hk
          ((div_eq_one_iff_eq (pow_ne_zero k (hζ.ne_zero hp.ne_zero))).mp h))
      have he : (ζ^j / ζ^k)^p = 1 := by
        rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j p, Nat.mul_comm k p, pow_mul,
          pow_mul, hζ.pow_eq_one, one_pow, one_pow, div_one]
      have hg := geom_sum_mul (ζ^j / ζ^k) p
      rw [he, sub_self] at hg
      rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne), mul_zero]
  by_contra! bad
  have same : (τ ^ 1) x * p = (τ ^ 0) x * p := by
    rw [← inv 1 hp.one_lt, ← inv 0 hp.pos]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ζ^i = 1
    · simp [h]
    have h0 : F i = 0 := bad _ (by rw [← pow_mul, Nat.mul_comm i p, pow_mul,
      hζ.pow_eq_one, one_pow]) h
    rw [h0,zero_mul,zero_mul]
  exact hx (by simpa only [pow_one, pow_zero, AlgEquiv.one_apply] using
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : A) ≠ 0) same)

lemma tc_rotate {A : Type} [Field A] [CharZero A] [Algebra ℚ A]
    {p : ℕ} (τ : A ≃ₐ[ℚ] A) {x z : A} (hx : (τ ^ p) x = x)
    (hz : z^p = 1) (hfix : τ z = z) :
    τ (∑ j ∈ Finset.range p, (τ ^ j) x * z^j) * z =
      ∑ j ∈ Finset.range p, (τ ^ j) x * z^j := by
  let g := fun j : ℕ => (τ ^ j) x * z^j
  have h : (∑ j ∈ Finset.range p, g (j+1)) + g 0 =
      (∑ j ∈ Finset.range p, g j) + g p :=
    (Finset.sum_range_succ' g p).symm.trans (Finset.sum_range_succ g p)
  have he : g p = g 0 := by simp only [g, hx, hz, pow_zero, AlgEquiv.one_apply]
  rw [he] at h
  rw [map_sum, Finset.sum_mul]
  refine Eq.trans ?_ (add_right_cancel h)
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [g]
  rw [map_mul, map_pow, hfix, pow_succ', AlgEquiv.mul_apply, pow_succ, mul_assoc]

/-- Divide a nonzero Fourier coefficient by its complex conjugate. The
result lies on the unit circle at every embedding, with squared character. -/
lemma tc_phase {A : Type} [Field A] [CharZero A] [Algebra ℚ A]
    [IsGalois ℚ A] {p : ℕ} (hp : p.Prime) (τ : A ≃ₐ[ℚ] A)
    {x : A} (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) (hτ : (τ ^ p) x = x)
    {z : A} (hz : z^p = 1) (hfix : τ z = z)
    (hn : (∑ j ∈ Finset.range p, (τ ^ j) x * z^j) ≠ 0) :
    ∃ w : A, w ≠ 0 ∧ (∀ f : A →ₐ[ℚ] ℂ, ‖f w‖ = 1) ∧ τ w = (z⁻¹)^2 * w ∧
      ∀ g h : A ≃ₐ[ℚ] A, g z = h z →
        (∀ i : ℕ, g ((τ ^ i) x) = h ((τ ^ i) x)) → g w = h w := by
  have hnz : z ≠ 0 := fun e => by simp [e, zero_pow hp.ne_zero] at hz
  let F := fun a : A => ∑ j ∈ Finset.range p, (τ ^ j) x * a^j
  have hc (f : A →ₐ[ℚ] ℂ) : starRingEnd ℂ (f (F z)) = f (F z⁻¹) := by
    have hunit : ‖f z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      (by rw [← map_pow,hz,map_one]) hp.ne_zero
    simp only [F, map_sum, map_mul, map_pow, map_inv₀, tc_norm hunit]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hreal : starRingEnd ℂ (f ((τ^i) x)) = f ((τ^i) x) :=
      Complex.conj_eq_iff_im.mpr (hx (f.comp (τ^i).toAlgHom))
    rw [hreal]
  have hc' (f : A →ₐ[ℚ] ℂ) : ‖f (F z / F z⁻¹)‖ = 1 := by
    rw [map_div₀, norm_div, ← hc, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr ((_root_.map_ne_zero f).mpr hn))
  let f : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hn' : F z / F z⁻¹ ≠ 0 := by
    intro e
    have h := hc' f
    simp [e] at h
  have h1 : τ (F z) = F z / z :=
    (eq_div_iff hnz).mpr (tc_rotate τ hτ hz hfix)
  have h2 : τ (F z⁻¹) = F z⁻¹ / z⁻¹ :=
    (eq_div_iff (inv_ne_zero hnz)).mpr
      (tc_rotate τ hτ (by rw [inv_pow,hz,inv_one]) (by rw [map_inv₀,hfix]))
  have hef : τ (F z / F z⁻¹) = (z⁻¹)^2 * (F z / F z⁻¹) := by
    rw [map_div₀, h1, h2]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, sq]
    ring
  refine ⟨_, hn', hc', hef, ?_⟩
  intro g h he hs
  simp only [F, map_div₀, map_sum, map_mul, map_pow, map_inv₀, he, hs]

set_option maxHeartbeats 800000 in
lemma tc_odd {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    [IsGalois ℚ A] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ p) x = x)
    (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) : σ x = x := by
  let τ := σ ^ 2
  have hτ : ∀ y : A, (∀ f : A →ₐ[ℚ] ℂ, (f y).im = 0) → (τ ^ p) y = y := by
    intro y hy
    dsimp [τ]
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq, AlgEquiv.mul_apply, ht y hy, ht y hy]
  have hi : ∀ i : A, i^2 = -1 → τ i = i := by
    intro i h
    have hh : (σ i)^2 = i^2 := by rw [← map_pow, h, map_neg, map_one]
    dsimp [τ]
    rw [sq,AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e | e
    · rw [e,e]
    · rw [e,map_neg,e,neg_neg]
  have hu := tc_on_circle τ hτ hi
  suffices he : τ x = x by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    have h := ht x hx
    rw [hk, pow_succ', AlgEquiv.mul_apply, pow_mul] at h
    have he' : ((σ ^ 2) ^ k) x = x := by rw [AlgEquiv.coe_pow]; exact iterate_fixed he k
    rwa [he'] at h
  by_contra bad
  obtain ⟨z,hz,hne,hn⟩ := tc_fourier hp τ bad
  obtain ⟨w,hn',hc',hef,_⟩ := tc_phase hp τ hx (hτ x hx) hz (tc_fix_mu hp τ hu z hz) hn
  have hh := tc_eigen hp hp2 τ hu hn' hc' hef (by
    rw [← pow_mul, Nat.mul_comm, pow_mul, inv_pow,hz,inv_one,one_pow])
  rw [inv_pow, inv_eq_one] at hh
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  rw [hk,pow_succ,pow_mul,hh,one_pow,one_mul] at hz
  exact hne hz

/-- With angle division available, the p-th power of the phase lies in K,
forcing the phase itself into K. Its nontrivial character rules this out. -/
lemma tc_odd_cycle {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsGalois ℚ A]
    [IsAlgClosed A] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (K : IntermediateField ℚ A) (f : A →ₐ[ℚ] ℂ)
    (hdiv : ∀ z : A, ‖f z‖ = 1 → z^p ∈ K → z ∈ K)
    (s : K.fixingSubgroup) (x : A) (hx : ∀ e : A →ₐ[ℚ] ℂ, (e x).im = 0)
    (bad : s.val x ≠ x) (hτ : (s.val ^ p) x = x)
    (hact : ∀ g : K.fixingSubgroup, ∃ n : ℕ, ∀ j : ℕ,
      g.val ((s.val ^ j) x) = (s.val ^ n) ((s.val ^ j) x)) : False := by
  let τ := s.val
  obtain ⟨z,hz,hne,hn⟩ := tc_fourier hp τ bad
  have hzK : z ∈ K := hdiv z
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) hp.ne_zero)
    (by rw [hz]; exact K.one_mem)
  have fix (g : K.fixingSubgroup) : g.val z = z :=
    (K.mem_fixingSubgroup_iff _).mp g.property z hzK
  obtain ⟨w,hw,hu,he,hg⟩ := tc_phase hp τ hx hτ hz (fix s) hn
  have hwp : τ (w^p) = w^p := by
    rw [map_pow, he, mul_pow, ← pow_mul, Nat.mul_comm 2 p, pow_mul, inv_pow,
      hz, inv_one, one_pow, one_mul]
  have hK : w^p ∈ K := by
    refine tc_fixed K _ fun g => ?_
    obtain ⟨n,hnd⟩ := hact g
    have hfix : (τ ^ n) z = z := by rw [AlgEquiv.coe_pow]; exact iterate_fixed (fix s) n
    rw [map_pow, hg g.val (τ^n) ((fix g).trans hfix.symm) hnd, ← map_pow,
      AlgEquiv.coe_pow]
    exact iterate_fixed hwp n
  have hww : τ w = w := (K.mem_fixingSubgroup_iff _).mp s.property w (hdiv w (hu f) hK)
  have hh : (z⁻¹)^2 = 1 := mul_right_cancel₀ hw (he.symm.trans (hww.trans (one_mul w).symm))
  rw [inv_pow, inv_eq_one] at hh
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  rw [hk,pow_succ,pow_mul,hh,one_pow,one_mul] at hz
  exact hne hz

lemma tc_real_sq {z : ℂ} (hi : (z^2).im = 0) (hr : 0 ≤ (z^2).re) : z.im = 0 := by
  simp only [sq, Complex.mul_im, Complex.mul_re] at hi hr
  have h : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h
  · rw [h] at hr
    nlinarith
  · exact h

/-- For an involution on the totally real numbers, sums of two squares
in the fixed field are squares there. If a changes sign, a square root w
of a times (a+u) gives a fixed product w times its conjugate equal to ±av. -/
lemma tc_two_squares {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ 2) x = x)
    {u v : A} (hu : ∀ f : A →ₐ[ℚ] ℂ, (f u).im = 0)
    (hv : ∀ f : A →ₐ[ℚ] ℂ, (f v).im = 0)
    (huf : σ u = u) (hvf : σ v = v) :
    ∃ a : A, a^2 = u^2 + v^2 ∧ σ a = a ∧ ∀ f : A →ₐ[ℚ] ℂ, (f a).im = 0 := by
  by_cases hz : v = 0
  · exact ⟨u, by simp [hz], huf, hu⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (u^2 + v^2) (show 0 < 2 by decide)
  have har (f : A →ₐ[ℚ] ℂ) : (f a).im = 0 := by
    apply tc_real_sq
    · rw [← map_pow, ha, map_add, map_pow, map_pow]
      simp [sq, Complex.mul_im, hu, hv]
    · rw [← map_pow, ha, map_add, map_pow, map_pow]
      simp only [sq, Complex.add_re, Complex.mul_re, hu, hv]
      nlinarith
  refine ⟨a, ha, ?_, har⟩
  have he : (σ a)^2 = a^2 := by rw [← map_pow, ha, map_add, map_pow, map_pow,huf,hvf]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · exact e
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a*(a+u)) (show 0 < 2 by decide)
  have hwr (f : A →ₐ[ℚ] ℂ) : (f w).im = 0 := by
    apply tc_real_sq
    · rw [← map_pow, hw, map_mul, map_add]
      simp [Complex.mul_im, har, hu]
    · have hh := congrArg (fun x => (f x).re) ha
      simp only [map_add, sq, map_mul, Complex.add_re, Complex.mul_re,
        har, hu, hv] at hh
      rw [← map_pow, hw, map_mul, map_add]
      simp only [Complex.mul_re, Complex.add_re, har, hu, Complex.add_im]
      nlinarith [sq_nonneg ((f a).re + (f u).re), sq_nonneg (f v).re]
  have hww : σ (w * σ w) = w * σ w := by
    have h := ht w hwr
    rw [sq, AlgEquiv.mul_apply] at h
    rw [map_mul, h, mul_comm]
  have hsq : (w * σ w)^2 = (a*v)^2 := by
    rw [mul_pow, ← map_pow, hw, map_mul, map_add, e, huf]
    linear_combination a^2 * ha
  have hav : σ (a*v) = a*v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rwa [h] at hww
    · rwa [h, map_neg, neg_inj] at hww
  rw [map_mul, hvf] at hav
  exact mul_right_cancel₀ hz hav

/-- All conjugates of the negative of a totally real square are nonpositive.
Expand the product of the linear factors to control every coefficient. -/
lemma tc_positive_coeff {A : Type} [Field A] [CharZero A] [Algebra ℚ A]
    [IsGalois ℚ A] [IsAlgClosed A] (s : A)
    (hs : ∀ f : A →ₐ[ℚ] ℂ, (f s).im = 0) (i : ℕ) :
    0 ≤ (minpoly ℚ (-(s^2))).coeff i := by
  let f : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let p := minpoly ℚ (-(s^2))
  let q := p.map (algebraMap ℚ A)
  have hi : IsIntegral ℚ (-(s^2)) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).isIntegral
  have hr : ∀ a ∈ q.roots, (f a).im = 0 ∧ (f a).re ≤ 0 := by
    intro a ha
    have h0 := (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi))).mp ha
    rw [IsRoot.def, eval_map_algebraMap] at h0
    obtain ⟨σ,rfl⟩ := (isConjRoot_of_aeval_eq_zero hi h0).symm.exists_algEquiv
    have hσ : (f (σ s)).im = 0 := hs (f.comp σ.toAlgHom)
    simp only [map_neg, map_mul, sq, Complex.neg_im, Complex.neg_re, Complex.mul_re,
      Complex.mul_im, hσ]
    constructor <;> nlinarith
  have hprod : ∀ l : Multiset A, (∀ a ∈ l, (f a).im = 0 ∧ (f a).re ≤ 0) →
      ∀ n, 0 ≤ (f ((l.map (fun a => X - C a)).prod.coeff n)).re := by
    intro l
    induction l using Multiset.induction_on with
    | empty =>
      intro _ n
      cases n <;> simp [coeff_one]
    | @cons a l ih =>
      intro h n
      obtain ⟨h0, hn⟩ := h a (Multiset.mem_cons_self a l)
      have hl := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul,
        map_sub, map_mul, Complex.sub_re, Complex.mul_re, h0, zero_mul, sub_zero]
      have hnn := mul_nonpos_of_nonpos_of_nonneg hn (hl n)
      exact sub_nonneg.mpr (hnn.trans (by
        cases n with
        | zero => simp
        | succ n => rw [coeff_X_mul]; exact hl n))
  have hc := hprod q.roots hr i
  rw [← (IsAlgClosed.splits q).eq_prod_roots_of_monic ((minpoly.monic hi).map _)] at hc
  dsimp [q] at hc
  rw [coeff_map, f.commutes] at hc
  simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def, p] using hc

lemma tc_sqrt_rat {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ 2) x = x)
    (q : ℚ) (hq : 0 ≤ q) :
    ∃ a : A, a^2 = q ∧ σ a = a ∧ ∀ f : A →ₐ[ℚ] ℂ, (f a).im = 0 := by
  have hn : ∀ n : ℕ, ∃ a : A, a^2 = n ∧ σ a = a ∧ ∀ f : A →ₐ[ℚ] ℂ, (f a).im = 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,hf,hr⟩ := ih
      obtain ⟨b,hb,hbf,hbr⟩ := tc_two_squares σ ht hr
        (show ∀ f : A →ₐ[ℚ] ℂ, (f 1).im = 0 by simp) hf (map_one σ)
      exact ⟨b,by simp [hb,ha],hbf,hbr⟩
  obtain ⟨a,ha,hf,hr⟩ := hn q.num.toNat
  obtain ⟨b,hb,hg,hs⟩ := hn q.den
  refine ⟨a/b, ?_, by rw [map_div₀,hf,hg], ?_⟩
  · rw [div_pow,ha,hb,Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg
      (Rat.num_nonneg.mpr hq)]
  · intro f
    apply Complex.conj_eq_iff_im.mp
    rw [map_div₀, map_div₀, Complex.conj_eq_iff_im.mpr (hr f),
      Complex.conj_eq_iff_im.mpr (hs f)]

/-- Split a sum at a negative square into even and odd powers. Each part
is a sum of squares apart from the common factor on the odd terms. -/
lemma tc_alternating {A : Type} [Field A] [CharZero A] [Algebra ℚ A] [IsAlgClosed A]
    (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ 2) x = x)
    (P : ℚ[X]) (hP : ∀ i, 0 ≤ P.coeff i)
    (s : A) (hf : σ (s^2) = s^2) (hr : ∀ f : A →ₐ[ℚ] ℂ, (f s).im = 0)
    (S : Finset ℕ) :
    ∃ u v : A, (∑ i ∈ S, P.coeff i • (-(s^2))^i) = u^2 - s^2*v^2 ∧
      σ u = u ∧ σ v = v ∧ (∀ f : A →ₐ[ℚ] ℂ, (f u).im = 0) ∧
      ∀ f : A →ₐ[ℚ] ℂ, (f v).im = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i S hi ih =>
    have hm : algebraMap ℚ A (P.coeff i) = (P.coeff i : A) := by
      simp
    rw [Finset.sum_insert hi, Algebra.smul_def, hm]
    obtain ⟨u,v,he,hu,hv,hru,hrv⟩ := ih
    rw [he]
    obtain ⟨a,ha,haf,har⟩ := tc_sqrt_rat σ ht _ (hP i)
    have aux (j : ℕ) : σ (a * (s^2)^j) = a * (s^2)^j ∧
        ∀ f : A →ₐ[ℚ] ℂ, (f (a * (s^2)^j)).im = 0 := by
      refine ⟨by rw [map_mul,map_pow,haf,hf], ?_⟩
      intro f
      apply Complex.conj_eq_iff_im.mp
      simp only [map_mul,map_pow,Complex.conj_eq_iff_im.mpr (har f),
        Complex.conj_eq_iff_im.mpr (hr f)]
    rcases Nat.even_or_odd i with ⟨j,hj⟩|⟨j,hj⟩
    · obtain ⟨b,hb,hbf,hbr⟩ := tc_two_squares σ ht hru (aux j).2 hu (aux j).1
      refine ⟨b,v,?_,hbf,hv,hbr,hrv⟩
      rw [hb, ← ha, hj, pow_add, ← sq, ← pow_mul, Nat.mul_comm j 2, pow_mul, neg_sq]
      ring
    · obtain ⟨b,hb,hbf,hbr⟩ := tc_two_squares σ ht hrv (aux j).2 hv (aux j).1
      refine ⟨u,b,?_,hu,hbf,hru,hbr⟩
      rw [hb, ← ha, hj, pow_succ (-(s^2)) (2*j), pow_mul, neg_sq]
      ring

lemma tc_two {A : Type} [Field A] [CharZero A] [Algebra ℚ A]
    [IsGalois ℚ A] [IsAlgClosed A]
    (σ : A ≃ₐ[ℚ] A)
    (ht : ∀ x : A, (∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ 2) x = x)
    (x : A) (hx : ∀ f : A →ₐ[ℚ] ℂ, (f x).im = 0) : σ x = x := by
  by_contra hne
  let s := σ x - x
  have hs : σ s = -s := by
    have h := ht x hx
    rw [sq, AlgEquiv.mul_apply] at h
    dsimp [s]
    rw [map_sub, h, neg_sub]
  have hn : s ≠ 0 := sub_ne_zero.mpr hne
  have hr (f : A →ₐ[ℚ] ℂ) : (f s).im = 0 := by
    have h : (f (σ x)).im = 0 := hx (f.comp σ.toAlgHom)
    simp [s, hx, h]
  let P := minpoly ℚ (-(s^2))
  have hP : ∀ i, 0 ≤ P.coeff i := tc_positive_coeff s hr
  have h0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).isIntegral (neg_ne_zero.mpr (pow_ne_zero _ hn))
  let S := Finset.range (P.natDegree + 1)
  obtain ⟨u,v,he,hu,hv,hru,_⟩ := tc_alternating σ ht P hP s
    (by rw [map_pow, hs, neg_sq]) hr (S.erase 0)
  have hsum : aeval (-(s^2)) P = 0 := minpoly.aeval ℚ _
  have hmem : 0 ∈ S := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [aeval_eq_sum_range, ← Finset.add_sum_erase S _ hmem, he, pow_zero, Algebra.smul_def,
    mul_one] at hsum
  have hm : algebraMap ℚ A (P.coeff 0) = (P.coeff 0 : A) := by simp
  rw [hm] at hsum
  obtain ⟨a,ha,haf,har⟩ := tc_sqrt_rat σ ht _ (hP 0)
  obtain ⟨b,hb,hbf,_⟩ := tc_two_squares σ ht har hru haf hu
  have hsq : b^2 = (s*v)^2 := by rw [hb, ha, mul_pow]; linear_combination hsum
  have hf : σ (s*v) = s*v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rwa [h] at hbf
    · rwa [h,map_neg,neg_inj] at hbf
  rw [map_mul, hs, hv, neg_mul] at hf
  have hzero : s*v = 0 := by linear_combination -hf / 2
  rw [hzero, zero_pow (by decide : 2 ≠ 0),hb,ha] at hsq
  let f : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have e := congrArg (fun y => (f y).re) hsq
  simp only [map_add, map_ratCast, map_zero, sq, map_mul, Complex.add_re, Complex.mul_re,
    hru, Complex.zero_re, Complex.ratCast_re] at e
  have hp : 0 < (P.coeff 0 : ℝ) := Rat.cast_pos.mpr (lt_of_le_of_ne (hP 0) (Ne.symm h0))
  nlinarith

/-- Prime-order torsion would give a proper finite-index subfield of the
totally real numbers. Compare Jarden and Videla, Fields on the Bottom,
Theorem A. Here both cases are proved directly. -/
lemma tc_torsion (p : ℕ) (hp : p.Prime)
    (σ : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ))
    (ht : ∀ x : algebraicClosure ℚ ℂ,
      (∀ f : (algebraicClosure ℚ ℂ) →ₐ[ℚ] ℂ, (f x).im = 0) → (σ ^ p) x = x)
    (x : algebraicClosure ℚ ℂ)
    (hx : ∀ f : (algebraicClosure ℚ ℂ) →ₐ[ℚ] ℂ, (f x).im = 0) : σ x = x := by
  let : IsGalois ℚ (algebraicClosure ℚ ℂ) := tc_galois
  let : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  rcases hp.two_le.eq_or_lt with h|h
  · subst p
    exact tc_two σ ht x hx
  · exact tc_odd hp h σ ht x hx

lemma tc_two_cycle (F : IntermediateField ℚ (algebraicClosure ℚ ℂ))
    (hF : ∀ z, z ∈ F ↔ z.val.re ∈ M ∧ z.val.im ∈ M)
    (s : F.fixingSubgroup) (x : algebraicClosure ℚ ℂ)
    (hx : ∀ e : (algebraicClosure ℚ ℂ) →ₐ[ℚ] ℂ, (e x).im = 0)
    (bad : s.val x ≠ x) (hτ : (s.val ^ 2) x = x)
    (hact : ∀ g : F.fixingSubgroup, ∃ n : ℕ, ∀ j : ℕ,
      g.val ((s.val ^ j) x) = (s.val ^ n) ((s.val ^ j) x)) : False := by
  let : IsGalois ℚ (algebraicClosure ℚ ℂ) := tc_galois
  let w := s.val x - x
  have him : w.val.im = 0 := by
    let f := (algebraicClosure ℚ ℂ).val
    have h : (f (s.val x)).im = 0 := hx (f.comp s.val.toAlgHom)
    change (f (s.val x - x)).im = 0
    rw [map_sub, Complex.sub_im]
    exact sub_eq_zero.mpr (h.trans (hx f).symm)
  have hw : s.val w = -w := by
    rw [sq,AlgEquiv.mul_apply] at hτ
    dsimp [w]
    rw [map_sub,hτ,neg_sub]
  have hsq : s.val (w^2) = w^2 := by rw [map_pow,hw,neg_sq]
  have hw2 : w^2 ∈ F := by
    refine tc_fixed F _ fun g => ?_
    obtain ⟨n,hn⟩ := hact g
    have hh : g.val w = (s.val ^ n) w := by
      have h1 := hn 1
      have h0 := hn 0
      rw [pow_one] at h1
      rw [pow_zero, AlgEquiv.one_apply] at h0
      dsimp [w]
      rw [map_sub,h1,h0,map_sub]
    rw [map_pow,hh, ← map_pow, AlgEquiv.coe_pow]
    exact iterate_fixed hsq n
  have hRe : (w.val ^ 2).re ∈ M := ((hF _).mp hw2).1
  rw [sq, Complex.mul_re, him, zero_mul, sub_zero, ← sq] at hRe
  have hwm : w ∈ F := (hF _).mpr ⟨tc_sq hRe, by rw [him]; exact M.zero_mem⟩
  have h := (F.mem_fixingSubgroup_iff _).mp s.property w hwm
  exact sub_ne_zero.mpr bad (show w = 0 by linear_combination (hw - h) / 2)

/-- H1 forces commutators to act trivially on totally real numbers. H2
then excludes the odd prime quotients. Real square roots exclude order two. -/
lemma tc_tr (h1 : H1) (h2 : H2) {r : ℝ}
    (hr : ∃ z : algebraicClosure ℚ ℂ, (r : ℂ) = z.val ∧
      ∀ f : (algebraicClosure ℚ ℂ) →ₐ[ℚ] ℂ, (f z).im = 0) : r ∈ M := by
  let A := algebraicClosure ℚ ℂ
  let : IsGalois ℚ A := tc_galois
  let : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let T : Set A := {z | ∀ f : A →ₐ[ℚ] ℂ, (f z).im = 0}
  obtain ⟨F,hF⟩ := tc_complex_field
  let G := F.fixingSubgroup
  obtain ⟨z, hz, ht⟩ := hr
  have hfix (a : G) (y : A) (hr : y.val.re ∈ M) (hi : y.val.im ∈ M) :
      a.val y = y := (F.mem_fixingSubgroup_iff _).mp a.property y ((hF _).mpr ⟨hr,hi⟩)
  have hc (a b : G) : ((b * a)⁻¹ * (a * b)).val z = z := by
    let σ := (b.val * a.val)⁻¹ * (a.val * b.val)
    refine tc_rigid T σ tc_torsion ?_ z ht
    intro p hp
    obtain ⟨k,hk⟩ := h1 a.val b.val (hfix a) (hfix b) p hp
    refine ⟨k, fun y hy => ?_⟩
    have hcy : ∀ y : A, (∀ f : A →ₐ[ℚ] ℂ, (f y).im = 0) →
        ((σ ^ (p ^ k)) ^ p) y = y → (σ ^ (p ^ k)) y = y := by
      intro v hv
      rw [← pow_mul, ← pow_succ]
      exact hk v hv
    obtain ⟨n, hn, he⟩ := tc_cycle (σ ^ (p ^ k)) hp hcy y hy
    exact ⟨n, hn, (pow_mul σ (p ^ k) n).symm ▸ he⟩
  have hmem : z ∈ F := by
    apply tc_fixed
    by_contra! hne
    obtain ⟨p,s,y,hp,hy,bad,hτ,hact⟩ := tc_prime_action G z ht hc hne
    rcases hp.two_le.eq_or_lt with e|e
    · subst p
      exact tc_two_cycle F hF s y hy bad hτ hact
    · exact tc_odd_cycle hp e F A.val (tc_angle h2 F hF hp e) s y hy bad hτ hact
  have h := ((hF _).mp hmem).1
  rwa [← hz, Complex.ofReal_re] at h

lemma tc_separate {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧
      ∀ u : ℝ, (a : ℝ) ≤ u → u ≤ (b : ℝ) → minpoly ℚ u = minpoly ℚ x → u = x := by
  let s := (minpoly ℚ x).rootSet ℝ
  have hs : s.Finite := rootSet_finite _ _
  have h : (s \ {x})ᶜ ∈ nhds x := hs.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a, hla, hax⟩ := exists_rat_btwn hl
  obtain ⟨b, hxb, hbr⟩ := exists_rat_btwn hr
  refine ⟨a, b, hax, hxb, fun u hau hub he => ?_⟩
  by_contra hne
  have hu : u ∈ s :=
    mem_rootSet.mpr ⟨minpoly.ne_zero hx.isIntegral, by rw [← he, minpoly.aeval]⟩
  exact hsub ⟨hla.trans_le hau, hub.trans_lt hbr⟩ ⟨hu,hne⟩

lemma tc_conjugate {y z : ℝ} (hy : IsAlgebraic ℚ y)
    (hz : aeval z (minpoly ℚ y) = 0) (a b : ℚ) :
    minpoly ℚ (((a : ℝ) + b * z^2) / (1 + z^2)) =
    minpoly ℚ (((a : ℝ) + b * y^2) / (1 + y^2)) := by
  let A := algebraicClosure ℚ ℂ
  let : IsGalois ℚ A := tc_galois
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom
  have hza := isAlgebraic_of_mem_rootSet
    (mem_rootSet.mpr ⟨minpoly.ne_zero hy.isIntegral, hz⟩)
  let u : A := ⟨f y, mem_algebraicClosure_iff.mpr (hy.algHom f)⟩
  let v : A := ⟨f z, mem_algebraicClosure_iff.mpr (hza.algHom f)⟩
  have ht : IsConjRoot ℚ u v := by
    change minpoly ℚ u = minpoly ℚ v
    refine (minpoly.algHom_eq A.val A.val.injective u).symm.trans
      (Eq.trans ?_ (minpoly.algHom_eq A.val A.val.injective v))
    change minpoly ℚ (f y) = minpoly ℚ (f z)
    rw [minpoly.algHom_eq f f.injective, minpoly.algHom_eq f f.injective]
    exact isConjRoot_of_aeval_eq_zero hy.isIntegral hz
  obtain ⟨σ,hσ⟩ := ht.exists_algEquiv
  have h := minpoly.algEquiv_eq σ (((a : A) + b * v^2) / (1 + v^2))
  rw [map_div₀, map_add, map_add, map_one, map_mul, map_pow, map_ratCast,
    map_ratCast, hσ] at h
  have he : ∀ r : ℝ, ∀ w : A, A.val w = f r →
      minpoly ℚ (((a : A) + b * w^2) / (1 + w^2)) =
      minpoly ℚ (((a : ℝ) + b * r^2) / (1 + r^2)) := by
    intro r w hw
    refine (minpoly.algHom_eq A.val A.val.injective _).symm.trans
      (Eq.trans ?_ (minpoly.algHom_eq f f.injective _))
    simp only [map_div₀, map_add, map_one, map_mul, map_pow, map_ratCast, hw]
  rw [he y u rfl, he z v rfl] at h
  exact h.symm

/-- Choose a rational interval isolating x, and put y² = (x-a)/(b-x).
The inverse map sends every real conjugate of y back into the interval,
so all those conjugates have the same square. -/
lemma tc_transform {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ a b : ℚ, ∃ y : ℝ, IsAlgebraic ℚ y ∧ 0 < y ∧
      (∀ z : ℝ, aeval z (minpoly ℚ y) = 0 → z^2 = y^2) ∧
      ((a : ℝ) + b * y^2) / (1 + y^2) = x := by
  obtain ⟨a,b,ha,hb,hsep⟩ := tc_separate hx
  let y := Real.sqrt ((x-a)/(b-x))
  have hpos : 0 < (x-a)/(b-x) := div_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hy : y ^ 2 = (x-a)/(b-x) := Real.sq_sqrt hpos.le
  have halg : IsAlgebraic ℚ y := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hy, div_eq_mul_inv]
    exact (hx.sub (isAlgebraic_ratCast ℚ a)).mul ((isAlgebraic_ratCast ℚ b).sub hx).inv
  have hinv : ((a : ℝ) + b * y^2) / (1 + y^2) = x := by
    apply (div_eq_iff (by positivity : 1 + y^2 ≠ 0)).mpr
    linear_combination (eq_div_iff (sub_pos.mpr hb).ne').mp hy
  refine ⟨a,b,y,halg,Real.sqrt_pos.mpr hpos,?_,hinv⟩
  intro z hz
  have hmin := tc_conjugate halg hz a b
  rw [hinv] at hmin
  have hab := ha.trans hb
  have hzz : 0 < 1 + z^2 := by positivity
  have hnn := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg z)
  have hz' := hsep (((a : ℝ) + b * z^2) / (1 + z^2))
    ((le_div_iff₀ hzz).mpr (by linarith)) ((div_le_iff₀ hzz).mpr (by linarith)) hmin
  apply mul_left_cancel₀ (sub_pos.mpr hb).ne'
  have hy' := (div_eq_iff (by positivity : 1 + y ^ 2 ≠ 0)).mp hinv
  linear_combination (div_eq_iff hzz.ne').mp hz' - hy'

/-- Apply the interpolation hypothesis only in degree at least five. The
trinomial has a root between zero and one. Its image under g determines
the desired square even when the image has the opposite sign. -/
lemma tc_recover (h1 : H1) (h2 : H2) (h3 : H3) {y : ℝ}
    (hy : IsAlgebraic ℚ y) (hpos : 0 < y)
    (hconj : ∀ z : ℝ, aeval z (minpoly ℚ y) = 0 → z^2 = y^2) : y ∈ M := by
  let P := minpoly ℚ y
  by_cases hd : P.natDegree < 5
  · exact tc_low hy hd
  obtain ⟨t,ht,h0,h1t,g,hg,hdiv⟩ := h3 P (minpoly.monic hy.isIntegral)
    (minpoly.irreducible hy.isIntegral) (le_of_not_gt hd) ⟨y,hpos,minpoly.aeval ℚ y,hconj⟩
  have hn : 2 ≤ P.natDegree := by omega
  let f : ℝ → ℝ := fun u => u^P.natDegree + u - t
  have hzero : f 0 ≤ 0 := by simp [f, show P.natDegree ≠ 0 by omega, h0.le]
  have hone : 0 ≤ f 1 := by simp only [f,one_pow]; linarith
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show 0 ∈ Set.Icc (f 0) (f 1) from ⟨hzero,hone⟩)
  have hm : r ∈ M := tc_closed 1 M.one_mem (-t) (M.neg_mem (tc_tr h1 h2 ht))
    _ hn r (by simpa only [one_mul, ← sub_eq_add_neg] using hr)
  have hroot := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (x := r) hdiv
    (by simpa only [eval_sub,eval_add,eval_pow,eval_X,eval_C] using hr)
  rw [eval_comp,eval_map_algebraMap] at hroot
  have hval : g.eval r ∈ M := by
    rw [eval_eq_sum_range]
    exact M.sum_mem fun i _ => M.mul_mem (tc_tr h1 h2 (hg i)) (M.pow_mem hm _)
  exact tc_sq ((hconj _ hroot) ▸ M.pow_mem hval 2)

lemma tc_final (h1 : H1) (h2 : H2) (h3 : H3) :
    (M : Set ℝ) = {x : ℝ | IsAlgebraic ℚ x} := by
  ext x
  refine ⟨tc_alg, fun hx => ?_⟩
  obtain ⟨a,b,y,hy,hy0,hc,hx'⟩ := tc_transform hx
  have hm := M.pow_mem (tc_recover h1 h2 h3 hy hy0 hc) 2
  rw [← hx']
  exact M.div_mem (M.add_mem (SubfieldClass.ratCast_mem M a)
    (M.mul_mem (SubfieldClass.ratCast_mem M b) hm)) (M.add_mem M.one_mem hm)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_trinomial_closure_of_real_solvable_numbers.main := by
  exact tc_final

end OMA.R_trinomial_closure_of_real_solvable_numbers_R1
