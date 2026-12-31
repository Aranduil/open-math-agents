import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R3
import Mathlib

/-!
# Euler products via mass bounds for truncated Dirichlet convolutions

We use estimates on intervals [0,N) so that the finite inverse identity
gives an absolute bound before summability is known. The final exponential
tail estimate adapts the approach in constantterm/gln, Apache-2.0,
Functoriality/SmallRank/EllipticCurves/TotallyRealModularity/EulerProduct.
The earlier OMA proof of the analyticity step for the full convergence
half-plane also uses elementary affine point counts and truncated sums.
Here we instead bound f - 1 from the finite identity f - 1 = g * f and
recover each Euler factor by evaluating the inverse equation.
-/

namespace EllipticDirichlet
open ArithmeticFunction LSeries Filter Topology Finset
noncomputable section

abbrev AF := ArithmeticFunction ℂ

def mass (s : ℂ) (N : ℕ) (f : AF) := ∑ n ∈ range N, ‖term f s n‖

variable {s : ℂ} {N : ℕ} {a b : ℝ} {f g : AF}

lemma mass_nn (s : ℂ) (N : ℕ) (f : AF) : 0 ≤ mass s N f :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma mass_add (s : ℂ) (N : ℕ) (f g : AF) :
    mass s N (f + g) ≤ mass s N f + mass s N g := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have e : term (f + g : AF) s n = term f s n + term g s n := by
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [term_of_ne_zero h0, ArithmeticFunction.add_apply, add_div]
  rw [e]
  exact norm_add_le _ _

lemma mass_mul (s : ℂ) (N : ℕ) (f g : AF) :
    mass s N (f * g) ≤ mass s N f * mass s N g := by
  classical
  let w (d : ℕ × ℕ) := ‖term f s d.1‖ * ‖term g s d.2‖
  have dis : Set.PairwiseDisjoint (↑(range N)) Nat.divisorsAntidiagonal := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun d hdi hdj => ?_
    exact hij ((Nat.mem_divisorsAntidiagonal.mp hdi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hdj).1)
  have incl : (range N).biUnion Nat.divisorsAntidiagonal ⊆ range N ×ˢ range N := by
    rintro ⟨i,j⟩ h
    obtain ⟨n, hn, hd⟩ := mem_biUnion.mp h
    have hprod : i * j = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hd).2
    have hi : 0 < i := Nat.pos_of_ne_zero fun e => hne (by rw [← hprod,e,zero_mul])
    have hj : 0 < j := Nat.pos_of_ne_zero fun e => hne (by rw [← hprod,e,mul_zero])
    have hlt := hprod.trans_lt (mem_range.mp hn)
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_right i hj).trans_lt hlt),
      mem_range.mpr ((Nat.le_mul_of_pos_left j hi).trans_lt hlt)⟩
  calc
    _ ≤ ∑ n ∈ range N, ∑ d ∈ n.divisorsAntidiagonal, w d := by
      refine sum_le_sum fun n _ => ?_
      rw [← ArithmeticFunction.coe_mul, term_convolution]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_mul _ _).le)
    _ = ∑ d ∈ (range N).biUnion Nat.divisorsAntidiagonal, w d := (sum_biUnion dis).symm
    _ ≤ ∑ d ∈ range N ×ˢ range N, w d :=
      sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [w, mass, sum_product, sum_mul_sum]

lemma mass_summable (h : ∀ N, mass s N f ≤ a) : LSeriesSummable f s :=
  (summable_of_sum_range_le (fun _ => norm_nonneg _) h).of_norm

lemma mass_norm (h : ∀ N, mass s N f ≤ a) : ‖LSeries f s‖ ≤ a := by
  have hs := summable_of_sum_range_le (fun n => norm_nonneg (term f s n)) h
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum.tendsto_sum_nat (.of_forall h))

lemma unit_term (s : ℂ) (n : ℕ) :
    term (1 : AF) s n = if n = 1 then 1 else 0 := by
  by_cases he : n = 1
  · simp [he]
  · simp [term, he, one_apply_ne he]

lemma mass_one (s : ℂ) (N : ℕ) : mass s N 1 ≤ 1 := by
  simp only [mass, unit_term, apply_ite norm, norm_one, norm_zero, sum_ite_eq']
  split <;> norm_num

lemma eval_one (s : ℂ) : LSeries (1 : AF) s = 1 := by
  simp [LSeries, unit_term]

lemma of_mass_sub (h : mass s N (f-1) ≤ a) : mass s N f ≤ a+1 := by
  have eq : f = f-1+1 := (sub_add_cancel _ _).symm
  exact (congrArg (mass s N) eq).le.trans
    ((mass_add s N _ _).trans (add_le_add h (mass_one s N)))

/-- Smallness of 1 - the inverse bounds the local factor. -/
lemma inverse_bound (inv : (1-g)*f = 1) (hg : mass s N g ≤ a) (ha : a ≤ 3/4) :
    mass s N (f-1) ≤ 4*a := by
  rw [sub_mul, one_mul] at inv
  have e : f-1 = g*f := by linear_combination inv
  have pos := (mass_nn s N g).trans hg
  have h₁ : mass s N (f-1) ≤ a * (mass s N (f-1)+1) := by
    calc
      _ = mass s N (g*f) := congrArg _ e
      _ ≤ mass s N g * mass s N f := mass_mul s N g f
      _ ≤ _ := mul_le_mul hg (of_mass_sub le_rfl) (mass_nn _ _ _) pos
  nlinarith [mul_le_mul_of_nonneg_right ha (mass_nn s N (f-1))]

variable {ι : Type} (F : ι → AF) (u : ι → ℝ)
variable (h : ∀ i N, mass s N (F i - 1) ≤ u i)
include h

lemma partial_bound (T : Finset ι) (N : ℕ) :
    mass s N ((∏ i ∈ T, F i) - 1) ≤ Real.exp (∑ i ∈ T, u i) - 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [mass, term]
  | insert i T hi ih =>
    rw [prod_insert hi, sum_insert hi, Real.exp_add]
    let P := ∏ j ∈ T, F j
    have hu := (mass_nn s N _).trans (h i N)
    have hP : mass s N P ≤ Real.exp (∑ j ∈ T, u j) :=
      (of_mass_sub ih).trans (by simp)
    change mass s N (F i * P - 1) ≤ _
    rw [show F i * P - 1 = (F i - 1)*P + (P-1) by ring]
    refine (mass_add s N _ _).trans ((add_le_add ((mass_mul s N _ _).trans
      (mul_le_mul (h i N) hP (mass_nn _ _ _) hu)) ih).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u i))
      (Real.exp_pos (∑ j ∈ T, u j)).le]

lemma eval_product (T : Finset ι) : LSeries (∏ i ∈ T, F i : AF) s =
    ∏ i ∈ T, LSeries (F i) s := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, eval_one]
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    exact LSeries_mul' (mass_summable (fun N => of_mass_sub (h i N)))
      (mass_summable (fun N => of_mass_sub (partial_bound F u h T N)))

theorem euler (hs : Summable u) (E : AF)
    (stab : ∀ n, ∀ᶠ T in atTop, (∏ i ∈ T, F i) n = E n) :
    HasProd (fun i => LSeries (F i) s) (LSeries E s) := by
  classical
  let P (T : Finset ι) := ∏ i ∈ T, F i
  let tail (T : Finset ι) := ∑' i : {i // i ∉ T}, u i
  let M := Real.exp (∑' i, u i)
  have hu (i) : 0 ≤ u i := (mass_nn s 0 _).trans (h i 0)
  have hb (T : Finset ι) (N : ℕ) : mass s N (P T) ≤ M := by
    apply (of_mass_sub (partial_bound F u h T N)).trans
    rw [sub_add_cancel]
    exact Real.exp_le_exp.mpr (hs.sum_le_tsum T fun i _ => hu i)
  have estimate (T : Finset ι) (N : ℕ) :
      mass s N (E - P T) ≤ (Real.exp (tail T) - 1) * M := by
    obtain ⟨U, hU, hTU⟩ := (((eventually_all_finset (range N)).mpr fun i _ => stab i).and
      (eventually_ge_atTop T)).exists
    have eq : mass s N (E - P T) = mass s N ((P (U \ T) - 1) * P T) := by
      unfold P
      rw [sub_mul, one_mul, prod_sdiff hTU]
      apply sum_congr rfl
      intro n hn
      have same (a b : AF) : (a-b) n = a n - b n := by
        rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]
      simp only [term, same, hU n hn]
    have ht : ∑ i ∈ U \ T, u i ≤ tail T := by
      rw [← sum_subtype_of_mem (p := fun i => i ∉ T) u (fun i hi => (mem_sdiff.mp hi).2)]
      exact (hs.subtype _).sum_le_tsum _ (fun i _ => hu i)
    rw [eq]
    have l : mass s N (P (U \ T) - 1) ≤ Real.exp (tail T) - 1 :=
      (partial_bound F u h (U \ T) N).trans
        (by linarith [Real.exp_le_exp.mpr ht])
    exact (mass_mul s N _ _).trans (mul_le_mul l (hb T N) (mass_nn _ _ _) ((mass_nn _ _ _).trans l))
  have lim : Tendsto (fun T => (Real.exp (tail T) - 1) * M) atTop (𝓝 0) := by
    have e := ((Real.continuous_exp.tendsto 0).comp (tendsto_tsum_compl_atTop_zero u)).sub_const 1
    simpa using e.mul_const M
  rw [HasProd, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) lim
  have he : LSeries E s = LSeries (E - P T : AF) s + LSeries (P T) s := by
    rw [← LSeries_add (mass_summable (estimate T)) (mass_summable (hb T))]
    congr 1
    exact congrArg (fun x : AF => (x : ℕ → ℂ)) (sub_add_cancel E _).symm
  rw [← eval_product F u h, he, norm_sub_rev, add_sub_cancel_right]
  exact mass_norm (estimate T)

end
end EllipticDirichlet

namespace EllipticDirichlet
open ArithmeticFunction LSeries Finset
noncomputable section

def spike (q k : ℕ) (c : ℂ) : AF :=
  ofPowerSeries q (PowerSeries.C c * PowerSeries.X ^ k)

lemma spike_term {q : ℕ} (hq : 1 < q) (k : ℕ) (c s : ℂ) (n : ℕ) :
    term (spike q k c) s n = if n = q ^ k then c * ((q : ℂ) ^ (-s)) ^ k else 0 := by
  by_cases hn : ∃ i, q ^ i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [term_of_ne_zero (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))),
      spike, ofPowerSeries_apply_pow hq]
    by_cases h : i = k
    · subst i
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg]
      simp [PowerSeries.coeff_X_pow, div_eq_mul_inv]
    · rw [if_neg (mt (Nat.pow_right_inj hq).mp h)]
      simp [PowerSeries.coeff_X_pow, h]
  · have hne : n ≠ q^k := fun h => hn ⟨k, h.symm⟩
    have e : spike q k c n = 0 := by
      rw [spike, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
      rfl
    simp [term, e, hne]

lemma spike_sum {q : ℕ} (hq : 1 < q) (k : ℕ) (c s : ℂ) :
    HasSum (term (spike q k c) s) (c * ((q : ℂ) ^ (-s)) ^ k) := by
  rw [funext (spike_term hq k c s)]
  exact hasSum_ite_eq _ _

lemma spike_mass {q : ℕ} (hq : 1 < q) (k : ℕ) (c s : ℂ) (N : ℕ) :
    mass s N (spike q k c) ≤ ‖c‖ * ‖(q : ℂ) ^ (-s)‖ ^ k := by
  simp only [mass, spike_term hq, apply_ite norm, norm_mul, norm_pow, norm_zero, sum_ite_eq']
  split <;> first | exact le_rfl | positivity

lemma mass_sub (s : ℂ) (N : ℕ) (f g : AF) :
    mass s N (f - g) ≤ mass s N f + mass s N g := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have e : term (f - g : AF) s n = term f s n - term g s n := by
    by_cases h0 : n = 0
    · simp [h0]
    · rw [term_of_ne_zero h0, term_of_ne_zero h0, term_of_ne_zero h0, sub_eq_add_neg,
        ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg, sub_div]
  rw [e]
  exact norm_sub_le _ _

theorem local_small {q : ℕ} (hq : 1 < q) {a b : ℂ}
    (ha : ‖a‖ ≤ q) (hb : ‖b‖ ≤ q) {s : ℂ} (hs : 2 < s.re) (N : ℕ) :
    mass s N (spike q 1 a - spike q 2 b) ≤ 3/2 * (q : ℝ) ^ (-(s.re-1)) ∧
      3/2 * (q : ℝ) ^ (-(s.re-1)) ≤ 3/4 := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q from hq)
  have hp : (0 : ℝ) < q := by linarith
  let x := ‖(q : ℂ) ^ (-s)‖
  have x0 : 0 ≤ x := norm_nonneg _
  have xeq : x = (q : ℝ) ^ (-s.re) := by
    unfold x
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have eq : (q : ℝ) ^ (-(s.re-1)) = (q : ℝ) * x := by
    rw [xeq, show -(s.re-1) = 1 + -s.re by ring, Real.rpow_add hp, Real.rpow_one]
  have small : (q : ℝ) ^ (-(s.re-1)) ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (z := -1) (by linarith) (by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos h2
  refine ⟨?_, by linarith⟩
  have hx : x ≤ 1/2 := by rw [eq] at small; nlinarith [show x ≤ (q : ℝ) * x from le_mul_of_one_le_left x0 (by linarith)]
  apply (mass_sub s N _ _).trans
  apply (add_le_add (spike_mass hq 1 a s N) (spike_mass hq 2 b s N)).trans
  change ‖a‖ * x ^ 1 + ‖b‖ * x ^ 2 ≤ _
  rw [pow_one, eq]
  apply (add_le_add (mul_le_mul_of_nonneg_right ha x0)
    (mul_le_mul_of_nonneg_right hb (sq_nonneg x))).trans
  nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hp.le x0)]

theorem local_inverse {q : ℕ} (hq : 1 < q) {a b : ℂ} (ha : ‖a‖ ≤ q) (hb : ‖b‖ ≤ q)
    {f : AF} (hinv : (1 - (spike q 1 a - spike q 2 b)) * f = 1)
    {s : ℂ} (hs : 2 < s.re) :
    (∀ N, mass s N (f - 1) ≤ 6 * (q : ℝ) ^ (-(s.re - 1))) ∧
    LSeries f s = (1 - a * (q : ℂ) ^ (-s) + b * ((q : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  let g := spike q 1 a - spike q 2 b
  have bound (N : ℕ) : mass s N (f-1) ≤ 6 * (q : ℝ) ^ (-(s.re - 1)) := by
    obtain ⟨hg, hu⟩ := local_small hq ha hb hs N
    exact (inverse_bound hinv hg hu).trans_eq (by ring)
  refine ⟨bound, ?_⟩
  have gs : LSeriesSummable g s :=
    mass_summable fun N => (local_small hq ha hb hs N).1
  have es : LSeries g s = a * (q : ℂ) ^ (-s) - b * ((q : ℂ) ^ (-s)) ^ 2 := by
    have coe : (g : ℕ → ℂ) = (spike q 1 a : ℕ → ℂ) - (spike q 2 b : ℕ → ℂ) := by
      funext n
      simp [g, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
    rw [coe, LSeries_sub (spike_sum hq 1 a s).summable (spike_sum hq 2 b s).summable,
      show LSeries (spike q 1 a) s = _ from (spike_sum hq 1 a s).tsum_eq,
      show LSeries (spike q 2 b) s = _ from (spike_sum hq 2 b s).tsum_eq, pow_one]
  have one : LSeriesSummable (1 : AF) s := mass_summable (mass_one s)
  have coe : ((1-g : AF) : ℕ → ℂ) = ((1 : AF) : ℕ → ℂ) - (g : ℕ → ℂ) := by
    funext n
    simp [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  have ds : LSeriesSummable (1-g : AF) s := by
    rw [coe]
    exact one.sub gs
  have fs : LSeriesSummable f s := mass_summable fun N => of_mass_sub (bound N)
  have h := LSeries_mul' ds fs
  change (1-g) * f = 1 at hinv
  rw [hinv, coe, LSeries_sub one gs, eval_one, es,
    show 1 - (a * (q : ℂ) ^ (-s) - b * ((q : ℂ) ^ (-s)) ^ 2) =
      1 - a * (q : ℂ) ^ (-s) + b * ((q : ℂ) ^ (-s)) ^ 2 by ring] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

end
end EllipticDirichlet

namespace EllipticDirichlet
open NumberField IsDedekindDomain ArithmeticFunction Filter Topology Finset IsLocalRing
open scoped Classical
noncomputable section

/- The completion comparison is adapted from the earlier D03 field-transport file. -/
/-- For any number field `F : Type*` and finite prime `v`, the residue field of
`v.adicCompletionIntegers F` is isomorphic to `𝓞 F ⧸ v.asIdeal`. -/
theorem exists_quotient_equiv_residueField_adicCompletionIntegers
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Nonempty ((𝓞 F ⧸ v.asIdeal) ≃+* ResidueField (v.adicCompletionIntegers F)) := by
  have hK (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
    v.valuedAdicCompletion_eq_valuation' x
  let g : 𝓞 F →+* v.adicCompletionIntegers F :=
    ((algebraMap F (v.adicCompletion F)).comp (algebraMap (𝓞 F) F)).codRestrict _
      fun a => by
        change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) ≤ 1
        rw [hK]
        exact v.valuation_le_one a
  have hsmall : ∀ a ∈ v.asIdeal, g a ∈ maximalIdeal (v.adicCompletionIntegers F) := by
    intro a ha
    refine (Valuation.mem_maximalIdeal_iff _ _).2 ?_
    change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1
    rw [hK]
    exact (v.valuation_lt_one_iff_mem a).2 ha
  have hker : v.asIdeal = RingHom.ker ((residue (v.adicCompletionIntegers F)).comp g) :=
    v.isMaximal.eq_of_le (RingHom.ker_ne_top _) fun a ha => (residue_eq_zero_iff _).2 (hsmall a ha)
  have honto : Function.Surjective ((residue (v.adicCompletionIntegers F)).comp g) := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap F).exists_dist_lt x.1 one_pos
    rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at hk
    have hk_le : v.valuation F k ≤ 1 := by
      have := Valued.v.map_sub_le x.2 hk.le
      rwa [sub_sub_cancel, hK] at this
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hk_le 1
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply]
    apply sub_eq_zero.1
    rw [← map_sub, residue_eq_zero_iff]
    refine (Valuation.mem_maximalIdeal_iff _ _).2 ?_
    change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) - x.1) < 1
    have hsplit : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) - x.1 =
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - k) +
          (algebraMap F (v.adicCompletion F) k - x.1) := by
      rw [map_sub]; ring
    rw [hsplit]
    have h1 : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a - k)) < 1 := by
      rw [hK]; exact ha
    have h2 : Valued.v (algebraMap F (v.adicCompletion F) k - x.1) < 1 := by
      rw [← Valuation.map_neg, neg_sub]; exact hk
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h1 h2)
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective honto)⟩

theorem card_residueField_adicCompletionIntegers_eq_absNorm
    {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (ResidueField (v.adicCompletionIntegers F)) = Ideal.absNorm v.asIdeal := by
  obtain ⟨eqv⟩ := exists_quotient_equiv_residueField_adicCompletionIntegers v
  rw [← Nat.card_congr eqv.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem cast_local {q : ℕ} (hq : 1 < q) (P : PowerSeries ℤ) :
    ((ofPowerSeries q P : ArithmeticFunction ℤ) : AF) =
      ofPowerSeries q (P.map (Int.castRingHom ℂ)) := by
  ext n
  by_cases h : ∃ i, q ^ i = n
  · obtain ⟨i, rfl⟩ := h
    simp [ofPowerSeries_apply_pow hq]
  · simp [intCoe_apply, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]

theorem cast_product {ι : Type} (f : ι → ArithmeticFunction ℤ) (T : Finset ι) :
    ((∏ i ∈ T, f i : ArithmeticFunction ℤ) : AF) =
      ∏ i ∈ T, (f i : AF) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, intCoe_mul, ih]


/-- Each x admits at most the two conjugate y-values. No estimate for
the Frobenius eigenvalues is used on the half-plane Re s > 2. -/
lemma elementary_trace {k : Type*} [Field k] [Finite k] (V : WeierstrassCurve k) :
    |(Nat.card k : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ)| ≤ (Nat.card k : ℤ) := by
  let := Fintype.ofFinite k
  have fibre (x : k) : ∃ t : k, ∀ y, V.toAffine.Equation x y →
      y = t ∨ y = -t - V.a₁*x - V.a₃ := by
    by_cases h : ∃ t, V.toAffine.Equation x t
    · obtain ⟨t, ht⟩ := h
      refine ⟨t, fun y hy => ?_⟩
      rw [WeierstrassCurve.Affine.equation_iff] at ht hy
      have e : (y-t)*(y+t+V.a₁*x+V.a₃) = 0 := by linear_combination hy - ht
      rcases mul_eq_zero.mp e with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linear_combination h)
    · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩
  choose t ht using fibre
  let nodes := univ.filter (fun xy : k × k => V.toAffine.Nonsingular xy.1 xy.2)
  let rhs (x : k) : Finset (k × k) := {(x,t x), (x,-t x - V.a₁*x - V.a₃)}
  have incl : nodes ⊆ univ.biUnion rhs := by
    rintro ⟨x,y⟩ hxy
    refine mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩
    rcases ht x y (mem_filter.mp hxy).2.1 with h | h <;> simp [rhs, h]
  have bound : nodes.card ≤ Fintype.card k * 2 := by
    apply (card_le_card incl).trans
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun x (_ : x ∈ (univ : Finset k)) =>
      (show (rhs x).card ≤ 2 from card_le_two))).trans_eq (by simp)
  have card : Nat.card V.toAffine.Point = nodes.card + 1 := by
    have e : Nat.card V.toAffine.Point = Nat.card (Option
        {p : k × k // V.toAffine.Nonsingular p.1 p.2}) :=
      Nat.card_congr V.toAffine.nonsingularPointEquiv
    rw [e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
  rw [card, Nat.card_eq_fintype_card, abs_le]
  omega

open Polynomial in
lemma local_shape {F R : Type*} [Field F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R F] [IsFractionRing R F]
    [Finite (ResidueField R)] (V : WeierstrassCurve F) :
    ∃ a b : ℤ, |a| ≤ (Nat.card (ResidueField R) : ℤ) ∧
      |b| ≤ (Nat.card (ResidueField R) : ℤ) ∧
      V.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
  let q := Nat.card (ResidueField R)
  have hp : (1 : ℤ) ≤ q := by exact_mod_cast (Finite.card_pos (α := ResidueField R))
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · exact ⟨_, q, elementary_trace ((V.minimal R).reduction R), by simp [q], rfl⟩
  · exact ⟨1,0,by simpa using hp,by simp,by simp⟩
  · exact ⟨-1,0,by simpa using hp,by simp,by simp⟩
  · exact ⟨0,0,by simp,by simp,by simp⟩

lemma local_data {q : ℕ} (hq : 1 < q) (P : Polynomial ℤ)
    (shape : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧
      P = 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)
    {s : ℂ} (hs : 2 < s.re) :
    let f : AF := ((ofPowerSeries q (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ArithmeticFunction ℤ) : AF)
    (∀ N, mass s N (f - 1) ≤ 6 * (q : ℝ) ^ (-(s.re - 1))) ∧
    LSeries f s = (Polynomial.aeval ((q : ℂ) ^ (-s)) P)⁻¹ := by
  obtain ⟨a,b,ha,hb,eq⟩ := shape
  let r := Int.castRingHom ℂ
  let A := (P : PowerSeries ℤ)
  have h0 : A.constantCoeff = (↑(1 : ℤˣ) : ℤ) := by simp [A,eq]
  have inv : (1 - (spike q 1 a - spike q 2 b)) *
      ((ofPowerSeries q (PowerSeries.invOfUnit A 1) : ArithmeticFunction ℤ) : AF) = 1 := by
    have hfirst : 1 - (spike q 1 a - spike q 2 b) = ofPowerSeries q (A.map r) := by
      unfold spike
      rw [← map_sub, ← map_one (ofPowerSeries q), ← map_sub]
      congr 1
      simp only [A, eq, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_C, PowerSeries.map_X,
        pow_one, r]
      simp only [eq_intCast]
      ring
    rw [hfirst, cast_local hq, ← map_mul, ← map_mul, PowerSeries.mul_invOfUnit A 1 h0,
      map_one, map_one]
  have bound (n : ℤ) (h : |n| ≤ q) : ‖(n : ℂ)‖ ≤ q := by
    rw [Complex.norm_intCast]
    exact_mod_cast h
  have h := local_inverse hq (bound a ha) (bound b hb) inv hs
  have ev : Polynomial.aeval ((q : ℂ)^(-s)) P =
      1 - (a : ℂ) * (q : ℂ) ^ (-s) + (b : ℂ) * ((q : ℂ) ^ (-s)) ^ 2 := by simp [eq]
  rw [ev]
  exact h

/- For the next estimate we use the nonzero residue at one, as in
constantterm/gln, DirichletSeriesPositivity/Places.lean (Apache-2.0). -/
lemma sum_ideal_norm (K : Type) [Field K] [NumberField K] {t : ℝ} (ht : 1 < t) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-t) := by
  have hres := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, hne, hx⟩ := (hres.and (Ioo_mem_nhdsGT ht)).exists
  let d (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hsum : LSeriesSummable d t := by
    apply LSeriesSummable.of_re_le_re (s := x) (by simpa using hx.2.le)
    by_contra hf
    exact hne (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ hf, mul_zero])
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
    summable_sigma_of_nonneg (fun _ => by simp only [Function.comp_apply]; positivity)]
  constructor
  · intro n
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  · have sm : Summable (LSeries.term d t) := hsum
    refine sm.norm.congr fun n => ?_
    have e (I : {a : Ideal (𝓞 K) // Ideal.absNorm a = n}) :
        ((fun J : Ideal (𝓞 K) => (Ideal.absNorm J : ℝ) ^ (-t)) ∘
          (Equiv.sigmaFiberEquiv fun J : Ideal (𝓞 K) => Ideal.absNorm J)) ⟨n,I⟩ =
        (n : ℝ) ^ (-t) := by simp [I.property]
    rw [tsum_congr e, tsum_const, LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn, show t ≠ 0 by linarith]
    · simp [d, Real.rpow_neg, div_eq_mul_inv]

theorem product (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K)
    [E.IsElliptic] (s : ℂ) (hs : 2 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (Polynomial.aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)))⁻¹)
      (E.LSeries s) := by
  classical
  let q (v : HeightOneSpectrum (𝓞 K)) := Ideal.absNorm v.asIdeal
  let P (v : HeightOneSpectrum (𝓞 K)) :=
    (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F (v : HeightOneSpectrum (𝓞 K)) := ofPowerSeries (q v) (P v)
  let u (v : HeightOneSpectrum (𝓞 K)) := 6 * (q v : ℝ) ^ (-(s.re - 1))
  have su : Summable u :=
    ((sum_ideal_norm K (t := s.re-1) (by linarith)).comp_injective
      (i := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      (fun _ _ h => HeightOneSpectrum.ext h)).mul_left 6
  have hn : Northcott q := ⟨fun n => (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) fun _ _ _ _ h => HeightOneSpectrum.ext h⟩
  have eq : E.LFunction = eulerProduct F := by
    simp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, F, q, P,
      card_residueField_adicCompletionIntegers_eq_absNorm]
  have ev (v : HeightOneSpectrum (𝓞 K)) :
      (∀ N, mass s N ((F v : AF) - 1) ≤ u v) ∧
      LSeries (F v : AF) s = (Polynomial.aeval ((q v : ℂ) ^ (-s))
        ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)))⁻¹ := by
    have fin : Finite (ResidueField (v.adicCompletionIntegers K)) :=
      Nat.finite_of_card_ne_zero (by
        rw [card_residueField_adicCompletionIntegers_eq_absNorm]
        exact Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
    have shape := local_shape (R := v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K))
    rw [card_residueField_adicCompletionIntegers_eq_absNorm] at shape
    exact local_data (NumberField.HeightOneSpectrum.one_lt_absNorm v) _ shape hs
  have h := euler (s := s) (fun v => (F v : AF)) u (fun v => (ev v).1) su
    (E.LFunction : AF) (fun n => by
      filter_upwards [tendsTo_eulerProduct_ofPowerSeries q P
        (fun v => by simp [P, WeierstrassCurve.localPowerSeries]) n] with T hT
      rw [intCoe_apply, eq, ← hT, ← intCoe_apply, cast_product])
  exact (h : HasProd _ (E.LSeries s)).congr_fun fun v => (ev v).2.symm

end
end EllipticDirichlet

-- Credit: @Magicalliuning

theorem OMA.solution : OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R3.H1 := by
  intro K _ _ E _ s hs
  exact EllipticDirichlet.product K E s hs
