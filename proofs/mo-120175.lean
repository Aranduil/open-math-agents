import OMAStatements.S_mo_120175

-- Credit: @Dugongue (statement), @romechenko (first disproof), @williamcao9854-cell (prior shortening).
-- Source: https://mathoverflow.net/a/516209 (Peter Mueller, odd-characteristic construction).
-- @hb6026-blip: use irreducible induction and rule out common roots of the polynomial and derivative.

/-!
# Counterexample: a polynomial over an infinite field missing only one value

Following Peter Müller's characteristic-3 construction, let `k = F_3(t)`, let `E`
be its separable closure, and take a maximal intermediate field `K ⊆ E` omitting
a chosen square root `z` of `t`. Then every nonlinear separable irreducible over
`K` has even degree (hence every odd-degree separable polynomial over `K` has a
root), while `t` is neither a square nor a cube in `K`. Consequently
`f(X) = (X^2 - t)(X^3 - t)` omits `0`, yet attains every `c ≠ 0` (at `0` when
`c = t^2`, and via a root of the separable quintic `f(X) - c` otherwise).
-/

open Polynomial IntermediateField

namespace OMA.P_mo_120175

private lemma maximal_omitting {k E : Type*} [Field k] [Field E] [Algebra k E]
    (z : E) (hz : z ∉ (⊥ : IntermediateField k E)) :
    ∃ K : IntermediateField k E, z ∉ K ∧
      ∀ L : IntermediateField k E, K ≤ L → z ∉ L → L ≤ K := by
  obtain ⟨K, _, hK⟩ := zorn_le_nonempty₀ {K : IntermediateField k E | z ∉ K}
    (fun c hc hchain Y hY => by
      have : Nonempty c := ⟨⟨Y, hY⟩⟩
      have hdir : Directed (· ≤ ·) (fun L : c => L.1) := hchain.directedOn.directed_val
      refine ⟨⨆ L : c, L.1, fun hzsup => ?_, fun L hL => le_iSup (fun L : c => L.1) ⟨L, hL⟩⟩
      rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at hzsup
      obtain ⟨L, hL⟩ := hzsup
      exact hc L.2 hL) ⊥ hz
  exact ⟨K, hK.1, fun L hle hav => hK.2 hav hle⟩

private lemma odd_separable_has_root {k E : Type*} [Field k] [Field E] [Algebra k E]
    [IsSepClosed E] {K : IntermediateField k E} {z : E} {a : k}
    (hz : z ∉ K) (hzsq : z ^ 2 = algebraMap k E a)
    (hmax : ∀ L : IntermediateField k E, K ≤ L → z ∉ L → L ≤ K)
    (hsq : ∀ y : K, y ^ 2 ≠ algebraMap k K a)
    {p : K[X]} (hsep : p.Separable) (hodd : Odd p.natDegree) :
    ∃ x : K, p.eval x = 0 := by
  have hex : ∃ q : K[X], Irreducible q ∧ q ∣ p ∧ Odd q.natDegree := by
    clear hsep
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => simp at hodd
    | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at hodd
    | mul p q hp hq ih =>
      rw [natDegree_mul hq.ne_zero hp] at hodd
      by_cases he : Even q.natDegree
      · obtain ⟨r, hr, hd, ho⟩ := ih ((Nat.odd_add'.mp hodd).mpr he)
        exact ⟨r, hr, hd.trans (dvd_mul_left p q), ho⟩
      · exact ⟨q, hq, dvd_mul_right q p, Nat.not_even_iff_odd.mp he⟩
  obtain ⟨q, hq_irr, hq_dvd, hq_odd⟩ := hex
  have hq_sep : q.Separable := hsep.of_dvd hq_dvd
  have hq_deg1 : q.natDegree = 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero E q (degree_pos_of_irreducible hq_irr).ne' hq_sep
    have hxk : x ∉ K := fun hxK =>
      hq_irr.not_isRoot_of_natDegree_ne_one hne ((algebraMap K E).injective (by
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (⟨x, hxK⟩ : K)]; exact hx))
    have hzl : z ∈ K⟮x⟯ := by_contra fun hav =>
      hxk (hmax (K⟮x⟯.restrictScalars k) (fun y hy => K⟮x⟯.algebraMap_mem ⟨y, hy⟩) hav
        (mem_adjoin_simple_self K x))
    let r : K[X] := X ^ 2 - C (algebraMap k K a)
    have hr_mon : r.Monic := monic_X_pow_sub_C _ (by decide)
    have hr_irr : Irreducible r := irreducible_of_degree_le_three_of_not_isRoot
      (by simp [r]) fun y hy => hsq y (sub_eq_zero.mp (by simpa [r, IsRoot.def] using hy))
    have hr_ev : aeval z r = 0 := by
      simp [r, hzsq, ← IsScalarTower.algebraMap_apply k K E]
    have hi : IsIntegral K x := (show IsAlgebraic K x from ⟨q, hq_irr.ne_zero, hx⟩).isIntegral
    have hdvd := IntermediateField.finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr hzl)
    rw [adjoin.finrank ⟨r, hr_mon, hr_ev⟩,
      (minpoly.eq_of_irreducible_of_monic hr_irr hr_ev hr_mon).symm,
      adjoin.finrank hi, ← minpoly.eq_of_irreducible hq_irr hx,
      natDegree_X_pow_sub_C, natDegree_mul_leadingCoeff_inv _ hq_irr.ne_zero] at hdvd
    exact Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr hdvd)
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hq_irr.ne_zero, hq_deg1]; rfl)
  obtain ⟨u, rfl⟩ := hq_dvd
  exact ⟨x, by rw [eval_mul, hx, zero_mul]⟩

private lemma example_separable {K : Type*} [Field K] [CharP K 3]
    {t c : K} (hc : c ≠ 0) (htc : t ^ 2 ≠ c) :
    (((X ^ 2 - C t) * (X ^ 3 - C t) - C c : K[X])).Separable := by
  let b : K[X] := X ^ 3 - C t
  let p : K[X] := (X ^ 2 - C t) * b - C c
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hn2 : (2 : K) ≠ 0 := by
    have h := CharP.cast_eq_zero_iff K 3 2; norm_num at h; exact h
  have hd : p.derivative = C 2 * X * b := by
    simp only [p, b, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
      Nat.cast_ofNat, h3, map_zero, zero_mul, sub_zero, mul_zero, add_zero]
    ring
  rw [separable_def, hd]
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) p _).mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · left
    simpa [p, b, sub_eq_zero, sq] using (algebraMap K (AlgebraicClosure K)).injective.ne htc
  by_cases hb : aeval x b = 0
  · left
    simpa [p, hb] using (algebraMap K (AlgebraicClosure K)).injective.ne hc
  · right
    rw [map_mul, map_mul, aeval_C, aeval_X]
    exact mul_ne_zero (mul_ne_zero (by simpa using
      (algebraMap K (AlgebraicClosure K)).injective.ne hn2) hx) hb

end OMA.P_mo_120175

open Polynomial IntermediateField OMA.P_mo_120175 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120175.main) := by
  intro hmain
  let k := RatFunc (ZMod 3)
  let E := SeparableClosure k
  let t : k := RatFunc.X
  have : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  have : CharP E 3 := charP_of_injective_algebraMap (algebraMap k E).injective 3
  have hnotpow : ∀ (m : ℕ), m = 2 ∨ m = 3 → ∀ x : k, x ^ m ≠ t := by
    intro m hm x hx
    have hx0 : x ≠ 0 := fun h0 => RatFunc.X_ne_zero (show t = 0 by
      rw [← hx, h0, zero_pow]; rcases hm with rfl | rfl <;> decide)
    rcases hm with rfl | rfl
    · have h := congrArg RatFunc.intDegree hx
      rw [sq, RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h; omega
    · have h := congrArg RatFunc.intDegree hx
      rw [pow_succ, sq, RatFunc.intDegree_mul (mul_ne_zero hx0 hx0) hx0,
        RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h; omega
  have : NeZero (2 : E) := ⟨by simpa using (CharP.cast_eq_zero_iff E 3 2).not.mpr (by decide : ¬ 3 ∣ 2)⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap k E t) 2
  have hzbot : z ∉ (⊥ : IntermediateField k E) := fun h => by
    obtain ⟨y, hy⟩ := mem_bot.mp h
    exact hnotpow 2 (Or.inl rfl) y ((algebraMap k E).injective (by rw [map_pow, hy, hz]))
  obtain ⟨K, hzK, hmax⟩ := maximal_omitting z hzbot
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have : Infinite k := Infinite.of_injective (algebraMap (Polynomial (ZMod 3)) k) (RatFunc.algebraMap_injective _)
  have : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  let a : K := algebraMap k K t
  have hsq : ∀ y : K, y ^ 2 ≠ a := fun y hy => by
    have heq : (y : E) ^ 2 = z ^ 2 := by
      rw [hz, IsScalarTower.algebraMap_apply k K E]
      exact (map_pow (algebraMap K E) y 2).symm.trans (congrArg (algebraMap K E) hy)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact hzK (h ▸ y.2)
    · exact hzK (neg_mem_iff.mp (h ▸ y.2))
  let f : K[X] := (X ^ 2 - C a) * (X ^ 3 - C a)
  have hnsurj : ¬ Function.Surjective (fun x : K => f.eval x) := fun h => by
    obtain ⟨x, hx⟩ := h 0
    simp only [f, eval_mul, eval_sub, eval_pow, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
    rcases hx with h2 | h3
    · exact hsq x h2
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hx3 : (x : E) ^ 3 = algebraMap k E t := by
        rw [IsScalarTower.algebraMap_apply k K E]
        exact (map_pow (algebraMap K E) x 3).symm.trans (congrArg (algebraMap K E) h3)
      have heq := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' k E (x : E) 3
      have hlo : k⟮(x : E) ^ 3⟯ ≤ (⊥ : IntermediateField k E) :=
        adjoin_simple_le_iff.mpr (mem_bot.mpr ⟨t, hx3.symm⟩)
      obtain ⟨y, hy⟩ := mem_bot.mp (hlo (heq ▸ mem_adjoin_simple_self k (x : E)))
      exact hnotpow 3 (Or.inr rfl) y ((algebraMap k E).injective (by rw [map_pow, hy, hx3]))
  have hfin : (Set.range (fun x : K => f.eval x))ᶜ.Finite :=
    (Set.finite_singleton (0 : K)).subset fun c hc => Set.mem_singleton_iff.mpr (by_contra fun hc0 => hc (by
      by_cases hct : a ^ 2 = c
      · exact ⟨0, by simpa [f, sq] using hct⟩
      · have hdeg : (f - C c).natDegree = 5 := by
          rw [natDegree_sub_C, natDegree_mul (X_pow_sub_C_ne_zero (by decide) a)
            (X_pow_sub_C_ne_zero (by decide) a), natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]
        obtain ⟨y, hy⟩ := odd_separable_has_root hzK hz hmax hsq (example_separable hc0 hct)
          (by rw [hdeg]; decide)
        exact ⟨y, by simpa only [eval_sub, eval_C, sub_eq_zero] using hy⟩))
  exact hfin.not_infinite (hmain K f hnsurj)
