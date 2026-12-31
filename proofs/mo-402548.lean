import OMAStatements.S_mo_402548

/-!
A Noetherian domain with two height-two primes sharing no nonzero prime.

The mathematical counterexample is classical: Stephen McAdam,
A Noetherian Example, Communications in Algebra 4 (1976), 245–247,
doi:10.1080/00927877608822104. See also H. C. Hutchins,
Examples of Commutative Rings, Example 170, pp. 142–143.

We can omit the semilocalization in the presentation in Hutchins. Work over
A = ℚ[[x]] with R = A[y,z]/(xz - y(y+1)). The two primes are the kernels of the
evaluations x = z = 0, y = s, for s = 0 and s = -1. They have height two: each
contains the prime given by x = 0, y = s, and dim R ≤ dim A[y,z] - 1 = 2.
A nonzero prime below both contracts to a nonzero prime of A[y] missing x.
Weierstrass preparation and division show that a prime element of it factors
nontrivially.
-/

noncomputable section

open Polynomial AdjoinRoot

abbrev mcD := PowerSeries ℚ

def mcA : Polynomial mcD := C PowerSeries.X

theorem mcA_prime : Prime mcA := prime_C_iff.mpr PowerSeries.X_prime

/-- `x * z - y * (y + 1)`, as a polynomial in `z`. -/
def mcRel : Polynomial (Polynomial mcD) := C mcA * X + C (-(X * (X + 1)))

abbrev mcR := AdjoinRoot mcRel

theorem mcRel_irr : Irreducible mcRel :=
  irreducible_C_mul_X_add_C mcA_prime.ne_zero <|
    mcA_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun h => (PowerSeries.X_prime (R := ℚ)).not_isUnit <|
      (monic_X.mul (monic_X_add_C 1)).isPrimitive _ (by simpa [mcA] using dvd_neg.mp h)

instance : IsDomain mcR := isDomain_of_prime mcRel_irr.prime

theorem mcX_ne : of mcRel mcA ≠ 0 :=
  (map_ne_zero_iff _ <| of.injective_of_degree_ne_zero <|
    (degree_linear mcA_prime.ne_zero).trans_ne one_ne_zero).mpr mcA_prime.ne_zero

theorem mc_rel : of mcRel mcA * root mcRel = of mcRel (X * (X + 1)) := by
  have h : mk mcRel (C mcA * X + C (-(X * (X + 1)))) = 0 := mk_self
  rwa [map_add, map_mul, mk_C, mk_C, mk_X, map_neg, add_neg_eq_zero] at h

def mcEps (s : mcD) (hs : s = 0 ∨ s = -1) : mcR →+* Polynomial ℚ :=
  lift (C.comp (PowerSeries.constantCoeff.comp (evalRingHom s))) X (by
    rcases hs with rfl | rfl <;> simp [mcRel, mcA])

def mcP (s : mcD) (hs : s = 0 ∨ s = -1) : Ideal mcR :=
  RingHom.ker ((evalRingHom 0).comp (mcEps s hs))

theorem mc_height (s : mcD) (hs : s = 0 ∨ s = -1) : (mcP s hs).height = 2 := by
  have := RingHom.ker_isPrime (mcEps s hs)
  have : (mcP s hs).IsPrime := RingHom.ker_isPrime _
  refine le_antisymm ?_ ?_
  · have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (r := mcRel)
      (mem_nonZeroDivisors_of_ne_zero mcRel_irr.ne_zero)
    rw [ringKrullDim_of_isNoetherianRing, ringKrullDim_of_isNoetherianRing,
      IsDiscreteValuationRing.ringKrullDim_eq_one mcD] at h
    exact WithBot.coe_le_coe.mp <| (Ideal.height_le_ringKrullDim_of_ne_top this.ne_top).trans <|
      ENat.WithBot.add_le_add_one_right_iff.mp h
  · have h₁ : ⊥ < RingHom.ker (mcEps s hs) := bot_lt_iff_ne_bot.mpr <| (Submodule.ne_bot_iff _).mpr
      ⟨of mcRel mcA, by simp [mcEps, mcA], mcX_ne⟩
    have h₂ : RingHom.ker (mcEps s hs) < mcP s hs := SetLike.lt_iff_le_and_exists.mpr
      ⟨fun r hr => by simp_all [mcP], root mcRel, by simp [mcP, mcEps], by simp [mcEps]⟩
    exact (add_le_add (le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime h₁)) le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime h₂)

theorem mc_dvd {A : Type} [CommRing A] {I : Ideal A} [IsAdicComplete I A] {w g : A[X]}
    (H : w.IsDistinguishedAt I) (h : (w : PowerSeries A) ∣ g) : w ∣ g := by
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at h ⊢
  exact H.algEquivQuotient.injective (h.trans (map_zero _).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402548.main) :=
  fun H => by
  obtain ⟨T, hp, hn, hs⟩ := H mcR (mcP 0 (.inl rfl)) (mcP (-1) (.inr rfl))
    (RingHom.ker_isPrime _) (RingHom.ker_isPrime _) (mc_height _ _) (mc_height _ _)
  have hx : of mcRel mcA ∉ T := fun hx => by
    have h : of mcRel (X * (X + 1)) ∈ T := mc_rel ▸ T.mul_mem_right _ hx
    rw [map_mul] at h
    rcases hp.mem_or_mem h with hy | hy
    · have := (hs hy).2
      simp [mcP, mcEps] at this
    · have := (hs hy).1
      simp [mcP, mcEps] at this
  obtain ⟨r, hr, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨p, rfl⟩ := mk_surjective r
  obtain ⟨c, h⟩ : ∃ c, of mcRel c = of mcRel mcA ^ p.natDegree * mk mcRel p :=
    ⟨(p.scaleRoots mcA).eval (X * (X + 1)), by
      rw [← eval₂_at_apply, ← mc_rel, scaleRoots_eval₂_mul, ← aeval_eq]; rfl⟩
  obtain ⟨g, hg, hgp⟩ := (hp.comap (of mcRel)).exists_mem_prime_of_ne_bot <|
    (Submodule.ne_bot_iff _).mpr ⟨c, show of mcRel c ∈ T from h ▸ T.mul_mem_left _ hr,
      fun e => mul_ne_zero (pow_ne_zero _ mcX_ne) hr₀ (by rw [← h, e, map_zero])⟩
  have e₀ : PowerSeries.constantCoeff (g.eval 0) = 0 := by simpa [mcP, mcEps] using (hs hg).1
  have e₁ : PowerSeries.constantCoeff (g.eval (-1)) = 0 := by simpa [mcP, mcEps] using (hs hg).2
  have : IsAdicComplete (IsLocalRing.maximalIdeal mcD) mcD := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  obtain ⟨w, u, F⟩ := PowerSeries.exists_isWeierstrassFactorization (g := (g : PowerSeries mcD)) <| by
    rw [← polynomial_map_coe, ne_eq, coe_eq_zero_iff]
    refine fun e => hx <| (T.comap (of mcRel)).mem_of_dvd
      (mcA_prime.associated_of_dvd hgp <| (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_).symm.dvd hg
    rw [← Ideal.mem_span_singleton, ← PowerSeries.maximalIdeal_eq_span_X,
      ← IsLocalRing.residue_eq_zero_iff, ← coeff_map, e, coeff_zero]
  obtain ⟨v, rfl⟩ := mc_dvd F.isDistinguishedAt ⟨u, F.eq_mul⟩
  rcases hgp.irreducible.isUnit_or_isUnit rfl with hu | hu
  · have : IsUnit ((w * v : Polynomial mcD) : PowerSeries mcD) :=
      F.eq_mul ▸ (hu.map coeToPowerSeries.ringHom).mul F.isUnit
    have := (PowerSeries.isUnit_iff_constantCoeff.mp this).map PowerSeries.constantCoeff
    rw [constantCoeff_coe, coeff_zero_eq_eval_zero, e₀] at this
    exact not_isUnit_zero this
  · have hw : IsUnit (w.eval (-1)) := IsLocalRing.notMem_maximalIdeal.mp fun h => by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [← eval_map_apply, F.isDistinguishedAt.map_eq_X_pow, eval_pow, eval_X, map_neg, map_one] at this
      exact (isUnit_one.neg.pow _).ne_zero this
    exact ((hw.mul (hu.map (evalRingHom (-1)))).map PowerSeries.constantCoeff).ne_zero
      (by rwa [eval_mul] at e₁)

end
