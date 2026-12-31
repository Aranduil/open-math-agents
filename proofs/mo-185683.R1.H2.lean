import OMAReductions.R_mo_185683_R1
import Mathlib

-- Credit: @jdehorty
-- Source: https://mathoverflow.net/questions/185683 (Seva)
-- Formal statement: @petepp2
/-!
Number Rosettes, Justin Dehorty, https://doi.org/10.5281/zenodo.24490947
The mark is an odd prime sought in all return lengths. Switching a
failed base to its complementary factor keeps the lesser base small.
Degree of the cyclotomic and radical splitting field and the exact
contribution of each marked prime to the count of degree-one ideals.
Uses Justin Dehorty's A322906 and A261580 projects; the compositum argument
follows A322906/Layer.lean. Reduction on each root set is injective by the
two-variable geometric sum identity, so distinct automorphisms move one prime
above p to distinct primes.
-/
section
open Polynomial NumberField Ideal
open scoped Pointwise

/-- Odd prime radicals cannot enter an abelian extension of the rationals. -/
theorem irreducible_abelian (K : Type*) [Field K] [Algebra ℚ K] [IsAbelianGalois ℚ K]
    {l t : ℕ} (hp : l.Prime) (ho : Odd l) (ht : 1 < t) (hl : t < 2^l) :
    Irreducible (X^l-C (t:K)) :=
  X_pow_sub_C_irreducible_of_prime hp fun x h => by
    have hi : Irreducible (X^l-C (t:ℚ)) := X_pow_sub_C_irreducible_of_prime hp fun q he => by
      have e : q.num.natAbs^l = t := by
        simpa [Int.natAbs_pow] using congrArg (fun r : ℚ => r.num.natAbs) he
      have a : 1^l < q.num.natAbs^l := by rwa [one_pow, e]
      rw [← e, Nat.pow_lt_pow_iff_left hp.ne_zero] at hl
      rw [Nat.pow_lt_pow_iff_left hp.ne_zero] at a
      omega
    have := Fact.mk hi
    let A := AdjoinRoot (X^l-C (t:ℚ))
    have : IsAbelianGalois ℚ A :=
      .of_algHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) x (by simp [h]))
    let y : A →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℝ) ((t:ℝ)^(l:ℝ)⁻¹)
      (by simp [Real.rpow_inv_natCast_pow t.cast_nonneg hp.ne_zero])
    have key (f : A →ₐ[ℚ] ℝ) : f (AdjoinRoot.root _) ^ l = t := by
      simpa [sub_eq_zero] using! AdjoinRoot.aeval_algHom_eq_zero (X^l-C (t:ℚ)) f
    have : Subsingleton Gal(A/ℚ) := ⟨fun u v => AlgEquiv.coe_toAlgHom_injective <|
      AdjoinRoot.algHom_ext <| y.injective <| ho.pow_injective <| (key (y.comp u)).trans (key (y.comp v)).symm⟩
    exact hp.ne_one <| natDegree_X_pow_sub_C.symm.trans <|
      finrank_quotient_span_eq_natDegree.symm.trans <|
      (IsGalois.card_aut_eq_finrank ℚ A).symm.trans Nat.card_unique

/-- An automorphism keeping a prime above p fixes each root of X^n - c, if that polynomial splits and stays
separable modulo p. -/
theorem fix_root {K : Type*} [Field K] [NumberField K] {p n c : ℕ} [Fact p.Prime]
    (Q : Ideal (𝓞 K)) [Q.IsPrime] (hQ : (p:𝓞 K) ∈ Q) (g : Gal(K/ℚ)) (hg : g • Q = Q)
    (hn : n ∣ p-1) (hc : (c:ZMod p) ≠ 0) (hb : ∃ b : ZMod p, b^n = c) (x : K) (hx : x^n = c) :
    g x = x := by
  have hp : p.Prime := Fact.out
  have := hp.two_le
  have : NeZero (p-1) := ⟨by omega⟩
  have hn0 := Nat.pos_of_dvd_of_pos hn (by omega : 0 < p-1)
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y:K) = x :=
    ⟨⟨x, .of_pow hn0 (hx ▸ isIntegral_natCast c)⟩, rfl⟩
  have hy : y^n = c := RingOfIntegers.ext (by simpa using hx)
  have hgy : (g • y)^n = c := by
    rw [← smul_pow', hy]; exact map_natCast (MulSemiringAction.toRingHom _ _ g) c
  have : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ
  let i := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ Q)
  let ρ := Ideal.Quotient.mk Q
  have red : ρ (g • y) = ρ y := by
    obtain ⟨ζ, hζ⟩ := (HasEnoughRootsOfUnity.of_dvd (ZMod p) hn).prim
    obtain ⟨b, hb⟩ := hb
    obtain ⟨a, ha⟩ : ρ y ∈ i.range :=
      (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hb).mem_range_of_isRoot
        (X_pow_sub_C_ne_zero hn0 _) (by simp [← map_pow, hy])
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast, ← map_intCast ρ, Ideal.Quotient.eq] at ha
    have := smul_mem_pointwise_smul g _ _ ha
    rw [hg, smul_sub, show g • (a:𝓞 K) = a from map_intCast (MulSemiringAction.toRingHom _ _ g) a] at this
    exact Ideal.Quotient.eq.mpr (by simpa using Q.sub_mem ha this)
  have hy' : ρ y ≠ 0 := fun h => (map_ne_zero i).mpr hc <| by
    rw [map_natCast, ← map_natCast ρ, ← hy, map_pow, h, zero_pow hn0.ne']
  have hn' : (n : 𝓞 K ⧸ Q) ≠ 0 := fun h => by
    have := Nat.le_of_dvd hn0 ((CharP.cast_eq_zero_iff _ p n).mp h)
    have := Nat.le_of_dvd (by omega : 0 < p-1) hn
    omega
  refine congrArg (fun z : 𝓞 K => (z:K)) <| sub_eq_zero.mp <| (mul_eq_zero.mp <|
    (geom_sum₂_mul (g • y) y n).trans (by rw [hgy, hy, sub_self])).resolve_left fun h => ?_
  apply_fun ρ at h
  rw [RingHom.map_geom_sum₂, red, geom_sum₂_self, map_zero] at h
  exact mul_ne_zero hn' (pow_ne_zero _ hy') h

theorem OMA.solution : OMA.R_mo_185683_R1.H2 := by
  intro l t p hl ho ht hb hp hd hr K _
  have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  have hm : 0 < Nat.lcm l t := Nat.lcm_pos hl.pos (by omega)
  have htz : (t : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have := (Nat.le_of_dvd hm (Nat.dvd_lcm_right l t)).trans (Nat.le_of_dvd (by omega) hd)
    omega
  have : IsSplittingField ℚ K (cyclotomic (Nat.lcm l t) ℚ * (X^l-C (t:ℚ))) := by
    convert IsSplittingField.splittingField (cyclotomic (Nat.lcm l t) ℚ * (X^l-C (t:ℚ)))
    subsingleton
  have : IsGalois ℚ K :=
    { to_normal := Normal.of_isSplittingField (cyclotomic (Nat.lcm l t) ℚ * (X^l-C (t:ℚ))) }
  obtain ⟨⟨Q, _, _⟩⟩ := (inferInstance : Nonempty ((span {(p:ℤ)}).primesOver (𝓞 K)))
  have hQ : (p:𝓞 K) ∈ Q := by
    simpa using (mem_of_liesOver Q (span {(p:ℤ)}) p).mp (mem_span_singleton_self _)
  have inj : Function.Injective fun σ : Gal(K/ℚ) => primesOver.mk (span {(p:ℤ)}) (σ • Q) := by
    intro σ τ h
    have hg : (σ⁻¹ * τ) • Q = Q := by
      rw [mul_smul, ← show σ • Q = τ • Q from congrArg Subtype.val h, inv_smul_smul]
    refine inv_mul_eq_one.mp <| AlgEquiv.coe_toAlgHom_injective <| AlgHom.ext_of_adjoin_eq_top
      (IsSplittingField.adjoin_rootSet K (cyclotomic (Nat.lcm l t) ℚ * (X^l-C (t:ℚ)))) fun x hx => ?_
    have he := (mem_rootSet'.mp hx).2
    rw [map_mul, mul_eq_zero] at he
    rcases he with he | he
    · exact fix_root Q hQ _ hg hd (c := 1) (by simp) ⟨1, by simp⟩ x (by
        simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero (cyclotomic.dvd_X_pow_sub_one _ ℚ) he)
    · exact fix_root Q hQ _ hg ((Nat.dvd_lcm_left l t).trans hd) htz hr x (by simpa [sub_eq_zero] using he)
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p:ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective _ ⟨inj, fun P =>
    (exists_smul_eq_of_isGaloisGroup (span {(p:ℤ)}) Q P.1 Gal(K/ℚ)).imp fun _ => Subtype.ext⟩,
    mul_eq_left₀ Nat.card_pos.ne'] at h
  have hf (P : (span {(p:ℤ)}).primesOver (𝓞 K)) : P.1.absNorm = p := by
    rw [← pow_inertiaDeg p P.1, ← inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal(K/ℚ),
      Nat.eq_one_of_mul_eq_one_left h, pow_one]
  have deg : Module.finrank ℚ K = l*(Nat.lcm l t).totient := by
    have : NeZero (Nat.lcm l t) := ⟨hm.ne'⟩
    let F := CyclotomicField (Nat.lcm l t) ℚ
    have : IsCyclotomicExtension {Nat.lcm l t} ℚ F := CyclotomicField.isCyclotomicExtension _ _
    have := IsCyclotomicExtension.isAbelianGalois {Nat.lcm l t} ℚ F
    have := IsCyclotomicExtension.splitting_field_cyclotomic (Nat.lcm l t) ℚ F
    have z := (IsCyclotomicExtension.zeta_spec (Nat.lcm l t) ℚ F).pow hm
      (Nat.div_mul_cancel (Nat.dvd_lcm_left l t)).symm
    have hi := irreducible_abelian F hl ho ht hb
    have := Fact.mk hi
    let A := AdjoinRoot (X^l-C (t:F))
    have e : (X^l-C (t:ℚ)).map (algebraMap ℚ F) = X^l-C (t:F) := by simp [C_eq_natCast]
    have : IsSplittingField F A ((X^l-C (t:ℚ)).map (algebraMap ℚ F)) := by
      rw [e]
      exact isSplittingField_AdjoinRoot_X_pow_sub_C ⟨_, (mem_primitiveRoots hl.pos).mpr z⟩ hi
    have := IsSplittingField.mul (K:=F) A (cyclotomic (Nat.lcm l t) ℚ) (X^l-C (t:ℚ))
      (cyclotomic_ne_zero _ _) (X_pow_sub_C_ne_zero hl.pos _)
    rw [← ((IsSplittingField.algEquiv A (cyclotomic (Nat.lcm l t) ℚ * (X^l-C (t:ℚ)))).trans
        (IsSplittingField.algEquiv K _).symm).toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank ℚ F A, IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat hm),
      mul_comm l]
    exact congrArg _ (finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_sub_C)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hf), ← deg, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_le_card_of_injective _ inj

end
