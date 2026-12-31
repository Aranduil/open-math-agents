import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/- Standalone conditional sharp exceptional estimate. Prime-power Weil is supplied explicitly, not synthesized. -/
/-!
The sharp single-level exceptional estimate from the prime-power Kloosterman bound.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory Set
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
noncomputable section
structure ArithmeticInputs : Prop where
  primePowerWeil : ∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→
     letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
     ‖∑ u:ZMod (p^k),if IsUnit u then
       ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
     ≤ ((k+1:ℕ):ℝ)*Real.sqrt (p^k:ℕ)
end
end
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanCRT -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem stdAddChar_mul_modulus (q r : ℕ) [NeZero q] [NeZero r] (z : ℤ) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * (z : ZMod (q * r))) =
      ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast r, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp
theorem zmod_map_inv_of_isUnit {q r : ℕ} (f : ZMod q →+* ZMod r)
    {u : ZMod q} (hu : IsUnit u) : f u⁻¹ = (f u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (Units.coe_map_inv f.toMonoidHom v).symm.trans
    (ZMod.inv_coe_unit (Units.map f.toMonoidHom v)).symm
theorem stdAddChar_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have hab : (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    simpa only [Nat.cast_one, add_comm] using hh.symm
  have he : (a : ZMod (m * n)) =
      (n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n)) +
      (m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n)) := by
    have hh := congrArg (fun t : ℤ ↦ (t : ZMod (m * n))) (congrArg (· * a) hab)
    push_cast at hh
    push_cast
    linear_combination -hh
  have hn : ZMod.stdAddChar
      ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) =
      ZMod.stdAddChar ((m.gcdA n * a : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast m, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  calc
    _ = ZMod.stdAddChar
        ((n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n))) *
        ZMod.stdAddChar
        ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) := by
      rw [← AddChar.map_add_eq_mul, ← he]
    _ = _ := by
      rw [stdAddChar_mul_modulus, hn]
      simp only [map_intCast, Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]
theorem completeKloosterman_crt (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) (a d : ℤ) :
    completeKloosterman (m * n) (a : ZMod (m * n)) d =
      completeKloosterman m ((a * m.gcdB n : ℤ) : ZMod m) (d * m.gcdB n) *
      completeKloosterman n ((a * m.gcdA n : ℤ) : ZMod n) (d * m.gcdA n) := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hu (u : ZMod (m * n)) : IsUnit u ↔ IsUnit (f u) ∧ IsUnit (g u) := by
    constructor
    · intro hh
      exact ⟨hh.map f, hh.map g⟩
    · intro hh
      have he : IsUnit (e u) := Prod.isUnit_iff.mpr hh
      simpa using he.map e.symm.toRingHom
  simp_rw [completeKloosterman_eq]
  rw [sum_mul]
  simp_rw [mul_sum]
  let F := fun p : ZMod m × ZMod n ↦
      (if IsUnit p.1 then ZMod.stdAddChar
        (((a * m.gcdB n : ℤ) : ZMod m) * p.1 +
          ((d * m.gcdB n : ℤ) : ZMod m) * p.1⁻¹) else 0) *
      (if IsUnit p.2 then ZMod.stdAddChar
        (((a * m.gcdA n : ℤ) : ZMod n) * p.2 +
          ((d * m.gcdA n : ℤ) : ZMod n) * p.2⁻¹) else 0)
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, F (x, y)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  change (if IsUnit u then _ else _) =
    (if IsUnit (f u) then _ else _) * (if IsUnit (g u) then _ else _)
  by_cases hunit : IsUnit u
  · have hfg := (hu u).mp hunit
    simp only [hunit, hfg.1, hfg.2, if_true]
    rw [stdAddChar_crt m n h]
    change ZMod.stdAddChar ((m.gcdB n : ZMod m) *
        f ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) *
        g ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) = _
    simp only [map_add, map_mul, map_intCast, zmod_map_inv_of_isUnit _ hunit,
      Int.cast_mul]
    rw [show f u = (e.toEquiv u).1 from rfl, show g u = (e.toEquiv u).2 from rfl]
    congr 2 <;> ring
  · have hfg := not_and_or.mp (mt (hu u).mpr hunit)
    rcases hfg with hf | hg
    · simp [hunit, hf]
    · simp [hunit, hg]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
private theorem sum_comp_surjective_mul_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, F (f x)) =
      (Fintype.card G : ℂ) * ∑ y : H, F y := by
  have shift (y : H) : ∑ x : G, F (y * f x) = ∑ x : G, F (f x) := by
    obtain ⟨v, rfl⟩ := hf y
    have ht := Equiv.sum_comp (Equiv.mulLeft v) (fun x : G ↦ F (f x))
    change ∑ x : G, F (f (v * x)) = _ at ht
    simpa only [map_mul] using ht
  have shiftR (x : H) : ∑ y : H, F (y * x) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight x) F
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [shift, sum_const,
      card_univ, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by
      simp_rw [shiftR]
      simp
theorem stdAddChar_mul_modulus_cast (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * z) =
      ZMod.stdAddChar (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  simpa only [map_intCast] using stdAddChar_mul_modulus q r z
theorem completeKloosterman_common_factor_mul (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    (q.totient : ℂ) *
        completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      ((q * r).totient : ℂ) * completeKloosterman q (a : ZMod q) d := by
  let h : q ∣ q * r := Nat.dvd_mul_right q r
  let f := ZMod.unitsMap h
  let F : (ZMod q)ˣ → ℂ := fun u ↦
    ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) + (d : ZMod q) * (↑u⁻¹ : ZMod q))
  have phase (u : (ZMod (q * r))ˣ) :
      ZMod.stdAddChar (((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) = F (f u) := by
    rw [show ((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r)) =
        (r : ZMod (q * r)) * ((a : ZMod (q * r)) * (↑u : ZMod (q * r)) +
          (d : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) by push_cast; ring]
    rw [stdAddChar_mul_modulus_cast]
    simp only [map_add, map_mul, map_intCast]
    rfl
  simp_rw [completeKloosterman_eq_sum_units, phase]
  simpa only [ZMod.card_units_eq_totient] using
    sum_comp_surjective_mul_card f (ZMod.unitsMap_surjective h) F
theorem completeKloosterman_common_factor (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      (((q * r).totient : ℂ) / (q.totient : ℂ)) *
        completeKloosterman q (a : ZMod q) d := by
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_left_cancel₀ hq)
  rw [completeKloosterman_common_factor_mul]
  field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobalPrimePower -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_completeKloosterman_congr_modulus (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
theorem localGlobal_completeKloosterman_one (a d : ℤ) :
    completeKloosterman 1 (a : ZMod 1) d = 1 := by
  rw [completeKloosterman_eq_sum_units]
  have hz (z : ZMod 1) : z = 0 := Subsingleton.elim _ _
  simp [hz]
theorem localGlobal_prime_power_descent_norm (p k : ℕ) [Fact p.Prime] (a d : ℤ) :
    ‖completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
        (p * d)‖ ≤
      (p : ℝ) * ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ := by
  have hp : p.Prime := Fact.out
  have hφ : (p ^ (k + 1)).totient ≤ p * (p ^ k).totient := by
    cases k with
    | zero => simpa using Nat.totient_le p
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
      exact le_of_eq (by ring)
  have hpos : (0 : ℝ) < (p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hs : completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
      (p * d) = ((p ^ (k + 1)).totient : ℂ) / ((p ^ k).totient : ℂ) *
        completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d := by
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ p k),
      completeKloosterman_common_factor]
    rw [pow_succ]
  rw [hs, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hφ
theorem localGlobal_gcd_scale (p n : ℕ) (a d : ℤ) :
    (p * n).gcd ((p * a : ℤ).natAbs.gcd (p * d : ℤ).natAbs) =
      p * n.gcd (a.natAbs.gcd d.natAbs) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
theorem localGlobal_sqrt_scale (p n g : ℕ) :
    Real.sqrt (p * g : ℕ) * Real.sqrt (p * n : ℕ) =
      (p : ℝ) * Real.sqrt g * Real.sqrt n := by
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt g * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring
theorem completeKloosterman_prime_power_weil_of_primitive
    (p : ℕ) [Fact p.Prime]
    (hlocal : ∀ (k : ℕ) (a d : ℤ), (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) (a d : ℤ) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k).gcd (a.natAbs.gcd d.natAbs)) *
        Real.sqrt (p ^ k : ℕ) := by
  induction k generalizing a d with
  | zero =>
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p),
      localGlobal_completeKloosterman_one]
    simp
  | succ k ih =>
    by_cases hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d
    · apply (hlocal (k + 1) a d hprimitive).trans
      have hg : (1 : ℝ) ≤ Real.sqrt ((p ^ (k + 1)).gcd (a.natAbs.gcd d.natAbs)) :=
        Real.one_le_sqrt.mpr (by
          exact_mod_cast Nat.gcd_pos_of_pos_left (a.natAbs.gcd d.natAbs)
            (pow_pos (Fact.out : p.Prime).pos (k + 1)))
      have hs := mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ (k + 1) : ℕ))
    · obtain ⟨a', rfl⟩ := (not_or.mp hprimitive).1 |> not_not.mp
      obtain ⟨d', rfl⟩ := (not_or.mp hprimitive).2 |> not_not.mp
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) (a' : ZMod (p ^ k)) d'‖ :=
          localGlobal_prime_power_descent_norm p k a' d'
        _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
            Real.sqrt ((p ^ k).gcd (a'.natAbs.gcd d'.natAbs)) *
            Real.sqrt (p ^ k : ℕ)) :=
          mul_le_mul_of_nonneg_left (ih a' d') (Nat.cast_nonneg p)
        _ = ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((p ^ (k + 1)).gcd
              ((p * a' : ℤ).natAbs.gcd (p * d' : ℤ).natAbs)) *
              Real.sqrt (p ^ (k + 1) : ℕ)) := by
          rw [pow_succ', localGlobal_gcd_scale, localGlobal_sqrt_scale]
          ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast Nat.le_succ k
theorem localGlobal_card_divisors_prime_power (p k : ℕ) [Fact p.Prime] :
    (p ^ k).divisors.card = k + 1 := by
  simp [Nat.divisors_prime_pow (Fact.out : p.Prime)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLocalGlobal -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
theorem localGlobal_gcd_twist (q : ℕ) (b a d : ℤ) (hb : q.Coprime b.natAbs) :
    q.gcd ((a * b).natAbs.gcd (d * b).natAbs) = q.gcd (a.natAbs.gcd d.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
  exact hb.symm.gcd_mul_right_cancel_right _
theorem localGlobal_gcd_coprime_mul (m n g : ℕ) (h : m.Coprime n) :
    (m * n).gcd g = m.gcd g * n.gcd g := by
  simpa only [Nat.gcd_comm] using h.gcd_mul g
theorem localGlobal_weil_envelope_mul (m n g : ℕ) (h : m.Coprime n) :
    ((m * n).divisors.card : ℝ) * Real.sqrt ((m * n).gcd g) * Real.sqrt (m * n : ℕ) =
      ((m.divisors.card : ℝ) * Real.sqrt (m.gcd g) * Real.sqrt m) *
        ((n.divisors.card : ℝ) * Real.sqrt (n.gcd g) * Real.sqrt n) := by
  rw [h.card_divisors_mul, localGlobal_gcd_coprime_mul m n g h]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (m.gcd g)),
    Real.sqrt_mul (Nat.cast_nonneg m)]
  ring
theorem completeKloosterman_weil_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) * Real.sqrt q := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (a d : ℤ),
      ‖completeKloosterman q (a : ZMod q) d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
          Real.sqrt q := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq a d
      let : Fact p.Prime := ⟨hp⟩
      rw [localGlobal_card_divisors_prime_power]
      exact completeKloosterman_prime_power_weil_of_primitive p
        (fun k a d ↦ hlocal p k inferInstance a d) k a d
    · intro m n hm hn hmn hmBound hnBound hq a d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      rw [completeKloosterman_crt m n hmn, norm_mul]
      have hleft := hmBound inferInstance (a * m.gcdB n) (d * m.gcdB n)
      have hright := hnBound inferInstance (a * m.gcdA n) (d * m.gcdA n)
      rw [localGlobal_gcd_twist m _ a d htwist.1] at hleft
      rw [localGlobal_gcd_twist n _ a d htwist.2] at hright
      rw [localGlobal_weil_envelope_mul m n _ hmn]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall q inferInstance a d
theorem completeKloosterman_weil_zmod_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q := by
  simpa only [Int.natAbs_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
    completeKloosterman_weil_of_primitive_prime_power hlocal q (m.val : ℤ) d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
section
theorem completeKloosterman_prime_power_primitive_weil (hEst : ArithmeticInputs) (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) :=
  by
  letI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [completeKloosterman_eq]
  exact hEst.primePowerWeil p k Fact.out a d hprimitive
end
section
theorem completeKloosterman_weil_zmod (hEst : ArithmeticInputs) (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact completeKloosterman_weil_zmod_of_primitive_prime_power
    (fun p k _ a d ↦ completeKloosterman_prime_power_primitive_weil hEst p k a d) q m d
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1ADivisorEnvelope -/
section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)
theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)
end H1Head
end
/- H1ABackGramWeilSum -/
section
noncomputable section
open Finset
namespace H1Head.BFI
private theorem gram_inverseSqrt_step {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (x + 1))⁻¹ ≤ 2 * (Real.sqrt (x + 1) - Real.sqrt x) := by
  have hx' : 0 < x + 1 := by linarith
  have hs : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx'
  rw [← one_div]
  apply (div_le_iff₀ hs).2
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hx'.le
  have hdiff := sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)
  nlinarith only [h1, h2, hdiff]
theorem gram_inverseSqrt_sum_le (N : ℕ) :
    (∑ b ∈ Icc 1 N, (Real.sqrt (b : ℝ))⁻¹) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext b
      simp only [mem_Icc, mem_insert]
      omega
    change (∑ b ∈ Icc 1 (N+1), (Real.sqrt (b : ℝ))⁻¹) ≤ _
    rw [he, sum_insert (by simp)]
    have h := gram_inverseSqrt_step (Nat.cast_nonneg N)
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ih, h]
end H1Head.BFI
end
end
/- H1CShortC2PoincareRows -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Set MeasureTheory
open scoped MatrixGroups
namespace H1.ShortC2
def positiveCuspRow (p : Fin 2 → ℤ) : Prop :=
  0 < p 0 ∨ p 0 = 0 ∧ p 1 = 1
theorem same_bottom_row_iff {A B : SL(2, ℤ)} :
    A 1 = B 1 ↔ ∃ k : ℤ, A = T ^ k * B := by
  constructor
  · intro h
    let g : SL(2, ℤ) := A * B⁻¹
    have hrow : g 1 = ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
      calc
        g 1 = (B * B⁻¹ : SL(2, ℤ)) 1 := by
          funext j
          simp only [g, coe_mul, Matrix.mul_apply, h]
        _ = _ := by rw [mul_inv_cancel]
    have hc : g 1 0 = 0 := by have hh := congrFun hrow 0; simpa using hh
    have hd : g 1 1 = 1 := by have hh := congrFun hrow 1; simpa using hh
    have ha : g 0 0 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc, hd] at hh
      simpa only [mul_one, mul_zero, sub_zero] using hh
    have hg : g = T ^ (g 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow,
          show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    refine ⟨g 0 1, ?_⟩
    rw [← hg]
    simp [g, mul_assoc]
  · rintro ⟨k, rfl⟩
    funext j
    fin_cases j <;>
      simp [coe_mul, coe_T_zpow, Matrix.mul_fin_two,
        show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
theorem gamma0_bottom_row_realized {q : ℕ} {p : Fin 2 → ℤ}
    (hp : IsCoprime (p 0) (p 1)) (hq : (q : ℤ) ∣ p 0) :
    ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma0 q ∧ g 1 = p := by
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj hp
  refine ⟨g, ?_, hg⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [hg] using hq
theorem gamma0_has_positive_row {q : ℕ} (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    ∃ g' : SL(2, ℤ), g' ∈ CongruenceSubgroup.Gamma0 q ∧
      positiveCuspRow (g' 1) ∧ ∀ z : ℍ, g' • z = g • z := by
  have hgneg : -g ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem] at hg ⊢
    simpa using congrArg Neg.neg hg
  rcases lt_trichotomy 0 (g 1 0) with hc | hc | hc
  · exact ⟨g, hg, Or.inl hc, fun _ => rfl⟩
  · have hd : g 0 0 * g 1 1 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero, sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨g, hg, Or.inr ⟨hc.symm, hd⟩, fun _ => rfl⟩
    · exact ⟨-g, hgneg, Or.inr (by simp [hc.symm, hd]), ModularGroup.SL_neg_smul g⟩
  · exact ⟨-g, hgneg, Or.inl (by simpa using neg_pos.mpr hc), ModularGroup.SL_neg_smul g⟩
def translationStrip : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}
theorem measurable_translationStrip : MeasurableSet translationStrip := by
  exact (measurableSet_le measurable_const continuous_re.measurable).inter
    (measurableSet_lt continuous_re.measurable measurable_const)
theorem existsUnique_zpow_translate_mem_strip (z : ℍ) :
    ∃! k : ℤ, T ^ k • z ∈ translationStrip := by
  let k : ℤ := -⌊z.re⌋
  have hk : T ^ k • z ∈ translationStrip := by
    change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1
    rw [ModularGroup.re_T_zpow_smul]
    have h₁ := Int.floor_le z.re
    have h₂ := Int.lt_floor_add_one z.re
    dsimp [k]
    push_cast
    constructor <;> linarith
  refine ⟨k, hk, fun n hn => ?_⟩
  change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1 at hk
  change 0 ≤ (T ^ n • z).re ∧ (T ^ n • z).re < 1 at hn
  rw [ModularGroup.re_T_zpow_smul] at hk hn
  have h₁ : ((n:ℝ)-(k:ℝ)) < 1 := by linarith [hk.1, hn.2]
  have h₂ : ((k:ℝ)-(n:ℝ)) < 1 := by linarith [hn.1, hk.2]
  have h₁' : n-k < (1:ℤ) := by exact_mod_cast h₁
  have h₂' : k-n < (1:ℤ) := by exact_mod_cast h₂
  omega
theorem bottom_row_height_bounds (g : SL(2, ℤ)) (z : ℍ) {lo hi : ℝ} (hlo : 0 < lo)
    (hzlo : lo ≤ z.im) (hzhi : z.im ≤ hi) (hglo : lo ≤ (g • z).im) :
    |(g 1 0 : ℝ)| ≤ Real.sqrt (hi/lo)/lo ∧
      |(g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)| ≤ Real.sqrt (hi/lo) := by
  have hD : Complex.normSq (denom g z) ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    calc
      _ ≤ Complex.normSq (denom g z) * (g • z).im :=
        mul_le_mul_of_nonneg_left hglo (Complex.normSq_nonneg _)
      _ = z.im := by
        rw [ModularGroup.im_smul_eq_div_normSq, mul_comm,
          div_mul_cancel₀ _ (normSq_denom_pos g z.im_ne_zero).ne']
      _ ≤ _ := hzhi
  have he : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 + ((g 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [he] at hD
  have hc : |(g 1 0 : ℝ)*z.im| ≤ Real.sqrt (hi/lo) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))])
  rw [abs_mul, abs_of_pos z.im_pos] at hc
  refine ⟨(le_div_iff₀ hlo).2
    ((mul_le_mul_of_nonneg_left hzlo (abs_nonneg _)).trans hc), ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.im)])
end H1.ShortC2
end
/- H1CShortC2PoincareGroup -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MeasureTheory MeasureTheory.Measure Set
open scoped MatrixGroups Pointwise
namespace H1.ShortC2
noncomputable def modularAct : SL(2, ℤ) →* Equiv.Perm ℍ :=
  MulAction.toPermHom (SL(2, ℤ)) ℍ
noncomputable abbrev EffectiveModularGroup := modularAct.range
noncomputable def effectiveModularHom : SL(2, ℤ) →* EffectiveModularGroup :=
  modularAct.rangeRestrict
theorem effectiveModularHom_surjective : Surjective effectiveModularHom :=
  modularAct.rangeRestrict_surjective
instance : Countable EffectiveModularGroup := by
  have : Countable (SL(2, ℤ)) := by
    apply Function.Injective.countable (f := fun A : SL(2, ℤ) => fun i j : Fin 2 => A i j)
    exact fun _ _ e => Subtype.ext e
  exact effectiveModularHom_surjective.countable
theorem effectiveModular_smul (A : SL(2, ℤ)) (z : ℍ) :
    effectiveModularHom A • z = A • z := rfl
instance : MeasurableConstSMul EffectiveModularGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change Measurable fun z : ℍ => (A : GL (Fin 2) ℝ) • z
    exact measurable_const_smul _
instance : SMulInvariantMeasure EffectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g s hs := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change volume ((fun z : ℍ => (A : GL (Fin 2) ℝ) • z) ⁻¹' s) = volume s
    exact (measurePreserving_smul (A : GL (Fin 2) ℝ) volume).measure_preimage
      hs.nullMeasurableSet
private theorem complex_volume_re_eq_zero (r : ℝ) :
    (volume : Measure ℂ) {z | z.re = r} = 0 := by
  have he : {z : ℂ | z.re = r} =
      Complex.measurableEquivRealProd ⁻¹' ({r} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton r).prod MeasurableSet.univ).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) ({r} ×ˢ (univ : Set ℝ)) = 0
  simp
private theorem upperHalfPlane_volume_image_null {s : Set ℍ} {t : Set ℂ}
    (hst : UpperHalfPlane.coe '' s ⊆ t) (ht : (volume : Measure ℂ) t = 0) :
    (volume : Measure ℍ) s = 0 := by
  have hn := measure_mono_null hst ht
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_eq_zero.2 hn,
    lintegral_zero_measure]
theorem modular_domain_boundary_null : (volume : Measure ℍ) (fd \ fdo) = 0 := by
  let boundary : Set ℂ :=
    (Metric.sphere 0 1 ∪ {z | z.re = 1 / 2}) ∪ {z | z.re = -(1 / 2)}
  have hb : (volume : Measure ℂ) boundary = 0 := by
    have hb₁ : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 :=
      addHaar_sphere (volume : Measure ℂ) _ _
    exact measure_union_null (measure_union_null hb₁ (complex_volume_re_eq_zero _))
      (complex_volume_re_eq_zero _)
  apply upperHalfPlane_volume_image_null _ hb
  rintro _ ⟨z, hz, rfl⟩
  have hD : 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ (1:ℝ)/2 := hz.1
  have ho : ¬ (1 < Complex.normSq (z : ℂ) ∧ |z.re| < (1:ℝ)/2) := hz.2
  by_cases hn : 1 < Complex.normSq (z : ℂ)
  · have h : |z.re| = (1:ℝ)/2 :=
      le_antisymm hD.2 (not_lt.mp fun h => ho ⟨hn,h⟩)
    by_cases hzpos : 0 ≤ z.re
    · exact Or.inl (Or.inr (by simpa [abs_of_nonneg hzpos] using h))
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge hzpos)] at h
        change z.re = -(1/2)
        linarith)
  · refine Or.inl (Or.inl ?_)
    have he : Complex.normSq (z : ℂ) = 1 := le_antisymm (not_lt.mp hn) hD.1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (z : ℂ)]
theorem effectiveModularFundamentalDomain :
    IsFundamentalDomain EffectiveModularGroup fdo (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    ?_ ?_ (fun g => (measurePreserving_smul g volume).quasiMeasurePreserving)
  · have hnull : (volume : Measure ℍ) (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro g
      rw [measure_smul, modular_domain_boundary_null]
    have hae : ∀ᵐ z ∂(volume : Measure ℍ), z ∉ (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
    exact hae.mono fun z hz => by
      obtain ⟨A, hA⟩ := exists_smul_mem_fd z
      let g := effectiveModularHom A
      refine ⟨g, ?_⟩
      by_contra hn
      have hB : g • z ∈ fd \ fdo := ⟨hA, hn⟩
      exact hz (Set.mem_iUnion.2 ⟨g⁻¹, g • z, hB, inv_smul_smul _ _⟩)
  · intro g hg
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hg_z
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    have hAz : A • z ∈ fdo := by
      change g • z ∈ fdo at hg_z
      rw [← hA, effectiveModular_smul] at hg_z
      exact hg_z
    have he := eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hAz
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change g • w = w
    rw [← hA, effectiveModular_smul]
    rcases he with h | h <;> simp [h]
noncomputable def effectiveGamma0 (q : ℕ) : Subgroup EffectiveModularGroup :=
  (CongruenceSubgroup.Gamma0 q).map effectiveModularHom
noncomputable def integerTranslation : Multiplicative ℤ →* SL(2, ℤ) where
  toFun k := T ^ k.toAdd
  map_one' := by simp
  map_mul' k j := by
    change T ^ (k.toAdd+j.toAdd) = T ^ k.toAdd * T ^ j.toAdd
    exact zpow_add _ _ _
theorem integerTranslation_mem_gamma0 (q : ℕ) (k : Multiplicative ℤ) :
    integerTranslation k ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [integerTranslation, coe_T_zpow]
noncomputable def effectiveTranslation (q : ℕ) :
    Multiplicative ℤ →* effectiveGamma0 q :=
  (effectiveModularHom.comp integerTranslation).codRestrict (effectiveGamma0 q)
    (fun k => ⟨integerTranslation k, integerTranslation_mem_gamma0 q k, rfl⟩)
noncomputable def translationSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  (effectiveTranslation q).range
theorem translationStrip_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (translationSubgroup q) translationStrip (volume : Measure ℍ) := by
  apply IsFundamentalDomain.mk' measurable_translationStrip.nullMeasurableSet
  intro z
  obtain ⟨k, hk, huniq⟩ := existsUnique_zpow_translate_mem_strip z
  let g := (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
  refine ⟨g, ?_, ?_⟩
  · change T ^ k • z ∈ translationStrip
    exact hk
  · intro h hh
    obtain ⟨j, rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
    change T ^ j.toAdd • z ∈ translationStrip at hh
    have hj : j.toAdd = k := huniq _ hh
    change (effectiveTranslation q).rangeRestrict j =
      (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
    exact congrArg (fun n : ℤ => (effectiveTranslation q).rangeRestrict
      (Multiplicative.ofAdd n)) hj
end H1.ShortC2
end
/- H1CShortC2PoincareCosets -/
section
open Function
namespace H1.ShortC2
variable {G : Type*} [Group G]
noncomputable def poincareCosetRep (H : Subgroup G) (i : G ⧸ H) : G := i.out⁻¹
theorem poincareCosetRep_index (H : Subgroup G) (h : H) (i : G ⧸ H) :
    QuotientGroup.mk (((h : G)*poincareCosetRep H i)⁻¹) = i := by
  rw [poincareCosetRep, mul_inv_rev, inv_inv,
    QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property), QuotientGroup.out_eq']
theorem poincareCosetRep_bijective (H : Subgroup G) :
    Bijective (fun p : H × (G ⧸ H) => (p.1 : G)*poincareCosetRep H p.2) := by
  constructor
  · rintro ⟨h,i⟩ ⟨k,j⟩ he
    have hidx : i = j := (poincareCosetRep_index H h i).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H)) he).trans
        (poincareCosetRep_index H k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    refine ⟨⟨h, QuotientGroup.mk g⁻¹⟩, ?_⟩
    simp [poincareCosetRep, hh, mul_inv_rev, ← mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareUnfold -/
section
open Function Set MeasureTheory
open scoped Pointwise ENNReal
namespace H1.ShortC2
section
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [Countable G] [Countable ι] {μ : Measure X} [SMulInvariantMeasure G X μ]
private theorem translatedDomain_pairwise (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Injective fun p : H × ι => (p.1 : G)*r p.2) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro hEq
  have hp : ((1 : H),i) = ((1 : H),j) := hr (by simpa using hEq)
  exact hij (congrArg Prod.snd hp)
end
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
def translatedDomain (r : ι → G) (D : Set X) : Set X := ⋃ i, r i • D
theorem translatedDomain_isFundamentalDomain (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2) :
    IsFundamentalDomain H (translatedDomain r D) μ where
  nullMeasurableSet := .iUnion (fun i => hD.nullMeasurableSet_smul (r i))
  ae_covers := hD.ae_covers.mono fun x ⟨g, hg⟩ => by
    obtain ⟨⟨h,i⟩, he⟩ := hr.surjective g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    have hh : (h⁻¹ : H) • x = r i • (g • x) := calc
      _ = (h⁻¹ : H) • (g⁻¹ • (g • x)) := by rw [inv_smul_smul]
      _ = _ := by
        change ((h : G)⁻¹) • (g⁻¹ • (g • x)) = _
        rw [← he]
        simp [mul_smul]
    rw [hh]
    exact ⟨g • x, hg, rfl⟩
  aedisjoint := by
    intro h k hne
    change AEDisjoint μ ((h : G) • ⋃ i, r i • D) ((k : G) • ⋃ i, r i • D)
    simp only [smul_set_iUnion, smul_smul, AEDisjoint.iUnion_left_iff,
      AEDisjoint.iUnion_right_iff]
    intro i j
    apply hD.aedisjoint
    intro hEq
    have hpair : (h, j) = (k, i) := hr.injective hEq
    exact hne (congrArg Prod.fst hpair)
theorem poincare_lintegral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (F : X → ℝ≥0∞) (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in S, F x ∂μ) = ∑' i, ∫⁻ x in D, F (r i • x) ∂μ := by
  calc
    _ = ∫⁻ x in translatedDomain r D, F x ∂μ :=
      hS.setLIntegral_eq (translatedDomain_isFundamentalDomain H r hD hr) F hF
    _ = ∑' i, ∫⁻ x in r i • D, F x ∂μ :=
      lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) F
    _ = _ := tsum_congr fun i =>
      ((measurePreserving_smul (r i) μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) _ _).symm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem poincare_integral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    {F : X → E} (hF : ∀ (h : H) x, F (h • x) = F x)
    (hInt : IntegrableOn F S μ) :
    (∫ x in S, F x ∂μ) = ∑' i, ∫ x in D, F (r i • x) ∂μ := by
  have hd := translatedDomain_isFundamentalDomain H r hD hr
  have hInt' : IntegrableOn F (translatedDomain r D) μ :=
    (hS.integrableOn_iff hd hF).1 hInt
  calc
    _ = ∫ x in translatedDomain r D, F x ∂μ := hS.setIntegral_eq hd hF
    _ = ∑' i, ∫ x in r i • D, F x ∂μ :=
      integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) hInt'
    _ = _ := tsum_congr fun i =>
      (measurePreserving_smul (r i) μ).setIntegral_image_emb
        (measurableEmbedding_const_smul _) _ _
end H1.ShortC2
end
/- H1CShortC2PoincareNorm -/
section
open Function MeasureTheory Set
open scoped ENNReal
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
noncomputable def poincareSeries (r : ι → G) (ψ : X → ℂ) (z : X) : ℂ :=
  ∑' i, ψ (r i • z)
noncomputable def poincareDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)
theorem measurable_poincareDensity : Measurable poincareDensity := by
  unfold poincareDensity
  fun_prop
private theorem norm_sum_sq_le {s : Finset ι} (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa [mul_comm] using hh
theorem poincareDensity_le_of_finite_overlap (r : ι → G) (ψ : X → ℂ)
    (z : X) {M : ℕ} (s : Finset ι) (hs : s.card ≤ M)
    (hz : ∀ i ∉ s, ψ (r i • z) = 0) :
    poincareDensity (poincareSeries r ψ z) ≤
      (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) := by
  have hf : ∀ i ∉ s, poincareDensity (ψ (r i • z)) = 0 := by
    intro i hi
    simp [hz i hi, poincareDensity]
  rw [poincareSeries, tsum_eq_sum hz, tsum_eq_sum hf]
  unfold poincareDensity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (norm_sum_sq_le (s := s) (fun i => ψ (r i • z))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
theorem poincare_norm_bound (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ : X → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z)
    (M : ℕ)
    (hOverlap : ∀ z, ∃ s : Finset ι, s.card ≤ M ∧ ∀ i ∉ s, ψ (r i • z) = 0) :
    (∫⁻ z in D, poincareDensity (poincareSeries r ψ z) ∂μ) ≤
      (M : ℝ≥0∞) * ∫⁻ x in S, poincareDensity (ψ x) ∂μ := by
  have hm (i : ι) : AEMeasurable (fun z => poincareDensity (ψ (r i • z))) (μ.restrict D) :=
    (measurable_poincareDensity.comp (hψ.comp (measurable_const_smul _))).aemeasurable
  calc
    _ ≤ ∫⁻ z in D, (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) ∂μ := by
      apply lintegral_mono
      intro z
      obtain ⟨s, hs, hz⟩ := hOverlap z
      exact poincareDensity_le_of_finite_overlap r ψ z s hs hz
    _ = (M : ℝ≥0∞) * ∑' i, ∫⁻ z in D, poincareDensity (ψ (r i • z)) ∂μ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum hm]
    _ = _ := by
      rw [poincare_lintegral_unfold H r hD hS hr (fun z => poincareDensity (ψ z))
        (fun h z => by rw [hInv h z])]
end H1.ShortC2
end
/- H1CShortC2PoincareInner -/
section
open Function MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
theorem poincare_one_sided_inner (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ Φ : X → ℂ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hInvψ : ∀ (h : H) z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ (g : G) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) S μ) :
    (∫ z in D, poincareSeries r ψ z * conj (Φ z) ∂μ) =
      ∫ x in S, ψ x * conj (Φ x) ∂μ := by
  let F (z : X) := ψ z * conj (Φ z)
  let f (i : ι) (z : X) := ψ (r i • z) * conj (Φ z)
  have hF (h : H) (z : X) : F (h • z) = F z := by
    change ψ (h • z) * conj (Φ ((h : G) • z)) = _
    rw [hInvψ, hInvΦ]
  have hf (i : ι) (z : X) : f i z = F (r i • z) := by
    simp only [f, F, hInvΦ]
  have hm (i : ι) : AEStronglyMeasurable (f i) (μ.restrict D) := by
    dsimp [f]
    exact ((hψ.comp (measurable_const_smul _)).mul
      (Complex.continuous_conj.measurable.comp hΦ)).aestronglyMeasurable
  have hsum : (∑' i, ∫⁻ z in D, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hf]
    rw [← poincare_lintegral_unfold H r hD hS hr (fun z => ‖F z‖ₑ)
      (fun h z => by rw [hF h z])]
    exact ne_of_lt hInt.hasFiniteIntegral
  calc
    _ = ∫ z in D, ∑' i, f i z ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [poincareSeries, f, tsum_mul_right]
    _ = ∑' i, ∫ z in D, f i z ∂μ := integral_tsum hm hsum
    _ = _ := by
      simp_rw [hf]
      exact (poincare_integral_unfold H r hD hS hr hF hInt).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGlobal -/
section
open Function MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
instance (H : Subgroup G) : Countable (G ⧸ H) :=
  QuotientGroup.mk_surjective.countable
theorem poincareSeries_coset_invariant (H : Subgroup G) (ψ : X → ℂ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z) (g : G) (z : X) :
    poincareSeries (poincareCosetRep H) ψ (g • z) =
      poincareSeries (poincareCosetRep H) ψ z := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm (g⁻¹ : G)
  have he (i : G ⧸ H) :
      ψ (poincareCosetRep H i • (g • z)) = ψ (poincareCosetRep H (e i) • z) := by
    obtain ⟨⟨h,j⟩, hfac⟩ :=
      (poincareCosetRep_bijective H).surjective (poincareCosetRep H i * g)
    change (h : G) * poincareCosetRep H j = poincareCosetRep H i * g at hfac
    have hj : j = e i := calc
      j = QuotientGroup.mk (((h : G)*poincareCosetRep H j)⁻¹) :=
        (poincareCosetRep_index H h j).symm
      _ = QuotientGroup.mk (g⁻¹ * i.out) := by
        rw [hfac, mul_inv_rev, poincareCosetRep, inv_inv]
      _ = e i := MulAction.Quotient.mk_smul_out H g⁻¹ i
    calc
      _ = ψ ((poincareCosetRep H i * g) • z) := by rw [mul_smul]
      _ = ψ ((h : G) • (poincareCosetRep H j • z)) := by
        rw [← hfac, mul_smul]
      _ = _ := by
        change ψ (h • (poincareCosetRep H j • z)) = _
        rw [hInv, hj]
  unfold poincareSeries
  exact (tsum_congr he).trans (e.tsum_eq (fun i : G ⧸ H => ψ (poincareCosetRep H i • z)))
noncomputable def gamma0PoincareDomain (q : ℕ) : Set ℍ :=
  translatedDomain (poincareCosetRep (effectiveGamma0 q)) fdo
theorem gamma0PoincareDomain_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (effectiveGamma0 q) (gamma0PoincareDomain q) volume :=
  translatedDomain_isFundamentalDomain (effectiveGamma0 q) _
    effectiveModularFundamentalDomain (poincareCosetRep_bijective _)
noncomputable def gamma0PoincareSeries (q : ℕ) (ψ : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareSeries (poincareCosetRep (translationSubgroup q)) ψ z
theorem gamma0PoincareSeries_invariant (q : ℕ) (ψ : ℍ → ℂ)
    (hψ : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (g : effectiveGamma0 q) (z : ℍ) :
    gamma0PoincareSeries q ψ (g • z) = gamma0PoincareSeries q ψ z :=
  poincareSeries_coset_invariant (translationSubgroup q) ψ hψ g z
theorem gamma0Poincare_one_sided_inner (q : ℕ) (ψ Φ : ℍ → ℂ)
    (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hψInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hΦInv : ∀ (g : effectiveGamma0 q) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q ψ z * conj (Φ z)) =
      ∫ z in translationStrip, ψ z * conj (Φ z) :=
  poincare_one_sided_inner (translationSubgroup q) _
    (gamma0PoincareDomain_isFundamentalDomain q) (translationStrip_isFundamentalDomain q)
    (poincareCosetRep_bijective _) ψ Φ hψ hΦ hψInv hΦInv hInt
end H1.ShortC2
end
/- H1CShortC2PoincareBox -/
section
namespace H1.ShortC2
def poincareBottomBox (q : ℕ) (B lo x : ℝ) :=
  {p : ℤ × ℤ // 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
    (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*x+(p.2 : ℝ)| ≤ B}
theorem poincareBottomBox_embedding {q : ℕ} (hq : 0 < q) {B lo : ℝ} (hlo : 0 < lo)
    (x : ℝ) :
    Nonempty (poincareBottomBox q B lo x ↪
      (Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1))) := by
  classical
  let k (p : poincareBottomBox q B lo x) : ℤ := p.val.1 / (q : ℤ)
  have hk (p : poincareBottomBox q B lo x) : k p * (q : ℤ) = p.val.1 :=
    Int.ediv_mul_cancel p.property.2.1
  have hk0 (p : poincareBottomBox q B lo x) : 0 ≤ k p :=
    Int.ediv_nonneg p.property.1 (by positivity)
  have hkR (p : poincareBottomBox q B lo x) :
      ((k p).toNat : ℝ) * q = (p.val.1 : ℝ) := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg (hk0 p)]; exact hk p :
      ((k p).toNat : ℤ) * (q : ℤ) = p.val.1)
  have hkBound (p : poincareBottomBox q B lo x) :
      (k p).toNat ≤ ⌊B/(lo*q)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < lo*(q : ℝ))).2
    calc
      ((k p).toNat : ℝ) * (lo*(q:ℝ)) = (((k p).toNat : ℝ) * q) * lo := by ring
      _ = (p.val.1 : ℝ)*lo := by rw [hkR]
      _ ≤ B := (le_div_iff₀ hlo).1 p.property.2.2.1
  let leftEnd (c : ℤ) : ℝ := -(c : ℝ)*x-B
  let off (p : poincareBottomBox q B lo x) : ℤ := p.val.2-⌈leftEnd p.val.1⌉
  have hoff0 (p : poincareBottomBox q B lo x) : 0 ≤ off p := by
    have h := (abs_le.mp p.property.2.2.2).1
    have hLeft : leftEnd p.val.1 ≤ (p.val.2 : ℝ) := by
      dsimp only [leftEnd]
      linarith
    exact sub_nonneg.mpr (Int.ceil_le.mpr hLeft)
  have hoffBound (p : poincareBottomBox q B lo x) : (off p).toNat ≤ ⌈2*B⌉₊ := by
    have hcast : ((off p).toNat : ℝ) = (off p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hoff0 p)
    have hA := (abs_le.mp p.property.2.2.2).2
    have hB := Int.le_ceil (leftEnd p.val.1)
    have hle : (off p : ℝ) ≤ 2*B := by
      dsimp only [off]
      push_cast
      dsimp only [leftEnd] at hB
      linarith
    have hh : ((off p).toNat : ℝ) ≤ (⌈2*B⌉₊ : ℝ) := by
      rw [hcast]
      exact hle.trans (Nat.le_ceil (2*B))
    exact_mod_cast hh
  let code : poincareBottomBox q B lo x →
      Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1) :=
    fun p => (⟨(k p).toNat, Nat.lt_succ_of_le (hkBound p)⟩,
      ⟨(off p).toNat, Nat.lt_succ_of_le (hoffBound p)⟩)
  refine ⟨⟨code, ?_⟩⟩
  intro a b hab
  have hkNat : (k a).toNat = (k b).toNat :=
    congrArg (fun c => c.1.val) hab
  have hoffNat : (off a).toNat = (off b).toNat :=
    congrArg (fun c => c.2.val) hab
  have hki : k a = k b := by
    simpa only [Int.toNat_of_nonneg (hk0 a), Int.toNat_of_nonneg (hk0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hkNat
  have hci : a.val.1 = b.val.1 := (hk a).symm.trans
    ((congrArg (fun n : ℤ => n*(q:ℤ)) hki).trans (hk b))
  have hdi : off a = off b := by
    simpa only [Int.toNat_of_nonneg (hoff0 a), Int.toNat_of_nonneg (hoff0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hoffNat
  apply Subtype.ext
  refine Prod.ext hci ?_
  dsimp only [off] at hdi
  rw [hci] at hdi
  omega
end H1.ShortC2
end
/- H1CShortC2PoincareLayer -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
theorem effectiveGamma0_positiveLift {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ positiveCuspRow (A 1) ∧
      effectiveModularHom A = (g : EffectiveModularGroup) := by
  obtain ⟨A, hA, hAg⟩ := g.property
  obtain ⟨B, hB, hrow, hBA⟩ := gamma0_has_positive_row A hA
  refine ⟨B, hB, hrow, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (effectiveModularHom B) • z = (g : EffectiveModularGroup) • z
  rw [← hAg, effectiveModular_smul, effectiveModular_smul]
  exact hBA z
abbrev Gamma0CuspIndex (q : ℕ) := (effectiveGamma0 q) ⧸ (translationSubgroup q)
noncomputable def gamma0HeightOverlap (q : ℕ) (lo hi : ℝ) : ℕ :=
  (⌊Real.sqrt (hi/lo)/(lo*q)⌋₊+1)*(⌈2*Real.sqrt (hi/lo)⌉₊+1)
theorem gamma0Poincare_finite_overlap {q : ℕ} (hq : 0 < q)
    {lo hi : ℝ} (hlo : 0 < lo) (ψ : ℍ → ℂ)
    (hψ : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), s.card ≤ gamma0HeightOverlap q lo hi ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let a : Visible := Classical.choice hne
    let z₀ : ℍ := r a.val • z
    have hz₀ : lo ≤ z₀.im ∧ z₀.im ≤ hi := hψ _ a.property
    let g (i : Visible) := r i.val * (r a.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    let B := Real.sqrt (hi/lo)
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      have h₀ : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
      have hdiv : (q : ℤ) ∣ A i 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
      have hgeo := bottom_row_height_bounds (A i) z₀ hlo hz₀.1 hz₀.2
        (by rw [hzA i]; exact (hψ _ i.property).1)
      rw [abs_of_nonneg (by exact_mod_cast h₀ : 0 ≤ (A i 1 0 : ℝ))] at hgeo
      exact ⟨h₀,hdiv,hgeo.1,hgeo.2⟩
    let row (i : Visible) : poincareBottomBox q B lo z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r a.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r a.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) hlo z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    letI inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    have hs : s.card ≤ gamma0HeightOverlap q lo hi := by
      change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa [gamma0HeightOverlap, B] using Fintype.card_le_of_injective e he
    refine ⟨s, hs, fun i hi => ?_⟩
    by_contra hψi
    apply hi
    exact Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
theorem gamma0Poincare_layer_norm {q : ℕ} (hq : 0 < q) {lo hi : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hLayer : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) :
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q lo hi : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap hq hlo ψ hLayer)
end H1.ShortC2
end
/- H1CShortC2PoincareRowParam -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace H1.ShortC2
private theorem effectiveModularHom_eq_of_sign {A B : SL(2, ℤ)}
    (h : effectiveModularHom A = effectiveModularHom B) : A = B ∨ A = -B := by
  let z : ℍ := ⟨⟨0,2⟩, by norm_num⟩
  have hz : z ∈ fdo := by
    change 1 < Complex.normSq (⟨0,2⟩ : ℂ) ∧ |(0:ℝ)| < (1:ℝ)/2
    norm_num [Complex.normSq_apply]
  have hAB : effectiveModularHom (A * B⁻¹) = 1 := by
    rw [map_mul,map_inv,h,mul_inv_cancel]
  have hfix : (A*B⁻¹) • z = z := by rw [← effectiveModular_smul,hAB,one_smul]
  have hfix' : (A*B⁻¹) • z ∈ fdo := by simpa only [hfix] using hz
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hfix' with he | he
  · exact Or.inl (mul_inv_eq_one.mp he)
  · refine Or.inr ?_
    calc
      A = (A*B⁻¹)*B := by simp
      _ = -B := by rw [he]; simp
def Gamma0PositiveRow (q : ℕ) := {p : Fin 2 → ℤ //
  positiveCuspRow p ∧ IsCoprime (p 0) (p 1) ∧ (q : ℤ) ∣ p 0}
private theorem positiveRow_not_neg {A B : SL(2, ℤ)}
    (hA : positiveCuspRow (A 1)) (hB : positiveCuspRow (B 1)) : A ≠ -B := by
  intro h
  have h₀ : A 1 0 = -(B 1 0) := by simp [h]
  have h₁ : A 1 1 = -(B 1 1) := by simp [h]
  rcases hA with ha | ⟨ha,h'a⟩ <;> rcases hB with hb | ⟨hb,h'b⟩ <;> omega
noncomputable def gamma0MatrixImage {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : effectiveGamma0 q :=
  ⟨effectiveModularHom A, ⟨A,hA,rfl⟩⟩
noncomputable def gamma0MatrixCuspIndex {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : Gamma0CuspIndex q :=
  QuotientGroup.mk (gamma0MatrixImage A hA)⁻¹
theorem gamma0MatrixCuspIndex_eq_iff {q : ℕ} {A B : SL(2, ℤ)}
    {hA : A ∈ CongruenceSubgroup.Gamma0 q} {hB : B ∈ CongruenceSubgroup.Gamma0 q}
    (ha : positiveCuspRow (A 1)) (hb : positiveCuspRow (B 1)) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔ A 1 = B 1 := by
  have hQ : gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      gamma0MatrixImage A hA * (gamma0MatrixImage B hB)⁻¹ ∈ translationSubgroup q := by
    unfold gamma0MatrixCuspIndex
    rw [QuotientGroup.eq, inv_inv]
  rw [hQ]
  constructor
  · rintro ⟨k,hk⟩
    have hM : effectiveModularHom (T ^ k.toAdd) =
        effectiveModularHom A * (effectiveModularHom B)⁻¹ :=
      congrArg (fun g : effectiveGamma0 q => (g : EffectiveModularGroup)) hk
    have hAct : effectiveModularHom A = effectiveModularHom (T^k.toAdd*B) := by
      rw [map_mul,hM]
      simp [mul_assoc]
    have hRow : (T^k.toAdd*B : SL(2, ℤ)) 1 = B 1 := same_bottom_row_iff.2 ⟨k.toAdd,rfl⟩
    rcases effectiveModularHom_eq_of_sign hAct with he | he
    · simpa only [he] using hRow
    · have hh : positiveCuspRow ((T^k.toAdd*B : SL(2, ℤ)) 1) := hRow.symm ▸ hb
      exact (positiveRow_not_neg ha hh he).elim
  · intro he
    obtain ⟨k,hk⟩ := same_bottom_row_iff.1 he
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Subtype.ext
    change effectiveModularHom (T^k) = effectiveModularHom A * (effectiveModularHom B)⁻¹
    rw [hk,map_mul]
    simp [mul_assoc]
private theorem gamma0PrimitiveBottomRow {q : ℕ} {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hPos : positiveCuspRow (A 1)) :
    ∃ p : Gamma0PositiveRow q, p.val = A 1 := by
  refine ⟨⟨A 1,hPos,?_,?_⟩,rfl⟩
  · refine ⟨-(A 0 1), A 0 0, ?_⟩
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hA)
private theorem gamma0PositiveRow_realized {q : ℕ} (p : Gamma0PositiveRow q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ A 1 = p.val :=
  gamma0_bottom_row_realized p.property.2.1 p.property.2.2
private noncomputable def cuspIndexOfRow {q : ℕ} (p : Gamma0PositiveRow q) : Gamma0CuspIndex q :=
  gamma0MatrixCuspIndex (gamma0PositiveRow_realized p).choose (gamma0PositiveRow_realized p).choose_spec.1
private theorem cuspIndexOfRow_eq_of_matrix {q : ℕ} (p : Gamma0PositiveRow q)
    {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma0 q) (h : A 1 = p.val) :
    cuspIndexOfRow p = gamma0MatrixCuspIndex A hA := by
  let B := (gamma0PositiveRow_realized p).choose
  have hB := (gamma0PositiveRow_realized p).choose_spec.1
  have hBrow := (gamma0PositiveRow_realized p).choose_spec.2
  change gamma0MatrixCuspIndex B hB = gamma0MatrixCuspIndex A hA
  exact (gamma0MatrixCuspIndex_eq_iff (hBrow.symm ▸ p.property.1) (h.symm ▸ p.property.1)).2
    (hBrow.trans h.symm)
noncomputable def gamma0PositiveRowEquiv (q : ℕ) : Gamma0PositiveRow q ≃ Gamma0CuspIndex q :=
  Equiv.ofBijective cuspIndexOfRow (by
    constructor
    · intro p p' he
      let A := (gamma0PositiveRow_realized p).choose
      let B := (gamma0PositiveRow_realized p').choose
      have hA := (gamma0PositiveRow_realized p).choose_spec
      have hB := (gamma0PositiveRow_realized p').choose_spec
      have h : gamma0MatrixCuspIndex A hA.1 = gamma0MatrixCuspIndex B hB.1 := he
      exact Subtype.ext (hA.2.symm.trans
        (((gamma0MatrixCuspIndex_eq_iff (hA.2.symm ▸ p.property.1)
          (hB.2.symm ▸ p'.property.1)).1 h).trans hB.2))
    · intro i
      let g := poincareCosetRep (translationSubgroup q) i
      obtain ⟨A,hA,hPos,hAct⟩ := effectiveGamma0_positiveLift g
      obtain ⟨p,hp⟩ := gamma0PrimitiveBottomRow hA hPos
      refine ⟨p, (cuspIndexOfRow_eq_of_matrix p hA hp.symm).trans ?_⟩
      have hg : gamma0MatrixImage A hA = g := Subtype.ext hAct
      rw [gamma0MatrixCuspIndex,hg]
      simpa [g] using poincareCosetRep_index (translationSubgroup q) 1 i)
theorem gamma0PositiveRowEquiv_apply {q : ℕ} (p : Gamma0PositiveRow q)
    {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma0 q) (h : A 1 = p.val) :
    gamma0PositiveRowEquiv q p = gamma0MatrixCuspIndex A hA :=
  cuspIndexOfRow_eq_of_matrix p hA h
theorem gamma0MatrixCuspIndex_evaluate {q : ℕ} {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) {ψ : ℍ → ℂ}
    (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z) (z : ℍ) :
    ψ (poincareCosetRep (translationSubgroup q) (gamma0MatrixCuspIndex A hA) • z) = ψ (A • z) := by
  let H := translationSubgroup q
  let g := gamma0MatrixImage A hA
  obtain ⟨⟨h,j⟩,he⟩ := (poincareCosetRep_bijective H).surjective g
  change (h : effectiveGamma0 q) * poincareCosetRep H j = g at he
  have hj : gamma0MatrixCuspIndex A hA = j := by
    have hj' := poincareCosetRep_index H h j
    change QuotientGroup.mk (((h : effectiveGamma0 q)*poincareCosetRep H j)⁻¹) = j at hj'
    rw [he] at hj'
    exact hj'
  have hgz : g • z = A • z := rfl
  rw [hj,← hgz,← he,mul_smul]
  exact (hInv h (poincareCosetRep H j • z)).symm
noncomputable def gamma0MatrixOfPositiveRow {q : ℕ} (p : Gamma0PositiveRow q) : SL(2, ℤ) :=
  (gamma0PositiveRow_realized p).choose
theorem gamma0MatrixOfPositiveRow_mem {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p ∈ CongruenceSubgroup.Gamma0 q :=
  (gamma0PositiveRow_realized p).choose_spec.1
theorem gamma0MatrixOfPositiveRow_row {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p 1 = p.val := (gamma0PositiveRow_realized p).choose_spec.2
theorem gamma0PoincareSeries_sum_positiveRows {q : ℕ} {ψ : ℍ → ℂ}
    (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z) (z : ℍ) :
    gamma0PoincareSeries q ψ z = ∑' p : Gamma0PositiveRow q, ψ (gamma0MatrixOfPositiveRow p • z) := by
  unfold gamma0PoincareSeries poincareSeries
  calc
    _ = ∑' p : Gamma0PositiveRow q,
        ψ (poincareCosetRep (translationSubgroup q) (gamma0PositiveRowEquiv q p) • z) :=
      ((gamma0PositiveRowEquiv q).tsum_eq
        (fun i : Gamma0CuspIndex q => ψ (poincareCosetRep (translationSubgroup q) i • z))).symm
    _ = _ := by
      apply tsum_congr
      intro p
      rw [gamma0PositiveRowEquiv_apply p (gamma0MatrixOfPositiveRow_mem p) (gamma0MatrixOfPositiveRow_row p)]
      exact gamma0MatrixCuspIndex_evaluate (gamma0MatrixOfPositiveRow_mem p) hInv z
end H1.ShortC2
end
/- H1CShortC2PoincareParseval -/
section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable def poincarePhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(x : ℂ))
theorem continuous_poincarePhase (n : ℤ) : Continuous (poincarePhase n) := by
  unfold poincarePhase
  fun_prop
theorem poincarePhase_add_integer (n k : ℤ) (x : ℝ) :
    poincarePhase n (x+k) = poincarePhase n x := by
  unfold poincarePhase
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
  have he : Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(k : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (n*k) using 2
    push_cast
    ring
  rw [he, mul_one]
private theorem poincarePhase_mul_conj (n m : ℤ) (x : ℝ) :
    poincarePhase n x * conj (poincarePhase m x) = poincarePhase (n-m) x := by
  unfold poincarePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring
theorem integral_poincarePhase (n : ℤ) :
    (∫ x in (0:ℝ)..1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, poincarePhase]
  · have hc : (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold poincarePhase
    rw [integral_exp_mul_complex hc]
    have hphase : Complex.exp ((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)) = 1 := by
      simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
    simp [hn, hphase]
private theorem phase_kernel_integral (c : ℤ → ℂ) (n m : ℤ) :
    (∫ x in (0:ℝ)..1, c n * conj (c m) * poincarePhase (n-m) x) =
      if n = m then ((‖c n‖^2 : ℝ) : ℂ) else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_poincarePhase]
  by_cases h : n = m
  · subst m
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [h, sub_ne_zero.mpr h]
theorem integral_norm_sq_poincarePhase_sum (s : Finset ℤ) (c : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖∑ n ∈ s, c n * poincarePhase n x‖^2) =
      ∑ n ∈ s, ‖c n‖^2 := by
  classical
  have hexpand (x : ℝ) :
      ((‖∑ n ∈ s, c n * poincarePhase n x‖^2 : ℝ) : ℂ) =
        ∑ n ∈ s, ∑ m ∈ s, c n * conj (c m) * poincarePhase (n-m) x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    calc
      _ = c n * conj (c m) * (poincarePhase n x * conj (poincarePhase m x)) := by ring
      _ = _ := by rw [poincarePhase_mul_conj]
  have hcont (n m : ℤ) : Continuous (fun x : ℝ =>
      c n * conj (c m) * poincarePhase (n-m) x) :=
    continuous_const.mul (continuous_poincarePhase (n-m))
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hexpand]
  push_cast
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [phase_kernel_integral]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        simp [Ne.symm hmn]
      · exact fun h => (h hn).elim
    · exact fun m _ => (hcont n m).intervalIntegrable _ _
  · intro n _
    exact (continuous_finsetSum _ fun m _ => hcont n m).intervalIntegrable _ _
end H1.ShortC2
end
/- H1CShortC2PoincareRowResidue -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
namespace H1.ShortC2
theorem same_cusp_right_translation_entries (A : SL(2, ℤ)) (k : ℤ) :
    (A*T^k : SL(2, ℤ)) 0 0 = A 0 0 ∧ (A*T^k : SL(2, ℤ)) 1 0 = A 1 0 ∧
      (A*T^k : SL(2, ℤ)) 1 1 = A 1 1 + A 1 0*k := by
  simp [coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
end H1.ShortC2
end
/- H1S1SameCuspGramPhase -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
private theorem actual_residue_row {q c : ℕ} [NeZero c] (hqc : q ∣ c) (v : (ZMod c)ˣ) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ A 1 0 = (c:ℤ) ∧
      A 1 1 = ((v:ZMod c).val:ℤ) := by
  let d := (v:ZMod c).val
  let p : Fin 2 → ℤ := ![(c:ℤ),(d:ℤ)]
  have hcop : c.Coprime d := (ZMod.val_coe_unit_coprime v).symm
  have hBez := Nat.gcd_eq_gcd_ab c d
  rw [hcop.gcd_eq_one] at hBez
  have hx : IsCoprime (p 0) (p 1) := by
    refine ⟨c.gcdA d,c.gcdB d,?_⟩
    change c.gcdA d*(c:ℤ)+c.gcdB d*(d:ℤ) = 1
    linear_combination -hBez
  have hq : (q:ℤ) ∣ p 0 := by
    change (q:ℤ) ∣ (c:ℤ)
    exact_mod_cast hqc
  obtain ⟨A,hA,hrow⟩ := gamma0_bottom_row_realized hx hq
  exact ⟨A,hA,congrFun hrow 0,congrFun hrow 1⟩
private theorem cast_top_left_of_residue {c : ℕ} [NeZero c] (v : (ZMod c)ˣ) (A : SL(2, ℤ))
    (hc : A 1 0 = (c:ℤ)) (hd : A 1 1 = ((v:ZMod c).val:ℤ)) :
    (A 0 0 : ZMod c) = (↑v⁻¹ : ZMod c) := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  have h := congrArg (fun k : ℤ => (k:ZMod c)) hdet
  have ha : (A 0 0 : ZMod c)*(v:ZMod c) = 1 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,
      ZMod.natCast_zmod_val, mul_zero,sub_zero] using h
  calc
    _ = (A 0 0 : ZMod c)*((v:ZMod c)*(↑v⁻¹ : ZMod c)) := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = _ := by rw [← mul_assoc, ha, one_mul]
private theorem poincarePhase_int_ratio {c : ℕ} [NeZero c] (n a : ℤ) :
    poincarePhase n ((a:ℝ)/(c:ℝ)) = ZMod.stdAddChar ((n : ZMod c)*(a : ZMod c)) := by
  rw [poincarePhase, ← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring
theorem exists_sameCusp_residue_sum {q c : ℕ} [NeZero c] (hqc : q ∣ c) :
    ∃ A : (ZMod c)ˣ → SL(2, ℤ),
      (∀ v, A v ∈ CongruenceSubgroup.Gamma0 q ∧
        A v 1 0 = (c:ℤ) ∧ A v 1 1 = ((v:ZMod c).val:ℤ)) ∧
      ∀ n m : ℤ,
        (∑ v : (ZMod c)ˣ,
          poincarePhase n (-(A v 1 1:ℝ)/(c:ℝ))*poincarePhase m (-(A v 0 0:ℝ)/(c:ℝ))) =
        completeKloosterman c ((-n:ℤ):ZMod c) (-m) := by
  classical
  choose A hA using actual_residue_row hqc
  refine ⟨A,hA,fun n m => ?_⟩
  rw [completeKloosterman_eq_sum_units]
  apply Finset.sum_congr rfl
  intro v _
  have ht := cast_top_left_of_residue v (A v) (hA v).2.1 (hA v).2.2
  rw [← Int.cast_neg, ← Int.cast_neg, poincarePhase_int_ratio, poincarePhase_int_ratio,
    AddChar.map_add_eq_mul, (hA v).2.2]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, mul_neg, neg_mul, ht]
end H1.ShortC2
end
/- H1CShortC2PoincareLattice -/
section
open MeasureTheory Set Function
namespace H1.ShortC2
private theorem latticeBand_mem_iff {c b x : ℝ} (hc : 0 < c) (k : ℤ) :
    x ∈ Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) ↔ ⌊(x-b)/c⌋ = k := by
  rw [Int.floor_eq_iff]
  simp only [mem_Ico, le_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
theorem integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℤ) (F : ℝ → ℂ) :
    (∫ ξ in Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c), F ξ) =
      c • ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c) := by
  let g (x : ℝ) := c*x+b+(k:ℝ)*c
  have himage : g '' Ico 0 1 = Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) := by
    ext ξ
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ha := mul_nonneg hc.le hx.1
      have hb := mul_lt_mul_of_pos_left hx.2 hc
      exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    · intro hξ
      let x := (ξ-(b+(k:ℝ)*c))/c
      have hx : x ∈ Ico (0:ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 hξ.1) hc.le, (div_lt_iff₀ hc).2 ?_⟩
        linarith [hξ.2]
      refine ⟨x,hx,?_⟩
      dsimp [g,x]
      field_simp
      ring
  have hd (x : ℝ) (_ : x ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g c (Ico 0 1) x := by
    exact (show HasDerivAt g c x by
      simpa [g] using (((hasDerivAt_id x).const_mul c).add_const b).add_const ((k:ℝ)*c))
      |>.hasDerivWithinAt
  have hInj : InjOn g (Ico 0 1) := by
    intro x _ y _ hxy
    apply mul_left_cancel₀ hc.ne'
    dsimp [g] at hxy
    linarith
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hd hInj,
    abs_of_pos hc, MeasureTheory.integral_smul]
theorem tsum_integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑' k : ℤ, ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c)) =
      c⁻¹ • ∫ ξ : ℝ, F ξ := by
  let B (k : ℤ) := Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c)
  have hUni : ⋃ k, B k = univ := by
    ext ξ
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊(ξ-b)/c⌋, (latticeBand_mem_iff hc _).2 rfl⟩
  have hPair : Pairwise (Disjoint on B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (((latticeBand_mem_iff hc i).1 hi).symm.trans ((latticeBand_mem_iff hc j).1 hj))
  have hInt : IntegrableOn F (⋃ k, B k) volume := hF.integrableOn
  have h := integral_iUnion (fun i => (measurableSet_Ico : MeasurableSet (B i))) hPair hInt
  rw [hUni, setIntegral_univ] at h
  calc
    _ = ∑' k : ℤ, c⁻¹ • (∫ ξ in B k, F ξ) := by
      apply tsum_congr
      intro k
      rw [integral_displacement_band hc b k F, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    _ = _ := by rw [tsum_const_smul'', ← h]
end H1.ShortC2
end
/- H1S1SameCuspHorizontal -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup MeasureTheory Set
open scoped MatrixGroups
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
theorem exists_sameCusp_horizontal_sum {q c : ℕ} [NeZero c] (hqc : q ∣ c) :
    ∃ A : (ZMod c)ˣ → SL(2, ℤ),
      (∀ v, A v ∈ CongruenceSubgroup.Gamma0 q ∧
        A v 1 0 = (c:ℤ) ∧ A v 1 1 = ((v:ZMod c).val:ℤ)) ∧
      ∀ (n m : ℤ) {F : ℝ → ℂ}, Integrable F →
        (∑ v : (ZMod c)ˣ, ∑' k : ℤ,
          poincarePhase n (-((A v*T^k : SL(2, ℤ)) 1 1:ℝ)/(c:ℝ)) *
          poincarePhase m (-((A v*T^k : SL(2, ℤ)) 0 0:ℝ)/(c:ℝ)) *
          ∫ x in Ico (0:ℝ) 1, F ((c:ℝ)*x+((A v*T^k : SL(2, ℤ)) 1 1:ℝ))) =
        ((c:ℝ)⁻¹) • (completeKloosterman c ((-n:ℤ):ZMod c) (-m) * ∫ ξ : ℝ, F ξ) := by
  classical
  obtain ⟨A,hA,hSum⟩ := exists_sameCusp_residue_sum hqc
  refine ⟨A,hA,?_⟩
  intro n m F hF
  have hc : 0 < (c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  let phase (v : (ZMod c)ˣ) := poincarePhase n (-(A v 1 1:ℝ)/(c:ℝ)) *
    poincarePhase m (-(A v 0 0:ℝ)/(c:ℝ))
  let J (v : (ZMod c)ˣ) (k : ℤ) := ∫ x in Ico (0:ℝ) 1,
    F ((c:ℝ)*x+(A v 1 1:ℝ)+(k:ℝ)*(c:ℝ))
  have hterm (v : (ZMod c)ˣ) (k : ℤ) :
      poincarePhase n (-((A v*T^k : SL(2, ℤ)) 1 1:ℝ)/(c:ℝ)) *
        poincarePhase m (-((A v*T^k : SL(2, ℤ)) 0 0:ℝ)/(c:ℝ)) *
        (∫ x in Ico (0:ℝ) 1, F ((c:ℝ)*x+((A v*T^k : SL(2, ℤ)) 1 1:ℝ))) = phase v * J v k := by
    obtain ⟨ha,_,hd⟩ := same_cusp_right_translation_entries (A v) k
    rw [ha, hd, (hA v).2.1]
    have harg : -(((A v 1 1+(c:ℤ)*k):ℤ):ℝ)/(c:ℝ) =
        -(A v 1 1:ℝ)/(c:ℝ)+((-k:ℤ):ℝ) := by
      push_cast
      field_simp [hc.ne']
      <;> ring
    rw [harg, poincarePhase_add_integer]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ico
    intro x _
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hJ (v : (ZMod c)ˣ) : (∑' k : ℤ, J v k) = (c:ℝ)⁻¹ • ∫ ξ : ℝ, F ξ :=
    tsum_integral_displacement_band hc (A v 1 1:ℝ) hF
  calc
    _ = ∑ v, phase v * ((c:ℝ)⁻¹ • ∫ ξ : ℝ, F ξ) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [← smul_eq_mul (a := phase v), tsum_const_smul'', hJ]
    _ = _ := by
      rw [← Finset.sum_mul, show ∑ v, phase v = _ from hSum n m]
      simp only [Complex.real_smul]
      ring
end H1.ShortC2
end
/- H1S1SameCuspOrbits -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup MeasureTheory Set
open scoped MatrixGroups
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
abbrev SameCuspModulus (q : ℕ) := {c : ℕ // 0 < c ∧ q ∣ c}
instance {q : ℕ} (c : SameCuspModulus q) : NeZero c.val := ⟨c.property.1.ne'⟩
def sameCuspResidueMatrix {q : ℕ} (c : SameCuspModulus q) :
    (ZMod c.val)ˣ → SL(2, ℤ) :=
  (exists_sameCusp_horizontal_sum c.property.2).choose
theorem sameCuspResidueMatrix_spec {q : ℕ} (c : SameCuspModulus q) (v : (ZMod c.val)ˣ) :
    sameCuspResidueMatrix c v ∈ CongruenceSubgroup.Gamma0 q ∧
    sameCuspResidueMatrix c v 1 0 = (c.val : ℤ) ∧
    sameCuspResidueMatrix c v 1 1 = ((v : ZMod c.val).val : ℤ) :=
  (exists_sameCusp_horizontal_sum c.property.2).choose_spec.1 v
abbrev SameCuspOrbit (q : ℕ) := Σ c : SameCuspModulus q, (ZMod c.val)ˣ × ℤ
def sameCuspOrbitMatrix {q : ℕ} (p : SameCuspOrbit q) : SL(2, ℤ) :=
  sameCuspResidueMatrix p.1 p.2.1 * T^p.2.2
theorem sameCuspOrbitMatrix_entries {q : ℕ} (p : SameCuspOrbit q) :
    sameCuspOrbitMatrix p 0 0 = sameCuspResidueMatrix p.1 p.2.1 0 0 ∧
    sameCuspOrbitMatrix p 1 0 = (p.1.val : ℤ) ∧
    sameCuspOrbitMatrix p 1 1 = ((p.2.1 : ZMod p.1.val).val : ℤ) + (p.1.val : ℤ)*p.2.2 := by
  obtain ⟨ha,hc,hd⟩ := same_cusp_right_translation_entries
    (sameCuspResidueMatrix p.1 p.2.1) p.2.2
  obtain ⟨_,hc',hd'⟩ := sameCuspResidueMatrix_spec p.1 p.2.1
  exact ⟨ha,hc.trans hc',by rw [sameCuspOrbitMatrix,hd,hc',hd']⟩
theorem sameCuspOrbitMatrix_mem {q : ℕ} (p : SameCuspOrbit q) :
    sameCuspOrbitMatrix p ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem, (sameCuspOrbitMatrix_entries p).2.1]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast p.1.property.2)
theorem sameCusp_horizontal_sum {q : ℕ} (c : SameCuspModulus q)
    (n m : ℤ) {F : ℝ → ℂ} (hF : Integrable F) :
    (∑ v : (ZMod c.val)ˣ, ∑' k : ℤ,
      poincarePhase n (-(sameCuspOrbitMatrix ⟨c,v,k⟩ 1 1:ℝ)/(c.val:ℝ)) *
      poincarePhase m (-(sameCuspOrbitMatrix ⟨c,v,k⟩ 0 0:ℝ)/(c.val:ℝ)) *
      ∫ x in Ico (0:ℝ) 1, F ((c.val:ℝ)*x+(sameCuspOrbitMatrix ⟨c,v,k⟩ 1 1:ℝ))) =
    ((c.val:ℝ)⁻¹) • (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-m) * ∫ ξ : ℝ, F ξ) :=
  (exists_sameCusp_horizontal_sum c.property.2).choose_spec.2 n m hF
def sameCuspMatrix {q : ℕ} (p : Unit ⊕ SameCuspOrbit q) : SL(2, ℤ) :=
  p.elim (fun _ => 1) sameCuspOrbitMatrix
private theorem sameCuspMatrix_mem {q : ℕ} (p : Unit ⊕ SameCuspOrbit q) :
    sameCuspMatrix p ∈ CongruenceSubgroup.Gamma0 q := by
  cases p with
  | inl _ => exact Subgroup.one_mem _
  | inr p => exact sameCuspOrbitMatrix_mem p
private theorem sameCuspMatrix_positive {q : ℕ} (p : Unit ⊕ SameCuspOrbit q) :
    positiveCuspRow (sameCuspMatrix p 1) := by
  cases p with
  | inl _ => exact Or.inr ⟨by simp [sameCuspMatrix],by simp [sameCuspMatrix]⟩
  | inr p =>
    left
    change 0 < sameCuspOrbitMatrix p 1 0
    rw [(sameCuspOrbitMatrix_entries p).2.1]
    exact_mod_cast p.1.property.1
private def sameCuspRow {q : ℕ} (p : Unit ⊕ SameCuspOrbit q) : Gamma0PositiveRow q :=
  ⟨sameCuspMatrix p 1, sameCuspMatrix_positive p, by
    refine ⟨-(sameCuspMatrix p 0 1), sameCuspMatrix p 0 0, ?_⟩
    have h := (sameCuspMatrix p).det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (CongruenceSubgroup.Gamma0_mem.1 (sameCuspMatrix_mem p))⟩
private theorem sameCuspOrbit_row_injective {q : ℕ} :
    Injective (fun p : SameCuspOrbit q => sameCuspOrbitMatrix p 1) := by
  rintro ⟨c,v,k⟩ ⟨c',v',k'⟩ he
  have hc := congrFun he 0
  simp only [(sameCuspOrbitMatrix_entries ⟨c,v,k⟩).2.1,
    (sameCuspOrbitMatrix_entries ⟨c',v',k'⟩).2.1] at hc
  have hcc : c = c' := Subtype.ext (by exact_mod_cast hc)
  subst c'
  have hd := congrFun he 1
  simp only [(sameCuspOrbitMatrix_entries ⟨c,v,k⟩).2.2,
    (sameCuspOrbitMatrix_entries ⟨c,v',k'⟩).2.2] at hd
  have hz := congrArg (fun t : ℤ => (t : ZMod c.val)) hd
  have hv : v = v' := Units.ext (by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] using hz)
  subst v'
  have hk : k = k' := mul_left_cancel₀ (by exact_mod_cast c.property.1.ne' : (c.val:ℤ) ≠ 0)
    (add_left_cancel hd)
  subst k'
  rfl
private theorem sameCuspRow_bijective (q : ℕ) : Bijective (@sameCuspRow q) := by
  constructor
  · intro p p' h
    have hr := congrArg Subtype.val h
    rcases p with p | p <;> rcases p' with p' | p'
    · rw [show p = p' from Subsingleton.elim _ _]
    · have hc := congrFun hr 0
      change (1 : SL(2, ℤ)) 1 0 = sameCuspOrbitMatrix p' 1 0 at hc
      rw [(sameCuspOrbitMatrix_entries p').2.1] at hc
      have hpos : 0 < (p'.1.val:ℤ) := by exact_mod_cast p'.1.property.1
      simp at hc
      omega
    · have hc := congrFun hr 0
      change sameCuspOrbitMatrix p 1 0 = (1 : SL(2, ℤ)) 1 0 at hc
      rw [(sameCuspOrbitMatrix_entries p).2.1] at hc
      have hpos : 0 < (p.1.val:ℤ) := by exact_mod_cast p.1.property.1
      simp at hc
      omega
    · exact congrArg Sum.inr (sameCuspOrbit_row_injective hr)
  · rintro ⟨p,hpos,hcop,hq⟩
    rcases hpos with hc | ⟨hc,hd⟩
    · let c : ℕ := (p 0).toNat
      have hc' : (c : ℤ) = p 0 := Int.toNat_of_nonneg hc.le
      have hc₀ : 0 < c := by exact_mod_cast (hc' ▸ hc : 0 < (c:ℤ))
      have hqc : q ∣ c := by rw [← hc'] at hq; exact_mod_cast hq
      letI : NeZero c := ⟨hc₀.ne'⟩
      let C : SameCuspModulus q := ⟨c,hc₀,hqc⟩
      obtain ⟨u,v,he⟩ := hcop
      have he' : (p 1 : ZMod C.val) * (v : ZMod C.val) = 1 := by
        have h := congrArg (fun t : ℤ => (t : ZMod C.val)) he
        rw [← hc'] at h
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          mul_zero, zero_mul, zero_add, Int.cast_one, mul_comm] using h
      let V : (ZMod C.val)ˣ := Units.mkOfMulEqOne (p 1 : ZMod C.val) _ he'
      refine ⟨Sum.inr ⟨C,V,p 1 / (c:ℤ)⟩, Subtype.ext ?_⟩
      funext j
      fin_cases j
      · exact (sameCuspOrbitMatrix_entries ⟨C,V,p 1 / (c:ℤ)⟩).2.1.trans hc'
      · change sameCuspOrbitMatrix ⟨C,V,p 1 / (c:ℤ)⟩ 1 1 = p 1
        rw [(sameCuspOrbitMatrix_entries ⟨C,V,p 1 / (c:ℤ)⟩).2.2]
        change (((p 1 : ZMod C.val).val : ℕ) : ℤ) + (c:ℤ)*(p 1/(c:ℤ)) = p 1
        rw [ZMod.val_intCast]
        exact Int.emod_add_mul_ediv _ _
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      funext j
      fin_cases j <;> simp [sameCuspRow, sameCuspMatrix, hc, hd]
theorem sameCusp_series_reindex {q : ℕ} {ψ : UpperHalfPlane → ℂ}
    (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (z : UpperHalfPlane) :
    gamma0PoincareSeries q ψ z =
      ∑' p : Unit ⊕ SameCuspOrbit q, ψ (sameCuspMatrix p • z) := by
  rw [gamma0PoincareSeries_sum_positiveRows hInv]
  let e := Equiv.ofBijective _ (sameCuspRow_bijective q)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  have hp : (e p).val = sameCuspMatrix p 1 := rfl
  have hIdx := gamma0PositiveRowEquiv_apply (e p) (sameCuspMatrix_mem p) hp.symm
  rw [← gamma0MatrixCuspIndex_evaluate (sameCuspMatrix_mem p) hInv z, ← hIdx,
    gamma0PositiveRowEquiv_apply (e p) (gamma0MatrixOfPositiveRow_mem (e p))
      (gamma0MatrixOfPositiveRow_row (e p))]
  exact (gamma0MatrixCuspIndex_evaluate (gamma0MatrixOfPositiveRow_mem (e p)) hInv z).symm
end
end H1.ShortC2
end
/- H1CShortC2PoincareRadial -/
section
namespace H1.ShortC2
noncomputable def poincareAngular (n : ℤ) : ℂ :=
  (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
theorem hasDerivAt_poincare_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := by
  let A : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA (t : ℝ) : A t = (t:ℂ) := by simp [A, Complex.real_smul]
  have hF : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := funext hA
  have hs := A.hasFDerivAt (x := x)
  simpa only [hF, hA, Complex.ofReal_one] using hs.hasDerivAt
theorem hasDerivAt_poincarePhase (n : ℤ) (x : ℝ) :
    HasDerivAt (poincarePhase n) (poincareAngular n * poincarePhase n x) x := by
  have harg : HasDerivAt (fun t : ℝ => poincareAngular n*(t:ℂ)) (poincareAngular n) x := by
    simpa only [mul_one] using (hasDerivAt_poincare_ofReal x).const_mul (poincareAngular n)
  change HasDerivAt (fun t : ℝ => Complex.exp (poincareAngular n*(t:ℂ)))
    (poincareAngular n * Complex.exp (poincareAngular n*(x:ℂ))) x
  simpa only [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_exp (poincareAngular n*(x:ℂ))).comp x harg
noncomputable def poincareRadialMode (n : ℤ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ ((n.natAbs : ℝ)*p.2) * poincarePhase n p.1 / (Real.sqrt (n.natAbs : ℝ) : ℂ)
theorem continuous_poincareRadialMode (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (poincareRadialMode n φ) := by
  unfold poincareRadialMode
  exact ((hφ.comp (continuous_const.mul continuous_snd)).mul
    ((continuous_poincarePhase n).comp continuous_fst)).div_const _
theorem hasDerivAt_poincareRadialMode_x (n : ℤ) (φ : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => poincareRadialMode n φ (t,y))
      (poincareAngular n * poincareRadialMode n φ (x,y)) x := by
  let δ : ℂ := (Real.sqrt (n.natAbs : ℝ) : ℂ)
  let f : ℂ := φ ((n.natAbs : ℝ)*y)
  have h := ((hasDerivAt_poincarePhase n x).const_mul f).div_const δ
  have hvalue : f * (poincareAngular n * poincarePhase n x) / δ =
      poincareAngular n * poincareRadialMode n φ (x,y) := by
    simp only [poincareRadialMode,f,δ,div_eq_mul_inv]
    ring
  rw [hvalue] at h
  exact h
theorem hasDerivAt_poincareRadialMode_y (n : ℤ) {φ dφ : ℝ → ℂ} (x y : ℝ)
    (hφ : HasDerivAt φ (dφ ((n.natAbs : ℝ)*y)) ((n.natAbs : ℝ)*y)) :
    HasDerivAt (fun t : ℝ => poincareRadialMode n φ (x,t))
      (((n.natAbs : ℝ) : ℂ) * poincareRadialMode n dφ (x,y)) y := by
  have ha : HasDerivAt (fun t : ℝ => (n.natAbs : ℝ)*t) (n.natAbs : ℝ) y := by
    simpa using (hasDerivAt_id y).const_mul (n.natAbs : ℝ)
  let δ : ℂ := (Real.sqrt (n.natAbs : ℝ) : ℂ)
  have hr := ((hφ.scomp y ha).mul_const (poincarePhase n x)).div_const δ
  have hvalue : ((n.natAbs : ℝ) • dφ ((n.natAbs : ℝ)*y)) * poincarePhase n x / δ =
      (((n.natAbs : ℝ) : ℂ) * poincareRadialMode n dφ (x,y)) := by
    simp only [poincareRadialMode,δ,Complex.real_smul,div_eq_mul_inv]
    ring
  rw [hvalue] at hr
  exact hr
private theorem complex_natAbs_sq (n : ℤ) : (((n.natAbs : ℝ) : ℂ) ^ 2) = (n : ℂ)^2 := by
  cases n <;> simp [Int.cast_negSucc] <;> ring
noncomputable def poincareRadialOperator (φ ddφ : ℝ → ℂ) (u : ℝ) : ℂ :=
  -((u^2 : ℝ) : ℂ)*ddφ u + (((2*Real.pi*u)^2 : ℝ) : ℂ)*φ u
theorem poincareRadialMode_laplacian (n : ℤ) (φ ddφ : ℝ → ℂ) (x y : ℝ) :
    -((y^2 : ℝ) : ℂ) *
        (poincareAngular n ^ 2 * poincareRadialMode n φ (x,y) +
          (((n.natAbs : ℝ) : ℂ)^2) * poincareRadialMode n ddφ (x,y)) =
      poincareRadialMode n (poincareRadialOperator φ ddφ) (x,y) := by
  have hω : poincareAngular n^2 = -(((n.natAbs : ℝ) : ℂ)^2 * (2*(Real.pi:ℂ))^2) := by
    rw [complex_natAbs_sq, poincareAngular, mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [hω]
  unfold poincareRadialMode poincareRadialOperator
  push_cast
  simp only [div_eq_mul_inv]
  ring
end H1.ShortC2
end
/- H1CShortC2PoincareStrip -/
section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal NNReal
namespace H1.ShortC2
noncomputable def hyperbolicDensityY (y : ℝ) : ℝ≥0∞ :=
  ↑((1 / ‖y‖₊)^2 : ℝ≥0)
private theorem measurable_densityY : Measurable hyperbolicDensityY := by
  unfold hyperbolicDensityY
  fun_prop
private theorem translationStrip_image_prod :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' translationStrip) =
      Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨hz,z.im_pos⟩
  · intro hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp.2⟩
    exact ⟨z,⟨z,hp.1,rfl⟩,rfl⟩
private theorem measurePreserving_upperHalfPlane_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := by
  exact ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
theorem lintegral_translationStrip_coords (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in translationStrip, F (z.re,z.im)) =
      ∫⁻ y in Ioi 0, ∫⁻ x in Ico (0:ℝ) 1, hyperbolicDensityY y * F (x,y) := by
  let W : ℝ × ℝ → ℝ≥0∞ := fun p => hyperbolicDensityY p.2 * F p
  have hW : Measurable W := (measurable_densityY.comp measurable_snd).mul hF
  have hD :
      Measurable (fun z : ℍ => ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℍ → ℝ≥0∞) := by
    have hd (z : ℍ) : ‖z.im‖₊ = NNReal.mk z.im z.im_pos.le := Real.nnnorm_of_nonneg z.im_pos.le
    simp only [← hd]
    exact measurable_densityY.comp continuous_im.measurable
  have hF' : Measurable (fun z : ℍ => F (z.re,z.im)) :=
    hF.comp (continuous_re.measurable.prodMk continuous_im.measurable)
  calc
    _ = ∫⁻ z in translationStrip, W (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hD hF'
        measurable_translationStrip]
      apply setLIntegral_congr_fun measurable_translationStrip
      intro z _
      change _ = hyperbolicDensityY z.im * F (z.re,z.im)
      unfold hyperbolicDensityY
      rw [Real.nnnorm_of_nonneg z.im_pos.le, Pi.mul_apply]
    _ = ∫⁻ w in UpperHalfPlane.coe '' translationStrip,
        W (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) := by
      exact measurePreserving_upperHalfPlane_coe.setLIntegral_comp_emb measurableEmbedding_coe
        (fun w => W (Complex.measurableEquivRealProd w)) translationStrip
    _ = ∫⁻ w in UpperHalfPlane.coe '' translationStrip,
        W (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = ∫⁻ p in Ico (0:ℝ) 1 ×ˢ Ioi 0, W p := by
      rw [← translationStrip_image_prod]
      exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding W _
    _ = _ := by
      rw [Measure.volume_eq_prod, setLIntegral_prod_symm _ hW.aemeasurable]
theorem integral_translationStrip_cancel_density (F : ℝ × ℝ → ℂ) :
    (∫ z in translationStrip, ((z.im ^ 2 : ℝ) : ℂ) * F (z.re,z.im)) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
  have hD : Measurable (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) := by
    refine (measurable_const.div ?_).pow_const _
    exact (continuous_im.subtype_mk _).measurable
  calc
    _ = ∫ z in translationStrip, F (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def,
        setIntegral_withDensity_eq_setIntegral_smul hD _ measurable_translationStrip]
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hY : ((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ) : ℂ) *
          ((z.im^2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
        field_simp [z.im_ne_zero]
      change (((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ)) •
        (((z.im^2 : ℝ) : ℂ)*F (z.re,z.im))) = _
      rw [Complex.real_smul, ← mul_assoc, hY, one_mul]
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip,
        F (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) :=
      (measurePreserving_upperHalfPlane_coe.setIntegral_image_emb measurableEmbedding_coe
        (fun w => F (Complex.measurableEquivRealProd w)) translationStrip).symm
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip, F (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = _ := by
      rw [← translationStrip_image_prod, ← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
        Complex.measurableEquivRealProd.measurableEmbedding F _).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGreen -/
section
open Filter MeasureTheory Set
namespace H1.ShortC2
private theorem integrableOn_rect {a b c d : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntegrableOn F (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
private theorem setIntegral_rect_partial_mul_add_zero {a b c d : ℝ} (hcd : c ≤ d)
    {U dU V dV : ℝ × ℝ → ℂ}
    (hU : ContinuousOn U (Icc a b ×ˢ Icc c d))
    (hdU : ContinuousOn dU (Icc a b ×ˢ Icc c d))
    (hV : ContinuousOn V (Icc a b ×ˢ Icc c d))
    (hdV : ContinuousOn dV (Icc a b ×ˢ Icc c d))
    (hderU : ∀ x ∈ Icc a b, ∀ y ∈ Ioo c d, HasDerivAt (fun t => U (x,t)) (dU (x,y)) y)
    (hderV : ∀ x ∈ Icc a b, ∀ y ∈ Ioo c d, HasDerivAt (fun t => V (x,t)) (dV (x,y)) y)
    (hEdge : ∀ x ∈ Icc a b, U (x,d) * V (x,d) = U (x,c) * V (x,c)) :
    (∫ p in Icc a b ×ˢ Icc c d, (dU p * V p + U p * dV p) ∂(volume.prod volume)) = 0 := by
  have hContinuous : ContinuousOn (fun p => dU p * V p + U p * dV p)
      (Icc a b ×ˢ Icc c d) := (hdU.mul hV).add (hU.mul hdV)
  rw [setIntegral_prod (fun p => dU p * V p + U p * dV p) (integrableOn_rect hContinuous)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hm : MapsTo (fun y : ℝ => (x,y)) (Icc c d) (Icc a b ×ˢ Icc c d) :=
    fun _ hy => ⟨hx,hy⟩
  have hc : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hu := hU.comp hc.continuousOn hm
  have hv := hV.comp hc.continuousOn hm
  have hdu := hdU.comp hc.continuousOn hm
  have hdv := hdV.comp hc.continuousOn hm
  have hh := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := c) (b := d) (u := fun t => U (x,t)) (v := fun t => V (x,t))
    (u' := fun t => dU (x,t)) (v' := fun t => dV (x,t))
    (by simpa only [uIcc_of_le hcd, Function.comp_def] using hu)
    (by simpa only [uIcc_of_le hcd, Function.comp_def] using hv)
    (by simpa [min_eq_left hcd,max_eq_right hcd] using hderU x hx)
    (by simpa [min_eq_left hcd,max_eq_right hcd] using hderV x hx)
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd, Function.comp_def] using hdu))
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hcd, Function.comp_def] using hdv))
  rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc,
    hEdge x hx, sub_self] at hh
  exact hh
theorem poincareGreen_rect {a b : ℝ} (hab : a ≤ b)
    {Ux Uy Uxx Uyy V Vx Vy : ℝ × ℝ → ℂ}
    (hUx : ContinuousOn Ux (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUy : ContinuousOn Uy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUxx : ContinuousOn Uxx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hUyy : ContinuousOn Uyy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => Ux (t,y)) (Uxx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => Uy (x,t)) (Uyy (x,y)) y)
    (hDvx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDvy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriodUx : ∀ y ∈ Icc a b, Ux (1,y) = Ux (0,y))
    (hPeriodV : ∀ y ∈ Icc a b, V (1,y) = V (0,y))
    (hVanishing : ∀ x ∈ Icc (0:ℝ) 1, Uy (x,a) = 0 ∧ Uy (x,b) = 0) :
    let R := Icc (0:ℝ) 1 ×ˢ Icc a b
    (∫ p in R, (Ux p * Vx p + Uy p * Vy p) ∂(volume.prod volume)) =
      ∫ p in R, (-(Uxx p + Uyy p) * V p) ∂(volume.prod volume) := by
  let R := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hSwap : MapsTo Prod.swap (Icc a b ×ˢ Icc (0:ℝ) 1) R := fun _ hp => ⟨hp.2,hp.1⟩
  have hx : (∫ p in R, (Uxx p * V p + Ux p * Vx p) ∂(volume.prod volume)) = 0 := by
    rw [← setIntegral_prod_swap]
    exact setIntegral_rect_partial_mul_add_zero (by norm_num : (0:ℝ) ≤ 1)
      (hUx.comp continuous_swap.continuousOn hSwap) (hUxx.comp continuous_swap.continuousOn hSwap)
      (hV.comp continuous_swap.continuousOn hSwap) (hVx.comp continuous_swap.continuousOn hSwap)
      hDx hDvx (fun y hy => by
        change Ux (1,y) * V (1,y) = Ux (0,y) * V (0,y)
        rw [hPeriodUx y hy, hPeriodV y hy])
  have hy : (∫ p in R, (Uyy p * V p + Uy p * Vy p) ∂(volume.prod volume)) = 0 :=
    setIntegral_rect_partial_mul_add_zero hab hUy hUyy hV hVy hDy hDvy
      (fun x hx => by simp [(hVanishing x hx).1,(hVanishing x hx).2])
  have ixx : IntegrableOn (fun p => Uxx p * V p) R (volume.prod volume) := integrableOn_rect (hUxx.mul hV)
  have iyy : IntegrableOn (fun p => Uyy p * V p) R (volume.prod volume) := integrableOn_rect (hUyy.mul hV)
  have ix : IntegrableOn (fun p => Ux p * Vx p) R (volume.prod volume) := integrableOn_rect (hUx.mul hVx)
  have iy : IntegrableOn (fun p => Uy p * Vy p) R (volume.prod volume) := integrableOn_rect (hUy.mul hVy)
  rw [integral_add ixx ix] at hx
  rw [integral_add iyy iy] at hy
  have he : (fun p => -(Uxx p + Uyy p) * V p) =
      (fun p => -(Uxx p * V p + Uyy p * V p)) := by funext p; ring
  change (∫ p in R, (Ux p * Vx p + Uy p * Vy p) ∂(volume.prod volume)) =
    ∫ p in R, (-(Uxx p + Uyy p) * V p) ∂(volume.prod volume)
  rw [integral_add ix iy, he, integral_neg, integral_add ixx iyy]
  linear_combination hx + hy
end H1.ShortC2
end
/- H1CShortC2PoincareRadialStrip -/
section
open Set MeasureTheory UpperHalfPlane
namespace H1.ShortC2
private theorem setIntegral_full_strip_eq_rect {a b : ℝ} (ha : 0 < a)
    (F : ℝ × ℝ → ℂ) (hF : ∀ p : ℝ × ℝ, p.2 ∉ Icc a b → F p = 0) :
    (∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume)) =
      ∫ p in Icc (0:ℝ) 1 ×ˢ Icc a b, F p ∂((volume : Measure ℝ).prod volume) := by
  have hRestrict : (volume : Measure ℝ).restrict (Ico 0 1) = volume.restrict (Icc 0 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  calc
    _ = ∫ p in Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
      rw [← Measure.prod_restrict, hRestrict, Measure.prod_restrict]
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod measurableSet_Ioi)
        (fun p hp => ⟨hp.1,ha.trans_le hp.2.1⟩)
      intro p hp
      exact hF p (fun hy => hp.2 ⟨hp.1.1,hy⟩)
theorem poincareGreen_radialMode_strip (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ dφ ddφ : ℝ → ℂ} (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {V Vx Vy : ℝ × ℝ → ℂ}
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriod : ∀ y ∈ Icc a b, V (1,y) = V (0,y)) :
    (∫ z in translationStrip, ((z.im^2 : ℝ):ℂ) *
      (poincareAngular n * poincareRadialMode n φ (z.re,z.im) * Vx (z.re,z.im) +
        (((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ (z.re,z.im)) * Vy (z.re,z.im))) =
      ∫ z in translationStrip, poincareRadialMode n (poincareRadialOperator φ ddφ) (z.re,z.im) *
        V (z.re,z.im) := by
  let Ux (p : ℝ × ℝ) := poincareAngular n * poincareRadialMode n φ p
  let Uy (p : ℝ × ℝ) := ((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ p
  let Uxx (p : ℝ × ℝ) := poincareAngular n^2 * poincareRadialMode n φ p
  let Uyy (p : ℝ × ℝ) := ((n.natAbs : ℝ):ℂ)^2 * poincareRadialMode n ddφ p
  let F (p : ℝ × ℝ) := Ux p * Vx p + Uy p * Vy p
  let G (p : ℝ × ℝ) := -(Uxx p + Uyy p) * V p
  have hOp (z : ℍ) : poincareRadialMode n (poincareRadialOperator φ ddφ) (z.re,z.im) * V (z.re,z.im) =
      ((z.im^2 : ℝ):ℂ) * G (z.re,z.im) := by
    rw [← poincareRadialMode_laplacian n φ ddφ z.re z.im]
    simp only [G, Uxx, Uyy]
    ring
  have hOff (p : ℝ × ℝ) (hp : p.2 ∉ Icc a b) : F p = 0 ∧ G p = 0 := by
    have hp' : p.2 ∉ Ioo a b := fun h => hp ⟨h.1.le,h.2.le⟩
    obtain ⟨h₀,h₁,h₂⟩ := hSupport p.2 hp'
    simp only [F,G,Ux,Uy,Uxx,Uyy,poincareRadialMode,h₀,h₁,h₂,
      zero_mul, zero_div, mul_zero, add_zero, neg_zero, and_self]
  change (∫ z in translationStrip, ((z.im^2 : ℝ):ℂ) * F (z.re,z.im)) = _
  simp_rw [hOp]
  rw [integral_translationStrip_cancel_density F, integral_translationStrip_cancel_density G,
    setIntegral_full_strip_eq_rect ha F (fun p hp => (hOff p hp).1),
    setIntegral_full_strip_eq_rect ha G (fun p hp => (hOff p hp).2)]
  exact poincareGreen_rect hab
    ((continuous_poincareRadialMode n hφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hdφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hφ).const_mul _).continuousOn
    ((continuous_poincareRadialMode n hddφ).const_mul _).continuousOn
    hV hVx hVy
    (fun y _ x _ => by
      simpa only [Ux,Uxx,pow_two,mul_assoc] using
        (hasDerivAt_poincareRadialMode_x n φ x y).const_mul (poincareAngular n))
    (fun x _ y _ => by
      simpa only [Uy,Uyy,pow_two,mul_assoc] using
        (hasDerivAt_poincareRadialMode_y n (dφ := ddφ) x y (hDerdφ _)).const_mul ((n.natAbs : ℝ):ℂ))
    hDx hDy
    (fun y _ => by
      have hh : poincarePhase n 1 = poincarePhase n 0 := by simpa using poincarePhase_add_integer n 1 0
      simp [Ux,poincareRadialMode,hh])
    hPeriod
    (fun x _ => by
      have h₀ := (hSupport a (fun hp => (lt_irrefl a) hp.1)).2.1
      have h₁ := (hSupport b (fun hp => (lt_irrefl b) hp.2)).2.1
      simp only [Uy,poincareRadialMode,h₀,h₁,zero_mul,zero_div,mul_zero,and_self])
end H1.ShortC2
end
/- H1CShortC2PoincareEnergy -/
section
open Matrix UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable def poincareEnergy (z : ℍ) (A B : ℂ →L[ℝ] ℂ) : ℂ :=
  ((z.im ^ 2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I))
private theorem realLinear_apply_complex (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := by
      apply congrArg A
      apply Complex.ext <;> simp [Complex.real_smul]
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
private theorem complexDirectional_rotation (A B : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w * conj (B w) + A (w*Complex.I) * conj (B (w*Complex.I)) =
      ((‖w‖^2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I)) := by
  rw [realLinear_apply_complex A w, realLinear_apply_complex B w,
    realLinear_apply_complex A (w*Complex.I), realLinear_apply_complex B (w*Complex.I),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring
private theorem positive_moebiusDerivative_apply {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) (w : ℂ) :
    UpperHalfPlane.smulFDeriv g z w = (g.det.val / UpperHalfPlane.denom g z ^ 2)*w := by
  have h : 0 < g.val.det := hg
  simp [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, h, mul_comm]
private theorem positive_moebiusDerivative_height {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) :
    z.im * ‖(g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2‖ = (g • z).im := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.normSq_eq_norm_sq]
  ring
theorem poincareEnergy_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) (A B : ℂ →L[ℝ] ℂ) :
    poincareEnergy z (A ∘L UpperHalfPlane.smulFDeriv g z)
      (B ∘L UpperHalfPlane.smulFDeriv g z) = poincareEnergy (g • z) A B := by
  unfold poincareEnergy
  simp only [ContinuousLinearMap.comp_apply, positive_moebiusDerivative_apply hg,
    mul_one, complexDirectional_rotation]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, positive_moebiusDerivative_height hg z]
theorem poincareEnergy_comp_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℝ F (g • z : ℍ)) (hG : DifferentiableAt ℝ G (g • z : ℍ)) :
    poincareEnergy z
      (fderiv ℝ (fun w : ℂ => F (g • UpperHalfPlane.ofComplex w : ℍ)) z)
      (fderiv ℝ (fun w : ℂ => G (g • UpperHalfPlane.ofComplex w : ℍ)) z) =
        poincareEnergy (g • z) (fderiv ℝ F (g • z : ℍ)) (fderiv ℝ G (g • z : ℍ)) := by
  let W (w : ℂ) := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hD : HasFDerivAt W (UpperHalfPlane.smulFDeriv g z) (z : ℂ) :=
    (UpperHalfPlane.hasStrictFDerivAt_smul g z).hasFDerivAt
  have hFw : HasFDerivAt F (fderiv ℝ F (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hF.hasFDerivAt
  have hGw : HasFDerivAt G (fderiv ℝ G (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hG.hasFDerivAt
  change poincareEnergy z (fderiv ℝ (F ∘ W) (z : ℂ)) (fderiv ℝ (G ∘ W) (z : ℂ)) = _
  rw [(hFw.comp (z : ℂ) hD).fderiv, (hGw.comp (z : ℂ) hD).fderiv]
  exact poincareEnergy_moebius hg z _ _
end H1.ShortC2
end
/- H1CShortC2PoincareLocal -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology
namespace H1.ShortC2
private theorem gamma0CuspIndex_eq_of_bottom_row {q : ℕ} {i j : Gamma0CuspIndex q}
    {A B : SL(2, ℤ)}
    (hA : effectiveModularHom A =
      ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup))
    (hB : effectiveModularHom B =
      ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup))
    (hrow : A 1 = B 1) : i = j := by
  obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hrow
  let h : translationSubgroup q :=
    (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
  have he : poincareCosetRep (translationSubgroup q) i =
      (h : effectiveGamma0 q)*poincareCosetRep (translationSubgroup q) j := by
    apply Subtype.ext
    change ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup) =
      effectiveModularHom (T^m) *
        ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup)
    rw [← hA, ← hB, hm, map_mul]
  have hi : QuotientGroup.mk (poincareCosetRep (translationSubgroup q) i)⁻¹ = i := by
    simpa using poincareCosetRep_index (translationSubgroup q) 1 i
  have hj := poincareCosetRep_index (translationSubgroup q) h j
  rw [← he] at hj
  exact hi.symm.trans hj
theorem gamma0Poincare_uniform_local_overlap (q : ℕ) {lo L U R : ℝ}
    (hlo : 0 < lo) (hL : 0 < L) (ψ : ℍ → ℂ)
    (hSupport : ∀ z, ψ z ≠ 0 → lo ≤ z.im) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ z : ℍ,
      (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) →
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ∃ z : ℍ,
    (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) ∧ ψ (r i • z) ≠ 0}
  have hlift (i : Visible) := effectiveGamma0_positiveLift (r i.val)
  choose A hA hpos hact using hlift
  let l := min L lo
  have hl : 0 < l := lt_min hL hlo
  let B := Real.sqrt (U/l)
  let C := B/l
  let D := B+C*R
  let box : Set (ℤ × ℤ) := Icc 0 ⌈C⌉ ×ˢ Icc (-⌈D⌉) ⌈D⌉
  have hFin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hmem (i : Visible) : (A i 1 0, A i 1 1) ∈ box := by
    obtain ⟨z, hz, hψ⟩ := i.property
    have hsmul : A i • z = r i.val • z := by
      rw [← effectiveModular_smul, hact] <;> rfl
    have hg := bottom_row_height_bounds (A i) z hl ((min_le_left _ _).trans hz.1) hz.2.1
      (by rw [hsmul]; exact (min_le_right _ _).trans (hSupport _ hψ))
    have hc0 : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
    have hd : |(A i 1 1 : ℝ)| ≤ D := by
      have hR := (abs_nonneg z.re).trans hz.2.2
      calc
        _ = |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ) - (A i 1 0 : ℝ)*z.re| := by ring_nf
        _ ≤ |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)| + |(A i 1 0 : ℝ)*z.re| := by
          simpa using abs_sub_le ((A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)) 0
            ((A i 1 0 : ℝ)*z.re)
        _ ≤ B+C*R := by
          rw [abs_mul]
          exact add_le_add hg.2 (mul_le_mul hg.1 hz.2.2 (abs_nonneg _) (by positivity))
    have hc : (A i 1 0 : ℝ) ≤ (⌈C⌉ : ℝ) :=
      (le_abs_self _).trans (hg.1.trans (Int.le_ceil _))
    have hD : -(⌈D⌉ : ℝ) ≤ (A i 1 1 : ℝ) ∧ (A i 1 1 : ℝ) ≤ (⌈D⌉ : ℝ) :=
      abs_le.mp (hd.trans (Int.le_ceil _))
    exact ⟨⟨hc0, by exact_mod_cast hc⟩, ⟨by exact_mod_cast hD.1, by exact_mod_cast hD.2⟩⟩
  let row (i : Visible) : box := ⟨(A i 1 0, A i 1 1), hmem i⟩
  have hInj : Injective row := by
    intro i j e
    apply Subtype.ext
    apply gamma0CuspIndex_eq_of_bottom_row (hact i) (hact j)
    funext k
    fin_cases k
    · exact congrArg (fun p : box => p.val.1) e
    · exact congrArg (fun p : box => p.val.2) e
  letI : Finite box := hFin
  letI : Finite Visible := Finite.of_injective row hInj
  letI inst : Fintype Visible := Fintype.ofFinite Visible
  refine ⟨(@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩, fun z hz i hi => ?_⟩
  by_contra hψ
  exact hi (Finset.mem_map.2 ⟨(⟨i,z,hz,hψ⟩ : Visible), Finset.mem_univ _, rfl⟩)
theorem gamma0Poincare_eventually_zero_outside (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z, ∀ i ∉ s,
      ψ (poincareCosetRep (translationSubgroup q) i • w) = 0 := by
  obtain ⟨s,hs⟩ := gamma0Poincare_uniform_local_overlap q hlo
    (div_pos z.im_pos (by norm_num : (0:ℝ)<2)) (U := z.im+1) (R := |z.re|+1) ψ hψ
  let O : Set ℍ := {w | z.im/2 < w.im ∧ w.im < z.im+1 ∧ |w.re| < |z.re|+1}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_re.abs continuous_const))
  have hz : z ∈ O := ⟨by linarith [z.im_pos], by linarith, by linarith⟩
  have hN : ∀ᶠ w in 𝓝 z, w ∈ O := hO.mem_nhds hz
  refine ⟨s, hN.mono fun w hw => ?_⟩
  change w ∈ O at hw
  exact hs w ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
theorem gamma0PoincareSeries_eventually_eq_finset_sum (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z,
      gamma0PoincareSeries q ψ w = ∑ i ∈ s, ψ (poincareCosetRep (translationSubgroup q) i • w) := by
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  exact ⟨s, hs.mono fun w hw => tsum_eq_sum hw⟩
end H1.ShortC2
end
/- H1CShortC2PoincareEnergyUnfold -/
section
open Filter Function MeasureTheory Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
noncomputable def poincareDifferential (F : ℍ → ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)
noncomputable def poincareEnergyDensity (F G : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareEnergy z (poincareDifferential F z) (poincareDifferential G z)
private theorem effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ ∀ z : ℍ, A • z = g • z := by
  obtain ⟨A,_,_,hA⟩ := effectiveGamma0_positiveLift g
  refine ⟨(A : GL (Fin 2) ℝ), ?_, fun z => ?_⟩
  · have hd : (A : GL (Fin 2) ℝ).det = 1 := SpecialLinearGroup.det_mapGL A
    rw [hd]
    norm_num
  · change A • z = g • z
    rw [← effectiveModular_smul, hA]
    rfl
private theorem differentiableAt_effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q)
    (ψ : ℍ → ℂ) (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (fun w : ℂ => ψ (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨A,_,hA⟩ := effectiveGamma0_pullback g
  have hs := (UpperHalfPlane.hasStrictFDerivAt_smul A z).hasFDerivAt.differentiableAt
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex)
      ((A • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by simpa [hA] using hψ
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, hA] using
    hψ'.comp (z : ℂ) hs
private theorem poincareEnergyDensity_pullback_invariant {q : ℕ} (g : effectiveGamma0 q)
    {ψ Φ : ℍ → ℂ} (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hΦ : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ w, Φ (h • w) = Φ w) :
    poincareEnergyDensity (fun w => ψ (g • w)) Φ z = poincareEnergyDensity ψ Φ (g • z) := by
  obtain ⟨A,hA,hact⟩ := effectiveGamma0_pullback g
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hψ
  have hΦ' : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hΦ
  simpa only [poincareEnergyDensity, poincareDifferential, Function.comp_def,
    UpperHalfPlane.ofComplex_apply, hact, hInvΦ] using
    poincareEnergy_comp_moebius hA z hψ' hΦ'
private theorem poincareEnergy_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℂ →L[ℝ] ℂ) (G : ℂ →L[ℝ] ℂ) (z : ℍ) :
    poincareEnergy z (∑ i ∈ s, F i) G = ∑ i ∈ s, poincareEnergy z (F i) G := by
  simp only [poincareEnergy, _root_.sum_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
theorem gamma0PoincareEnergy_density_eq_series {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z) (z : ℍ) :
    poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z =
      gamma0PoincareSeries q (poincareEnergyDensity ψ Φ) z := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have hLoc : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), ∀ i ∉ s, f i w = 0 := by
    have ht := hC.tendsto
    rw [UpperHalfPlane.ofComplex_apply] at ht
    exact ht.eventually hs
  have hD (i : Gamma0CuspIndex q) : DifferentiableAt ℝ (f i) (z : ℂ) :=
    differentiableAt_effectiveGamma0_pullback (r i) ψ z (hDiffψ (r i • z))
  have hfderiv : poincareDifferential (gamma0PoincareSeries q ψ) z =
      ∑ i ∈ s, fderiv ℝ (f i) (z : ℂ) := by
    have hsum := HasFDerivAt.fun_sum (u := s) (fun i _ => (hD i).hasFDerivAt)
    unfold poincareDifferential
    refine (hsum.congr_of_eventuallyEq (hLoc.mono fun w hw => ?_)).fderiv
    exact tsum_eq_sum hw
  have hterm (i : Gamma0CuspIndex q) :
      poincareEnergy z (fderiv ℝ (f i) (z : ℂ)) (poincareDifferential Φ z) =
        poincareEnergyDensity ψ Φ (r i • z) :=
    poincareEnergyDensity_pullback_invariant (r i) z
      (hDiffψ (r i • z)) (hDiffΦ (r i • z)) hInvΦ
  have hzero (i : Gamma0CuspIndex q) (hi : i ∉ s) :
      poincareEnergyDensity ψ Φ (r i • z) = 0 := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)
    have hdi := (hconst.congr_of_eventuallyEq (hLoc.mono fun w hw => hw i hi)).fderiv
    rw [← hterm i, hdi]
    simp [poincareEnergy]
  unfold poincareEnergyDensity
  change poincareEnergy z (poincareDifferential (gamma0PoincareSeries q ψ) z)
    (poincareDifferential Φ z) = _
  rw [hfderiv, poincareEnergy_finset_sum]
  change _ = ∑' i, poincareEnergyDensity ψ Φ (r i • z)
  rw [tsum_eq_sum hzero]
  exact Finset.sum_congr rfl fun i _ => hterm i
theorem gamma0Poincare_one_sided_energy {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z) =
      ∫ z in translationStrip, poincareEnergyDensity ψ Φ z := by
  simp_rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
  have hInv (h : translationSubgroup q) (z : ℍ) :
      poincareEnergyDensity ψ Φ (h • z) = poincareEnergyDensity ψ Φ z := by
    change poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z) = poincareEnergyDensity ψ Φ z
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  simpa using gamma0Poincare_one_sided_inner q (poincareEnergyDensity ψ Φ) (fun _ => 1)
    hMeas measurable_const hInv (fun _ _ => rfl) (by simpa using hInt)
theorem gamma0PoincareEnergy_integrableOn {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hMeasGlobal : Measurable (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    IntegrableOn (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ) (gamma0PoincareDomain q) volume := by
  let r := poincareCosetRep (translationSubgroup q)
  let E := poincareEnergyDensity ψ Φ
  have hInv (h : translationSubgroup q) (z : ℍ) : ‖E (h • z)‖ₑ = ‖E z‖ₑ := by
    change ‖poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z)‖ₑ =
      ‖poincareEnergyDensity ψ Φ z‖ₑ
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  have hm (i : Gamma0CuspIndex q) : AEMeasurable (fun z => ‖E (r i • z)‖ₑ)
      (volume.restrict (gamma0PoincareDomain q)) :=
    ((hMeas.comp (measurable_const_smul _)).enorm).aemeasurable
  refine ⟨hMeasGlobal.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in gamma0PoincareDomain q, ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ) < ⊤
  calc
    _ ≤ ∫⁻ z in gamma0PoincareDomain q, ∑' i, ‖E (r i • z)‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ ≤ ∑' i, ‖E (r i • z)‖ₑ
      rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ z in gamma0PoincareDomain q, ‖E (r i • z)‖ₑ := lintegral_tsum hm
    _ = ∫⁻ z in translationStrip, ‖E z‖ₑ :=
      (poincare_lintegral_unfold (translationSubgroup q) r (gamma0PoincareDomain_isFundamentalDomain q)
        (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) (fun z => ‖E z‖ₑ) hInv).symm
    _ < ⊤ := hInt.hasFiniteIntegral
end H1.ShortC2
end
/- H1CShortC2PoincareRadialWeak -/
section
open Filter Function Matrix ModularGroup MeasureTheory Set UpperHalfPlane
open scoped Topology ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable def poincareRadialHalfPlane (n : ℤ) (φ : ℝ → ℂ) (z : ℍ) : ℂ :=
  poincareRadialMode n φ (z.re,z.im)
private theorem radialHalfPlane_differentiableAt (n : ℤ) {φ dφ : ℝ → ℂ}
    (hφ : ∀ u, HasDerivAt φ (dφ u) u) (z : ℍ) :
    DifferentiableAt ℝ (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hα : DifferentiableAt ℝ (fun w : ℂ => (n.natAbs : ℝ)*w.im) (z : ℂ) :=
    (Complex.imCLM.differentiableAt (x := (z : ℂ))).const_mul _
  have hβ : DifferentiableAt ℝ (fun w : ℂ => poincarePhase n w.re) (z : ℂ) :=
    (hasDerivAt_poincarePhase n z.re).differentiableAt.comp (z : ℂ) Complex.reCLM.differentiableAt
  have hF : DifferentiableAt ℝ F (z : ℂ) := by
    have hα' : DifferentiableAt ℝ (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) (z : ℂ) :=
      (hφ _).differentiableAt.comp (z : ℂ) hα
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hα'.mul hβ).mul_const ((Real.sqrt (n.natAbs : ℝ) : ℂ)⁻¹)
  apply (hF.hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
theorem poincare_horizontal_chart {F : ℍ → ℂ} (z : ℍ)
    (hF : DifferentiableAt ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    HasDerivAt (fun t : ℝ => F (UpperHalfPlane.ofComplex ((t:ℂ)+(z.im:ℂ)*Complex.I)))
      (poincareDifferential F z 1) z.re := by
  let w (t : ℝ) : ℂ := (t:ℂ)+(z.im:ℂ)*Complex.I
  have hw : w z.re = (z : ℂ) := by apply Complex.ext <;> simp [w]
  have hd : HasDerivAt w (1:ℂ) z.re := by
    exact (hasDerivAt_poincare_ofReal z.re).add_const ((z.im:ℂ)*Complex.I)
  have hf : HasFDerivAt (F ∘ UpperHalfPlane.ofComplex) (poincareDifferential F z) (w z.re) := by
    rw [hw]
    exact hF.hasFDerivAt
  exact hf.comp_hasDerivAt z.re hd
theorem poincare_vertical_chart {F : ℍ → ℂ} (z : ℍ)
    (hF : DifferentiableAt ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    HasDerivAt (fun t : ℝ => F (UpperHalfPlane.ofComplex ((z.re:ℂ)+(t:ℂ)*Complex.I)))
      (poincareDifferential F z Complex.I) z.im := by
  let w (t : ℝ) : ℂ := (z.re:ℂ)+(t:ℂ)*Complex.I
  have hw : w z.im = (z : ℂ) := by apply Complex.ext <;> simp [w]
  have hd : HasDerivAt w Complex.I z.im := by
    simpa only [one_mul] using ((hasDerivAt_poincare_ofReal z.im).mul_const Complex.I).const_add (z.re:ℂ)
  have hf : HasFDerivAt (F ∘ UpperHalfPlane.ofComplex) (poincareDifferential F z) (w z.im) := by
    rw [hw]
    exact hF.hasFDerivAt
  exact hf.comp_hasDerivAt z.im hd
theorem poincare_radialHalfPlane_differential (n : ℤ) {φ dφ : ℝ → ℂ}
    (hφ : ∀ u, HasDerivAt φ (dφ u) u) (z : ℍ) :
    poincareDifferential (poincareRadialHalfPlane n φ) z 1 =
        poincareAngular n * poincareRadialMode n φ (z.re,z.im) ∧
      poincareDifferential (poincareRadialHalfPlane n φ) z Complex.I =
        ((n.natAbs : ℝ):ℂ) * poincareRadialMode n dφ (z.re,z.im) := by
  have hDiff := radialHalfPlane_differentiableAt n hφ z
  constructor
  · have hcurve := (poincare_horizontal_chart z hDiff).congr_of_eventuallyEq (show
        (fun t : ℝ => poincareRadialMode n φ (t,z.im)) =ᶠ[𝓝 z.re]
          (fun t => poincareRadialHalfPlane n φ
            (UpperHalfPlane.ofComplex ((t:ℂ)+(z.im:ℂ)*Complex.I))) from by
          apply Eventually.of_forall
          intro t
          have ht : 0 < ((t:ℂ)+(z.im:ℂ)*Complex.I).im := by simpa using z.im_pos
          simp [poincareRadialHalfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos ht])
    exact hcurve.deriv.symm.trans (hasDerivAt_poincareRadialMode_x n φ z.re z.im).deriv
  · have hcurve := (poincare_vertical_chart z hDiff).congr_of_eventuallyEq (show
        (fun t : ℝ => poincareRadialMode n φ (z.re,t)) =ᶠ[𝓝 z.im]
          (fun t => poincareRadialHalfPlane n φ
            (UpperHalfPlane.ofComplex ((z.re:ℂ)+(t:ℂ)*Complex.I))) from by
          filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with t ht
          have ht' : 0 < ((z.re:ℂ)+(t:ℂ)*Complex.I).im := by simpa using ht
          simp [poincareRadialHalfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos ht'])
    exact hcurve.deriv.symm.trans (hasDerivAt_poincareRadialMode_y n z.re z.im (hφ _)).deriv
theorem radialHalfPlane_translation (q : ℕ) (n : ℤ) (φ : ℝ → ℂ)
    (h : translationSubgroup q) (z : ℍ) :
    poincareRadialHalfPlane n φ (h • z) = poincareRadialHalfPlane n φ z := by
  obtain ⟨k,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
  change poincareRadialHalfPlane n φ (T ^ k.toAdd • z) = _
  simp only [poincareRadialHalfPlane,poincareRadialMode,ModularGroup.re_T_zpow_smul,
    ModularGroup.im_T_zpow_smul,poincarePhase_add_integer]
theorem gamma0Poincare_radial_weak_identity (q : ℕ) (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ dφ ddφ : ℝ → ℂ} (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {Φ : ℍ → ℂ} (hΦ : Measurable Φ)
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ g : effectiveGamma0 q, ∀ z, Φ (g • z) = Φ z)
    {V Vx Vy : ℝ × ℝ → ℂ}
    (hV : ContinuousOn V (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVx : ContinuousOn Vx (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hVy : ContinuousOn Vy (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hDx : ∀ y ∈ Icc a b, ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => V (t,y)) (Vx (x,y)) x)
    (hDy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, HasDerivAt (fun t => V (x,t)) (Vy (x,y)) y)
    (hPeriod : ∀ y ∈ Icc a b, V (1,y) = V (0,y))
    (hValues : ∀ z : ℍ, V (z.re,z.im) = conj (Φ z) ∧
      Vx (z.re,z.im) = conj (poincareDifferential Φ z 1) ∧
      Vy (z.re,z.im) = conj (poincareDifferential Φ z Complex.I))
    (hMeasEnergy : Measurable (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ))
    (hIntEnergy : IntegrableOn (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ) translationStrip volume)
    (hIntOp : IntegrableOn (fun z => poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z))
      translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) Φ z) =
      ∫ z in gamma0PoincareDomain q,
        gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (Φ z) := by
  have hlo (z : ℍ) (hz : poincareRadialHalfPlane n φ z ≠ 0) : a ≤ z.im := by
    by_contra h
    have he := (hSupport z.im (fun hy => h hy.1.le)).1
    exact hz (by simp only [poincareRadialHalfPlane,poincareRadialMode,he,zero_mul,zero_div])
  have hMOp : Measurable (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) := by
    have hC : Continuous (poincareRadialOperator φ ddφ) := by
      unfold poincareRadialOperator
      fun_prop
    exact ((continuous_poincareRadialMode n hC).comp (continuous_re.prodMk continuous_im)).measurable
  rw [gamma0Poincare_one_sided_energy ha hlo (radialHalfPlane_differentiableAt n hDerφ)
      hDiffΦ (radialHalfPlane_translation q n φ) hInvΦ hMeasEnergy hIntEnergy,
    gamma0Poincare_one_sided_inner q _ Φ hMOp hΦ
      (radialHalfPlane_translation q n _) hInvΦ hIntOp]
  have hEx (z : ℍ) := (poincare_radialHalfPlane_differential n hDerφ z).1
  have hEy (z : ℍ) := (poincare_radialHalfPlane_differential n hDerφ z).2
  simp_rw [poincareEnergyDensity,poincareEnergy,hEx,hEy]
  simpa only [poincareRadialHalfPlane,
    fun z => (hValues z).1, fun z => (hValues z).2.1, fun z => (hValues z).2.2] using
    poincareGreen_radialMode_strip n ha hab hφ hdφ hddφ hDerφ hDerdφ hSupport hV hVx hVy hDx hDy hPeriod
end H1.ShortC2
end
/- H1CShortC2PoincareSmooth -/
section
open Filter Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped Topology MatrixGroups
namespace H1.ShortC2
theorem gamma0PoincareSeries_contDiffAt (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    {ψ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hSmooth : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (z : ℍ) :
    ContDiffAt ℝ 1 ((gamma0PoincareSeries q ψ) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0PoincareSeries_eventually_eq_finset_sum q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have ht := hC.tendsto
  rw [UpperHalfPlane.ofComplex_apply] at ht
  have hS (i : Gamma0CuspIndex q) : ContDiffAt ℝ 1 (f i) (z : ℂ) := by
    obtain ⟨M,_,_,hAct⟩ := effectiveGamma0_positiveLift (r i)
    let g : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ)
    have hd : g.det = 1 := SpecialLinearGroup.det_mapGL M
    have hg : 0 < g.det.val := by rw [hd]; norm_num
    have hG (w : ℍ) : g • w = r i • w := by
      change M • w = r i • w
      rw [← effectiveModular_smul, hAct] <;> rfl
    let W (w : ℂ) : ℂ := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hW : ContDiffAt ℂ 1 W (z : ℂ) :=
      (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
    have hW' : ContDiffAt ℝ 1 W (z : ℂ) := hW.restrict_scalars ℝ
    have hψ' : ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (W (z : ℂ)) := by
      simpa only [W, UpperHalfPlane.ofComplex_apply, hG] using hSmooth (r i • z)
    simpa only [f, W, Function.comp_def, UpperHalfPlane.ofComplex_apply, hG] using
      hψ'.comp (z : ℂ) hW'
  apply (ContDiffAt.sum (s := s) (fun i _ => hS i)).congr_of_eventuallyEq
  exact ht.eventually hs
end H1.ShortC2
end
/- H1S1PoincareWeak -/
section
open Filter Function Matrix MeasureTheory ModularGroup Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def rectPoint (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
private theorem rectPoint_coords (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rectPoint p).re = p.1 ∧ (rectPoint p).im = p.2 := by
  have h : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa using hp
  simp [rectPoint, UpperHalfPlane.ofComplex_apply_of_im_pos h]
private theorem rectPoint_re_im (z : ℍ) : rectPoint (z.re, z.im) = z := by
  obtain ⟨hr, hi⟩ := rectPoint_coords (z.re,z.im) z.im_pos
  apply UpperHalfPlane.coe_injective
  exact Complex.ext hr hi
private theorem continuousOn_rectPoint {a b : ℝ} (ha : 0 < a) :
    ContinuousOn rectPoint (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
  apply UpperHalfPlane.ofComplex.continuousOn.comp
  · exact (Complex.continuous_ofReal.comp continuous_fst |>.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
  · intro p hp
    have hp' : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by
      simpa using ha.trans_le hp.2.1
    exact ⟨⟨_,hp'⟩, mem_univ _, rfl⟩
theorem integrableOn_translationStrip_of_compact_height {E : Type*} [NormedAddCommGroup E] {F : ℍ → E}
    (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hZero : ∀ z : ℍ, z.im ∉ Icc a b → F z = 0) :
    IntegrableOn F translationStrip volume := by
  let rect := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hcompact : IsCompact (rectPoint '' rect) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuousOn_rectPoint ha)
  have hfirst : IntegrableOn F (translationStrip ∩ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (hF.continuousOn.integrableOn_compact hcompact).mono_set ?_
    intro z hz
    exact ⟨(z.re,z.im), ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩, rectPoint_re_im z⟩
  have hrest : IntegrableOn F (translationStrip \ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (show IntegrableOn (0 : ℍ → E) _ volume from integrable_zero _ _ _).congr_fun ?_
      (measurable_translationStrip.diff (continuous_im.measurable measurableSet_Icc))
    intro z hz
    exact (hZero z hz.2).symm
  exact (hfirst.union hrest).mono_set fun z hz =>
    if h : z.im ∈ Icc a b then Or.inl ⟨hz,h⟩ else Or.inr ⟨hz,h⟩
theorem continuous_of_upperHalfPlane_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous F := by
  have heq : (fun z : ℍ => (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) = F := by
    funext z
    simp
  rw [← heq]
  exact continuous_iff_continuousAt.mpr fun z =>
    (hF z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
theorem continuous_poincareDifferential_of_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareDifferential F) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ((hF z).continuousAt_fderiv (by norm_num)).comp UpperHalfPlane.continuous_coe.continuousAt
theorem gamma0Poincare_radial_weak_of_smooth (q : ℕ) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : Continuous φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ g : effectiveGamma0 q, ∀ z, Φ (g • z) = Φ z) :
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) Φ z) =
      ∫ z in gamma0PoincareDomain q,
        gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (Φ z) := by
  let V (p : ℝ × ℝ) := conj (Φ (rectPoint p))
  let Vx (p : ℝ × ℝ) := conj (poincareDifferential Φ (rectPoint p) 1)
  let Vy (p : ℝ × ℝ) := conj (poincareDifferential Φ (rectPoint p) Complex.I)
  have hΦc := continuous_of_upperHalfPlane_chart hΦ
  have hΦd := continuous_poincareDifferential_of_chart hΦ
  have hDiff (z : ℍ) : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    (hΦ z).differentiableAt (by norm_num)
  have hC (v : ℂ) : Continuous (fun z : ℍ => poincareDifferential Φ z v) :=
    hΦd.clm_apply continuous_const
  have hDx (p : ℍ) := (poincare_radialHalfPlane_differential n hDerφ p).1
  have hDy (p : ℍ) := (poincare_radialHalfPlane_differential n hDerφ p).2
  have hEnergyCont : Continuous (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ) := by
    change Continuous (fun z => poincareEnergy z
      (poincareDifferential (poincareRadialHalfPlane n φ) z) (poincareDifferential Φ z))
    simp only [poincareEnergy, hDx, hDy]
    have h1 := (continuous_poincareRadialMode n hφ).comp (continuous_re.prodMk continuous_im)
    have h2 := (continuous_poincareRadialMode n hdφ).comp (continuous_re.prodMk continuous_im)
    exact (Complex.continuous_ofReal.comp (continuous_im.pow 2)).mul
      (((h1.const_mul _).mul (Complex.continuous_conj.comp (hC 1))).add
        ((h2.const_mul _).mul (Complex.continuous_conj.comp (hC Complex.I))))
  have hOpCont : Continuous (poincareRadialOperator φ ddφ) := by
    unfold poincareRadialOperator
    fun_prop
  have hIntEnergy : IntegrableOn (poincareEnergyDensity (poincareRadialHalfPlane n φ) Φ)
      translationStrip volume := by
    apply integrableOn_translationStrip_of_compact_height hEnergyCont ha
    intro z hz
    obtain ⟨h1,h2,_⟩ := hSupport z.im (fun h => hz ⟨h.1.le,h.2.le⟩)
    simp only [poincareEnergyDensity, poincareEnergy, hDx, hDy, poincareRadialMode, h1, h2,
      zero_mul, zero_div, mul_zero, add_zero]
  have hIntOp : IntegrableOn
      (fun z => poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z))
      translationStrip volume := by
    have hop := (continuous_poincareRadialMode n hOpCont).comp (continuous_re.prodMk continuous_im)
    apply integrableOn_translationStrip_of_compact_height
      (hop.mul (Complex.continuous_conj.comp hΦc)) ha
    intro z hz
    obtain ⟨h1,_,h2⟩ := hSupport z.im (fun h => hz ⟨h.1.le,h.2.le⟩)
    change poincareRadialHalfPlane n (poincareRadialOperator φ ddφ) z * conj (Φ z) = 0
    simp only [poincareRadialHalfPlane, poincareRadialMode, poincareRadialOperator, h1, h2,
      mul_zero, add_zero, zero_mul, zero_div]
  refine gamma0Poincare_radial_weak_identity q n ha hab hφ hdφ hddφ hDerφ hDerdφ hSupport
    hΦc.measurable hDiff hInv (V := V) (Vx := Vx) (Vy := Vy) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hEnergyCont.measurable hIntEnergy hIntOp
  · exact (Complex.continuous_conj.comp hΦc).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · exact (Complex.continuous_conj.comp (hC 1)).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · exact (Complex.continuous_conj.comp (hC Complex.I)).continuousOn.comp (continuousOn_rectPoint ha)
      (mapsTo_univ _ _)
  · intro y hy x _
    let z := rectPoint (x,y)
    obtain ⟨hx',hy'⟩ := rectPoint_coords (x,y) (ha.trans_le hy.1)
    change z.re = x at hx'
    change z.im = y at hy'
    change HasDerivAt (fun t : ℝ => conj (Φ (UpperHalfPlane.ofComplex ((t:ℂ)+(y:ℂ)*Complex.I))))
      (conj (poincareDifferential Φ z 1)) x
    simpa only [hx', hy', starRingEnd_apply] using
      (poincare_horizontal_chart z (hDiff z)).star
  · intro x _ y hy
    let z := rectPoint (x,y)
    obtain ⟨hx',hy'⟩ := rectPoint_coords (x,y) (ha.trans hy.1)
    change z.re = x at hx'
    change z.im = y at hy'
    change HasDerivAt (fun t : ℝ => conj (Φ (UpperHalfPlane.ofComplex ((x:ℂ)+(t:ℂ)*Complex.I))))
      (conj (poincareDifferential Φ z Complex.I)) y
    simpa only [hx', hy', starRingEnd_apply] using
      (poincare_vertical_chart z (hDiff z)).star
  · intro y hy
    let z := rectPoint (0,y)
    let g := effectiveTranslation q (Multiplicative.ofAdd 1)
    have hact : g • z = T^(1:ℤ) • z := rfl
    have hEq : g • z = rectPoint (1,y) := by
      rw [hact]
      apply UpperHalfPlane.coe_injective
      apply Complex.ext
      · change (T^(1:ℤ) • z).re = (rectPoint (1,y)).re
        rw [ModularGroup.re_T_zpow_smul, (rectPoint_coords (0,y) (ha.trans_le hy.1)).1,
          (rectPoint_coords (1,y) (ha.trans_le hy.1)).1]
        norm_num
      · change (T^(1:ℤ) • z).im = (rectPoint (1,y)).im
        rw [ModularGroup.im_T_zpow_smul, (rectPoint_coords (0,y) (ha.trans_le hy.1)).2,
          (rectPoint_coords (1,y) (ha.trans_le hy.1)).2]
    exact congrArg (fun s => conj (Φ s)) hEq.symm |>.trans (congrArg (starRingEnd ℂ) (hInv g z))
  · intro z
    simp only [V, Vx, Vy, rectPoint_re_im, and_self]
end H1.ShortC2
end
/- H1CShortC2PoincareMobiusGram -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
private theorem coe_smul_integer_matrix (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = ((A 0 0 : ℂ)*z+(A 0 1 : ℂ))/((A 1 0 : ℂ)*z+(A 1 1 : ℂ)) := by
  have hd : (A : GL (Fin 2) ℝ).det = 1 := SpecialLinearGroup.det_mapGL A
  have hpos : 0 < (A : GL (Fin 2) ℝ).det.val := by rw [hd]; norm_num
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos hpos]
  rfl
theorem coe_smul_matrix_as_inverse (A : SL(2, ℤ)) (z : ℍ) (hc : A 1 0 ≠ 0) :
    ((A • z : ℍ) : ℂ) = (A 0 0 : ℂ)/(A 1 0 : ℂ) -
      ((A 1 0 : ℂ)⁻¹) * (denom A z)⁻¹ := by
  have hc' : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hd : denom A z ≠ 0 :=
    mt Complex.normSq_eq_zero.2 (normSq_denom_pos A z.im_ne_zero).ne'
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have he : (A 0 0 : ℂ)*(A 1 1 : ℂ) - (A 0 1 : ℂ)*(A 1 0 : ℂ) = 1 := by
    exact_mod_cast hdet
  rw [coe_smul_integer_matrix A z, ← ModularGroup.denom_apply]
  field_simp [hc', hd]
  rw [ModularGroup.denom_apply]
  linear_combination -he
theorem moebius_gram_coordinates (A : SL(2, ℤ)) (z : ℍ) (hc : A 1 0 ≠ 0) :
    let c := (A 1 0 : ℝ)
    let ξ := c*z.re + (A 1 1 : ℝ)
    let D := ξ^2+(c*z.im)^2
    (A • z).re = (A 0 0 : ℝ)/c - ξ/(c*D) ∧ (A • z).im = z.im/D := by
  have hD : Complex.normSq (denom A z) =
      ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))^2 + ((A 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    <;> ring
  dsimp only
  refine ⟨?_,by rw [ModularGroup.im_smul_eq_div_normSq,hD]⟩
  rw [← UpperHalfPlane.coe_re, coe_smul_matrix_as_inverse A z hc]
  have hR : (denom A z).re = (A 1 0 : ℝ)*z.re+(A 1 1 : ℝ) := by
    rw [ModularGroup.denom_apply]
    simp [Complex.add_re, Complex.mul_re]
  have htop : ((((A 0 0 : ℝ)/(A 1 0 : ℝ)) : ℝ) : ℂ) = (A 0 0 : ℂ)/(A 1 0 : ℂ) := by norm_cast
  have hinv : (((A 1 0 : ℝ)⁻¹ : ℝ) : ℂ) = (A 1 0 : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_intCast]
  rw [← htop, ← hinv, Complex.sub_re, Complex.mul_re, Complex.inv_re (denom A z), hR, hD]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,_root_.mul_inv_rev]
  ring
private theorem poincarePhase_add_argument (n : ℤ) (x y : ℝ) :
    poincarePhase n (x+y) = poincarePhase n x * poincarePhase n y := by
  simp only [poincarePhase,Complex.ofReal_add,mul_add,Complex.exp_add]
private theorem poincarePhase_pair_argument (n : ℤ) (x y : ℝ) :
    poincarePhase n x * conj (poincarePhase n y) = poincarePhase n (x-y) := by
  unfold poincarePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Complex.ofReal_sub]
  ring
theorem same_cusp_single_frequency_phase (A : SL(2, ℤ)) (z : ℍ) (hc : A 1 0 ≠ 0) (n : ℤ) :
    let c := (A 1 0 : ℝ)
    let ξ := c*z.re + (A 1 1 : ℝ)
    let D := ξ^2 + (c*z.im)^2
    poincarePhase n z.re * conj (poincarePhase n (A • z).re) =
      poincarePhase n ((ξ+ξ/D)/c) * poincarePhase n (-((A 0 0 : ℝ)+(A 1 1 : ℝ))/c) := by
  dsimp only
  rw [poincarePhase_pair_argument, ← poincarePhase_add_argument, (moebius_gram_coordinates A z hc).1]
  congr 1
  have hc' : (A 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hD : ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))^2 + ((A 1 0 : ℝ)*z.im)^2 ≠ 0 := by
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hc' z.im_ne_zero))).ne'
  field_simp [hc',hD] <;> ring
theorem same_cusp_gram_layer_support (A : SL(2, ℤ)) (z : ℍ) {lo hi : ℝ}
    (hlo : 0 < lo) {ψ Φ : ℍ → ℂ}
    (hψ : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi)
    (hΦ : ∀ w, Φ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi)
    (hpair : ψ z * conj (Φ (A • z)) ≠ 0) :
    |(A 1 0 : ℝ)| ≤ Real.sqrt (hi/lo)/lo ∧
      |(A 1 0 : ℝ)*z.re+(A 1 1 : ℝ)| ≤ Real.sqrt (hi/lo) := by
  have hψz : ψ z ≠ 0 := fun h => hpair (by simp [h])
  have hΦz : Φ (A • z) ≠ 0 := fun h => hpair (by rw [h, map_zero, mul_zero])
  exact bottom_row_height_bounds A z hlo (hψ _ hψz).1 (hψ _ hψz).2 (hΦ _ hΦz).1
end H1.ShortC2
end
/- H1S1SameCuspFiniteGram -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable section
def sameCuspModuli (q C : ℕ) : Finset (SameCuspModulus q) := by
  classical
  let s := (Finset.Icc 1 C).filter (fun c => q ∣ c)
  let e (c : s) : SameCuspModulus q :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact s.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun t : SameCuspModulus q => t.val) h)⟩
@[simp]
theorem mem_sameCuspModuli {q C : ℕ} (c : SameCuspModulus q) :
    c ∈ sameCuspModuli q C ↔ c.val ≤ C := by
  classical
  unfold sameCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg (fun t : SameCuspModulus q => t.val) he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => q ∣ c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
def sameCuspTranslates (R : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈R+2⌉) ⌈R+2⌉
theorem mem_sameCuspTranslates_of_displacement {q : ℕ} (p : SameCuspOrbit q)
    {x R : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hR : |(p.1.val:ℝ)*x+(sameCuspOrbitMatrix p 1 1:ℝ)| ≤ R) :
    p.2.2 ∈ sameCuspTranslates R := by
  have hc : (1:ℝ) ≤ (p.1.val:ℝ) := by exact_mod_cast p.1.property.1
  have hc₀ : 0 < (p.1.val:ℝ) := zero_lt_one.trans_le hc
  let a := (p.1.val:ℝ)*x + ((p.2.1 : ZMod p.1.val).val:ℝ)
  have ha₀ : 0 ≤ a := by dsimp only [a]; exact add_nonneg (mul_nonneg hc₀.le hx.1) (Nat.cast_nonneg _)
  have ha : a ≤ 2*(p.1.val:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hx.2 hc₀.le
    have hd : (((p.2.1 : ZMod p.1.val).val : ℕ):ℝ) ≤ (p.1.val:ℝ) := by
      exact_mod_cast (ZMod.val_lt (p.2.1 : ZMod p.1.val)).le
    dsimp only [a]
    linarith
  rw [(sameCuspOrbitMatrix_entries p).2.2] at hR
  push_cast at hR
  have h : |a+(p.1.val:ℝ)*(p.2.2:ℝ)| ≤ R := by simpa only [a,add_assoc] using hR
  have hR₀ := (abs_nonneg _).trans h
  have hk : |(p.2.2:ℝ)| ≤ R+2 := by
    apply (mul_le_mul_iff_right₀ hc₀).mp
    calc
      _ = |(a+(p.1.val:ℝ)*(p.2.2:ℝ))-a| := by
        rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hc₀.le,mul_comm]
      _ ≤ |a+(p.1.val:ℝ)*(p.2.2:ℝ)|+|a| := abs_sub _ _
      _ ≤ R+2*(p.1.val:ℝ) := add_le_add h (by rwa [abs_of_nonneg ha₀])
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc hR₀]
  have hk' : |(p.2.2:ℝ)| ≤ (⌈R+2⌉:ℤ) := hk.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at hk'
  exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hk' : |p.2.2| ≤ ⌈R+2⌉))
private def gramOrbitBox (q C : ℕ) (R : ℝ) : Finset (SameCuspOrbit q) :=
  (sameCuspModuli q C).sigma (fun _ => Finset.univ.product (sameCuspTranslates R))
private theorem gramOrbitBox_mem {q C : ℕ} {R : ℝ} (p : SameCuspOrbit q) :
    p ∈ gramOrbitBox q C R ↔ p.1.val ≤ C ∧ p.2.2 ∈ sameCuspTranslates R := by
  classical
  cases p
  simp [gramOrbitBox, Finset.mem_sigma, Finset.mem_product]
theorem sameCusp_finite_gram {q : ℕ} {ψ : ℍ → ℂ} {lo hi : ℝ} (hlo : 0 < lo)
    (hψ : Continuous ψ) (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hΦ : Measurable (gamma0PoincareSeries q ψ))
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc lo hi) :
    let R := Real.sqrt (hi/lo)
    let C := ⌊R/lo⌋₊
    (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q ψ z *
        conj (gamma0PoincareSeries q ψ z)) =
      (∫ z in translationStrip, ψ z * conj (ψ z)) +
        ∑ c ∈ sameCuspModuli q C, ∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates R,
          ∫ z in translationStrip, ψ z * conj (ψ (sameCuspOrbitMatrix ⟨c,v,k⟩ • z)) := by
  classical
  dsimp only
  let R := Real.sqrt (hi/lo)
  let C := ⌊R/lo⌋₊
  let box := gramOrbitBox q C R
  let F (p : SameCuspOrbit q) (z : ℍ) := ψ z * conj (ψ (sameCuspOrbitMatrix p • z))
  let G (z : ℍ) := ψ z * conj (ψ z)
  let H (z : ℍ) := ψ z * conj (gamma0PoincareSeries q ψ z)
  have hzero (p : SameCuspOrbit q) (hp : p ∉ box) {z : ℍ} (hz : z ∈ translationStrip) : F p z = 0 := by
    by_contra hne
    have hbox := same_cusp_gram_layer_support (sameCuspOrbitMatrix p) z hlo hs hs hne
    rw [(sameCuspOrbitMatrix_entries p).2.1] at hbox
    push_cast at hbox
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hbox
    exact hp ((gramOrbitBox_mem p).2 ⟨Nat.le_floor hbox.1,
      mem_sameCuspTranslates_of_displacement p ⟨hz.1,hz.2.le⟩ hbox.2⟩)
  have hexpand {z : ℍ} (hz : z ∈ translationStrip) : H z = G z + ∑ p ∈ box, F p z := by
    by_cases hψz : ψ z = 0
    · simp [H,G,F,hψz]
    have hvanish (p : Unit ⊕ SameCuspOrbit q) (hp : p ∉ ({()} : Finset Unit).disjSum box) :
        ψ (sameCuspMatrix p • z) = 0 := by
      rcases p with _ | p
      · exact (hp (by simp)).elim
      · have h := hzero p (by simpa using hp) hz
        apply (starRingEnd ℂ).injective
        rw [map_zero]
        exact (mul_eq_zero.mp h).resolve_left hψz
    simp only [H, sameCusp_series_reindex hInv z, tsum_eq_sum hvanish, Finset.sum_disjSum,
      Finset.sum_singleton, map_add, map_sum, mul_add, Finset.mul_sum]
    change ψ z * conj (ψ ((1 : SL(2, ℤ)) • z)) + (∑ p ∈ box, F p z) = _
    rw [one_smul]
  have hOutside (z : ℍ) (hz : z.im ∉ Icc lo hi) : ψ z = 0 :=
    not_ne_iff.mp (mt (hs z) hz)
  have hF (p : SameCuspOrbit q) : IntegrableOn (F p) translationStrip := by
    have hA : Continuous (fun z : ℍ => sameCuspOrbitMatrix p • z) := by
      rw [show (fun z : ℍ => sameCuspOrbitMatrix p • z) =
        (fun z : ℍ => (sameCuspOrbitMatrix p : GL (Fin 2) ℝ) • z) by rfl]
      exact continuous_const_smul _
    exact integrableOn_translationStrip_of_compact_height
      (hψ.mul (Complex.continuous_conj.comp (hψ.comp hA)))
      hlo (b := hi) (fun z hz => by simp [F,hOutside z hz])
  have hG : IntegrableOn G translationStrip :=
    integrableOn_translationStrip_of_compact_height (hψ.mul (Complex.continuous_conj.comp hψ))
      hlo (b := hi) (fun z hz => by simp [G,hOutside z hz])
  have hH : IntegrableOn H translationStrip :=
    (hG.add (integrable_finsetSum box (fun p _ => hF p))).congr_fun
      (fun z hz => (hexpand hz).symm) measurable_translationStrip
  rw [gamma0Poincare_one_sided_inner q ψ _ hψ.measurable hΦ hInv
    (gamma0PoincareSeries_invariant q ψ hInv) hH]
  change (∫ z in translationStrip, H z) = _
  calc
    _ = ∫ z in translationStrip, G z + ∑ p ∈ box, F p z :=
      setIntegral_congr_fun measurable_translationStrip (fun _ => hexpand)
    _ = (∫ z in translationStrip, G z) + ∑ p ∈ box, ∫ z in translationStrip, F p z := by
      rw [integral_add hG (integrable_finsetSum box (fun p _ => hF p)),
        integral_finsetSum _ (fun p _ => hF p)]
    _ = _ := by
      simp only [box, gramOrbitBox, Finset.sum_sigma, F, G, R, C]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact Finset.sum_product Finset.univ _ (fun s =>
        ∫ z in translationStrip, ψ z * conj (ψ (sameCuspOrbitMatrix ⟨c,s⟩ • z)))
end
end H1.ShortC2
end
/- H1ABackGramSingle -/
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace H1Head.BFI
def gramSingleHeight (n c u ξ : ℝ) : ℝ :=
  u / (ξ ^ 2 + (c * u / n) ^ 2)
def gramSingleIntegrand (n c Y ε : ℝ) (w : ℝ → ℝ) (u ξ : ℝ) : ℂ :=
  ((1 / (Y * u ^ 2) * (w (Y * u) * w (Y * gramSingleHeight n c u ξ)) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (ξ / c * (ε * n +
      ε * n / (ξ ^ 2 + (c * u / n) ^ 2))) : ℝ) : ℂ) * Complex.I)
def gramSingleKernel (n c Y ε : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ∫ ξ : ℝ, gramSingleIntegrand n c Y ε w u ξ
private theorem gramSingleHeight_mul_le {n c Y a u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u)
    (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    a * (ξ ^ 2 + (c * u / n) ^ 2) ≤ Y * u := by
  let D := ξ ^ 2 + (c * u / n) ^ 2
  have hcu : 0 < c * u / n := div_pos (mul_pos hc hu) hn
  have hD : 0 < D := by
    dsimp [D]
    positivity
  apply (le_div_iff₀ hD).1
  rw [mul_div_assoc]
  exact hv
theorem gramSingleHeight_radius {n c Y a b u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (ha : 0 < a)
    (hub : Y * u ≤ b) (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    ξ ∈ Set.Icc (-Real.sqrt (b / a)) (Real.sqrt (b / a)) := by
  have hsq : ξ ^ 2 ≤ b / a := by
    apply (le_div_iff₀ ha).2
    calc
      ξ ^ 2 * a ≤ (ξ ^ 2 + (c * u / n) ^ 2) * a :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ha.le
      _ = a * (ξ ^ 2 + (c * u / n) ^ 2) := mul_comm _ _
      _ ≤ Y * u := gramSingleHeight_mul_le hn hc hu hv
      _ ≤ b := hub
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at h
  exact abs_le.mp h
theorem norm_gramSingleKernel_le {n c Y a b ε M : ℝ} (w : ℝ → ℝ)
    (hn : 0 < n) (hc : 0 < c) (hY : 0 < Y) (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) (hw : ∀ z, |w z| ≤ M)
    (hsupp : ∀ z, z ∉ Set.Icc a b → w z = 0) :
    ‖gramSingleKernel n c Y ε w‖ ≤ M ^ 2 * (2 * (b - a) * Real.sqrt (b / a) / a ^ 2) := by
  let R := Real.sqrt (b / a)
  let s := Set.Icc (a / Y) (b / Y)
  let t := Set.Icc (-R) R
  let f := gramSingleIntegrand n c Y ε w
  let F : ℝ → ℂ := fun u => ∫ ξ : ℝ, f u ξ
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have haY : 0 < a / Y := div_pos ha hY
  have hmem (u : ℝ) : u ∈ s ↔ Y * u ∈ Set.Icc a b := by
    change a / Y ≤ u ∧ u ≤ b / Y ↔ a ≤ Y * u ∧ Y * u ≤ b
    rw [div_le_iff₀ hY, le_div_iff₀ hY, mul_comm Y u]
  have hzero (u : ℝ) (hu : u ∉ s) : F u = 0 := by
    have hw0 : w (Y * u) = 0 := hsupp _ (fun hu' => hu ((hmem u).2 hu'))
    simp [F, f, gramSingleIntegrand, hw0]
  have houter : gramSingleKernel n c Y ε w = ∫ u in s, F u := by
    change (∫ u in Set.Ioi (0 : ℝ), F u) = ∫ u in s, F u
    calc
      _ = ∫ u : ℝ, F u := setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu =>
        hzero u (fun hs => hu (haY.trans_le hs.1)))
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hpoint (u : ℝ) (hu : u ∈ s) (ξ : ℝ) :
      ‖f u ξ‖ ≤ (Y / a ^ 2) * M ^ 2 := by
    have hu0 : 0 < u := haY.trans_le hu.1
    have hcoef : 0 < 1 / (Y * u ^ 2) := by positivity
    have hp : a ^ 2 ≤ (Y * u) ^ 2 :=
      pow_le_pow_left₀ ha.le ((hmem u).1 hu).1 2
    have hs : 1 / (Y * u ^ 2) ≤ Y / a ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hp]
    simp only [f, gramSingleIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hcoef]
    have hwprod : |w (Y * u)| * |w (Y * gramSingleHeight n c u ξ)| ≤ M ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hM
    exact (mul_le_mul_of_nonneg_left hwprod hcoef.le).trans
      (mul_le_mul_of_nonneg_right hs (sq_nonneg M))
  have hinner (u : ℝ) (hu : u ∈ s) : ‖F u‖ ≤ ((Y / a ^ 2) * M ^ 2) * (2 * R) := by
    have hu0 : 0 < u := haY.trans_le hu.1
    have hs := (hmem u).1 hu
    have hξ0 (ξ : ℝ) (hξ : ξ ∉ t) : f u ξ = 0 := by
      have hw0 := hsupp (Y * gramSingleHeight n c u ξ) (fun hv =>
        hξ (gramSingleHeight_radius hn hc hu0 ha hs.2 hv.1))
      simp [f, gramSingleIntegrand, hw0]
    have hrestrict : F u = ∫ ξ in t, f u ξ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hξ0).symm
    rw [hrestrict]
    have hfin : volume t < ∞ := isCompact_Icc.measure_lt_top
    have hbound := norm_setIntegral_le_of_norm_le_const hfin (fun ξ _ => hpoint u hu ξ)
    change _ ≤ _ * (volume (Set.Icc (-R) R)).toReal at hbound
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R - (-R)),
      show R - (-R) = 2 * R by ring] at hbound
    exact hbound
  have hsfin : volume s < ∞ := isCompact_Icc.measure_lt_top
  have hbnd := norm_setIntegral_le_of_norm_le_const hsfin hinner
  have hlen : 0 ≤ b / Y - a / Y := sub_nonneg.mpr (div_le_div_of_nonneg_right hab hY.le)
  change _ ≤ _ * (volume (Set.Icc (a / Y) (b / Y))).toReal at hbnd
  rw [Real.volume_Icc, ENNReal.toReal_ofReal hlen] at hbnd
  rw [houter]
  calc
    _ ≤ ((Y / a ^ 2) * M ^ 2) * (2 * R) * (b / Y - a / Y) := hbnd
    _ = _ := by
      change _ = M ^ 2 * (2 * (b - a) * R / a ^ 2)
      field_simp [ha.ne', hY.ne']
      <;> ring
end H1Head.BFI
end
end
/- H1CSpectralResolvent -/
section
open scoped InnerProductSpace
namespace H1Spectrum
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def energyResolvent (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J ∘L J.adjoint
theorem energyResolvent_injective (J : V →L[ℂ] H) (hJ : DenseRange J) :
    Function.Injective (energyResolvent J) := by
  change Function.Injective ((J : V → H) ∘ (J.adjoint : H → V))
  apply (J.self_comp_adjoint_injective_iff).2
  intro x y hxy
  apply (ext_iff_inner_right ℂ).2
  intro v
  have hclosed : IsClosed { v : H | ⟪x, v⟫_ℂ = ⟪y, v⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply closure_minimal _ hclosed (hJ v)
  rintro _ ⟨w, rfl⟩
  change ⟪x, J w⟫_ℂ = ⟪y, J w⟫_ℂ
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hxy]
theorem energyResolvent_positive_contraction (J : V →L[ℂ] H) (hJ : ‖J‖ ≤ 1) :
    (energyResolvent J).IsPositive ∧ ‖energyResolvent J‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
      J.adjoint.isPositive_adjoint_comp_self
  · have hnorm :
        ‖energyResolvent J‖ = ‖J.adjoint‖ * ‖J.adjoint‖ := by
      simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
        J.adjoint.norm_adjoint_comp_self
    rw [hnorm, LinearIsometryEquiv.norm_map]
    simpa using mul_le_mul hJ hJ (norm_nonneg J) (zero_le_one' ℝ)
theorem energyResolvent_apply_of_weak (J : V →L[ℂ] H)
    {core : Set V} (hcore : Dense core) {f : V} {g : H}
    (hweak : ∀ v ∈ core, ⟪f, v⟫_ℂ = ⟪g, J v⟫_ℂ) :
    energyResolvent J g = J f := by
  have heq : J.adjoint g = f := by
    apply (ext_iff_inner_right ℂ).2
    intro v
    rw [J.adjoint_inner_left]
    have hclosed : IsClosed { w : V | ⟪g, J w⟫_ℂ = ⟪f, w⟫_ℂ } :=
      isClosed_eq (continuous_const.inner J.continuous) (continuous_const.inner continuous_id)
    exact closure_minimal (fun w hw => (hweak w hw).symm) hclosed (hcore v)
  change J (J.adjoint g) = J f
  rw [heq]
end H1Spectrum
end
/- H1CSpectralEnergyGraph -/
section
open scoped InnerProductSpace
open Set Topology
namespace H1Spectrum
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def energyGraphProjection (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    D.topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure :=
  (P.comp D.topologicalClosure.subtypeL).codRestrict
    (D.map P.toLinearMap).topologicalClosure fun x =>
      Submodule.topologicalClosure_map P D ⟨x, x.property, rfl⟩
theorem energyGraphProjection_denseRange (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    DenseRange (energyGraphProjection P D) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : H) ∈ closure (Subtype.val '' range (energyGraphProjection P D))
  have hsubset : (↑(D.map P.toLinearMap) : Set H) ⊆
      Subtype.val '' range (energyGraphProjection P D) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    let u' : D.topologicalClosure := ⟨u, D.le_topologicalClosure hu⟩
    exact ⟨energyGraphProjection P D u', ⟨u', rfl⟩, rfl⟩
  exact (closure_mono hsubset) y.property
theorem norm_energyGraphProjection_le (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    ‖energyGraphProjection P D‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact P.le_opNorm (x : E)
private theorem completeSubmoduleClosure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (D : Submodule ℂ X) :
    CompleteSpace D.topologicalClosure :=
  completeSpace_coe_iff_isComplete.mpr D.isClosed_topologicalClosure.isComplete
variable [CompleteSpace E] [CompleteSpace H]
noncomputable def energyGraphResolvent (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    (D.map P.toLinearMap).topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact energyResolvent (energyGraphProjection P D)
theorem energyGraphResolvent_properties (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (hP : ‖P‖ ≤ 1) :
    Function.Injective (energyGraphResolvent P D) ∧
    (energyGraphResolvent P D).IsPositive ∧ ‖energyGraphResolvent P D‖ ≤ 1 := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact ⟨energyResolvent_injective _ (energyGraphProjection_denseRange P D),
    energyResolvent_positive_contraction _ ((norm_energyGraphProjection_le P D).trans hP)⟩
theorem energyGraphResolvent_apply_of_weak (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (u : D.topologicalClosure) (f : (D.map P.toLinearMap).topologicalClosure)
    (hweak : ∀ x : D, ⟪(u : E), (x : E)⟫_ℂ = ⟪(f : H), P x⟫_ℂ) :
    energyGraphResolvent P D f = energyGraphProjection P D u := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  have hclosed : IsClosed { x : E | ⟪(u : E), x⟫_ℂ = ⟪(f : H), P x⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner P.continuous)
  have hsub : (D : Set E) ⊆ { x : E | ⟪(u : E), x⟫_ℂ = ⟪(f : H), P x⟫_ℂ } :=
    fun x hx => hweak ⟨x, hx⟩
  apply energyResolvent_apply_of_weak (core := univ) _ dense_univ
  intro x _
  exact closure_minimal hsub hclosed x.property
end H1Spectrum
end
/- H1S1PoincareEnergySpace -/
section
open Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
abbrev PoincareL2 (q : ℕ) := Lp ℂ 2 (volume.restrict (gamma0PoincareDomain q))
abbrev PoincareGraph (q : ℕ) :=
  WithLp 2 (PoincareL2 q × WithLp 2 (PoincareL2 q × PoincareL2 q))
def scaledDerivative (Φ : ℍ → ℂ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * poincareDifferential Φ z v
structure PoincareEnergyTest (q : ℕ) where
  toFun : ℍ → ℂ
  smooth : ∀ z : ℍ, ContDiffAt ℝ 1 (toFun ∘ UpperHalfPlane.ofComplex) (z : ℂ)
  invariant : ∀ (g : effectiveGamma0 q) z, toFun (g • z) = toFun z
  value_mem : MemLp toFun 2 (volume.restrict (gamma0PoincareDomain q))
  x_mem : MemLp (scaledDerivative toFun 1) 2 (volume.restrict (gamma0PoincareDomain q))
  y_mem : MemLp (scaledDerivative toFun Complex.I) 2 (volume.restrict (gamma0PoincareDomain q))
def PoincareEnergyTest.vector {q : ℕ} (f : PoincareEnergyTest q) : PoincareGraph q :=
  WithLp.toLp 2 (f.value_mem.toLp f.toFun,
    WithLp.toLp 2 (f.x_mem.toLp (scaledDerivative f.toFun 1),
      f.y_mem.toLp (scaledDerivative f.toFun Complex.I)))
def poincareValueProjection (q : ℕ) : PoincareGraph q →L[ℂ] PoincareL2 q :=
  WithLp.fstL 2 ℂ _ _
def poincareGraphCore (q : ℕ) : Submodule ℂ (PoincareGraph q) :=
  Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q)))
abbrev PoincareSpectralSpace (q : ℕ) :=
  ((poincareGraphCore q).map (poincareValueProjection q).toLinearMap).topologicalClosure
def poincareResolvent (q : ℕ) : PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  H1Spectrum.energyGraphResolvent (poincareValueProjection q) (poincareGraphCore q)
theorem poincareResolvent_properties (q : ℕ) :
    Injective (poincareResolvent q) ∧ (poincareResolvent q).IsPositive ∧ ‖poincareResolvent q‖ ≤ 1 :=
  H1Spectrum.energyGraphResolvent_properties _ _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      change ‖WithLp.fst u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using WithLp.norm_fst_le (PoincareL2 q) u)
def PoincareEnergyTest.coreVector {q : ℕ} (f : PoincareEnergyTest q) :
    (poincareGraphCore q).topologicalClosure :=
  ⟨f.vector, (poincareGraphCore q).le_topologicalClosure (Submodule.subset_span (mem_range_self f))⟩
def PoincareEnergyTest.spectralVector {q : ℕ} (f : PoincareEnergyTest q) : PoincareSpectralSpace q :=
  H1Spectrum.energyGraphProjection _ _ f.coreVector
private theorem lpInner_toLp {μ : Measure ℍ} {f g : ℍ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ z, g z * conj (f z) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
  rw [hz, hw]
  rfl
theorem integrable_lpPair {μ : Measure ℍ} {f g : ℍ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => g z * conj (f z)) μ := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hw
  rw [hz, hw]
  rfl
theorem poincareEnergyTest_inner {q : ℕ} (u v : PoincareEnergyTest q) :
    ⟪v.vector, u.vector⟫_ℂ =
      (∫ z in gamma0PoincareDomain q, u.toFun z * conj (v.toFun z)) +
        (∫ z in gamma0PoincareDomain q, poincareEnergyDensity u.toFun v.toFun z) := by
  rw [PoincareEnergyTest.vector, PoincareEnergyTest.vector,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪v.value_mem.toLp v.toFun, u.value_mem.toLp u.toFun⟫_ℂ +
    (⟪v.x_mem.toLp _, u.x_mem.toLp _⟫_ℂ + ⟪v.y_mem.toLp _, u.y_mem.toLp _⟫_ℂ) = _
  rw [lpInner_toLp, lpInner_toLp, lpInner_toLp,
    ← integral_add (integrable_lpPair v.x_mem u.x_mem) (integrable_lpPair v.y_mem u.y_mem)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow]
    ring
theorem poincareResolvent_apply_of_integral {q : ℕ} (u f : PoincareEnergyTest q)
    (h : ∀ v : PoincareEnergyTest q,
      (∫ z in gamma0PoincareDomain q, u.toFun z * conj (v.toFun z)) +
        (∫ z in gamma0PoincareDomain q, poincareEnergyDensity u.toFun v.toFun z) =
      ∫ z in gamma0PoincareDomain q, f.toFun z * conj (v.toFun z)) :
    poincareResolvent q f.spectralVector = u.spectralVector := by
  have htest (v : PoincareEnergyTest q) :
      ⟪u.vector, v.vector⟫_ℂ = ⟪f.value_mem.toLp f.toFun, poincareValueProjection q v.vector⟫_ℂ := by
    have h' : ⟪v.vector, u.vector⟫_ℂ =
        ⟪poincareValueProjection q v.vector, f.value_mem.toLp f.toFun⟫_ℂ := by
      rw [poincareEnergyTest_inner, h v]
      exact (lpInner_toLp v.value_mem f.value_mem).symm
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h'
  apply H1Spectrum.energyGraphResolvent_apply_of_weak
  intro v
  obtain ⟨v, hv⟩ := v
  change ⟪u.vector, (v : PoincareGraph q)⟫_ℂ =
    ⟪f.value_mem.toLp f.toFun, poincareValueProjection q (v : PoincareGraph q)⟫_ℂ
  change (v : PoincareGraph q) ∈ Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q))) at hv
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨v, rfl⟩ := hv; exact htest v
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, inner_add_right, ha, hb]
  | smul c a _ ha => simp only [map_smul, inner_smul_right, ha]
end
end H1.ShortC2
end
/- H1S1PoincareEnergySeed -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal Topology
namespace H1.ShortC2
noncomputable section
private theorem continuous_scaledDerivative {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (v : ℂ) :
    Continuous (scaledDerivative Φ v) :=
  (Complex.continuous_ofReal.comp continuous_im).mul
    ((continuous_poincareDifferential_of_chart hΦ).clm_apply continuous_const)
private theorem energyDensity_eq_scaledDerivative (Φ Ψ : ℍ → ℂ) (z : ℍ) :
    poincareEnergyDensity Φ Ψ z =
      scaledDerivative Φ 1 z * conj (scaledDerivative Ψ 1 z) +
        scaledDerivative Φ Complex.I z * conj (scaledDerivative Ψ Complex.I z) := by
  simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring
private theorem continuous_energyDensity {Φ Ψ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hΨ : ∀ z : ℍ, ContDiffAt ℝ 1 (Ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareEnergyDensity Φ Ψ) := by
  rw [show poincareEnergyDensity Φ Ψ = _ from funext (energyDensity_eq_scaledDerivative Φ Ψ)]
  exact ((continuous_scaledDerivative hΦ 1).mul
    (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ 1))).add
      ((continuous_scaledDerivative hΦ Complex.I).mul
        (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ Complex.I)))
private theorem differential_zero_of_height_support {ψ : ℍ → ℂ} {a b : ℝ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b) (z : ℍ) (hz : z.im ∉ Icc a b) :
    poincareDifferential ψ z = 0 := by
  unfold poincareDifferential
  have hN : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (UpperHalfPlane.ofComplex w).im ∉ Icc a b := by
    have hc : ContinuousAt (fun w : ℂ => (UpperHalfPlane.ofComplex w).im) (z : ℂ) :=
      continuous_im.continuousAt.comp (UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z, mem_univ z, rfl⟩))
    have hzt : (UpperHalfPlane.ofComplex (z : ℂ)).im ∈ (Icc a b)ᶜ := by
      change (UpperHalfPlane.ofComplex (z : ℂ)).im ∉ Icc a b
      rwa [UpperHalfPlane.ofComplex_apply]
    have hn := hc (isClosed_Icc.isOpen_compl.mem_nhds hzt)
    filter_upwards [hn] with w hw
    exact hw
  have he : (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (z : ℂ)] ψ ∘ UpperHalfPlane.ofComplex :=
    hN.mono fun w hw => (not_ne_iff.mp (mt (hs (UpperHalfPlane.ofComplex w)) hw)).symm
  exact ((hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)).congr_of_eventuallyEq he.symm).fderiv
def energyTestOfSeed {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 < a) {ψ : ℍ → ℂ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b)
    (hψ : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ (g : translationSubgroup q) z, ψ (g • z) = ψ z) : PoincareEnergyTest q := by
  let Φ := gamma0PoincareSeries q ψ
  have hLower (z : ℍ) (hz : ψ z ≠ 0) : a ≤ z.im := (hs z hz).1
  have hΦ := gamma0PoincareSeries_contDiffAt q ha hLower hψ
  have hInvΦ := gamma0PoincareSeries_invariant q ψ hInv
  have hCψ := continuous_of_upperHalfPlane_chart hψ
  have hCΦ : Continuous Φ := continuous_of_upperHalfPlane_chart hΦ
  have hVal : MemLp Φ 2 (volume.restrict (gamma0PoincareDomain q)) := by
    apply (memLp_two_iff_integrable_sq_norm hCΦ.aestronglyMeasurable).2
    refine ⟨(hCΦ.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hStrip : IntegrableOn (fun z => ‖ψ z‖^2) translationStrip volume :=
      integrableOn_translationStrip_of_compact_height
        (hCψ.norm.pow 2) ha fun z hz => by
          have : ψ z = 0 := not_ne_iff.mp (mt (hs z) hz)
          simp [this]
    have hStrip' : (∫⁻ z in translationStrip, poincareDensity (ψ z)) < ⊤ := by
      simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)]
        using hStrip.hasFiniteIntegral
    have hNorm := gamma0Poincare_layer_norm hq ha ψ hCψ.measurable hInv hs
    have hSphere : (∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z)) < ⊤ :=
      hNorm.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hStrip')
    simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)] using hSphere
  have hE := continuous_energyDensity hψ hΦ
  have hEΦ := continuous_energyDensity hΦ hΦ
  have hStripE : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume := by
    refine integrableOn_translationStrip_of_compact_height hE (b := b) ha fun z hz => ?_
    rw [poincareEnergyDensity, differential_zero_of_height_support hs z hz]
    simp [poincareEnergy]
  have hInt : IntegrableOn (poincareEnergyDensity Φ Φ) (gamma0PoincareDomain q) volume :=
    gamma0PoincareEnergy_integrableOn ha hLower
      (fun z => (hψ z).differentiableAt (by norm_num))
      (fun z => (hΦ z).differentiableAt (by norm_num)) hInv hInvΦ hE.measurable hEΦ.measurable hStripE
  have hReal : IntegrableOn (fun z => ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2)
      (gamma0PoincareDomain q) volume := by
    have hEq (z : ℍ) : (poincareEnergyDensity Φ Φ z).re =
        ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2 := by
      rw [energyDensity_eq_scaledDerivative]
      simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hInt.re.congr (Eventually.of_forall hEq)
  refine ⟨Φ, hΦ, hInvΦ, hVal, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ 1).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ 1).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ Complex.I z‖])
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ Complex.I).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ Complex.I).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ 1 z‖])
private theorem contDiff_ofReal_one : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := by
    funext t
    simp [A, Complex.real_smul]
  rw [← hA]
  exact A.contDiff
theorem contDiffAt_radialHalfPlane (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (z : ℍ) :
    ContDiffAt ℝ 1 (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hre : ContDiff ℝ 1 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hPhase : ContDiff ℝ 1 (fun w : ℂ => poincarePhase n w.re) := by
    change ContDiff ℝ 1 (fun w : ℂ => Complex.exp (poincareAngular n*(w.re : ℂ)))
    have harg : ContDiff ℝ 1 (fun w : ℂ => poincareAngular n*(w.re : ℂ)) :=
      contDiff_const.mul (contDiff_ofReal_one.comp hre)
    have hExp : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    exact (hExp.restrict_scalars ℝ).comp harg
  have hRad : ContDiff ℝ 1 (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) :=
    hφ.comp (contDiff_const.mul him)
  have hF : ContDiff ℝ 1 F := by
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hRad.mul hPhase).mul contDiff_const
  apply hF.contDiffAt.congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
def radialEnergyTest {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ y ∉ Icc a b, φ ((n.natAbs : ℝ)*y) = 0) :
    PoincareEnergyTest q :=
  energyTestOfSeed hq (b := b) ha (fun z hz => by
    by_contra hz'
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hs z.im hz', zero_mul, zero_div]))
    (contDiffAt_radialHalfPlane n hφ) (radialHalfPlane_translation q n φ)
theorem radialEnergyTest_resolvent {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hdφ : Continuous dφ) (hddφ : Continuous ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0)
    (f : PoincareEnergyTest q)
    (hf : ∀ z : ℍ, f.toFun z = gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z +
      gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z) :
    let support := fun (y : ℝ) (hy : y ∉ Icc a b) => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1
    poincareResolvent q f.spectralVector = (radialEnergyTest hq n ha hφ support).spectralVector := by
  dsimp only
  apply poincareResolvent_apply_of_integral
  intro v
  have he := gamma0Poincare_radial_weak_of_smooth q n ha hab hφ.continuous hdφ hddφ
    hDerφ hDerdφ hSupport v.smooth v.invariant
  change (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z * conj (v.toFun z)) +
    (∫ z in gamma0PoincareDomain q, poincareEnergyDensity
      (gamma0PoincareSeries q (poincareRadialHalfPlane n φ)) v.toFun z) = _
  rw [he]
  have hsplit : ∀ z : ℍ,
      gamma0PoincareSeries q (poincareRadialHalfPlane n (poincareRadialOperator φ ddφ)) z * conj (v.toFun z) =
        f.toFun z * conj (v.toFun z) - gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z * conj (v.toFun z) := by
    intro z
    rw [hf z]
    ring
  simp_rw [hsplit]
  have hint : IntegrableOn (fun z => gamma0PoincareSeries q (poincareRadialHalfPlane n φ) z *
      conj (v.toFun z)) (gamma0PoincareDomain q) volume :=
    integrable_lpPair v.value_mem (radialEnergyTest hq n ha hφ
      (fun y hy => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1)).value_mem
  rw [integral_sub (integrable_lpPair v.value_mem f.value_mem) hint]
  ring
private theorem poincare_sum_add_on_height {q : ℕ} {a : ℝ} (ha : 0 < a)
    (ψ Ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → a ≤ z.im) (hΨ : ∀ z, Ψ z ≠ 0 → a ≤ z.im)
    (z : ℍ) :
    gamma0PoincareSeries q (ψ + Ψ) z = gamma0PoincareSeries q ψ z + gamma0PoincareSeries q Ψ z := by
  have hs (f : ℍ → ℂ) (hf : ∀ z, f z ≠ 0 → a ≤ z.im) :
      Summable (fun i => f (poincareCosetRep (translationSubgroup q) i • z)) := by
    obtain ⟨s, hh⟩ := gamma0Poincare_eventually_zero_outside q ha f hf z
    exact summable_of_ne_finset_zero (s := s) (fun i hi => hh.self_of_nhds i hi)
  exact (hs ψ hψ).tsum_add (hs Ψ hΨ)
theorem radialEnergyTest_exact_resolvent {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ dφ ddφ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hdφ : Continuous dφ) (hddφ : ContDiff ℝ 1 ddφ)
    (hDerφ : ∀ u, HasDerivAt φ (dφ u) u) (hDerdφ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hSupport : ∀ y ∉ Ioo a b, φ ((n.natAbs : ℝ)*y) = 0 ∧ dφ ((n.natAbs : ℝ)*y) = 0 ∧
        ddφ ((n.natAbs : ℝ)*y) = 0) :
    ∃ u f : PoincareEnergyTest q,
      u.toFun = gamma0PoincareSeries q (poincareRadialHalfPlane n φ) ∧
      f.toFun = gamma0PoincareSeries q (poincareRadialHalfPlane n (φ + poincareRadialOperator φ ddφ)) ∧
      poincareResolvent q f.spectralVector = u.spectralVector := by
  let Lφ := poincareRadialOperator φ ddφ
  have hC : ContDiff ℝ 1 (φ + Lφ) := by
    apply hφ.add
    unfold Lφ poincareRadialOperator
    have hp : ContDiff ℝ 1 (fun u : ℝ => (2*(Real.pi:ℂ))*(u:ℂ)) :=
      contDiff_const.mul contDiff_ofReal_one
    simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      ((contDiff_ofReal_one.pow 2).neg.mul hddφ).add ((hp.pow 2).mul hφ)
  have hs (y : ℝ) (hy : y ∉ Ioo a b) : Lφ ((n.natAbs : ℝ)*y) = 0 := by
    simp only [Lφ, poincareRadialOperator, (hSupport y hy).1, (hSupport y hy).2.2, mul_zero, add_zero]
  let support := fun (y : ℝ) (hy : y ∉ Icc a b) => (hSupport y (fun h => hy ⟨h.1.le,h.2.le⟩)).1
  have hsPlus (y : ℝ) (hy : y ∉ Icc a b) : (φ + Lφ) ((n.natAbs : ℝ)*y) = 0 := by
    rw [Pi.add_apply, support y hy, hs y (fun h => hy ⟨h.1.le,h.2.le⟩), add_zero]
  let u := radialEnergyTest hq n ha hφ support
  let f := radialEnergyTest hq n ha hC hsPlus
  refine ⟨u, f, rfl, rfl, ?_⟩
  apply radialEnergyTest_resolvent hq n ha hab hφ hdφ hddφ.continuous hDerφ hDerdφ hSupport f
  intro z
  change gamma0PoincareSeries q (poincareRadialHalfPlane n (φ+Lφ)) z = _
  have heq : poincareRadialHalfPlane n (φ+Lφ) = poincareRadialHalfPlane n φ + poincareRadialHalfPlane n Lφ := by
    funext w
    simp only [poincareRadialHalfPlane, poincareRadialMode, Pi.add_apply, add_mul, add_div]
  rw [heq]
  apply poincare_sum_add_on_height ha
  · intro z hz
    by_contra hlo
    have hzero := (hSupport z.im (fun h => hlo h.1.le)).1
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
  · intro z hz
    by_contra hlo
    have hzero := hs z.im (fun h => hlo h.1.le)
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
end
end H1.ShortC2
end
/- H1S1PoincareLowerHeight -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
private theorem height_product_le_of_positive_row (A : SL(2, ℤ)) (z : ℍ)
    (hc : 0 < A 1 0) : z.im * (A • z).im ≤ 1 := by
  have hc' : (1 : ℝ) ≤ (A 1 0 : ℝ) := by exact_mod_cast (show 1 ≤ A 1 0 by omega)
  have he : Complex.normSq (denom A z) =
      ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))^2 + ((A 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  have hD : z.im^2 ≤ Complex.normSq (denom A z) := by
    rw [he]
    have h := pow_le_pow_left₀ z.im_pos.le (le_mul_of_one_le_left z.im_pos.le hc') 2
    linarith [sq_nonneg ((A 1 0 : ℝ)*z.re+(A 1 1 : ℝ))]
  rw [ModularGroup.im_smul_eq_div_normSq, ← mul_div_assoc]
  apply (div_le_iff₀ (normSq_denom_pos A z.im_ne_zero)).2
  simpa only [pow_two, one_mul] using hD
theorem gamma0Poincare_finite_overlap_of_lower_height {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → a ≤ z.im) (z : ℍ) :
    let B := max 1 a⁻¹
    ∃ s : Finset (Gamma0CuspIndex q),
      s.card ≤ (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1) ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let B := max (1:ℝ) a⁻¹
  change ∃ s : Finset (Gamma0CuspIndex q),
    s.card ≤ (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1) ∧
    ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let i₀ : Visible := Classical.choice hne
    let z₀ : ℍ := r i₀.val • z
    have hlo : a ≤ z₀.im := hψ _ i₀.property
    let g (i : Visible) := r i.val * (r i₀.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    have hB : 1 ≤ B := le_max_left _ _
    have hB' : 0 ≤ B := zero_le_one.trans hB
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/a ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      rcases hpos i with hc | ⟨hc, hd⟩
      · have hdiv : (q : ℤ) ∣ A i 1 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
        have hg : a ≤ (A i • z₀).im := by rw [hzA]; exact hψ _ i.property
        have hzrec : z₀.im ≤ a⁻¹ := by
          rw [← one_div, le_div_iff₀ ha]
          exact (mul_le_mul_of_nonneg_left hg z₀.im_pos.le).trans
            (height_product_le_of_positive_row (A i) z₀ hc)
        have hhi : z₀.im ≤ a*B^2 := calc
          _ ≤ a⁻¹ := hzrec
          _ = a*(a⁻¹)^2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (le_max_right 1 a⁻¹) 2) ha.le
        have hgeo := bottom_row_height_bounds (A i) z₀ ha hlo hhi hg
        rw [show a*B^2/a = B^2 by field_simp, Real.sqrt_sq hB',
          abs_of_nonneg (by exact_mod_cast hc.le : 0 ≤ (A i 1 0 : ℝ))] at hgeo
        exact ⟨hc.le, hdiv, hgeo.1, hgeo.2⟩
      · change 0 ≤ A i 1 0 ∧ (q : ℤ) ∣ A i 1 0 ∧
          (A i 1 0 : ℝ) ≤ B/a ∧ |(A i 1 0 : ℝ)*z₀.re+(A i 1 1 : ℝ)| ≤ B
        rw [hc, hd]
        simpa only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, abs_one] using
          And.intro (le_refl (0:ℤ)) (And.intro (dvd_zero (q:ℤ)) (And.intro (div_nonneg hB' ha.le) hB))
    let row (i : Visible) : poincareBottomBox q B a z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B a z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B a z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r i₀.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r i₀.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) ha z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    let inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨s, ?_, fun i hi => ?_⟩
    · change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa using Fintype.card_le_of_injective e he
    · by_contra hψi
      exact hi (Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩)
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
theorem gamma0Poincare_norm_of_lower_height {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ) (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hHeight : ∀ z, ψ z ≠ 0 → a ≤ z.im) :
    let B := max 1 a⁻¹
    let M : ℕ := (⌊B/(a*q)⌋₊+1)*(⌈2*B⌉₊+1)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (M : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap_of_lower_height hq ha ψ hHeight)
end H1.ShortC2
end
/- H1CShortC2PoincareDilation -/
section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace H1.ShortC2
theorem hyperbolicDensityY_of_pos {y : ℝ} (hy : 0 < y) :
    hyperbolicDensityY y = ENNReal.ofReal (1/y^2) := by
  rw [hyperbolicDensityY, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [Real.norm_eq_abs, abs_of_pos hy, one_div, inv_pow]
private theorem hyperbolicDensityY_dilate {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ENNReal.ofReal a * hyperbolicDensityY (a*y) =
      ENNReal.ofReal (1/a) * hyperbolicDensityY y := by
  rw [hyperbolicDensityY_of_pos (mul_pos ha hy), hyperbolicDensityY_of_pos hy,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/a)]
  congr 1
  field_simp
theorem lintegral_hyperbolicDensityY_dilate {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi 0, hyperbolicDensityY u * F u) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (1/a) * (hyperbolicDensityY y * F (a*y)) := by
  let f : ℝ → ℝ := fun y => a*y
  have hset : f '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mul_pos ha hy
    · intro hu
      exact ⟨u/a, div_pos hu ha, by simp [f, mul_div_cancel₀, ha.ne']⟩
  have hderiv (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f a (Ioi 0) y := by
    exact (show HasDerivAt f a y by simpa [f] using (hasDerivAt_id y).const_mul a)
      |>.hasDerivWithinAt
  have hInj : InjOn f (Ioi 0) := fun y _ z _ h => mul_left_cancel₀ ha.ne' h
  conv_lhs => rw [← hset, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hInj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ENNReal.ofReal |a| * (hyperbolicDensityY (a*y) * F (a*y)) = _
  rw [abs_of_pos ha, ← mul_assoc, hyperbolicDensityY_dilate ha hy, mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareSeed -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal
namespace H1.ShortC2
noncomputable def poincareAmplitude (c : ℤ → ℂ) (φ : ℝ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  c n * φ ((n.natAbs : ℝ)*y) / (Real.sqrt (n.natAbs : ℝ) : ℂ)
noncomputable def poincareRadialSeed (s : Finset ℤ) (c : ℤ → ℂ) (φ : ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, poincareAmplitude c φ n p.2 * poincarePhase n p.1
theorem continuous_poincareAmplitude (c : ℤ → ℂ) {φ : ℝ → ℂ} (hφ : Continuous φ) (n : ℤ) :
    Continuous (poincareAmplitude c φ n) := by
  unfold poincareAmplitude
  exact (continuous_const.mul (hφ.comp (continuous_const.mul continuous_id))).div_const _
theorem continuous_poincareRadialSeed (s : Finset ℤ) (c : ℤ → ℂ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) : Continuous (poincareRadialSeed s c φ) := by
  unfold poincareRadialSeed
  exact continuous_finsetSum _ fun n _ =>
    ((continuous_poincareAmplitude c hφ n).comp continuous_snd).mul
      ((continuous_poincarePhase n).comp continuous_fst)
private theorem lintegral_poincareRadialSeed_horizontal (s : Finset ℤ) (c : ℤ → ℂ)
    (φ : ℝ → ℂ) (y : ℝ) :
    (∫⁻ x in Ico (0:ℝ) 1, poincareDensity (poincareRadialSeed s c φ (x,y))) =
      ∑ n ∈ s, poincareDensity (poincareAmplitude c φ n y) := by
  let d : ℤ → ℂ := fun n => poincareAmplitude c φ n y
  have hcont : Continuous (fun x : ℝ => ‖∑ n ∈ s, d n * poincarePhase n x‖^2) :=
    (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_poincarePhase n)).norm.pow _
  have hInt : IntegrableOn (fun x : ℝ => ‖∑ n ∈ s, d n * poincarePhase n x‖^2)
      (Ioc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).1
      (hcont.intervalIntegrable _ _)
  change (∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖∑ n ∈ s, d n*poincarePhase n x‖^2)) = _
  rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_norm_sq_poincarePhase_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  rfl
private theorem poincareDensity_amplitude {n : ℤ} (hn : n ≠ 0)
    (c : ℤ → ℂ) (φ : ℝ → ℂ) (y : ℝ) :
    poincareDensity (poincareAmplitude c φ n y) =
      poincareDensity (c n) *
        (ENNReal.ofReal (1/(n.natAbs : ℝ))*poincareDensity (φ ((n.natAbs : ℝ)*y))) := by
  have ha : (0:ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 hn
  have hs := Real.sq_sqrt ha.le
  unfold poincareDensity poincareAmplitude
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hs,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(n.natAbs : ℝ)),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring
theorem lintegral_poincareRadialSeed_strip (s : Finset ℤ) (c : ℤ → ℂ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hs : ∀ n ∈ s, n ≠ 0) :
    (∫⁻ z in translationStrip, poincareDensity (poincareRadialSeed s c φ (z.re,z.im))) =
      (∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => poincareDensity (poincareRadialSeed s c φ p)) :=
    measurable_poincareDensity.comp (continuous_poincareRadialSeed s c hφ).measurable
  rw [lintegral_translationStrip_coords _ hmeas]
  have mh : Measurable hyperbolicDensityY := by unfold hyperbolicDensityY; fun_prop
  have hHor (y : ℝ) :
      (∫⁻ x in Ico (0:ℝ) 1, hyperbolicDensityY y * poincareDensity (poincareRadialSeed s c φ (x,y))) =
        ∑ n ∈ s, hyperbolicDensityY y * poincareDensity (poincareAmplitude c φ n y) := by
    have hM : Measurable (fun x : ℝ => poincareDensity (poincareRadialSeed s c φ (x,y))) :=
      measurable_poincareDensity.comp
      ((continuous_poincareRadialSeed s c hφ).comp
        (continuous_id.prodMk continuous_const)).measurable
    rw [lintegral_const_mul _ hM, lintegral_poincareRadialSeed_horizontal, Finset.mul_sum]
  simp_rw [hHor]
  rw [lintegral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have ha : (0:ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.2 (hs n hn)
    have hf (y : ℝ) : hyperbolicDensityY y * poincareDensity (poincareAmplitude c φ n y) =
        poincareDensity (c n) * (ENNReal.ofReal (1/(n.natAbs : ℝ)) *
          (hyperbolicDensityY y * poincareDensity (φ ((n.natAbs : ℝ)*y)))) := by
      rw [poincareDensity_amplitude (hs n hn)]
      ac_rfl
    simp_rw [hf]
    rw [lintegral_const_mul' _ _ (by simp [poincareDensity])]
    exact congrArg (poincareDensity (c n) * ·)
      (lintegral_hyperbolicDensityY_dilate ha (fun u => poincareDensity (φ u))).symm
  · intro n _
    exact mh.mul (measurable_poincareDensity.comp (continuous_poincareAmplitude c hφ n).measurable)
end H1.ShortC2
end
/- H1S1RadialVector -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal InnerProductSpace
namespace H1.ShortC2
noncomputable section
def compactRadialVector {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    PoincareSpectralSpace q := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  refine (radialEnergyTest hq n (div_pos ha hN) (b := b/(n.natAbs:ℝ)) hφ ?_).spectralVector
  intro y hy
  apply hs
  intro hu
  exact hy ⟨(div_le_iff₀ hN).2 (by simpa only [mul_comm] using hu.1),
    (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hu.2)⟩
theorem PoincareEnergyTest.coe_spectralVector_ae {q : ℕ} (f : PoincareEnergyTest q) :
    (⇑f.spectralVector.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] f.toFun :=
  f.value_mem.coeFn_toLp
theorem coe_compactRadialVector_ae {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    (⇑(compactRadialVector hq hn ha hφ hs : PoincareSpectralSpace q).val : ℍ → ℂ) =ᵐ[
      volume.restrict (gamma0PoincareDomain q)] gamma0PoincareSeries q (poincareRadialHalfPlane n φ) := by
  unfold compactRadialVector
  apply PoincareEnergyTest.coe_spectralVector_ae
private theorem ofReal_norm_eq_enorm_aux {E : Type*} [NormedAddCommGroup E] (v : E) :
    ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by
  change ENNReal.ofReal ((‖v‖₊ : NNReal) : ℝ) = (‖v‖₊ : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal
theorem spectralVector_enorm_sq_eq_lintegral {q : ℕ} (v : PoincareSpectralSpace q) {Φ : ℍ → ℂ}
    (hΦ : (⇑v.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] Φ) :
    (‖v‖ₑ)^2 = ∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z) := by
  change (‖v.val‖ₑ)^2 = _
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rw [show (2:ℝ≥0∞).toReal = 2 by norm_num, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2:ℝ)⁻¹*(↑(2:ℕ):ℝ) = 1 by norm_num, ENNReal.rpow_one]
  apply lintegral_congr_ae
  filter_upwards [hΦ] with z hz
  rw [hz, poincareDensity, show (2:ℝ) = (2:ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ofReal_norm_eq_enorm_aux, ← ENNReal.ofReal_pow (norm_nonneg _)]
theorem norm_compactRadialVector_le {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0)
    {F : ℝ} (hF : 0 ≤ F) (hbound : ∀ u, ‖φ u‖ ≤ F) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ‖compactRadialVector hq hn ha hφ hs‖ ≤ Real.sqrt ((M:ℝ)/a)*F := by
  let ψ := poincareRadialHalfPlane n φ
  let A := a/(n.natAbs:ℝ)
  let B := max 1 A⁻¹
  let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
  change ‖compactRadialVector hq hn ha hφ hs‖ ≤ Real.sqrt ((M:ℝ)/a)*F
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  have hψ : Continuous ψ := continuous_of_upperHalfPlane_chart (contDiffAt_radialHalfPlane n hφ)
  have hHeight (z : ℍ) (hz : ψ z ≠ 0) : A ≤ z.im := by
    apply (div_le_iff₀ hN).2
    rw [mul_comm]
    by_contra! h
    have hzero := hs _ (fun hu => h.not_ge hu.1)
    exact hz (by simp only [ψ, poincareRadialHalfPlane, poincareRadialMode, hzero, zero_mul, zero_div])
  have hstrip : (∫⁻ z in translationStrip, poincareDensity (ψ z)) =
      ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u) := by
    have he (z : ℍ) : ψ z = poincareRadialSeed {n} (fun _ => 1) φ (z.re,z.im) := by
      simp only [ψ, poincareRadialHalfPlane, poincareRadialMode, poincareRadialSeed, Finset.sum_singleton,
        poincareAmplitude, one_mul, div_mul_eq_mul_div]
    simp_rw [he]
    rw [lintegral_poincareRadialSeed_strip {n} (fun _ => 1) hφ.continuous (by simpa using hn)]
    simp [poincareDensity]
  have hi : IntegrableOn (fun u : ℝ => u ^ (-2:ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hmass : (∫⁻ u in Ioi a, ENNReal.ofReal (u ^ (-2:ℝ))) = ENNReal.ofReal (1/a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
      rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (ha.trans hu).le _
  have hstripBound : (∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) ≤
      ENNReal.ofReal (F^2*(1/a)) := by
    let g (u : ℝ) := (Ioi a).indicator (fun t => ENNReal.ofReal (F^2)*ENNReal.ofReal (t^(-2:ℝ))) u
    have hi' : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioi 0)), u ≠ a := by
      rw [ae_iff, show {u : ℝ | ¬u ≠ a} = {a} by ext u; simp]
      apply nonpos_iff_eq_zero.mp
      exact (Measure.restrict_le_self _).trans (le_of_eq (measure_singleton a))
    calc
      _ ≤ ∫⁻ u in Ioi 0, g u := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hi'] with u hu hne
        rcases lt_or_gt_of_ne hne with hua | hua
        · have hzero := hs u (fun h => hua.not_ge h.1)
          simp [poincareDensity, hzero]
        · dsimp only [g]
          rw [indicator_of_mem (show u ∈ Ioi a from hua), hyperbolicDensityY_of_pos hu]
          have hpow : 1/u^2 = u^(-2:ℝ) := by
            rw [Real.rpow_neg hu.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, one_div]
          rw [hpow, mul_comm (ENNReal.ofReal (u^(-2:ℝ)))]
          gcongr
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound u) 2)
      _ ≤ ∫⁻ u, g u := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        dsimp only [g]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ (by simp), hmass,
          ← ENNReal.ofReal_mul (sq_nonneg F)]
  have hl := gamma0Poincare_norm_of_lower_height hq (div_pos ha hN) ψ hψ.measurable
    (radialHalfPlane_translation q n φ) hHeight
  rw [hstrip] at hl
  let v := compactRadialVector hq hn ha hφ hs
  have hdens : (‖v‖ₑ)^2 = ∫⁻ z in gamma0PoincareDomain q,
      poincareDensity (gamma0PoincareSeries q ψ z) := by
    exact spectralVector_enorm_sq_eq_lintegral v (coe_compactRadialVector_ae hq hn ha hφ hs)
  have hle : (‖v‖ₑ)^2 ≤ ENNReal.ofReal ((M:ℝ)/a*F^2) := calc
    _ = _ := hdens
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (F^2*(1/a)) := hl.trans (by gcongr)
    _ = _ := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]; congr 1; ring
  change ‖v‖ ≤ Real.sqrt ((M:ℝ)/a)*F
  rw [← ofReal_norm_eq_enorm_aux, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rwa [mul_pow, Real.sq_sqrt (by positivity)]
end
end H1.ShortC2
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
structure RealRadialTest (a : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 1 toFun
  zero_below : ∀ u < a, toFun u = 0
  zero_above : ∃ b, ∀ u > b, toFun u = 0
def RealRadialTest.add {a : ℝ} (φ ψ : RealRadialTest a) : RealRadialTest a := by
  refine ⟨φ.toFun + ψ.toFun, φ.smooth.add ψ.smooth, ?_, ?_⟩
  · intro u hu
    simp only [Pi.add_apply, φ.zero_below u hu, ψ.zero_below u hu, add_zero]
  · obtain ⟨bφ,hφ⟩ := φ.zero_above
    obtain ⟨bψ,hψ⟩ := ψ.zero_above
    exact ⟨max bφ bψ, fun u hu => by
      simp only [Pi.add_apply, hφ u ((le_max_left _ _).trans_lt hu),
        hψ u ((le_max_right _ _).trans_lt hu), add_zero]⟩
def RealRadialTest.smul {a : ℝ} (c : ℝ) (φ : RealRadialTest a) : RealRadialTest a := by
  refine ⟨fun u => c*φ.toFun u, contDiff_const.mul φ.smooth, ?_, ?_⟩
  · intro u hu
    simp only [φ.zero_below u hu, mul_zero]
  · obtain ⟨b,hb⟩ := φ.zero_above
    exact ⟨b, fun u hu => by simp only [hb u hu, mul_zero]⟩
def RealRadialTest.sub {a : ℝ} (φ ψ : RealRadialTest a) : RealRadialTest a :=
  φ.add (ψ.smul (-1))
@[simp]
theorem RealRadialTest.sub_apply {a : ℝ} (φ ψ : RealRadialTest a) (u : ℝ) :
    (φ.sub ψ).toFun u = φ.toFun u - ψ.toFun u := by
  simp [RealRadialTest.sub, RealRadialTest.add, RealRadialTest.smul, sub_eq_add_neg]
def RealRadialTest.vector {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) : PoincareSpectralSpace q :=
  compactRadialVector hq hn (b := Classical.choose φ.zero_above) ha
    (Complex.ofRealCLM.contDiff.comp φ.smooth) (fun u hu => by
      rcases lt_or_ge u a with h | h
      · simp [φ.zero_below u h]
      · have h' : Classical.choose φ.zero_above < u := lt_of_not_ge fun hh => hu ⟨h, hh⟩
        simp [Classical.choose_spec φ.zero_above u h'])
theorem RealRadialTest.vector_ae {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (⇑(φ.vector ha hq hn).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (poincareRadialHalfPlane n fun u => (φ.toFun u : ℂ)) :=
  coe_compactRadialVector_ae _ _ _ _ _
theorem radial_sum_summable {q : ℕ} {n : ℤ} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (z : ℍ) :
    Summable (fun i => poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ))
      (poincareCosetRep (translationSubgroup q) i • z)) := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  have hlo (w : ℍ) (hw : poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ)) w ≠ 0) :
      a/(n.natAbs : ℝ) ≤ w.im := by
    apply (div_le_iff₀ hN).2
    rw [mul_comm]
    by_contra! h
    exact hw (by simp only [poincareRadialHalfPlane, poincareRadialMode,
      φ.zero_below _ h, Complex.ofReal_zero, zero_mul, zero_div])
  obtain ⟨s, hz⟩ := gamma0Poincare_eventually_zero_outside q (div_pos ha hN) _ hlo z
  exact summable_of_ne_finset_zero (s := s) fun i hi => (hz.self_of_nhds i hi)
theorem RealRadialTest.norm_vector_le {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {F : ℝ} (hF : 0 ≤ F)
    (hbound : ∀ u, ‖φ.toFun u‖ ≤ F) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ‖φ.vector ha hq hn‖ ≤ Real.sqrt ((M:ℝ)/a)*F := by
  unfold RealRadialTest.vector
  apply norm_compactRadialVector_le _ _ _ _ _ hF
  intro u
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real] using hbound u
theorem RealRadialTest.vector_add {a : ℝ} (φ ψ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.add ψ).vector ha hq hn = φ.vector ha hq hn + ψ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(φ.add ψ).vector_ae ha hq hn, φ.vector_ae ha hq hn, ψ.vector_ae ha hq hn,
    Lp.coeFn_add (φ.vector ha hq hn).val (ψ.vector ha hq hn).val] with z hz hφ hψ hadd
  change (((φ.add ψ).vector ha hq hn).val : ℍ → ℂ) z =
    (((φ.vector ha hq hn).val + (ψ.vector ha hq hn).val : PoincareL2 q) : ℍ → ℂ) z
  rw [hz, hadd]
  simp only [Pi.add_apply, hφ, hψ]
  unfold gamma0PoincareSeries poincareSeries
  convert (radial_sum_summable hn ha φ z).tsum_add (radial_sum_summable hn ha ψ z) using 1
  congr 1
  funext i
  simp [RealRadialTest.add, poincareRadialHalfPlane, poincareRadialMode, add_mul, add_div]
theorem RealRadialTest.vector_smul {a : ℝ} (c : ℝ) (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.smul c).vector ha hq hn = c • φ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(φ.smul c).vector_ae ha hq hn, φ.vector_ae ha hq hn,
    Lp.coeFn_smul c (φ.vector ha hq hn).val] with z hz hφ hsmul
  change (((φ.smul c).vector ha hq hn).val : ℍ → ℂ) z =
    ((c • (φ.vector ha hq hn).val : PoincareL2 q) : ℍ → ℂ) z
  rw [hz, hsmul]
  simp only [Pi.smul_apply, hφ]
  unfold gamma0PoincareSeries poincareSeries
  have he (i : Gamma0CuspIndex q) : poincareRadialHalfPlane n (fun x => ((φ.smul c).toFun x : ℂ))
      (poincareCosetRep (translationSubgroup q) i • z) =
    c • poincareRadialHalfPlane n (fun x => (φ.toFun x : ℂ)) (poincareCosetRep (translationSubgroup q) i • z) := by
    simp [RealRadialTest.smul, poincareRadialHalfPlane, poincareRadialMode, Complex.real_smul,
      div_eq_mul_inv, mul_assoc]
  simp_rw [he]
  exact ((radial_sum_summable hn ha φ z).hasSum.const_smul c).tsum_eq
theorem RealRadialTest.vector_sub {a : ℝ} (φ ψ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.sub ψ).vector ha hq hn = φ.vector ha hq hn - ψ.vector ha hq hn := by
  rw [RealRadialTest.sub, RealRadialTest.vector_add, RealRadialTest.vector_smul,
    neg_one_smul, sub_eq_add_neg]
private theorem hasDerivAt_ofReal_comp {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => (f t : ℂ)) (d : ℂ) x := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt
theorem realRadialVector_resolvent {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (φ f : RealRadialTest a) {dφ ddφ : ℝ → ℝ}
    (hdφ : Continuous dφ) (hddφ : ContDiff ℝ 1 ddφ)
    (h₁ : ∀ u, HasDerivAt φ.toFun (dφ u) u) (h₂ : ∀ u, HasDerivAt dφ (ddφ u) u)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ dφ u = 0 ∧ ddφ u = 0)
    (hf : ∀ u, f.toFun u = φ.toFun u-u^2*ddφ u+(2*Real.pi*u)^2*φ.toFun u) :
    poincareResolvent q (f.vector ha hq hn) = φ.vector ha hq hn := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  let φC (u : ℝ) : ℂ := φ.toFun u
  let dC (u : ℝ) : ℂ := dφ u
  let ddC (u : ℝ) : ℂ := ddφ u
  have hφC : ContDiff ℝ 1 φC := Complex.ofRealCLM.contDiff.comp φ.smooth
  have hdC : Continuous dC := Complex.continuous_ofReal.comp hdφ
  have hddC : ContDiff ℝ 1 ddC := Complex.ofRealCLM.contDiff.comp hddφ
  have hsC (y : ℝ) (hy : y ∉ Ioo (a/(n.natAbs:ℝ)) (b/(n.natAbs:ℝ))) :
      φC ((n.natAbs:ℝ)*y) = 0 ∧ dC ((n.natAbs:ℝ)*y) = 0 ∧ ddC ((n.natAbs:ℝ)*y) = 0 := by
    obtain ⟨hφ,hd,hdd⟩ := hs ((n.natAbs:ℝ)*y) (fun hc => hy ⟨
      (div_lt_iff₀ hN).2 (by simpa only [mul_comm] using hc.1),
      (lt_div_iff₀ hN).2 (by simpa only [mul_comm] using hc.2)⟩)
    simp only [φC, dC, ddC, hφ, hd, hdd, Complex.ofReal_zero, and_self]
  obtain ⟨U,F,hU,hF,hT⟩ := radialEnergyTest_exact_resolvent hq n
    (div_pos ha hN) (div_le_div_of_nonneg_right hab hN.le) hφC hdC hddC
    (fun u => hasDerivAt_ofReal_comp (h₁ u)) (fun u => hasDerivAt_ofReal_comp (h₂ u)) hsC
  have hΦ : U.spectralVector = φ.vector ha hq hn := by
    apply Subtype.ext
    apply Lp.ext
    exact U.coe_spectralVector_ae.trans (by rw [hU]; exact (φ.vector_ae ha hq hn).symm)
  have hFProfile : φC + poincareRadialOperator φC ddC = fun u => (f.toFun u : ℂ) := by
    funext u
    rw [hf u]
    simp only [Pi.add_apply, poincareRadialOperator, φC, ddC, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hSource : F.spectralVector = f.vector ha hq hn := by
    apply Subtype.ext
    apply Lp.ext
    exact F.coe_spectralVector_ae.trans (by rw [hF, hFProfile]; exact (f.vector_ae ha hq hn).symm)
  rwa [hSource, hΦ] at hT
end
end H1.ShortC2
end
/- H1S1RadialDilation -/
section
open Filter MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
def RealRadialTest.dilate {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) :
    RealRadialTest (a/Y) := by
  refine ⟨fun u => φ.toFun (Y*u)/Real.sqrt Y, ?_, ?_, ?_⟩
  · exact (φ.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · intro u hu
    have hl : Y*u < a := by rw [mul_comm]; exact (lt_div_iff₀ hY).1 hu
    simp [φ.zero_below _ hl]
  · obtain ⟨b,hb⟩ := φ.zero_above
    refine ⟨b/Y,fun u hu => ?_⟩
    have h := (div_lt_iff₀ hY).1 hu
    simp [hb _ (by simpa only [mul_comm] using h)]
theorem RealRadialTest.dilate_apply {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    (φ.dilate hY).toFun u = φ.toFun (Y*u)/Real.sqrt Y := rfl
def RealRadialTest.weakenLower {a a' : ℝ} (φ : RealRadialTest a) (h : a' ≤ a) :
    RealRadialTest a' :=
  ⟨φ.toFun,φ.smooth,(fun u hu => φ.zero_below u (hu.trans_le h)),φ.zero_above⟩
@[simp]
theorem RealRadialTest.weakenLower_vector {a a' : ℝ} (φ : RealRadialTest a) (h : a' ≤ a)
    (ha' : 0 < a') (ha : 0 < a) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (φ.weakenLower h).vector ha' hq hn = φ.vector ha hq hn := by
  apply Subtype.ext
  apply Lp.ext
  exact ((φ.weakenLower h).vector_ae ha' hq hn).trans (φ.vector_ae ha hq hn).symm
end
end H1.ShortC2
end
/- H1ASpectrumBesselK -/
section
open MeasureTheory Real Set
open scoped Interval
namespace H1Head.Spectrum
noncomputable def realBesselKIntegrand (α x t : ℝ) : ℝ :=
  exp (-(x * cosh t)) * cosh (α*t)
noncomputable def realBesselK (α x : ℝ) : ℝ :=
  ∫ t in Ioi 0, realBesselKIntegrand α x t
end H1Head.Spectrum
end
/- H1ASpectrumBesselMoment -/
section
open MeasureTheory Real Set Filter
namespace H1Head.Spectrum
private theorem cosh_le_exp_nonneg {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (show -t ≤ t by linarith)
  linarith
theorem hyperbolicExponentialEnvelope {A β z : ℝ} (hA : 0 < A) (hβ : 0 ≤ β)
    (hz : A ≤ z) (t : ℝ) :
    exp (-(z*cosh t))*exp (β*t) ≤
      exp ((β+1)*(log (2*(β+1)/A)-1))*exp (-t) := by
  have hβ' : 0 < β+1 := by linarith
  let T := log (2*(β+1)/A)
  have hT : exp T = 2*(β+1)/A := exp_log (by positivity)
  have hc : exp t/2 ≤ cosh t := by
    rw [Real.cosh_eq]
    linarith [exp_pos (-t)]
  have hlin : (β+1)*(1+(t-T)) ≤ z*cosh t := calc
    _ ≤ (β+1)*exp (t-T) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp (t-T)) hβ'.le
    _ = A*(exp t/2) := by
      rw [exp_sub,hT]
      field_simp [hA.ne',hβ'.ne']
      <;> ring
    _ ≤ A*cosh t := mul_le_mul_of_nonneg_left hc hA.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (cosh_pos _).le
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  change -(z*cosh t)+β*t ≤ (β+1)*(T-1)+ -t
  linarith
noncomputable def hyperbolicBesselMoment (g : ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  ∫ t in Ioi 0, (-cosh t)^j*exp (-(z*cosh t))*g t
private theorem norm_hyperbolicBesselMoment_integrand_le {g : ℝ → ℝ} {A β z t : ℝ}
    (hA : 0 < A) (hβ : 0 ≤ β) (hz : A ≤ z) (ht : 0 ≤ t) (hgt : ‖g t‖ ≤ exp (β*t))
    (j : ℕ) :
    ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ ≤
      exp ((j+β+1)*(log (2*(j+β+1)/A)-1))*exp (-t) := by
  have hc : ‖-cosh t‖ ≤ exp t := by
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (cosh_pos t).le]
    exact cosh_le_exp_nonneg ht
  simp only [norm_mul,norm_pow,Real.norm_eq_abs (exp (-(z*cosh t))),
    abs_of_pos (exp_pos (-(z*cosh t)))]
  calc
    _ ≤ (exp t)^j*exp (-(z*cosh t))*exp (β*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc j)
        (exp_pos _).le) hgt (norm_nonneg _) (by positivity)
    _ = exp (-(z*cosh t))*exp ((j+β)*t) := by
      rw [← Real.exp_nat_mul]
      rw [show ((j : ℝ)+β)*t = (j : ℝ)*t+β*t by ring,exp_add]
      ring
    _ ≤ _ := hyperbolicExponentialEnvelope hA (by positivity) hz t
theorem hyperbolicBesselMoment_integrable {g : ℝ → ℝ} {β z : ℝ}
    (hg : Measurable g) (hβ : 0 ≤ β) (hgb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hz : 0 < z) (j : ℕ) :
    IntegrableOn (fun t => (-cosh t)^j*exp (-(z*cosh t))*g t) (Ioi 0) := by
  let C := exp ((j+β+1)*(log (2*(j+β+1)/z)-1))
  have hdom : IntegrableOn (fun t => C*exp (-t)) (Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn,neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
  have hcont : Continuous (fun t => (-cosh t)^j*exp (-(z*cosh t))) := by fun_prop
  refine hdom.mono' (hcont.measurable.mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  exact norm_hyperbolicBesselMoment_integrand_le hz hβ le_rfl ht.le (hgb _ ht.le) j
theorem hyperbolicBesselMoment_hasDerivAt {g : ℝ → ℝ} {β z : ℝ}
    (hg : Measurable g) (hβ : 0 ≤ β) (hgb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hz : 0 < z) (j : ℕ) :
    HasDerivAt (hyperbolicBesselMoment g j) (hyperbolicBesselMoment g (j+1) z) z := by
  let F (x t : ℝ) := (-cosh t)^j*exp (-(x*cosh t))*g t
  let G (x t : ℝ) := (-cosh t)^(j+1)*exp (-(x*cosh t))*g t
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm (x : ℝ) : AEStronglyMeasurable (F x) μ := by
    have hc : Continuous (fun t => (-cosh t)^j*exp (-(x*cosh t))) := by fun_prop
    exact (hc.measurable.mul hg).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (G z) μ := by
    have hc : Continuous (fun t => (-cosh t)^(j+1)*exp (-(z*cosh t))) := by fun_prop
    exact (hc.measurable.mul hg).aestronglyMeasurable
  let C := exp ((j+1+β+1)*(log (2*(j+1+β+1)/(z/2))-1))
  have hdom : Integrable (fun t => C*exp (-t)) μ := by
    simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
  have hb : ∀ᵐ t ∂μ, ∀ x ∈ Ioi (z/2), ‖G x t‖ ≤ C*exp (-t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht x hx
    simpa only [G,C,Nat.cast_add,Nat.cast_one] using
      norm_hyperbolicBesselMoment_integrand_le (show 0 < z/2 by positivity) hβ hx.le ht.le
        (hgb t ht.le) (j+1)
  have hd (x t : ℝ) : HasDerivAt (F · t) (G x t) x := by
    have h := ((((hasDerivAt_id x).mul_const (cosh t)).neg.exp).const_mul
      ((-cosh t)^j)).mul_const (g t)
    simpa only [F,G,id_eq,Function.comp_def,Pi.neg_apply,one_mul,pow_succ,mul_assoc,mul_left_comm,mul_comm]
      using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (show z/2 < z by linarith))
    (Eventually.of_forall hm) (hyperbolicBesselMoment_integrable hg hβ hgb hz j)
    hm' hb hdom (Eventually.of_forall (fun t x _ => hd x t))).2
end H1Head.Spectrum
end
/- H1CShortC2BesselK -/
section
open Filter MeasureTheory Set
namespace H1.ShortC2
private noncomputable def besselKIntegrand (τ x v : ℝ) : ℝ :=
  Real.exp (-x*Real.cosh v)*Real.cosh (τ*v)
noncomputable def besselKReal (τ x : ℝ) : ℝ :=
  ∫ v in Ioi 0, besselKIntegrand τ x v
private theorem cosh_le_exp_of_nonneg_part2 {v : ℝ} (hv : 0 ≤ v) :
    Real.cosh v ≤ Real.exp v := by
  rw [Real.cosh_eq]
  linarith [(Real.exp_le_exp).2 (show -v ≤ v by linarith)]
private theorem exp_div_two_le_cosh (v : ℝ) : Real.exp v / 2 ≤ Real.cosh v := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-v)]
private theorem continuous_besselKIntegrand (τ x : ℝ) : Continuous (besselKIntegrand τ x) := by
  unfold besselKIntegrand
  fun_prop
private theorem besselKIntegrand_nonneg (τ x v : ℝ) : 0 ≤ besselKIntegrand τ x v := by
  exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
theorem integrableOn_besselKIntegrand {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x) :
    IntegrableOn (besselKIntegrand τ x) (Ioi 0) := by
  have hlim : ∀ᶠ v : ℝ in atTop, 2*(τ+1)/x < Real.exp v/v := by
    simpa only [pow_one] using (Real.tendsto_exp_div_pow_atTop 1).eventually
      (eventually_gt_atTop (2*(τ+1)/x))
  obtain ⟨V, hV⟩ := eventually_atTop.1 hlim
  let B := max 1 V
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have htail : IntegrableOn (besselKIntegrand τ x) (Ioi B) := by
    apply (integrableOn_exp_neg_Ioi B).mono'
      (continuous_besselKIntegrand τ x).aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun v hv => by
      have hvpos : 0 < v := hB.trans_lt hv
      have hvV : V ≤ v := (le_max_right _ _).trans hv.le
      have hE := (lt_div_iff₀ hvpos).1 (hV v hvV)
      have hE' : 2*(τ+1)*v < Real.exp v*x := by
        have hcancel : (2*(τ+1)/x)*v*x = 2*(τ+1)*v := calc
          _ = ((2*(τ+1)/x)*x)*v := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hx.ne']
        simpa only [hcancel] using mul_lt_mul_of_pos_right hE hx
      have hcosh : (τ+1)*v ≤ x*Real.cosh v := by
        have hh := mul_le_mul_of_nonneg_left (exp_div_two_le_cosh v) hx.le
        linarith
      rw [Real.norm_of_nonneg (besselKIntegrand_nonneg τ x v)]
      unfold besselKIntegrand
      calc
        _ ≤ Real.exp (-x*Real.cosh v) * Real.exp (τ*v) :=
          mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg_part2 (mul_nonneg hτ hvpos.le))
            (Real.exp_pos _).le
        _ = Real.exp (-x*Real.cosh v + τ*v) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-v) := (Real.exp_le_exp).2 (by linarith)
  have hhead : IntegrableOn (besselKIntegrand τ x) (Ioc 0 B) :=
    ((continuous_besselKIntegrand τ x).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hunion : Ioc 0 B ∪ Ioi B = Ioi 0 := by
    ext v
    constructor
    · rintro (hv | hv)
      · exact hv.1
      · exact hB.trans_lt hv
    · intro hv
      by_cases h : v ≤ B
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hunion, integrableOn_union]
  exact ⟨hhead, htail⟩
theorem besselKReal_scaled_lower {τ A Y : ℝ} (hτ : 0 ≤ τ) (hA : 0 < A) (hY : 1 ≤ Y) :
    Real.exp (-A*Real.exp 1)/2 * Y^τ ≤ besselKReal τ (A/Y) := by
  have hYpos : 0 < Y := one_pos.trans_le hY
  have hu : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hside : Real.log Y ≤ Real.log Y+1 := by linarith
  have hInt := integrableOn_besselKIntegrand hτ (div_pos hA hYpos)
  have hfconst : ∀ v ∈ Icc (Real.log Y) (Real.log Y+1),
      Real.exp (-A*Real.exp 1)/2 * Y^τ ≤ besselKIntegrand τ (A/Y) v := by
    intro v hv
    have hv0 : 0 ≤ v := hu.trans hv.1
    have hvE : Real.exp v ≤ Y*Real.exp 1 := by
      simpa only [Real.exp_add, Real.exp_log hYpos] using (Real.exp_le_exp).2 hv.2
    have hcosh : A/Y*Real.cosh v ≤ A*Real.exp 1 := calc
      _ ≤ A/Y * Real.exp v :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_of_nonneg_part2 hv0) (div_pos hA hYpos).le
      _ ≤ A/Y * (Y*Real.exp 1) :=
        mul_le_mul_of_nonneg_left hvE (div_pos hA hYpos).le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hYpos.ne']
    have he : Real.exp (-A*Real.exp 1) ≤ Real.exp (-(A/Y)*Real.cosh v) :=
      (Real.exp_le_exp).2 (by linarith)
    have hp : Y^τ/2 ≤ Real.cosh (τ*v) := by
      rw [Real.rpow_def_of_pos hYpos]
      exact (div_le_div_of_nonneg_right ((Real.exp_le_exp).2 (by
        rw [mul_comm (Real.log Y) τ]
        exact mul_le_mul_of_nonneg_left hv.1 hτ)) (by positivity)).trans
        (exp_div_two_le_cosh _)
    unfold besselKIntegrand
    calc
      _ = Real.exp (-A*Real.exp 1) * (Y^τ/2) := by ring
      _ ≤ _ := mul_le_mul he hp (by positivity) (Real.exp_pos _).le
  calc
    _ = ∫ _v in Real.log Y..(Real.log Y+1), Real.exp (-A*Real.exp 1)/2 * Y^τ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    _ ≤ ∫ v in Real.log Y..(Real.log Y+1), besselKIntegrand τ (A/Y) v :=
      intervalIntegral.integral_mono_on hside (continuous_const.intervalIntegrable _ _)
        ((continuous_besselKIntegrand τ (A/Y)).intervalIntegrable _ _) hfconst
    _ ≤ besselKReal τ (A/Y) := by
      rw [intervalIntegral.integral_of_le hside, besselKReal]
      apply setIntegral_mono_set hInt
      · exact Eventually.of_forall (besselKIntegrand_nonneg τ (A/Y))
      · exact Eventually.of_forall fun v hv => hu.trans_lt hv.1
end H1.ShortC2
end
/- H1S1BesselTail -/
section
open Filter MeasureTheory Real Set Topology
namespace H1Spectrum
open H1Head.Spectrum
private theorem cosh_le_exp_abs (x : ℝ) : cosh x ≤ exp |x| := by
  rw [Real.cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self x), exp_le_exp.mpr (neg_le_abs x)]
private theorem integrable_exp_decayOn (C : ℝ) :
    IntegrableOn (fun t => C * exp (-t)) (Ioi (0:ℝ)) := by
  simpa only [IntegrableOn, neg_one_mul] using
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
theorem cosh_order_norm_bound {τ B t : ℝ} (hτ : |τ| ≤ B) (ht : 0 ≤ t) :
    ‖cosh (τ*t)‖ ≤ exp (B*t) := by
  rw [Real.norm_of_nonneg (cosh_pos _).le]
  refine (cosh_le_exp_abs _).trans (exp_le_exp.mpr ?_)
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right hτ ht
theorem hyperbolicBesselMoment_high_bound (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {g : ℝ → ℝ}, Measurable g → (∀ t ≥ 0, ‖g t‖ ≤ exp (β*t)) →
      ∀ z ≥ 1, ‖hyperbolicBesselMoment g j z‖ ≤ C * exp (-z) := by
  let C₀ := exp ((j+β+1)*(log (2*(j+β+1)/1)-1))
  refine ⟨exp 1*C₀, by positivity, ?_⟩
  intro g hg hb z hz
  have hf := hyperbolicBesselMoment_integrable hg hβ hb (zero_lt_one.trans_le hz) j
  have hE (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ ≤ (exp 1*C₀*exp (-z))*exp (-t) := by
    have ht' : 0 ≤ t := ht.le
    have hc : ‖-cosh t‖ ≤ exp t := by
      rw [norm_neg, Real.norm_of_nonneg (cosh_pos _).le]
      simpa only [abs_of_nonneg ht'] using cosh_le_exp_abs t
    have hcosh : 1 ≤ cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    have hZ : -(z*cosh t) ≤ -z+1-(1*cosh t) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hcosh)]
    calc
      _ ≤ exp (-(z*cosh t))*exp ((j+β)*t) := by
        simp only [norm_mul, norm_pow, Real.norm_of_nonneg (exp_pos (-(z*cosh t))).le]
        rw [add_mul, exp_add, exp_nat_mul]
        calc
          _ ≤ exp t ^ j * exp (-(z*cosh t)) * exp (β*t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hc j) (exp_pos _).le) (hb t ht')
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ exp (-z+1)*(exp (-(1*cosh t))*exp ((j+β)*t)) := by
        rw [← mul_assoc, ← exp_add (-z+1)]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hZ) (exp_pos _).le
      _ ≤ exp (-z+1)*(C₀*exp (-t)) := mul_le_mul_of_nonneg_left
        (hyperbolicExponentialEnvelope (by norm_num) (by positivity) le_rfl t) (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  calc
    ‖hyperbolicBesselMoment g j z‖ ≤ ∫ t in Ioi 0, ‖(-cosh t)^j*exp (-(z*cosh t))*g t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, (exp 1*C₀*exp (-z))*exp (-t) :=
      setIntegral_mono_on hf.norm (integrable_exp_decayOn _) measurableSet_Ioi hE
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
theorem continuousAt_realBesselK {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun x : ℝ × ℝ => realBesselK x.1 x.2) p := by
  let A := p.2/2
  let B := |p.1|+1
  let C := exp ((B+1)*(log (2*(B+1)/A)-1))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnear₁ : ∀ᶠ x : ℝ × ℝ in 𝓝 p, |x.1| < B :=
    continuous_fst.abs.continuousAt (Iio_mem_nhds (by dsimp [B]; linarith))
  have hnear₂ : ∀ᶠ x : ℝ × ℝ in 𝓝 p, A < x.2 :=
    continuous_snd.continuousAt (Ioi_mem_nhds (by dsimp [A]; linarith))
  unfold ContinuousAt realBesselK
  refine tendsto_integral_filter_of_dominated_convergence (fun t => C*exp (-t))
    (Eventually.of_forall fun x => ?_) ?_ (integrable_exp_decayOn C) ?_
  · exact (show Continuous (realBesselKIntegrand x.1 x.2) by
      unfold realBesselKIntegrand; fun_prop).aestronglyMeasurable
  · filter_upwards [hnear₁, hnear₂] with x hx₁ hx₂
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [realBesselKIntegrand, norm_mul, Real.norm_of_nonneg (exp_pos (-(x.2*cosh t))).le]
    exact (mul_le_mul_of_nonneg_left (cosh_order_norm_bound hx₁.le ht.le) (exp_pos _).le).trans
      (hyperbolicExponentialEnvelope hA hB hx₂.le t)
  · exact Eventually.of_forall fun t => (show Continuous (fun x : ℝ × ℝ =>
        realBesselKIntegrand x.1 x.2 t) by unfold realBesselKIntegrand; fun_prop).continuousAt
theorem realBesselK_pos {τ z : ℝ} (hτ : 0 ≤ τ) (hz : 0 < z) : 0 < realBesselK τ z := by
  have heq : realBesselK τ z = H1.ShortC2.besselKReal τ z := by
    unfold realBesselK H1.ShortC2.besselKReal
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change exp (-(z*cosh u))*cosh (τ*u) = exp (-z*cosh u)*cosh (τ*u)
      rw [neg_mul]
  rw [heq]
  have hl := H1.ShortC2.besselKReal_scaled_lower (A := z) (Y := 1) hτ hz le_rfl
  simp only [div_one, Real.one_rpow, mul_one] at hl
  exact (div_pos (exp_pos _) (by norm_num)).trans_le hl
theorem realBesselK_eq_moment (τ : ℝ) :
    realBesselK τ = hyperbolicBesselMoment (fun t => cosh (τ*t)) 0 := by
  funext z
  simp only [realBesselK, realBesselKIntegrand, hyperbolicBesselMoment, pow_zero, one_mul]
end H1Spectrum
end
/- H1ASpectrumBesselODE -/
section
open MeasureTheory Real Set Filter
namespace H1Head.Spectrum
private theorem abs_sinh_le_cosh_real (t : ℝ) : |sinh t| ≤ cosh t := by
  rw [Real.sinh_eq,Real.cosh_eq]
  apply abs_le.mpr
  constructor <;> linarith [exp_pos t,exp_pos (-t)]
theorem hyperbolicBesselMoment_ode {g g' : ℝ → ℝ} {β B σ z : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hz : 0 < z)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (σ*g t) t)
    (hg₀ : g' 0 = 0) (hb : ∀ t ≥ 0, ‖g t‖ ≤ exp (β*t))
    (hb' : ∀ t ≥ 0, ‖g' t‖ ≤ B*exp (β*t)) :
    z^2*hyperbolicBesselMoment g 2 z + z*hyperbolicBesselMoment g 1 z -
      (z^2+σ)*hyperbolicBesselMoment g 0 z = 0 := by
  let e (t : ℝ) := exp (-(z*cosh t))
  let P (t : ℝ) := e t*((-z)*sinh t*g t-g' t)
  let f (j : ℕ) (t : ℝ) := (-cosh t)^j*e t*g t
  let Q (t : ℝ) := z^2*f 2 t+z*f 1 t-(z^2+σ)*f 0 t
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    have h := (((Real.hasDerivAt_cosh t).const_mul z).neg.exp).mul
      ((((Real.hasDerivAt_sinh t).const_mul (-z)).mul (hg t)).sub (hg' t))
    convert h using 1 <;> try rfl
    dsimp [Q,f,e]
    linear_combination z^2*exp (-(z*cosh t))*g t*(Real.cosh_sq_sub_sinh_sq t)
  have hgcts : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hfi (j : ℕ) : IntegrableOn (f j) (Ioi 0) :=
    hyperbolicBesselMoment_integrable hgcts.measurable hβ hb hz j
  have hQi : IntegrableOn Q (Ioi 0) :=
    (((hfi 2).const_mul (z^2)).add ((hfi 1).const_mul z)).sub ((hfi 0).const_mul (z^2+σ))
  let C := exp (((β+1)+1)*(log (2*((β+1)+1)/z)-1))
  have hdec (t : ℝ) (ht : 0 ≤ t) : ‖P t‖ ≤ ((z+B)*C)*exp (-t) := by
    have hcosh : cosh t ≤ exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    have hsh : ‖sinh t‖ ≤ exp t := by
      rw [Real.norm_eq_abs]
      exact (abs_sinh_le_cosh_real t).trans hcosh
    have hex : exp (β*t) ≤ exp ((β+1)*t) := exp_le_exp.mpr (by linarith)
    have hfirst : ‖(-z)*sinh t*g t‖ ≤ z*exp ((β+1)*t) := by
      simp only [norm_mul,norm_neg,Real.norm_eq_abs z,abs_of_pos hz]
      calc
        _ ≤ (z*exp t)*exp (β*t) := mul_le_mul
          (mul_le_mul_of_nonneg_left hsh hz.le) (hb t ht) (norm_nonneg _)
          (mul_nonneg hz.le (exp_pos _).le)
        _ = _ := by rw [show (β+1)*t = t+β*t by ring,exp_add,mul_assoc]
    have hsecond : ‖g' t‖ ≤ B*exp ((β+1)*t) :=
      (hb' t ht).trans (mul_le_mul_of_nonneg_left hex hB)
    have hW : e t*exp ((β+1)*t) ≤ C*exp (-t) :=
      hyperbolicExponentialEnvelope hz (by linarith) le_rfl t
    have he : 0 ≤ e t := (exp_pos _).le
    simp only [P,norm_mul,Real.norm_of_nonneg he]
    calc
      _ ≤ e t*(‖(-z)*sinh t*g t‖+‖g' t‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le
      _ ≤ e t*(z*exp ((β+1)*t)+B*exp ((β+1)*t)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (exp_pos _).le
      _ = (z+B)*(e t*exp ((β+1)*t)) := by ring
      _ ≤ (z+B)*(C*exp (-t)) := mul_le_mul_of_nonneg_left hW (by linarith)
      _ = _ := by ring
  have htend : Tendsto P atTop (nhds 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdec t ht
    · simpa only [Function.comp_def,mul_zero] using
        tendsto_const_nhds.mul (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot :
          Tendsto (fun t : ℝ => exp (-t)) atTop (nhds 0))
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hP t) hQi htend
  have hP₀ : P 0 = 0 := by simp [P,hg₀]
  rw [hP₀,sub_self] at hi
  have hsplit : (∫ t in Ioi (0:ℝ), Q t) =
      (∫ t in Ioi (0:ℝ), z^2*f 2 t+z*f 1 t) - (∫ t in Ioi (0:ℝ), (z^2+σ)*f 0 t) :=
    integral_sub (((hfi 2).const_mul (z^2)).add ((hfi 1).const_mul z)) ((hfi 0).const_mul (z^2+σ))
  have hadd : (∫ t in Ioi (0:ℝ), z^2*f 2 t+z*f 1 t) =
      (∫ t in Ioi (0:ℝ), z^2*f 2 t) + (∫ t in Ioi (0:ℝ), z*f 1 t) :=
    integral_add ((hfi 2).const_mul (z^2)) ((hfi 1).const_mul z)
  rw [hsplit, hadd, integral_const_mul, integral_const_mul, integral_const_mul] at hi
  exact hi
theorem realBesselK_hasDerivAt {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    HasDerivAt (realBesselK α) (hyperbolicBesselMoment (fun t => cosh (α*t)) 1 z) z := by
  have hcosh (t : ℝ) (ht : 0 ≤ t) : ‖cosh (α*t)‖ ≤ exp (α*t) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (cosh_pos _).le,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(α*t) ≤ α*t by nlinarith)]
  have h := hyperbolicBesselMoment_hasDerivAt (g := fun t => cosh (α*t))
    (continuous_cosh.comp (continuous_const.mul continuous_id)).measurable hα hcosh hz 0
  have he : hyperbolicBesselMoment (fun t => cosh (α*t)) 0 = realBesselK α := by
    funext y
    simp [hyperbolicBesselMoment,realBesselK,realBesselKIntegrand]
  rwa [he] at h
theorem realBesselK_ode {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    z^2*hyperbolicBesselMoment (fun t => cosh (α*t)) 2 z +
      z*hyperbolicBesselMoment (fun t => cosh (α*t)) 1 z -
      (z^2+α^2)*realBesselK α z = 0 := by
  let g (t : ℝ) := cosh (α*t)
  let g' (t : ℝ) := α*sinh (α*t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    simpa only [g,g',id_eq,mul_one,mul_comm] using (((hasDerivAt_id t).const_mul α).cosh)
  have hg' (t : ℝ) : HasDerivAt g' (α^2*g t) t := by
    have h := (((hasDerivAt_id t).const_mul α).sinh).const_mul α
    simpa only [g,g',id_eq,mul_one,pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have hcosh (t : ℝ) (ht : 0 ≤ t) : ‖g t‖ ≤ exp (α*t) := by
    change ‖cosh (α*t)‖ ≤ _
    rw [Real.norm_of_nonneg (cosh_pos _).le,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(α*t) ≤ α*t by nlinarith)]
  have hsinh (t : ℝ) (ht : 0 ≤ t) : ‖g' t‖ ≤ α*exp (α*t) := by
    simp only [g',norm_mul,Real.norm_eq_abs α,abs_of_nonneg hα,Real.norm_eq_abs (sinh _)]
    exact mul_le_mul_of_nonneg_left ((abs_sinh_le_cosh_real (α*t)).trans
      (by simpa [g,Real.norm_eq_abs,abs_of_nonneg (cosh_pos _).le] using hcosh t ht)) hα
  simpa [g,hyperbolicBesselMoment,realBesselK,realBesselKIntegrand] using
    hyperbolicBesselMoment_ode hα hα hz hg hg' (by simp [g']) hcosh hsinh
end H1Head.Spectrum
end
/- H1ASpectrumWhittakerODE -/
section
open Real
namespace H1Head.Spectrum
noncomputable def radialBesselSolution (K : ℝ → ℝ) (a u : ℝ) : ℝ := √u*K (a*u)
noncomputable def radialBesselFirst (K K' : ℝ → ℝ) (a u : ℝ) : ℝ :=
  (2*√u)⁻¹*K (a*u) + a*√u*K' (a*u)
noncomputable def radialBesselSecond (K K' K'' : ℝ → ℝ) (a u : ℝ) : ℝ :=
  -K (a*u)/(4*(√u)^3) + a/√u*K' (a*u) + a^2*√u*K'' (a*u)
theorem radialBessel_solution_ode {K K' K'' : ℝ → ℝ} {a u σ : ℝ}
    (ha : 0 < a) (hu : 0 < u)
    (h₁ : ∀ z > 0, HasDerivAt K (K' z) z) (h₂ : ∀ z > 0, HasDerivAt K' (K'' z) z)
    (heq : ∀ z > 0, z^2*K'' z+z*K' z-(z^2+σ)*K z=0) :
    HasDerivAt (radialBesselSolution K a) (radialBesselFirst K K' a u) u ∧
      HasDerivAt (radialBesselFirst K K' a) (radialBesselSecond K K' K'' a u) u ∧
      -u^2*radialBesselSecond K K' K'' a u+(a*u)^2*radialBesselSolution K a u
        = (1/4-σ)*radialBesselSolution K a u := by
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have hs₀ := (sqrt_pos.2 hu).ne'
  have hz : 0 < a*u := mul_pos ha hu
  have harg := (hasDerivAt_id u).const_mul a
  have hk := (h₁ (a*u) hz).comp u harg
  have hk' := (h₂ (a*u) hz).comp u harg
  have hi : HasDerivAt (fun v => (2*√v)⁻¹) (-(1/(4*(√u)^3))) u := by
    have h := (hs.const_mul (2 : ℝ)).inv (mul_ne_zero (by norm_num) hs₀)
    convert h using 1 <;> try rfl
    field_simp [hs₀]
    <;> ring
  refine ⟨?_,?_,?_⟩
  · have h := hs.mul hk
    convert h using 1 <;> try rfl
    dsimp [radialBesselFirst,Function.comp_def]
    field_simp [hs₀]
    <;> ring
  · have h := (hi.mul hk).add ((hs.const_mul a).mul hk')
    convert h using 1 <;> try rfl
    dsimp [radialBesselSecond,Function.comp_def]
    field_simp [hs₀]
    <;> ring
  · let r := √u
    let z := a*u
    have hr : r^2=u := sq_sqrt hu.le
    have hcalc : -u^2*(-K z/(4*r^3)+a/r*K' z+a^2*r*K'' z)+z^2*(r*K z) =
        (1/4-σ)*(r*K z)-r*(z^2*K'' z+z*K' z-(z^2+σ)*K z) := by
      dsimp [z]
      rw [← hr]
      field_simp [show r ≠ 0 from hs₀]
      <;> ring
    exact hcalc.trans (by rw [heq z hz,mul_zero,sub_zero]; rfl)
end H1Head.Spectrum
end
/- H1S1RadialCutoff -/
section
open Filter Set Topology
namespace H1Spectrum
noncomputable section
private def upperCut (x : ℝ) : ℝ := 1 - Real.smoothTransition x
private theorem upperCut_contDiff {n : ℕ∞} : ContDiff ℝ (n : WithTop ℕ∞) upperCut :=
  contDiff_const.sub Real.smoothTransition.contDiff
private theorem upperCut_one {x : ℝ} (hx : x ≤ 0) : upperCut x = 1 := by
  rw [upperCut, Real.smoothTransition.zero_of_nonpos hx, sub_zero]
private theorem upperCut_zero {x : ℝ} (hx : 1 ≤ x) : upperCut x = 0 := by
  rw [upperCut, Real.smoothTransition.one_of_one_le hx, sub_self]
private theorem upperCut_range (x : ℝ) : 0 ≤ upperCut x ∧ upperCut x ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one x),
    sub_le_self _ (Real.smoothTransition.nonneg x)⟩
private theorem contDiff_upperCut_first : ContDiff ℝ 2 (deriv upperCut) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2+1) upperCut from upperCut_contDiff)).2.2
private theorem contDiff_upperCut_second : ContDiff ℝ 1 (deriv (deriv upperCut)) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) (deriv upperCut) from
    contDiff_upperCut_first)).2.2
private theorem upperCut_first_zero {x : ℝ} (hx : x ∉ Icc 0 1) : deriv upperCut x = 0 := by
  rcases lt_or_ge x 0 with hx₀ | hx₀
  · refine ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hx₀] with y hy
    exact upperCut_one hy.le
  · have hx₁ : 1 < x := lt_of_not_ge fun h => hx ⟨hx₀, h⟩
    refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hx₁] with y hy
    exact upperCut_zero hy.le
private theorem upperCut_second_zero {x : ℝ} (hx : x ∉ Icc 0 1) : deriv (deriv upperCut) x = 0 := by
  refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact upperCut_first_zero hy
private theorem upperCut_derivatives_bounded :
    ∃ C > 0, ∀ u : ℝ, ‖deriv upperCut u‖ + ‖deriv (deriv upperCut) u‖ ≤ C := by
  let f (u : ℝ) := ‖deriv upperCut u‖ + ‖deriv (deriv upperCut) u‖
  have hf : Continuous f := contDiff_upperCut_first.continuous.norm.add
    contDiff_upperCut_second.continuous.norm
  have hc : IsCompact (f '' Icc (0:ℝ) 1) := isCompact_Icc.image_of_continuousOn hf.continuousOn
  obtain ⟨C, hC⟩ := hc.bddAbove
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro u
  by_cases hu : u ∈ Icc (0:ℝ) 1
  · exact (hC (mem_image_of_mem f hu)).trans (le_max_right _ _)
  · rw [upperCut_first_zero hu, upperCut_second_zero hu, norm_zero, add_zero]
    exact zero_le_one.trans (le_max_left _ _)
private theorem contDiff_one_of_derivative {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, HasDerivAt f (g x) x) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (h x).differentiableAt, ?_⟩
  rwa [show deriv f = g from funext fun x => (h x).deriv]
theorem exists_radial_tail_cutoff_constant : ∃ C > 0,
    ∀ {a b R lam D : ℝ} {w w₁ w₂ f : ℝ → ℝ},
      a < b → b ≤ R → 1 ≤ R → 0 ≤ D → ContDiff ℝ 1 w₂ → ContDiff ℝ 1 f →
      (∀ x, HasDerivAt w (w₁ x) x) → (∀ x, HasDerivAt w₁ (w₂ x) x) →
      (∀ x ≤ a, w x = 0 ∧ w₁ x = 0 ∧ w₂ x = 0) →
      (∀ x ≥ b, f x = 0) →
      (∀ x ≥ R, ‖w x‖ + ‖w₁ x‖ ≤ D * Real.exp (-x)) →
      (∀ x, -x^2*w₂ x+((2*Real.pi*x)^2-lam)*w x = f x) →
      ∃ v v₁ v₂ E : ℝ → ℝ,
        ContDiff ℝ 1 v ∧ Continuous v₁ ∧ ContDiff ℝ 1 v₂ ∧ ContDiff ℝ 1 E ∧
        (∀ x, HasDerivAt v (v₁ x) x) ∧ (∀ x, HasDerivAt v₁ (v₂ x) x) ∧
        (∀ x ∉ Ioo a (R+2), v x = 0 ∧ v₁ x = 0 ∧ v₂ x = 0) ∧
        (∀ x ∉ Icc R (R+1), E x = 0) ∧
        (∀ x, -x^2*v₂ x+((2*Real.pi*x)^2-lam)*v x = f x + E x) ∧
        (∀ x, ‖v x‖ ≤ ‖w x‖) ∧
        (∀ x, ‖v x - w x‖ ≤ D * Real.exp (-R)) ∧
        (∀ x, ‖E x‖ ≤ 2*C*D*(R+1)^2*Real.exp (-R)) := by
  obtain ⟨C, hC, hCb⟩ := upperCut_derivatives_bounded
  refine ⟨C, hC, ?_⟩
  intro a b R lam D w w₁ w₂ f hab hbR hR hD hw₂ _ hw hw₁ hlow hfhi hdec heq
  let χ (x : ℝ) := upperCut (x-R)
  let χ₁ (x : ℝ) := deriv upperCut (x-R)
  let χ₂ (x : ℝ) := deriv (deriv upperCut) (x-R)
  let v (x : ℝ) := χ x*w x
  let v₁ (x : ℝ) := χ x*w₁ x+χ₁ x*w x
  let v₂ (x : ℝ) := χ x*w₂ x+2*χ₁ x*w₁ x+χ₂ x*w x
  let E (x : ℝ) := -x^2*(2*χ₁ x*w₁ x+χ₂ x*w x)
  have hχ (x : ℝ) : HasDerivAt χ (χ₁ x) x := by
    simpa only [χ, χ₁, Function.comp_def, sub_zero, one_smul, id_eq] using
      ((upperCut_contDiff (n := 1)).differentiable (by decide) (x-R)).hasDerivAt.scomp x
        ((hasDerivAt_id x).sub_const R)
  have hχ₁ (x : ℝ) : HasDerivAt χ₁ (χ₂ x) x := by
    simpa only [χ₁, χ₂, Function.comp_def, sub_zero, one_smul, id_eq] using
      (contDiff_upperCut_first.differentiable (by decide) (x-R)).hasDerivAt.scomp x
        ((hasDerivAt_id x).sub_const R)
  have hshift : ContDiff ℝ 1 (fun x : ℝ => x-R) := contDiff_id.sub contDiff_const
  have hχC : ContDiff ℝ 1 χ := upperCut_contDiff.comp hshift
  have hχ₁C : ContDiff ℝ 1 χ₁ := (contDiff_upperCut_first.of_le (by decide)).comp hshift
  have hχ₂C : ContDiff ℝ 1 χ₂ := contDiff_upperCut_second.comp hshift
  have hw₁C := contDiff_one_of_derivative hw₂.continuous hw₁
  have hwC := contDiff_one_of_derivative hw₁C.continuous hw
  refine ⟨v, v₁, v₂, E, hχC.mul hwC, (hχC.mul hw₁C |>.add (hχ₁C.mul hwC)).continuous,
    ((hχC.mul hw₂).add ((contDiff_const.mul hχ₁C).mul hw₁C)).add (hχ₂C.mul hwC),
    ((contDiff_id.pow 2).neg).mul (((contDiff_const.mul hχ₁C).mul hw₁C).add (hχ₂C.mul hwC)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [show v₁ x = χ₁ x*w x+χ x*w₁ x by simp only [v₁]; ring]
    exact (hχ x).mul (hw x)
  · intro x
    have hd := ((hχ x).mul (hw₁ x)).add ((hχ₁ x).mul (hw x))
    have hid : χ₁ x*w₁ x+χ x*w₂ x+(χ₂ x*w x+χ₁ x*w₁ x) = v₂ x := by
      simp only [v₂]; ring
    exact hid ▸ hd
  · intro x hx
    rcases le_or_gt x a with hxa | hxa
    · obtain ⟨hw0, hw10, hw20⟩ := hlow x hxa
      simp [v, v₁, v₂, hw0, hw10, hw20]
    · have hxR : R+2 ≤ x := le_of_not_gt fun hh => hx ⟨hxa, hh⟩
      have hx' : x-R ∉ Icc 0 1 := fun h => by linarith only [h.2, hxR]
      have hz : χ x = 0 := upperCut_zero (by linarith)
      simp only [v, v₁, v₂, hz, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx',
        zero_mul, mul_zero, add_zero, and_self]
  · intro x hx
    have hx' : x-R ∉ Icc 0 1 := fun h => hx ⟨by linarith only [h.1], by linarith only [h.2]⟩
    simp [E, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx']
  · intro x
    have hkeep : χ x*f x = f x := by
      rcases le_or_gt x R with h | h
      · rw [show χ x = 1 from upperCut_one (sub_nonpos.mpr h), one_mul]
      · rw [hfhi x (hbR.trans h.le), mul_zero]
    calc
      _ = χ x * (-x^2*w₂ x+((2*Real.pi*x)^2-lam)*w x) + E x := by simp only [v, v₂, E]; ring
      _ = _ := by rw [heq x, hkeep]
  · intro x
    change ‖χ x*w x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (upperCut_range _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (upperCut_range _).2
  · intro x
    rcases le_or_gt x R with hx | hx
    · simp only [v, χ, upperCut_one (sub_nonpos.mpr hx), one_mul, sub_self, norm_zero]
      exact mul_nonneg hD (Real.exp_pos _).le
    · have hdiff : ‖χ x - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (upperCut_range _).2)]
        linarith only [(upperCut_range (x-R)).1]
      calc
        _ = ‖χ x - 1‖ * ‖w x‖ := by
          change ‖χ x*w x-w x‖ = _
          rw [← norm_mul]
          congr 1
          ring
        _ ≤ ‖w x‖ := mul_le_of_le_one_left (norm_nonneg _) hdiff
        _ ≤ D*Real.exp (-x) := (le_add_of_nonneg_right (norm_nonneg (w₁ x))).trans (hdec x hx.le)
        _ ≤ D*Real.exp (-R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx.le)) hD
  · intro x
    by_cases hx : x ∈ Icc R (R+1)
    · have hb : ‖w x‖ + ‖w₁ x‖ ≤ D*Real.exp (-R) := (hdec x hx.1).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx.1)) hD)
      have hχb : ‖χ₁ x‖ + ‖χ₂ x‖ ≤ C := hCb (x-R)
      have hInner : ‖2*χ₁ x*w₁ x+χ₂ x*w x‖ ≤ 2*C*(D*Real.exp (-R)) := calc
        _ ≤ 2*‖χ₁ x‖*‖w₁ x‖+‖χ₂ x‖*‖w x‖ := by
          simpa only [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
            norm_add_le (2*χ₁ x*w₁ x) (χ₂ x*w x)
        _ ≤ (2*(‖χ₁ x‖+‖χ₂ x‖))*(‖w x‖+‖w₁ x‖) := by
          nlinarith [mul_nonneg (norm_nonneg (χ₁ x)) (norm_nonneg (w x)),
            mul_nonneg (norm_nonneg (χ₂ x)) (norm_nonneg (w x)),
            mul_nonneg (norm_nonneg (χ₂ x)) (norm_nonneg (w₁ x))]
        _ ≤ _ := by gcongr
      calc
        ‖E x‖ = x^2 * ‖2*χ₁ x*w₁ x+χ₂ x*w x‖ := by
          change ‖-x^2*(2*χ₁ x*w₁ x+χ₂ x*w x)‖ = _
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg x)]
        _ ≤ (R+1)^2 * (2*C*(D*Real.exp (-R))) :=
          mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (hR.trans hx.1)) hx.2 2)
            hInner (norm_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    · have hx' : x-R ∉ Icc 0 1 := fun h => hx ⟨by linarith only [h.1], by linarith only [h.2]⟩
      simp only [E, χ₁, χ₂, upperCut_first_zero hx', upperCut_second_zero hx',
        mul_zero, zero_mul, add_zero, norm_zero]
      positivity
end
end H1Spectrum
end
/- H1S1RadialResolventTail -/
section
open Filter Set Topology
namespace H1.ShortC2
theorem exists_radial_resolvent_of_decaying_solution {a b lam D W : ℝ}
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (f : RealRadialTest a) {w w₁ w₂ : ℝ → ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hw₂ : ContDiff ℝ 1 w₂) (hw : ∀ x, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (hleft : ∀ x ≤ a, w x = 0 ∧ w₁ x = 0 ∧ w₂ x = 0)
    (hfhi : ∀ x ≥ b, f.toFun x = 0) (hbound : ∀ x, ‖w x‖ ≤ W)
    (hdec : ∀ x ≥ b, ‖w x‖ + ‖w₁ x‖ ≤ D*Real.exp (-x))
    (heq : ∀ x, -x^2*w₂ x + ((2*Real.pi*x)^2-lam)*w x = f.toFun x) :
    let A := a/(n.natAbs:ℝ)
    let B := max 1 A⁻¹
    let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
    ∃ z : PoincareSpectralSpace q, ‖z‖ ≤ Real.sqrt ((M:ℝ)/a)*W ∧
      poincareResolvent q ((1+lam) • z + f.vector ha hq hn) = z := by
  let A := a/(n.natAbs:ℝ)
  let B := max 1 A⁻¹
  let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
  let K := Real.sqrt ((M:ℝ)/a)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let R (i : ℕ) : ℝ := max b 1+i
  have hRb (i : ℕ) : b ≤ R i := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hR₁ (i : ℕ) : 1 ≤ R i := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    obtain ⟨j,hj⟩ := exists_nat_gt t
    refine eventually_atTop.2 ⟨j,fun i hi => ?_⟩
    exact (hj.le.trans (by exact_mod_cast hi)).trans (le_add_of_nonneg_left ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right b 1)))
  obtain ⟨C,hC,hcut⟩ := H1Spectrum.exists_radial_tail_cutoff_constant
  have hp (i : ℕ) := hcut hab (hRb i) (hR₁ i) hD hw₂ f.smooth hw hw₁ hleft hfhi
    (fun x hx => hdec x ((hRb i).trans hx)) heq
  choose v v₁ v₂ E hv hv₁ hv₂ hE hvd hv₁d hvs hEs he hnorm hnear herror using hp
  let test (i : ℕ) : RealRadialTest a :=
    ⟨v i, hv i, fun x hx => (hvs i x fun h => hx.not_ge h.1.le).1,
      ⟨R i+2, fun x hx => (hvs i x fun h => hx.not_ge h.2.le).1⟩⟩
  let error (i : ℕ) : RealRadialTest a :=
    ⟨E i, hE i, fun x hx => hEs i x (fun h => (hx.trans_le (hab.le.trans (hRb i))).not_ge h.1),
      ⟨R i+1, fun x hx => hEs i x (fun h => hx.not_ge h.2)⟩⟩
  let V (i : ℕ) := (test i).vector ha hq hn
  let U (i : ℕ) := (error i).vector ha hq hn
  have hVnorm (i : ℕ) : ‖V i‖ ≤ K*W :=
    (test i).norm_vector_le ha hq hn hW fun x => (hnorm i x).trans (hbound x)
  have hIdentity (i : ℕ) : poincareResolvent q ((1+lam) • V i+f.vector ha hq hn+U i) = V i := by
    let source := (((test i).smul (1+lam)).add f).add (error i)
    have hSource (u : ℝ) : source.toFun u =
        (test i).toFun u-u^2*v₂ i u+(2*Real.pi*u)^2*(test i).toFun u := by
      change (1+lam)*v i u+f.toFun u+E i u = v i u-u^2*v₂ i u+(2*Real.pi*u)^2*v i u
      linarith only [he i u]
    have h := realRadialVector_resolvent hq hn ha (by linarith only [hab, hRb i]) (test i) source
      (hv₁ i) (hv₂ i) (hvd i) (hv₁d i) (hvs i) hSource
    simpa only [source, V, U, RealRadialTest.vector_add, RealRadialTest.vector_smul] using h
  have hExp : Tendsto (fun i => Real.exp (-R i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hRlim)
  have hTiny : Tendsto (fun i => K*(D*Real.exp (-R i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hExp)
  have hDist (i j : ℕ) : dist (V i) (V j) ≤ K*(D*Real.exp (-R i))+K*(D*Real.exp (-R j)) := by
    have hsmall (x : ℝ) : ‖((test i).sub (test j)).toFun x‖ ≤
        D*Real.exp (-R i)+D*Real.exp (-R j) := by
      rw [RealRadialTest.sub_apply]
      change ‖v i x-v j x‖ ≤ _
      have hsplit : v i x-v j x = (v i x-w x)-(v j x-w x) := by ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add (hnear i x) (hnear j x))
    rw [dist_eq_norm, ← RealRadialTest.vector_sub (test i) (test j)]
    rw [← mul_add]
    exact ((test i).sub (test j)).norm_vector_le ha hq hn
      (add_nonneg (mul_nonneg hD (Real.exp_pos _).le) (mul_nonneg hD (Real.exp_pos _).le)) hsmall
  have hCauchy : CauchySeq V := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨p,hp⟩ := eventually_atTop.1 ((tendsto_order.1 hTiny).2 (ε/2) (by positivity))
    refine ⟨p, fun i hi j hj => (hDist i j).trans_lt ?_⟩
    linarith only [hp i hi, hp j hj]
  obtain ⟨z,hV⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hU : Tendsto U atTop (𝓝 0) := by
    have hRh : Tendsto (fun i => R i+1) atTop atTop := by
      refine tendsto_atTop.2 fun t => ?_
      filter_upwards [tendsto_atTop.1 hRlim t] with i hi
      exact hi.trans (le_add_of_nonneg_right zero_le_one)
    have hdecay := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hRh
    have hE' : Tendsto (fun i => (R i+1)^2*Real.exp (-R i)) atTop (𝓝 0) := by
      have h' : Tendsto (fun i => Real.exp 1*((R i+1)^2*Real.exp (-(R i+1)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul hdecay
      convert h' using 1
      funext i
      rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hDom : Tendsto (fun i => K*(2*C*D*((R i+1)^2*Real.exp (-R i))))
        atTop (𝓝 (K*(2*C*D*0))) := tendsto_const_nhds.mul (tendsto_const_nhds.mul hE')
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hDom)
    refine Eventually.of_forall fun i => ?_
    have hi : ‖U i‖ ≤ K*(2*C*D*(R i+1)^2*Real.exp (-R i)) :=
      (error i).norm_vector_le ha hq hn (by positivity) (herror i)
    exact hi.trans_eq (by ring)
  refine ⟨z, le_of_tendsto hV.norm (Eventually.of_forall hVnorm), ?_⟩
  have hSourceLim : Tendsto (fun i => (1+lam) • V i+f.vector ha hq hn+U i) atTop
      (𝓝 ((1+lam) • z+f.vector ha hq hn)) := by
    simpa only [add_zero] using ((hV.const_smul (1+lam)).add tendsto_const_nhds).add hU
  exact tendsto_nhds_unique ((poincareResolvent q).continuous.continuousAt.tendsto.comp hSourceLim)
    (hV.congr' (Eventually.of_forall fun i => (hIdentity i).symm))
end H1.ShortC2
end
/- H1S1RadialOneMoment -/
section
open Filter MeasureTheory Set Topology
namespace H1Spectrum
private theorem integral_eq_zero_on_interval {f : ℝ → ℝ} {x y : ℝ}
    (h : ∀ u ∈ uIcc x y, f u = 0) : (∫ u in x..y, f u) = 0 := by
  have h' := intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ)) h
  simpa using h'
private theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun y => ∫ u in a..y, f u) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
private theorem norm_primitive_le {f : ℝ → ℝ} {a b x C : ℝ}
    (hC : 0 ≤ C) (hx : x ∈ Icc a b) (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ C) :
    ‖∫ t in a..x, f t‖ ≤ C * (b - a) := by
  have hs : ‖∫ t in a..x, f t‖ ≤ C * |x - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hx.1] at ht
      exact hf t ⟨ht.1.le, ht.2.trans hx.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hC)
theorem radial_source_one_moment {L a b c K F : ℝ} (hLa : L < a) (hab : a ≤ b)
    {k k₁ potential source : ℝ → ℝ} (hkcont : Continuous k) (hkpos : ∀ x, 0 < k x)
    (hsource : Continuous source) (hsupport : ∀ x ∉ Ioo a b, source x = 0)
    (hk : ∀ x > L, HasDerivAt k (k₁ x) x)
    (hk₁ : ∀ x > L, HasDerivAt k₁ (potential x * k x) x)
    (hmoment : (∫ x in a..b, k x * source x) = 0)
    (hc : 0 < c) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hkbound : ∀ x ∈ Icc a b, c ≤ k x ∧ k x ≤ K)
    (hfbound : ∀ x ∈ Icc a b, ‖source x‖ ≤ F) :
    ∃ w w₁ : ℝ → ℝ, ∃ d : ℝ,
      (∀ x, HasDerivAt w (w₁ x) x) ∧
      (∀ x, HasDerivAt w₁ (potential x * w x + source x) x) ∧
      (∀ x ≤ a, w x = 0 ∧ w₁ x = 0) ∧
      (∀ x ≥ b, w x = d * k x ∧ w₁ x = d * k₁ x) ∧
      (∀ x, ‖w x‖ ≤ k x * (K * F * (b-a)^2 / c^2)) ∧
      ‖d‖ ≤ K * F * (b-a)^2 / c^2 := by
  let A (x : ℝ) := ∫ t in a..x, k t * source t
  let B (x : ℝ) := ∫ t in a..x, A t / (k t)^2
  let w (x : ℝ) := k x * B x
  let w₁ (x : ℝ) := k₁ x * B x + A x/k x
  have hAc : Continuous (fun x => k x * source x) := hkcont.mul hsource
  have hA (x : ℝ) : HasDerivAt A (k x * source x) x := primitive_derivative hAc a x
  have hBc : Continuous (fun x => A x / (k x)^2) :=
    (continuous_iff_continuousAt.2 fun x => (hA x).continuousAt).div
      (hkcont.pow 2) (fun x => pow_ne_zero _ (hkpos x).ne')
  have hB (x : ℝ) : HasDerivAt B (A x / (k x)^2) x := primitive_derivative hBc a x
  have hAlow (x : ℝ) (hx : x ≤ a) : A x = 0 := by
    apply integral_eq_zero_on_interval
    rw [uIcc_of_ge hx]
    exact fun t ht => by rw [hsupport t (fun h => h.1.not_ge ht.2), mul_zero]
  have hAhigh (x : ℝ) (hx : b ≤ x) : A x = 0 := by
    have hz : (∫ t in b..x, k t * source t) = 0 := by
      apply integral_eq_zero_on_interval
      rw [uIcc_of_le hx]
      exact fun t ht => by rw [hsupport t (fun h => h.2.not_ge ht.1), mul_zero]
    dsimp [A]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hAc.intervalIntegrable a b) (hAc.intervalIntegrable b x), hmoment, hz, add_zero]
  have hBlow (x : ℝ) (hx : x ≤ a) : B x = 0 := by
    apply integral_eq_zero_on_interval
    rw [uIcc_of_ge hx]
    exact fun t ht => by rw [hAlow t ht.2, zero_div]
  have hBhigh (x : ℝ) (hx : b ≤ x) : B x = B b := by
    have hz : (∫ t in b..x, A t / (k t)^2) = 0 := by
      apply integral_eq_zero_on_interval
      rw [uIcc_of_le hx]
      exact fun t ht => by rw [hAhigh t ht.1, zero_div]
    dsimp [B]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hBc.intervalIntegrable a b) (hBc.intervalIntegrable b x), hz, add_zero]
  have hwlow (x : ℝ) (hx : x ≤ a) : w x = 0 ∧ w₁ x = 0 := by
    simp [w, w₁, hBlow x hx, hAlow x hx]
  have hAb (x : ℝ) (hx : x ∈ Icc a b) : ‖A x‖ ≤ (K * F) * (b-a) :=
    norm_primitive_le (mul_nonneg hK hF) hx fun t ht => by
      rw [norm_mul, Real.norm_of_nonneg (hkpos t).le]
      exact mul_le_mul (hkbound t ht).2 (hfbound t ht) (norm_nonneg _) hK
  have hC : 0 ≤ K*F*(b-a)^2/c^2 := by positivity
  have hBb (x : ℝ) (hx : x ∈ Icc a b) : ‖B x‖ ≤ K*F*(b-a)^2/c^2 := by
    calc
      _ ≤ (K*F*(b-a)/c^2)*(b-a) := by
        apply norm_primitive_le (by positivity) hx
        intro t ht
        rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
        exact div_le_div₀ (by positivity) (hAb t ht) (sq_pos_of_pos hc)
          (pow_le_pow_left₀ hc.le (hkbound t ht).1 2)
      _ = _ := by ring
  have hBall (x : ℝ) : ‖B x‖ ≤ K*F*(b-a)^2/c^2 := by
    rcases le_or_gt x a with hx | hx
    · simpa only [hBlow x hx, norm_zero] using hC
    rcases le_or_gt b x with hx' | hx'
    · rw [hBhigh x hx']
      exact hBb b ⟨hab, le_rfl⟩
    · exact hBb x ⟨hx.le, hx'.le⟩
  refine ⟨w, w₁, B b, ?_, ?_, hwlow, ?_, ?_, hBall b⟩
  · intro x
    by_cases hx : L < x
    · have hd := (hk x hx).mul (hB x)
      have he : k₁ x * B x + k x * (A x / (k x)^2) = w₁ x := by
        simp only [w₁]
        field_simp [(hkpos x).ne']
      exact he ▸ hd
    · rw [(hwlow x ((le_of_not_gt hx).trans hLa.le)).2]
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt hLa)] with y hy
      exact (hwlow y hy.le).1
  · intro x
    by_cases hx : L < x
    · have hd := ((hk₁ x hx).mul (hB x)).add ((hA x).div (hk x hx) (hkpos x).ne')
      have he : potential x * k x * B x + k₁ x * (A x / (k x)^2) +
          ((k x * source x) * k x - A x * k₁ x) / (k x)^2 =
          potential x * w x + source x := by
        simp only [w]
        field_simp [(hkpos x).ne']
        <;> ring
      exact he ▸ hd
    · have hx' := (le_of_not_gt hx).trans_lt hLa
      rw [(hwlow x hx'.le).1, hsupport x (fun h => hx'.not_ge h.1.le), mul_zero, add_zero]
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hx'] with y hy
      exact (hwlow y hy.le).2
  · intro x hx
    simp [w, w₁, hAhigh x hx, hBhigh x hx, mul_comm]
  · intro x
    change ‖k x * B x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hkpos x).le]
    exact mul_le_mul_of_nonneg_left (hBall x) (hkpos x).le
end H1Spectrum
end
/- H1S1RealWhittaker -/
section
open MeasureTheory Real
namespace H1Spectrum
open H1Head.Spectrum
noncomputable def realWhittaker (τ u : ℝ) : ℝ := radialBesselSolution (realBesselK τ) (2*π) u
noncomputable def realWhittakerFirst (τ u : ℝ) : ℝ :=
  radialBesselFirst (realBesselK τ) (hyperbolicBesselMoment (fun t => cosh (τ*t)) 1) (2*π) u
theorem realWhittaker_pos {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) : 0 < realWhittaker τ u :=
  mul_pos (sqrt_pos.2 hu) (realBesselK_pos hτ (by positivity))
theorem continuousAt_realWhittaker {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => realWhittaker q.1 q.2) p := by
  let g (q : ℝ × ℝ) := (q.1,2*π*q.2)
  have ha : ContinuousAt g p := by dsimp [g]; fun_prop
  have hb : ContinuousAt (fun q : ℝ × ℝ => realBesselK q.1 q.2) (g p) :=
    continuousAt_realBesselK (by dsimp [g]; positivity)
  exact (continuous_sqrt.comp continuous_snd).continuousAt.mul
    (hb.comp (f := g) ha)
theorem realWhittaker_derivatives {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) :
    HasDerivAt (realWhittaker τ) (realWhittakerFirst τ u) u ∧
      HasDerivAt (realWhittakerFirst τ)
        (((2*π)^2-(1/4-τ^2)/u^2)*realWhittaker τ u) u := by
  let K₁ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 1
  let K₂ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 2
  have h₁ (z : ℝ) (hz : 0 < z) : HasDerivAt (realBesselK τ) (K₁ z) z :=
    realBesselK_hasDerivAt hτ hz
  have h₂ (z : ℝ) (hz : 0 < z) : HasDerivAt K₁ (K₂ z) z :=
    hyperbolicBesselMoment_hasDerivAt (g := fun t => cosh (τ*t)) (by fun_prop) hτ
      (fun t ht => cosh_order_norm_bound (by rw [abs_of_nonneg hτ]) ht) hz 1
  obtain ⟨hd,hd',eq⟩ := radialBessel_solution_ode (a := 2*π) (by positivity) hu h₁ h₂
    (fun z hz => realBesselK_ode hτ hz)
  refine ⟨hd, ?_⟩
  change -u^2*radialBesselSecond (realBesselK τ) K₁ K₂ (2*π) u + (2*π*u)^2*realWhittaker τ u =
    (1/4-τ^2)*realWhittaker τ u at eq
  have hcalc : radialBesselSecond (realBesselK τ) K₁ K₂ (2*π) u =
      ((2*π)^2-(1/4-τ^2)/u^2)*realWhittaker τ u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu.ne')
    calc
      _ = (2*π*u)^2*realWhittaker τ u-(1/4-τ^2)*realWhittaker τ u := by linarith only [eq]
      _ = _ := by field_simp [hu.ne']
  exact hcalc ▸ hd'
theorem realWhittaker_scaled_lower {τ u B Y : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u)
    (hY : 1 ≤ Y) (hB : u ≤ B/Y) :
    sqrt u*(exp (-(2*π*B*exp 1))/2)*Y^τ ≤ realWhittaker τ u := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hz : 0 < 2*π*(Y*u) := by positivity
  have hfun (x : ℝ) : H1Head.Spectrum.realBesselK τ x = H1.ShortC2.besselKReal τ x := by
    unfold H1Head.Spectrum.realBesselK H1.ShortC2.besselKReal
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      change exp (-(x*cosh v))*cosh (τ*v) = exp (-x*cosh v)*cosh (τ*v)
      rw [neg_mul]
  have harg : 2*π*(Y*u)/Y = 2*π*u := by field_simp
  have hlo := H1.ShortC2.besselKReal_scaled_lower hτ hz hY
  rw [harg, ← hfun] at hlo
  have hBu : Y*u ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ hY₀).1 hB
  change _ ≤ sqrt u*H1Head.Spectrum.realBesselK τ (2*π*u)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hlo) (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hY₀.le _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [neg_mul]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBu (by positivity)) (exp_pos _).le
theorem realWhittaker_exp_bound {B : ℝ} (hB : 0 ≤ B) : ∃ C > 0,
    ∀ τ ∈ Set.Icc 0 B, ∀ u ≥ 1,
      ‖realWhittaker τ u‖ + ‖realWhittakerFirst τ u‖ ≤ C*exp (-u) := by
  obtain ⟨C₀,hC₀,h₀⟩ := hyperbolicBesselMoment_high_bound 0 hB
  obtain ⟨C₁,hC₁,h₁⟩ := hyperbolicBesselMoment_high_bound 1 hB
  let a := 2*π
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : 2 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three]
  refine ⟨2*C₀+a*C₁, by positivity, fun τ hτ u hu => ?_⟩
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hz : 1 ≤ a*u := hu.trans (le_mul_of_one_le_left hu₀ (by linarith))
  have hg : Measurable (fun t : ℝ => cosh (τ*t)) := by fun_prop
  have hb (t : ℝ) (ht : 0 ≤ t) : ‖cosh (τ*t)‖ ≤ exp (B*t) :=
    cosh_order_norm_bound (by rw [abs_of_nonneg hτ.1]; exact hτ.2) ht
  let K := realBesselK τ
  let K₁ := hyperbolicBesselMoment (fun t => cosh (τ*t)) 1
  have hK : ‖K (a*u)‖ ≤ C₀*exp (-(a*u)) := by
    rw [show K = _ from realBesselK_eq_moment τ]
    exact h₀ hg hb _ hz
  have hK₁ : ‖K₁ (a*u)‖ ≤ C₁*exp (-(a*u)) := h₁ hg hb _ hz
  have hroot : sqrt u ≤ u := sqrt_le_self_iff.mpr (Or.inr hu)
  have hroot₁ : 1 ≤ sqrt u := by simpa only [sqrt_one] using sqrt_le_sqrt hu
  have hinv : (2*sqrt u)⁻¹ ≤ u := by
    rw [← one_div]
    exact ((div_le_one (by positivity : 0 < 2*sqrt u)).2 (by linarith)).trans hu
  have hex : u*exp (-(a*u)) ≤ exp (-u) := calc
    _ ≤ exp u*exp (-(a*u)) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp u]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₂) hu₀])
  have hval : ‖realWhittaker τ u‖ ≤ C₀*exp (-u) := calc
    _ = sqrt u * ‖K (a*u)‖ := by
      change ‖sqrt u*K (a*u)‖ = _
      rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
    _ ≤ sqrt u*(C₀*exp (-(a*u))) := mul_le_mul_of_nonneg_left hK (sqrt_nonneg _)
    _ ≤ C₀*(u*exp (-(a*u))) := by
      rw [mul_left_comm C₀]
      exact mul_le_mul_of_nonneg_right hroot (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hex hC₀.le
  have hfirst : ‖realWhittakerFirst τ u‖ ≤ (C₀+a*C₁)*exp (-u) := calc
    _ ≤ (2*sqrt u)⁻¹ * ‖K (a*u)‖ + (a*sqrt u)*‖K₁ (a*u)‖ := by
      change ‖(2*sqrt u)⁻¹*K (a*u) + (a*sqrt u)*K₁ (a*u)‖ ≤ _
      simpa only [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2*sqrt u)⁻¹),
        Real.norm_of_nonneg (mul_nonneg ha.le (sqrt_nonneg u))] using norm_add_le
          ((2*sqrt u)⁻¹*K (a*u)) ((a*sqrt u)*K₁ (a*u))
    _ ≤ u*(C₀*exp (-(a*u)))+(a*u)*(C₁*exp (-(a*u))) :=
      add_le_add (mul_le_mul hinv hK (norm_nonneg _) hu₀)
        (mul_le_mul (mul_le_mul_of_nonneg_left hroot ha.le) hK₁ (norm_nonneg _) (mul_nonneg ha.le hu₀))
    _ = (C₀+a*C₁)*(u*exp (-(a*u))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
  calc
    _ ≤ C₀*exp (-u)+(C₀+a*C₁)*exp (-u) := add_le_add hval hfirst
    _ = _ := by ring
end H1Spectrum
end
/- H1CSpectralMeasure -/
section
open scoped InnerProductSpace CompactlySupported
open CompactlySupportedContinuousMap MeasureTheory
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def spectralFunctional (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    C_c(spectrum ℝ T, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪v, cfcHom hT f.toContinuousMap v⟫_ℂ).re
      map_add' := fun f g => by
        change (⟪v, cfcHom hT (f.toContinuousMap + g.toContinuousMap) v⟫_ℂ).re = _
        rw [map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun a f => by
        change (⟪v, cfcHom hT (a • f.toContinuousMap) v⟫_ℂ).re = _
        rw [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right_eq_smul]
        simp only [Complex.smul_re, RingHom.id_apply] }
    (by
      intro f hf
      change 0 ≤ (⟪v, cfcHom hT f.toContinuousMap v⟫_ℂ).re
      let g : C(spectrum ℝ T, ℝ) :=
        ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
      have hsq : g * g = f.toContinuousMap := by
        ext x
        exact Real.mul_self_sqrt (hf x)
      rw [← hsq, map_mul]
      change 0 ≤ (⟪v, cfcHom hT g (cfcHom hT g v)⟫_ℂ).re
      rw [← (cfcHom hT g).adjoint_inner_left, (cfcHom_predicate (R := ℝ) hT g).adjoint_eq]
      exact (sq_nonneg ‖cfcHom hT g v‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) _))
noncomputable def spectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    Measure (spectrum ℝ T) :=
  RealRMK.rieszMeasure (spectralFunctional T hT v)
instance (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (spectralMeasure T hT v).Regular :=
  RealRMK.regular_rieszMeasure _
theorem integral_spectralMeasure (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : C(spectrum ℝ T, ℝ)) :
    ∫ x, f x ∂(spectralMeasure T hT v) = (⟪v, cfcHom hT f v⟫_ℂ).re := by
  exact RealRMK.integral_rieszMeasure (spectralFunctional T hT v)
    (continuousMapEquiv f)
theorem norm_multiplier_sq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H)
    (f : C(spectrum ℝ T, ℝ)) :
    ∫ x, (f x)^2 ∂(spectralMeasure T hT v) = ‖cfcHom hT f v‖^2 := by
  change ∫ x, (f ^ 2) x ∂(spectralMeasure T hT v) = _
  rw [integral_spectralMeasure, pow_two, map_mul]
  change (⟪v, cfcHom hT f (cfcHom hT f v)⟫_ℂ).re = _
  rw [← (cfcHom hT f).adjoint_inner_left, (cfcHom_predicate (R := ℝ) hT f).adjoint_eq]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
theorem spectralMeasure_mass (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) :
    (spectralMeasure T hT v).real Set.univ = ‖v‖^2 := by
  have h : (spectralMeasure T hT v).real Set.univ = (⟪v, v⟫_ℂ).re := by
    simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, map_one,
      ContinuousLinearMap.one_apply] using
      integral_spectralMeasure T hT v (1 : C(spectrum ℝ T, ℝ))
  exact h.trans (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
end H1Spectrum
end
/- H1CSpectralBandComparison -/
section
open Filter MeasureTheory Topology
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem norm_cutoff_le_of_pointwise (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f g : C(spectrum ℝ T, ℝ)) (v : H) {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ x, |f x| ≤ B * |g x|) :
    ‖cfcHom hT f v‖ ≤ B * ‖cfcHom hT g v‖ := by
  let μ := spectralMeasure T hT v
  have hf : Integrable (fun x => (f x)^2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun x => (g x)^2) μ :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ x, (f x)^2 ≤ B^2 * (g x)^2 := by
    intro x
    calc
      (f x)^2 = |f x|^2 := (sq_abs _).symm
      _ ≤ (B * |g x|)^2 := pow_le_pow_left₀ (abs_nonneg _) (hpoint x) 2
      _ = B^2 * (g x)^2 := by rw [mul_pow, sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  calc
    ‖cfcHom hT f v‖^2 = ∫ x, (f x)^2 ∂μ := (norm_multiplier_sq T hT v f).symm
    _ ≤ ∫ x, B^2 * (g x)^2 ∂μ :=
      integral_mono hf (hg.const_mul _) hsq
    _ = (B * ‖cfcHom hT g v‖)^2 := by
      rw [integral_const_mul, norm_multiplier_sq, mul_pow]
theorem cutoff_vanish_of_radial_growth (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (cutoff : C(spectrum ℝ T, ℝ)) (v : H)
    (P : ℝ → H) (m : ℝ → C(spectrum ℝ T, ℝ))
    {α β c C : ℝ} (hc : 0 < c) (hα : β < α)
    (hmult : ∀ Y : ℝ, 1 ≤ Y →
      cfcHom hT cutoff (P Y) = cfcHom hT (cutoff * m Y) v)
    (hlower : ∀ Y : ℝ, 1 ≤ Y → ∀ x, cutoff x ≠ 0 → c * Y ^ α ≤ |m Y x|)
    (hgrowth : ∀ Y : ℝ, 1 ≤ Y → ‖P Y‖ ≤ C * Y ^ β) :
    cfcHom hT cutoff v = 0 := by
  have hbound (Y : ℝ) (hY : 1 ≤ Y) :
      ‖cfcHom hT cutoff v‖ ≤ (‖cutoff‖ * C / c) * Y ^ (β - α) := by
    have hY₀ : 0 < Y := zero_lt_one.trans_le hY
    have hd : 0 < c * Y ^ α := mul_pos hc (Real.rpow_pos_of_pos hY₀ _)
    have hcompare : ∀ x, |cutoff x| ≤ (1 / (c * Y ^ α)) * |(cutoff * m Y) x| := by
      intro x
      by_cases hx : cutoff x = 0
      · simp [hx]
      · rw [ContinuousMap.mul_apply, abs_mul, one_div, ← div_eq_inv_mul]
        exact (le_div_iff₀ hd).2
          (mul_le_mul_of_nonneg_left (hlower Y hY x hx) (abs_nonneg _))
    have hoperator : ‖cfcHom hT cutoff (P Y)‖ ≤ ‖cutoff‖ * ‖P Y‖ := by
      simpa only [norm_cfcHom T cutoff hT] using (cfcHom hT cutoff).le_opNorm (P Y)
    have hB : 0 ≤ 1 / (c * Y ^ α) := one_div_nonneg.mpr hd.le
    calc
      ‖cfcHom hT cutoff v‖ ≤ (1 / (c * Y ^ α)) * ‖cfcHom hT (cutoff * m Y) v‖ :=
        norm_cutoff_le_of_pointwise T hT cutoff (cutoff * m Y) v hB hcompare
      _ ≤ (1 / (c * Y ^ α)) * (‖cutoff‖ * (C * Y ^ β)) := by
        rw [← hmult Y hY]
        exact mul_le_mul_of_nonneg_left
          (hoperator.trans (mul_le_mul_of_nonneg_left (hgrowth Y hY) (norm_nonneg _))) hB
      _ = _ := by
        rw [Real.rpow_sub hY₀]
        field_simp [hc.ne', (Real.rpow_pos_of_pos hY₀ α).ne']
        <;> ring
  have hr : Tendsto (fun Y : ℝ => Y ^ (β - α)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hα)
  have hlim : Tendsto (fun Y : ℝ => (‖cutoff‖ * C / c) * Y ^ (β - α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hr
  have hzero : ‖cfcHom hT cutoff v‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim ((eventually_ge_atTop 1).mono hbound)
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
end H1Spectrum
end
/- H1S1ExceptionalBand -/
section
namespace H1Spectrum
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def resolventBesselOrder (r : ℝ) : ℝ := Real.sqrt (5/4 - (max r (1/2))⁻¹)
theorem continuous_resolventBesselOrder : Continuous resolventBesselOrder := by
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub ((continuous_id.max continuous_const).inv₀
    (fun r => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right r _)).ne'))
theorem resolventBesselOrder_le_fourth {r : ℝ} (hr : r ≤ 16/19) :
    resolventBesselOrder r ≤ 1/4 := by
  have hr' : max r (1/2) ≤ 16/19 := max_le hr (by norm_num)
  have hpos : 0 < max r (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hrec : (19/16 : ℝ) ≤ (max r (1/2))⁻¹ := by
    simpa only [one_div, inv_div] using (one_div_le_one_div_of_le hpos hr')
  unfold resolventBesselOrder
  calc
    _ ≤ Real.sqrt (1/16) := Real.sqrt_le_sqrt (by linarith)
    _ = 1/4 := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)).1
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
def exceptionalCutoffWeight (T : H →L[ℂ] H) (cutoff : C(spectrum ℝ T, ℝ))
    (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ T, ℝ) :=
  cutoff * ⟨fun r => Y ^ resolventBesselOrder (r : ℝ),
    continuous_const.rpow (continuous_resolventBesselOrder.comp continuous_subtype_val)
      (fun _ => Or.inl hY.ne')⟩
theorem exceptional_single_level_le (E : ℝ → ℝ) {t C Y : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hY : 1 ≤ Y)
    (hbase : ∀ Z : ℝ, 1 ≤ Z → E Z ≤ C*(1+t*Z))
    (hAmp : ∀ Z : ℝ, 1 ≤ Z → Z ≤ Y → E Y ≤ Real.sqrt (Y/Z)*E Z) :
    E Y ≤ 2*C*(1+Real.sqrt (t*Y))*(1+Real.sqrt t) := by
  have hbig : Real.sqrt (t*Y) ≤ (1+Real.sqrt (t*Y))*(1+Real.sqrt t) := by
    calc
      _ ≤ 1 + Real.sqrt (t*Y) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg t])
  by_cases ht₁ : 1 ≤ t
  · have hbound : Real.sqrt Y*(1+t) ≤ (1+Real.sqrt (t*Y))*(1+Real.sqrt t) := by
      have hst : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht₁
      have hprod : Real.sqrt (t*Y) = Real.sqrt t*Real.sqrt Y := Real.sqrt_mul ht.le _
      calc
        _ ≤ Real.sqrt Y*(Real.sqrt t+t) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = Real.sqrt Y*(Real.sqrt t+(Real.sqrt t)^2) :=
          congrArg (fun a => Real.sqrt Y*(Real.sqrt t+a)) (Real.sq_sqrt ht.le).symm
        _ = Real.sqrt (t*Y)*(1+Real.sqrt t) := by rw [hprod]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      E Y ≤ Real.sqrt (Y/1) * E 1 := hAmp 1 le_rfl hY
      _ ≤ Real.sqrt (Y/1) * (C*(1+t*1)) := mul_le_mul_of_nonneg_left (hbase 1 le_rfl) (by positivity)
      _ = C*(Real.sqrt Y*(1+t)) := by rw [div_one, mul_one]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hbound hC
        have hp : 0 ≤ C*(1+Real.sqrt (t*Y))*(1+Real.sqrt t) := by positivity
        linarith
  · have hZ : 1 ≤ 1/t := (le_div_iff₀ ht).2 (by linarith)
    by_cases hlarge : 1/t ≤ Y
    · have hEq : Y/(1/t) = t*Y := by field_simp
      have hp : t*(1/t) = 1 := by field_simp
      calc
        E Y ≤ Real.sqrt (Y/(1/t))*E (1/t) := hAmp (1/t) hZ hlarge
        _ ≤ Real.sqrt (Y/(1/t))*(C*(1+t*(1/t))) :=
          mul_le_mul_of_nonneg_left (hbase (1/t) hZ) (by positivity)
        _ = 2*C*Real.sqrt (t*Y) := by rw [hEq, hp]; ring
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ 2*C)
    · have hty₁ : t*Y ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) ht.le
        have he : t*(1/t) = 1 := by field_simp
        linarith
      calc
        E Y ≤ C*(1+t*Y) := hbase Y hY
        _ ≤ 2*C := by nlinarith [mul_le_mul_of_nonneg_left hty₁ hC]
        _ ≤ _ := by
          have h₁ : 1 ≤ 1+Real.sqrt (t*Y) := by linarith [Real.sqrt_nonneg (t*Y)]
          have h₂ : 1 ≤ 1+Real.sqrt t := by linarith [Real.sqrt_nonneg t]
          have h : 1 ≤ (1+Real.sqrt (t*Y))*(1+Real.sqrt t) := one_le_mul_of_one_le_of_one_le h₁ h₂
          simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*C)
end
end H1Spectrum
end
/- H1S1ExceptionalRadialCorrector -/
section
open Filter Function MeasureTheory Set Topology
open H1.ShortC2
open scoped InnerProductSpace
namespace H1Spectrum
noncomputable section
private def safeRadius (a u : ℝ) : ℝ := u + Real.smoothTransition (1-u/a)*(a-u)
private theorem safeRadius_eq {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) : safeRadius a u = u := by
  rw [safeRadius, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ ha).2 (by simpa using hu))),
    zero_mul, add_zero]
private theorem safeRadius_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < safeRadius a u := by
  rcases le_or_gt u 0 with hu | hu
  · have h : 1 ≤ 1-u/a := by linarith [div_nonpos_of_nonpos_of_nonneg hu ha.le]
    rw [safeRadius, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]
    exact ha
  · rcases le_or_gt a u with h | h
    · rwa [safeRadius_eq ha h]
    · exact add_pos_of_pos_of_nonneg hu (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h.le))
private theorem safeRadius_smooth (a : ℝ) : ContDiff ℝ 1 (safeRadius a) := by
  unfold safeRadius
  exact contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const a))).mul
    (contDiff_const.sub contDiff_id))
private def clampedWhittaker (a r u : ℝ) : ℝ :=
  realWhittaker (resolventBesselOrder r) (safeRadius (a/2) u)
private theorem clampedWhittaker_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun p : ℝ × ℝ => clampedWhittaker a p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  let g (x : ℝ × ℝ) := (resolventBesselOrder x.1, safeRadius (a/2) x.2)
  have hg : Continuous g := (continuous_resolventBesselOrder.comp continuous_fst).prodMk
    ((safeRadius_smooth (a/2)).continuous.comp continuous_snd)
  have hk : ContinuousAt (fun z : ℝ × ℝ => realWhittaker z.1 z.2) (g p) :=
    continuousAt_realWhittaker (safeRadius_pos (half_pos ha) _)
  exact hk.comp (f := g) hg.continuousAt
private theorem clampedWhittaker_eq {a u : ℝ} (ha : 0 < a) (h : a/2 ≤ u) (r : ℝ) :
    clampedWhittaker a r u = realWhittaker (resolventBesselOrder r) u := by
  rw [clampedWhittaker,safeRadius_eq (half_pos ha) h]
private theorem clampedWhittaker_pos {a : ℝ} (ha : 0 < a) (r u : ℝ) :
    0 < clampedWhittaker a r u :=
  realWhittaker_pos (Real.sqrt_nonneg _) (safeRadius_pos (half_pos ha) _)
private theorem resolventOrder_on_exceptional {r : ℝ} (hr : r ∈ Icc (4/5:ℝ) 1) :
    resolventBesselOrder r ∈ Icc (0:ℝ) (1/2) ∧ 1/4 - (resolventBesselOrder r)^2 = r⁻¹-1 := by
  have hr₀ : 0 < r := (by norm_num : (0:ℝ)<4/5).trans_le hr.1
  have hmax : max r (1/2) = r := max_eq_left (by linarith only [hr.1])
  have hhi : r⁻¹ ≤ (5:ℝ)/4 := by
    rw [← one_div, div_le_iff₀ hr₀]
    linarith only [hr.1]
  have hlo : 1 ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr₀, one_mul]
    exact hr.2
  have hs : (resolventBesselOrder r)^2 = 5/4-r⁻¹ := by
    rw [resolventBesselOrder, hmax, Real.sq_sqrt (by linarith)]
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, by rw [hs]; ring⟩
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
  change (resolventBesselOrder r)^2 ≤ (1/2:ℝ)^2
  rw [hs]
  linarith only [hlo]
def exceptionalRadialMoment (a b : ℝ) (φ : RealRadialTest a) (r : ℝ) : ℝ :=
  ∫ u in a..b, clampedWhittaker a r u * φ.toFun u / (safeRadius (a/2) u)^2
theorem exceptionalRadialMoment_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (φ : RealRadialTest a) (r : ℝ) :
    exceptionalRadialMoment a b φ r =
      ∫ u in a..b, realWhittaker (resolventBesselOrder r) u * φ.toFun u/u^2 := by
  unfold exceptionalRadialMoment
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro u hu
  have h : a/2 ≤ u := (by linarith : a/2 ≤ a).trans hu.1
  dsimp only
  rw [clampedWhittaker_eq ha h, safeRadius_eq (half_pos ha) h]
private theorem momentIntegrand_continuous {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a) :
    Continuous (fun p : ℝ × ℝ => clampedWhittaker a p.1 p.2 * φ.toFun p.2 /
        (safeRadius (a/2) p.2)^2) :=
  ((clampedWhittaker_continuous ha).mul (φ.smooth.continuous.comp continuous_snd)).div
    (((safeRadius_smooth _).continuous.comp continuous_snd).pow 2)
      (fun p => pow_ne_zero _ (safeRadius_pos (half_pos ha) p.2).ne')
theorem exceptionalRadialMoment_continuous {a b : ℝ} (ha : 0 < a) (φ : RealRadialTest a) :
    Continuous (exceptionalRadialMoment a b φ) := by
  let f (r u : ℝ) := clampedWhittaker a r u * φ.toFun u / (safeRadius (a/2) u)^2
  have hf : Continuous (uncurry f) := momentIntegrand_continuous ha φ
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf a b
theorem exceptionalRadialMoment_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (φ : RealRadialTest a)
    (hφ : ∀ u, 0 ≤ φ.toFun u) (hφ₀ : ∃ u ∈ Icc a b, 0 < φ.toFun u) (r : ℝ) :
    0 < exceptionalRadialMoment a b φ r := by
  have h := (momentIntegrand_continuous ha φ).comp (continuous_const.prodMk continuous_id :
    Continuous (fun u : ℝ => (r,u)))
  apply intervalIntegral.integral_pos hab h.continuousOn
  · intro u _
    exact div_nonneg (mul_nonneg (clampedWhittaker_pos ha r u).le (hφ u)) (sq_nonneg _)
  · obtain ⟨u,hu,hpos⟩ := hφ₀
    exact ⟨u,hu,div_pos (mul_pos (clampedWhittaker_pos ha r u) hpos)
      (sq_pos_of_pos (safeRadius_pos (half_pos ha) u))⟩
def exceptionalRadialMultiplier {a b : ℝ} (ha : 0 < a) (hab : a < b) (φ φ₀ : RealRadialTest a)
    (hφ₀ : ∀ u, 0 ≤ φ₀.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ₀.toFun u) : C(ℝ,ℝ) :=
  ⟨fun r => exceptionalRadialMoment a b φ r / exceptionalRadialMoment a b φ₀ r,
    (exceptionalRadialMoment_continuous ha φ).div (exceptionalRadialMoment_continuous ha φ₀)
      (fun r => (exceptionalRadialMoment_pos ha hab φ₀ hφ₀ hφpos r).ne')⟩
theorem exists_exceptional_radial_corrector {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (φ φ₀ : RealRadialTest a)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0)
    (hφ₀ : ∀ u, 0 ≤ φ₀.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ₀.toFun u) :
    let T := poincareResolvent q
    let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
    ∃ W ≥ 0, ∀ r : ℝ, ∃ z : PoincareSpectralSpace q, r ∈ Icc (4/5:ℝ) 1 →
      ‖z‖ ≤ W ∧ T (r⁻¹ • z + (φ.vector ha hq hn - m r • φ₀.vector ha hq hn)) = z := by
  let T := poincareResolvent q
  let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
  let k := clampedWhittaker a
  let band := Icc (4/5:ℝ) 1
  let ρ := safeRadius (a/2)
  let f (r : ℝ) := φ.sub (φ₀.smul (m r))
  let g (r u : ℝ) := -(f r).toFun u/(ρ u)^2
  have hρ (u : ℝ) : 0 < ρ u := safeRadius_pos (half_pos ha) _
  have hρid (u : ℝ) (hu : a/2 ≤ u) : ρ u = u := safeRadius_eq (half_pos ha) hu
  have hρC : ContDiff ℝ 1 ρ := safeRadius_smooth _
  have hkC : Continuous (uncurry k) := clampedWhittaker_continuous ha
  have hfval (r u : ℝ) : (f r).toFun u = φ.toFun u - m r*φ₀.toFun u := by
    simp only [f, RealRadialTest.sub_apply, RealRadialTest.smul]
  have hG : Continuous (uncurry g) := by
    have hcont : Continuous (fun p : ℝ × ℝ => -(φ.toFun p.2 - m p.1 * φ₀.toFun p.2)) :=
      ((φ.smooth.continuous.comp continuous_snd).sub
        ((m.continuous.comp continuous_fst).mul (φ₀.smooth.continuous.comp continuous_snd))).neg
    have hd : Continuous (fun p : ℝ × ℝ => (ρ p.2)^2) := (hρC.continuous.comp continuous_snd).pow 2
    change Continuous (fun p : ℝ × ℝ => -(f p.1).toFun p.2/(ρ p.2)^2)
    simp only [hfval]
    exact hcont.div hd (fun p => pow_ne_zero _ (hρ p.2).ne')
  have hSupp (r u : ℝ) (hu : u ∉ Ioo a b) : (f r).toFun u = 0 := by
    simp only [f, RealRadialTest.sub_apply]
    change φ.toFun u - m r*φ₀.toFun u = 0
    rw [(hs u hu).1, (hs u hu).2, mul_zero, sub_zero]
  have hGSupp (r u : ℝ) (hu : u ∉ Ioo a b) : g r u = 0 := by
    simp only [g, hSupp r u hu, neg_zero, zero_div]
  let box := band ×ˢ Icc a b
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hne : box.Nonempty := ⟨(1,a), ⟨by norm_num, le_rfl⟩, ⟨le_rfl, hab.le⟩⟩
  obtain ⟨p,hp,hMin⟩ := hbox.exists_isMinOn hne hkC.continuousOn
  let c := k p.1 p.2
  have hc : 0 < c := clampedWhittaker_pos ha _ _
  obtain ⟨F₀,hF₀⟩ := hbox.exists_bound_of_continuousOn hG.continuousOn
  let F := max 0 F₀
  have hF : 0 ≤ F := le_max_left _ _
  obtain ⟨C,hC,hHigh⟩ := realWhittaker_exp_bound (B := 1/2) (by norm_num)
  obtain ⟨K₀,hK₀⟩ := hbox.exists_bound_of_continuousOn hkC.continuousOn
  let K := max C K₀
  have hK : 0 ≤ K := hC.le.trans (le_max_left _ _)
  have hkBox (r : ℝ) (hr : r ∈ band) (u : ℝ) (hu : u ∈ Icc a b) : c ≤ k r u ∧ k r u ≤ K :=
    ⟨hMin (show (r,u) ∈ box from ⟨hr,hu⟩),
      (le_abs_self _).trans ((hK₀ (r,u) ⟨hr,hu⟩).trans (le_max_right _ _))⟩
  have hKall (r : ℝ) (hr : r ∈ band) (u : ℝ) (hu : a ≤ u) : k r u ≤ K := by
    rcases le_or_gt u b with h | h
    · exact (hkBox r hr u ⟨hu,h⟩).2
    · change clampedWhittaker a r u ≤ K
      rw [clampedWhittaker_eq ha ((by linarith : a/2 ≤ a).trans hu)]
      calc
        _ ≤ ‖realWhittaker (resolventBesselOrder r) u‖ := le_abs_self _
        _ ≤ C*Real.exp (-u) := (le_add_of_nonneg_right (norm_nonneg _)).trans
          (hHigh _ (resolventOrder_on_exceptional hr).1 u (hb.trans h.le))
        _ ≤ C := mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2 (by linarith))
        _ ≤ K := le_max_left _ _
  let D := K*F*(b-a)^2/c^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let A := a/(n.natAbs:ℝ)
  let B := max 1 A⁻¹
  let M : ℕ := (⌊B/(A*q)⌋₊+1)*(⌈2*B⌉₊+1)
  let W := Real.sqrt ((M:ℝ)/a)*(K*D)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hsolution (r : ℝ) : ∃ z : PoincareSpectralSpace q, r ∈ band →
      ‖z‖ ≤ W ∧ T (r⁻¹ • z + (φ.vector ha hq hn - m r • φ₀.vector ha hq hn)) = z := by
    by_cases hr : r ∈ band
    · let lam := r⁻¹-1
      let p (u : ℝ) := (2*Real.pi)^2-lam/(ρ u)^2
      let k₁ := realWhittakerFirst (resolventBesselOrder r)
      have hpC : ContDiff ℝ 1 p := contDiff_const.sub
        (contDiff_const.div (hρC.pow 2) (fun u => pow_ne_zero _ (hρ u).ne'))
      have hk₁ (u : ℝ) (hu : a/2 < u) : HasDerivAt (k r) (k₁ u) u := by
        have hd := (realWhittaker_derivatives (τ := resolventBesselOrder r)
          (Real.sqrt_nonneg _) ((half_pos ha).trans hu)).1
        apply hd.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hu] with y hy
        exact clampedWhittaker_eq ha hy.le r
      have hk₂ (u : ℝ) (hu : a/2 < u) : HasDerivAt k₁ (p u*k r u) u := by
        change HasDerivAt k₁ (((2*Real.pi)^2-(r⁻¹-1)/(ρ u)^2)*clampedWhittaker a r u) u
        rw [hρid u hu.le, clampedWhittaker_eq ha hu.le, ← (resolventOrder_on_exceptional hr).2]
        exact (realWhittaker_derivatives (Real.sqrt_nonneg _) ((half_pos ha).trans hu)).2
      have hmφ := (momentIntegrand_continuous ha φ).comp (continuous_const.prodMk continuous_id :
        Continuous (fun u : ℝ => (r,u)))
      have hmφ₀ := (momentIntegrand_continuous ha φ₀).comp (continuous_const.prodMk continuous_id :
        Continuous (fun u : ℝ => (r,u)))
      have hmom : (∫ u in a..b, k r u * g r u) = 0 := by
        let v (u : ℝ) := clampedWhittaker a r u * φ.toFun u / (ρ u)^2
        let v₀ (u : ℝ) := clampedWhittaker a r u * φ₀.toFun u / (ρ u)^2
        have hv (u : ℝ) : k r u*g r u = m r*v₀ u-v u := by
          simp only [k,g,f,RealRadialTest.sub_apply,RealRadialTest.smul,v,v₀,div_eq_mul_inv]
          ring
        simp_rw [hv]
        have hsInt : (∫ u in a..b, m r*v₀ u-v u) =
            (∫ u in a..b, m r*v₀ u) - (∫ u in a..b, v u) :=
          intervalIntegral.integral_sub ((hmφ₀.const_mul (m r)).intervalIntegrable _ _)
            (hmφ.intervalIntegrable _ _)
        rw [hsInt, intervalIntegral.integral_const_mul]
        change exceptionalRadialMoment a b φ r / exceptionalRadialMoment a b φ₀ r *
          exceptionalRadialMoment a b φ₀ r - exceptionalRadialMoment a b φ r = 0
        rw [div_mul_cancel₀ _ (exceptionalRadialMoment_pos ha hab φ₀ hφ₀ hφpos r).ne', sub_self]
      have hG₁ : ContDiff ℝ 1 (g r) := ((f r).smooth.neg).div (hρC.pow 2)
        (fun u => pow_ne_zero _ (hρ u).ne')
      obtain ⟨w,w₁,d,hw,hw₁,hleft,hright,hwbd,hd⟩ := radial_source_one_moment
        (show a/2 < a by linarith) hab.le (hkC.comp (continuous_const.prodMk continuous_id))
        (clampedWhittaker_pos ha r) hG₁.continuous (hGSupp r) hk₁ hk₂ hmom hc hK hF
        (hkBox r hr) (fun u hu => (hF₀ (r,u) ⟨hr,hu⟩).trans (le_max_right _ _))
      let w₂ (u : ℝ) := p u*w u+g r u
      have hwC : ContDiff ℝ 1 w := by
        apply contDiff_one_iff_deriv.2
        exact ⟨fun u => (hw u).differentiableAt,
          (show deriv w = w₁ from funext fun u => (hw u).deriv) ▸
            (continuous_iff_continuousAt.2 fun u => (hw₁ u).continuousAt)⟩
      have hw₂C : ContDiff ℝ 1 w₂ := (hpC.mul hwC).add hG₁
      have hleft' (u : ℝ) (hu : u ≤ a) : w u = 0 ∧ w₁ u = 0 ∧ w₂ u = 0 := by
        obtain ⟨h₀,h₁⟩ := hleft u hu
        exact ⟨h₀,h₁,by simp only [w₂,h₀,mul_zero,hGSupp r u (fun h => h.1.not_ge hu),add_zero]⟩
      have hwbd' (u : ℝ) : ‖w u‖ ≤ K*D := by
        rcases le_or_gt u a with hu | hu
        · rw [(hleft u hu).1, norm_zero]
          exact mul_nonneg hK hD
        · exact (hwbd u).trans (mul_le_mul_of_nonneg_right (hKall r hr u hu.le) hD)
      have hdec (u : ℝ) (hu : b ≤ u) : ‖w u‖+‖w₁ u‖ ≤ C*D*Real.exp (-u) := by
        obtain ⟨h₀,h₁⟩ := hright u hu
        change w u = d*clampedWhittaker a r u at h₀
        rw [h₀,h₁,clampedWhittaker_eq ha ((by linarith : a/2 ≤ a).trans (hab.le.trans hu)),
          norm_mul,norm_mul,←mul_add]
        have hh := hHigh _ (resolventOrder_on_exceptional hr).1 u (hb.trans hu)
        calc
          _ ≤ D*(C*Real.exp (-u)) := mul_le_mul hd hh (by positivity) hD
          _ = _ := by ring
      have hEq (u : ℝ) : -u^2*w₂ u + ((2*Real.pi*u)^2-lam)*w u = (f r).toFun u := by
        rcases le_or_gt u a with hu | hu
        · rw [(hleft' u hu).1, (hleft' u hu).2.2, mul_zero, mul_zero, add_zero,
            hSupp r u (fun h => h.1.not_ge hu)]
        · simp only [w₂,p,g]
          rw [hρid u ((by linarith : a/2 ≤ a).trans hu.le)]
          field_simp [((ha.trans hu).ne')]
          <;> ring
      obtain ⟨z,hz,hTz⟩ := exists_radial_resolvent_of_decaying_solution hq hn ha hab (f r)
        (mul_nonneg hC.le hD) (mul_nonneg hK hD) hw₂C hw hw₁ hleft'
        (fun u hu => hSupp r u (fun h => h.2.not_ge hu)) hwbd' hdec hEq
      refine ⟨z, fun _ => ⟨hz, ?_⟩⟩
      simp only [f, RealRadialTest.vector_sub, RealRadialTest.vector_smul] at hTz
      have h₁ : 1+lam = r⁻¹ := by dsimp [lam]; ring
      rwa [h₁] at hTz
    · exact ⟨0, fun h => False.elim (hr h)⟩
  exact ⟨W,hW,hsolution⟩
end
end H1Spectrum
end
/- H1CSpectralLocalization -/
section
open scoped InnerProductSpace
open MeasureTheory
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem sum_norm_multiplier_sq_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (f : ι → C(spectrum ℝ T, ℝ))
    {B : ℝ} (hpoint : ∀ x, ∑ i ∈ s, (f i x)^2 ≤ B^2) (v : H) :
    ∑ i ∈ s, ‖cfcHom hT (f i) v‖^2 ≤ B^2 * ‖v‖^2 := by
  let μ := spectralMeasure T hT v
  have hi (i : ι) : Integrable (fun x => (f i x)^2) μ :=
    ((f i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun _ : spectrum ℝ T => B^2) μ :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    ∑ i ∈ s, ‖cfcHom hT (f i) v‖^2 =
        ∫ x, ∑ i ∈ s, (f i x)^2 ∂μ := by
      rw [integral_finsetSum s (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => (norm_multiplier_sq T hT v (f i)).symm
    _ ≤ ∫ _ : spectrum ℝ T, B^2 ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hc (Filter.Eventually.of_forall hpoint)
    _ = B^2 * ‖v‖^2 := by
      rw [integral_const, smul_eq_mul, spectralMeasure_mass, mul_comm]
theorem norm_sum_multipliers_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (f : ι → C(spectrum ℝ T, ℝ)) (v : ι → H)
    {B : ℝ} (hB : 0 ≤ B) (hpoint : ∀ x, ∑ i ∈ s, (f i x)^2 ≤ B^2) :
    ‖∑ i ∈ s, cfcHom hT (f i) (v i)‖ ≤ B * Real.sqrt (∑ i ∈ s, ‖v i‖^2) := by
  let A (i : ι) : H →L[ℂ] H := cfcHom hT (f i)
  let z : H := ∑ i ∈ s, A i (v i)
  let K : ℝ := ∑ i ∈ s, ‖v i‖^2
  change ‖z‖ ≤ B * Real.sqrt K
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    exact mul_nonneg hB (Real.sqrt_nonneg _)
  have hp : 0 < ‖z‖^2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hA (i : ι) : (A i).adjoint = A i :=
    (cfcHom_predicate (R := ℝ) hT (f i)).adjoint_eq
  have hinner : ‖z‖^2 ≤ ∑ i ∈ s, ‖A i z‖ * ‖v i‖ := by
    calc
      ‖z‖^2 = (⟪z, z⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) z
      _ = ∑ i ∈ s, (⟪z, A i (v i)⟫_ℂ).re := by
        change (⟪z, ∑ i ∈ s, A i (v i)⟫_ℂ).re = _
        rw [inner_sum]
        exact map_sum Complex.reCLM (fun i => ⟪z, A i (v i)⟫_ℂ) s
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [← (A i).adjoint_inner_left, hA i]
        exact re_inner_le_norm (𝕜 := ℂ) _ _
  have hsquare : ‖z‖^2 ≤ B^2 * K := by
    have hc := calc
      (‖z‖^2)^2 ≤ (∑ i ∈ s, ‖A i z‖ * ‖v i‖)^2 :=
        pow_le_pow_left₀ (sq_nonneg _) hinner 2
      _ ≤ (∑ i ∈ s, ‖A i z‖^2) * K :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖A i z‖) (fun i => ‖v i‖)
      _ ≤ (B^2 * ‖z‖^2) * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact sum_norm_multiplier_sq_le T hT s f hpoint z
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hc
  calc
    ‖z‖ = Real.sqrt (‖z‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (B^2 * K) := Real.sqrt_le_sqrt hsquare
    _ = B * Real.sqrt K := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
private theorem frozen_multiplier_apply (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (r : ℝ) (v : H) :
    cfcHom hT f (r • v - T v) =
      cfcHom hT (f * (ContinuousMap.const _ r -
        (ContinuousMap.id ℝ).restrict (spectrum ℝ T))) v := by
  rw [map_mul]
  change _ = cfcHom hT f (cfcHom hT (ContinuousMap.const _ r -
    (ContinuousMap.id ℝ).restrict (spectrum ℝ T)) v)
  have hconst : cfcHom hT (ContinuousMap.const (spectrum ℝ T) r) =
      algebraMap ℝ (H →L[ℂ] H) r := (cfcHom hT).commutes r
  have hsub :
      cfcHom hT (ContinuousMap.const _ r - (ContinuousMap.id ℝ).restrict (spectrum ℝ T)) =
        algebraMap ℝ (H →L[ℂ] H) r - T := by
    rw [map_sub, hconst, cfcHom_id (R := ℝ) hT]
  rw [hsub, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.smul_apply]
  rfl
theorem norm_frozen_partition_error (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι) (p : ι → C(spectrum ℝ T, ℝ))
    (f a b : C(spectrum ℝ T, ℝ)) (r a₀ b₀ : ι → ℝ)
    (z u v : H) (w : ι → H)
    {bound : ℝ} (hbnd : 0 ≤ bound)
    (hpart : ∑ i ∈ s, p i = f)
    (hfixed : ∀ i ∈ s, z = a₀ i • u + b₀ i • v + (r i • w i - T (w i)))
    (hoverlap : ∀ x : spectrum ℝ T,
      ∑ i ∈ s, (p i x * (r i - (x : ℝ)))^2 ≤ bound^2) :
    ‖cfcHom hT f z - cfcHom hT (f * a) u - cfcHom hT (f * b) v‖ ≤
      ‖(∑ i ∈ s, a₀ i • p i) - f * a‖ * ‖u‖ +
      ‖(∑ i ∈ s, b₀ i • p i) - f * b‖ * ‖v‖ +
      bound * Real.sqrt (∑ i ∈ s, ‖w i‖^2) := by
  let err (i : ι) : C(spectrum ℝ T, ℝ) :=
    p i * (ContinuousMap.const _ (r i) - (ContinuousMap.id ℝ).restrict (spectrum ℝ T))
  let aApprox : C(spectrum ℝ T, ℝ) := ∑ i ∈ s, a₀ i • p i
  let bApprox : C(spectrum ℝ T, ℝ) := ∑ i ∈ s, b₀ i • p i
  let remainder : H := ∑ i ∈ s, cfcHom hT (err i) (w i)
  have real_smul (L : H →L[ℂ] H) (a : ℝ) (x : H) :
      L (a • x) = a • L x := by
    change L ((a : ℂ) • x) = (a : ℂ) • L x
    exact map_smul L (a : ℂ) x
  have hsplit :
      cfcHom hT f z = cfcHom hT aApprox u + cfcHom hT bApprox v + remainder := by
    rw [← hpart]
    simp only [aApprox, bApprox, remainder, map_sum, ContinuousLinearMap.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hfixed i hi]
    simp only [map_add, map_smul, real_smul, ContinuousLinearMap.smul_apply, err,
      frozen_multiplier_apply]
  have hrearrange :
      cfcHom hT f z - cfcHom hT (f * a) u - cfcHom hT (f * b) v =
        cfcHom hT (aApprox - f * a) u + cfcHom hT (bApprox - f * b) v + remainder := by
    rw [hsplit]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hrem : ‖remainder‖ ≤ bound * Real.sqrt (∑ i ∈ s, ‖w i‖^2) := by
    refine norm_sum_multipliers_le T hT s err w hbnd ?_
    intro x
    simpa [err] using hoverlap x
  have hbound (g : C(spectrum ℝ T, ℝ)) (x : H) :
      ‖cfcHom hT g x‖ ≤ ‖g‖ * ‖x‖ := by
    simpa only [norm_cfcHom T g hT] using (cfcHom hT g).le_opNorm x
  rw [hrearrange]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hrem
  exact (norm_add_le _ _).trans (add_le_add (hbound _ _) (hbound _ _))
end H1Spectrum
end
/- H1CSpectralIdentification -/
section
open scoped InnerProductSpace
namespace H1Spectrum
private noncomputable def clip (x : ℝ) : ℝ := min 1 (max 0 x)
private noncomputable def meshWeight (i : ℕ) (x : ℝ) : ℝ :=
  clip ((i : ℝ) + 1 - x) - clip ((i : ℝ) - x)
private theorem continuous_meshWeight (i : ℕ) : Continuous (meshWeight i) := by
  unfold meshWeight clip
  fun_prop
private theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)
private theorem clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left hx]
private theorem clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  exact min_eq_left (hx.trans (le_max_right 0 x))
private theorem meshWeight_nonneg (i : ℕ) (x : ℝ) : 0 ≤ meshWeight i x :=
  sub_nonneg.mpr (clip_mono (by linarith))
private theorem abs_lt_one_of_meshWeight_ne_zero {i : ℕ} {x : ℝ}
    (h : meshWeight i x ≠ 0) : |(i : ℝ) - x| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra! hlow
    apply h
    rw [meshWeight, clip_of_nonpos (by linarith), clip_of_nonpos (by linarith), sub_self]
  · by_contra! hhigh
    apply h
    rw [meshWeight, clip_of_one_le (by linarith), clip_of_one_le hhigh, sub_self]
private theorem sum_meshWeight (n : ℕ) {x : ℝ} (h₀ : 0 ≤ x) (hn : x ≤ n) :
    ∑ i ∈ Finset.range (n + 1), meshWeight i x = 1 := by
  have telescope (m : ℕ) :
      ∑ i ∈ Finset.range m, meshWeight i x = clip ((m : ℝ) - x) - clip (-x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, meshWeight, Nat.cast_succ]
      ring
  rw [telescope, clip_of_one_le (by push_cast; linarith),
    clip_of_nonpos (neg_nonpos.mpr h₀), sub_zero]
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem cutoff_eq_of_radial_resolvent (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {lo hi : ℝ} (hband : lo < hi) (f : C(spectrum ℝ T, ℝ))
    (a b : C(ℝ, ℝ)) (z u v : H) (w : ℝ → H) {W : ℝ} (hW : 0 ≤ W)
    (hcut : ∀ x : spectrum ℝ T, (x : ℝ) ∉ Set.Icc lo hi → f x = 0)
    (hw : ∀ x ∈ Set.Icc lo hi, ‖w x‖ ≤ W)
    (hweak : ∀ x ∈ Set.Icc lo hi,
      z = a x • u + b x • v + (x • w x - T (w x))) :
    cfcHom hT f z = cfcHom hT (f * a.restrict (spectrum ℝ T)) u +
      cfcHom hT (f * b.restrict (spectrum ℝ T)) v := by
  let A := a.restrict (spectrum ℝ T)
  let B := b.restrict (spectrum ℝ T)
  let error : H := cfcHom hT f z - cfcHom hT (f * A) u - cfcHom hT (f * B) v
  have hzero : ‖error‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let E := ε / (2 * (1 + ‖f‖ * (‖u‖ + ‖v‖)))
    have hE : 0 < E := by dsimp [E]; positivity
    let d := hi - lo
    have hd : 0 < d := sub_pos.mpr hband
    have hcompact : IsCompact (Set.Icc lo hi) := isCompact_Icc
    obtain ⟨δa, hδa, ha⟩ := Metric.uniformContinuousOn_iff.mp
      (hcompact.uniformContinuousOn_of_continuous a.continuous.continuousOn) E hE
    obtain ⟨δb, hδb, hb⟩ := Metric.uniformContinuousOn_iff.mp
      (hcompact.uniformContinuousOn_of_continuous b.continuous.continuousOn) E hE
    let δ := min δa δb
    have hδ : 0 < δ := lt_min hδa hδb
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (max (d / δ) (4 * ‖f‖ * d * W / ε)))
    have hk₁ : 1 < (k : ℝ) := (le_max_left _ _).trans_lt hk
    have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans hk₁
    let n : ℕ := k * k
    have hn : 0 < (n : ℝ) := by simpa [n, Nat.cast_mul] using mul_pos hk₀ hk₀
    have hkn : (k : ℝ) ≤ n := by
      simpa [n, Nat.cast_mul] using mul_le_mul_of_nonneg_left hk₁.le hk₀.le
    let step := d / (n : ℝ)
    have hstep : 0 < step := div_pos hd hn
    have hstep_lt : step < δ := by
      apply (div_lt_iff₀ hn).mpr
      rw [mul_comm δ]
      apply (div_lt_iff₀ hδ).mp
      exact ((le_max_left (d / δ) _).trans (le_max_right _ _)).trans_lt (hk.trans_le hkn)
    let indices := Finset.range (n + 1)
    let center (i : ℕ) := lo + step * (i : ℝ)
    let scale (x : ℝ) := (n : ℝ) * ((x - lo) / d)
    let weight (i : ℕ) (x : spectrum ℝ T) := meshWeight i (scale x)
    let p (i : ℕ) : C(spectrum ℝ T, ℝ) :=
      ⟨fun x => f x * weight i x, f.continuous.mul
        ((continuous_meshWeight i).comp (by
          change Continuous (fun x : spectrum ℝ T => (n : ℝ) * (((x : ℝ) - lo) / d))
          fun_prop))⟩
    have hcenter (i : ℕ) (hi' : i ∈ indices) : center i ∈ Set.Icc lo hi := by
      have hle : (i : ℝ) ≤ n := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
      have hidentity : step * (n : ℝ) = d := div_mul_cancel₀ d hn.ne'
      refine ⟨le_add_of_nonneg_right (mul_nonneg hstep.le (Nat.cast_nonneg _)), ?_⟩
      change lo + step * (i : ℝ) ≤ hi
      calc
        _ ≤ lo + step * (n : ℝ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hstep.le)
        _ = lo + d := congrArg (lo + ·) hidentity
        _ = hi := by dsimp [d]; ring
    have hsum (x : spectrum ℝ T) (hx : (x : ℝ) ∈ Set.Icc lo hi) :
        ∑ i ∈ indices, weight i x = 1 := by
      have h₀ : 0 ≤ scale x := mul_nonneg hn.le (div_nonneg (sub_nonneg.mpr hx.1) hd.le)
      have hle : scale x ≤ (n : ℝ) := calc
        scale x ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hd).mpr (sub_le_sub_right hx.2 lo)) hn.le
        _ = n := mul_one _
      exact sum_meshWeight n h₀ hle
    have hpart : ∑ i ∈ indices, p i = f := by
      ext x
      simp only [ContinuousMap.sum_apply]
      change ∑ i ∈ indices, f x * weight i x = f x
      rw [← Finset.mul_sum]
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · rw [hsum x hx, mul_one]
      · rw [hcut x hx, zero_mul]
    have hdist (i : ℕ) (x : spectrum ℝ T) (hp : weight i x ≠ 0) :
        |center i - (x : ℝ)| < step := by
      have hrepr : center i - (x : ℝ) = step * ((i : ℝ) - scale x) := by
        dsimp [center, step, scale]
        field_simp [hn.ne', hd.ne']
        <;> ring
      rw [hrepr, abs_mul, abs_of_pos hstep]
      exact (mul_lt_mul_of_pos_left (abs_lt_one_of_meshWeight_ne_zero hp) hstep).trans_eq
        (mul_one _)
    have hcoeff (c : C(ℝ, ℝ))
        (hc : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, dist x y < δ → dist (c x) (c y) < E) :
        ‖(∑ i ∈ indices, c (center i) • p i) - f * c.restrict (spectrum ℝ T)‖ ≤
          E * ‖f‖ := by
      apply (ContinuousMap.norm_le _ (mul_nonneg hE.le (norm_nonneg f))).2
      intro x
      change ‖(∑ i ∈ indices, c (center i) • p i) x - f x * c (x : ℝ)‖ ≤ E * ‖f‖
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      change ‖(∑ i ∈ indices, c (center i) * (f x * weight i x)) - f x * c (x : ℝ)‖ ≤
        E * ‖f‖
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · have heval : (∑ i ∈ indices, c (center i) * (f x * weight i x)) - f x * c (x : ℝ) =
            ∑ i ∈ indices, (c (center i) - c (x : ℝ)) * (f x * weight i x) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← mul_assoc]
          rw [← Finset.mul_sum, hsum x hx, mul_one, mul_comm (c (x : ℝ)) (f x)]
        rw [heval]
        apply (norm_sum_le _ _).trans
        calc
          ∑ i ∈ indices, ‖(c (center i) - c (x : ℝ)) * (f x * weight i x)‖ ≤
              ∑ i ∈ indices, (E * ‖f‖) * weight i x := by
            apply Finset.sum_le_sum
            intro i hi'
            have hpos := meshWeight_nonneg i (scale x)
            by_cases hp : weight i x = 0
            · simp [hp]
            · have hdist' : dist (center i) (x : ℝ) < δ := by
                rw [Real.dist_eq]
                exact (hdist i x hp).trans hstep_lt
              have hdiff := hc (center i) (hcenter i hi') (x : ℝ) hx hdist'
              rw [dist_eq_norm] at hdiff
              rw [norm_mul, norm_mul, Real.norm_eq_abs (weight i x), abs_of_nonneg hpos,
                ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hdiff.le (f.norm_coe_le_norm x) (norm_nonneg _) hE.le) hpos
          _ = E * ‖f‖ := by rw [← Finset.mul_sum, hsum x hx, mul_one]
      · simpa [hcut x hx] using mul_nonneg hE.le (norm_nonneg f)
    have hrow (x : spectrum ℝ T) :
        ∑ i ∈ indices, (p i x * (center i - (x : ℝ))) ^ 2 ≤ (‖f‖ * step) ^ 2 := by
      have hM : 0 ≤ ‖f‖ * step := mul_nonneg (norm_nonneg _) hstep.le
      by_cases hx : (x : ℝ) ∈ Set.Icc lo hi
      · calc
          ∑ i ∈ indices, (p i x * (center i - (x : ℝ))) ^ 2 ≤
              ∑ i ∈ indices, (‖f‖ * step) ^ 2 * weight i x := by
            apply Finset.sum_le_sum
            intro i hi'
            have hpos := meshWeight_nonneg i (scale x)
            have hone : weight i x ≤ 1 := by
              rw [← hsum x hx]
              exact Finset.single_le_sum (fun j _ => meshWeight_nonneg j (scale x)) hi'
            by_cases hp : weight i x = 0
            · simp [p, hp]
            · have hc : |p i x * (center i - (x : ℝ))| ≤ (‖f‖ * step) * weight i x := calc
                _ = (‖f x‖ * |center i - (x : ℝ)|) * weight i x := by
                  change |(f x * weight i x) * (center i - (x : ℝ))| = _
                  rw [abs_mul, abs_mul, abs_of_nonneg hpos, Real.norm_eq_abs]
                  ring
                _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul (f.norm_coe_le_norm x) (hdist i x hp).le (abs_nonneg _)
                    (norm_nonneg _)) hpos
              calc
                _ = |p i x * (center i - (x : ℝ))| ^ 2 := (sq_abs _).symm
                _ ≤ ((‖f‖ * step) * weight i x) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hc 2
                _ = (‖f‖ * step) ^ 2 * (weight i x)^2 := mul_pow _ _ _
                _ ≤ _ := mul_le_mul_of_nonneg_left
                  (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hone hpos)
                  (sq_nonneg _)
          _ = (‖f‖ * step) ^ 2 := by rw [← Finset.mul_sum, hsum x hx, mul_one]
      · simp [p, hcut x hx, sq_nonneg]
    have hest := norm_frozen_partition_error T hT indices p f A B center
      (a ∘ center) (b ∘ center) z u v (w ∘ center) (mul_nonneg (norm_nonneg _) hstep.le)
      hpart (fun i hi' => hweak (center i) (hcenter i hi')) hrow
    have hsum_sq : ∑ i ∈ indices, ‖w (center i)‖^2 ≤ ((k : ℝ) + 1)^2 * W^2 := calc
      _ ≤ ∑ _i ∈ indices, W^2 := Finset.sum_le_sum fun i hi' =>
        pow_le_pow_left₀ (norm_nonneg _) (hw _ (hcenter i hi')) 2
      _ = ((n : ℝ) + 1) * W^2 := by simp [indices]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg W)
        simp only [n, Nat.cast_mul]
        nlinarith
    have hsqrt : Real.sqrt (∑ i ∈ indices, ‖w (center i)‖^2) ≤ ((k : ℝ) + 1) * W :=
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) hW,
        hsum_sq.trans_eq (mul_pow _ _ _).symm⟩
    have hsmall_row : (‖f‖ * step) * (((k : ℝ) + 1) * W) ≤ ε / 2 := calc
      _ ≤ (‖f‖ * step) * ((2 * (k : ℝ)) * W) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) hstep.le)
        exact mul_le_mul_of_nonneg_right (by linarith) hW
      _ = (2 * ‖f‖ * d * W) / (k : ℝ) := by
        dsimp [step, n]
        push_cast
        field_simp [hk₀.ne']
        <;> ring
      _ ≤ ε / 2 := by
        have h := ((le_max_right (d / δ) _).trans (le_max_right (1 : ℝ) _)).trans_lt hk
        have hh := (div_lt_iff₀ hε).mp h
        apply (div_le_iff₀ hk₀).mpr
        linarith
    have hsmall_coeff : E * ‖f‖ * ‖u‖ + E * ‖f‖ * ‖v‖ ≤ ε / 2 := by
      have hden : 0 < 2 * (1 + ‖f‖ * (‖u‖ + ‖v‖)) := by positivity
      calc
        _ = (ε * (‖f‖ * (‖u‖ + ‖v‖))) / (2 * (1 + ‖f‖ * (‖u‖ + ‖v‖))) := by
          dsimp [E]
          ring
        _ ≤ _ := by
          apply (div_le_iff₀ hden).mpr
          nlinarith
    have hac := hcoeff a (fun x hx y hy hxy => ha x hx y hy (hxy.trans_le (min_le_left _ _)))
    have hbc := hcoeff b (fun x hx y hy hxy => hb x hx y hy (hxy.trans_le (min_le_right _ _)))
    calc
      ‖error‖ ≤ _ := hest
      _ ≤ (E * ‖f‖ * ‖u‖ + E * ‖f‖ * ‖v‖) +
          (‖f‖ * step) * (((k : ℝ) + 1) * W) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hac (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hbc (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (norm_nonneg _) hstep.le))
      _ ≤ _ := by linarith
  have heq : error = 0 := norm_eq_zero.mp hzero
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp heq)).trans (add_comm _ _)
end H1Spectrum
end
/- H1CSpectralRadialLimit -/
section
open Filter Topology
namespace H1Spectrum
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem cfcHom_commute_operator (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f : C(spectrum ℝ T, ℝ)) (v : H) :
    T (cfcHom hT f v) = cfcHom hT f (T v) := by
  let coord : C(spectrum ℝ T, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ T)
  have hc : cfcHom hT coord = T := cfcHom_id (R := ℝ) hT
  have hcomm : T * cfcHom hT f = cfcHom hT f * T := calc
    T * cfcHom hT f = cfcHom hT coord * cfcHom hT f :=
      congrArg (fun S : H →L[ℂ] H => S * cfcHom hT f) hc.symm
    _ = cfcHom hT (coord * f) := (map_mul (cfcHom hT) coord f).symm
    _ = cfcHom hT (f * coord) := by rw [mul_comm coord f]
    _ = cfcHom hT f * cfcHom hT coord := map_mul (cfcHom hT) f coord
    _ = cfcHom hT f * T := congrArg (fun S : H →L[ℂ] H => cfcHom hT f * S) hc
  exact congrArg (fun S : H →L[ℂ] H => S v) hcomm
theorem cutoff_eq_of_energy_radial_resolvent (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTinj : Function.Injective T) {lo hi : ℝ} (hband : lo < hi)
    (f : C(spectrum ℝ T, ℝ)) (a b : C(ℝ, ℝ)) (z u v : H) (w : ℝ → H)
    {W : ℝ} (hW : 0 ≤ W)
    (hcut : ∀ x : spectrum ℝ T, (x : ℝ) ∉ Set.Icc lo hi → f x = 0)
    (hw : ∀ x ∈ Set.Icc lo hi, ‖w x‖ ≤ W)
    (hweak : ∀ x ∈ Set.Icc lo hi,
      T z = a x • T u + b x • T v + (x • w x - T (w x))) :
    cfcHom hT f z = cfcHom hT (f * a.restrict (spectrum ℝ T)) u +
      cfcHom hT (f * b.restrict (spectrum ℝ T)) v := by
  apply hTinj
  simpa only [map_add, cfcHom_commute_operator] using
    cutoff_eq_of_radial_resolvent T hT hband f a b (T z) (T u) (T v) w hW hcut hw hweak
end H1Spectrum
end
/- H1S1ExceptionalMultiplier -/
section
open Filter Set Topology
open scoped InnerProductSpace
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def hilbertRealMultiplier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (g : C(spectrum ℝ T,ℝ)) : H →L[ℂ] H :=
  cfcHom hT g
private theorem hilbert_cutoff_eq_of_radial_corrector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTinj : Function.Injective T) {lo hi : ℝ} (hband : lo < hi)
    (f : C(spectrum ℝ T,ℝ)) (a : C(ℝ,ℝ)) (z u : H) (w : ℝ → H) {W : ℝ} (hW : 0 ≤ W)
    (hcut : ∀ r : spectrum ℝ T, (r:ℝ) ∉ Icc lo hi → f r = 0)
    (hw : ∀ r ∈ Icc lo hi, ‖w r‖ ≤ W)
    (hweak : ∀ r ∈ Icc lo hi, T z = a r • T u + (r • w r - T (w r))) :
    hilbertRealMultiplier T hT f z =
      hilbertRealMultiplier T hT (f * a.restrict (spectrum ℝ T)) u := by
  have hz : (0:C(ℝ,ℝ)).restrict (spectrum ℝ T) = 0 := by ext x; rfl
  simpa only [hilbertRealMultiplier, hz, mul_zero, map_zero, zero_apply, add_zero] using
    cutoff_eq_of_energy_radial_resolvent T hT hTinj hband f a 0 z u (0:H) w hW hcut hw
      (fun r hr => by simp only [smul_zero, map_zero, add_zero]; exact hweak r hr)
def poincareSpectralMultiplier (q : ℕ) (g : C(spectrum ℝ (poincareResolvent q),ℝ)) :
    PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  hilbertRealMultiplier (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint g
private theorem hilbertRealMultiplier_vanish_of_growth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (cutoff : C(spectrum ℝ T,ℝ)) (v : H) (P : ℝ → H) (m : ℝ → C(spectrum ℝ T,ℝ))
    {α β c C : ℝ} (hc : 0 < c) (hα : β < α)
    (hmult : ∀ Y : ℝ, 1 ≤ Y →
      hilbertRealMultiplier T hT cutoff (P Y) = hilbertRealMultiplier T hT (cutoff*m Y) v)
    (hlower : ∀ Y : ℝ, 1 ≤ Y → ∀ x, cutoff x ≠ 0 → c*Y^α ≤ |m Y x|)
    (hgrowth : ∀ Y : ℝ, 1 ≤ Y → ‖P Y‖ ≤ C*Y^β) :
    hilbertRealMultiplier T hT cutoff v = 0 :=
  cutoff_vanish_of_radial_growth T hT cutoff v P m hc hα hmult hlower hgrowth
theorem poincareSpectralMultiplier_vanish_of_growth (q : ℕ)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ)) (v : PoincareSpectralSpace q)
    (P : ℝ → PoincareSpectralSpace q) (m : ℝ → C(spectrum ℝ (poincareResolvent q),ℝ))
    {α β c C : ℝ} (hc : 0 < c) (hα : β < α)
    (hmult : ∀ Y : ℝ, 1 ≤ Y → poincareSpectralMultiplier q cutoff (P Y) =
      poincareSpectralMultiplier q (cutoff*m Y) v)
    (hlower : ∀ Y : ℝ, 1 ≤ Y → ∀ x, cutoff x ≠ 0 → c*Y^α ≤ |m Y x|)
    (hgrowth : ∀ Y : ℝ, 1 ≤ Y → ‖P Y‖ ≤ C*Y^β) : poincareSpectralMultiplier q cutoff v = 0 :=
  hilbertRealMultiplier_vanish_of_growth (poincareResolvent q)
    (poincareResolvent_properties q).2.1.isSelfAdjoint cutoff v P m hc hα hmult hlower hgrowth
theorem poincare_exceptional_radial_multiplier {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (φ φ₀ : RealRadialTest a)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0)
    (hφ₀ : ∀ u, 0 ≤ φ₀.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ₀.toFun u)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc (4/5:ℝ) 1 → cutoff r = 0) :
    let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
    poincareSpectralMultiplier q cutoff (φ.vector ha hq hn) =
      poincareSpectralMultiplier q (cutoff * m.restrict (spectrum ℝ (poincareResolvent q)))
        (φ₀.vector ha hq hn) := by
  let T := poincareResolvent q
  let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
  let u := φ.vector ha hq hn
  let v := φ₀.vector ha hq hn
  obtain ⟨W,hW,hsolution⟩ := exists_exceptional_radial_corrector hq hn ha hab hb φ φ₀ hs hφ₀ hφpos
  choose z hz using hsolution
  let w (r : ℝ) := r⁻¹ • z r
  have hlim (r : ℝ) (hr : r ∈ Icc (4/5:ℝ) 1) : ‖w r‖ ≤ W/(4/5:ℝ) := by
    have hlo : 0 < (4/5:ℝ) := by norm_num
    have hpos : 0 < r := hlo.trans_le hr.1
    calc
      ‖w r‖ = r⁻¹ * ‖z r‖ := by
        change ‖r⁻¹ • z r‖ = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      _ ≤ r⁻¹*W := mul_le_mul_of_nonneg_left (hz r hr).1 (inv_nonneg.mpr hpos.le)
      _ ≤ ((4/5:ℝ)⁻¹)*W := mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using one_div_le_one_div_of_le hlo hr.1) hW
      _ = W/(4/5:ℝ) := (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hw (r : ℝ) (hr : r ∈ Icc (4/5:ℝ) 1) :
      T u = m r • T v + (r • w r - T (w r)) := by
    have hpos : 0 < r := (by norm_num : (0:ℝ) < 4/5).trans_le hr.1
    have hp : r • w r = z r := by
      change r • (r⁻¹ • z r) = _
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have he : T (w r + (u - m r • v)) = z r := (hz r hr).2
    calc
      T u = m r • T v + (T (w r + (u - m r • v)) - T (w r)) := by
        rw [map_add, map_sub, T.map_smul_of_tower (m r) v]
        abel
      _ = _ := by rw [he, hp]
  exact hilbert_cutoff_eq_of_radial_corrector T (poincareResolvent_properties q).2.1.isSelfAdjoint
    (poincareResolvent_properties q).1 (by norm_num) cutoff m u v w (by positivity) hcut hlim hw
end
end H1Spectrum
end
/- H1CShortC2PoincareSeedLayer -/
section
open Set MeasureTheory Matrix ModularGroup UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace H1.ShortC2
private theorem poincareRadialSeed_translation_invariant (q : ℕ) (s : Finset ℤ)
    (c : ℤ → ℂ) (φ : ℝ → ℂ) (k : translationSubgroup q) (z : ℍ) :
    poincareRadialSeed s c φ ((k • z).re,(k • z).im) =
      poincareRadialSeed s c φ (z.re,z.im) := by
  obtain ⟨j,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective k
  change poincareRadialSeed s c φ ((T ^ j.toAdd • z).re,(T ^ j.toAdd • z).im) = _
  rw [ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  simp only [poincareRadialSeed, poincarePhase_add_integer]
private theorem poincareRadialSeed_layer_support {N a b : ℝ}
    (hN : 0 < N) {s : Finset ℤ} (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hφ : ∀ u, φ u ≠ 0 → a ≤ u ∧ u ≤ b) (z : ℍ)
    (hz : poincareRadialSeed s c φ (z.re,z.im) ≠ 0) : a/(2*N) ≤ z.im ∧ z.im ≤ b/N := by
  have hne : ∃ n ∈ s, φ ((n.natAbs : ℝ)*z.im) ≠ 0 := by
    by_contra! hAll
    apply hz
    exact Finset.sum_eq_zero fun n hn => by
      simp only [poincareAmplitude, hAll n hn, mul_zero, zero_div, zero_mul]
  obtain ⟨n,hn,hzφ⟩ := hne
  obtain ⟨hL,hU⟩ := hφ _ hzφ
  obtain ⟨hnL,hnU⟩ := hs n hn
  refine ⟨(div_le_iff₀ (by positivity)).2 ?_, (le_div_iff₀ hN).2 ?_⟩
  · simpa only [mul_comm] using hL.trans (mul_le_mul_of_nonneg_right hnU z.im_pos.le)
  · simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hnL z.im_pos.le).trans hU
theorem gamma0Poincare_radial_layer_norm {q : ℕ} (hq : 0 < q) {N a b : ℝ}
    (hN : 0 < N) (ha : 0 < a) {s : Finset ℤ}
    (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hφ : ∀ u, φ u ≠ 0 → a ≤ u ∧ u ≤ b) :
    let ψ (z : ℍ) := poincareRadialSeed s c φ (z.re,z.im)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q (a/(2*N)) (b/N) : ℝ≥0∞) *
        ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) := by
  dsimp only
  have hns (n : ℤ) (hn : n ∈ s) : n ≠ 0 := by
    intro h
    subst n
    exact (not_le_of_gt hN) (by simpa using (hs 0 hn).1)
  rw [← lintegral_poincareRadialSeed_strip s c hcont hns]
  exact gamma0Poincare_layer_norm hq (by positivity) _
    ((continuous_poincareRadialSeed s c hcont).comp (continuous_re.prodMk continuous_im)).measurable
    (poincareRadialSeed_translation_invariant q s c φ) (poincareRadialSeed_layer_support hN hs c hφ)
end H1.ShortC2
end
/- H1S1PoincareSeedNorm -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal
namespace H1.ShortC2
theorem gamma0HeightOverlap_radialScale_le {q : ℕ} (hq : 0 < q)
    {N Y a b : ℝ} (hN : 0 < N) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) :
    let B := Real.sqrt (2*b/a)
    (gamma0HeightOverlap q ((a/Y)/(2*N)) ((b/Y)/N) : ℝ) ≤
      ((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q)) := by
  dsimp only
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr : ((b/Y)/N)/((a/Y)/(2*N)) = 2*b/a := by field_simp
  rw [gamma0HeightOverlap, hr]
  push_cast
  have hratio : Real.sqrt (2*b/a)/((a/Y)/(2*N)*(q:ℝ)) =
      2*Real.sqrt (2*b/a)/a*(N*Y/q) := by field_simp
  rw [hratio, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos : 0 ≤ 2*Real.sqrt (2*b/a)/a*(N*Y/q) := by positivity
  simpa only [add_comm] using add_le_add (Nat.floor_le hpos) (le_refl (1:ℝ))
theorem gamma0Poincare_radial_dilated_norm {q : ℕ} (hq : 0 < q) {N Y a b : ℝ}
    (hN : 0 < N) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b)
    {s : Finset ℤ} (hs : ∀ n ∈ s, N ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2*N)
    (c : ℤ → ℂ) {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hφ : ∀ u, φ u ≠ 0 → a/Y ≤ u ∧ u ≤ b/Y) :
    let B := Real.sqrt (2*b/a)
    let ψ (z : ℍ) := poincareRadialSeed s c φ (z.re,z.im)
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      ENNReal.ofReal (((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q))) *
        ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ u)) := by
  dsimp only
  refine (gamma0Poincare_radial_layer_norm hq hN (div_pos ha hY) hs c hcont hφ).trans ?_
  let B := Real.sqrt (2*b/a)
  have hbound : (gamma0HeightOverlap q ((a/Y)/(2*N)) ((b/Y)/N) : ℝ≥0∞) ≤
      ENNReal.ofReal (((⌈2*B⌉₊ : ℝ)+1)*(1+(2*B/a)*(N*Y/q))) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (gamma0HeightOverlap_radialScale_le hq hN hY ha hb)
  gcongr
end H1.ShortC2
end
/- H1S1ExceptionalCuspBound -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal NNReal
open H1.ShortC2
namespace H1Spectrum
noncomputable section
def finiteRadialVector {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) : PoincareSpectralSpace q :=
  ∑ i ∈ s.attach, c i.val • φ.vector ha hq (hs i.val i.property)
private theorem finiteRadialVector_ae {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) :
    (⇑(finiteRadialVector ha hq s hs c φ).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (fun z => poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (z.re,z.im)) := by
  let v (i : s) := φ.vector ha hq (hs i.val i.property)
  let f (i : s) := c i.val • (v i).val
  have hval : (finiteRadialVector ha hq s hs c φ).val = ∑ i ∈ s.attach, f i := by
    exact map_sum (Submodule.subtype _) (fun i : s => c i.val • v i) s.attach
  rw [hval]
  refine (Lp.coeFn_fun_finsetSum s.attach f).trans ?_
  have hev : ∀ᵐ z ∂volume.restrict (gamma0PoincareDomain q), ∀ i ∈ s.attach,
      f i z = c i.val * gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))) z := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [Lp.coeFn_smul (c i.val) (v i).val, φ.vector_ae ha hq (hs i.val i.property)] with z hu hz
    have hz' : (v i).val z = gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u : ℂ))) z := hz
    change f i z = _
    have h := hu
    change f i z = (c i.val) • (v i).val z at h
    rw [h,hz',smul_eq_mul]
  filter_upwards [hev] with z hz
  push_cast
  have hSeed (w : ℍ) : poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (w.re,w.im) =
      ∑ i ∈ s.attach, c i.val • poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ)) w := by
    unfold poincareRadialSeed
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp only [poincareAmplitude, poincareRadialHalfPlane, poincareRadialMode, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [hSeed]
  let g (i : s) (j : Gamma0CuspIndex q) :=
    poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))
      (poincareCosetRep (translationSubgroup q) j • z)
  have hg (i : s) : Summable (g i) := radial_sum_summable (hs i.val i.property) ha φ z
  change (∑ i ∈ s.attach, f i z) = ∑' j, ∑ i ∈ s.attach, c i.val • g i j
  rw [Summable.tsum_finsetSum (fun i _ => (hg i).const_smul (c i.val))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hg i).tsum_const_smul (c i.val), smul_eq_mul]
  exact hz i hi
private theorem norm_realCfc_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (cutoff : C(spectrum ℝ T,ℝ)) (hle : ∀ r, |cutoff r| ≤ 1) (v : H) :
    ‖cfcHom hT cutoff v‖ ≤ ‖v‖ := by
  simpa only [map_one,ContinuousLinearMap.one_apply,one_mul] using
    norm_cutoff_le_of_pointwise T hT cutoff 1 v (zero_le_one : (0:ℝ) ≤ 1)
      (fun r => by simpa only [ContinuousMap.one_apply,abs_one,mul_one] using hle r)
theorem finite_exceptional_cusp_bound {q : ℕ} (hq : 0 < q)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : 1 ≤ b) (φ φ₀ : RealRadialTest a)
    (hs : ∀ u ∉ Ioo a b, φ.toFun u = 0 ∧ φ₀.toFun u = 0)
    (hφ₀ : ∀ u, 0 ≤ φ₀.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ₀.toFun u)
    {N Y A B : ℝ} (hN : 0 < N) (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (hφ : ∀ u, φ.toFun u ≠ 0 → A/Y ≤ u ∧ u ≤ B/Y)
    {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
    (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc (4/5:ℝ) 1 → cutoff r = 0)
    (hle : ∀ r, |cutoff r| ≤ 1) :
    let T := poincareResolvent q
    let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
    let W := Real.sqrt (2*B/A)
    (‖poincareSpectralMultiplier q (cutoff * m.restrict (spectrum ℝ T))
      (finiteRadialVector ha hq s hn c φ₀)‖ₑ)^2 ≤
      ENNReal.ofReal (((⌈2*W⌉₊:ℝ)+1)*(1+(2*W/A)*(N*Y/q))) *
        ((∑ n ∈ s, poincareDensity (c n)) *
          ∫⁻ u in Ioi 0, hyperbolicDensityY u * poincareDensity (φ.toFun u:ℂ)) := by
  dsimp only
  let T := poincareResolvent q
  let hT := (poincareResolvent_properties q).2.1.isSelfAdjoint
  let m := exceptionalRadialMultiplier ha hab φ φ₀ hφ₀ hφpos
  let v := finiteRadialVector ha hq s hn c φ
  have heq : poincareSpectralMultiplier q cutoff v =
      poincareSpectralMultiplier q (cutoff*m.restrict (spectrum ℝ T))
        (finiteRadialVector ha hq s hn c φ₀) := by
    simp only [v, finiteRadialVector, map_sum, map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (c i.val • ·)
      (poincare_exceptional_radial_multiplier hq (hn i.val i.property) ha hab hb φ φ₀ hs hφ₀ hφpos cutoff hcut))
  rw [← heq]
  have hOp : ‖poincareSpectralMultiplier q cutoff v‖ ≤ ‖v‖ :=
    norm_realCfc_apply_le T hT cutoff hle v
  have hOpE : ‖poincareSpectralMultiplier q cutoff v‖ₑ ≤ ‖v‖ₑ := by
    change (↑‖poincareSpectralMultiplier q cutoff v‖₊ : ℝ≥0∞) ≤ ↑‖v‖₊
    exact ENNReal.coe_le_coe.mpr hOp
  have hPower : (‖poincareSpectralMultiplier q cutoff v‖ₑ)^2 ≤ (‖v‖ₑ)^2 := by gcongr
  have hMass := spectralVector_enorm_sq_eq_lintegral v (finiteRadialVector_ae ha hq s hn c φ)
  have hGeo := gamma0Poincare_radial_dilated_norm hq hN hY hA hB hsizes c
    (Complex.continuous_ofReal.comp φ.smooth.continuous) (fun u hu => hφ u (by simpa using hu))
  rw [hMass] at hPower
  exact hPower.trans hGeo
end
end H1Spectrum
end
/- H1S1ExceptionalDilationMoment -/
section
open MeasureTheory Set
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def sqrtMomentIntegrand (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.sqrt u * w u/u^2
private theorem continuousOn_sqrtMomentIntegrand {a b : ℝ} (ha : 0 < a) {w : ℝ → ℝ}
    (hw : Continuous w) : ContinuousOn (sqrtMomentIntegrand w) (Icc a b) :=
  ((Real.continuous_sqrt.mul hw).continuousOn).div (continuous_id.pow 2).continuousOn
    (fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne')
def radialSqrtMoment (a b : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ u in a..b, sqrtMomentIntegrand w u
theorem radialSqrtMoment_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) {w : ℝ → ℝ}
    (hw : Continuous w) (h₀ : ∀ u, 0 ≤ w u) (hpos : ∃ u ∈ Icc a b, 0 < w u) :
    0 < radialSqrtMoment a b w := by
  refine intervalIntegral.integral_pos hab (continuousOn_sqrtMomentIntegrand ha hw)
    (fun u _ => div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h₀ u)) (sq_nonneg _)) ?_
  obtain ⟨u,hu,hwu⟩ := hpos
  have h := ha.trans_le hu.1
  exact ⟨u,hu,div_pos (mul_pos (Real.sqrt_pos.mpr h) hwu) (pow_pos h 2)⟩
theorem exceptionalRadialMoment_trim {A B a b : ℝ} (hA : 0 < A) (hAa : A ≤ a)
    (hab : a ≤ b) (hbB : b ≤ B) (φ : RealRadialTest A)
    (hs : ∀ u ∉ Icc a b, φ.toFun u = 0) (r : ℝ) :
    exceptionalRadialMoment A B φ r =
      ∫ u in a..b, realWhittaker (resolventBesselOrder r) u * φ.toFun u/u^2 := by
  rw [exceptionalRadialMoment_eq hA (hAa.trans (hab.trans hbB)),intervalIntegral.integral_of_le
    (hAa.trans (hab.trans hbB)),intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc hAa hbB)
    (fun u hu => by simp [hs u hu.2])
private theorem sqrtMoment_dilate {a b Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hY : 0 < Y)
    (φ : RealRadialTest a) :
    radialSqrtMoment (a/Y) (b/Y) (φ.dilate hY).toFun = radialSqrtMoment a b φ.toFun := by
  have hpoint (u : ℝ) (hu : u ∈ Icc (a/Y) (b/Y)) :
      sqrtMomentIntegrand (φ.dilate hY).toFun u = Y * sqrtMomentIntegrand φ.toFun (Y*u) := by
    have hu₀ : 0 < u := (div_pos ha hY).trans_le hu.1
    simp only [sqrtMomentIntegrand, RealRadialTest.dilate_apply,Real.sqrt_mul hY.le]
    have hroot := Real.sq_sqrt hY.le
    field_simp [hY.ne',hu₀.ne',(Real.sqrt_pos.mpr hY).ne']
    ring_nf
    rw [hroot]
    ring
  unfold radialSqrtMoment
  have hea : Y*(a/Y) = a := by field_simp [hY.ne']
  have heb : Y*(b/Y) = b := by field_simp [hY.ne']
  rw [intervalIntegral.integral_congr (fun u hu => hpoint u
    (by simpa only [uIcc_of_le (div_le_div_of_nonneg_right hab hY.le)] using hu)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hY.ne',
    hea,heb]
  simp [smul_eq_mul,hY.ne']
theorem exceptionalRadialMoment_dilate_lower {A B a b Y : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (hY : 1 ≤ Y)
    (hAa : A ≤ a/Y) (hbB : b/Y ≤ B)
    (φ : RealRadialTest a) (hφ : ∀ u, 0 ≤ φ.toFun u)
    (hs : ∀ u ∉ Icc a b, φ.toFun u = 0) (r : ℝ) :
    let hY₀ := zero_lt_one.trans_le hY
    let ψ := (φ.dilate hY₀).weakenLower hAa
    (Real.exp (-(2*Real.pi*b*Real.exp 1))/2 * radialSqrtMoment a b φ.toFun) *
      Y ^ resolventBesselOrder r ≤ exceptionalRadialMoment A B ψ r := by
  let hY₀ := zero_lt_one.trans_le hY
  let ψ := φ.dilate hY₀
  let τ := resolventBesselOrder r
  let K := Real.exp (-(2*Real.pi*b*Real.exp 1))/2
  let a' := a/Y
  let b' := b/Y
  let T := sqrtMomentIntegrand ψ.toFun
  let G (u : ℝ) := realWhittaker τ u * ψ.toFun u/u^2
  have hle : a' ≤ b' := div_le_div_of_nonneg_right hab hY₀.le
  have ha' : 0 < a' := div_pos ha hY₀
  have hsψ (u : ℝ) (hu : u ∉ Icc a' b') : ψ.toFun u = 0 := by
    have h : Y*u ∉ Icc a b := fun h => hu ⟨(div_le_iff₀ hY₀).2 (by simpa [mul_comm] using h.1),
      (le_div_iff₀ hY₀).2 (by simpa [mul_comm] using h.2)⟩
    simp [ψ, RealRadialTest.dilate_apply, hs _ h]
  have htrim := exceptionalRadialMoment_trim hA hAa hle hbB (ψ.weakenLower hAa) hsψ r
  change (K*radialSqrtMoment a b φ.toFun)*Y^τ ≤ exceptionalRadialMoment A B (ψ.weakenLower hAa) r
  rw [htrim, ← sqrtMoment_dilate ha hab hY₀ φ]
  have hG : ContinuousOn G (Icc a' b') := by
    intro u hu
    have hu₀ := ha'.trans_le hu.1
    have hk := (continuousAt_realWhittaker (p := (τ,u)) hu₀).comp
      (continuous_const.prodMk continuous_id).continuousAt
    exact ((hk.mul ψ.smooth.continuous.continuousAt).div (continuous_id.pow 2).continuousAt
      (pow_ne_zero _ hu₀.ne')).continuousWithinAt
  have hT : ContinuousOn (fun u => (K*Y^τ)*T u) (Icc a' b') :=
    (continuousOn_sqrtMomentIntegrand ha' ψ.smooth.continuous).const_mul _
  have hpoint (u : ℝ) (hu : u ∈ Icc a' b') : (K*Y^τ)*T u ≤ G u := by
    have hu₀ := ha'.trans_le hu.1
    have hh := realWhittaker_scaled_lower (τ := τ) (Real.sqrt_nonneg _) hu₀ hY hu.2
    have hψ : 0 ≤ ψ.toFun u := by
      rw [RealRadialTest.dilate_apply]
      exact div_nonneg (hφ _) (Real.sqrt_nonneg _)
    dsimp only [T,G,sqrtMomentIntegrand]
    calc
      _ = (Real.sqrt u*K*Y^τ)*ψ.toFun u/u^2 := by ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hψ) (sq_nonneg _)
  change (K*(∫ u in a'..b', T u))*Y^τ ≤ ∫ u in a'..b', G u
  rw [show (K*(∫ u in a'..b', T u))*Y^τ = (K*Y^τ)*(∫ u in a'..b', T u) by ring,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hle (hT.intervalIntegrable_of_Icc hle)
    (hG.intervalIntegrable_of_Icc hle) hpoint
end
end H1Spectrum
end
/- H1S1WeightedExceptional -/
section
open Filter MeasureTheory Set
open H1.ShortC2
open scoped ENNReal NNReal
namespace H1Spectrum
noncomputable section
private theorem dilate_zero_outside {a b Y : ℝ} (hY : 0 < Y)
    (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (u : ℝ) (hu : u ∉ Icc (a/Y) (b/Y)) : (φ.dilate hY).toFun u = 0 := by
  have hzero := hs (Y*u) (fun h => hu ⟨(div_le_iff₀ hY).2 (by simpa only [mul_comm] using h.1),
    (le_div_iff₀ hY).2 (by simpa only [mul_comm] using h.2)⟩)
  rw [RealRadialTest.dilate_apply,hzero,zero_div]
private theorem radialMass_dilate_le {a b Y M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hY : 0 < Y)
    (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (hM : ∀ u, |φ.toFun u| ≤ M) :
    (∫⁻ u in Ioi (0:ℝ), hyperbolicDensityY u * poincareDensity ((φ.dilate hY).toFun u:ℂ)) ≤
      ENNReal.ofReal (M^2*(b-a)/a^2) := by
  let s := Icc (a/Y) (b/Y)
  let K := M^2*(Y/a^2)
  let f (u : ℝ) := hyperbolicDensityY u * poincareDensity ((φ.dilate hY).toFun u:ℂ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hf (u : ℝ) (hu : u ∈ s) : f u ≤ ENNReal.ofReal K := by
    have hu₀ : 0 < u := (div_pos ha hY).trans_le hu.1
    have hlow : a ≤ Y*u := by rw [mul_comm]; exact (div_le_iff₀ hY).1 hu.1
    have hh : (1/u^2)*((φ.toFun (Y*u))^2/Y) ≤ K := by
      have hrec : Y/(Y*u)^2 ≤ Y/a^2 :=
        div_le_div_of_nonneg_left hY.le (sq_pos_of_pos ha)
          (pow_le_pow_left₀ ha.le hlow 2)
      calc
        _ = (φ.toFun (Y*u))^2*(Y/(Y*u)^2) := by field_simp [hY.ne',hu₀.ne']
        _ ≤ _ := by
          apply mul_le_mul _ hrec (by positivity) (sq_nonneg _)
          rw [← sq_abs (φ.toFun (Y*u))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    dsimp only [f]
    rw [hyperbolicDensityY_of_pos hu₀,poincareDensity,RealRadialTest.dilate_apply,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hY.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hh
  have hcomparison (u : ℝ) : f u ≤ s.indicator (fun _ => ENNReal.ofReal K) u := by
    by_cases hu : u ∈ s
    · rw [indicator_of_mem hu]; exact hf u hu
    · simp [f,poincareDensity,dilate_zero_outside hY φ hs u hu,indicator_of_notMem hu]
  have ht : s ⊆ Ioi (0:ℝ) := fun _ hu => (div_pos ha hY).trans_le hu.1
  calc
    _ ≤ ∫⁻ u in Ioi (0:ℝ), s.indicator (fun _ => ENNReal.ofReal K) u := lintegral_mono hcomparison
    _ = ∫⁻ u in s, ENNReal.ofReal K := by
      rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left ht]
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,show s = Icc (a/Y) (b/Y) from rfl,
        Real.volume_Icc,← ENNReal.ofReal_mul hK]
      congr 1
      dsimp only [K]
      field_simp [ha.ne',hY.ne']
private theorem norm_cfc_pair_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (f g : C(spectrum ℝ T,ℝ))
    (v : H) {K : ℝ} (hK : 0 ≤ K) (hfg : ∀ r, |f r| ≤ K*|g r|) :
    ‖cfcHom hT f v‖ ≤ K*‖cfcHom hT g v‖ :=
  norm_cutoff_le_of_pointwise T hT f g v hK hfg
private theorem enorm_sq_eq_ofReal {H : Type*} [NormedAddCommGroup H] (v : H) :
    (‖v‖ₑ)^2 = ENNReal.ofReal (‖v‖^2) := by
  change (↑‖v‖₊ : ℝ≥0∞)^2 = ENNReal.ofReal (((‖v‖₊:ℝ)^2))
  rw [← ENNReal.coe_pow,← NNReal.coe_pow,ENNReal.ofReal_coe_nnreal]
theorem finite_exceptional_power_weight_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (hφ : ∀ u, 0 ≤ φ.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ.toFun u) :
    ∃ C ≥ 0, ∀ {q : ℕ} (hq : 0 < q) {N Y : ℝ} (hN : 0 < N) (hY : 1 ≤ Y)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc (4/5:ℝ) 1 → cutoff r = 0)
      (hc₀ : ∀ r, |cutoff r| ≤ 1),
      ‖poincareSpectralMultiplier q
        (exceptionalCutoffWeight (poincareResolvent q) cutoff Y (zero_lt_one.trans_le hY))
        (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        C*(1+N*Y/q)*(∑ n ∈ s, ‖c n‖^2) := by
  let L := Real.exp (-(2*Real.pi*b*Real.exp 1))/2 * radialSqrtMoment a b φ.toFun
  have hL : 0 < L := mul_pos (by positivity) (radialSqrtMoment_pos ha hab φ.smooth.continuous hφ hφpos)
  obtain ⟨E,hE⟩ := (isCompact_Icc.image (exceptionalRadialMoment_continuous
    (b := b) ha φ) : IsCompact (exceptionalRadialMoment a b φ '' Icc (4/5:ℝ) 1)).bddAbove
  let D := max 1 E
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hden (r : ℝ) (hr : r ∈ Icc (4/5:ℝ) 1) : exceptionalRadialMoment a b φ r ≤ D :=
    (hE (mem_image_of_mem _ hr)).trans (le_max_right _ _)
  have hCompact : IsCompact ((fun u => ‖φ.toFun u‖) '' Icc a b) :=
    isCompact_Icc.image φ.smooth.continuous.norm
  obtain ⟨M,hM⟩ := hCompact.bddAbove
  let M₀ := max 0 M
  have hw (u : ℝ) : |φ.toFun u| ≤ M₀ := by
    by_cases hu : u ∈ Icc a b
    · exact ((hM (mem_image_of_mem _ hu)).trans (le_max_right 0 M))
    · simp [hs u hu,M₀]
  let J := M₀^2*(b-a)/a^2
  let W := Real.sqrt (2*b/a)
  let F := (⌈2*W⌉₊:ℝ)+1
  let G := max 1 (2*W/a)
  have hb : 0 < b := ha.trans hab
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hG : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  refine ⟨(D/L)^2*F*G*J, by positivity,?_⟩
  intro q hq N Y hN hY s hsizes hn c cutoff hcut hc₀
  let T := poincareResolvent q
  let hT := (poincareResolvent_properties q).2.1.isSelfAdjoint
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let a' := (a/Y)/2
  let b' := max 1 b+1
  have ha' : 0 < a' := half_pos (div_pos ha hY₀)
  have hb' : 1 ≤ b' := by dsimp only [b']; linarith [le_max_left (1:ℝ) b]
  have hbB : b < b' := by dsimp only [b']; linarith [le_max_right (1:ℝ) b]
  have haA : a' < a/Y := by dsimp only [a']; linarith [div_pos ha hY₀]
  have haa : a/Y ≤ a := (div_le_iff₀ hY₀).2 (le_mul_of_one_le_right ha.le hY)
  have hbY : b/Y ≤ b := (div_le_iff₀ hY₀).2 (le_mul_of_one_le_right hb.le hY)
  have hblt : a' < b' := haA.trans_le (haa.trans (hab.le.trans hbB.le))
  let ψ := (φ.dilate hY₀).weakenLower haA.le
  let φ' := φ.weakenLower (haA.le.trans haa)
  have hd (u : ℝ) (hu : ψ.toFun u ≠ 0) : a/Y ≤ u ∧ u ≤ b/Y := by
    by_contra h
    exact hu (dilate_zero_outside hY₀ φ hs u h)
  have hsu (u : ℝ) (hu : u ∉ Ioo a' b') : ψ.toFun u = 0 ∧ φ'.toFun u = 0 := by
    refine ⟨not_ne_iff.mp (fun hz => hu ⟨haA.trans_le (hd u hz).1,
      (hd u hz).2.trans_lt (hbY.trans_lt hbB)⟩),?_⟩
    exact hs u (fun h => hu ⟨haA.trans_le (haa.trans h.1),h.2.trans_lt hbB⟩)
  have hp : ∃ u ∈ Icc a' b', 0 < φ'.toFun u := by
    obtain ⟨u,hu,hval⟩ := hφpos
    exact ⟨u,⟨(haA.le.trans haa).trans hu.1,hu.2.trans hbB.le⟩,hval⟩
  let m := exceptionalRadialMultiplier ha' hblt ψ φ' hφ hp
  let v := finiteRadialVector ha hq s hn c φ
  let g := exceptionalCutoffWeight T cutoff Y hY₀
  let g' := cutoff*m.restrict (spectrum ℝ T)
  have hV : finiteRadialVector ha' hq s hn c φ' = v := by
    unfold finiteRadialVector
    exact Finset.sum_congr rfl (fun n _ => congrArg (c n.val • ·)
      (RealRadialTest.weakenLower_vector φ (haA.le.trans haa) ha' ha hq (hn n.val n.property)))
  have hfg (r : spectrum ℝ T) : |g r| ≤ (D/L)*|g' r| := by
    change |cutoff r*Y^resolventBesselOrder r.val| ≤
      (D/L)*|cutoff r*m (r:ℝ)|
    by_cases hr : cutoff r = 0
    · simp [hr]
    have hr' : (r:ℝ) ∈ Icc (4/5:ℝ) 1 := by by_contra hh; exact hr (hcut r hh)
    have hnum := exceptionalRadialMoment_dilate_lower ha' ha hab.le hY haA.le
      (hbY.trans hbB.le) φ hφ hs (r:ℝ)
    have hposD := exceptionalRadialMoment_pos ha' hblt φ' hφ hp (r:ℝ)
    have heD : exceptionalRadialMoment a' b' φ' r = exceptionalRadialMoment a b φ r := by
      rw [exceptionalRadialMoment_trim ha' (haA.le.trans haa) hab.le hbB.le φ' hs,
        exceptionalRadialMoment_eq ha hab.le] <;> rfl
    have hm : Y^resolventBesselOrder r.val ≤ (D/L)*m (r:ℝ) := by
      change _ ≤ (D/L)*(exceptionalRadialMoment a' b' ψ r / exceptionalRadialMoment a' b' φ' r)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hposD).2
      calc
        _ ≤ (Y^resolventBesselOrder r.val)*D := mul_le_mul_of_nonneg_left
          (by rw [heD]; exact hden _ hr') (by positivity)
        _ = (D/L)*(L*Y^resolventBesselOrder r.val) := by field_simp [hL.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hnum (div_nonneg hD.le hL.le)
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hY₀.le _),mul_left_comm (D/L)]
    exact mul_le_mul_of_nonneg_left (hm.trans (by gcongr; exact le_abs_self _)) (abs_nonneg _)
  have hcomp : ‖poincareSpectralMultiplier q g v‖ ≤ (D/L)*‖poincareSpectralMultiplier q g' v‖ :=
    norm_cfc_pair_le T hT g g' v (div_nonneg hD.le hL.le) hfg
  have hgeo := finite_exceptional_cusp_bound hq ha' hblt hb' ψ φ' hsu hφ hp hN hY₀ ha hb
    hd hsizes hn c cutoff hcut hc₀
  dsimp only at hgeo
  rw [hV] at hgeo
  have hMass := radialMass_dilate_le ha hab.le hY₀ φ hs hw
  let U := ∑ n ∈ s, ‖c n‖^2
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcoef : (∑ n ∈ s, poincareDensity (c n)) = ENNReal.ofReal U := by
    rw [show U = ∑ n ∈ s, ‖c n‖^2 from rfl,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rfl
  have hgeo' : (‖poincareSpectralMultiplier q g' v‖ₑ)^2 ≤
      ENNReal.ofReal (F*(1+(2*W/a)*(N*Y/q))*(U*J)) := by
    change _ ≤ ENNReal.ofReal (F*(1+(2*W/a)*(N*Y/q))) *
      ((∑ n ∈ s, poincareDensity (c n)) * ∫⁻ u in Ioi 0, hyperbolicDensityY u *
        poincareDensity ((φ.dilate hY₀).toFun u:ℂ)) at hgeo
    rw [hcoef] at hgeo
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ F*(1+(2*W/a)*(N*Y/q))),
      ENNReal.ofReal_mul hU]
    exact hgeo.trans (by gcongr)
  have hrgeo : ‖poincareSpectralMultiplier q g' v‖^2 ≤ F*(1+(2*W/a)*(N*Y/q))*(U*J) := by
    rw [enorm_sq_eq_ofReal] at hgeo'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hgeo'
  have hscale : 1+(2*W/a)*(N*Y/q) ≤ G*(1+N*Y/q) := by
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  change ‖poincareSpectralMultiplier q g v‖^2 ≤ _
  calc
    _ ≤ ((D/L)*‖poincareSpectralMultiplier q g' v‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcomp 2
    _ ≤ (D/L)^2*(F*(1+(2*W/a)*(N*Y/q))*(U*J)) := by rw [mul_pow]; gcongr
    _ ≤ (D/L)^2*(F*(G*(1+N*Y/q))*(U*J)) := by gcongr
    _ = _ := by change _ = (D/L)^2*F*G*J*(1+N*Y/q)*U; ring
end
end H1Spectrum
end
/- H1S1SameCuspGram -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def dilatedCuspSeed (n : ℤ) (P : ℝ) (w : ℝ → ℝ) (z : ℍ) : ℂ :=
  ((w (P*z.im)/Real.sqrt P : ℝ) : ℂ) * poincarePhase n z.re
def sameCuspDiagonal (P : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∫ y in Ioi (0:ℝ), ((w (P*y)^2/(P*y^2) : ℝ) : ℂ)
theorem dilatedCuspSeed_support {n : ℤ} {w : ℝ → ℝ} {P a b : ℝ} (hP : 0 < P)
    (hw : ∀ u ∉ Icc a b, w u = 0) (z : ℍ) (hne : dilatedCuspSeed n P w z ≠ 0) :
    z.im ∈ Icc (a/P) (b/P) := by
  have h : P*z.im ∈ Icc a b := by
    by_contra h
    exact hne (by simp [dilatedCuspSeed,hw _ h])
  exact ⟨(div_le_iff₀ hP).2 (by simpa only [mul_comm] using h.1),
    (le_div_iff₀ hP).2 (by simpa only [mul_comm] using h.2)⟩
private theorem strip_fubini_supported (F : ℝ × ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hs : ∀ p, p.2 ∉ Icc a b → F p = 0) :
    (∫ p in Ico (0:ℝ) 1 ×ˢ Ioi 0, F p ∂((volume : Measure ℝ).prod volume)) =
      (∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, F (x,y)) ∧
    IntegrableOn (fun y => ∫ x in Ico (0:ℝ) 1, F (x,y)) (Ioi (0:ℝ)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let S := Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
  let T := Ico (0:ℝ) 1 ×ˢ Icc a b
  have hT : MeasurableSet T := measurableSet_Ico.prod measurableSet_Icc
  have hi : IntegrableOn F T μ := (hF.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ico_subset_Icc_self Subset.rfl)
  have hrest : IntegrableOn F (S \ T) μ := by
    refine (show IntegrableOn (0 : ℝ × ℝ → ℂ) (S \ T) μ from integrable_zero _ _ _).congr_fun
      ?_ ((measurableSet_Ico.prod measurableSet_Ioi).diff hT)
    intro p hp
    exact (hs p (fun hy => hp.2 ⟨hp.1.1,hy⟩)).symm
  have hS : IntegrableOn F S μ := (hi.union hrest).mono_set (fun p hp =>
    if h : p ∈ T then Or.inl h else Or.inr ⟨hp,h⟩)
  have hr : μ.restrict S = (volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ))) :=
    (Measure.prod_restrict _ _).symm
  rw [IntegrableOn, hr] at hS
  constructor
  · change (∫ p in S, F p ∂μ) = _
    rw [hr]
    exact integral_prod_symm F hS
  · exact hS.swap.integral_prod_left
private theorem continuousAt_gramSingle {c P : ℝ} {n : ℤ} {w : ℝ → ℝ}
    (hc : 0 < c) (hP : 0 < P) (hw : Continuous w) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun t : ℝ × ℝ => gramSingleIntegrand 1 c P (n:ℝ) w t.1 t.2) p := by
  unfold gramSingleIntegrand gramSingleHeight
  fun_prop (disch := positivity)
private theorem gramSingle_zero_y {c P a b : ℝ} {n : ℤ} {w : ℝ → ℝ} (hP : 0 < P)
    (hw : ∀ u ∉ Icc a b, w u = 0) {y : ℝ} (hy : y ∉ Icc (a/P) (b/P)) (ξ : ℝ) :
    gramSingleIntegrand 1 c P (n:ℝ) w y ξ = 0 := by
  have h : w (P*y) = 0 := hw _ (fun h => hy
    ⟨(div_le_iff₀ hP).2 (by simpa only [mul_comm] using h.1),
      (le_div_iff₀ hP).2 (by simpa only [mul_comm] using h.2)⟩)
  simp [gramSingleIntegrand,h]
private theorem gramSingle_displacement_support {c P a b y ξ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hy : 0 < y) {n : ℤ} {w : ℝ → ℝ}
    (hs : ∀ u ∉ Icc a b, w u = 0)
    (hξ : gramSingleIntegrand 1 c P (n:ℝ) w y ξ ≠ 0) :
    ξ ∈ Icc (-Real.sqrt (b/a)) (Real.sqrt (b/a)) := by
  have hw₁ : P*y ∈ Icc a b := by
    by_contra h
    exact hξ (by simp [gramSingleIntegrand,hs _ h])
  have hw₂ : P*gramSingleHeight 1 c y ξ ∈ Icc a b := by
    by_contra h
    exact hξ (by simp [gramSingleIntegrand,hs _ h])
  exact gramSingleHeight_radius one_pos hc hy ha hw₁.2 hw₂.1
private theorem gramSingle_integrable_horizontal {c P a b y : ℝ} (hc : 0 < c) (hP : 0 < P)
    (ha : 0 < a) (hy : 0 < y) (n : ℤ) {w : ℝ → ℝ} (hw : Continuous w)
    (hs : ∀ u ∉ Icc a b, w u = 0) :
    Integrable (gramSingleIntegrand 1 c P (n:ℝ) w y) := by
  let F := gramSingleIntegrand 1 c P (n:ℝ) w y
  have hcont (ξ : ℝ) : ContinuousAt F ξ :=
    (continuousAt_gramSingle (n := n) hc hP hw (y,ξ) hy).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr hcont
  let R := Real.sqrt (b/a)
  apply hF.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
  intro ξ hξ
  exact gramSingle_displacement_support hc ha hy hs (show F ξ ≠ 0 from hξ)
private theorem dilatedCuspSeed_pair {q : ℕ} (p : SameCuspOrbit q) (n : ℤ)
    {P : ℝ} (hP : 0 < P) (w : ℝ → ℝ) (z : ℍ) :
    let A := sameCuspOrbitMatrix p
    let c := (p.1.val:ℝ)
    let ξ := c*z.re+(A 1 1:ℝ)
    dilatedCuspSeed n P w z * conj (dilatedCuspSeed n P w (A • z)) =
      ((z.im^2:ℝ):ℂ) *
        (poincarePhase n (-(A 1 1:ℝ)/c) * poincarePhase n (-(A 0 0:ℝ)/c) *
          gramSingleIntegrand 1 c P (n:ℝ) w z.im ξ) := by
  dsimp only
  let A := sameCuspOrbitMatrix p
  let c := (p.1.val:ℝ)
  let ξ := c*z.re+(A 1 1:ℝ)
  let D := ξ^2+(c*z.im)^2
  have hc : A 1 0 = (p.1.val:ℤ) := (sameCuspOrbitMatrix_entries p).2.1
  have hc₀ : A 1 0 ≠ 0 := by rw [hc]; exact_mod_cast p.1.property.1.ne'
  have him := (moebius_gram_coordinates A z hc₀).2
  have hphase := same_cusp_single_frequency_phase A z hc₀ n
  rw [hc] at him hphase
  push_cast at him hphase
  have hsplit : poincarePhase n (-((A 0 0:ℝ)+(A 1 1:ℝ))/c) =
      poincarePhase n (-(A 1 1:ℝ)/c) * poincarePhase n (-(A 0 0:ℝ)/c) := by
    rw [poincarePhase,poincarePhase,poincarePhase,← Complex.exp_add]
    congr 1
    push_cast
    ring
  change poincarePhase n z.re * conj (poincarePhase n (A • z).re) =
    poincarePhase n ((ξ+ξ/D)/c)*poincarePhase n (-((A 0 0:ℝ)+(A 1 1:ℝ))/c) at hphase
  have harg : poincarePhase n ((ξ+ξ/D)/c) =
      Complex.exp (((2*Real.pi*(ξ/c*((n:ℝ)+(n:ℝ)/D)) : ℝ):ℂ)*Complex.I) := by
    unfold poincarePhase
    congr 1
    push_cast
    ring
  have hr : ((w (P*z.im)/Real.sqrt P:ℝ):ℂ) * ((w (P*(A • z).im)/Real.sqrt P : ℝ):ℂ) =
      ((w (P*z.im)*w (P*(A • z).im)/P:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, ← pow_two, Real.sq_sqrt hP.le]
  unfold dilatedCuspSeed
  rw [map_mul, Complex.conj_ofReal]
  calc
    _ = ((w (P*z.im)*w (P*(A • z).im)/P:ℝ):ℂ) *
        (poincarePhase n z.re * conj (poincarePhase n (A • z).re)) := by
      rw [← hr]
      ring
    _ = _ := by
      rw [hphase, hsplit, harg, him]
      simp only [gramSingleIntegrand, gramSingleHeight, mul_one, div_one]
      let f := w (P*z.im)*w (P*(z.im/D))
      let e := Complex.exp (((2*Real.pi*(ξ/c*((n:ℝ)+(n:ℝ)/D)) : ℝ):ℂ)*Complex.I)
      let θ := poincarePhase n (-(A 1 1:ℝ)/c)*poincarePhase n (-(A 0 0:ℝ)/c)
      change ((f/P:ℝ):ℂ)*(e*θ) = ((z.im^2:ℝ):ℂ)*(θ*(((1/(P*z.im^2)*f:ℝ):ℂ)*e))
      have he : ((f/P:ℝ):ℂ) = ((z.im^2:ℝ):ℂ)*((1/(P*z.im^2)*f:ℝ):ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hP.ne',z.im_ne_zero]
      rw [he]
      ring
private theorem dilatedCuspSeed_diagonal_integral (n : ℤ)
    {P a b : ℝ} (hP : 0 < P) (ha : 0 < a) {w : ℝ → ℝ}
    (hw : Continuous w) (hs : ∀ u ∉ Icc a b, w u = 0) :
    (∫ z in translationStrip, dilatedCuspSeed n P w z * conj (dilatedCuspSeed n P w z)) =
      sameCuspDiagonal P w := by
  let F (p : ℝ × ℝ) : ℂ := ((w (P*p.2)^2/(P*p.2^2) : ℝ):ℂ)
  have hpair (z : ℍ) : dilatedCuspSeed n P w z * conj (dilatedCuspSeed n P w z) =
      ((z.im^2:ℝ):ℂ)*F (z.re,z.im) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hph : ‖poincarePhase n z.re‖ = 1 := by
      unfold poincarePhase
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    rw [dilatedCuspSeed, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt hP.le]
    simp only [F,← Complex.ofReal_mul]
    congr 1
    field_simp [hP.ne',z.im_ne_zero]
  simp_rw [hpair]
  rw [integral_translationStrip_cancel_density F]
  have hF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (a/P) (b/P)) := by
    intro p hp
    have hp₀ : 0 < p.2 := (div_pos ha hP).trans_le hp.2.1
    apply ContinuousAt.continuousWithinAt
    dsimp [F]
    fun_prop (disch := positivity)
  have hzero (p : ℝ × ℝ) (hp : p.2 ∉ Icc (a/P) (b/P)) : F p = 0 := by
    have h : w (P*p.2) = 0 := hs _ (fun h => hp
      ⟨(div_le_iff₀ hP).2 (by simpa only [mul_comm] using h.1),
        (le_div_iff₀ hP).2 (by simpa only [mul_comm] using h.2)⟩)
    simp [F,h]
  rw [(strip_fubini_supported F (div_pos ha hP) hF hzero).1]
  simp [F,sameCuspDiagonal,Real.volume_Ico]
private def sameCuspHorizontalTerm {q : ℕ} (p : SameCuspOrbit q) (n : ℤ)
    (P : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℂ :=
  let A := sameCuspOrbitMatrix p
  let c := (p.1.val:ℝ)
  poincarePhase n (-(A 1 1:ℝ)/c) * poincarePhase n (-(A 0 0:ℝ)/c) *
    ∫ x in Ico (0:ℝ) 1, gramSingleIntegrand 1 c P (n:ℝ) w y (c*x+(A 1 1:ℝ))
private theorem dilatedCuspSeed_offdiagonal_integral {q : ℕ} (p : SameCuspOrbit q) (n : ℤ)
    {P a b : ℝ} (hP : 0 < P) (ha : 0 < a) {w : ℝ → ℝ}
    (hw : Continuous w) (hs : ∀ u ∉ Icc a b, w u = 0) :
    let A := sameCuspOrbitMatrix p
    (∫ z in translationStrip, dilatedCuspSeed n P w z * conj (dilatedCuspSeed n P w (A • z))) =
      (∫ y in Ioi (0:ℝ), sameCuspHorizontalTerm p n P w y) ∧
    IntegrableOn (sameCuspHorizontalTerm p n P w) (Ioi (0:ℝ)) := by
  dsimp only
  let A := sameCuspOrbitMatrix p
  let c := (p.1.val:ℝ)
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast p.1.property.1
  let phase := poincarePhase n (-(A 1 1:ℝ)/c) * poincarePhase n (-(A 0 0:ℝ)/c)
  let F := fun t : ℝ × ℝ => phase * gramSingleIntegrand 1 c P (n:ℝ) w t.2 (c*t.1+(A 1 1:ℝ))
  have hF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (a/P) (b/P)) := by
    intro t ht
    have ht₀ : 0 < t.2 := (div_pos ha hP).trans_le ht.2.1
    apply ContinuousAt.continuousWithinAt
    have hG := continuous_snd.prodMk ((continuous_const.mul continuous_fst).add continuous_const :
      Continuous (fun u : ℝ × ℝ => c*u.1+(A 1 1:ℝ)))
    have hGC : ContinuousAt (fun u : ℝ × ℝ => (u.2,c*u.1+(A 1 1:ℝ))) t := hG.continuousAt
    have hFK := (continuousAt_gramSingle (n := n) hc hP hw (t.2,c*t.1+(A 1 1:ℝ)) ht₀).comp
      (f := fun u : ℝ × ℝ => (u.2,c*u.1+(A 1 1:ℝ))) hGC
    change ContinuousAt ((fun _ : ℝ × ℝ => phase) *
      (fun u : ℝ × ℝ => gramSingleIntegrand 1 c P (n:ℝ) w u.2 (c*u.1+(A 1 1:ℝ)))) t
    exact continuousAt_const.mul hFK
  have hzero (t : ℝ × ℝ) (ht : t.2 ∉ Icc (a/P) (b/P)) : F t = 0 := by
    simp only [F,gramSingle_zero_y (n := n) hP hs ht,mul_zero]
  obtain ⟨hint,hfi⟩ := strip_fubini_supported F (div_pos ha hP) hF hzero
  have hHor (y : ℝ) : (∫ x in Ico (0:ℝ) 1, F (x,y)) = sameCuspHorizontalTerm p n P w y := by
    simp only [F,integral_const_mul,sameCuspHorizontalTerm,A,c,phase]
  refine ⟨?_,by simpa only [hHor] using hfi⟩
  simp_rw [dilatedCuspSeed_pair p n hP w]
  change (∫ z in translationStrip, ((z.im^2:ℝ):ℂ)*F (z.re,z.im)) = _
  rw [integral_translationStrip_cancel_density F,hint]
  simp_rw [hHor]
private theorem sameCuspHorizontalTerm_zero {q : ℕ} (p : SameCuspOrbit q) (n : ℤ)
    {P a b y : ℝ} (ha : 0 < a) (hy : 0 < y)
    {w : ℝ → ℝ} (hs : ∀ u ∉ Icc a b, w u = 0)
    (hk : p.2.2 ∉ sameCuspTranslates (Real.sqrt (b/a))) :
    sameCuspHorizontalTerm p n P w y = 0 := by
  have hc : 0 < (p.1.val:ℝ) := by exact_mod_cast p.1.property.1
  have hzero (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      gramSingleIntegrand 1 (p.1.val:ℝ) P (n:ℝ) w y
        ((p.1.val:ℝ)*x+(sameCuspOrbitMatrix p 1 1:ℝ)) = 0 := by
    by_contra h
    have hξ := gramSingle_displacement_support hc ha hy hs h
    exact hk (mem_sameCuspTranslates_of_displacement p ⟨hx.1,hx.2.le⟩ (abs_le.mpr hξ))
  simp only [sameCuspHorizontalTerm]
  rw [setIntegral_congr_fun measurableSet_Ico hzero]
  simp
private theorem sameCusp_gram_one_modulus {q : ℕ} (c : SameCuspModulus q) (n : ℤ)
    {P a b : ℝ} (hP : 0 < P) (ha : 0 < a) {w : ℝ → ℝ}
    (hw : Continuous w) (hs : ∀ u ∉ Icc a b, w u = 0) :
    (∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates (Real.sqrt (b/a)),
      ∫ z in translationStrip,
        dilatedCuspSeed n P w z * conj (dilatedCuspSeed n P w (sameCuspOrbitMatrix ⟨c,v,k⟩ • z))) =
      ((c.val:ℝ)⁻¹) •
        (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-n) * gramSingleKernel 1 (c.val:ℝ) P (n:ℝ) w) := by
  classical
  let J := sameCuspTranslates (Real.sqrt (b/a))
  let U (v : (ZMod c.val)ˣ) (k : ℤ) := sameCuspHorizontalTerm ⟨c,v,k⟩ n P w
  have hc : 0 < (c.val:ℝ) := by exact_mod_cast c.property.1
  have hi (v : (ZMod c.val)ˣ) (k : ℤ) : IntegrableOn (U v k) (Ioi (0:ℝ)) :=
    (dilatedCuspSeed_offdiagonal_integral ⟨c,v,k⟩ n hP ha hw hs).2
  simp_rw [(dilatedCuspSeed_offdiagonal_integral _ n hP ha hw hs).1]
  change (∑ v : (ZMod c.val)ˣ, ∑ k ∈ J, ∫ y in Ioi (0:ℝ), U v k y) = _
  simp_rw [← integral_finsetSum J (fun k _ => hi _ k)]
  rw [← integral_finsetSum _ (fun v _ => integrable_finsetSum J (fun k _ => hi v k))]
  have hpoint (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      (∑ v : (ZMod c.val)ˣ, ∑ k ∈ J, U v k y) =
      (c.val:ℝ)⁻¹ • (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-n) *
        ∫ ξ : ℝ, gramSingleIntegrand 1 (c.val:ℝ) P (n:ℝ) w y ξ) := by
    have hz (v : (ZMod c.val)ˣ) (k : ℤ) (hk : k ∉ J) : U v k y = 0 :=
      sameCuspHorizontalTerm_zero ⟨c,v,k⟩ n ha hy hs hk
    calc
      _ = ∑ v : (ZMod c.val)ˣ, ∑' k, U v k y := Finset.sum_congr rfl
        (fun v _ => (tsum_eq_sum (hz v)).symm)
      _ = _ := sameCusp_horizontal_sum c n n (gramSingle_integrable_horizontal hc hP ha hy n hw hs)
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  simp only [integral_smul, integral_const_mul, gramSingleKernel]
theorem sameCusp_dilated_gram {q : ℕ} (n : ℤ) {P a b : ℝ} (hP : 0 < P) (ha : 0 < a)
    {w : ℝ → ℝ} (hw : Continuous w) (hs : ∀ u ∉ Icc a b, w u = 0)
    (hInv : ∀ h : translationSubgroup q, ∀ z, dilatedCuspSeed n P w (h • z) = dilatedCuspSeed n P w z)
    (hΦ : Measurable (gamma0PoincareSeries q (dilatedCuspSeed n P w))) :
    let Φ := gamma0PoincareSeries q (dilatedCuspSeed n P w)
    (∫ z in gamma0PoincareDomain q, Φ z * conj (Φ z)) = sameCuspDiagonal P w +
      ∑ c ∈ sameCuspModuli q ⌊Real.sqrt (b/a)*P/a⌋₊, ((c.val:ℝ)⁻¹) •
        (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-n) * gramSingleKernel 1 (c.val:ℝ) P (n:ℝ) w) := by
  have hSeed : Continuous (dilatedCuspSeed n P w) :=
    (Complex.continuous_ofReal.comp ((hw.comp (continuous_const.mul continuous_im)).div_const _)).mul
      ((continuous_poincarePhase n).comp continuous_re)
  have h := sameCusp_finite_gram (div_pos ha hP) hSeed hInv hΦ (dilatedCuspSeed_support hP hs)
  dsimp only at h ⊢
  have hratio : b/P/(a/P) = b/a := by field_simp [hP.ne',ha.ne']
  have hcap : Real.sqrt (b/a)/(a/P) = Real.sqrt (b/a)*P/a := by
    field_simp [hP.ne',ha.ne']
  rw [hratio,hcap] at h
  rw [h,dilatedCuspSeed_diagonal_integral n hP ha hw hs]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact sameCusp_gram_one_modulus c n hP ha hw hs
end
end H1.ShortC2
end
/- H1S1SameCuspWeil -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
private theorem norm_sameCuspDiagonal_le {w : ℝ → ℝ} {P a b M : ℝ} (hP : 0 < P)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hw : ∀ u, |w u| ≤ M) (hs : ∀ u ∉ Icc a b, w u = 0) :
    ‖sameCuspDiagonal P w‖ ≤ M^2*(b-a)/a^2 := by
  let f (y : ℝ) := ((w (P*y)^2/(P*y^2):ℝ):ℂ)
  let s := Icc (a/P) (b/P)
  have hzero (y : ℝ) (hy : y ∉ s) : f y = 0 := by
    have h := hs (P*y) (fun h => hy
      ⟨(div_le_iff₀ hP).2 (by simpa only [mul_comm] using h.1),
        (le_div_iff₀ hP).2 (by simpa only [mul_comm] using h.2)⟩)
    simp [f,h]
  have hres : sameCuspDiagonal P w = ∫ y in s, f y := by
    unfold sameCuspDiagonal
    change (∫ y in Ioi (0:ℝ), f y) = _
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hy => (div_pos ha hP).trans_le hy.1) (fun y hy => hzero y hy.2)
  have hb (y : ℝ) (hy : y ∈ s) : ‖f y‖ ≤ M^2*(P/a^2) := by
    have hy₀ : 0 < y := (div_pos ha hP).trans_le hy.1
    have hlow : a ≤ P*y := by rw [mul_comm]; exact (div_le_iff₀ hP).1 hy.1
    have hrec : (P*y^2)⁻¹ ≤ P/a^2 := by
      rw [← one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [pow_le_pow_left₀ ha.le hlow 2]
    have hf : 0 ≤ w (P*y)^2/(P*y^2) := by positivity
    rw [show f y = ((w (P*y)^2/(P*y^2):ℝ):ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hf, div_eq_mul_inv]
    have hsquare : w (P*y)^2 ≤ M^2 := by
      rw [← sq_abs (w (P*y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw _) 2
    exact mul_le_mul hsquare hrec
      (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
  rw [hres]
  have hlen : 0 ≤ b/P-a/P := sub_nonneg.mpr (div_le_div_of_nonneg_right hab hP.le)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := s)
    isCompact_Icc.measure_lt_top hb
  calc
    _ ≤ (M^2*(P/a^2))*((volume s).toReal) := h
    _ = _ := by
      rw [show s = Icc (a/P) (b/P) from rfl,Real.volume_Icc,ENNReal.toReal_ofReal hlen]
      field_simp [ha.ne',hP.ne']
      <;> ring
private theorem sum_moduli_inverseSqrt_le (q C : ℕ) :
    (∑ c ∈ sameCuspModuli q C, (Real.sqrt (c.val:ℝ))⁻¹) ≤ 2*Real.sqrt (C:ℝ) := by
  classical
  let J := sameCuspModuli q C
  have hle : J.image Subtype.val ⊆ Finset.Icc 1 C := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_Icc.2 ⟨k.property.1,(mem_sameCuspModuli k).1 hk⟩
  calc
    _ = ∑ c ∈ J.image Subtype.val, (Real.sqrt (c:ℝ))⁻¹ :=
      (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑ c ∈ Finset.Icc 1 C, (Real.sqrt (c:ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hle (fun _ _ _ => by positivity)
    _ ≤ _ := gram_inverseSqrt_sum_le C
section
private theorem norm_sameCuspWeil_term_le (hEst : ArithmeticInputs) {q : ℕ} (c : SameCuspModulus q) {n : ℤ} (hn : n ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) {J : ℂ} (hJ : ‖J‖ ≤ A) :
    ‖((c.val:ℝ)⁻¹) • (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-n)*J)‖ ≤
      (A*Real.sqrt (n.natAbs:ℝ)) * (c.val.divisors.card:ℝ) * (Real.sqrt (c.val:ℝ))⁻¹ := by
  let G := c.val.gcd ((((-n:ℤ):ZMod c.val).val).gcd (-n).natAbs)
  have hc : 0 < (c.val:ℝ) := by exact_mod_cast c.property.1
  have hg : (G:ℝ) ≤ n.natAbs := by
    have h := Nat.dvd_trans (Nat.gcd_dvd_right c.val _)
      (Nat.gcd_dvd_right (((-n:ℤ):ZMod c.val).val) (-n).natAbs)
    rw [Int.natAbs_neg] at h
    dsimp only [G]
    rw [Int.natAbs_neg]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h
  have hK := completeKloosterman_weil_zmod hEst c.val ((-n:ℤ):ZMod c.val) (-n)
  change _ ≤ (c.val.divisors.card:ℝ)*Real.sqrt (G:ℝ)*Real.sqrt (c.val:ℝ) at hK
  have hroot : (c.val:ℝ)⁻¹ * Real.sqrt (c.val:ℝ) = (Real.sqrt (c.val:ℝ))⁻¹ := by
    rw [← div_eq_inv_mul]
    apply (div_eq_iff hc.ne').2
    calc
      _ = (Real.sqrt (c.val:ℝ))^2 / Real.sqrt (c.val:ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hc).ne']
      _ = _ := by rw [Real.sq_sqrt hc.le,div_eq_inv_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),norm_mul]
  calc
    _ ≤ (c.val:ℝ)⁻¹ * (((c.val.divisors.card:ℝ) * Real.sqrt (n.natAbs:ℝ) *
          Real.sqrt (c.val:ℝ)) * A) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hJ (norm_nonneg _) (by positivity)) (by positivity)
      exact hK.trans (by gcongr)
    _ = (A*Real.sqrt (n.natAbs:ℝ)) * (c.val.divisors.card:ℝ) *
        ((c.val:ℝ)⁻¹ * Real.sqrt (c.val:ℝ)) := by ring
    _ = _ := by rw [hroot]
end
section
theorem norm_sameCusp_dilated_gram_growth (hEst : ArithmeticInputs) {n : ℤ} (hn : n ≠ 0)
    {a b ε M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) (hM : 0 ≤ M)
    {w : ℝ → ℝ} (hw : Continuous w) (hbound : ∀ u, |w u| ≤ M)
    (hs : ∀ u ∉ Icc a b, w u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (P : ℝ), 1 ≤ P →
      (∀ h : translationSubgroup q, ∀ z, dilatedCuspSeed n P w (h • z) = dilatedCuspSeed n P w z) →
      Measurable (gamma0PoincareSeries q (dilatedCuspSeed n P w)) →
      let Φ := gamma0PoincareSeries q (dilatedCuspSeed n P w)
      ‖∫ z in gamma0PoincareDomain q, Φ z * conj (Φ z)‖ ≤ C * P ^ (1/2+ε) := by
  obtain ⟨D,hD,hDiv⟩ := H1Head.divisorCard_powerEnvelope ε hε
  let R := Real.sqrt (b/a)
  let A := M^2*(2*(b-a)*R/a^2)
  let B := M^2*(b-a)/a^2
  let K := A*Real.sqrt (n.natAbs:ℝ)*D
  have hb : 0 < b := ha.trans_le hab
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨B+2*K*(R/a)^(1/2+ε),by positivity,?_⟩
  intro q P hP hInv hΦ
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  let J := sameCuspModuli q ⌊R*P/a⌋₊
  let f (c : SameCuspModulus q) :=
    ((c.val:ℝ)⁻¹) •
      (completeKloosterman c.val ((-n:ℤ):ZMod c.val) (-n) * gramSingleKernel 1 (c.val:ℝ) P (n:ℝ) w)
  have hBound (c : SameCuspModulus q) (hc : c ∈ J) :
      ‖f c‖ ≤ K * (R*P/a)^ε * (Real.sqrt (c.val:ℝ))⁻¹ := by
    have hcap : (c.val:ℝ) ≤ R*P/a := (Nat.cast_le.mpr ((mem_sameCuspModuli c).1 hc)).trans
      (Nat.floor_le (by positivity))
    have hc₀ : 0 < (c.val:ℝ) := by exact_mod_cast c.property.1
    have hker := norm_gramSingleKernel_le w one_pos hc₀ hP₀ ha hab hM hbound hs (ε := (n:ℝ))
    have hw := norm_sameCuspWeil_term_le hEst c hn hA hker
    have hd : (c.val.divisors.card:ℝ) ≤ D*(R*P/a)^ε :=
      (hDiv c.val).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc₀.le hcap hε.le) (zero_le_one.trans hD))
    calc
      _ ≤ (A*Real.sqrt (n.natAbs:ℝ)) * (c.val.divisors.card:ℝ) *
          (Real.sqrt (c.val:ℝ))⁻¹ := hw
      _ ≤ (A*Real.sqrt (n.natAbs:ℝ)) * (D*(R*P/a)^ε) *
          (Real.sqrt (c.val:ℝ))⁻¹ := by gcongr
      _ = _ := by dsimp only [K]; ring
  have hoff : ‖∑ c ∈ J, f c‖ ≤ 2*K*(R*P/a)^(1/2+ε) := by
    calc
      _ ≤ ∑ c ∈ J, ‖f c‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ J, K * (R*P/a)^ε * (Real.sqrt (c.val:ℝ))⁻¹ :=
        Finset.sum_le_sum hBound
      _ ≤ (K*(R*P/a)^ε)*(2*Real.sqrt (R*P/a)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact (sum_moduli_inverseSqrt_le q _).trans
          (by gcongr; exact Nat.floor_le (by positivity))
      _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add (div_pos (mul_pos (Real.sqrt_pos.2 (div_pos hb ha)) hP₀) ha)]
        ring
  dsimp only
  rw [sameCusp_dilated_gram n hP₀ ha hw hs hInv hΦ]
  change ‖sameCuspDiagonal P w + ∑ c ∈ J, f c‖ ≤ _
  calc
    _ ≤ B+2*K*(R*P/a)^(1/2+ε) :=
      (norm_add_le _ _).trans (add_le_add (norm_sameCuspDiagonal_le hP₀ ha hab hM hbound hs) hoff)
    _ = B+(2*K*(R/a)^(1/2+ε))*P^(1/2+ε) := by
      rw [show R*P/a = (R/a)*P by ring, Real.mul_rpow (by positivity) hP₀.le]
      ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hB
        (Real.one_le_rpow hP (by positivity))) le_rfl
end
end
end H1.ShortC2
end
/- H1S1SingleFrequencyNorm -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private theorem radialHalfPlane_dilate_eq {a Y : ℝ} (φ : RealRadialTest a) (hY : 0 < Y)
    {n : ℤ} (hn : n ≠ 0) (z : ℍ) :
    poincareRadialHalfPlane n (fun u => ((φ.dilate hY).toFun u:ℂ)) z =
      dilatedCuspSeed n ((n.natAbs:ℝ)*Y) φ.toFun z := by
  have hN : 0 < (n.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  simp only [poincareRadialHalfPlane,poincareRadialMode,RealRadialTest.dilate_apply,dilatedCuspSeed,
    Real.sqrt_mul hN.le,Complex.ofReal_div,Complex.ofReal_mul]
  rw [show Y*((n.natAbs:ℝ)*z.im) = ((n.natAbs:ℝ)*Y)*z.im by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
private theorem norm_sq_radialVector_eq_gram {q : ℕ} {a : ℝ}
    (ha : 0 < a) (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (φ : RealRadialTest a) :
    let Φ := gamma0PoincareSeries q (poincareRadialHalfPlane n (fun u => (φ.toFun u:ℂ)))
    ‖φ.vector ha hq hn‖^2 = ‖∫ z in gamma0PoincareDomain q, Φ z * conj (Φ z)‖ := by
  let v := φ.vector ha hq hn
  let Φ := gamma0PoincareSeries q (poincareRadialHalfPlane n (fun u => (φ.toFun u:ℂ)))
  change ‖v‖^2 = _
  have he : ((‖v‖^2 : ℝ):ℂ) = ∫ z in gamma0PoincareDomain q, Φ z * conj (Φ z) := by
    change ((‖v.val‖^2 : ℝ):ℂ) = _
    have hi : ((‖v.val‖:ℝ):ℂ)^2 = ⟪v.val,v.val⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v.val).symm
    rw [Complex.ofReal_pow, hi, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [φ.vector_ae ha hq hn] with z hz
    change ⟪v.val z, v.val z⟫_ℂ = Φ z * conj (Φ z)
    rw [hz] <;> rfl
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖v‖)] using congrArg norm he
section
theorem RealRadialTest.norm_sq_dilate_vector_le (hEst : ArithmeticInputs) {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    {n : ℤ} (hn : n ≠ 0) (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q) (Y : ℝ) (hY : 1 ≤ Y),
      ‖(φ.dilate (zero_lt_one.trans_le hY)).vector (div_pos ha (zero_lt_one.trans_le hY)) hq hn‖^2 ≤
        C*Y^(1/2+ε) := by
  have hN : (1:ℝ) ≤ (n.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hCompact : IsCompact ((fun u => ‖φ.toFun u‖) '' Icc a b) :=
    isCompact_Icc.image φ.smooth.continuous.norm
  obtain ⟨M,hM⟩ := hCompact.bddAbove
  let M₀ := max 0 M
  have hbound (u : ℝ) : |φ.toFun u| ≤ M₀ := by
    by_cases hu : u ∈ Icc a b
    · simpa only [Real.norm_eq_abs] using
        (hM (mem_image_of_mem (fun t => ‖φ.toFun t‖) hu)).trans (le_max_right 0 M)
    · simp [hs u hu,M₀]
  obtain ⟨C,hC,h⟩ := norm_sameCusp_dilated_gram_growth hEst hn ha hab hε
    (le_max_left 0 M) φ.smooth.continuous hbound hs
  refine ⟨C*(n.natAbs:ℝ)^(1/2+ε),by positivity,?_⟩
  intro q hq Y hY
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  let ψ := φ.dilate hY₀
  let seed := poincareRadialHalfPlane n (fun u => (ψ.toFun u:ℂ))
  let P := (n.natAbs:ℝ)*Y
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hN hY
  have hseed : seed = dilatedCuspSeed n P φ.toFun := funext (radialHalfPlane_dilate_eq φ hY₀ hn)
  have hp : ∀ h : translationSubgroup q, ∀ z, seed (h • z) = seed z :=
    radialHalfPlane_translation q n _
  have hN₀ := zero_lt_one.trans_le hN
  have hHeight (z : ℍ) (hz : seed z ≠ 0) : a/P ≤ z.im :=
    (dilatedCuspSeed_support (zero_lt_one.trans_le hP) hs z (by rwa [hseed] at hz)).1
  have hΦ : Continuous (gamma0PoincareSeries q seed) :=
    continuous_of_upperHalfPlane_chart
      (gamma0PoincareSeries_contDiffAt q (div_pos ha (zero_lt_one.trans_le hP)) hHeight
        (contDiffAt_radialHalfPlane n (Complex.ofRealCLM.contDiff.comp ψ.smooth)))
  have hInv' (g : translationSubgroup q) (z : ℍ) :
      dilatedCuspSeed n P φ.toFun (g • z) = dilatedCuspSeed n P φ.toFun z := by
    rw [← hseed]
    exact hp g z
  have hMeas' : Measurable (gamma0PoincareSeries q (dilatedCuspSeed n P φ.toFun)) := by
    rw [← hseed]
    exact hΦ.measurable
  have hg := h q P hP hInv' hMeas'
  rw [norm_sq_radialVector_eq_gram (div_pos ha hY₀) hq hn ψ]
  change ‖∫ z in gamma0PoincareDomain q,
    gamma0PoincareSeries q seed z * conj (gamma0PoincareSeries q seed z)‖ ≤ _
  rw [hseed]
  exact hg.trans (le_of_eq (by dsimp only [P]; rw [Real.mul_rpow hN₀.le hY₀.le,mul_assoc]))
end
end
end H1.ShortC2
end
/- H1S1SingleFrequencyGap -/
section
open Set Topology
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private theorem resolventBesselOrder_fourth_lt {r : ℝ} (hr : 16/19 < r) :
    1/4 < resolventBesselOrder r := by
  have hr₀ : 0 < r := (by norm_num : (0:ℝ) < 16/19).trans hr
  have hm : max r (1/2) = r := max_eq_left (by linarith)
  have hi : r⁻¹ < 19/16 := by
    rw [← one_div,div_lt_iff₀ hr₀]
    linarith only [hr]
  rw [resolventBesselOrder,hm]
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by linarith)]
  linarith
private theorem monotone_resolventBesselOrder : Monotone resolventBesselOrder := by
  intro r s hrs
  have hpos : 0 < max r (1/2) := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right _ _)
  have hi : (max s (1/2))⁻¹ ≤ (max r (1/2))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hpos (max_le_max_right _ hrs)
  exact Real.sqrt_le_sqrt (sub_le_sub_left hi _)
section
theorem poincare_radial_low_cutoff_vanish (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a b lo : ℝ} (ha : 0 < a) (hab : a < b) (hlo : 16/19 < lo)
    (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (hφ : ∀ u, 0 ≤ φ.toFun u) (hpos : ∃ u ∈ Icc a b, 0 < φ.toFun u)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo 1 → cutoff r = 0) :
    poincareSpectralMultiplier q cutoff (φ.vector ha hq hn) = 0 := by
  let T := poincareResolvent q
  let α := resolventBesselOrder lo
  let ε := α-1/4
  have hα : 1/4 < α := resolventBesselOrder_fourth_lt hlo
  have hε : 0 < ε := sub_pos.mpr hα
  let β := 1/4+ε/2
  have hαβ : β < α := by dsimp only [β,ε]; linarith
  let W : ℝ → PoincareSpectralSpace q := fun Y =>
    if hY : 1 ≤ Y then
      (φ.dilate (zero_lt_one.trans_le hY)).vector (div_pos ha (zero_lt_one.trans_le hY)) hq hn
    else 0
  let v := φ.vector ha hq hn
  let L := Real.exp (-(2*Real.pi*b*Real.exp 1))/2 * radialSqrtMoment a b φ.toFun
  have hL : 0 < L := mul_pos (by positivity) (radialSqrtMoment_pos ha hab φ.smooth.continuous hφ hpos)
  have hcut' (r : spectrum ℝ T) (hr : (r:ℝ) ∉ Icc (4/5:ℝ) 1) : cutoff r = 0 := by
    apply hcut
    intro h
    exact hr ⟨(by linarith only [hlo] : (4/5:ℝ) ≤ lo).trans h.1,h.2⟩
  obtain ⟨E,hE⟩ := (isCompact_Icc.image (exceptionalRadialMoment_continuous
    (b := b) ha φ) : IsCompact (exceptionalRadialMoment a b φ '' Icc (4/5:ℝ) 1)).bddAbove
  let D := max 1 E
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hden (r : ℝ) (hr : r ∈ Icc (4/5:ℝ) 1) : exceptionalRadialMoment a b φ r ≤ D :=
    (hE (mem_image_of_mem _ hr)).trans (le_max_right _ _)
  have hmul (Y : ℝ) (hY : 1 ≤ Y) :
      ∃ m : C(spectrum ℝ T,ℝ),
        poincareSpectralMultiplier q cutoff (W Y) = poincareSpectralMultiplier q (cutoff*m) v ∧
        ∀ r, cutoff r ≠ 0 → (L/D)*Y^α ≤ |m r| := by
    have hY₀ : 0 < Y := zero_lt_one.trans_le hY
    let a' := (a/Y)/2
    let b' := max 1 b+1
    have ha' : 0 < a' := half_pos (div_pos ha hY₀)
    have hb' : 1 ≤ b' := by dsimp only [b']; linarith [le_max_left (1:ℝ) b]
    have hbB : b < b' := by dsimp only [b']; linarith [le_max_right (1:ℝ) b]
    have haA : a' < a/Y := by dsimp only [a']; linarith [div_pos ha hY₀]
    have haa : a/Y ≤ a := (div_le_iff₀ hY₀).2 (le_mul_of_one_le_right ha.le hY)
    have hbY : b/Y ≤ b := (div_le_iff₀ hY₀).2 (le_mul_of_one_le_right (ha.trans hab).le hY)
    have hblt : a' < b' := haA.trans_le (haa.trans (hab.le.trans hbB.le))
    let ψ := (φ.dilate hY₀).weakenLower haA.le
    let φ' := φ.weakenLower (haA.le.trans haa)
    have hsu (u : ℝ) (hu : u ∉ Ioo a' b') : ψ.toFun u = 0 ∧ φ'.toFun u = 0 := by
      have hv : Y*u ∉ Icc a b := fun hv =>
        hu ⟨haA.trans_le ((div_le_iff₀ hY₀).2 (by simpa only [mul_comm] using hv.1)),
          ((le_div_iff₀ hY₀).2 (by simpa only [mul_comm] using hv.2)).trans_lt (hbY.trans_lt hbB)⟩
      refine ⟨?_, hs u (fun hv => hu ⟨haA.trans_le (haa.trans hv.1),hv.2.trans_lt hbB⟩)⟩
      change φ.toFun (Y*u)/Real.sqrt Y = 0
      rw [hs _ hv, zero_div]
    have hp : ∃ u ∈ Icc a' b', 0 < φ'.toFun u := by
      obtain ⟨u,hu,hval⟩ := hpos
      exact ⟨u,⟨(haA.le.trans haa).trans hu.1,hu.2.trans hbB.le⟩,hval⟩
    let M := exceptionalRadialMultiplier ha' hblt ψ φ' hφ hp
    refine ⟨M.restrict (spectrum ℝ T),?_⟩
    constructor
    · have h := poincare_exceptional_radial_multiplier hq hn ha' hblt hb' ψ φ'
        hsu hφ hp cutoff hcut'
      dsimp only at h
      rw [show ψ.vector ha' hq hn = W Y by
        rw [show W Y = (φ.dilate hY₀).vector (div_pos ha hY₀) hq hn by simp only [W,dif_pos hY]]
        exact RealRadialTest.weakenLower_vector (φ.dilate hY₀) haA.le ha' (div_pos ha hY₀) hq hn,
        show φ'.vector ha' hq hn = v from
          RealRadialTest.weakenLower_vector φ (haA.le.trans haa) ha' ha hq hn] at h
      exact h
    · intro r hr
      have hr' : (r:ℝ) ∈ Icc lo 1 := by
        by_contra hh
        exact hr (hcut r hh)
      have hr'' : (r:ℝ) ∈ Icc (4/5:ℝ) 1 :=
        ⟨(by linarith only [hlo] : (4/5:ℝ) ≤ lo).trans hr'.1,hr'.2⟩
      have hτ : α ≤ resolventBesselOrder (r:ℝ) := monotone_resolventBesselOrder hr'.1
      have hnum := exceptionalRadialMoment_dilate_lower ha' ha hab.le hY haA.le
        (hbY.trans hbB.le) φ hφ hs (r:ℝ)
      have hposD := exceptionalRadialMoment_pos ha' hblt φ' hφ hp (r:ℝ)
      have heD : exceptionalRadialMoment a' b' φ' r = exceptionalRadialMoment a b φ r := by
        rw [exceptionalRadialMoment_trim ha' (haA.le.trans haa) hab.le hbB.le φ' hs,
          exceptionalRadialMoment_eq ha hab.le] <;> rfl
      change (L/D)*Y^α ≤ |exceptionalRadialMoment a' b' ψ r / exceptionalRadialMoment a' b' φ' r|
      apply le_trans _ (le_abs_self _)
      apply (le_div_iff₀ hposD).2
      calc
        _ ≤ ((L/D)*Y^α)*D := mul_le_mul_of_nonneg_left (by rw [heD]; exact hden r hr'') (by positivity)
        _ = L*Y^α := by field_simp [hD.ne']
        _ ≤ L*Y^resolventBesselOrder (r:ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY hτ) hL.le
        _ ≤ _ := hnum
  choose m hm using hmul
  let M : ℝ → C(spectrum ℝ T,ℝ) := fun Y => if hY : 1 ≤ Y then m Y hY else 0
  obtain ⟨C,hC,hNorm⟩ := RealRadialTest.norm_sq_dilate_vector_le hEst ha hab.le hε hn φ hs
  have hgrowth (Y : ℝ) (hY : 1 ≤ Y) : ‖W Y‖ ≤ Real.sqrt C*Y^β := by
    have hY₀ : 0 < Y := zero_lt_one.trans_le hY
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have he : (Y^β)^2 = Y^(1/2+ε) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hY₀.le]
      congr 1
      dsimp only [β]
      push_cast
      ring
    rw [mul_pow,Real.sq_sqrt hC,he]
    simpa only [W,dif_pos hY] using hNorm q hq Y hY
  refine poincareSpectralMultiplier_vanish_of_growth q cutoff v W M (div_pos hL hD) hαβ
    ?_ ?_ hgrowth
  · intro Y hY
    rw [show M Y = m Y hY from dif_pos hY]
    exact (hm Y hY).1
  · intro Y hY r hr
    rw [show M Y = m Y hY from dif_pos hY]
    exact (hm Y hY).2 r hr
end
end
end H1Spectrum
end
/- H1S1RadialGapClosure -/
section
open Set Topology
open H1.ShortC2
namespace H1Spectrum
noncomputable section
section
theorem poincare_radial_low_cutoff_vanish_all (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a lo : ℝ} (ha : 0 < a) (hlo : 16/19 < lo) (φ : RealRadialTest a)
    (cutoff : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hcut : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc lo 1 → cutoff r = 0) :
    poincareSpectralMultiplier q cutoff (φ.vector ha hq hn) = 0 := by
  obtain ⟨b₀,hb₀⟩ := φ.zero_above
  let b := max a b₀
  let A := a/2
  let B := b+1
  have haA : A < a := by dsimp only [A]; linarith
  have hAb : a ≤ b := le_max_left _ _
  have hBb : b < B := by dsimp only [B]; linarith
  have hA : 0 < A := half_pos ha
  have hAB : A < B := (haA.trans_le hAb).trans hBb
  have hs (u : ℝ) (hu : u ∉ Icc a b) : φ.toFun u = 0 := by
    by_cases hh : a ≤ u
    · have hb : b < u := lt_of_not_ge fun h => hu ⟨hh,h⟩
      exact hb₀ u ((le_max_right _ _).trans_lt hb)
    · exact φ.zero_below u (lt_of_not_ge hh)
  let θ (u : ℝ) := Real.smoothTransition ((u-A)/A) * Real.smoothTransition (B-u)
  have hθ : ContDiff ℝ 1 θ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hθ₀ (u : ℝ) : 0 ≤ θ u := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hθs (u : ℝ) (hu : u ∉ Icc A B) : θ u = 0 := by
    by_cases huA : A ≤ u
    · have hBu : B < u := lt_of_not_ge fun hh => hu ⟨huA,hh⟩
      simp [θ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hBu.le)]
    · have h : (u-A)/A ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (lt_of_not_ge huA).le) hA.le
      simp [θ,Real.smoothTransition.zero_of_nonpos h]
  have hθone (u : ℝ) (hu : u ∈ Icc a b) : θ u = 1 := by
    have h₁ : 1 ≤ (u-A)/A := (le_div_iff₀ hA).2 (by dsimp only [A]; linarith [hu.1])
    have h₂ : 1 ≤ B-u := by dsimp only [B]; linarith [hu.2]
    simp [θ,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂]
  let η : RealRadialTest A := ⟨θ,hθ,
    fun u hu => hθs u (fun h => hu.not_ge h.1),
    ⟨B,fun u hu => hθs u (fun h => hu.not_ge h.2)⟩⟩
  have hCompact : IsCompact ((fun u => ‖φ.toFun u‖) '' Icc a b) :=
    isCompact_Icc.image φ.smooth.continuous.norm
  obtain ⟨M,hM⟩ := hCompact.bddAbove
  let L := max 1 M
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let Z := η.smul L
  let φ' := φ.weakenLower haA.le
  let U := φ'.add Z
  have hZ (u : ℝ) : 0 ≤ Z.toFun u := mul_nonneg hL.le (hθ₀ u)
  have hU (u : ℝ) : 0 ≤ U.toFun u := by
    change 0 ≤ φ.toFun u + L*θ u
    by_cases hu : u ∈ Icc a b
    · have hc : |φ.toFun u| ≤ L := (hM (mem_image_of_mem _ hu)).trans (le_max_right _ _)
      rw [hθone u hu,mul_one]
      linarith [(abs_le.mp hc).1]
    · rw [hs u hu,zero_add]
      exact hZ u
  have hZs (u : ℝ) (hu : u ∉ Icc A B) : Z.toFun u = 0 := by
    change L*θ u = 0
    rw [hθs u hu,mul_zero]
  have hUs (u : ℝ) (hu : u ∉ Icc A B) : U.toFun u = 0 := by
    change φ.toFun u + Z.toFun u = 0
    rw [hs u (fun h => hu ⟨haA.le.trans h.1,h.2.trans hBb.le⟩),hZs u hu,zero_add]
  let u₀ := (a+A)/2
  have huA : A < u₀ := by dsimp only [u₀]; linarith
  have hua : u₀ < a := by dsimp only [u₀]; linarith
  have huB : u₀ < B := (hua.trans_le hAb).trans hBb
  have hZpos : 0 < Z.toFun u₀ := mul_pos hL (mul_pos
    (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr huA) hA))
    (Real.smoothTransition.pos_of_pos (sub_pos.mpr huB)))
  have hUpos : 0 < U.toFun u₀ := by
    change 0 < φ.toFun u₀ + Z.toFun u₀
    rw [φ.zero_below u₀ hua,zero_add]
    exact hZpos
  have hZu := poincare_radial_low_cutoff_vanish hEst hq hn hA hAB hlo Z hZs hZ
    ⟨u₀,⟨huA.le,huB.le⟩,hZpos⟩ cutoff hcut
  have hUu := poincare_radial_low_cutoff_vanish hEst hq hn hA hAB hlo U hUs hU
    ⟨u₀,⟨huA.le,huB.le⟩,hUpos⟩ cutoff hcut
  change poincareSpectralMultiplier q cutoff ((φ'.add Z).vector hA hq hn) = 0 at hUu
  rwa [RealRadialTest.vector_add,map_add,RealRadialTest.weakenLower_vector _ _ _ ha,hZu,add_zero] at hUu
end
end
end H1Spectrum
end
/- H1S1SpectralGapEndpoint -/
section
open Real Set
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private theorem cfc_apply_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (f g : C(spectrum ℝ T,ℝ)) (v : H) : cfcHom hT (f-g) v = cfcHom hT f v-cfcHom hT g v := by
  rw [map_sub,sub_apply]
private theorem spectrum_real_le_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) (r : spectrum ℝ T) : (r:ℝ) ≤ ‖T‖ := by
  have hr : ‖(r:ℝ)‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem r.property
  exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hr)
private theorem cfc_vanish_through_endpoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v : H) {a b : ℝ}
    (hb : ∀ r : spectrum ℝ T, (r:ℝ) ≤ b)
    (hvan : ∀ lo > a, ∀ f : C(spectrum ℝ T,ℝ),
      (∀ r : spectrum ℝ T, (r:ℝ) ∉ Icc lo b → f r = 0) → cfcHom hT f v = 0)
    (g : C(spectrum ℝ T,ℝ)) (hg : ∀ r : spectrum ℝ T, (r:ℝ) ≤ a → g r = 0) : cfcHom hT g v = 0 := by
  let S := spectrum ℝ T
  letI : CompactSpace S := isCompact_iff_compactSpace.1 (spectrum.isCompact (𝕜 := ℝ) T)
  let u := cfcHom hT g v
  change u = 0
  by_contra hu
  have hu₀ := norm_pos_iff.2 hu
  have hv : 0 < ‖v‖+1 := by positivity
  let η := ‖u‖/(‖v‖+1)
  have hη : 0 < η := div_pos hu₀ hv
  let g' : C(S,ℝ) := ⟨fun r => max 0 (g r-η)+min 0 (g r+η),
    (continuous_const.max (g.continuous.sub continuous_const)).add
      (continuous_const.min (g.continuous.add continuous_const))⟩
  have hzero (r : S) (hr : |g r| ≤ η) : g' r = 0 := by
    have h := abs_le.1 hr
    change max 0 (g r-η)+min 0 (g r+η) = 0
    rw [max_eq_left (sub_nonpos.2 h.2),min_eq_left (by linarith only [h.1]),add_zero]
  have hErr (r : S) : |g r-g' r| ≤ η := by
    rcases le_or_gt (g r) η with hr | hr
    · rcases le_or_gt (-η) (g r) with hs | hs
      · have hab := abs_le.2 ⟨hs,hr⟩
        rwa [hzero r hab,sub_zero]
      · change |g r-(max 0 (g r-η)+min 0 (g r+η))| ≤ η
        rw [max_eq_left (sub_nonpos.2 hr),min_eq_right (by linarith only [hs]),zero_add]
        rw [show g r-(g r+η) = -η by ring,abs_neg,abs_of_nonneg hη.le]
    · change |g r-(max 0 (g r-η)+min 0 (g r+η))| ≤ η
      rw [max_eq_right (sub_nonneg.2 hr.le),min_eq_left (by linarith only [hr,hη]),add_zero]
      rw [show g r-(g r-η) = η by ring,abs_of_nonneg hη.le]
  let K := {r : S | η ≤ |g r|}
  have hK : IsCompact K := (isClosed_le continuous_const g.continuous.abs).isCompact
  have hvanish : cfcHom hT g' v = 0 := by
    by_cases hne : K.Nonempty
    · obtain ⟨r₀,hr₀,hlo⟩ := hK.exists_isMinOn hne continuous_subtype_val.continuousOn
      have hhi : a < (r₀:ℝ) := lt_of_not_ge (fun h => by
        have h' : η ≤ |g r₀| := hr₀
        rw [hg r₀ h,abs_zero] at h'
        exact hη.not_ge h')
      refine hvan (r₀:ℝ) hhi g' (fun r hr => ?_)
      apply hzero
      exact le_of_not_gt (fun h => hr ⟨hlo (show r ∈ K from h.le),hb r⟩)
    · have hzero' : g' = 0 := by
        ext r
        exact hzero r (le_of_not_gt (fun h => hne ⟨r,h.le⟩))
      rw [hzero',map_zero,zero_apply]
  have ht := norm_cutoff_le_of_pointwise T hT
    (g-g') 1 v hη.le (fun r => by
      change |g r-g' r| ≤ η*|(1:ℝ)|
      rw [abs_one,mul_one]
      exact hErr r)
  rw [map_sub,sub_apply,hvanish,sub_zero,map_one,ContinuousLinearMap.one_apply] at ht
  have hb : η*‖v‖ < ‖u‖ := calc
    _ < η*(‖v‖+1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = _ := div_mul_cancel₀ _ hv.ne'
  exact hb.not_ge ht
section
theorem poincare_radial_low_cutoff_vanish_through_endpoint (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0)
    {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a) (g : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hg : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ≤ 16/19 → g r = 0) :
    poincareSpectralMultiplier q g (φ.vector ha hq hn) = 0 := by
  rcases subsingleton_or_nontrivial (PoincareSpectralSpace q) with h | h
  · exact Subsingleton.elim _ _
  let T := poincareResolvent q
  have h₁ (r : spectrum ℝ T) : (r:ℝ) ≤ 1 :=
    (spectrum_real_le_norm T r).trans (poincareResolvent_properties q).2.2
  exact cfc_vanish_through_endpoint T (poincareResolvent_properties q).2.1.isSelfAdjoint _ h₁
    (fun lo hlo f hf => poincare_radial_low_cutoff_vanish_all hEst hq hn ha hlo φ f hf) g hg
end
section
theorem poincare_finiteRadial_low_cutoff_vanish_through_endpoint (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a) {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0)
    (c : ℤ → ℂ) (g : C(spectrum ℝ (poincareResolvent q),ℝ))
    (hg : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ≤ 16/19 → g r = 0) :
    poincareSpectralMultiplier q g (finiteRadialVector ha hq s hn c φ) = 0 := by
  unfold finiteRadialVector
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [map_smul,poincare_radial_low_cutoff_vanish_through_endpoint hEst hq (hn n.val n.property) ha φ g hg,smul_zero]
end
private def clampedExceptionalWeight (q : ℕ) (g : C(spectrum ℝ (poincareResolvent q),ℝ))
    (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ (poincareResolvent q),ℝ) :=
  g*⟨fun r => Y^(min (resolventBesselOrder (r:ℝ)) (1/4)),
    continuous_const.rpow ((continuous_resolventBesselOrder.comp continuous_subtype_val).min continuous_const)
      (fun _ => Or.inl hY.ne')⟩
section
private theorem poincare_exceptionalWeight_eq_clamped (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a) {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0)
    (c : ℤ → ℂ) (g : C(spectrum ℝ (poincareResolvent q),ℝ)) {Y : ℝ} (hY : 0 < Y) :
    poincareSpectralMultiplier q (exceptionalCutoffWeight (poincareResolvent q) g Y hY) (finiteRadialVector ha hq s hn c φ) =
      poincareSpectralMultiplier q (clampedExceptionalWeight q g Y hY) (finiteRadialVector ha hq s hn c φ) := by
  let T := poincareResolvent q
  let S := spectrum ℝ T
  let f₁ : C(S,ℝ) := exceptionalCutoffWeight T g Y hY
  let f₂ : C(S,ℝ) := clampedExceptionalWeight q g Y hY
  let f : C(S,ℝ) := f₁-f₂
  have h := poincare_finiteRadial_low_cutoff_vanish_through_endpoint hEst hq ha φ hn c f (fun r hr => by
    change g r*Y^resolventBesselOrder (r:ℝ)-g r*Y^(min (resolventBesselOrder (r:ℝ)) (1/4)) = 0
    rw [min_eq_left (resolventBesselOrder_le_fourth hr),sub_self])
  let v := finiteRadialVector ha hq s hn c φ
  have he : poincareSpectralMultiplier q (f₁-f₂) v = poincareSpectralMultiplier q f₁ v-
      poincareSpectralMultiplier q f₂ v :=
    cfc_apply_sub T (poincareResolvent_properties q).2.1.isSelfAdjoint f₁ f₂ v
  change poincareSpectralMultiplier q (f₁-f₂) v = 0 at h
  rwa [he,sub_eq_zero] at h
end
section
theorem finiteRadial_exceptional_norm_sq_amplify (hEst : ArithmeticInputs) {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a) {s : Finset ℤ} (hn : ∀ n ∈ s, n ≠ 0)
    (c : ℤ → ℂ) (g : C(spectrum ℝ (poincareResolvent q),ℝ)) {Y Z : ℝ} (hZ : 0 < Z) (hZY : Z ≤ Y) :
    let v := finiteRadialVector ha hq s hn c φ
    ‖poincareSpectralMultiplier q (exceptionalCutoffWeight (poincareResolvent q) g Y (hZ.trans_le hZY)) v‖^2 ≤
      (Y/Z)^(1/2:ℝ)*‖poincareSpectralMultiplier q (exceptionalCutoffWeight (poincareResolvent q) g Z hZ) v‖^2 := by
  dsimp only
  rw [poincare_exceptionalWeight_eq_clamped hEst hq ha φ hn c g (hZ.trans_le hZY),
    poincare_exceptionalWeight_eq_clamped hEst hq ha φ hn c g hZ]
  let T := poincareResolvent q
  let v := finiteRadialVector ha hq s hn c φ
  let B := (Y/Z)^(1/4:ℝ)
  have hB : 0 ≤ B := rpow_nonneg (div_nonneg (hZ.trans_le hZY).le hZ.le) _
  have hP (r : spectrum ℝ T) : |clampedExceptionalWeight q g Y (hZ.trans_le hZY) r| ≤
      B*|clampedExceptionalWeight q g Z hZ r| := by
    let τ := min (resolventBesselOrder (r:ℝ)) (1/4)
    have hτ : τ ≤ 1/4 := min_le_right _ _
    have hY := hZ.trans_le hZY
    change |g r*Y^τ| ≤ B*|g r*Z^τ|
    have he : Y^τ = (Y/Z)^τ*Z^τ := by
      rw [← mul_rpow (div_nonneg hY.le hZ.le) hZ.le,div_mul_cancel₀ _ hZ.ne']
    rw [abs_mul,abs_mul,abs_of_nonneg (rpow_nonneg hY.le _),abs_of_nonneg (rpow_nonneg hZ.le _),he,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le ((one_le_div hZ).2 hZY) hτ) (by positivity)
  have h := norm_cutoff_le_of_pointwise T (poincareResolvent_properties q).2.1.isSelfAdjoint _ _ v hB hP
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow]
  congr 1
  dsimp only [B]
  calc
    _ = ((Y/Z)^(1/4:ℝ))^(2:ℝ) := (Real.rpow_natCast _ 2).symm
    _ = _ := by rw [← Real.rpow_mul (div_nonneg (hZ.trans_le hZY).le hZ.le)]; norm_num
end
section
theorem finite_exceptional_power_weight_single_level_through_gap (hEst : ArithmeticInputs) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (φ : RealRadialTest a) (hs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (hφ : ∀ u, 0 ≤ φ.toFun u) (hφpos : ∃ u ∈ Icc a b, 0 < φ.toFun u) :
    ∃ C ≥ 0, ∀ {q : ℕ} (hq : 0 < q) {N Y : ℝ} (hN : 0 < N) (hY : 1 ≤ Y)
      {s : Finset ℤ} (hsizes : ∀ n ∈ s, N ≤ (n.natAbs:ℝ) ∧ (n.natAbs:ℝ) ≤ 2*N)
      (hn : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ)
      (g : C(spectrum ℝ (poincareResolvent q),ℝ))
      (hgs : ∀ r : spectrum ℝ (poincareResolvent q), (r:ℝ) ∉ Icc (4/5:ℝ) 1 → g r = 0)
      (hg : ∀ r, |g r| ≤ 1),
      ‖poincareSpectralMultiplier q
        (exceptionalCutoffWeight (poincareResolvent q) g Y (zero_lt_one.trans_le hY))
        (finiteRadialVector ha hq s hn c φ)‖^2 ≤
        C*(1+sqrt (N*Y/q))*(1+sqrt (N/q))*(∑ n ∈ s, ‖c n‖^2) := by
  obtain ⟨C,hC,hBound⟩ := finite_exceptional_power_weight_le ha hab φ hs hφ hφpos
  refine ⟨2*C,by positivity,?_⟩
  intro q hq N Y hN hY s hsizes hn c g hgs hg
  let T := poincareResolvent q
  let v := finiteRadialVector ha hq s hn c φ
  let U := ∑ n ∈ s, ‖c n‖^2
  let t := N/q
  have ht : 0 < t := div_pos hN (Nat.cast_pos.2 hq)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let E (Z : ℝ) := if hZ : 1 ≤ Z then
    ‖poincareSpectralMultiplier q (exceptionalCutoffWeight T g Z (zero_lt_one.trans_le hZ)) v‖^2 else 0
  have hE (Z : ℝ) (hZ : 1 ≤ Z) : E Z =
      ‖poincareSpectralMultiplier q (exceptionalCutoffWeight T g Z (zero_lt_one.trans_le hZ)) v‖^2 := dif_pos hZ
  have hbase (Z : ℝ) (hZ : 1 ≤ Z) : E Z ≤ C*U*(1+t*Z) := by
    rw [hE Z hZ]
    exact (hBound hq hN hZ hsizes hn c g hgs hg).trans_eq (by dsimp only [t,U]; ring)
  have hamp (Z : ℝ) (hZ : 1 ≤ Z) (hZY : Z ≤ Y) : E Y ≤ sqrt (Y/Z)*E Z := by
    rw [hE Y hY,hE Z hZ,sqrt_eq_rpow]
    exact finiteRadial_exceptional_norm_sq_amplify hEst hq ha φ hn c g (zero_lt_one.trans_le hZ) hZY
  have h := exceptional_single_level_le E ht (mul_nonneg hC hU) hY hbase hamp
  rw [hE Y hY] at h
  refine h.trans_eq ?_
  change 2*(C*U)*(1+sqrt ((N/q)*Y))*(1+sqrt (N/q)) = 2*C*(1+sqrt (N*Y/q))*(1+sqrt (N/q))*U
  rw [show (N/q)*Y = N*Y/q by ring]
  ring
end
end
end H1Spectrum
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory Set
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open H1.ShortC2 H1Spectrum
noncomputable section
open scoped ENNReal NNReal
private theorem energyGraf_eq (q : ℕ) :
    Submodule.span ℂ {u : PoincareGraph q | ∃ f : ℍ → ℂ,
      (∀ z : ℍ, ContDiffAt ℝ 1 (f ∘ UpperHalfPlane.ofComplex) (z:ℂ)) ∧
      (∀ (g : effectiveGamma0 q) z, f (g • z) = f z) ∧
      ∃ (h : MemLp f 2 (volume.restrict (gamma0PoincareDomain q)))
        (hx : MemLp (scaledDerivative f 1) 2 (volume.restrict (gamma0PoincareDomain q)))
        (hy : MemLp (scaledDerivative f Complex.I) 2 (volume.restrict (gamma0PoincareDomain q))),
          u = WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (hx.toLp _,hy.toLp _))}
      = poincareGraphCore q := by
  unfold poincareGraphCore
  congr 1
  ext u
  constructor
  · rintro ⟨f,hf,hi,h,hx,hy,rfl⟩
    exact ⟨⟨f,hf,hi,h,hx,hy⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.toFun,f.smooth,f.invariant,f.value_mem,f.x_mem,f.y_mem,rfl⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem h2_sharp_from_prime_power_weil :
  (∀ p k:ℕ,∀ hp:p.Prime,∀ a d:ℤ,(¬ (p:ℤ)∣a∨¬ (p:ℤ)∣d)→letI:NeZero (p^k):=⟨pow_ne_zero _ hp.ne_zero⟩
 ‖∑ u:ZMod (p^k),if IsUnit u then
 ZMod.stdAddChar ((a:ZMod (p^k))*u+(d:ZMod (p^k))*u⁻¹) else 0‖
 ≤ ((k+1:ℕ):ℝ)*sqrt (p^k:ℕ)) →
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G:ℕ→Subgroup A.range:=fun q=>(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ(q:ℕ):Measure ℍ:=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹•fdo)
 ∀ (f:ℝ→ℝ)(a b:ℝ),
 0<a→a<b→ ContDiff ℝ 1 f→(∀ y∉Set.Icc a b,f y=0)→(∀ y,0≤f y)→(∃ y∈Set.Icc a b,0<f y)→∃ C≥(0:ℝ),∀ q:ℕ,0<q→∀ (τ:Multiplicative ℤ→*G q),(∀ k,(τ k:A.range)=A.rangeRestrict (ModularGroup.T^k.toAdd))→∀ m:Measure ℍ,m=μ q→let H:=Lp ℂ 2 m
 let X:=WithLp 2 (H×WithLp 2 (H×H))
 let d(f:ℍ→ℂ)(v:ℂ)(z:ℍ):ℂ:=(z.im:ℂ)*fderiv ℝ (f∘ofComplex) z v
 ∀ B:Submodule ℂ X,B=Submodule.span ℂ {u|∃ f:ℍ→ℂ,
 (∀ z:ℍ,ContDiffAt ℝ 1 (f∘ofComplex) (z:ℂ))∧(∀ (γ:G q) z,f (γ•z)=f z)∧∃ (h:MemLp f 2 m)(h₁:MemLp (d f 1) 2 m)(h₂:MemLp (d f Complex.I) 2 m),
 u=WithLp.toLp 2 (h.toLp f,WithLp.toLp 2 (h₁.toLp (d f 1),h₂.toLp (d f Complex.I)))}→let p:X→L[ℂ] H:=WithLp.fstL 2 ℂ _ _
 let Z:=B.map p.toLinearMap
 let E:=B.topologicalClosure
 let S:=Z.topologicalClosure
 ∀ [CompleteSpace E] [CompleteSpace S] [ContinuousFunctionalCalculus ℝ (S→L[ℂ] S) IsSelfAdjoint],
 ∀ (J:E→L[ℂ] S),(∀ x,(J x).val=p x.val)→let T:S→L[ℂ] S:=J.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=E) (F:=S) J)
 ∀ hT:IsSelfAdjoint T,
 
 ∀ (N Y:ℝ)(U:Finset ℤ)(c:ℤ→ℂ),0<N→1≤Y→(∀ n∈U,n≠0∧(n.natAbs:ℝ)∈Set.Icc N (2*N))→let F(z:ℍ):ℂ:=∑' j:G q⧸τ.range,(let x:=j.out⁻¹•z; ∑ n∈U,c n*((f (n.natAbs*x.im):ℂ)*Complex.exp (n*(2*π*Complex.I)*(x.re:ℂ))/((sqrt n.natAbs:ℝ):ℂ)))
 ∀ (v:S),(v.val:ℍ→ℂ)=ᵐ[m] F→∀ g w:C(spectrum ℝ T,ℝ),(∀ r:spectrum ℝ T,(r:ℝ)∉Set.Icc (4/5:ℝ) 1→ g r=0)→(∀ r,|g r|≤1)→(∀ r:spectrum ℝ T,w r=g r*Y^(sqrt (5/4-(max (r:ℝ) (1/2))⁻¹)))→‖cfcHom hT w v‖^2≤C*(1+sqrt (N*Y/q))*(1+sqrt (N/q))*(∑ n∈U,‖c n‖^2) := by
  intro hW A G μ f a b ha hab hf hs hfp hpos
  let hEst : ArithmeticInputs := ⟨hW⟩
  let φ : RealRadialTest a := ⟨f,hf,
    (fun y hy => hs y (fun h => hy.not_ge h.1)),
    ⟨b,fun y hy => hs y (fun h => hy.not_ge h.2)⟩⟩
  obtain ⟨C,hC,h⟩ := finite_exceptional_power_weight_single_level_through_gap hEst ha hab φ hs hfp hpos
  refine ⟨C,hC,?_⟩
  intro q hq τ hτ m hm
  subst m
  intro H X d B hB p Z E S hE hS hCFC J hJ T hT
  intro N Y U c hN hY hU F v hv g r hgs hg' hrg
  have heτ : τ = effectiveTranslation q := by
    apply MonoidHom.ext
    intro k
    apply Subtype.ext
    exact hτ k
  subst τ
  have heB : B = poincareGraphCore q := hB.trans (energyGraf_eq q)
  clear hB
  subst B
  have heJ : J = energyGraphProjection (poincareValueProjection q) (poincareGraphCore q) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact hJ x
  subst J
  let nn : ∀ n ∈ U, n ≠ 0 := fun n hn => (hU n hn).1
  have hev : v = finiteRadialVector ha hq U nn c φ := by
    apply Subtype.ext
    apply Lp.ext
    refine hv.trans ?_
    have hvec := (finiteRadialVector_ae ha hq U nn c φ).symm
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun z => ?_) hvec
    simp only [F,gamma0PoincareSeries,poincareSeries,poincareCosetRep,translationSubgroup,φ,poincareRadialSeed,poincarePhase]
    refine tsum_congr (fun j => ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [poincareAmplitude]
    (try push_cast) <;> ring!
  subst v
  have her : r = exceptionalCutoffWeight (poincareResolvent q) g Y (zero_lt_one.trans_le hY) := by
    ext t
    exact hrg t
  subst r
  exact h hq hN hY (fun n hn => (hU n hn).2) nn c g hgs hg'
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/-- Exact proof for the direct parent hypothesis. -/
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 :=
  h2_sharp_from_prime_power_weil
