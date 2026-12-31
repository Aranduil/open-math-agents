import OMAStatements.S_mo_121104
import Mathlib

-- Problem: Soluble affine twists of an irreducible polynomial, MO 121104
-- Source: https://mathoverflow.net/questions/121104 (Vesselin Dimitrov's explicit variant)
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The height input follows the Belyi argument of Langevin and Elkies.
-- The rational Belyi construction adapts constantterm/gln (Apache-2.0).
-- The elementary crossing form of abc follows OpenAI, Apache-2.0,
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- via @laurilehtinen and @ddanila in ABC.abc.variants.lt_constant_mul.R3.

/- For an odd-degree form use the height bound proved below, including the
extra linear factor at infinity. It bounds the height of a rational point
on a squarefree twist d by a constant times d^(1/2+epsilon) in degree five.
The last step uses an elementary estimate for integers with a divisor
near the square root to recover a strict density saving there. In even
degree a local obstruction at primes without a root suffices. -/

/-
Adapted from constantterm/gln, licensed under Apache-2.0.
https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/TeichmullerForms/LGroup/Belyi/Polynomials.lean
This version keeps the coefficients rational throughout and evaluates in ℂ.
-/
namespace GLNApprox
open Polynomial

lemma belyi_comp {S T : Set ℂ} {f g : ℚ[X]} (hg : g.natDegree ≠ 0)
    (hT : ∀ z : ℂ, z ∈ T ∨ aeval z (derivative g) = 0 →
      aeval z g = (0 : ℂ) ∨ aeval z g = (1 : ℂ))
    (hf : f.natDegree ≠ 0)
    (hS : ∀ z : ℂ, z ∈ S ∨ aeval z (derivative f) = 0 → aeval z f ∈ T) :
    (g.comp f).natDegree ≠ 0 ∧ ∀ z : ℂ, z ∈ S ∨ aeval z (derivative (g.comp f)) = 0 →
      aeval z (g.comp f) = (0 : ℂ) ∨ aeval z (g.comp f) = (1 : ℂ) := by
  refine ⟨by simp [natDegree_comp, hg, hf], fun z hz => ?_⟩
  rw [derivative_comp, map_mul, mul_eq_zero, aeval_comp, ← or_assoc] at hz
  rw [aeval_comp]
  exact hT _ (hz.imp_left (hS z))

-- Choosing the exponent ratio places the extra critical point at b.
lemma belyi_exists_eval_eq {a b c : ℚ} (hab : a < b) (hbc : b < c) : ∃ f : ℚ[X], f.natDegree ≠ 0 ∧
    f.eval a = f.eval c ∧ ∀ z : ℂ, aeval z f.derivative = 0 → z = a ∨ z = b ∨ z = c := by
  obtain ⟨m, n, h⟩ : ∃ m n : ℕ, (m + 1 : ℚ) / (n + 1) = (b - a) / (c - b) := by
    have hr := div_pos (sub_pos.2 hab) (sub_pos.2 hbc)
    generalize (b - a) / (c - b) = r at hr
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt (Rat.num_pos.2 hr)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
    exact ⟨m, n, by simpa [hm, hn] using r.num_div_den⟩
  rw [div_eq_div_iff n.cast_add_one_ne_zero (sub_pos.2 hbc).ne'] at h
  replace h : (m + 1 : ℂ) * (c - b) = (b - a) * (n + 1) := mod_cast h
  refine ⟨(X - C a) ^ (m + 1) * (X - C c) ^ (n + 1), by simp [natDegree_mul, X_sub_C_ne_zero], by simp,
    fun z hz => ?_⟩
  have h₀ : (m + n + 2 : ℂ) ≠ 0 := by norm_cast
  have h₁ : (m + n + 2) * ((z - a) ^ m * (z - b) * (z - c) ^ n) = 0 := by
    simp [derivative_pow] at hz
    linear_combination hz + (z - a) ^ m * (z - c) ^ n * h
  simp only [mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at h₁
  tauto

-- Identifying two of three ordered points shrinks the set of rational values.
lemma belyi_finset (S : Finset ℚ) :
    ∃ g : ℚ[X], g.natDegree ≠ 0 ∧ ∀ z : ℂ,
      z ∈ algebraMap ℚ ℂ '' (S : Set ℚ) ∨ aeval z (derivative g) = 0 →
      aeval z g = (0 : ℂ) ∨ aeval z g = (1 : ℂ) := by
  obtain ⟨n, hn⟩ : ∃ n, S.card ≤ n + 2 := ⟨_, le_self_add⟩
  induction n generalizing S with
    (obtain ⟨T, hST, hT⟩ := Infinite.exists_superset_card_eq S _ hn)
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT
    have h : a - b ≠ 0 := sub_ne_zero.2 hab
    have hc : (a : ℂ) - b ≠ 0 := sub_ne_zero.2 (mod_cast hab)
    refine ⟨C (a - b)⁻¹ * (X - C b), by simp [natDegree_C_mul, h], ?_⟩
    rintro z (⟨r, hr, rfl⟩ | hz)
    · have hr' : r = a ∨ r = b := by simpa using hST hr
      rcases hr' with rfl | rfl <;> simp [hc]
    · simp [hc] at hz
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a : Fin (n + 3) ↪o ℚ, ∀ i, a i ∈ T := ⟨_, T.orderEmbOfFin_mem hT⟩
    have hab : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := a.strictMono zero_lt_one
    have hbc : a ⟨1, by omega⟩ < a ⟨2, by omega⟩ := a.strictMono (Nat.lt_succ_self 1)
    obtain ⟨f, hf, he, hc⟩ := belyi_exists_eval_eq hab hbc
    have : (T.image f.eval).card < T.card := Finset.card_image_le.lt_of_ne fun h =>
      (hab.trans hbc).ne (Finset.injOn_of_card_image_eq h (ha _) (ha _) he)
    obtain ⟨g, hg, hg'⟩ := ih (T.image f.eval) (by omega)
    refine ⟨g.comp f, belyi_comp hg hg' hf ?_⟩
    intro z hz
    obtain ⟨r, hr, rfl⟩ : z ∈ algebraMap ℚ ℂ '' (T : Set ℚ) := by
      rcases hz with ⟨r, hr, rfl⟩ | hz
      · exact ⟨r, hST hr, rfl⟩
      · obtain rfl | rfl | rfl := hc z hz <;> exact ⟨_, ha _, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hr, (aeval_algebraMap_apply_eq_algebraMap_eval ..).symm⟩

lemma belyi_roots {p : ℚ[X]} (hp : p ≠ 0) (T : Finset ℚ) :
    ∃ g : ℚ[X], g.natDegree ≠ 0 ∧ ∀ z : ℂ,
      z ∈ p.rootSet ℂ ∪ algebraMap ℚ ℂ '' (T : Set ℚ) ∨ aeval z (derivative g) = 0 →
      aeval z g = (0 : ℂ) ∨ aeval z g = (1 : ℂ) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p T with | _ n ih
  by_cases h₀ : p.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h₀
    simpa only [rootSet_C, Set.empty_union] using belyi_finset T
  -- In ℚ[X] modulo p', the minimal polynomial of the class of p vanishes
  -- at every critical value of p and has degree at most the degree of p'.
  let B := AdjoinRoot.powerBasis (f := p.derivative) (by simpa using h₀)
  have := B.finite
  let v := AdjoinRoot.mk p.derivative p
  have hv := minpoly.ne_zero_of_finite ℚ v
  obtain ⟨g, hg, hg'⟩ := ih _ (((minpoly.natDegree_le v).trans_eq B.finrank).trans_lt
    (hn ▸ natDegree_derivative_lt h₀)) hv (insert 0 (T.image p.eval)) rfl
  refine ⟨g.comp p, belyi_comp hg hg' h₀ ?_⟩
  rintro z ((hz | ⟨r, hr, rfl⟩) | hz)
  · exact .inr ⟨0, by simp, by simp [(mem_rootSet.1 hz).2]⟩
  · exact .inr ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr),
      (aeval_algebraMap_apply_eq_algebraMap_eval ..).symm⟩
  · exact .inl (mem_rootSet.2 ⟨hv, minpoly.aeval_algHom ℚ
      (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) z hz) v⟩)

end GLNApprox
namespace GLNApprox

open Polynomial

-- Each root of p is a root of q, where its multiplicity in q' is one less.
lemma br_dvd_of_dvd_derivative {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdq : derivative q ≠ 0) (hd : p ∣ derivative q)
    (hr : ∀ z : ℂ, aeval z p = 0 → aeval z q = 0) : p ∣ q := by
  classical
  let f := algebraMap ℚ ℂ
  rw [← map_dvd_map' f, IsAlgClosed.dvd_iff_roots_le_roots (map_ne_zero hp) (map_ne_zero hq),
    Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  by_cases hz : (p.map f).IsRoot z
  · have hqz : (q.map f).IsRoot z := by
      rw [IsRoot.def, eval_map_algebraMap] at hz ⊢
      exact hr z hz
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero hdq)
      (Polynomial.map_dvd f hd) z
    rw [← derivative_map, derivative_rootMultiplicity_of_root hqz] at hle
    exact hle.trans (Nat.sub_le _ _)
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

-- The derivative criterion ensures that q contains every distinct root of p.
lemma br_dvd_pow {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p ∣ derivative p * q) : p ∣ q ^ p.natDegree := by
  classical
  let f := algebraMap ℚ ℂ
  have hd' : p.map f ∣ derivative (p.map f) * q.map f := by
    rw [derivative_map, ← Polynomial.map_mul, map_dvd_map']
    exact hd
  have hp' : p.map f ≠ 0 := map_ne_zero hp
  have hq' : q.map f ^ p.natDegree ≠ 0 := pow_ne_zero _ (map_ne_zero hq)
  rw [← map_dvd_map' f, Polynomial.map_pow, IsAlgClosed.dvd_iff_roots_le_roots hp' hq',
    Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  by_cases hz : (p.map f).IsRoot z
  · have hqz := isRoot_of_isRoot_of_dvd_derivative_mul hp' hd' hz
    have hle := natDegree_le_of_dvd ((p.map f).pow_rootMultiplicity_dvd z) hp'
    rw [natDegree_pow, natDegree_X_sub_C, mul_one, natDegree_map] at hle
    exact hle.trans ((le_rootMultiplicity_iff hq').mpr
      (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hqz) _))
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

end GLNApprox
namespace GLNApprox

open Polynomial

lemma den_leadingCoeff (p : ℤ[X]) (z : ℚ) (k : ℤ) (hb : k ∣ (z.den : ℤ))
    (hG : k ∣ (p.scaleRoots z.den).eval z.num) : k ∣ p.leadingCoeff := by
  have hc : IsCoprime k (z.num ^ p.natDegree) :=
    (z.isCoprime_num_den.symm.of_isCoprime_of_dvd_left hb).pow_right
  apply hc.dvd_of_dvd_mul_right
  rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ,
    coeff_scaleRoots_natDegree] at hG
  refine (dvd_add_right ?_).mp hG
  apply Finset.dvd_sum
  intro i hi
  rw [coeff_scaleRoots]
  have hne := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
  exact (dvd_mul_of_dvd_right (hb.trans (dvd_pow_self _ hne)) _).mul_right _

lemma den_eval (p : ℤ[X]) (z : ℚ) :
    (((p.scaleRoots z.den).eval z.num : ℤ) : ℚ) =
      (z.den : ℚ) ^ p.natDegree * (p.map (algebraMap ℤ ℚ)).eval z := by
  have h : algebraMap ℤ ℚ (z.den : ℤ) * z = algebraMap ℤ ℚ z.num := by
    simp
  have he := scaleRoots_eval₂_mul (p := p) (algebraMap ℤ ℚ) z (z.den : ℤ)
  rw [h, eval₂_at_apply, ← eval_map] at he
  simpa using he

lemma den_bound (g : ℚ[X]) (hg : g.natDegree ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ z : ℚ, z.den ^ g.natDegree ≤ C * (g.eval z).den := by
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨D, hD, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  change p.map (algebraMap ℤ ℚ) = D • g at hp
  have hdeg : p.natDegree = g.natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) p, hp,
      natDegree_smul g (mem_nonZeroDivisors_iff_ne_zero.mp hD)]
  have hlead : 0 < p.leadingCoeff.natAbs := by
    refine Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ?_)
    intro hp0
    exact hg (hdeg.symm.trans (by rw [hp0, natDegree_zero]))
  refine ⟨p.leadingCoeff.natAbs ^ p.natDegree, pow_pos hlead _, fun z => ?_⟩
  rw [← hdeg]
  let G := (p.scaleRoots z.den).eval z.num
  have hdiv : (z.den : ℤ) ^ p.natDegree ∣ ((g.eval z).den : ℤ) * G := by
    refine ⟨D * (g.eval z).num, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    have he := den_eval p z
    rw [hp, eval_smul, zsmul_eq_mul] at he
    rw [show (G : ℚ) = _ from he, ← Rat.den_mul_eq_num (g.eval z)]
    ring
  have hk : GCDMonoid.gcd (z.den : ℤ) G ∣ p.leadingCoeff :=
    den_leadingCoeff p z _ (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hd : (z.den : ℤ) ^ p.natDegree ∣ ((g.eval z).den : ℤ) * p.leadingCoeff ^ p.natDegree :=
    (dvd_mul_gcd_of_dvd_mul hdiv).trans (mul_dvd_mul dvd_rfl
      (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd hk _)))
  apply Nat.le_of_dvd (Nat.mul_pos (pow_pos hlead _) (Rat.den_pos _))
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm] using
    Int.natAbs_dvd_natAbs.mpr hd

end GLNApprox
namespace GLNApprox

open Polynomial

lemma poly_den (g : ℚ[X]) :
    ∃ C : ℕ, 0 < C ∧ ∀ z : ℚ, (g.eval z).den ∣ C * z.den ^ g.natDegree := by
  refine ⟨∏ i ∈ g.support, (g.coeff i).den, Finset.prod_pos fun i _ => Rat.den_pos _, ?_⟩
  intro z
  rw [eval_eq_sum, Polynomial.sum]
  refine (Finset.Rat.den_sum_dvd_lcm_den _ _).trans (Finset.lcm_dvd ?_)
  intro i hi
  refine (Rat.mul_den_dvd _ _).trans (mul_dvd_mul (Finset.dvd_prod_of_mem _ hi) ?_)
  rw [Rat.den_pow]
  exact pow_dvd_pow _ (le_natDegree_of_mem_supp i hi)

end GLNApprox
namespace GLNApprox

open Polynomial

lemma transfer_den (f : ℚ[X]) :
    ∃ C : ℕ, 0 < C ∧ ∀ (z : ℚ) (p : ℕ), p.Prime →
      p ∣ (f.eval z).den → p ∣ C ∨ p ∣ z.den := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨A, hA, ha⟩ := hf
    obtain ⟨B, hB, hb⟩ := hg
    refine ⟨A * B, Nat.mul_pos hA hB, ?_⟩
    intro z p hp hd
    rw [eval_add] at hd
    rcases hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd _ _)) with h | h
    · exact (ha z p hp h).imp_left fun h' => dvd_mul_of_dvd_left h' _
    · exact (hb z p hp h).imp_left fun h' => dvd_mul_of_dvd_right h' _
  | monomial n a =>
    refine ⟨a.den, a.den_pos, ?_⟩
    intro z p hp hd
    rw [eval_monomial] at hd
    have h := hd.trans (Rat.mul_den_dvd _ _)
    rw [Rat.den_pow] at h
    exact (hp.dvd_mul.mp h).imp_right fun h' => hp.dvd_of_dvd_pow h'

lemma transfer_support (z r q t : ℚ) (k : ℕ) (h : (z * r)^k = q * (1 - q) * t)
    {p : ℕ} (hp : p.Prime)
    (hd : p ∣ q.num.natAbs * (q.den - q.num : ℤ).natAbs * q.den) :
    p ∣ z.num.natAbs * r.num.natAbs ∨ p ∣ q.den ∨ p ∣ t.den := by
  rcases hp.dvd_mul.mp hd with hn | hq
  · have he : (z.num * r.num)^k * ((q.den : ℤ)^2 * t.den) =
        q.num * ((q.den : ℤ) - q.num) * (t.num * ((z.den : ℤ) * r.den)^k) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [← Rat.mul_den_eq_num]
      calc
        _ = (z * r)^k * ((z.den : ℚ) * r.den)^k * ((q.den : ℚ)^2 * t.den) := by ring
        _ = _ := by rw [h]; ring
    have he' := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he'
    have hv : p ∣ (z.num.natAbs * r.num.natAbs)^k * (q.den^2 * t.den) := by
      rw [he']
      exact dvd_mul_of_dvd_left hn _
    rcases hp.dvd_mul.mp hv with hr | ht
    · exact Or.inl (hp.dvd_of_dvd_pow hr)
    · exact Or.inr ((hp.dvd_mul.mp ht).imp_left fun h' => hp.dvd_of_dvd_pow h')
  · exact Or.inr (Or.inl hq)

end GLNApprox

namespace GLNTwists

open Polynomial

lemma form_belyi (f : ℤ[X]) (hi : Irreducible f) (hdeg : 4 < f.natDegree) :
    ∃ g R : ℚ[X], g.natDegree ≠ 0 ∧ R ≠ 0 ∧
      f.natDegree + R.natDegree = g.natDegree + 1 ∧
      ∃ k : ℕ, g * (1 - g) ∣ ((f.map (algebraMap ℤ ℚ)) * R)^k := by
  let p := f.map (algebraMap ℤ ℚ)
  have hp : Irreducible p :=
    (hi.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hpd : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) _
  obtain ⟨g, hg, hv⟩ := GLNApprox.belyi_roots hp.ne_zero ∅
  let T := g * (1 - g)
  have hgpos := Nat.pos_of_ne_zero hg
  have h1 : (1 - g).natDegree = g.natDegree :=
    natDegree_sub_eq_right_of_natDegree_lt (by simpa using hgpos)
  have hdegT : T.natDegree = g.natDegree + g.natDegree := by
    unfold T
    rw [natDegree_mul (ne_zero_of_natDegree_gt hgpos)
      (ne_zero_of_natDegree_gt (show 0 < (1 - g).natDegree by rwa [h1])), h1]
  have hpos : 0 < T.natDegree := by omega
  have hT := ne_zero_of_natDegree_gt hpos
  have hdg := derivative_ne_zero.mpr hg
  have hd : derivative g ∣ derivative T := by
    refine ⟨1 - g - g, ?_⟩
    unfold T
    rw [derivative_mul, derivative_sub, derivative_one]
    ring
  have hroot (z : ℂ) (hz : aeval z p = 0 ∨ aeval z (derivative g) = 0) :
      aeval z T = 0 := by
    rcases hv z (hz.imp_left fun h => .inl (mem_rootSet.mpr ⟨hp.ne_zero, h⟩)) with h | h <;>
      simp [T, h]
  -- Dividing by g' leaves exactly one copy of each root of T.
  obtain ⟨D, hD⟩ := GLNApprox.br_dvd_of_dvd_derivative hdg hT
    (derivative_ne_zero.mpr hpos.ne') hd (fun z hz => hroot z (.inr hz))
  have hD0 : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hT : derivative g * D ≠ 0)
  have hpow : T ∣ D ^ T.natDegree :=
    GLNApprox.br_dvd_pow hT hD0 (hD.dvd.trans (mul_dvd_mul hd dvd_rfl))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (degree_pos_of_irreducible hp).ne'
  have hpT : p ∣ T := (hp.dvd_iff_aeval_eq_zero hz).mp (hroot z (.inl hz))
  obtain ⟨R, rfl⟩ := hp.prime.dvd_of_dvd_pow (hpT.trans hpow)
  have hR := right_ne_zero_of_mul hD0
  refine ⟨g, R, hg, hR, ?_, T.natDegree, hpow⟩
  rw [hD, natDegree_mul hdg hD0, natDegree_derivative, natDegree_mul hp.ne_zero hR, hpd] at hdegT
  omega

end GLNTwists
namespace GLNTwists

lemma height_abc
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
      (max q.num.natAbs q.den)^s ≤ C * (∏ p ∈ (q.num.natAbs *
        ((q.den : ℤ) - q.num).natAbs * q.den).primeFactors, p : ℕ)^(s+1) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨K, hK, habc⟩ := h (s : ℝ)⁻¹ (inv_pos.mpr hs')
  obtain ⟨C, hC⟩ := exists_nat_gt (K ^ s)
  refine ⟨C, by exact_mod_cast (pow_pos hK s).trans hC, ?_⟩
  intro q hq0 hq1
  let a := q.num.natAbs
  let b := ((q.den : ℤ) - q.num).natAbs
  let r := ∏ p ∈ (a * b * q.den).primeFactors, p
  have ha : 0 < a := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)
  have hb : 0 < b := by
    apply Int.natAbs_pos.mpr
    intro heq
    apply hq1
    exact Rat.eq_iff_mul_eq_mul.mpr (by simpa using (sub_eq_zero.mp heq).symm)
  have hd := q.den_pos
  have had : Nat.Coprime a q.den := q.reduced
  have hsum : a + q.den = b ∨ a + b = q.den ∨ b + q.den = a := by omega
  have bound : ((max a q.den : ℕ) : ℝ) ≤ K * (r : ℝ) ^ (1 + (s : ℝ)⁻¹) := by
    rcases hsum with he | he | he
    · have hbound := habc a q.den b ha hd had he
      rw [mul_right_comm a q.den b] at hbound
      exact le_trans (Nat.cast_le.mpr (show max a q.den ≤ b by omega)) hbound
    · rw [← he, Nat.coprime_self_add_right] at had
      rw [max_eq_right (show a ≤ q.den by omega)]
      exact habc a b q.den ha hb had he
    · rw [← he, Nat.coprime_add_self_left] at had
      have hbound := habc b q.den a hb hd had he
      rw [mul_comm (b * q.den) a, ← mul_assoc] at hbound
      rw [max_eq_left (show q.den ≤ a by omega)]
      exact hbound
  have hexp : (1 + (s : ℝ)⁻¹) * (s : ℝ) = ((s + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hs'.ne', Nat.cast_add, Nat.cast_one]
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) bound s
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg r), hexp, Real.rpow_natCast] at hp
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_right hC.le (pow_nonneg (Nat.cast_nonneg r) (s + 1)))

end GLNTwists
namespace GLNTwists

open Polynomial

-- Clearing the denominator in degree deg(f) + 1 leaves one extra factor of x.den.
lemma tp_form_dvd (f : ℤ[X]) (x : ℚ) (z : ℤ)
    (hz : (z : ℚ) = (x.den : ℚ) ^ (f.natDegree + 1) * aeval x f) :
    x.den ∣ z.natAbs ∧ (aeval x f).num.natAbs ∣ z.natAbs := by
  constructor
  · have hd : (x.den : ℤ) ∣ z := by
      refine ⟨(f.scaleRoots x.den).eval x.num, ?_⟩
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_natCast, GLNApprox.den_eval, eval_map_algebraMap,
        hz, pow_succ', mul_assoc]
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · apply Int.natAbs_dvd_natAbs.mpr
    apply (aeval x f).isCoprime_num_den.dvd_of_dvd_mul_right
    refine ⟨(x.den : ℤ) ^ (f.natDegree + 1), ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hz, mul_assoc, Rat.mul_den_eq_num, mul_comm]

lemma form_rad (f : ℤ[X]) (g R : ℚ[X])
    (hf : ∃ k : ℕ, g * (1 - g) ∣ ((f.map (algebraMap ℤ ℚ)) * R)^k) :
    ∃ C : ℕ, 0 < C ∧ ∀ (x : ℚ) (z : ℤ), z ≠ 0 →
      (z : ℚ) = (x.den : ℚ)^(f.natDegree + 1) * Polynomial.aeval x f →
      R.eval x ≠ 0 →
      (∏ p ∈ ((g.eval x).num.natAbs * ((g.eval x).den - (g.eval x).num : ℤ).natAbs *
        (g.eval x).den).primeFactors, p) ≤
      C * (∏ p ∈ z.natAbs.primeFactors, p) * (R.eval x).num.natAbs := by
  obtain ⟨k, P, hP⟩ := hf
  obtain ⟨A, hA, ha⟩ := GLNApprox.transfer_den g
  obtain ⟨B, hB, hb⟩ := GLNApprox.transfer_den P
  refine ⟨A * B, Nat.mul_pos hA hB, ?_⟩
  intro x z hz he hR
  obtain ⟨hd, hn⟩ := tp_form_dvd f x z he
  have h := congrArg (Polynomial.eval x) hP
  simp only [eval_pow, eval_mul, eval_map_algebraMap, eval_sub, eval_one] at h
  have hpos : 0 < ∏ p ∈ z.natAbs.primeFactors, p :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hB) hpos)
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hR)))
  refine Finset.prod_primes_dvd _ (fun _ hm => (Nat.prime_of_mem_primeFactors hm).prime) ?_
  intro p hm
  obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hm
  have hrad (hpz : p ∣ z.natAbs) : p ∣ ∏ q ∈ z.natAbs.primeFactors, q :=
    Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpz, (Int.natAbs_pos.mpr hz).ne'⟩)
  simp only [hp.dvd_mul]
  rcases GLNApprox.transfer_support (aeval x f) _ _ _ k h hp hdiv with hr | hg | ht
  · exact (hp.dvd_mul.mp hr).imp_left fun h' => .inr (hrad (h'.trans hn))
  · exact .inl ((ha x p hp hg).imp Or.inl fun h' => hrad (h'.trans hd))
  · exact .inl ((hb x p hp ht).imp Or.inr fun h' => hrad (h'.trans hd))

end GLNTwists
namespace GLNTwists

open Polynomial

-- The degree comparison controls large arguments. On the remaining compact
-- set the factor max |Q(x)| 1 is always at least one, even at roots of Q.
lemma th_eval_le (P Q : ℚ[X]) (h : P.degree ≤ Q.degree) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℚ,
      max |((P.eval x : ℚ) : ℝ)| 1 ≤ C * max |((Q.eval x : ℚ) : ℝ)| 1 := by
  let f := algebraMap ℚ ℝ
  have hd : (P.map f).degree ≤ (Q.map f).degree := by
    rwa [degree_map, degree_map]
  obtain ⟨A, hA⟩ := (isBigO_cobounded_of_degree_le hd).bound
  rw [Metric.cobounded_eq_cocompact, Filter.Eventually, Filter.mem_cocompact] at hA
  obtain ⟨s, hs, hA⟩ := hA
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (P.map f).continuousOn
  obtain ⟨C, hC⟩ := exists_nat_gt (max (max A B) 1)
  obtain ⟨hAB, h1⟩ := max_lt_iff.mp hC
  obtain ⟨hAC, hBC⟩ := max_lt_iff.mp hAB
  have hC0 : 0 < (C : ℝ) := zero_lt_one.trans h1
  refine ⟨C, by exact_mod_cast hC0, fun x => ?_⟩
  change max |f (P.eval x)| 1 ≤ C * max |f (Q.eval x)| 1
  rw [← eval_map_apply, ← eval_map_apply, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  have hl : (C : ℝ) ≤ C * max ‖(Q.map f).eval (f x)‖ 1 :=
    le_mul_of_one_le_right hC0.le (le_max_right _ _)
  refine max_le ?_ (h1.le.trans hl)
  by_cases hx : f x ∈ s
  · exact (hB _ hx).trans (hBC.le.trans hl)
  · have he : ‖(P.map f).eval (f x)‖ ≤ A * ‖(Q.map f).eval (f x)‖ := hA hx
    exact he.trans (mul_le_mul hAC.le (le_max_left _ _) (norm_nonneg _) hC0.le)

lemma th_height_cast (x : ℚ) :
    (max x.num.natAbs x.den : ℕ) = (x.den : ℝ) * max |(x : ℝ)| 1 := by
  have hn : (x.den : ℝ) * (x : ℝ) = x.num := by exact_mod_cast x.den_mul_eq_num
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, ← hn, abs_mul, Nat.abs_cast,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_one]

lemma th_height_le (x y : ℚ) {A B : ℕ} (hd : x.den ≤ A * y.den)
    (he : max |(x : ℝ)| 1 ≤ B * max |(y : ℝ)| 1) :
    max x.num.natAbs x.den ≤ A * B * max y.num.natAbs y.den := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, th_height_cast, th_height_cast]
  have hd' : (x.den : ℝ) ≤ A * (y.den : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ A * (y.den : ℝ) * (B * max |(y : ℝ)| 1) := by gcongr
    _ = _ := by ring

lemma th_height_pow (x : ℚ) (n : ℕ) :
    max (x ^ n).num.natAbs (x ^ n).den = (max x.num.natAbs x.den) ^ n := by
  rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  have hm : Monotone (fun a : ℕ => a ^ n) := fun _ _ h => Nat.pow_le_pow_left h n
  exact hm.map_max.symm

lemma form_height (g : ℚ[X]) (hg : g.natDegree ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℚ, (max x.num.natAbs x.den)^g.natDegree ≤
      C * max (g.eval x).num.natAbs (g.eval x).den := by
  obtain ⟨A, hA, hd⟩ := GLNApprox.den_bound g hg
  obtain ⟨B, hB, he⟩ := th_eval_le (X ^ g.natDegree) g (by
    rw [degree_X_pow, degree_eq_natDegree (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg))])
  refine ⟨A * B, Nat.mul_pos hA hB, fun x => ?_⟩
  rw [← th_height_pow]
  apply th_height_le
  · rw [Rat.den_pow]
    exact hd x
  · simpa only [eval_pow, eval_X] using he x

lemma num_height (R : ℚ[X]) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℚ, (R.eval x).num.natAbs ≤
      C * (max x.num.natAbs x.den)^R.natDegree := by
  obtain ⟨A, hA, hd⟩ := GLNApprox.poly_den R
  obtain ⟨B, hB, he⟩ := th_eval_le R (X ^ R.natDegree) (by
    rw [degree_X_pow]
    exact degree_le_natDegree)
  refine ⟨A * B, Nat.mul_pos hA hB, fun x => ?_⟩
  rw [← th_height_pow]
  refine (le_max_left _ (R.eval x).den).trans (th_height_le _ _ ?_ ?_)
  · rw [Rat.den_pow]
    exact Nat.le_of_dvd (Nat.mul_pos hA (pow_pos x.den_pos _)) (hd x)
  · simpa only [eval_pow, eval_X] using he x

end GLNTwists

namespace GLNTwists

lemma drop_height {M R C n d t r s : ℕ} (hM : 0 < M) (_hC : 0 < C)
    (hn : 2 ≤ n) (hd : n + t = d + 1) (hs : s = r + (r+1)*t)
    (h : M ^ (d*s) ≤ C * (R * M^t)^(s+1)) :
    M ^ ((n-1)*r) ≤ C * R ^ (r+1) := by
  have hrel : (n-1)*r*(t+1) + t*(s+1) ≤ d*s := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    have he : d = m+1+t := by omega
    rw [he, hs, hm, show 2 + m - 1 = m+1 by omega]
    nlinarith [Nat.zero_le (m*r*t), Nat.zero_le (m*t)]
  apply (Nat.pow_le_pow_iff_left (by omega : t+1 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hM (t*(s+1)))
  rw [← pow_mul, ← pow_add]
  refine (Nat.pow_le_pow_right hM hrel).trans (h.trans ?_)
  rw [mul_pow R, ← pow_mul, mul_pow C, ← pow_mul, show (r+1)*(t+1) = s+1 by rw [hs];ring, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

end GLNTwists

namespace GLNTwists

open Polynomial

lemma twist_radical
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (f : ℤ[X]) (hi : Irreducible f) (hdeg : 4 < f.natDegree) (_hodd : Odd f.natDegree)
    (r : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ x : ℚ, ∀ z : ℤ, z ≠ 0 →
      (z : ℚ) = (x.den : ℚ)^(f.natDegree+1) * Polynomial.aeval x f →
      (max x.num.natAbs x.den)^((f.natDegree-1)*r) ≤ C * (∏ p ∈ z.natAbs.primeFactors, p)^(r+1) := by
  obtain ⟨g, R, hg, hR, he, hf⟩ := form_belyi f hi hdeg
  let s := r + (r+1)*R.natDegree
  obtain ⟨A, hA, hAx⟩ := form_height g hg
  obtain ⟨B, hB, hBq⟩ := height_abc h s (by unfold s;omega)
  obtain ⟨C, hC, hCx⟩ := form_rad f g R hf
  obtain ⟨E, hE, hEx⟩ := num_height R
  let D := A^s * B * (C*E)^(s+1)
  let F := g * (1-g) * R
  have hF : F ≠ 0 := by
    have hn : 1 - g ≠ 0 := sub_ne_zero.mpr (by intro e;rw [← e, natDegree_one] at hg;contradiction)
    exact mul_ne_zero (mul_ne_zero (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg)) hn) hR
  let S := F.roots.toFinset
  let H := fun x : ℚ => (max x.num.natAbs x.den)^((f.natDegree-1)*r)
  refine ⟨max D (S.sup H), ?_⟩
  intro x z hz hzx
  let P := ∏ p ∈ z.natAbs.primeFactors, p
  by_cases bad : x ∈ S
  · have hP : 0 < P := Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact ((Finset.le_sup (f := H) bad).trans (le_max_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hP _))
  have hfx : g.eval x * (1-g.eval x) * R.eval x ≠ 0 := by
    simpa [S, mem_roots hF, IsRoot, F] using bad
  have hgx := left_ne_zero_of_mul (left_ne_zero_of_mul hfx)
  have hgx1 := (sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hfx))).symm
  have hRx := right_ne_zero_of_mul hfx
  let M := max x.num.natAbs x.den
  have hM : 0 < M := lt_of_lt_of_le x.den_pos (le_max_right _ _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (le_max_left D (S.sup H)))
  apply drop_height (s := s) hM (by unfold D; positivity) (by omega) he rfl
  calc
    M ^ (g.natDegree*s) ≤ (A * max (g.eval x).num.natAbs (g.eval x).den)^s := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (hAx x) _
    _ ≤ A^s * (B * (C * P * (E * M^R.natDegree))^(s+1)) := by
      rw [mul_pow]
      refine Nat.mul_le_mul_left _ ((hBq _ hgx hgx1).trans (Nat.mul_le_mul_left _ ?_))
      exact Nat.pow_le_pow_left ((hCx _ _ hz hzx hRx).trans (Nat.mul_le_mul_left _ (hEx x))) _
    _ = D * (P * M^R.natDegree)^(s+1) := by
      unfold D
      rw [show C * P * (E * M^R.natDegree) = C * E * (P * M^R.natDegree) by ring,
          mul_pow (C*E)];ring

end GLNTwists

namespace OMA.R_mo_121104_R2

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

open Filter Topology OMA.S_mo_121104

def H3 : Prop :=
  (∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree → Odd f.natDegree →
      ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ x : ℚ, ∀ z : ℤ, z ≠ 0 →
        (z : ℚ) = (x.den : ℚ)^(f.natDegree+1) * Polynomial.aeval x f →
        (max x.num.natAbs x.den)^((f.natDegree-1)*r) ≤ C * (∏ p ∈ z.natAbs.primeFactors, p)^(r+1)) →
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ((solubleTwists f h).card : ℝ) < ε * (2*h + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_121104.main := by
  intro obstruction implication count f hi hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [count (GLNTwists.twist_radical (implication obstruction)) f hi hd ε hε] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  exact hh

end OMA.R_mo_121104_R2
