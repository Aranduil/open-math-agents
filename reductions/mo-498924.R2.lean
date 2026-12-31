import OMAStatements.S_mo_498924
import Mathlib

-- Problem: Diophantine approximation with powers (Stanley Yao Xiao)
-- Source: https://mathoverflow.net/questions/498924
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The exponent 1+n/m was suggested by Will Sawin in the MO comments.
-- The last step adapts @Smart-turtle's conditional argument in PR #290617.
-- The approach via Langevin-Elkies was also noted by @AttaQ in the LTS brief.
-- We supply the radical estimate by using a rational-coefficient refinement
-- of the Belyi construction in constantterm/gln (see the attribution below).
-- The crossing formulation of abc is adapted from OpenAI, Apache-2.0,
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- via @laurilehtinen and @ddanila in ABC.abc.variants.lt_constant_mul.R3.

/- Pick a degree d Belyi polynomial g sending 0 and α into {0,1}.
The squarefree part of g(1-g) has degree d+1 and is X R, up to a scalar.
Here R(α)=0. For z=a/b in lowest terms near α, the denominator of g(z)
is at least a constant times b^d, while the radical in the abc inequality
for g(z) is at most a constant times rad(a) rad(b) b^d |α-z|.
Canceling the height gives the required bound for rational approximations,
including those for which the original numerator and denominator of the
quotient of powers have common factors. -/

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

lemma belyi_rat (α : ℝ) (hα : IsIntegral ℤ α) :
    ∃ g : ℚ[X], g.natDegree ≠ 0 ∧ ∀ z : ℂ,
      z = 0 ∨ z = (α : ℂ) ∨ aeval z (derivative g) = 0 →
      aeval z g = (0 : ℂ) ∨ aeval z g = (1 : ℂ) := by
  have hp := minpoly.ne_zero (hα.tower_top : IsIntegral ℚ α)
  obtain ⟨g, hg, hg'⟩ := belyi_roots hp {0}
  refine ⟨g, hg, fun z hz => hg' z ?_⟩
  rcases hz with rfl | rfl | hz
  · exact .inl (.inr ⟨0, by simp, map_zero _⟩)
  · exact .inl (.inl (mem_rootSet.2 ⟨hp, minpoly.aeval_algHom ℚ
      (IsScalarTower.toAlgHom ℚ ℝ ℂ) α⟩))
  · exact .inr hz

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

lemma belyi_rad (α : ℝ) (hα : α ≠ 0) (g : ℚ[X]) (hg : g.natDegree ≠ 0)
    (hv : ∀ z : ℂ, z = 0 ∨ z = (α : ℂ) ∨ aeval z (derivative g) = 0 →
      aeval z g = (0:ℂ) ∨ aeval z g = (1:ℂ)) :
    ∃ R : ℚ[X], R ≠ 0 ∧ R.natDegree ≤ g.natDegree ∧ aeval α R = 0 ∧
      ∃ k : ℕ, g * (1 - g) ∣ (X * R)^k := by
  let T := g * (1 - g)
  have hgpos := Nat.pos_of_ne_zero hg
  have h1 : (1 - g).natDegree = g.natDegree :=
    natDegree_sub_eq_right_of_natDegree_lt (by simpa using hgpos)
  have hdeg : T.natDegree = g.natDegree + g.natDegree := by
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
  have hroot (z : ℂ) (hz : z = 0 ∨ z = (α : ℂ) ∨ aeval z (derivative g) = 0) :
      aeval z T = 0 := by
    rcases hv z hz with h | h <;> simp [T, h]
  obtain ⟨D, hD⟩ := br_dvd_of_dvd_derivative hdg hT (derivative_ne_zero.mpr hpos.ne') hd
    (fun z hz => hroot z (.inr (.inr hz)))
  have hD0 : D ≠ 0 := by
    intro h
    exact hT (by rw [hD, h, mul_zero])
  have hpow : T ∣ D ^ T.natDegree :=
    br_dvd_pow hT hD0 (hD.dvd.trans (mul_dvd_mul hd dvd_rfl))
  have hDz (z : ℂ) (hz : z = 0 ∨ z = (α : ℂ) ∨ aeval z (derivative g) = 0) :
      aeval z D = 0 := by
    have hh := _root_.map_dvd (aeval z) hpow
    rw [hroot z hz, zero_dvd_iff, _root_.map_pow] at hh
    exact eq_zero_of_pow_eq_zero hh
  have hX : X ∣ D := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, _root_.map_zero]
    exact hDz 0 (.inl rfl)
  have hDa : aeval α D = 0 := by
    apply (algebraMap ℝ ℂ).injective
    rw [← aeval_algebraMap_apply, _root_.map_zero]
    exact hDz (α : ℂ) (.inr (.inl rfl))
  obtain ⟨R, rfl⟩ := hX
  have hR : R ≠ 0 := by
    intro h
    exact hD0 (by rw [h, mul_zero])
  refine ⟨R, hR, ?_, ?_, T.natDegree, hpow⟩
  · rw [hD, natDegree_mul hdg hD0, natDegree_derivative, natDegree_X_mul hR] at hdeg
    omega
  · rw [_root_.map_mul, aeval_X] at hDa
    exact (mul_eq_zero.mp hDa).resolve_left hα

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

lemma num_bound (R : ℚ[X]) (α : ℝ) (ha : aeval α R = 0) (D : ℕ) (hd : R.natDegree ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℚ, |α - (z : ℝ)| ≤ 1 →
      ((R.eval z).num.natAbs : ℝ) ≤ C * (z.den : ℝ)^D * |α - (z : ℝ)| := by
  obtain ⟨k, hk, hden⟩ := poly_den R
  have hroot : (R.map (algebraMap ℚ ℝ)).IsRoot α := by
    rw [IsRoot.def, eval_map_algebraMap, ha]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α - 1) (b := α + 1)).exists_bound_of_continuousOn
    Q.continuousOn
  refine ⟨(k : ℝ) * max M 1, by positivity, ?_⟩
  intro z hz
  obtain ⟨hl, hu⟩ := abs_sub_le_iff.mp hz
  have hmem : (z : ℝ) ∈ Set.Icc (α - 1) (α + 1) :=
    ⟨sub_le_comm.mp hl, sub_le_iff_le_add'.mp hu⟩
  have hbound : |Q.eval (z : ℝ)| ≤ max M 1 := by
    rw [← Real.norm_eq_abs]
    exact (hM _ hmem).trans (le_max_left _ _)
  have hden' : ((R.eval z).den : ℝ) ≤ (k : ℝ) * (z.den : ℝ)^D := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hk (pow_pos z.den_pos D))
      ((hden z).trans (mul_dvd_mul_left k (pow_dvd_pow z.den hd)))
  have heval : ((R.eval z : ℚ) : ℝ) = ((z : ℝ) - α) * Q.eval (z : ℝ) := by
    simpa only [hQ, eval_mul, eval_sub, eval_X, eval_C] using!
      (eval_map_apply (p := R) (algebraMap ℚ ℝ) z).symm
  have hnum : ((R.eval z).num : ℝ) = ((R.eval z).den : ℝ) * ((R.eval z : ℚ) : ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num (R.eval z)).symm
  rw [Nat.cast_natAbs, Int.cast_abs, hnum, heval, abs_mul, Nat.abs_cast, abs_mul,
    abs_sub_comm (z : ℝ)]
  calc
    _ ≤ (k : ℝ) * (z.den : ℝ)^D * (|α - (z : ℝ)| * max M 1) := by gcongr
    _ = _ := by ring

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

lemma transfer (g R : ℚ[X]) (hf : ∃ k : ℕ, g * (1 - g) ∣ (X * R)^k) :
    ∃ C : ℕ, 0 < C ∧ ∀ (z : ℚ) (p : ℕ), p.Prime →
      p ∣ (g.eval z).num.natAbs * ((g.eval z).den - (g.eval z).num : ℤ).natAbs *
        (g.eval z).den → p ∣ C * z.num.natAbs * z.den * (R.eval z).num.natAbs := by
  obtain ⟨k, P, hP⟩ := hf
  obtain ⟨A, hA, ha⟩ := transfer_den g
  obtain ⟨B, hB, hb⟩ := transfer_den P
  refine ⟨A * B, Nat.mul_pos hA hB, ?_⟩
  intro z p hp hd
  have h := congrArg (Polynomial.eval z) hP
  simp only [eval_pow, eval_mul, eval_X, eval_sub, eval_one] at h
  simp only [hp.dvd_mul]
  rcases transfer_support z _ _ _ k h hp hd with hz | hg | ht
  · exact (hp.dvd_mul.mp hz).imp_left fun h' => Or.inl (Or.inr h')
  · exact Or.inl ((ha z p hp hg).imp_left fun h' => Or.inl (Or.inl h'))
  · exact Or.inl ((hb z p hp ht).imp_left fun h' => Or.inl (Or.inr h'))

end GLNApprox
namespace GLNApprox

lemma abc_rat
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
      (q.den : ℝ) ≤ K * ((∏ p ∈ (q.num.natAbs * ((q.den : ℤ) - q.num).natAbs *
        q.den).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK, habc⟩ := h ε he
  refine ⟨K, hK, ?_⟩
  intro q hq0 hq1
  let a := q.num.natAbs
  let b := ((q.den : ℤ) - q.num).natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)
  have hb : 0 < b := by
    apply Int.natAbs_pos.mpr
    intro heq
    apply hq1
    exact Rat.eq_iff_mul_eq_mul.mpr (by simpa using (sub_eq_zero.mp heq).symm)
  have hd := q.den_pos
  have had : Nat.Coprime a q.den := q.reduced
  have hsum : a + q.den = b ∨ a + b = q.den ∨ b + q.den = a := by omega
  rcases hsum with hs | hs | hs
  · have hbound := habc a q.den b ha hd had hs
    rw [mul_right_comm a q.den b] at hbound
    exact le_trans (Nat.cast_le.mpr (show q.den ≤ b by omega)) hbound
  · rw [← hs, Nat.coprime_self_add_right] at had
    exact habc a b q.den ha hb had hs
  · rw [← hs, Nat.coprime_add_self_left] at had
    have hbound := habc b q.den a hb hd had hs
    rw [mul_comm (b * q.den) a, ← mul_assoc] at hbound
    exact le_trans (Nat.cast_le.mpr (show q.den ≤ a by omega)) hbound

end GLNApprox
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290617 (adapted)
-- Credit: @Smart-turtle

namespace GLNApprox

-- Every prime of a divisor of a power already divides the base.
private lemma pow_prime_bound {a : ℕ} {x : ℤ} {m : ℕ} (hx : x ≠ 0)
    (hd : a ∣ (x ^ m).natAbs) :
    ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) ≤ |(x : ℝ)| := by
  rw [Int.natAbs_pow] at hd
  have hx' := Int.natAbs_pos.mpr hx
  have ha := ne_zero_of_dvd_ne_zero (pow_ne_zero m hx'.ne') hd
  have hs := (Nat.exists_dvd_pow_iff ha hx'.ne').mp ⟨m, hd⟩
  have hle := Nat.le_of_dvd hx' ((Nat.prod_primeFactors_dvd_iff hx'.ne').mpr hs)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hle

private lemma pow_numerator_bound (α x y : ℝ) (m n : ℕ)
    (hm : 2 ≤ m) (hy : 0 < y) (ht : |α - x ^ m / y ^ n| < 1) :
    |x| ≤ (|α| + 1) * y ^ ((n : ℝ) / m) := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have h : |x ^ m / y ^ n| ≤ |α| + 1 := by
    calc
      _ = |α - (α - x ^ m / y ^ n)| := by rw [sub_sub_cancel]
      _ ≤ |α| + |α - x ^ m / y ^ n| := abs_sub _ _
      _ ≤ _ := by gcongr
  rw [abs_div, abs_pow, abs_of_pos (pow_pos hy n)] at h
  have hc : |α| + 1 ≤ (|α| + 1) ^ m := by
    simpa using pow_le_pow_right₀ (show 1 ≤ |α| + 1 by simp) (show 1 ≤ m by omega)
  apply le_of_pow_le_pow_left₀ hm0 (by positivity)
  rw [mul_pow, ← Real.rpow_natCast (y ^ ((n : ℝ) / m)),
    ← Real.rpow_mul hy.le, div_mul_cancel₀ _ hmR, Real.rpow_natCast]
  exact ((div_le_iff₀ (pow_pos hy n)).mp h).trans
    (mul_le_mul_of_nonneg_right hc (pow_pos hy n).le)

lemma power_bound (h : ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ z : ℚ, z ≠ 0 → |α - (z : ℝ)| < 1 →
      c ≤ |α - (z : ℝ)| * ((∏ p ∈ z.num.natAbs.primeFactors, p : ℕ) : ℝ) *
        ((∏ p ∈ z.den.primeFactors, p : ℕ) : ℝ) * (z.den : ℝ)^δ) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤
              |α - (x : ℝ) ^ m / (y : ℝ) ^ n| := by
  intro m n hm hn _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have heta : 1 + (n : ℝ) / m < 2 * (n : ℝ) := by
    have hle : (n : ℝ) / m ≤ n := div_le_self hn0.le (by linarith)
    linarith
  refine ⟨1 + (n : ℝ) / m, heta, ?_⟩
  intro α hi hd ε hε
  have ha : α ≠ 0 := by
    intro e
    rw [e, minpoly.zero, Polynomial.natDegree_X] at hd
    omega
  have hδ : 0 < ε / (n : ℝ) := div_pos hε hn0
  obtain ⟨c, hc, hD⟩ := h α hi hd (ε / n) hδ
  let K := |α| + 1
  have hK : 0 < K := by unfold K; positivity
  let u := min (min 1 |α|) (c / K)
  have hu : 0 < u := lt_min (lt_min zero_lt_one (abs_pos.mpr ha)) (div_pos hc hK)
  refine ⟨u, hu, ?_⟩
  intro x y hy
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hu1 : u ≤ min 1 |α| := min_le_left _ _
  have hu2 : u ≤ c / K := min_le_right _ _
  have hu3 : u / Real.rpow (y : ℝ) (1 + (n : ℝ) / m + ε) ≤ u :=
    div_le_self hu.le (Real.one_le_rpow hyR (by positivity))
  by_cases hx : x = 0
  · rw [hx, Int.cast_zero, zero_pow (by omega : m ≠ 0), zero_div, sub_zero]
    exact hu3.trans (hu1.trans (min_le_right _ _))
  let t : ℝ := (x : ℝ) ^ m / (y : ℝ) ^ n
  by_cases ht : |α - t| < 1
  · let q := Rat.divInt (x ^ m) (y ^ n)
    have hyn := pow_pos hy n
    have hq : q ≠ 0 := Rat.divInt_ne_zero_of_ne_zero (pow_ne_zero _ hx) hyn.ne'
    have heq : (q : ℝ) = t := by
      unfold q t
      rw [Rat.cast_divInt_of_ne_zero _ (Int.cast_ne_zero.mpr hyn.ne'),
        Int.cast_pow, Int.cast_pow]
    have h₀ := hD q hq (by rw [heq]; exact ht)
    rw [heq] at h₀
    have hnum : q.num ∣ x ^ m := Rat.num_dvd _ hyn.ne'
    have hden : (q.den : ℤ) ∣ y ^ n := Rat.den_dvd _ _
    have hb := (pow_prime_bound hx (Int.natAbs_dvd_natAbs.mpr hnum)).trans
      (pow_numerator_bound α x y m n hm hy0 ht)
    have hdb : q.den ∣ (y ^ n).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hden
    have hb' := pow_prime_bound hy.ne' hdb
    rw [abs_of_pos hy0] at hb'
    have hle : (q.den : ℝ) ≤ (y : ℝ) ^ n := by
      exact_mod_cast Int.le_of_dvd hyn hden
    have hpow : (q.den : ℝ) ^ (ε / (n : ℝ)) ≤ (y : ℝ) ^ ε := by
      apply (Real.rpow_le_rpow (by positivity) hle hδ.le).trans
      rw [← Real.rpow_natCast (y : ℝ) n, ← Real.rpow_mul hy0.le,
        mul_div_cancel₀ _ hn0.ne']
    have hfinal : c ≤ |α - t| * ((y : ℝ) ^ (1 + (n : ℝ) / m + ε)) * K := by
      calc
        c ≤ |α - t| * ((∏ p ∈ q.num.natAbs.primeFactors, p : ℕ) : ℝ) *
              ((∏ p ∈ q.den.primeFactors, p : ℕ) : ℝ) * (q.den : ℝ) ^ (ε / (n : ℝ)) := h₀
        _ ≤ |α - t| * ((|α| + 1) * (y : ℝ) ^ ((n : ℝ) / m)) * y *
              (y : ℝ) ^ ε := by gcongr
        _ = _ := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_one]
          unfold K
          ring
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hy0 (1 + (n : ℝ) / m + ε))).mpr
      (hu2.trans ((div_le_iff₀ hK).mpr hfinal))
  · exact hu3.trans ((hu1.trans (min_le_left _ _)).trans (le_of_not_gt ht))

end GLNApprox

namespace GLNApprox
open Polynomial

lemma rad_pos (n : ℕ) : (1 : ℝ) ≤ ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  have e : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  exact_mod_cast e

lemma support_bound (T a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ T → p ∣ a * b * c * d) :
    (∏ p ∈ T.primeFactors, p) ≤
      a * (∏ p ∈ b.primeFactors, p) * (∏ p ∈ c.primeFactors, p) * d := by
  have hp (n : ℕ) : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  apply Nat.le_of_dvd (mul_pos (mul_pos (mul_pos (Nat.pos_of_ne_zero ha) (hp b)) (hp c))
    (Nat.pos_of_ne_zero hd))
  refine Finset.prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime) ?_
  intro p hmem
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
  have hp' := h p hprime hdiv
  simp only [hprime.dvd_mul] at hp' ⊢
  rcases hp' with ((hl | hl) | hl) | hl
  · exact .inl (.inl (.inl hl))
  · exact .inl (.inl (.inr (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hprime,hl,hb⟩))))
  · exact .inl (.inr (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hprime,hl,hc⟩)))
  · exact .inr hl

lemma avoid_zero (P : ℚ[X]) (hp : P ≠ 0) (α : ℝ)
    (hi : IsIntegral ℤ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    ∃ u : ℝ, 0 < u ∧ ∀ z : ℚ, |α - (z : ℝ)| < u → P.eval z ≠ 0 := by
  classical
  let F := (fun r : ℚ => (r : ℝ)) '' (P.roots.toFinset : Set ℚ)
  have hf : Set.Finite F := (P.roots.toFinset.finite_toSet).image _
  have ha : α ∈ Fᶜ := by
    rintro ⟨q,_,hq⟩
    exact (minpoly.two_le_natDegree_iff (hi.tower_top : IsIntegral ℚ α)).mp hd ⟨q,hq⟩
  obtain ⟨u,hu,heu⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl α ha
  refine ⟨u,hu,?_⟩
  intro z hz he
  have hb : (z : ℝ) ∈ Metric.ball α u := by
    rwa [Metric.mem_ball, dist_comm, Real.dist_eq]
  have hm : z ∈ (P.roots.toFinset : Set ℚ) := by
    simpa only [Finset.mem_coe, Multiset.mem_toFinset] using (mem_roots hp).mpr he
  exact heu hb ⟨z, hm, rfl⟩

-- Only the exponent loss of the radical inequality survives after canceling height.
lemma cancel_height {b X C δ : ℝ} {d : ℕ}
    (hb : 1 ≤ b) (hX : 0 < X) (hC : 0 < C) (hd : d ≠ 0) (hδ : 0 < δ)
    (h : b ^ d ≤ C * (b ^ d * X) ^ (1 + δ / (d : ℝ))) :
    min 1 C⁻¹ ≤ X * b ^ δ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hd0 : 0 < (d : ℝ) := by positivity
  have hw : (b ^ d) ^ (1 + δ / (d : ℝ)) = b ^ d * b ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le,
      show (d : ℝ) * (1 + δ / (d : ℝ)) = d + δ by field_simp,
      Real.rpow_add hb0, Real.rpow_natCast]
  rcases le_total 1 X with ht|ht
  · exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le ht
      (Real.one_le_rpow hb hδ.le))
  have he : X ^ (1 + δ / (d : ℝ)) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hX ht
      (show (1:ℝ) ≤ 1 + δ / (d : ℝ) by linarith [div_pos hδ hd0])
  rw [Real.mul_rpow (by positivity) hX.le, hw] at h
  refine (min_le_right _ _).trans ((inv_le_iff_one_le_mul₀ hC).mpr ?_)
  apply le_of_mul_le_mul_left _ (pow_pos hb0 d)
  rw [mul_one]
  calc
    _ ≤ _ := h
    _ ≤ C * (b ^ d * b ^ δ * X) := by gcongr
    _ = _ := by ring

end GLNApprox

namespace GLNApprox

open Polynomial

lemma rational_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε))
    (α : ℝ) (hi : IsIntegral ℤ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ z : ℚ, z ≠ 0 → |α - (z : ℝ)| < 1 →
      c ≤ |α - (z : ℝ)| * ((∏ p ∈ z.num.natAbs.primeFactors, p : ℕ) : ℝ) *
        ((∏ p ∈ z.den.primeFactors, p : ℕ) : ℝ) * (z.den : ℝ)^δ := by
  have hα : α ≠ 0 := by
    intro e
    rw [e, minpoly.zero, natDegree_X] at hd
    omega
  obtain ⟨g, hg, hv⟩ := belyi_rat α hi
  obtain ⟨R, hR, hr, ha, hf⟩ := belyi_rad α hα g hg hv
  obtain ⟨A, hA, hden⟩ := den_bound g hg
  obtain ⟨B, hB, hprime⟩ := transfer g R hf
  obtain ⟨E, hE, hnum⟩ := num_bound R α ha _ hr
  have g0 : g ≠ 0 := fun e => hg (by rw [e, natDegree_zero])
  have g1 : 1 - g ≠ 0 := fun e => hg (by rw [← sub_eq_zero.mp e, natDegree_one])
  obtain ⟨u, hu, hu'⟩ := avoid_zero (g * (1 - g) * R)
    (mul_ne_zero (mul_ne_zero g0 g1) hR) α hi hd
  have hd' : 0 < (g.natDegree : ℝ) := by positivity
  let ε := δ / (g.natDegree : ℝ)
  have he : 0 < ε := div_pos hδ hd'
  obtain ⟨K, hK, hrat⟩ := abc_rat h ε he
  let C := (A : ℝ) * K * ((B : ℝ) * E) ^ (1 + ε)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min u (min 1 C⁻¹), by positivity, ?_⟩
  intro z hz hn
  let a := (∏ p ∈ z.num.natAbs.primeFactors, p : ℕ)
  let b := (∏ p ∈ z.den.primeFactors, p : ℕ)
  have hb : 1 ≤ (z.den : ℝ) := by exact_mod_cast z.den_pos
  have ha1 : 1 ≤ (a : ℝ) := rad_pos _
  have hb1 : 1 ≤ (b : ℝ) := rad_pos _
  by_cases hne : |α - (z : ℝ)| < u
  swap
  · refine (min_le_left _ _).trans ((not_lt.mp hne).trans ?_)
    rw [mul_assoc, mul_assoc]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (one_le_mul_of_one_le_of_one_le ha1
        (one_le_mul_of_one_le_of_one_le hb1 (Real.one_le_rpow hb hδ.le)))
  have hall := hu' z hne
  simp only [eval_mul, eval_sub, eval_one, mul_ne_zero_iff, sub_ne_zero] at hall
  have hs := hrat (g.eval z) hall.1.1 (Ne.symm hall.1.2)
  have hp := support_bound _ B z.num.natAbs z.den (R.eval z).num.natAbs hB.ne'
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz)) z.den_ne_zero
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hall.2)) (hprime z)
  let P := (g.eval z).num.natAbs * ((g.eval z).den - (g.eval z).num : ℤ).natAbs * (g.eval z).den
  let X := |α - (z : ℝ)| * (a : ℝ) * b
  have hx : 0 < X := by
    have hq : α ≠ (z : ℝ) := fun h' =>
      (minpoly.two_le_natDegree_iff (hi.tower_top : IsIntegral ℚ α)).mp hd ⟨z, h'.symm⟩
    have : 0 < |α - (z : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hq)
    unfold X
    exact mul_pos (mul_pos this (zero_lt_one.trans_le ha1)) (zero_lt_one.trans_le hb1)
  have hrad : ((∏ p ∈ P.primeFactors, p : ℕ) : ℝ) ≤
      ((B : ℝ)*E) * ((z.den : ℝ)^g.natDegree * X) := by
    calc
      _ ≤ (B : ℝ) * a * b * (R.eval z).num.natAbs := by exact_mod_cast hp
      _ ≤ (B : ℝ) * a * b * (E * (z.den : ℝ)^g.natDegree * |α - (z : ℝ)|) :=
        mul_le_mul_of_nonneg_left (hnum z hn.le) (by positivity)
      _ = _ := by unfold X; ring
  refine (min_le_right _ _).trans (cancel_height hb hx hC hg hδ ?_)
  calc
    (z.den : ℝ)^g.natDegree ≤ (A : ℝ) * (g.eval z).den := by exact_mod_cast hden z
    _ ≤ (A : ℝ) * (K * ((∏ p ∈ P.primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (A : ℝ) * (K * (((B : ℝ)*E) * ((z.den : ℝ)^g.natDegree * X)) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hrad (by positivity)) hK.le) (by positivity)
    _ = C * ((z.den : ℝ)^g.natDegree * X) ^ (1 + ε) := by
      rw [Real.mul_rpow (show 0 ≤ (B : ℝ) * E by positivity) (by positivity)]
      unfold C
      ring

end GLNApprox

namespace OMA.R_mo_498924_R2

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

theorem main : H1 → H2 → type_of% @OMA.S_mo_498924.main := by
  intro obstruction implication
  exact GLNApprox.power_bound (GLNApprox.rational_approx (implication obstruction))

end OMA.R_mo_498924_R2
