import OMAStatements.S_mo_160467_c2
import Mathlib.NumberTheory.Padics.Complex

open OMA.S_mo_160467_c2

private theorem kernel_equiv (x y z w : ℂ) :
    x * w - y * z = 0 ↔
      ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ u * x + v * y = 0 ∧ u * z + v * w = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · by_cases hz : z = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx, hy], by simp [hz]⟩
        · exact ⟨w, -z, Or.inr (neg_ne_zero.mpr hz), by simp [hx, hy], by ring⟩
      · exact ⟨y, -x, Or.inl hy, by ring, by linear_combination -h⟩
    · exact ⟨y, -x, Or.inr (neg_ne_zero.mpr hx), by ring, by linear_combination -h⟩
  · rintro ⟨u, v, huv, h₁, h₂⟩
    rcases huv with hu | hv
    · apply (mul_eq_zero.mp (_ : u * (x * w - y * z) = 0)).resolve_left hu
      linear_combination w*h₁ - y*h₂
    · apply (mul_eq_zero.mp (_ : v * (x * w - y * z) = 0)).resolve_left hv
      linear_combination x*h₂ - z*h₁

private theorem necessary (a b : ℂ) (h : SatisfiesStar a b) :
    ∀ k : ℤ, k ≠ 0 → a ^ k ≠ 1 ∧ b ^ k ≠ 1 ∧ a ^ k ≠ b ^ k := by
  intro k hk
  have hn := h k (k+k) hk (by omega) (by omega)
  unfold detVal at hn
  have hp (z : ℂ) : z ^ (k+k) = z ^ k * z ^ k := by
    by_cases hz : z = 0
    · subst z
      simp [zero_zpow _ hk, zero_zpow _ (show k+k ≠ 0 by omega)]
    · exact zpow_add₀ hz k k
  rw [hp a, hp b] at hn
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro he
    apply hn
    rw [he]
    ring

private theorem normalized {F : Type*} [Field F] (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (i j : ℤ) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (H : ∀ m n : ℕ, 0 < m → m < n →
      (x ^ m - 1) * (y ^ n - 1) - (y ^ m - 1) * (x ^ n - 1) ≠ 0) :
    (x ^ i - 1) * (y ^ j - 1) - (y ^ i - 1) * (x ^ j - 1) ≠ 0 := by
  let D (a b c : ℤ) :=
    (x ^ b - x ^ a) * (y ^ c - y ^ a) - (y ^ b - y ^ a) * (x ^ c - x ^ a)
  have hs (a b c : ℤ) (hab : a < b) (hbc : b < c) : D a b c ≠ 0 := by
    have h := H (b-a).toNat (c-a).toNat (by omega) (by omega)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast] at h
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b-a), Int.toNat_of_nonneg (by omega : 0 ≤ c-a)] at h
    have hb : a + (b-a) = b := by omega
    have hc : a + (c-a) = c := by omega
    have he : D a b c = x ^ a * y ^ a *
        ((x ^ (b-a) - 1) * (y ^ (c-a) - 1) - (y ^ (b-a) - 1) * (x ^ (c-a) - 1)) := by
      unfold D
      conv_lhs => rw [← hb, ← hc, zpow_add₀ hx, zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hy]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)) h
  have swap₁ (a b c : ℤ) : D a b c = -D b a c := by unfold D; ring
  have swap₂ (a b c : ℤ) : D a b c = -D a c b := by unfold D; ring
  suffices D 0 i j ≠ 0 by simpa [D] using this
  rcases lt_or_gt_of_ne hi with hi' | hi' <;>
    rcases lt_or_gt_of_ne hj with hj' | hj'
  · rcases lt_or_gt_of_ne hij with hij' | hij'
    · rw [swap₁ 0 i j, swap₂ i 0 j, neg_neg]
      exact hs i j 0 hij' hj'
    · rw [swap₂ 0 i j, swap₁ 0 j i, swap₂ j 0 i, neg_neg]
      exact neg_ne_zero.mpr (hs j i 0 hij' hi')
  · rw [swap₁ 0 i j]
    exact neg_ne_zero.mpr (hs i 0 j hi' hj')
  · rw [swap₂ 0 i j, swap₁ 0 j i, neg_neg]
    exact hs j 0 i hj' hi'
  · rcases lt_or_gt_of_ne hij with hij' | hij'
    · exact hs 0 i j hi' hij'
    · rw [swap₂ 0 i j]
      exact neg_ne_zero.mpr (hs 0 j i hj' hij')

private theorem real_det (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hx₁ : x ≠ 1) (hy₁ : y ≠ 1) (hxy : x ≠ y)
    (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    (x ^ m - 1) * (y ^ n - 1) - (y ^ m - 1) * (x ^ n - 1) ≠ 0 := by
  intro he
  have hs := strictConvexOn_rpow (show (1 : ℝ) < (n : ℝ) / m by
    exact (lt_div_iff₀ (by exact_mod_cast hm)).mpr (by simpa using (show (m : ℝ) < n by exact_mod_cast hmn)))
  have hr (z : ℝ) (hz : 0 ≤ z) : (z ^ m) ^ ((n : ℝ) / m) = z ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_div_cancel₀, Real.rpow_natCast]
    exact_mod_cast hm.ne'
  have hm' (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≠ 1) : z ^ m ≠ 1 := by
    simpa using (pow_left_inj₀ hz zero_le_one hm.ne').not.mpr hz₁
  have hx' := hm' x hx.le hx₁
  have hy' := hm' y hy.le hy₁
  have he' : (x ^ n - 1) / (x ^ m - 1) = (y ^ n - 1) / (y ^ m - 1) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hx') (sub_ne_zero.mpr hy')).2
    linear_combination -he
  have hmono : StrictMonoOn (fun t : ℝ => (t ^ ((n : ℝ) / m) - 1) / (t - 1))
      (Set.Ici 0 \ {1}) := by
    intro u hu v hv huv
    simpa using hs.secant_strict_mono (a := 1) (by norm_num) hu.1 hv.1 hu.2 hv.2 huv
  apply hxy
  apply (pow_left_inj₀ hx.le hy.le hm.ne').mp
  apply hmono.injOn ⟨pow_nonneg hx.le _, hx'⟩ ⟨pow_nonneg hy.le _, hy'⟩
  simpa only [hr x hx.le, hr y hy.le] using he'

open scoped NNReal

private theorem valued_det {F : Type*} [Field F] (v : Valuation F ℝ≥0)
    (x y : F) (hx : v x ≠ 1) (hy : v y ≠ 1) (hxy : v x ≠ v y)
    (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    (x ^ m - 1) * (y ^ n - 1) - (y ^ m - 1) * (x ^ n - 1) ≠ 0 := by
  let d := n - m
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hn : m+d = n := by dsimp [d]; omega
  let f (z : F) := (z ^ n - z ^ m) / (z ^ m - 1)
  have hlow (z : F) (hz : v z < 1) : v (f z) = v z ^ m := by
    have hzm : v (z ^ m) < v 1 := by simpa using pow_lt_one₀ (zero_le : 0 ≤ v z) hz hm.ne'
    have hzd : v (z ^ d) < v 1 := by simpa using pow_lt_one₀ (zero_le : 0 ≤ v z) hz hd
    have he : z ^ n - z ^ m = z ^ m * (z ^ d - 1) := by rw [← hn, pow_add]; ring
    simp [f, he, v.map_sub_eq_of_lt_right hzm, v.map_sub_eq_of_lt_right hzd]
  have hhigh (z : F) (hz : 1 < v z) : v (f z) = v z ^ d := by
    have hzm : v 1 < v (z ^ m) := by simpa using one_lt_pow₀ hz hm.ne'
    have hzd : v 1 < v (z ^ d) := by simpa using one_lt_pow₀ hz hd
    have he : z ^ n - z ^ m = z ^ m * (z ^ d - 1) := by rw [← hn, pow_add]; ring
    simp [f, he, v.map_sub_eq_of_lt_left hzm, v.map_sub_eq_of_lt_left hzd,
      (show v z ≠ 0 by positivity), mul_comm]
  have hf : StrictMonoOn (fun u : ℝ≥0 => if u < 1 then u ^ m else u ^ d) (Set.univ) := by
    intro u _ w _ huw
    dsimp only
    split_ifs with hu hw hw
    · exact pow_lt_pow_left₀ huw (zero_le) hm.ne'
    · exact (pow_lt_one₀ (zero_le) hu hm.ne').trans_le (one_le_pow₀ (le_of_not_gt hw))
    · exact False.elim (hu (huw.trans hw))
    · exact pow_lt_pow_left₀ huw (zero_le) hd
  have hformula (z : F) (hz : v z ≠ 1) :
      v (f z) = if v z < 1 then v z ^ m else v z ^ d := by
    rcases lt_or_gt_of_ne hz with hh | hh
    · simp [hh, hlow z hh]
    · simp [not_lt_of_gt hh, hhigh z hh]
  have hden (z : F) (hz : v z ≠ 1) : z ^ m - 1 ≠ 0 := by
    intro h
    have he := congrArg v (sub_eq_zero.mp h)
    simp only [map_pow, map_one] at he
    exact hz ((pow_left_inj₀ (zero_le) zero_le_one hm.ne').mp (by simpa using he))
  intro he
  have hff : f x = f y := by
    apply (div_eq_div_iff (hden x hx) (hden y hy)).2
    linear_combination -he
  have hv := congrArg v hff
  rw [hformula x hx, hformula y hy] at hv
  exact hxy (hf.injOn trivial trivial hv)

private theorem valuation_det (a b c : ℤ) (x y : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : x+y = -(b : ℂ)/a) (hp : x*y = (c : ℂ)/a)
    (H : ∃ p : ℕ, p.Prime ∧ padicValInt p a ≠ padicValInt p b ∧
        padicValInt p c ≠ padicValInt p b ∧
        2 * padicValInt p b < padicValInt p a + padicValInt p c) :
    SatisfiesStar x y := by
  obtain ⟨p, hprime, hab, hcb, huv⟩ := H
  letI : Fact p.Prime := ⟨hprime⟩
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hr (u w : ℂ) (hs' : u+w = x+y) (hp' : u*w = x*y) :
      u ∈ algebraicClosure ℚ ℂ := by
    open Polynomial in
    apply mem_algebraicClosure_iff.mpr
    refine ⟨C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ), ?_, ?_⟩
    · intro hz
      have hz' := congrArg (fun f : ℚ[X] => f.coeff 2) hz
      exact ha (by exact_mod_cast (show (a : ℚ) = 0 by
        simpa only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          coeff_zero, if_true, if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1),
          if_neg (by decide : (2 : ℕ) ≠ 0), add_zero] using hz'))
    · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, map_intCast]
      have h₁ := (eq_div_iff ha').mp (hs'.trans hs)
      have h₂ := (eq_div_iff ha').mp (hp'.trans hp)
      linear_combination u*h₁-h₂
  let X : algebraicClosure ℚ ℂ := ⟨x, hr x y rfl rfl⟩
  let Y : algebraicClosure ℚ ℂ := ⟨y, hr y x (add_comm _ _) (mul_comm _ _)⟩
  let T := PadicAlgCl p
  letI : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  let E : algebraicClosure ℚ ℂ →ₐ[ℚ] T := IsAlgClosed.lift
  let U := E X
  let V := E Y
  have hS : U + V = -(b : T) / a := by
    have h : X + Y = -(b : algebraicClosure ℚ ℂ) / a := by
      apply Subtype.ext
      simpa [X, Y] using hs
    simpa [U, V] using congrArg E h
  have hP : U * V = (c : T) / a := by
    have h : X * Y = (c : algebraicClosure ℚ ℂ) / a := by
      apply Subtype.ext
      simpa [X, Y] using hp
    simpa [U, V] using congrArg E h
  have hnorm (k : ℤ) (hk : k ≠ 0) : ‖(k : T)‖ = (p : ℝ) ^ (-(padicValInt p k : ℤ)) := by
    change ‖(k : PadicAlgCl p)‖ = _
    rw [← map_intCast (algebraMap (Padic p) (PadicAlgCl p)), ← PadicAlgCl.coe_eq]
    exact (PadicAlgCl.norm_extends p (k : Padic p)).trans (by
      rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hk), Padic.valuation_intCast])
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp₁
  have hsn : ‖U+V‖ = (p : ℝ) ^ ((padicValInt p a : ℤ) - padicValInt p b) := by
    rw [hS, norm_div, norm_neg, hnorm b hb, hnorm a ha, ← zpow_sub₀ hp₀.ne']
    congr 1
    omega
  have hpn : ‖U*V‖ = (p : ℝ) ^ ((padicValInt p a : ℤ) - padicValInt p c) := by
    rw [hP, norm_div, hnorm c hc, hnorm a ha, ← zpow_sub₀ hp₀.ne']
    congr 1
    omega
  have hinj := (zpow_right_strictMono₀ hp₁).injective
  have hs₁ : ‖U+V‖ ≠ 1 := by
    rw [hsn, ← zpow_zero (p : ℝ)]
    exact fun h => hab (by have := hinj h; omega)
  have hsp : ‖U+V‖ ≠ ‖U*V‖ := by
    rw [hsn, hpn]
    exact fun h => hcb (by have := hinj h; omega)
  have hsq : ‖U*V‖ < ‖U+V‖ ^ 2 := by
    rw [hsn, hpn, ← zpow_natCast, ← zpow_mul]
    apply zpow_right_strictMono₀ hp₁
    push_cast
    omega
  have huv' : ‖U‖ ≠ ‖V‖ := by
    intro h
    have hh := PadicAlgCl.isNonarchimedean p U V
    change ‖U+V‖ ≤ max ‖U‖ ‖V‖ at hh
    rw [← h, max_self] at hh
    rw [norm_mul, ← h, ← pow_two] at hsq
    exact (not_lt_of_ge (by gcongr)) hsq
  have hmax : ‖U+V‖ = max ‖U‖ ‖V‖ := by
    exact IsNonarchimedean.add_eq_max_of_ne' norm (PadicAlgCl.isNonarchimedean p) (fun z => (norm_neg z).symm) huv'
  have hne (r s : ℝ) (h : max r s ≠ 1) (hh : max r s ≠ r*s) : r ≠ 1 := by
    intro hr
    rcases le_total r s with hs | hs
    · exact hh (by rw [max_eq_right hs, hr, one_mul])
    · exact h ((max_eq_left hs).trans hr)
  rw [hmax] at hs₁ hsp
  rw [norm_mul] at hsp
  have hU := hne _ _ hs₁ hsp
  have hV := hne ‖V‖ ‖U‖ (by rwa [max_comm]) (by rwa [max_comm, mul_comm])
  have hUV : U * V ≠ 0 := by rw [hP]; exact div_ne_zero (by exact_mod_cast hc) (by exact_mod_cast ha)
  intro i j hi hj hij hz
  have hh : (X ^ i - 1) * (Y ^ j - 1) - (Y ^ i - 1) * (X ^ j - 1) = 0 := by
    apply Subtype.ext
    change (x ^ i - 1) * (y ^ j - 1) - (y ^ i - 1) * (x ^ j - 1) = 0
    unfold detVal at hz
    linear_combination hz
  have hv := congrArg E hh
  simp only [map_sub, map_mul, map_zpow₀, map_one, map_zero] at hv
  let v : Valuation T ℝ≥0 := Valued.v
  have hvnorm (z : T) : (v z : ℝ) = ‖z‖ := PadicAlgCl.valuation_coe p z
  apply normalized U V (mul_ne_zero_iff.mp hUV).1 (mul_ne_zero_iff.mp hUV).2 i j hi hj hij
    (valued_det v U V (by simpa [← hvnorm U] using hU)
      (by simpa [← hvnorm V] using hV) (by simpa [← hvnorm U, ← hvnorm V] using huv')) hv

theorem OMA.solution : type_of% @OMA.S_mo_160467_c2.main := by
  have hd (x y : ℂ) (i j : ℤ) :
      detVal x y i j = (x ^ i - 1) * (y ^ j - 1) - (y ^ i - 1) * (x ^ j - 1) := by
    unfold detVal
    ring
  refine ⟨?_, valuation_det, ?_, ?_⟩
  · intro x y i j _ _ _ _ _
    refine ⟨hd x y i j, ?_⟩
    rw [hd]
    rw [kernel_equiv]
    constructor <;> rintro ⟨u,v,h,h₁,h₂⟩ <;> refine ⟨u,v,h,?_,?_⟩
    all_goals first | linear_combination h₁ | linear_combination h₂
  · intro x y hx hy
    constructor
    · intro h
      simpa using necessary _ _ h 1 one_ne_zero
    · rintro ⟨hx₁, hy₁, hxy⟩ i j hi hj hij
      rw [hd]
      exact_mod_cast normalized x y hx.ne' hy.ne' i j hi hj hij
        (real_det x y hx hy hx₁ hy₁ hxy)
  · intro x y hx hy h
    refine ⟨necessary x y h, ?_, ?_⟩
    · intro he
      apply h 1 3 (by decide) (by decide) (by decide)
      rw [hd]
      simp only [zpow_ofNat, zpow_one]
      linear_combination (x-1)*(y-1)*(y-x)*he
    · intro he
      apply h (-1) (-3) (by decide) (by decide) (by decide)
      rw [hd]
      have hs : x⁻¹ + y⁻¹ = -1 := by
        field_simp
        linear_combination he
      simp only [show (-1 : ℤ) = -(1 : ℤ) by rfl, show (-3 : ℤ) = -(3 : ℤ) by rfl,
        zpow_neg, zpow_one, zpow_ofNat, ← inv_pow]
      linear_combination (x⁻¹-1)*(y⁻¹-1)*(y⁻¹-x⁻¹)*hs
