import OMAStatements.S_mo_357098_c2

namespace OMA.S_mo_357098_c2_proof

open Finset

private noncomputable def omega (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma omega_pow_self {m : ℕ} (hm : 0 < m) : omega m ^ m = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have h : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_norm (m : ℕ) : ‖omega m‖ = 1 := by
  unfold omega
  have h : (2 * Real.pi * Complex.I / (m : ℂ)) =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_mul_star (m a : ℕ) : omega m ^ a * star (omega m ^ a) = 1 := by
  rw [mul_star_eq_norm_sq, norm_pow, omega_norm, one_pow]
  norm_num

private lemma omega_pow_mod {m : ℕ} (hm : 0 < m) (a : ℕ) :
    omega m ^ (a % m) = omega m ^ a := by
  have hdiv := Nat.div_add_mod a m
  conv_rhs => rw [← hdiv, pow_add, pow_mul, omega_pow_self hm, one_pow, one_mul]

private lemma omega_pow_eq_of_modEq {m a b : ℕ} (hm : 0 < m) (h : a ≡ b [MOD m]) :
    omega m ^ a = omega m ^ b := by
  rw [← omega_pow_mod hm a, ← omega_pow_mod hm b, h]

private lemma omega_pow_ne_one_of_two_mul {m h : ℕ} (h1 : 1 ≤ h) (h2 : h < m) (h3 : 2 * h ≠ m) :
    omega m ^ (2 * h) ≠ 1 := by
  intro heq
  unfold omega at heq
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn' : ((2 * h : ℕ) : ℂ) / (m : ℂ) * (2 * Real.pi * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((2 * h : ℕ) : ℂ) / (m : ℂ) * (2 * Real.pi * Complex.I)
        = ((2 * h : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hdiv : ((2 * h : ℕ) : ℂ) / (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hn'
  have hmul : ((2 * h : ℕ) : ℂ) = (n : ℂ) * (m : ℂ) := by
    rwa [div_eq_iff hm0] at hdiv
  have hint : ((2 * (h : ℤ) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by
    push_cast
    push_cast at hmul
    exact hmul
  have hzeq : 2 * (h : ℤ) = n * (m : ℤ) := Int.cast_injective hint
  have h0 : ¬ n ≤ 0 := by
    intro hle
    nlinarith
  have hge2 : ¬ 2 ≤ n := by
    intro hge
    nlinarith
  have hn1 : n = 1 := by omega
  subst hn1
  omega

private lemma sum_omega_pow_two_mul {m h : ℕ} (h1 : 1 ≤ h) (h2 : h < m) (h3 : 2 * h ≠ m) :
    ∑ d ∈ range m, omega m ^ (2 * h * d) = 0 := by
  have hrew : ∑ d ∈ range m, omega m ^ (2 * h * d) = ∑ d ∈ range m, (omega m ^ (2 * h)) ^ d := by
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [pow_mul]
  rw [hrew]
  have hne : omega m ^ (2 * h) ≠ 1 := omega_pow_ne_one_of_two_mul h1 h2 h3
  have hgeom := geom_sum_mul (omega m ^ (2 * h)) m
  have hpow : (omega m ^ (2 * h)) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega_pow_self (by omega), one_pow]
  rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

private lemma omega_pow_half_sq {m : ℕ} (hm : 0 < m) (heven : 2 ∣ m) :
    omega m ^ ((m / 2) ^ 2) = (-1 : ℂ) ^ (m / 2) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 2 * r / 2 = r := Nat.mul_div_right r (by decide)
  rw [hdiv]
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hexp : ((r ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ)) =
      (r : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma sum_range_shift {m : ℕ} (hm : 0 < m) (k : ℕ) (f : ℕ → ℂ) :
    ∑ h ∈ range m, f ((k + h) % m) = ∑ j ∈ range m, f j := by
  refine Finset.sum_bij (fun h _ => (k + h) % m) ?_ ?_ ?_ ?_
  · intro h _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · intro h₁ hh₁ h₂ hh₂ heq
    have h₁lt : h₁ < m := Finset.mem_range.mp hh₁
    have h₂lt : h₂ < m := Finset.mem_range.mp hh₂
    have hmod : h₁ ≡ h₂ [MOD m] := Nat.ModEq.add_left_cancel' k heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt h₁lt, Nat.mod_eq_of_lt h₂lt] at hmod
    exact hmod
  · intro j hj
    have hjlt : j < m := Finset.mem_range.mp hj
    refine ⟨(m - k % m + j) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    have hklt : k % m < m := Nat.mod_lt k hm
    calc (k + (m - k % m + j) % m) % m
        = (k + (m - k % m + j)) % m := Nat.add_mod_mod k (m - k % m + j) m
      _ = (k % m + (m - k % m + j)) % m := (Nat.mod_add_mod k m (m - k % m + j)).symm
      _ = (m + j) % m := by congr 1; omega
      _ = j % m := Nat.add_mod_left m j
      _ = j := Nat.mod_eq_of_lt hjlt
  · intro _ _
    rfl

private lemma sum_range_double_shift {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℂ) :
    ∑ j ∈ range m, ∑ k ∈ range m, f j k =
      ∑ h ∈ range m, ∑ k ∈ range m, f ((k + h) % m) k := by
  rw [Finset.sum_comm]
  calc ∑ k ∈ range m, ∑ j ∈ range m, f j k
      = ∑ k ∈ range m, ∑ h ∈ range m, f ((k + h) % m) k := by
        refine Finset.sum_congr rfl ?_
        intro k _
        exact (sum_range_shift hm k (fun j => f j k)).symm
    _ = ∑ h ∈ range m, ∑ k ∈ range m, f ((k + h) % m) k := Finset.sum_comm

private lemma addChar_norm_eq_one {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (x : F) : ‖χ x‖ = 1 := by
  have hpow : (χ x) ^ (Fintype.card F) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnpow : ‖χ x‖ ^ (Fintype.card F) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (χ x)) hpos).mp hnpow

private lemma addChar_star {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (x : F) : star (χ x) = χ (-x) := by
  have h1 : χ x * star (χ x) = 1 := by
    rw [mul_star_eq_norm_sq, addChar_norm_eq_one]
    norm_num
  have h2 : χ x * χ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : χ x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_addChar_mul_eq_zero {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (u : F) (hu : u ≠ 0) :
    ∑ x : F, χ (u * x) = 0 := by
  have hex : ∃ y : F, χ y ≠ 1 := by
    by_contra h
    push Not at h
    apply hχ
    ext y
    exact h y
  rcases hex with ⟨y, hy⟩
  let z : F := u⁻¹ * y
  have huz : u * z = y := by
    dsimp [z]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have hsum : ∑ x : F, χ (u * x) = (∑ x : F, χ (u * x)) * χ y := by
    calc ∑ x : F, χ (u * x)
        = ∑ x : F, χ (u * (x + z)) :=
          (Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)).symm
      _ = ∑ x : F, χ (u * x) * χ y := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [mul_add, huz, AddChar.map_add_eq_mul]
      _ = (∑ x : F, χ (u * x)) * χ y := (Finset.sum_mul _ _ _).symm
  have hzero : (∑ x : F, χ (u * x)) * (χ y - 1) = 0 := by
    linear_combination -hsum
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hy)

private lemma pow_inj_range {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : orderOf α = Fintype.card F - 1)
    {j k : ℕ} (hj : j < Fintype.card F - 1) (hk : k < Fintype.card F - 1)
    (heq : α ^ j = α ^ k) : j = k := by
  have hle : ∀ a b : ℕ, a ≤ b → b < Fintype.card F - 1 → α ^ a = α ^ b → a = b := by
    intro a b hab hblt hpow
    have h1 : α ^ (b - a) = 1 := by
      apply mul_left_cancel (a := α ^ a)
      rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hpow]
    have hdvd : orderOf α ∣ b - a := orderOf_dvd_of_pow_eq_one h1
    rw [hα] at hdvd
    have hsub : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  rcases le_total j k with hjk | hkj
  · exact hle j k hjk hk heq
  · exact (hle k j hkj hj heq.symm).symm

private lemma unit_pow_mod {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : orderOf α = Fintype.card F - 1) (a : ℕ) :
    α ^ (a % (Fintype.card F - 1)) = α ^ a := by
  have hord : α ^ (Fintype.card F - 1) = 1 := by
    rw [← hα]
    exact pow_orderOf_eq_one α
  have hdiv := Nat.div_add_mod a (Fintype.card F - 1)
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hord, one_pow, one_mul]

private lemma sum_range_pow_eq_sub {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : orderOf α = Fintype.card F - 1) (f : F → ℂ) :
    ∑ k ∈ range (Fintype.card F - 1), f ((α ^ k : Fˣ) : F) = (∑ x : F, f x) - f 0 := by
  classical
  let g : ℕ → F := fun k => ((α ^ k : Fˣ) : F)
  have hinj : Set.InjOn g (range (Fintype.card F - 1) : Set ℕ) := by
    intro j hj k hk heq
    have hju : α ^ j = α ^ k := Units.ext heq
    exact pow_inj_range hα (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hju
  have hsub : (range (Fintype.card F - 1)).image g ⊆ (Finset.univ : Finset F).erase 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨Units.ne_zero (α ^ k), Finset.mem_univ _⟩
  have hcard : ((range (Fintype.card F - 1)).image g).card =
      ((Finset.univ : Finset F).erase 0).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  have himg : (range (Fintype.card F - 1)).image g = (Finset.univ : Finset F).erase 0 :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hsum : ∑ k ∈ range (Fintype.card F - 1), f (g k) =
      ∑ x ∈ (Finset.univ : Finset F).erase 0, f x := by
    rw [← himg, Finset.sum_image (fun j hj k hk heq => hinj hj hk heq)]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset F) f (Finset.mem_univ (0 : F))
  change ∑ k ∈ range (Fintype.card F - 1), f (g k) = (∑ x : F, f x) - f 0
  rw [hsum]
  exact eq_sub_of_add_eq' hadd

private lemma sum_range_addChar_mul_pow {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : orderOf α = Fintype.card F - 1)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (u : F) (hu : u ≠ 0) :
    ∑ k ∈ range (Fintype.card F - 1), χ (u * ((α ^ k : Fˣ) : F)) = -1 := by
  rw [sum_range_pow_eq_sub hα (fun x => χ (u * x)),
    sum_addChar_mul_eq_zero χ hχ u hu, mul_zero, AddChar.map_zero_eq_one, zero_sub]

private lemma gauss_sum_norm {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : orderOf α = Fintype.card F - 1)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) {u : F} (hu : u ≠ 0)
    {h : ℕ} (h1 : 1 ≤ h) (h2 : h < Fintype.card F - 1) (h3 : 2 * h ≠ Fintype.card F - 1) :
    ‖∑ k ∈ range (Fintype.card F - 1),
      omega (Fintype.card F - 1) ^ (2 * h * k) * χ (u * ((α ^ k : Fˣ) : F))‖ =
      Real.sqrt (Fintype.card F) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hm : 0 < m := by omega
  set G : ℂ := ∑ k ∈ range m, omega m ^ (2 * h * k) * χ (u * ((α ^ k : Fˣ) : F))
  have hGsq : ((‖G‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by
    rw [← mul_star_eq_norm_sq]
    dsimp only [G]
    rw [star_sum, Finset.sum_mul_sum, sum_range_double_shift hm]
    have hterm : ∀ d ∈ range m,
        ∑ k ∈ range m,
          (omega m ^ (2 * h * ((k + d) % m)) * χ (u * ((α ^ ((k + d) % m) : Fˣ) : F))) *
            star (omega m ^ (2 * h * k) * χ (u * ((α ^ k : Fˣ) : F))) =
          omega m ^ (2 * h * d) *
            ∑ k ∈ range m, χ ((u * (((α ^ d : Fˣ) : F) - 1)) * ((α ^ k : Fˣ) : F)) := by
      intro d _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hmod : 2 * h * ((k + d) % m) ≡ 2 * h * k + 2 * h * d [MOD m] := by
        have h1' : 2 * h * ((k + d) % m) ≡ 2 * h * (k + d) [MOD m] :=
          Nat.ModEq.mul_left (2 * h) (Nat.mod_modEq (k + d) m)
        rwa [mul_add] at h1'
      have hom : omega m ^ (2 * h * ((k + d) % m)) * star (omega m ^ (2 * h * k)) =
          omega m ^ (2 * h * d) := by
        rw [omega_pow_eq_of_modEq hm hmod, pow_add]
        calc (omega m ^ (2 * h * k) * omega m ^ (2 * h * d)) * star (omega m ^ (2 * h * k))
            = (omega m ^ (2 * h * k) * star (omega m ^ (2 * h * k))) * omega m ^ (2 * h * d) := by
              ring
          _ = omega m ^ (2 * h * d) := by rw [omega_pow_mul_star, one_mul]
      have hunit : ((α ^ ((k + d) % m) : Fˣ) : F) =
          ((α ^ d : Fˣ) : F) * ((α ^ k : Fˣ) : F) := by
        rw [unit_pow_mod hα, pow_add, mul_comm (α ^ k) (α ^ d), Units.val_mul]
      have hchi : χ (u * ((α ^ ((k + d) % m) : Fˣ) : F)) *
            star (χ (u * ((α ^ k : Fˣ) : F))) =
          χ ((u * (((α ^ d : Fˣ) : F) - 1)) * ((α ^ k : Fˣ) : F)) := by
        rw [hunit, addChar_star, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [star_mul']
      calc (omega m ^ (2 * h * ((k + d) % m)) * χ (u * ((α ^ ((k + d) % m) : Fˣ) : F))) *
            (star (omega m ^ (2 * h * k)) * star (χ (u * ((α ^ k : Fˣ) : F))))
          = (omega m ^ (2 * h * ((k + d) % m)) * star (omega m ^ (2 * h * k))) *
              (χ (u * ((α ^ ((k + d) % m) : Fˣ) : F)) * star (χ (u * ((α ^ k : Fˣ) : F)))) := by
            ring
        _ = omega m ^ (2 * h * d) *
              χ ((u * (((α ^ d : Fˣ) : F) - 1)) * ((α ^ k : Fˣ) : F)) := by
            rw [hom, hchi]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
    have h0 : omega m ^ (2 * h * 0) *
        ∑ k ∈ range m, χ ((u * (((α ^ 0 : Fˣ) : F) - 1)) * ((α ^ k : Fˣ) : F)) = (m : ℂ) := by
      simp [AddChar.map_zero_eq_one]
    have hrest : ∑ d ∈ (range m).erase 0,
        omega m ^ (2 * h * d) *
          ∑ k ∈ range m, χ ((u * (((α ^ d : Fˣ) : F) - 1)) * ((α ^ k : Fˣ) : F)) =
        -(∑ d ∈ (range m).erase 0, omega m ^ (2 * h * d)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hdm : d < m := Finset.mem_range.mp (Finset.mem_erase.mp hd).2
      have hane1 : ((α ^ d : Fˣ) : F) - 1 ≠ 0 := by
        intro hz
        have hval : ((α ^ d : Fˣ) : F) = ((α ^ 0 : Fˣ) : F) := by
          simpa [sub_eq_zero] using hz
        exact hd0 (pow_inj_range hα hdm hm (Units.ext hval))
      have hunz : u * (((α ^ d : Fˣ) : F) - 1) ≠ 0 := mul_ne_zero hu hane1
      rw [sum_range_addChar_mul_pow hα χ hχ _ hunz]
      ring
    have hgeom : ∑ d ∈ (range m).erase 0, omega m ^ (2 * h * d) = -1 := by
      have hfull := sum_omega_pow_two_mul h1 h2 h3
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)] at hfull
      simp only [mul_zero, pow_zero] at hfull
      linear_combination hfull
    rw [h0, hrest, hgeom]
    have hqm : (m : ℂ) + 1 = (q : ℂ) := by
      have : m + 1 = q := by omega
      exact_mod_cast this
    linear_combination hqm
  have hreal : ‖G‖ ^ 2 = (q : ℝ) := Complex.ofReal_injective (by simpa using hGsq)
  rw [← hreal, Real.sqrt_sq (norm_nonneg G)]

private lemma mixedSum_norm_sq_eq {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) :
    ((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ range (Fintype.card F - 1),
        omega (Fintype.card F - 1) ^ (h ^ 2) *
          ∑ k ∈ range (Fintype.card F - 1),
            omega (Fintype.card F - 1) ^ (2 * h * k) *
              χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hm : 0 < m := by omega
  rw [← mul_star_eq_norm_sq]
  change (∑ j ∈ range m, omega m ^ (j ^ 2) * χ ((α ^ j : Fˣ) : F)) *
      star (∑ k ∈ range m, omega m ^ (k ^ 2) * χ ((α ^ k : Fˣ) : F)) = _
  rw [star_sum, Finset.sum_mul_sum, sum_range_double_shift hm]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hmod : ((k + h) % m) ^ 2 ≡ k ^ 2 + (h ^ 2 + 2 * h * k) [MOD m] := by
    have h1' : ((k + h) % m) ^ 2 ≡ (k + h) ^ 2 [MOD m] :=
      Nat.ModEq.pow 2 (Nat.mod_modEq (k + h) m)
    have h2' : (k + h) ^ 2 = k ^ 2 + (h ^ 2 + 2 * h * k) := by ring
    rwa [h2'] at h1'
  have hom : omega m ^ (((k + h) % m) ^ 2) * star (omega m ^ (k ^ 2)) =
      omega m ^ (h ^ 2) * omega m ^ (2 * h * k) := by
    rw [omega_pow_eq_of_modEq hm hmod, pow_add, pow_add]
    calc (omega m ^ (k ^ 2) * (omega m ^ (h ^ 2) * omega m ^ (2 * h * k))) *
          star (omega m ^ (k ^ 2))
        = (omega m ^ (k ^ 2) * star (omega m ^ (k ^ 2))) *
            (omega m ^ (h ^ 2) * omega m ^ (2 * h * k)) := by ring
      _ = omega m ^ (h ^ 2) * omega m ^ (2 * h * k) := by rw [omega_pow_mul_star, one_mul]
  have hunit : ((α ^ ((k + h) % m) : Fˣ) : F) =
      ((α ^ h : Fˣ) : F) * ((α ^ k : Fˣ) : F) := by
    rw [unit_pow_mod hα, pow_add, mul_comm (α ^ k) (α ^ h), Units.val_mul]
  have hchi : χ ((α ^ ((k + h) % m) : Fˣ) : F) * star (χ ((α ^ k : Fˣ) : F)) =
      χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) := by
    rw [hunit, addChar_star, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [star_mul']
  calc (omega m ^ (((k + h) % m) ^ 2) * χ ((α ^ ((k + h) % m) : Fˣ) : F)) *
        (star (omega m ^ (k ^ 2)) * star (χ ((α ^ k : Fˣ) : F)))
      = (omega m ^ (((k + h) % m) ^ 2) * star (omega m ^ (k ^ 2))) *
          (χ ((α ^ ((k + h) % m) : Fˣ) : F) * star (χ ((α ^ k : Fˣ) : F))) := by ring
    _ = omega m ^ (h ^ 2) * (omega m ^ (2 * h * k) *
          χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F))) := by
        rw [hom, hchi, mul_assoc]

private lemma term_zero_val {F : Type*} [Field F] [Fintype F] (α : Fˣ) (χ : AddChar F ℂ) :
    omega (Fintype.card F - 1) ^ (0 ^ 2) *
      ∑ k ∈ range (Fintype.card F - 1),
        omega (Fintype.card F - 1) ^ (2 * 0 * k) *
          χ ((((α ^ 0 : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) =
      ((Fintype.card F - 1 : ℕ) : ℂ) := by
  simp [AddChar.map_zero_eq_one]

private lemma term_half_val {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ : χ ≠ 1)
    (heven : 2 ∣ Fintype.card F - 1) :
    omega (Fintype.card F - 1) ^ (((Fintype.card F - 1) / 2) ^ 2) *
      ∑ k ∈ range (Fintype.card F - 1),
        omega (Fintype.card F - 1) ^ (2 * ((Fintype.card F - 1) / 2) * k) *
          χ ((((α ^ ((Fintype.card F - 1) / 2) : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) =
      -((-1 : ℂ) ^ ((Fintype.card F - 1) / 2)) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hm : 0 < m := by omega
  have hhalf_pos : 0 < m / 2 := by
    rcases heven with ⟨r, hr⟩
    omega
  have hhalf_lt : m / 2 < m := by omega
  have hmul : 2 * (m / 2) = m := Nat.mul_div_cancel' heven
  have hinner : ∑ k ∈ range m,
      omega m ^ (2 * (m / 2) * k) *
        χ ((((α ^ (m / 2) : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) = -1 := by
    have hrew : ∑ k ∈ range m,
        omega m ^ (2 * (m / 2) * k) *
          χ ((((α ^ (m / 2) : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) =
        ∑ k ∈ range m, χ ((((α ^ (m / 2) : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F)) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hmul, pow_mul, omega_pow_self hm, one_pow, one_mul]
    rw [hrew]
    have hne : ((α ^ (m / 2) : Fˣ) : F) - 1 ≠ 0 := by
      intro hz
      have hval : ((α ^ (m / 2) : Fˣ) : F) = ((α ^ 0 : Fˣ) : F) := by
        simpa [sub_eq_zero] using hz
      have heq := pow_inj_range hα hhalf_lt hm (Units.ext hval)
      omega
    exact sum_range_addChar_mul_pow hα χ hχ _ hne
  rw [omega_pow_half_sq hm heven, hinner]
  ring

private lemma term_generic_norm {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ : χ ≠ 1)
    {h : ℕ} (h1 : 1 ≤ h) (h2 : h < Fintype.card F - 1) (h3 : 2 * h ≠ Fintype.card F - 1) :
    ‖omega (Fintype.card F - 1) ^ (h ^ 2) *
      ∑ k ∈ range (Fintype.card F - 1),
        omega (Fintype.card F - 1) ^ (2 * h * k) *
          χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F))‖ =
      Real.sqrt (Fintype.card F) := by
  have hm : 0 < Fintype.card F - 1 := by omega
  have hne : ((α ^ h : Fˣ) : F) - 1 ≠ 0 := by
    intro hz
    have hval : ((α ^ h : Fˣ) : F) = ((α ^ 0 : Fˣ) : F) := by
      simpa [sub_eq_zero] using hz
    have heq := pow_inj_range hα h2 hm (Units.ext hval)
    omega
  rw [norm_mul, norm_pow, omega_norm, one_pow, one_mul]
  exact gauss_sum_norm hα χ hχ hne h1 h2 h3

private lemma bound_mod4_eq_3 {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ : χ ≠ 1)
    (hmod : Fintype.card F % 4 = 3) :
    ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 ≤
      (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 3) * Real.sqrt (Fintype.card F) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq3 : 3 ≤ q := by
    have : 2 ≤ q := Fintype.one_lt_card
    omega
  have hm : 0 < m := by omega
  have heven : 2 ∣ m := ⟨m / 2, by omega⟩
  have hhalf_ne0 : m / 2 ≠ 0 := by omega
  have hhalf_lt : m / 2 < m := by omega
  set T : ℕ → ℂ := fun h =>
    omega m ^ (h ^ 2) *
      ∑ k ∈ range m, omega m ^ (2 * h * k) *
        χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F))
  have hsplit : ((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) + ∑ h ∈ ((range m).erase 0).erase (m / 2), T h := by
    rw [mixedSum_norm_sq_eq α χ hα]
    change ∑ h ∈ range m, T h = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_range.mpr hhalf_lt⟩)]
    have ht0 : T 0 = (m : ℂ) := term_zero_val α χ
    have hth : T (m / 2) = 1 := by
      have h1 := term_half_val α χ hα hχ heven
      have hodd : Odd (m / 2) := ⟨(m / 2) / 2, by omega⟩
      rw [hodd.neg_one_pow, neg_neg] at h1
      exact h1
    have hqm : (m : ℂ) + 1 = (q : ℂ) := by
      have : m + 1 = q := by omega
      exact_mod_cast this
    rw [ht0, hth, ← add_assoc, hqm]
  have hnorm_lhs : ‖((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ)‖ =
      ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← hnorm_lhs, hsplit]
  have htri : ‖(q : ℂ) + ∑ h ∈ ((range m).erase 0).erase (m / 2), T h‖ ≤
      ‖(q : ℂ)‖ + ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hsum_norm : ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ =
      ((q : ℝ) - 3) * Real.sqrt q := by
    have hcongr : ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ =
        ∑ _h ∈ ((range m).erase 0).erase (m / 2), Real.sqrt q := by
      refine Finset.sum_congr rfl ?_
      intro h hh
      have hh1 : h ≠ m / 2 := (Finset.mem_erase.mp hh).1
      have hh2 := Finset.mem_erase.mp (Finset.mem_erase.mp hh).2
      have hne0 : h ≠ 0 := hh2.1
      have hlt : h < m := Finset.mem_range.mp hh2.2
      exact term_generic_norm α χ hα hχ (by omega) hlt (by omega)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((range m).erase 0).erase (m / 2)).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_range.mpr hhalf_lt⟩),
        Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
      omega
    rw [hcard]
    have hcast : ((m - 2 : ℕ) : ℝ) = (q : ℝ) - 3 := by
      have : (m - 2) + 3 = q := by omega
      have h' : ((m - 2 : ℕ) : ℝ) + 3 = (q : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
  have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := Complex.norm_natCast q
  rw [hqnorm, hsum_norm] at htri
  exact htri

private lemma bound_mod4_eq_1 {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ : χ ≠ 1)
    (hmod : Fintype.card F % 4 = 1) :
    ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 ≤
      ((Fintype.card F : ℝ) - 2) + ((Fintype.card F : ℝ) - 3) * Real.sqrt (Fintype.card F) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq5 : 5 ≤ q := by
    have : 2 ≤ q := Fintype.one_lt_card
    omega
  have hm : 0 < m := by omega
  have heven : 2 ∣ m := ⟨m / 2, by omega⟩
  have hhalf_ne0 : m / 2 ≠ 0 := by omega
  have hhalf_lt : m / 2 < m := by omega
  set T : ℕ → ℂ := fun h =>
    omega m ^ (h ^ 2) *
      ∑ k ∈ range m, omega m ^ (2 * h * k) *
        χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F))
  have hsplit : ((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) - 2 : ℝ) : ℂ) + ∑ h ∈ ((range m).erase 0).erase (m / 2), T h := by
    rw [mixedSum_norm_sq_eq α χ hα]
    change ∑ h ∈ range m, T h = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_range.mpr hhalf_lt⟩)]
    have ht0 : T 0 = (m : ℂ) := term_zero_val α χ
    have hth : T (m / 2) = -1 := by
      have h1 := term_half_val α χ hα hχ heven
      have hev : Even (m / 2) := ⟨(m / 2) / 2, by omega⟩
      rw [hev.neg_one_pow] at h1
      exact h1
    have hqm : (m : ℂ) + (-1) = (((q : ℝ) - 2 : ℝ) : ℂ) := by
      have h1 : m + 1 = q := by omega
      have h2 : (m : ℂ) + 1 = (q : ℂ) := by exact_mod_cast h1
      push_cast
      linear_combination h2
    rw [ht0, hth, ← add_assoc, hqm]
  have hnorm_lhs : ‖((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ)‖ =
      ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← hnorm_lhs, hsplit]
  have htri : ‖(((q : ℝ) - 2 : ℝ) : ℂ) + ∑ h ∈ ((range m).erase 0).erase (m / 2), T h‖ ≤
      ‖(((q : ℝ) - 2 : ℝ) : ℂ)‖ + ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hsum_norm : ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ =
      ((q : ℝ) - 3) * Real.sqrt q := by
    have hcongr : ∑ h ∈ ((range m).erase 0).erase (m / 2), ‖T h‖ =
        ∑ _h ∈ ((range m).erase 0).erase (m / 2), Real.sqrt q := by
      refine Finset.sum_congr rfl ?_
      intro h hh
      have hh1 : h ≠ m / 2 := (Finset.mem_erase.mp hh).1
      have hh2 := Finset.mem_erase.mp (Finset.mem_erase.mp hh).2
      have hne0 : h ≠ 0 := hh2.1
      have hlt : h < m := Finset.mem_range.mp hh2.2
      exact term_generic_norm α χ hα hχ (by omega) hlt (by omega)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((range m).erase 0).erase (m / 2)).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_range.mpr hhalf_lt⟩),
        Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
      omega
    rw [hcard]
    have hcast : ((m - 2 : ℕ) : ℝ) = (q : ℝ) - 3 := by
      have : (m - 2) + 3 = q := by omega
      have h' : ((m - 2 : ℕ) : ℝ) + 3 = (q : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
  have hq2norm : ‖(((q : ℝ) - 2 : ℝ) : ℂ)‖ = (q : ℝ) - 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    linarith
  rw [hq2norm, hsum_norm] at htri
  exact htri

private lemma bound_general {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ : χ ≠ 1) :
    ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) + ((Fintype.card F : ℝ) - 2) * Real.sqrt (Fintype.card F) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    exact Real.one_le_sqrt.mpr this
  have hcases : q % 2 = 0 ∨ q % 4 = 3 ∨ q % 4 = 1 := by omega
  rcases hcases with heven | h3 | h1
  · have hm : 0 < m := by omega
    set T : ℕ → ℂ := fun h =>
      omega m ^ (h ^ 2) *
        ∑ k ∈ range m, omega m ^ (2 * h * k) *
          χ ((((α ^ h : Fˣ) : F) - 1) * ((α ^ k : Fˣ) : F))
    have hsplit : ((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ) =
        (m : ℂ) + ∑ h ∈ (range m).erase 0, T h := by
      rw [mixedSum_norm_sq_eq α χ hα]
      change ∑ h ∈ range m, T h = _
      have ht0 : T 0 = (m : ℂ) := term_zero_val α χ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm), ht0]
    have hnorm_lhs : ‖((‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 : ℝ) : ℂ)‖ =
        ‖OMA.S_mo_357098_c2.mixedSum α χ‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← hnorm_lhs, hsplit]
    have htri : ‖(m : ℂ) + ∑ h ∈ (range m).erase 0, T h‖ ≤
        ‖(m : ℂ)‖ + ∑ h ∈ (range m).erase 0, ‖T h‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hsum_norm : ∑ h ∈ (range m).erase 0, ‖T h‖ = ((q : ℝ) - 2) * Real.sqrt q := by
      have hcongr : ∑ h ∈ (range m).erase 0, ‖T h‖ =
          ∑ _h ∈ (range m).erase 0, Real.sqrt q := by
        refine Finset.sum_congr rfl ?_
        intro h hh
        have hne0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
        have hlt : h < m := Finset.mem_range.mp (Finset.mem_erase.mp hh).2
        exact term_generic_norm α χ hα hχ (by omega) hlt (by omega)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((range m).erase 0).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
      rw [hcard]
      have hcast : ((m - 1 : ℕ) : ℝ) = (q : ℝ) - 2 := by
        have : (m - 1) + 2 = q := by omega
        have h' : ((m - 1 : ℕ) : ℝ) + 2 = (q : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast]
    have hmnorm : ‖(m : ℂ)‖ = (q : ℝ) - 1 := by
      rw [Complex.norm_natCast]
      have : m + 1 = q := by omega
      have h' : (m : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
      linarith
    rw [hmnorm, hsum_norm] at htri
    exact htri
  · have hb := bound_mod4_eq_3 α χ hα hχ h3
    linarith
  · have hb := bound_mod4_eq_1 α χ hα hχ h1
    linarith

private lemma parseval_eq {F : Type*} [Field F] [Fintype F]
    (α : Fˣ) (χ₀ : AddChar F ℂ) (hα : orderOf α = Fintype.card F - 1) (hχ₀ : χ₀ ≠ 1) :
    ∑ a : F, ‖OMA.S_mo_357098_c2.mixedSum α (AddChar.mulShift χ₀ a)‖ ^ 2 =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  set q := Fintype.card F with hq_def
  set m := q - 1 with hm_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_one]
  have h1 : ∑ a : F, ((‖OMA.S_mo_357098_c2.mixedSum α (AddChar.mulShift χ₀ a)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : F, ∑ j ∈ range m, ∑ k ∈ range m,
        (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
          χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [← mul_star_eq_norm_sq]
    change (∑ j ∈ range m, omega m ^ (j ^ 2) * (AddChar.mulShift χ₀ a) ((α ^ j : Fˣ) : F)) *
        star (∑ k ∈ range m, omega m ^ (k ^ 2) * (AddChar.mulShift χ₀ a) ((α ^ k : Fˣ) : F)) = _
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [star_mul', AddChar.mulShift_apply, AddChar.mulShift_apply, addChar_star]
    have hchi : χ₀ (a * ((α ^ j : Fˣ) : F)) * χ₀ (-(a * ((α ^ k : Fˣ) : F))) =
        χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc (omega m ^ (j ^ 2) * χ₀ (a * ((α ^ j : Fˣ) : F))) *
          (star (omega m ^ (k ^ 2)) * χ₀ (-(a * ((α ^ k : Fˣ) : F))))
        = (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
            (χ₀ (a * ((α ^ j : Fˣ) : F)) * χ₀ (-(a * ((α ^ k : Fˣ) : F)))) := by ring
      _ = (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
            χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) := by rw [hchi]
  have h2 : ∑ a : F, ∑ j ∈ range m, ∑ k ∈ range m,
        (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
          χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) =
      ∑ j ∈ range m, ∑ k ∈ range m,
        (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
          ∑ a : F, χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
  have h3 : ∑ j ∈ range m, ∑ k ∈ range m,
        (omega m ^ (j ^ 2) * star (omega m ^ (k ^ 2))) *
          ∑ a : F, χ₀ ((((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F)) * a) =
      ∑ _j ∈ range m, (q : ℂ) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.sum_eq_single j]
    · rw [omega_pow_mul_star, one_mul, sub_self]
      simp [AddChar.map_zero_eq_one, hq_def]
    · intro k hk hkj
      have hne : ((α ^ j : Fˣ) : F) - ((α ^ k : Fˣ) : F) ≠ 0 := by
        intro hz
        have hval : ((α ^ j : Fˣ) : F) = ((α ^ k : Fˣ) : F) := sub_eq_zero.mp hz
        exact hkj (pow_inj_range hα (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
          (Units.ext hval)).symm
      rw [sum_addChar_mul_eq_zero χ₀ hχ₀ _ hne, mul_zero]
    · intro hnj
      exact absurd hj hnj
  rw [h1, h2, h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmcast : (m : ℂ) = (q : ℂ) - 1 := by
    have : m + 1 = q := by omega
    have h' : (m : ℂ) + 1 = (q : ℂ) := by exact_mod_cast this
    linear_combination h'
  rw [hmcast, mul_comm]

end OMA.S_mo_357098_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_357098_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ α χ hα hχ
    exact OMA.S_mo_357098_c2_proof.bound_general α χ hα hχ
  · intro F _ _ α χ hα hχ hmod
    exact OMA.S_mo_357098_c2_proof.bound_mod4_eq_3 α χ hα hχ hmod
  · intro F _ _ α χ hα hχ hmod
    exact OMA.S_mo_357098_c2_proof.bound_mod4_eq_1 α χ hα hχ hmod
  · intro F _ _ α χ₀ hα hχ₀
    exact OMA.S_mo_357098_c2_proof.parseval_eq α χ₀ hα hχ₀
