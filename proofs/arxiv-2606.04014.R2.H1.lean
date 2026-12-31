import OMAReductions.R_arxiv_2606_04014_R2

-- Credit: @Qwert-ly
-- In characteristic two, differentiating f times a square gives a
-- rectangular coefficient test for independence in the Milnor algebra.

open OMA.S_arxiv_2606_04014
open MvPowerSeries

namespace OMA.CharTwoBound

variable {K : Type} [Field K] {n : ℕ}

abbrev Exp (n : ℕ) := Fin n →₀ ℕ

def Hit (f : Series K n) (b : Fin n → ℕ) : Prop :=
  ∃ d : Exp n, (∀ j, d j < b j) ∧ coeff d f ≠ 0

theorem Hit.mono {b c : Fin n → ℕ} {f : Series K n}
    (h : Hit f b) (hbc : ∀ j, b j ≤ c j) : Hit f c := by
  obtain ⟨d, hd, hne⟩ := h
  exact ⟨d, fun j => (hd j).trans_le (hbc j), hne⟩

-- The annihilator of g after truncating to the given box.
def cut (b : Fin n → ℕ) (g : Series K n) : Ideal (Series K n) where
  carrier := {f | ∀ d : Exp n, (∀ j, d j < b j) → coeff d (f * g) = 0}
  zero_mem' := by
    intro d _
    rw [zero_mul, map_zero]
  add_mem' := by
    intro f f' hf hf' d hd
    rw [add_mul, map_add, hf d hd, hf' d hd, add_zero]
  smul_mem' := by
    intro a f hf d hd
    change coeff d (a * f * g) = 0
    rw [mul_assoc, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    rw [hf p.2 (fun j => by
      have hj := hd j
      rw [← he, Finsupp.add_apply] at hj
      omega), mul_zero]

theorem Hit.not_mem {f : Series K n} {q : ℕ} (h : Hit f (fun _ => q)) :
    f ∉ variablePowerIdeal q := by
  have hle : (variablePowerIdeal q : Ideal (Series K n)) ≤ cut (fun _ => q) 1 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩ d hd
    rw [mul_one]
    change coeff d ((X i : Series K n) ^ q) = 0
    rw [X_pow_eq, coeff_monomial_ne]
    intro he
    have hi := hd i
    rw [he, Finsupp.single_eq_same] at hi
    exact lt_irrefl _ hi
  obtain ⟨d, hd, hne⟩ := h
  intro hf
  exact hne (by simpa only [mul_one] using hle hf d hd)

section CharacteristicTwo

variable [CharP K 2]

theorem twice_zero (a : K) : a + a = 0 := by
  have ht : (2 : K) = 0 := CharP.ofNat_eq_zero K 2
  rw [← two_mul, ht, zero_mul]

theorem derivative_cut {f g : Series K n} {b : Fin n → ℕ}
    (h : ¬ Hit (f * g ^ 2) (fun j => 2 * b j)) :
    jacobian f ≤ cut (fun j => 2 * b j) (g ^ 2) := by
  have htwo : (2 : Series K n) = 0 := by
    have ht : (2 : K) = 0 := CharP.ofNat_eq_zero K 2
    simpa only [map_ofNat, map_zero] using congrArg (C (σ := Fin n)) ht
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩ d hd
  change ∀ j, d j < 2 * b j at hd
  have hdif : pderiv K i (f * g ^ 2) = pderiv K i f * g ^ 2 := by
    rw [Derivation.leibniz, pderiv_pow, Nat.cast_ofNat, htwo, zero_mul, zero_mul,
      smul_zero, zero_add, smul_eq_mul, mul_comm]
  rw [← hdif, coeff_pderiv]
  by_cases he : d i + 1 = 2 * b i
  · have hc : (d i : K) + 1 = 0 := by
      rw [← Nat.cast_add_one, he, Nat.cast_mul, Nat.cast_ofNat]
      exact (two_mul _).trans (twice_zero _)
    rw [hc, mul_zero]
  · have hz : coeff (d + Finsupp.single i 1) (f * g ^ 2) = 0 := by
      by_contra hne
      refine h ⟨_, ?_, hne⟩
      intro j
      rw [Finsupp.add_apply, Finsupp.single_apply]
      have hj := hd j
      split
      · subst j
        exact lt_of_le_of_ne (Nat.succ_le_of_lt (hd i)) he
      · simpa only [add_zero] using hj
    rw [hz, zero_mul]

-- Off the diagonal the two summands exchanged by swapping the factors cancel.
theorem square_off_diag (g : Series K n) (d : Exp n) :
    (∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.1 ≠ p.2),
      coeff p.1 g * coeff p.2 g) = 0 := by
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    change coeff p.1 g * coeff p.2 g + coeff p.2 g * coeff p.1 g = 0
    rw [mul_comm (coeff p.2 g), twice_zero]
  · intro p hp _ he
    exact (Finset.mem_filter.mp hp).2 (congrArg Prod.snd he)
  · intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_antidiagonal.mpr ?_, fun he => hn he.symm⟩
    exact (add_comm _ _).trans (Finset.mem_antidiagonal.mp hm)

theorem square_coeff_sum (g : Series K n) (d : Exp n) :
    coeff d (g ^ 2) =
      ∑ p ∈ (Finset.antidiagonal d).filter (fun p => p.1 = p.2),
        coeff p.1 g * coeff p.2 g := by
  rw [sq, coeff_mul, ← Finset.sum_filter_add_sum_filter_not
    (Finset.antidiagonal d) (fun p => p.1 = p.2), square_off_diag, add_zero]

theorem square_coeff (g : Series K n) (d : Exp n) :
    coeff (d + d) (g ^ 2) = coeff d g * coeff d g := by
  rw [square_coeff_sum, Finset.sum_eq_single_of_mem (d, d) (by simp)]
  rintro ⟨a, b⟩ hp hn
  obtain ⟨hab, he⟩ := Finset.mem_filter.mp hp
  change a = b at he
  subst b
  have hadd : a + a = d + d := Finset.mem_antidiagonal.mp hab
  have had : a = d := by
    ext i
    have hi := DFunLike.congr_fun hadd i
    simp only [Finsupp.add_apply] at hi
    omega
  exact (hn (by rw [had])).elim

theorem square_support {g : Series K n} {d : Exp n} (h : coeff d (g ^ 2) ≠ 0) :
    ∃ a : Exp n, a + a = d ∧ coeff a g ≠ 0 := by
  rw [square_coeff_sum] at h
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hp
  obtain ⟨hab, he⟩ := Finset.mem_filter.mp hp
  change a = b at he
  subst b
  have hz : coeff a g = 0 := by
    by_contra ha
    exact hn ⟨a, Finset.mem_antidiagonal.mp hab, ha⟩
  exact mul_eq_zero_of_left hz _

end CharacteristicTwo
end OMA.CharTwoBound

open OMA.S_arxiv_2606_04014
open MvPowerSeries

namespace OMA.CharTwoBound

variable {K : Type} [Field K] {n : ℕ}

-- Count independent residue classes by testing linear combinations upstairs.
theorem count_classes {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    {α : Type} [Fintype α] (m : α → Exp n)
    (test : ∀ c : α → K, (∑ a, monomial (m a) (c a)) ∈ jacobian f → ∀ a, c a = 0) :
    Fintype.card α ≤ Module.finrank K (MilnorAlgebra f) := by
  let π := Ideal.Quotient.mkₐ K (jacobian f)
  have hli : LinearIndependent K (fun a => π (monomial (m a) 1)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply test c
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (∑ a, monomial (m a) (c a)) = 0
    rw [map_sum]
    refine (Finset.sum_congr rfl ?_).trans hc
    intro a _
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  exact hli.fintype_card_le_finrank

theorem count_zero {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    {α : Type} [Fintype α] (m : α → Exp n) (hm : Function.Injective m)
    (hz : ∀ y ∈ jacobian f, ∀ a, coeff (m a) y = 0) :
    Fintype.card α ≤ Module.finrank K (MilnorAlgebra f) := by
  apply count_classes m
  intro c hc a
  have h := hz _ hc a
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a),
    coeff_monomial_same] at h
  · exact h
  · intro a' _ hne
    exact coeff_monomial_ne (fun he => hne (hm he.symm)) _

noncomputable def digit {q : ℕ} (a : Fin n → Fin q) : Exp n :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

theorem digit_apply {q : ℕ} (a : Fin n → Fin q) (j : Fin n) :
    digit a j = (a j).val := rfl

variable [CharP K 2]

theorem zero_in_box {f : Series K n} {b : Fin n → ℕ}
    (h : ¬ Hit f (fun j => 2 * b j)) {y : Series K n} (hy : y ∈ jacobian f)
    (d : Exp n) (hd : ∀ j, d j < 2 * b j) : coeff d y = 0 := by
  have h' : ¬ Hit (f * (1 : Series K n) ^ 2) (fun j => 2 * b j) := by
    simpa only [one_pow, mul_one] using h
  simpa only [one_pow, mul_one] using derivative_cut h' hy d hd

theorem full_box {f : Series K n} [Module.Finite K (MilnorAlgebra f)] {q : ℕ}
    (h : ¬ Hit f (fun _ => 2 * q)) :
    (2 * q) ^ n ≤ Module.finrank K (MilnorAlgebra f) := by
  have hc : Fintype.card (Fin n → Fin (2 * q)) ≤ Module.finrank K (MilnorAlgebra f) := by
    apply count_zero digit
    · intro a a' he
      funext j
      exact Fin.ext (DFunLike.congr_fun he j)
    · intro y hy a
      exact zero_in_box (b := fun _ => q) h hy _ (fun j => (a j).isLt)
  simpa only [Fintype.card_fun, Fintype.card_fin] using hc

-- The first two binary digits are used in the initial box of side four.
def narrow (q : ℕ) (i j : Fin n) : ℕ := if i = j then q - 2 else q

noncomputable def corner (a : Option (Fin n) × (Fin n → Fin 2)) : Exp n :=
  Finsupp.equivFunOnFinite.symm (fun j => (a.2 j).val + if a.1 = some j then 2 else 0)

theorem corner_apply (a : Option (Fin n) × (Fin n → Fin 2)) (j : Fin n) :
    corner a j = (a.2 j).val + if a.1 = some j then 2 else 0 := rfl

theorem corner_injective : Function.Injective (corner (n := n)) := by
  intro a a' he
  have hc (j : Fin n) : (a.2 j).val = (a'.2 j).val ∧ (a.1 = some j ↔ a'.1 = some j) := by
    have hj := DFunLike.congr_fun he j
    rw [corner_apply, corner_apply] at hj
    constructor
    · split_ifs at hj <;> omega
    · constructor
      · intro h
        by_contra h'
        rw [if_pos h, if_neg h'] at hj
        omega
      · intro h'
        by_contra h
        rw [if_pos h', if_neg h] at hj
        omega
  apply Prod.ext
  · cases ha : a.1 with
    | none =>
      cases ha' : a'.1 with
      | none => rfl
      | some j => exact (by simpa only [ha, reduceCtorEq] using (hc j).2.mpr ha' : False).elim
    | some j => exact ((hc j).2.mp ha).symm
  · exact funext (fun j => Fin.ext (hc j).1)

theorem initial_hit {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (hn : 2 ≤ n) (hμ : Module.finrank K (MilnorAlgebra f) < 3 * 2 ^ n) :
    ∃ i : Fin n, Hit f (narrow 4 i) := by
  by_contra h
  have hc : Fintype.card (Option (Fin n) × (Fin n → Fin 2)) ≤
      Module.finrank K (MilnorAlgebra f) := by
    apply count_zero corner corner_injective
    intro y hy a
    have hex : ∃ i : Fin n, a.1 ≠ some i := by
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, hn⟩
      by_cases he : a.1 = some i
      · refine ⟨j, fun hj => ?_⟩
        have hij : i = j := Option.some.inj (he.symm.trans hj)
        exact Nat.zero_ne_one (congrArg Fin.val hij)
      · exact ⟨i, he⟩
    obtain ⟨i, hi⟩ := hex
    let b := fun j => if i = j then 1 else 2
    have he : narrow 4 i = (fun j => 2 * b j) := by
      funext j
      dsimp [narrow, b]
      split <;> rfl
    have hz : ¬ Hit f (narrow 4 i) := fun hh => h ⟨i, hh⟩
    rw [he] at hz
    apply zero_in_box hz hy
    intro j
    rw [corner_apply]
    dsimp only [b]
    by_cases hij : i = j
    · subst j
      rw [if_neg hi, if_pos rfl]
      omega
    · rw [if_neg hij]
      split <;> omega
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    Fintype.card_fin] at hc
  exact (not_le_of_gt hμ) ((Nat.mul_le_mul_right _ (show 3 ≤ n + 1 by omega)).trans hc)

end OMA.CharTwoBound

open OMA.S_arxiv_2606_04014
open MvPowerSeries

namespace OMA.CharTwoBound

variable {K : Type} [Field K] {n r : ℕ}

theorem choose_minimum {α : Type} {P : α → Prop} (w : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  classical
  have he : ∃ m : ℕ, ∃ x, P x ∧ w x = m := by
    obtain ⟨x, hx⟩ := h
    exact ⟨w x, x, hx, rfl⟩
  obtain ⟨x, hx, hw⟩ := Nat.find_spec he
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hw]
  exact Nat.find_min' he ⟨y, hy, rfl⟩

-- The monomials in these blocks have binary digits prescribed in every
-- variable, with an additional even shift in the distinguished variable.
abbrev Block (n r : ℕ) := Fin r × (Fin n → Fin 2)

noncomputable def shift (i : Fin n) (a : Block n r) : Exp n :=
  Finsupp.equivFunOnFinite.symm
    (fun j => (a.2 j).val + if i = j then 2 * a.1.val else 0)

theorem shift_apply (i : Fin n) (a : Block n r) (j : Fin n) :
    shift i a j = (a.2 j).val + if i = j then 2 * a.1.val else 0 := rfl

theorem shift_inside {i : Fin n} {b : Fin n → ℕ} {d : Exp n}
    (hd : ∀ j, d j < b j) (hr : d i + r ≤ b i) (a : Block n r) :
    ∀ j, (shift i a + (d + d)) j < 2 * b j := by
  intro j
  rw [Finsupp.add_apply, Finsupp.add_apply, shift_apply]
  have hj := hd j
  split
  · subst j
    omega
  · omega

theorem shift_unique {i : Fin n} {a a' : Block n r} {d x : Exp n}
    (hle : a.1.val ≤ a'.1.val) (hmin : x ≤ d → d i ≤ x i)
    (he : shift i a' + (x + x) = shift i a + (d + d)) : a' = a := by
  have hj (j : Fin n) := DFunLike.congr_fun he j
  simp only [Finsupp.add_apply, shift_apply] at hj
  have hxd : x ≤ d := by
    intro j
    have hj' := hj j
    split_ifs at hj' <;> omega
  have hi := hmin hxd
  apply Prod.ext
  · apply Fin.ext
    have he' := hj i
    rw [if_pos rfl, if_pos rfl] at he'
    omega
  · funext j
    apply Fin.ext
    have hj' := hj j
    split_ifs at hj' <;> omega

variable [CharP K 2]

theorem shift_orthogonal {i : Fin n} {a a' : Block n r} {d : Exp n}
    {g : Series K n} (hmin : ∀ x : Exp n, x ≤ d → coeff x g ≠ 0 → d i ≤ x i)
    (hle : a.1.val ≤ a'.1.val) (hne : a' ≠ a) (c : K) :
    coeff (shift i a + (d + d)) (monomial (shift i a') c * g ^ 2) = 0 := by
  rw [coeff_monomial_mul]
  split
  next h =>
    suffices hz : coeff (shift i a + (d + d) - shift i a') (g ^ 2) = 0 by
      rw [hz, mul_zero]
    by_contra hne'
    obtain ⟨x, hx, hxg⟩ := square_support hne'
    apply hne
    apply shift_unique hle (fun hxd => hmin x hxd hxg)
    rw [hx, add_tsub_cancel_of_le h]
  next => rfl

-- If f g² vanishes in an even box while g has room for r shifts in
-- the half-sized box, then the Milnor algebra contains r 2^n independent classes.
theorem block_bound {f g : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (i : Fin n) {b : Fin n → ℕ}
    (hz : ¬ Hit (f * g ^ 2) (fun j => 2 * b j))
    (hg : ∃ d : Exp n, (∀ j, d j < b j) ∧ d i + r ≤ b i ∧ coeff d g ≠ 0) :
    r * 2 ^ n ≤ Module.finrank K (MilnorAlgebra f) := by
  classical
  obtain ⟨d, ⟨hd, hr, hne⟩, hmin⟩ := choose_minimum (fun d : Exp n => d i) hg
  have hm (x : Exp n) (hx : x ≤ d) (hxg : coeff x g ≠ 0) : d i ≤ x i :=
    hmin x ⟨fun j => (hx j).trans_lt (hd j), Nat.le_trans (Nat.add_le_add_right (hx i) _) hr, hxg⟩
  have hc : Fintype.card (Block n r) ≤ Module.finrank K (MilnorAlgebra f) := by
    apply count_classes (shift i)
    intro c hmem a₀
    by_contra ha₀
    obtain ⟨a, ha, haMin⟩ := choose_minimum (fun u : Block n r => u.1.val)
      (show ∃ u, c u ≠ 0 from ⟨a₀, ha₀⟩)
    have ht := derivative_cut hz hmem _ (shift_inside hd hr a)
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at ht
    · rw [coeff_add_monomial_mul, square_coeff] at ht
      exact (mul_ne_zero ha (mul_ne_zero hne hne)) ht
    · intro a' _ hne'
      by_cases hzero : c a' = 0
      · rw [hzero, map_zero, zero_mul, map_zero]
      · exact shift_orthogonal hm (haMin a' hzero) hne' _
  simpa only [Block, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hc

end OMA.CharTwoBound

open OMA.S_arxiv_2606_04014
open MvPowerSeries

namespace OMA.CharTwoBound

variable {K : Type} [Field K] {n : ℕ}

theorem nu_lower (f : Series K n) (e : ℕ) :
    (nu 2 f e : ℝ) / (2 : ℝ) ^ e ≤ fPureThreshold 2 f := by
  classical
  have hb : BddAbove (Set.range fun k : ℕ => (nu 2 f k : ℝ) / (2 : ℝ) ^ k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ k)).mpr
    have hu : nu 2 f k ≤ 2 ^ k - 1 := Nat.findGreatest_le _
    exact_mod_cast hu.trans (Nat.sub_le _ _)
  unfold fPureThreshold
  rw [Nat.cast_ofNat]
  exact le_ciSup hb e

theorem nonnegative (f : Series K n) : 0 ≤ fPureThreshold 2 f :=
  le_trans (by positivity) (nu_lower f 0)

theorem power_lower {f : Series K n} {a e : ℕ} (ha : a < 2 ^ e)
    (h : Hit (f ^ a) (fun _ => 2 ^ e)) :
    (a : ℝ) / (2 : ℝ) ^ e ≤ fPureThreshold 2 f := by
  classical
  have hn : a ≤ nu 2 f e := by
    unfold nu
    apply Nat.le_findGreatest (by omega)
    exact h.not_mem
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans (nu_lower f e)

-- A margin of 2u in one coordinate survives the next squaring
-- unless the Milnor number is at least (u+1) times the binary box size.
def margin (q u : ℕ) (i j : Fin n) : ℕ := if i = j then q - 2 * u else q

theorem margin_le (q u : ℕ) (i j : Fin n) : margin q u i j ≤ q := by
  unfold margin
  split <;> omega

theorem power_limit {f : Series K n} (m u : ℕ)
    (h : ∀ e : ℕ, m ≤ e → Hit (f ^ (2 ^ e - 1)) (fun _ => 2 ^ (e + u))) :
    1 / (2 : ℝ) ^ u ≤ fPureThreshold 2 f := by
  by_contra! hlt
  have hpos : 0 < 1 - fPureThreshold 2 f * (2 : ℝ) ^ u :=
    sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hlt)
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt
    (1 / (1 - fPureThreshold 2 f * (2 : ℝ) ^ u)) (by norm_num : (1 : ℝ) < 2)
  let e := l + m
  have he : 1 / (1 - fPureThreshold 2 f * (2 : ℝ) ^ u) < 2 ^ e :=
    hl.trans_le (pow_le_pow_right₀ (by norm_num) (show l ≤ e by omega))
  have hp : 1 ≤ (2 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide)
  have hae : 2 ^ e - 1 < (2 : ℕ) ^ (e + u) :=
    lt_of_lt_of_le (by omega : 2 ^ e - 1 < (2 : ℕ) ^ e)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hb := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (e + u))).mp
    (power_lower hae (h e (by omega)))
  rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_add (2 : ℝ) e u] at hb
  have hf := (div_lt_iff₀ hpos).mp he
  linarith only [hb, hf]

variable [CharP K 2]

theorem propagate {f g : Series K n} [Module.Finite K (MilnorAlgebra f)]
    {i : Fin n} {q u : ℕ}
    (hμ : Module.finrank K (MilnorAlgebra f) < (u + 1) * 2 ^ n)
    (hg : Hit g (margin q u i)) :
    Hit (f * g ^ 2) (margin (2 * q) u i) := by
  by_contra h
  let b := fun j => if i = j then q - u else q
  have he : margin (2 * q) u i = fun j => 2 * b j := by
    funext j
    dsimp only [margin, b]
    split <;> omega
  rw [he] at h
  obtain ⟨d, hd, hdg⟩ := hg
  apply (not_le_of_gt hμ)
  apply block_bound i h
  refine ⟨d, ?_, ?_, hdg⟩
  · intro j
    have hj := hd j
    dsimp only [margin] at hj
    dsimp only [b]
    split_ifs at hj ⊢ <;> omega
  · have hi := hd i
    rw [margin, if_pos rfl] at hi
    simp only [b, if_pos rfl]
    omega

theorem iterate_bound {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (i : Fin n) (m u : ℕ)
    (hμ : Module.finrank K (MilnorAlgebra f) < (u + 1) * 2 ^ n)
    (h₀ : Hit (f ^ (2 ^ m - 1)) (margin (2 ^ (m + u)) u i)) :
    1 / (2 : ℝ) ^ u ≤ fPureThreshold 2 f := by
  apply power_limit m u
  intro e he
  suffices h : Hit (f ^ (2 ^ e - 1)) (margin (2 ^ (e + u)) u i) from
    h.mono (margin_le _ _ _)
  induction e, he using Nat.le_induction with
  | base => exact h₀
  | succ e _ ih =>
    have ht : 2 ^ (e + 1) - 1 = (2 ^ e - 1) * 2 + 1 := by
      have hp : 1 ≤ (2 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    rw [ht, pow_succ' f, pow_mul f, Nat.succ_add, pow_succ' (2 : ℕ) (e + u)]
    exact propagate (f := f) (g := f ^ (2 ^ e - 1)) (q := 2 ^ (e + u)) (u := u) hμ ih

theorem threshold_one {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (hn : 2 ≤ n) (hμ : Module.finrank K (MilnorAlgebra f) < 2 ^ n) :
    1 ≤ fPureThreshold 2 f := by
  let i : Fin n := ⟨0, by omega⟩
  have h₀ : Hit (f ^ (2 ^ 0 - 1)) (margin (2 ^ (0 + 0)) 0 i) := by
    refine ⟨0, ?_, ?_⟩
    · intro j
      simp [margin]
    · simp
  simpa only [pow_zero, div_one] using iterate_bound i 0 0 (by simpa using hμ) h₀

theorem threshold_half {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (hn : 2 ≤ n) (hμ : Module.finrank K (MilnorAlgebra f) < 2 * 2 ^ n) :
    1 / 2 ≤ fPureThreshold 2 f := by
  obtain ⟨i, hi⟩ := initial_hit (f := f) hn
    (hμ.trans_le (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)))
  have h₀ : Hit (f ^ (2 ^ 1 - 1)) (margin (2 ^ (1 + 1)) 1 i) := by
    change Hit (f ^ 1) (narrow 4 i)
    rwa [pow_one]
  simpa only [pow_one] using iterate_bound i 1 1 hμ h₀

theorem threshold_three_eighths {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (hn : 2 ≤ n) (hμ : Module.finrank K (MilnorAlgebra f) < 3 * 2 ^ n) :
    3 / 8 ≤ fPureThreshold 2 f := by
  obtain ⟨i, d, hd, hdg⟩ := initial_hit (f := f) hn hμ
  have hh : Hit (f ^ 3) (fun _ => 2 ^ 3) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']
    by_contra han
    apply not_le_of_gt hμ
    apply block_bound (g := f) (b := fun _ => 4) i han
    refine ⟨d, fun j => (hd j).trans_le ?_, ?_, hdg⟩
    · unfold narrow
      split <;> decide
    · have hi := hd i
      rw [narrow, if_pos rfl] at hi
      omega
  have ht := power_lower (e := 3) (a := 3) (by decide) hh
  norm_num at ht
  exact ht

theorem threshold_single {f : Series K n} [Module.Finite K (MilnorAlgebra f)]
    (e : ℕ) (hμ : Module.finrank K (MilnorAlgebra f) < (2 ^ (e + 1)) ^ n) :
    1 / (2 : ℝ) ^ (e + 1) ≤ fPureThreshold 2 f := by
  have hh : Hit f (fun _ => 2 ^ (e + 1)) := by
    by_contra han
    rw [pow_succ'] at han hμ
    exact (not_le_of_gt hμ) (full_box (q := 2 ^ e) han)
  have ha : 1 < (2 : ℕ) ^ (e + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero e)
  simpa only [Nat.cast_one] using power_lower (f := f) (a := 1) ha (by rwa [pow_one])

end OMA.CharTwoBound

open OMA.S_arxiv_2606_04014

namespace OMA.CharTwoBound

noncomputable def parameter (n μ : ℕ) : ℝ :=
  min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))

noncomputable def target (n μ : ℕ) : ℝ :=
  parameter n μ - ((n : ℝ) - 1 - parameter n μ) / 2

theorem target_cap (n μ : ℕ) : target n μ ≤ 1 - ((n : ℝ) - 1 - 1) / 2 := by
  have ht : parameter n μ ≤ 1 := min_le_left _ _
  unfold target
  linarith only [ht]

-- Use rational lower bounds on the n-th root. All numerical checks can
-- therefore be performed with exact arithmetic.
theorem target_estimate {n μ k : ℕ} {v : ℝ} (x : ℝ) (hn : n ≠ 0) (hk : k ≤ μ)
    (hx : 0 ≤ x) (hpow : x ^ n ≤ (k : ℝ))
    (hnum : (n : ℝ) / (1 + x) - ((n : ℝ) - 1 - (n : ℝ) / (1 + x)) / 2 ≤ v) :
    target n μ ≤ v := by
  have hr : x ≤ Real.rpow (μ : ℝ) (1 / (n : ℝ)) := by
    rw [Real.rpow_eq_pow, one_div]
    calc
      x = (x ^ n) ^ (n : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx hn).symm
      _ ≤ (μ : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) (hpow.trans (Nat.cast_le.mpr hk)) (by positivity)
  have ht : parameter n μ ≤ (n : ℝ) / (1 + x) :=
    (min_le_right _ _).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (add_le_add_right hr _))
  unfold target
  linarith only [ht, hnum]

variable {K : Type} [Field K] [CharP K 2]

theorem plane (f : Series K 2) [Module.Finite K (MilnorAlgebra f)] :
    target 2 (Module.finrank K (MilnorAlgebra f)) ≤ fPureThreshold 2 f := by
  let μ := Module.finrank K (MilnorAlgebra f)
  by_cases h₄ : μ < 4
  · apply le_trans _ (threshold_one (f := f) (by decide) h₄)
    exact (target_cap 2 μ).trans (by norm_num)
  have h₄' := Nat.le_of_not_gt h₄
  by_cases h₈ : μ < 8
  · apply le_trans _ (threshold_half (f := f) (by decide) h₈)
    exact target_estimate 2 (by decide) h₄' (by norm_num) (by norm_num) (by norm_num)
  have h₈' := Nat.le_of_not_gt h₈
  by_cases h₁₂ : μ < 12
  · apply le_trans _ (threshold_three_eighths (f := f) (by decide) h₁₂)
    exact target_estimate (5 / 2) (by decide) h₈' (by norm_num) (by norm_num) (by norm_num)
  have h₁₂' := Nat.le_of_not_gt h₁₂
  by_cases h₁₆ : μ < 16
  · apply le_trans _ (threshold_single (f := f) 1 h₁₆)
    exact target_estimate 3 (by decide) h₁₂' (by norm_num) (by norm_num) (by norm_num)
  have h₁₆' := Nat.le_of_not_gt h₁₆
  by_cases h₆₄ : μ < 64
  · apply le_trans _ (threshold_single (f := f) 2 h₆₄)
    exact target_estimate 4 (by decide) h₁₆' (by norm_num) (by norm_num) (by norm_num)
  apply le_trans _ (nonnegative f)
  exact target_estimate 8 (by decide) (Nat.le_of_not_gt h₆₄)
    (by norm_num) (by norm_num) (by norm_num)

theorem space (f : Series K 3) [Module.Finite K (MilnorAlgebra f)] :
    target 3 (Module.finrank K (MilnorAlgebra f)) ≤ fPureThreshold 2 f := by
  let μ := Module.finrank K (MilnorAlgebra f)
  by_cases h₁₆ : μ < 16
  · apply le_trans _ (threshold_half (f := f) (by decide) h₁₆)
    exact (target_cap 3 μ).trans (by norm_num)
  have h₁₆' := Nat.le_of_not_gt h₁₆
  by_cases h₂₄ : μ < 24
  · apply le_trans _ (threshold_three_eighths (f := f) (by decide) h₂₄)
    exact target_estimate (5 / 2) (by decide) h₁₆' (by norm_num) (by norm_num) (by norm_num)
  have h₂₄' := Nat.le_of_not_gt h₂₄
  by_cases h₆₄ : μ < 64
  · apply le_trans _ (threshold_single (f := f) 1 h₆₄)
    exact target_estimate (11 / 4) (by decide) h₂₄' (by norm_num) (by norm_num) (by norm_num)
  apply le_trans _ (nonnegative f)
  exact target_estimate 4 (by decide) (Nat.le_of_not_gt h₆₄)
    (by norm_num) (by norm_num) (by norm_num)

end OMA.CharTwoBound

open OMA.CharTwoBound

theorem OMA.solution : OMA.R_arxiv_2606_04014_R2.H1 := by
  intro p he hp
  have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
  subst p
  intro K _ _ _ n hn f _ hfin
  change target n (Module.finrank K (MilnorAlgebra f)) ≤ fPureThreshold 2 f
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hlarge
  · exact plane f
  · exact space f
  · apply le_trans _ (nonnegative f)
    apply (target_cap _ _).trans
    have hr : (4 : ℝ) ≤ n := by exact_mod_cast hlarge
    linarith only [hr]
