import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1
import Mathlib

/-!
水平六的二进对应与 Faber 级数计算部分改编自 AxiomProver 的
AxiomMath/NewmanParity (bf2d976)，Prescribing the parity of partition numbers。
先在特征二中构造互素二次因子的乘积，再比较两个对数导数。
-/

theorem PowerSeries.expand_frob_quad (p : ℕ) (hp : p ≠ 0) {R : Type*} [CommRing R] [ExpChar R p] {f : PowerSeries R} :
    PowerSeries.map (frobenius R p) (PowerSeries.expand p hp f) = f ^ p :=
  MvPowerSeries.map_frobenius_expand p hp

section P0
open scoped LaurentSeries
open PowerSeries
namespace NewmanParity
noncomputable def etaProduct (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.pentagonalSeries R
theorem coeff_etaProduct_eventually_eq (R : Type*) [CommRing R] (n : ℕ) :
    ∀ᶠ s in Filter.atTop, (∏ k ∈ s, (1 - (X : PowerSeries R) ^ (k + 1))).coeff n =
      (etaProduct R).coeff n :=
  PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R n
@[simp] theorem constantCoeff_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).constantCoeff = 1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal R (0 : ℤ)
  rw [show pentagonal 0 = 0 by rw [pentagonal_def]; decide] at h
  simpa [etaProduct] using h
theorem constantCoeff_expand (R : Type*) [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (f : PowerSeries R) : (f.expand d hd).constantCoeff = f.constantCoeff := by
  simp only [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand,
    dvd_zero, ite_true, Nat.zero_div]
noncomputable def etaRatio (R : Type*) [CommRing R] : PowerSeries R :=
  etaProduct R * ((etaProduct R).expand 3 (by decide)).invOfUnit 1
noncomputable def etaRatioInv (R : Type*) [CommRing R] : PowerSeries R :=
  (etaProduct R).expand 3 (by decide) * (etaProduct R).invOfUnit 1
@[simp] theorem constantCoeff_etaRatio (R : Type*) [CommRing R] :
    (etaRatio R).constantCoeff = 1 := by
  simp [etaRatio, PowerSeries.constantCoeff_invOfUnit]
@[simp] theorem etaRatio_mul_etaRatioInv (R : Type*) [CommRing R] :
    etaRatio R * etaRatioInv R = 1 := by
  let a := etaProduct R
  let b := a.expand 3 (by decide)
  change (a * b.invOfUnit 1) * (b * a.invOfUnit 1) = 1
  calc
    _ = (a * a.invOfUnit 1) * (b.invOfUnit 1 * b) := by ac_rfl
    _ = 1 := by
      rw [PowerSeries.invOfUnit_mul b 1 (by simp [b, a]),
        PowerSeries.mul_invOfUnit a 1 (by simp [a]), one_mul]
noncomputable def levelThreeT (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 * ((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R)
noncomputable def levelSixU (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 *
    ((etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 : PowerSeries R) : LaurentSeries R)
noncomputable def levelThreeT2 (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-2) 1 *
    (((etaRatio R).expand 2 (by decide) ^ 12 : PowerSeries R) : LaurentSeries R)
noncomputable def levelSixUInv (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single 1 1 *
    ((etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4 : PowerSeries R) :
      LaurentSeries R)
noncomputable def levelSixJ (R : Type*) [CommRing R] : LaurentSeries R :=
  levelSixU R + 4 + 81 * levelSixUInv R
theorem levelSixU_mul_levelSixUInv (R : Type*) [CommRing R] :
    levelSixU R * levelSixUInv R = 1 := by
  let A := etaRatio R
  let B := etaRatioInv R
  let e := PowerSeries.expand (R := R) 2 (by decide)
  have hAB : A * B = 1 := etaRatio_mul_etaRatioInv R
  have heAB : e A * e B = 1 := by rw [← map_mul, hAB, map_one]
  have hp : (A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hAB, heAB, one_pow, one_mul]
  unfold levelSixU levelSixUInv
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single, ← PowerSeries.coe_mul]
  change HahnSeries.single (-1 + 1 : ℤ) (1 * 1 : R) *
    (((A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) : PowerSeries R) : LaurentSeries R) = 1
  simp [hp, HahnSeries.single_zero_one]
section CoefficientMaps
variable {R S : Type*} [CommRing R] [CommRing S]
@[simp] theorem map_etaProduct (f : R →+* S) :
    PowerSeries.map f (etaProduct R) = etaProduct S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [etaProduct, -Int.coe_negOnePow]
  · rw [etaProduct, etaProduct, PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]
theorem map_invOfUnit_one (f : R →+* S) (g : PowerSeries R)
    (h : g.constantCoeff = 1) :
    PowerSeries.map f (g.invOfUnit 1) = (PowerSeries.map f g).invOfUnit 1 := by
  let F := PowerSeries.map f
  let a := F (g.invOfUnit 1)
  let b := F g
  let c := b.invOfUnit 1
  have hab : a * b = 1 := by
    change F (g.invOfUnit 1) * F g = 1
    rw [← map_mul, PowerSeries.invOfUnit_mul g 1 (by simpa using h), map_one]
  have hb : b.constantCoeff = 1 := by
    simp only [b, F, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff g, h, map_one]
  have hbc : b * c = 1 := PowerSeries.mul_invOfUnit b 1 (by simpa using hb)
  change a = c
  calc
    a = a * (b * c) := by rw [hbc, mul_one]
    _ = c := by rw [← mul_assoc, hab, one_mul]
@[simp] theorem map_etaRatio (f : R →+* S) :
    PowerSeries.map f (etaRatio R) = etaRatio S := by
  unfold etaRatio
  rw [map_mul, map_etaProduct, map_invOfUnit_one f _ (by simp),
    PowerSeries.map_expand, map_etaProduct]
@[simp] theorem map_etaRatioInv (f : R →+* S) :
    PowerSeries.map f (etaRatioInv R) = etaRatioInv S := by
  unfold etaRatioInv
  rw [map_mul, map_invOfUnit_one f _ (constantCoeff_etaProduct R),
    PowerSeries.map_expand, map_etaProduct]
noncomputable def mapLaurent (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun g := g.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
@[simp] theorem coeff_mapLaurent (f : R →+* S) (g : LaurentSeries R) (n : ℤ) :
    (mapLaurent f g).coeff n = f (g.coeff n) := by
  rw [mapLaurent]
  exact HahnSeries.map_coeff g f n
@[simp] theorem mapLaurent_coe (f : R →+* S) (g : PowerSeries R) :
    mapLaurent f (g : LaurentSeries R) = (PowerSeries.map f g : LaurentSeries S) := by
  ext n
  simp [PowerSeries.coeff_coe, PowerSeries.coeff_map, apply_ite f]
@[simp] theorem mapLaurent_single (f : R →+* S) (n : ℤ) (r : R) :
    mapLaurent f (HahnSeries.single n r) = HahnSeries.single n (f r) :=
  HahnSeries.map_single f.toZeroHom
@[simp] theorem map_levelThreeT (f : R →+* S) :
    mapLaurent f (levelThreeT R) = levelThreeT S := by
  simp [levelThreeT]
@[simp] theorem map_levelSixU (f : R →+* S) :
    mapLaurent f (levelSixU R) = levelSixU S := by
  simp [levelSixU, PowerSeries.map_expand]
@[simp] theorem map_levelSixUInv (f : R →+* S) :
    mapLaurent f (levelSixUInv R) = levelSixUInv S := by
  simp [levelSixUInv, PowerSeries.map_expand]
@[simp] theorem map_levelSixJ (f : R →+* S) :
    mapLaurent f (levelSixJ R) = levelSixJ S := by
  simp only [levelSixJ, map_add, map_mul, map_ofNat, map_levelSixU, map_levelSixUInv]
end CoefficientMaps
theorem pow_two_eq_expand (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
  rw [← PowerSeries.expand_frob_quad 2 (by decide), hf]
  exact congrFun PowerSeries.map_id _
theorem levelSixU_zmod_two_eq_levelThreeT : levelSixU (ZMod 2) = levelThreeT (ZMod 2) := by
  unfold levelSixU levelThreeT
  rw [← pow_two_eq_expand, ← pow_mul, ← pow_add]
@[simp] theorem coeff_neg_one_levelThreeT (R : Type*) [CommRing R] :
    (levelThreeT R).coeff (-1) = 1 := by
  rw [levelThreeT, HahnSeries.coeff_single_mul, one_mul]
  change (((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R).coeff (↑(0 : ℕ) : ℤ)) = 1
  rw [LaurentSeries.coeff_coe_powerSeries]
  simp
theorem coeff_levelThreeT_of_lt {R : Type*} [CommRing R] {n : ℤ} (hn : n < -1) :
    (levelThreeT R).coeff n = 0 := by
  rw [levelThreeT, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  exact if_pos (show n - (-1) < 0 by omega)
theorem order_levelThreeT (R : Type*) [CommRing R] [Nontrivial R] :
    (levelThreeT R).order = -1 := by
  have hc : (levelThreeT R).coeff (-1) ≠ 0 := by simp
  have h0 : levelThreeT R ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
  apply le_of_not_gt
  intro h
  apply HahnSeries.leadingCoeff_ne_zero.mpr h0
  rw [HahnSeries.leadingCoeff_eq]
  exact coeff_levelThreeT_of_lt h
noncomputable def eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.single 1 1 * LaurentSeries.derivative R f
@[simp] theorem coeff_eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) (n : ℤ) :
    (eulerTheta R f).coeff n = (n : R) * f.coeff n := by
  rw [eulerTheta, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, sub_add_cancel, Ring.choose_one_right]
  simp [zsmul_eq_mul]
theorem coeff_square_of_not_two_dvd {f : PowerSeries (ZMod 2)} {n : ℕ}
    (h : ¬2 ∣ n) : (f ^ 2).coeff n = 0 := by
  rw [pow_two_eq_expand, PowerSeries.coeff_expand, if_neg h]
theorem eulerTheta_single_one_mul_square (f : PowerSeries (ZMod 2)) {k : ℤ} (hk : Odd k) :
    eulerTheta (ZMod 2) (HahnSeries.single k 1 * ((f ^ 2 : PowerSeries _) : LaurentSeries _)) =
      HahnSeries.single k 1 * ((f ^ 2 : PowerSeries _) : LaurentSeries _) := by
  ext n
  rw [coeff_eulerTheta, HahnSeries.coeff_single_mul]
  by_cases hne : (n : ZMod 2) = 1
  · rw [hne, one_mul]
  · have hn : Even n := by
      apply ZMod.intCast_eq_zero_iff_even.mp
      by_contra hn
      exact hne ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hn)
    have hnk : Odd (n - k) := hn.sub_odd hk
    rw [one_mul, PowerSeries.coeff_coe]
    split_ifs with hlt
    · simp
    · have h2 : ¬2 ∣ (n - k).natAbs := by
        intro hd
        apply (Int.not_even_iff_odd.mpr hnk)
        exact Int.natAbs_even.mp (even_iff_two_dvd.mpr hd)
      rw [coeff_square_of_not_two_dvd h2, mul_zero]
theorem eulerTheta_levelThreeT_zmod_two :
    eulerTheta (ZMod 2) (levelThreeT (ZMod 2)) = levelThreeT (ZMod 2) := by
  unfold levelThreeT
  rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul]
  exact eulerTheta_single_one_mul_square _ (by decide)
theorem levelSixJ_zmod_two :
    levelSixJ (ZMod 2) = levelThreeT (ZMod 2) + levelSixUInv (ZMod 2) := by
  let C : ZMod 2 →+* LaurentSeries (ZMod 2) := HahnSeries.C
  have h4 : (4 : LaurentSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 2) = 0 by decide, map_zero]
  have h81 : (81 : LaurentSeries (ZMod 2)) = 1 := by
    rw [← map_ofNat C 81, show (81 : ZMod 2) = 1 by decide, map_one]
  simp [levelSixJ, levelSixU_zmod_two_eq_levelThreeT, h4, h81]
theorem levelSixJ_zmod_two_eq_levelThreeT_add_inv :
    levelSixJ (ZMod 2) = levelThreeT (ZMod 2) + (levelThreeT (ZMod 2))⁻¹ := by
  have h := levelSixU_mul_levelSixUInv (ZMod 2)
  rw [levelSixU_zmod_two_eq_levelThreeT] at h
  have hi : levelSixUInv (ZMod 2) = (levelThreeT (ZMod 2))⁻¹ := by
    exact eq_inv_of_mul_eq_one_right h
  rw [levelSixJ_zmod_two, hi]
theorem eulerTheta_levelSixUInv_zmod_two :
    eulerTheta (ZMod 2) (levelSixUInv (ZMod 2)) = levelSixUInv (ZMod 2) := by
  unfold levelSixUInv
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, ← mul_pow]
  exact eulerTheta_single_one_mul_square _ (by decide)
theorem eulerTheta_levelSixJ_zmod_two :
    eulerTheta (ZMod 2) (levelSixJ (ZMod 2)) = levelSixJ (ZMod 2) := by
  ext n
  have ht := congrArg (fun f : LaurentSeries (ZMod 2) => f.coeff n)
    eulerTheta_levelThreeT_zmod_two
  have hi := congrArg (fun f : LaurentSeries (ZMod 2) => f.coeff n)
    eulerTheta_levelSixUInv_zmod_two
  simp only [coeff_eulerTheta] at ht hi
  simp [levelSixJ_zmod_two, coeff_eulerTheta, mul_add, ht, hi]
end NewmanParity
end P0

section P1
namespace NewmanParity
open Nat
@[simp] theorem partitionNumber_zero : partitionNumber 0 = 1 := Fintype.card_unique
@[simp] theorem partitionNumber_one : partitionNumber 1 = 1 := Fintype.card_unique
def Admissible (m : ℕ) : Prop := 0 < m ∧ m.Coprime 6
theorem admissible_iff {m : ℕ} : Admissible m ↔ 0 < m ∧ m.Coprime 6 := Iff.rfl
instance (m : ℕ) : Decidable (Admissible m) :=
  inferInstanceAs (Decidable (0 < m ∧ m.Coprime 6))
theorem Admissible.coprime {m : ℕ} (hm : Admissible m) : m.Coprime 6 := hm.2
def EligibleDiscriminant (D : ℕ) : Prop := 0 < D ∧ Squarefree D ∧ D ≡ 23 [MOD 24]
def progressionIndex (D m : ℕ) : ℕ := (D * m ^ 2 + 1) / 24
def ParityMultipliers (D residue : ℕ) : Set ℕ :=
  {m | Admissible m ∧ Nat.partitionNumber (progressionIndex D m) % 2 = residue}
@[simp] theorem mem_parityMultipliers {D residue m : ℕ} :
    m ∈ ParityMultipliers D residue ↔
      Admissible m ∧ Nat.partitionNumber (progressionIndex D m) % 2 = residue := Iff.rfl
end NewmanParity
end P1

section P2
open scoped BigOperators
namespace NewmanParity
def lambert (D : ℕ) (c : ℕ → ZMod 2) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ ∑ m ∈ n.divisors, if (n / m).Coprime D then c m else 0
@[simp] theorem coeff_lambert (D : ℕ) (c : ℕ → ZMod 2) (n : ℕ) :
    (lambert D c).coeff n = ∑ m ∈ n.divisors, if (n / m).Coprime D then c m else 0 := by
  simp [lambert]
@[simp] theorem coeff_zero_lambert (D : ℕ) (c : ℕ → ZMod 2) :
    (lambert D c).coeff 0 = 0 := by simp
def positiveSupport (c : ℕ → ZMod 2) : Set ℕ := {n | 0 < n ∧ c n ≠ 0}
@[simp] theorem mem_positiveSupport {c : ℕ → ZMod 2} {n : ℕ} :
    n ∈ positiveSupport c ↔ 0 < n ∧ c n ≠ 0 := Iff.rfl
def seriesSupport (f : PowerSeries (ZMod 2)) : Set ℕ := {n | f.coeff n ≠ 0}
@[simp] theorem mem_seriesSupport {f : PowerSeries (ZMod 2)} {n : ℕ} :
    n ∈ seriesSupport f ↔ f.coeff n ≠ 0 := Iff.rfl
noncomputable def dilate (d : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  if hd : d = 0 then 0 else f.expand d hd
@[simp] theorem dilate_one (f : PowerSeries (ZMod 2)) : dilate 1 f = f := by
  simp [dilate]
theorem coeff_dilate {d n : ℕ} (hd : d ≠ 0) (f : PowerSeries (ZMod 2)) :
    (dilate d f).coeff n = if d ∣ n then f.coeff (n / d) else 0 := by
  simp [dilate, hd, PowerSeries.coeff_expand]
theorem dilate_eq_expand {d : ℕ} (hd : d ≠ 0) (f : PowerSeries (ZMod 2)) :
    dilate d f = f.expand d hd := by
  simp [dilate, hd]
noncomputable def divisorTail (D : ℕ) (e : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  ∑ d ∈ D.divisors.erase 1, dilate d e
end NewmanParity
end P2

section P3
open scoped BigOperators
namespace NewmanParity
def admissibilityIndicator (m : ℕ) : ZMod 2 := if Admissible m then 1 else 0
noncomputable def oddIndicator (D m : ℕ) : ZMod 2 :=
  if Admissible m then (Nat.partitionNumber (progressionIndex D m) : ZMod 2) else 0
noncomputable def evenIndicator (D : ℕ) : ℕ → ZMod 2 := admissibilityIndicator + oddIndicator D
noncomputable def oddLambertSeries (D : ℕ) : PowerSeries (ZMod 2) :=
  lambert D (oddIndicator D)
def admissibilitySeries : PowerSeries (ZMod 2) := lambert 1 admissibilityIndicator
theorem coeff_admissibilitySeries_eq_card (n : ℕ) :
    admissibilitySeries.coeff n = ((n.divisors.filter (fun m ↦ m.Coprime 6)).card : ZMod 2) := by
  rw [admissibilitySeries, coeff_lambert, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  have npos := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2
  have mpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 npos
  have ha : Admissible m ↔ m.Coprime 6 := ⟨Admissible.coprime, fun h => by
    simpa only [admissible_iff] using And.intro mpos h⟩
  simp [admissibilityIndicator, ha]
noncomputable def evenLambertSeries (D : ℕ) : PowerSeries (ZMod 2) :=
  lambert D (evenIndicator D)
end NewmanParity
end P3

section P4
open scoped Nat BigOperators
namespace NewmanParity
def oddSquareTheta : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ if Odd n ∧ IsSquare n then 1 else 0
@[simp] theorem coeff_oddSquareTheta (n : ℕ) :
    oddSquareTheta.coeff n = if Odd n ∧ IsSquare n then 1 else 0 := by
  simp [oddSquareTheta]
def sixFree (n : ℕ) : ℕ := ordCompl[3] (ordCompl[2] n)
theorem sixFree_pos {n : ℕ} (h : n ≠ 0) : 0 < sixFree n :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 h).ne'
theorem coprime_six_iff {n : ℕ} : n.Coprime 6 ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := n),
    Nat.coprime_comm (n := n), Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]
theorem divisors_filter_coprime_six (n : ℕ) :
    n.divisors.filter (fun m ↦ m.Coprime 6) = (sixFree n).divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sixFree]
  have h2 := (Nat.ordCompl_pos 2 hn).ne'
  have h6 := (sixFree_pos hn).ne'
  have h3d := Nat.ordCompl_dvd (ordCompl[2] n) 3
  have h6d := h3d.trans (Nat.ordCompl_dvd n 2)
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, coprime_six_iff]
  constructor
  · rintro ⟨⟨hm, _⟩, hm2, hm3⟩
    exact ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd hm hm2) hm3, h6⟩
  · rintro ⟨hm, _⟩
    refine ⟨⟨hm.trans h6d, hn⟩, ?_, ?_⟩
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_two hn (h.trans (hm.trans h3d))
    · exact fun h ↦ Nat.not_dvd_ordCompl Nat.prime_three h2 (h.trans hm)
theorem sixFree_mul_two (n : ℕ) : sixFree (2 * n) = sixFree n := by
  unfold sixFree
  have he : ordCompl[2] (2 * n) = ordCompl[2] n := by
    simpa only [pow_one] using Nat.ordCompl_self_pow_mul n 1 Nat.prime_two
  rw [he]
theorem sixFree_of_odd {n : ℕ} (hn : Odd n) : sixFree n = ordCompl[3] n := by
  have h2 : ¬2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
  unfold sixFree
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr h2)]
theorem square_iff_fac {n : ℕ} : IsSquare n ↔ ∀ p : ℕ, p.Prime → Even (n.factorization p) := by
  constructor
  · rintro ⟨a,rfl⟩ p _
    by_cases ha : a = 0
    · simp [ha]
    rw [Nat.factorization_mul ha ha,Finsupp.add_apply]
    exact ⟨_,rfl⟩
  · intro h
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.prod_primeFactors_pow_factorization hn
    rw [hp]
    apply Finset.isSquare_prod
    intro p hh
    obtain ⟨b,hb⟩ := h p (Nat.prime_of_mem_primeFactors hh)
    exact ⟨p^b,by rw [hb,pow_add]⟩
theorem cast_card_divisors_ne_zero_iff_isSquare {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ZMod 2) ≠ 0 ↔ IsSquare n := by
  rw [Nat.card_divisors hn, Nat.cast_prod, Finset.prod_ne_zero_iff,
    square_iff_fac]
  simp only [ZMod.natCast_ne_zero_iff_odd, Nat.odd_add_one]
  constructor
  · intro h p hp
    by_cases hm : p ∈ n.primeFactors
    · exact (Nat.not_odd_iff_even).mp (h p hm)
    · have hd : ¬p ∣ n := fun hd ↦ hm (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · intro h p hp
    exact (Nat.not_odd_iff_even).mpr (h p (Nat.prime_of_mem_primeFactors hp))
theorem cast_card_divisors_eq_ite {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ZMod 2) = if IsSquare n then 1 else 0 := by
  have h := cast_card_divisors_ne_zero_iff_isSquare hn
  by_cases hs : IsSquare n
  · simpa [hs] using (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (h.mpr hs)
  · simpa [hs] using not_not.mp (mt h.mp hs)
theorem isSquare_iff_even_factorization_and_ordCompl {n p : ℕ} (hp : p.Prime) :
    IsSquare n ↔ Even (n.factorization p) ∧ IsSquare (ordCompl[p] n) := by
  constructor
  · intro hs
    refine ⟨(square_iff_fac.mp hs) p hp, ?_⟩
    obtain ⟨m, hm⟩ := hs
    refine ⟨ordCompl[p] m, ?_⟩
    rw [hm, Nat.ordCompl_mul]
  · rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    refine ⟨p ^ i * k, ?_⟩
    calc
      n = p ^ n.factorization p * ordCompl[p] n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      _ = (p ^ i * k) * (p ^ i * k) := by rw [hk, hi, Nat.pow_add]; ac_rfl
theorem coeff_theta_add_dilate_three_of_odd {n : ℕ} (hn : Odd n) :
    (oddSquareTheta + dilate 3 oddSquareTheta).coeff n =
      if IsSquare (ordCompl[3] n) then 1 else 0 := by
  have hp := Nat.prime_three
  rw [map_add, coeff_oddSquareTheta, coeff_dilate (d := 3) (by decide)]
  have he := isSquare_iff_even_factorization_and_ordCompl (n := n) hp
  by_cases h3 : 3 ∣ n
  · have hnd : Odd (n / 3) := (Nat.odd_mul.mp ((Nat.div_mul_cancel h3).symm ▸ hn)).1
    have hv : (n / 3).factorization 3 = n.factorization 3 - 1 := by
      rw [Nat.factorization_div h3, Finsupp.tsub_apply, hp.factorization_self]
    have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
    have hj := (hp.dvd_iff_one_le_factorization hn0).mp h3
    have htog : Even (n.factorization 3 - 1) ↔ ¬ Even (n.factorization 3) := by
      have hadd : n.factorization 3 - 1 + 1 = n.factorization 3 := by omega
      rw [← not_iff_not, not_not, ← Nat.even_add_one, hadd]
    have he' := isSquare_iff_even_factorization_and_ordCompl (n := n / 3) hp
    rw [Nat.ordCompl_div_of_dvd hp h3, hv, htog] at he'
    by_cases hw : IsSquare (ordCompl[3] n) <;> by_cases hj' : Even (n.factorization 3) <;>
      simp [h3, hn, hnd, he, he', hw, hj']
  · have hz := Nat.factorization_eq_zero_of_not_dvd h3
    have heq : IsSquare n ↔ IsSquare (ordCompl[3] n) :=
      he.trans (and_iff_right (hz ▸ (by decide : Even (0 : ℕ))))
    simp only [h3, ite_false, add_zero, hn, true_and, heq]
theorem coeff_theta_add_dilate_three_of_even {n : ℕ} (hn : Even n) :
    (oddSquareTheta + dilate 3 oddSquareTheta).coeff n = 0 := by
  have hno : ¬Odd n := Nat.not_odd_iff_even.mpr hn
  rw [map_add, coeff_oddSquareTheta, coeff_dilate (d := 3) (by decide)]
  by_cases h3 : 3 ∣ n
  · have hnd : ¬Odd (n / 3) := fun hd ↦ hno <| by
      simpa [Nat.div_mul_cancel h3] using hd.mul (by decide : Odd (3 : ℕ))
    simp [hno, h3, hnd]
  · simp [hno, h3]
theorem pow_two_eq_dilate (f : PowerSeries (ZMod 2)) : f ^ 2 = dilate 2 f := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
  rw [dilate_eq_expand (by decide), ← PowerSeries.expand_frob_quad 2 (by decide), hf]
  exact congrFun PowerSeries.map_id _
theorem artin_schreier_of_coeff (e : PowerSeries (ZMod 2))
    (hc : ∀ n, e.coeff n = ((sixFree n).divisors.card : ZMod 2)) :
    e ^ 2 + e = oddSquareTheta + dilate 3 oddSquareTheta := by
  ext n
  rw [pow_two_eq_dilate, map_add, coeff_dilate (d := 2) (by decide)]
  rcases Nat.even_or_odd n with he | ho
  · have h2 := even_iff_two_dvd.mp he
    rw [coeff_theta_add_dilate_three_of_even he, if_pos h2, hc, hc]
    obtain ⟨k, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), sixFree_mul_two,
      CharTwo.add_self_eq_zero]
  · have h2 : ¬2 ∣ n := fun h ↦ Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)
    have hn : n ≠ 0 := fun h ↦ by simp [h] at ho
    rw [coeff_theta_add_dilate_three_of_odd ho, if_neg h2, zero_add, hc,
      sixFree_of_odd ho, cast_card_divisors_eq_ite (Nat.ordCompl_pos 3 hn).ne']
theorem eq_of_pow_two_add_eq_of_coeff_zero {f g : PowerSeries (ZMod 2)}
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) (h : f ^ 2 + f = g ^ 2 + g) : f = g := by
  have hpow : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
    simp only [pow_two_eq_dilate, dilate_eq_expand (d := 2) (by decide), map_add]
  have hm : (f + g) * (f + g + 1) = 0 := calc
    _ = (f + g) ^ 2 + (f + g) := by rw [mul_add, pow_two, mul_one]
    _ = (f ^ 2 + f) + (g ^ 2 + g) := by rw [hpow]; ac_rfl
    _ = 0 := by
      rw [h]
      ext n
      simp only [map_add, map_zero, CharTwo.add_self_eq_zero]
  rcases mul_eq_zero.mp hm with h0 | h1
  · ext n
    apply CharTwo.add_eq_zero.mp
    simpa only [map_add, map_zero] using congrArg (PowerSeries.coeff n) h0
  · have h01 := congrArg (PowerSeries.coeff 0) h1
    simp [map_add, hf, hg] at h01
theorem admissibilitySeries_artin_schreier :
    admissibilitySeries ^ 2 + admissibilitySeries = oddSquareTheta + dilate 3 oddSquareTheta := by
  apply artin_schreier_of_coeff
  intro n
  rw [coeff_admissibilitySeries_eq_card, divisors_filter_coprime_six]
end NewmanParity
end P4

section P5
namespace NewmanParity
open Polynomial
open scoped BigOperators
section CommRing
variable {R : Type*} [CommRing R]
def gaussianCoefficient (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussianCoefficient q n (k + 1) + q ^ (n - k) * gaussianCoefficient q n k
@[simp] theorem gaussianCoefficient_zero_right (q : R) (n : ℕ) :
    gaussianCoefficient q n 0 = 1 := by
  cases n <;> rfl
@[simp] theorem gaussianCoefficient_of_lt (q : R) {n k : ℕ} (h : n < k) :
    gaussianCoefficient q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [gaussianCoefficient]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [gaussianCoefficient, ih (k := k + 1) (by omega), ih (k := k) (by omega)]
@[simp] theorem gaussianCoefficient_diag (q : R) (n : ℕ) :
    gaussianCoefficient q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussianCoefficient, ih]
def qFactorial (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))
@[simp] theorem qFactorial_zero (q : R) : qFactorial q 0 = 1 := by simp [qFactorial]
@[simp] theorem qFactorial_succ (q : R) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * (1 - q ^ (n + 1)) := by
  simp only [qFactorial, Finset.prod_range_succ]
theorem gaussianCoefficient_mul_qFactorial (q : R) {n k : ℕ} (hk : k ≤ n) :
    gaussianCoefficient q n k * (qFactorial q k * qFactorial q (n - k)) = qFactorial q n := by
  induction n generalizing k with
  | zero => interval_cases k; simp
  | succ n ih =>
    by_cases hdiag : k = n + 1
    · subst k
      simp
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k + 1 ≤ n := by omega
      have htail : qFactorial q (n - k) =
          qFactorial q (n - (k + 1)) * (1 - q ^ (n - k)) := by
        conv_lhs => rw [show n - k = n - (k + 1) + 1 by omega, qFactorial_succ]
        rw [show n - (k + 1) + 1 = n - k by omega]
      have hpow : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by
        rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
      rw [Nat.succ_sub_succ_eq_sub, gaussianCoefficient, qFactorial_succ q n]
      calc
        _ = gaussianCoefficient q n (k + 1) *
              (qFactorial q (k + 1) * qFactorial q (n - (k + 1))) * (1 - q ^ (n - k)) +
            q ^ (n - k) * (gaussianCoefficient q n k *
              (qFactorial q k * qFactorial q (n - k))) * (1 - q ^ (k + 1)) := by
            rw [htail, qFactorial_succ q k]
            ring
        _ = _ := by
          rw [ih hk', ih (k := k) (by omega), ← hpow]
          ring
theorem coeff_prod_one_add_C_pow_mul_X (q : R) (n k : ℕ) :
    (∏ i ∈ Finset.range n, (1 + C (q ^ i) * X)).coeff k =
      gaussianCoefficient q n k * q ^ (k.choose 2) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussianCoefficient, coeff_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_add, mul_one, coeff_add]
    cases k with
    | zero =>
      rw [← mul_assoc, coeff_mul_X_zero, add_zero, ih]
      simp
    | succ k =>
      rw [← mul_assoc, coeff_mul_X, coeff_mul_C, ih (k + 1), ih k, gaussianCoefficient]
      have htri : (k + 1).choose 2 = k.choose 2 + k := by
        simpa [Nat.add_comm] using (Nat.choose_succ_succ k 1)
      by_cases hk : k ≤ n
      · have hmul : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
        rw [htri, pow_add]
        calc
          _ = gaussianCoefficient q n (k + 1) * (q ^ k.choose 2 * q ^ k) +
              gaussianCoefficient q n k * q ^ k.choose 2 * (q ^ (n - k) * q ^ k) := by rw [hmul]
          _ = _ := by ring
      · simp [gaussianCoefficient_of_lt q (show n < k by omega)]
end CommRing
def triangularIndex (i : ℕ) : ℕ := (i + 1).choose 2
theorem triangularIndex_succ (i : ℕ) :
    triangularIndex (i + 1) = triangularIndex i + (i + 1) := by
  simpa [triangularIndex, Nat.add_comm] using Nat.choose_succ_succ (i + 1) 1
theorem two_mul_choose_two (i : ℕ) :
    2 * (i.choose 2 : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linarith [show ((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) =
      (n : ℤ) * ((n : ℤ) - 1) + 2 * n by ring]
theorem choose_exp_left {n i : ℕ} (hi : i ≤ n) :
    (triangularIndex n : ℤ) + ((n - i).choose 2 : ℤ) + (-(n : ℤ)) * (n - i : ℕ) =
      (triangularIndex i : ℤ) := by
  have h1 := two_mul_choose_two (n + 1)
  have h2 := two_mul_choose_two (n - i)
  have h3 := two_mul_choose_two (i + 1)
  unfold triangularIndex
  push_cast [Nat.cast_sub hi] at *
  linarith only [h1, h2, h3]
theorem choose_exp_right (n i : ℕ) :
    (triangularIndex n : ℤ) + ((n + 1 + i).choose 2 : ℤ) + (-(n : ℤ)) * (n + 1 + i : ℕ) =
      (triangularIndex i : ℤ) := by
  have h1 := two_mul_choose_two (n + 1)
  have h2 := two_mul_choose_two (n + 1 + i)
  have h3 := two_mul_choose_two (i + 1)
  unfold triangularIndex
  push_cast at *
  linarith only [h1, h2, h3]
section Field
variable {K : Type*} [Field K] [CharP K 2]
theorem one_add_eq_one_sub (x : K) : 1 + x = 1 - x := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]
omit [CharP K 2] in
theorem triangular_pow_eq_prod (q : K) (n : ℕ) :
    q ^ triangularIndex n = ∏ i ∈ Finset.range n, q ^ (i + 1) := by
  induction n with
  | zero => simp [triangularIndex]
  | succ n ih => rw [triangularIndex_succ, pow_add, ih, Finset.prod_range_succ]
theorem eval_left_prod (q : K) (hq : q ≠ 0) (n : ℕ) :
    q ^ triangularIndex n * (∏ i ∈ Finset.range n, (1 + q ^ i * q ^ (-(n : ℤ)))) =
      qFactorial q n := by
  rw [triangular_pow_eq_prod, ← Finset.prod_range_reflect
    (fun i => (1 + q ^ i * q ^ (-(n : ℤ)))) n, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hsub : (↑(n - 1 - i) : ℤ) + -(n : ℤ) = -(↑(i + 1) : ℤ) := by omega
  have ha : q ^ (n - 1 - i) * q ^ (-(n : ℤ)) = q ^ (-(↑(i + 1) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, hsub]
  rw [ha, mul_add, mul_one, ← zpow_natCast, ← zpow_add₀ hq, add_neg_cancel, zpow_zero,
    zpow_natCast, add_comm, one_add_eq_one_sub]
theorem eval_right_prod (q : K) (hq : q ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + q ^ (n + 1 + i) * q ^ (-(n : ℤ)))) = qFactorial q n := by
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, ← zpow_add₀ hq,
    show (↑(n + 1 + i) : ℤ) + -(n : ℤ) = ↑(i + 1) by push_cast; ring,
    zpow_natCast, one_add_eq_one_sub]
theorem eval_X_derivative_centered_product (q : K) (hq : q ≠ 0) (n : ℕ) :
    q ^ triangularIndex n * (X * (∏ i ∈ Finset.range (2 * n + 1),
      (1 + C (q ^ i) * X)).derivative).eval (q ^ (-(n : ℤ))) = qFactorial q n ^ 2 := by
  let a := q ^ (-(n : ℤ))
  have ha : a * q ^ n = 1 := by
    dsimp [a]
    rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
  have hc : (1 + C (q ^ n) * X : K[X]).eval a = 0 := by
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_comm (q ^ n), ha]
    exact CharTwo.add_self_eq_zero (1 : K)
  rw [show 2 * n + 1 = (n + 1) + n by omega, Finset.prod_range_add,
    Finset.prod_range_succ, derivative_mul, derivative_mul, eval_mul]
  change q ^ triangularIndex n * (X.eval a * Polynomial.eval a _) = _
  simp only [eval_X, eval_add, eval_mul, hc, zero_mul, mul_zero, zero_add, add_zero,
    derivative_add, derivative_one, derivative_C_mul_X, eval_C, eval_prod, eval_one]
  calc
    _ = (q ^ triangularIndex n * (∏ i ∈ Finset.range n, (1 + q ^ i * a))) *
          (a * q ^ n) * (∏ i ∈ Finset.range n, (1 + q ^ (n + 1 + i) * a)) := by ring
    _ = _ := by
      rw [ha, mul_one, eval_left_prod q hq n, eval_right_prod q hq n, pow_two]
omit [CharP K 2] in
theorem gaussianCoefficient_symm {q : K} {n k : ℕ} (hk : k ≤ n)
    (hn : ∀ m, qFactorial q m ≠ 0) :
    gaussianCoefficient q n (n - k) = gaussianCoefficient q n k := by
  apply mul_right_cancel₀ (mul_ne_zero (hn k) (hn (n - k)))
  rw [gaussianCoefficient_mul_qFactorial q hk]
  simpa only [Nat.sub_sub_self hk, mul_comm (qFactorial q (n - k))] using
    gaussianCoefficient_mul_qFactorial q (Nat.sub_le n k)
omit [CharP K 2] in
theorem coeff_X_mul_derivative (P : K[X]) (i : ℕ) :
    (X * P.derivative).coeff i = P.coeff i * i := by
  cases i with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
theorem qFactorial_sq_eq_gaussian_triangular_sum (q : K) (hq : q ≠ 0)
    (hfactorial : ∀ m, qFactorial q m ≠ 0) (n : ℕ) :
    qFactorial q n ^ 2 = ∑ i ∈ Finset.range (n + 1),
      gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by
  let P : K[X] := ∏ i ∈ Finset.range (2 * n + 1), (1 + C (q ^ i) * X)
  have hdeg : (X * P.derivative).natDegree < 2 * n + 2 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_X_mul_derivative]
    dsimp only [P]
    rw [coeff_prod_one_add_C_pow_mul_X, gaussianCoefficient_of_lt q hi, zero_mul, zero_mul]
  let t (k : ℕ) : K := (k : K) * gaussianCoefficient q (2 * n + 1) k *
    q ^ ((triangularIndex n : ℤ) + (k.choose 2 : ℤ) + (-(n : ℤ)) * k)
  have heval : q ^ triangularIndex n * (X * P.derivative).eval (q ^ (-(n : ℤ))) =
      ∑ k ∈ Finset.range (2 * n + 2), t k := by
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_X_mul_derivative]
    dsimp only [P]
    rw [coeff_prod_one_add_C_pow_mul_X]
    unfold t
    rw [zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_natCast, zpow_mul, zpow_natCast]
    ring
  rw [← eval_X_derivative_centered_product q hq n]
  change q ^ triangularIndex n * (X * P.derivative).eval _ = _
  rw [heval, show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect t (n + 1), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  have hsym : gaussianCoefficient q (2 * n + 1) (n + 1 + i) =
      gaussianCoefficient q (2 * n + 1) (n - i) := by
    have h := gaussianCoefficient_symm (q := q) (n := 2 * n + 1) (k := n - i) (by omega)
      hfactorial
    simpa only [show 2 * n + 1 - (n - i) = n + 1 + i by omega] using h
  have hcast : (↑(n - i) : K) + (↑(n + 1 + i) : K) = 1 := by
    rw [← Nat.cast_add, show n - i + (n + 1 + i) = 2 * n + 1 by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero (R := K) 2,
      zero_mul, zero_add]
  simp only [Nat.add_sub_cancel, t, choose_exp_left hi', choose_exp_right, zpow_natCast, hsym]
  calc
    _ = ((↑(n - i) : K) + (↑(n + 1 + i) : K)) *
        gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by ring
    _ = _ := by rw [hcast, one_mul]
end Field
section FormalSeries
variable {R S : Type*} [CommRing R] [CommRing S]
@[simp] theorem map_qFactorial (f : R →+* S) (q : R) (n : ℕ) :
    f (qFactorial q n) = qFactorial (f q) n := by
  simp [qFactorial, map_prod]
@[simp] theorem map_gaussianCoefficient (f : R →+* S) (q : R) (n k : ℕ) :
    f (gaussianCoefficient q n k) = gaussianCoefficient (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussianCoefficient]
  | succ n ih => cases k <;> simp [gaussianCoefficient, ih]
@[simp] theorem constantCoeff_qFactorial_X (n : ℕ) :
    (qFactorial (PowerSeries.X : PowerSeries R) n).constantCoeff = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [qFactorial_succ, ih]
theorem qFactorial_sq_eq_triangular_sum_PS (n : ℕ) :
    let q : PowerSeries (ZMod 2) := PowerSeries.X
    qFactorial q n ^ 2 = ∑ i ∈ Finset.range (n + 1),
      gaussianCoefficient q (2 * n + 1) (n - i) * q ^ triangularIndex i := by
  let F := HahnSeries.ofPowerSeries ℤ (ZMod 2)
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  have hF : Function.Injective F := HahnSeries.ofPowerSeries_injective
  let C0 : ZMod 2 →+* LaurentSeries (ZMod 2) := HahnSeries.C
  let : CharP (LaurentSeries (ZMod 2)) 2 := (C0.charP_iff_charP 2).mp inferInstance
  have hq : F q ≠ 0 := hF.ne PowerSeries.X_ne_zero |>.trans_eq (map_zero F)
  have hfactor (m : ℕ) : qFactorial (F q) m ≠ 0 := by
    rw [← map_qFactorial]
    intro he
    have hz := hF (he.trans (map_zero F).symm)
    have hc := congrArg (PowerSeries.constantCoeff (R := ZMod 2)) hz
    change (qFactorial (PowerSeries.X : PowerSeries (ZMod 2)) m).constantCoeff =
      (0 : PowerSeries (ZMod 2)).constantCoeff at hc
    rw [constantCoeff_qFactorial_X, map_zero] at hc
    exact one_ne_zero hc
  dsimp only
  apply hF
  simpa only [map_pow, map_mul, map_sum, map_qFactorial, map_gaussianCoefficient] using
    qFactorial_sq_eq_gaussian_triangular_sum (F q) hq hfactor n
theorem mk_pow_eq_iff {m : ℕ} {f g : PowerSeries R} :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) f =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ m}) g ↔
        ∀ j < m, f.coeff j = g.coeff j := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
theorem eventually_qFactorial_coeff_eq (m : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ j < m,
      (qFactorial (PowerSeries.X : PowerSeries R) n).coeff j = (etaProduct R).coeff j := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun _ j hj ↦ (Nat.not_lt_zero j hj).elim
  | succ m ih =>
    have hm := Filter.tendsto_finset_range.eventually (coeff_etaProduct_eventually_eq R m)
    filter_upwards [ih, hm] with _ hsmall htop j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact hsmall j hj
    · exact htop
theorem self_le_triangularIndex (i : ℕ) : i ≤ triangularIndex i := by
  cases i with
  | zero => omega
  | succ i => rw [triangularIndex_succ]; omega
theorem strictMono_triangularIndex : StrictMono triangularIndex :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [triangularIndex_succ]; omega
open Classical in
noncomputable def triangularTheta : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun j ↦ if ∃ i, triangularIndex i = j then 1 else 0
open Classical in
@[simp] theorem coeff_triangularTheta (j : ℕ) :
    triangularTheta.coeff j = if ∃ i, triangularIndex i = j then 1 else 0 := by
  simp [triangularTheta]
open Classical in
theorem coeff_triangular_sum_at (m : ℕ) :
    (PowerSeries.coeff m) (∑ i ∈ Finset.range (m + 1),
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ triangularIndex i) = triangularTheta.coeff m := by
  simp only [map_sum, PowerSeries.coeff_X_pow, coeff_triangularTheta]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      exact if_neg fun he ↦ hne (strictMono_triangularIndex.injective he.symm)
    · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (self_le_triangularIndex i)))).elim
  · apply Finset.sum_eq_zero
    intro i _
    exact if_neg fun he ↦ h ⟨i, he.symm⟩
theorem etaProduct_cube_zmod_two : (etaProduct (ZMod 2)) ^ 3 = triangularTheta := by
  ext m
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let Q := Ideal.Quotient.mk (Ideal.span {q ^ (m + 1)})
  let p := etaProduct (ZMod 2)
  have hqF : ∃ N, ∀ k ≥ N, Q (qFactorial q k) = Q p := by
    have he := eventually_qFactorial_coeff_eq (R := ZMod 2) (m + 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    exact ⟨N, fun k hk ↦ mk_pow_eq_iff.mpr (hN k hk)⟩
  obtain ⟨N, hN⟩ := hqF
  let n := N + m
  let G (i : ℕ) := gaussianCoefficient q (2 * n + 1) (n - i)
  have hnp : Q (qFactorial q n) = Q p := hN _ (by dsimp [n]; omega)
  have hunit : Q p * Q (p.invOfUnit 1) = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (by simp [p]), map_one]
  have hG (i : ℕ) (hi : i ≤ m) : Q (G i) * Q p = 1 := by
    have hk : n - i ≤ 2 * n + 1 := by omega
    have hg := congrArg Q (gaussianCoefficient_mul_qFactorial q hk)
    have h1 : Q (qFactorial q (n - i)) = Q p := hN _ (by dsimp [n]; omega)
    have h2 : Q (qFactorial q (2 * n + 1 - (n - i))) = Q p := hN _ (by dsimp [n]; omega)
    have h3 : Q (qFactorial q (2 * n + 1)) = Q p := hN _ (by dsimp [n]; omega)
    change Q (G i * (qFactorial q (n - i) * qFactorial q (2 * n + 1 - (n - i)))) = _ at hg
    simp only [map_mul, h1, h2, h3] at hg
    calc
      _ = Q (G i) * (Q p * Q p) * Q (p.invOfUnit 1) := by
        rw [mul_assoc, mul_assoc (Q p), hunit, mul_one]
      _ = 1 := by rw [hg, hunit]
  have htail (i : ℕ) (hi : m < i) : Q (q ^ triangularIndex i) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    exact pow_dvd_pow q ((Nat.succ_le_of_lt hi).trans (self_le_triangularIndex i))
  have he := congrArg Q (qFactorial_sq_eq_triangular_sum_PS n)
  change Q (qFactorial q n ^ 2) = Q (∑ i ∈ Finset.range (n + 1), G i * q ^ triangularIndex i) at he
  rw [map_pow, hnp, map_sum] at he
  simp only [map_mul] at he
  have hseries : Q (p ^ 3) = Q (∑ i ∈ Finset.range (m + 1), q ^ triangularIndex i) := by
    rw [show p ^ 3 = p ^ 2 * p by rw [pow_succ], map_mul, map_pow, he,
      Finset.sum_mul, map_sum]
    have hs : Finset.range (m + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by dsimp [n]; omega)
    rw [← Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mul_right_comm, hG i (by simpa using hi), one_mul]
    · intro i _ hi
      rw [htail i (by simpa using hi), mul_zero, zero_mul]
  refine (mk_pow_eq_iff.mp hseries m (by omega)).trans ?_
  exact coeff_triangular_sum_at m
end FormalSeries
theorem pow_eight_eq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 8 = f.expand 8 (by decide) := by
  have hf : iterateFrobenius (ZMod 2) 2 3 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 8 = x) a
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f 3
  rw [hf, MvPowerSeries.map_id] at h
  exact h.symm
theorem odd_sq_triangular (i : ℕ) :
    (2 * i + 1) ^ 2 = 8 * triangularIndex i + 1 := by
  have h := two_mul_choose_two (i + 1)
  have hz : ((2 : ℤ) * (i : ℤ) + 1) ^ 2 = 8 * (triangularIndex i : ℤ) + 1 := by
    unfold triangularIndex
    push_cast at h
    linarith only [h]
  exact_mod_cast hz
theorem odd_isSquare_succ_iff (m : ℕ) :
    Odd (m + 1) ∧ IsSquare (m + 1) ↔ ∃ i, m = 8 * triangularIndex i := by
  constructor
  · rintro ⟨hodd, r, hr⟩
    have hro : Odd r := by rw [hr, Nat.odd_mul] at hodd; exact hodd.1
    obtain ⟨i, hi⟩ := hro
    refine ⟨i, ?_⟩
    have hsq := odd_sq_triangular i
    have hi' : r = 2 * i + 1 := by omega
    rw [hi', ← pow_two, hsq] at hr
    omega
  · rintro ⟨i, rfl⟩
    rw [← odd_sq_triangular, pow_two]
    exact ⟨Nat.odd_mul.mpr ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩, ⟨2 * i + 1, rfl⟩⟩
open Classical in
theorem coeff_X_mul_expand_triangularTheta (m : ℕ) :
    (PowerSeries.X * triangularTheta.expand 8 (by decide)).coeff (m + 1) =
      oddSquareTheta.coeff (m + 1) := by
  have hc := PowerSeries.coeff_X_pow_mul (triangularTheta.expand 8 (by decide)) 1 m
  rw [pow_one] at hc
  have hif : (if Odd (m + 1) ∧ IsSquare (m + 1) then (1 : ZMod 2) else 0) =
      (if ∃ i, m = 8 * triangularIndex i then 1 else 0) :=
    ite_congr (propext (odd_isSquare_succ_iff m)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hc, coeff_oddSquareTheta, hif, PowerSeries.coeff_expand]
  by_cases h8 : 8 ∣ m
  · rw [if_pos h8, coeff_triangularTheta]
    have hiff : (∃ i, triangularIndex i = m / 8) ↔ (∃ i, m = 8 * triangularIndex i) := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [hi, Nat.mul_div_cancel' h8]⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, by rw [hi, Nat.mul_div_cancel_left _ (by decide)]⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hn : ¬ ∃ i, m = 8 * triangularIndex i := by
      rintro ⟨i, hi⟩
      exact h8 ⟨triangularIndex i, hi⟩
    rw [if_neg h8, if_neg hn]
theorem oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour :
    oddSquareTheta = PowerSeries.X * (etaProduct (ZMod 2)) ^ 24 := by
  rw [show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two, pow_eight_eq_expand]
  ext m
  cases m with
  | zero =>
    rw [coeff_oddSquareTheta, congrFun PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  | succ m => exact (coeff_X_mul_expand_triangularTheta m).symm
end NewmanParity
end P5

section P6
namespace NewmanParity
def oddPositivePair (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1
def thetaNorm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 3 * p.2 ^ 2
def thetaReflect (p : ℤ × ℤ) : ℤ × ℤ :=
  let (x, y) := p
  if (x - y) % 4 = 0 then (|(3 * y - x) / 2|, (x + y) / 2)
  else ((x + 3 * y) / 2, |(x - y) / 2|)
theorem thetaReflect_properties (p : ℤ × ℤ) (hp : oddPositivePair p) :
    oddPositivePair (thetaReflect p) ∧ thetaNorm (thetaReflect p) = thetaNorm p ∧
      thetaReflect (thetaReflect p) = p ∧
      (thetaReflect p = p ↔ p.1 = p.2 ∨ p.1 = 3 * p.2) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy, hxo, hyo⟩ := hp
  change 0 < x at hx
  change 0 < y at hy
  change x % 2 = 1 at hxo
  change y % 2 = 1 at hyo
  by_cases h : (x - y) % 4 = 0
  · let a := (3 * y - x) / 2
    let b := (x + y) / 2
    have ha : 2 * a = 3 * y - x := by dsimp [a]; omega
    have hb : 2 * b = x + y := by dsimp [b]; omega
    have hao : a % 2 = 1 := by omega
    have hbo : b % 2 = 1 := by omega
    have hnorm : a ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2 := by
      have ha2 := congrArg (fun z : ℤ ↦ z ^ 2) ha
      have hb2 := congrArg (fun z : ℤ ↦ z ^ 2) hb
      nlinarith only [ha2, hb2]
    have hswap : thetaReflect (x, y) = (|a|, b) := by simp [thetaReflect, h, a, b]
    rw [hswap]
    by_cases ha0 : 0 ≤ a
    · rw [abs_of_nonneg ha0]
      refine ⟨⟨by omega, by omega, hao, hbo⟩, hnorm, ?_, ?_⟩
      · have hc : (a - b) % 4 = 0 := by omega
        have hax : (3 * b - a) / 2 = x := by omega
        have hby : (a + b) / 2 = y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hx]
      · rw [Prod.mk.injEq]
        omega
    · have ha' : a < 0 := by omega
      rw [abs_of_neg ha']
      refine ⟨⟨by omega, by omega, by omega, hbo⟩, ?_, ?_, ?_⟩
      · change (-a) ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2
        simpa only [neg_sq] using hnorm
      · have hc : (-a - b) % 4 ≠ 0 := by omega
        have hax : (-a + 3 * b) / 2 = x := by omega
        have hby : (-a - b) / 2 = -y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hy]
      · rw [Prod.mk.injEq]
        omega
  · let a := (x + 3 * y) / 2
    let b := (x - y) / 2
    have ha : 2 * a = x + 3 * y := by dsimp [a]; omega
    have hb : 2 * b = x - y := by dsimp [b]; omega
    have hao : a % 2 = 1 := by omega
    have hbo : b % 2 = 1 := by omega
    have hnorm : a ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2 := by
      have ha2 := congrArg (fun z : ℤ ↦ z ^ 2) ha
      have hb2 := congrArg (fun z : ℤ ↦ z ^ 2) hb
      nlinarith only [ha2, hb2]
    have hswap : thetaReflect (x, y) = (a, |b|) := by simp [thetaReflect, h, a, b]
    rw [hswap]
    by_cases hb0 : 0 ≤ b
    · rw [abs_of_nonneg hb0]
      refine ⟨⟨by omega, by omega, hao, hbo⟩, hnorm, ?_, ?_⟩
      · have hc : (a - b) % 4 ≠ 0 := by omega
        have hax : (a + 3 * b) / 2 = x := by omega
        have hby : (a - b) / 2 = y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hy]
      · rw [Prod.mk.injEq]
        omega
    · have hb' : b < 0 := by omega
      rw [abs_of_neg hb']
      refine ⟨⟨by omega, by omega, hao, by omega⟩, ?_, ?_, ?_⟩
      · change a ^ 2 + 3 * (-b) ^ 2 = x ^ 2 + 3 * y ^ 2
        simpa only [neg_sq] using hnorm
      · have hc : (a - -b) % 4 = 0 := by omega
        have hax : (3 * (-b) - a) / 2 = -x := by omega
        have hby : (a + -b) / 2 = y := by omega
        simp only [thetaReflect, if_pos hc, hax, hby, abs_neg, abs_of_pos hx]
      · rw [Prod.mk.injEq]
        omega
noncomputable def thetaReps (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc 1 ((8 * n : ℤ) + 4)).product (Finset.Icc 1 ((8 * n : ℤ) + 4))).filter
    fun p ↦ oddPositivePair p ∧ thetaNorm p = (8 * n : ℤ) + 4
theorem mem_thetaReps (n : ℕ) (p : ℤ × ℤ) :
    p ∈ thetaReps n ↔ oddPositivePair p ∧ thetaNorm p = (8 * n : ℤ) + 4 := by
  classical
  rw [thetaReps, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨⟨hx, hy, _, _⟩, hn⟩ := h
  unfold thetaNorm at hn
  change p ∈ Finset.Icc 1 ((8 * n : ℤ) + 4) ×ˢ Finset.Icc 1 ((8 * n : ℤ) + 4)
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx' : 1 ≤ p.1 := by omega
  have hy' : 1 ≤ p.2 := by omega
  exact ⟨⟨hx', by nlinarith [mul_nonneg (sub_nonneg.mpr hx') hx.le, sq_nonneg p.2]⟩,
    ⟨hy', by nlinarith [mul_nonneg (sub_nonneg.mpr hy') hy.le, sq_nonneg p.1]⟩⟩
def oddRoot (i : ℕ) : ℤ := 2 * (i : ℤ) + 1
theorem oddRoot_pos (i : ℕ) : 0 < oddRoot i := by unfold oddRoot; omega
theorem oddRoot_mod_two (i : ℕ) : oddRoot i % 2 = 1 := by unfold oddRoot; omega
theorem oddRoot_injective : Function.Injective oddRoot := by
  intro i j h
  unfold oddRoot at h
  omega
theorem exists_oddRoot (x : ℤ) (hx : 0 < x) (ho : x % 2 = 1) :
    ∃ i, oddRoot i = x := by
  refine ⟨((x - 1) / 2).toNat, ?_⟩
  rw [oddRoot, Int.toNat_of_nonneg (by omega)]
  omega
theorem oddRoot_sq (i : ℕ) : oddRoot i ^ 2 = 8 * (triangularIndex i : ℤ) + 1 := by
  unfold oddRoot
  exact_mod_cast odd_sq_triangular i
theorem thetaNorm_oddRoot (i j : ℕ) :
    thetaNorm (oddRoot i, oddRoot j) = 8 * (triangularIndex i + 3 * triangularIndex j : ℤ) + 4 := by
  change oddRoot i ^ 2 + 3 * oddRoot j ^ 2 = _
  rw [oddRoot_sq, oddRoot_sq]
  ring
theorem oddPositivePair_oddRoot (i j : ℕ) : oddPositivePair (oddRoot i, oddRoot j) :=
  ⟨oddRoot_pos i, oddRoot_pos j, oddRoot_mod_two i, oddRoot_mod_two j⟩
open scoped Classical in
theorem coeff_expand_triangularTheta (a : ℕ) (ha : a ≠ 0) (n : ℕ) :
    (triangularTheta.expand a ha).coeff n =
      if ∃ i, a * triangularIndex i = n then 1 else 0 := by
  classical
  rw [PowerSeries.coeff_expand]
  by_cases h : a ∣ n
  · rw [if_pos h, coeff_triangularTheta]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
    congr 1
    exact propext ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hi⟩⟩
  · rw [if_neg h]
    split
    · rename_i hn
      obtain ⟨i,rfl⟩ := hn
      exact (h (dvd_mul_right _ _)).elim
    · rfl
theorem coeff_triangularTheta_mul_expand_three (n : ℕ) :
    (triangularTheta * triangularTheta.expand 3 (by decide)).coeff n =
      ((thetaReps n).card : ZMod 2) := by
  classical
  let p : ℕ × ℕ → Prop := fun a ↦ ∃ i j, triangularIndex i = a.1 ∧ 3 * triangularIndex j = a.2
  rw [PowerSeries.coeff_mul]
  have hsum : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
      triangularTheta.coeff a.1 * (triangularTheta.expand 3 (by decide)).coeff a.2 =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, if p a then (1 : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [coeff_triangularTheta, coeff_expand_triangularTheta]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ h₃ <;> simp_all [p]
  rw [hsum, Finset.sum_boole]
  congr 1
  have hmem (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : p a :=
    (Finset.mem_filter.mp h).2
  let i (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : ℕ :=
    (hmem a h).choose
  let j (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : ℕ :=
    (hmem a h).choose_spec.choose
  have hij (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) :
      triangularIndex (i a h) = a.1 ∧ 3 * triangularIndex (j a h) = a.2 :=
    (hmem a h).choose_spec.choose_spec
  refine Finset.card_bij (fun a h ↦ (oddRoot (i a h), oddRoot (j a h))) ?_ ?_ ?_
  · intro a h
    rw [mem_thetaReps]
    refine ⟨oddPositivePair_oddRoot _ _, ?_⟩
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h).1
    obtain ⟨hi, hj⟩ := hij a h
    rw [thetaNorm_oddRoot]
    exact_mod_cast congrArg (fun v : ℕ ↦ 8 * v + 4) (by omega :
      triangularIndex (i a h) + 3 * triangularIndex (j a h) = n)
  · intro a ha b hb he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have he₁ := oddRoot_injective h₁
    have he₂ := oddRoot_injective h₂
    obtain ⟨ha₁, ha₂⟩ := hij a ha
    obtain ⟨hb₁, hb₂⟩ := hij b hb
    apply Prod.ext <;> grind
  · intro b hb
    obtain ⟨⟨hx, hy, hxo, hyo⟩, hnorm⟩ := (mem_thetaReps _ _).mp hb
    obtain ⟨k, hk⟩ := exists_oddRoot _ hx hxo
    obtain ⟨l, hl⟩ := exists_oddRoot _ hy hyo
    have he : (oddRoot k, oddRoot l) = b := Prod.ext hk hl
    rw [← he, thetaNorm_oddRoot] at hnorm
    let a := (triangularIndex k, 3 * triangularIndex l)
    have ha : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p := by
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by dsimp [a]; omega, ⟨k, l, rfl, rfl⟩⟩
    refine ⟨a, ha, ?_⟩
    obtain ⟨h₁, h₂⟩ := hij a ha
    change triangularIndex (i a ha) = triangularIndex k at h₁
    change 3 * triangularIndex (j a ha) = 3 * triangularIndex l at h₂
    have he₁ := strictMono_triangularIndex.injective h₁
    have he₂ := strictMono_triangularIndex.injective (by omega :
      triangularIndex (j a ha) = triangularIndex l)
    rw [he₁, he₂, he]
theorem cast_card_thetaReps_nonfixed (n : ℕ) :
    (((thetaReps n).filter (fun p ↦ thetaReflect p ≠ p)).card : ZMod 2) = 0 := by
  classical
  let s := (thetaReps n).filter (fun p ↦ thetaReflect p ≠ p)
  change (s.card : ZMod 2) = 0
  have hcard : (∑ _p ∈ s, (1 : ZMod 2)) = s.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hcard]
  refine Finset.sum_involution (fun p _ ↦ thetaReflect p) (fun _ _ ↦ by decide) ?_ ?_ ?_
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ho, hn⟩ := (mem_thetaReps _ _).mp hm
    obtain ⟨ho', hnorm, hinv, _⟩ := thetaReflect_properties p ho
    refine Finset.mem_filter.mpr ⟨(mem_thetaReps _ _).mpr ⟨ho', hnorm.trans hn⟩, ?_⟩
    intro he
    exact hne (he.symm.trans hinv)
  · intro p hp
    exact (thetaReflect_properties p ((mem_thetaReps _ _).mp (Finset.mem_filter.mp hp).1).1).2.2.1
open scoped Classical in
theorem cast_card_thetaReps_proportional (n c d : ℕ) (k : ℤ) (hk : 0 < k)
    (hko : k % 2 = 1) (hc : c ≠ 0)
    (hformula : ∀ i : ℕ, thetaNorm (k * oddRoot i, oddRoot i) =
      (8 : ℤ) * (c * triangularIndex i + d : ℕ) + 4) :
    (((thetaReps n).filter (fun p ↦ p.1 = k * p.2)).card : ZMod 2) =
      (if ∃ i, c * triangularIndex i + d = n then 1 else 0) := by
  classical
  let s := (thetaReps n).filter (fun p ↦ p.1 = k * p.2)
  have hmem (p : ℤ × ℤ) : p ∈ s ↔ ∃ i, c * triangularIndex i + d = n ∧
      p = (k * oddRoot i, oddRoot i) := by
    constructor
    · intro h
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
      obtain ⟨⟨_, hy, _, hyo⟩, hn⟩ := (mem_thetaReps _ _).mp hm
      obtain ⟨i, hi⟩ := exists_oddRoot _ hy hyo
      have hp : p = (k * oddRoot i, oddRoot i) := Prod.ext (by rw [he, hi]) hi.symm
      rw [hp, hformula] at hn
      exact ⟨i, by omega, hp⟩
    · rintro ⟨i, hi, rfl⟩
      refine Finset.mem_filter.mpr ⟨(mem_thetaReps _ _).mpr ⟨⟨mul_pos hk (oddRoot_pos i),
        oddRoot_pos i, ?_, oddRoot_mod_two i⟩, ?_⟩, rfl⟩
      · change (k * oddRoot i) % 2 = 1
        rw [Int.mul_emod, hko, oddRoot_mod_two]
        decide
      · rw [hformula, hi]
  by_cases h : ∃ i, c * triangularIndex i + d = n
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    have hs : s.card = 1 := Finset.card_eq_one_iff_existsUnique.mpr
      ⟨(k * oddRoot i, oddRoot i), (hmem _).mpr ⟨i, hi, rfl⟩, by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := (hmem p).mp hp
        have he : triangularIndex j = triangularIndex i := Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero hc) (Nat.add_right_cancel (hj.trans hi.symm))
        rw [strictMono_triangularIndex.injective he]⟩
    change (s.card : ZMod 2) = 1
    rw [hs, Nat.cast_one]
  · rw [if_neg h]
    have hs : s.card = 0 := Finset.card_eq_zero.mpr <|
      Finset.not_nonempty_iff_eq_empty.mp fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, hi, _⟩ := (hmem p).mp hp
        exact h ⟨i, hi⟩
    change (s.card : ZMod 2) = 0
    rw [hs, Nat.cast_zero]
open scoped Classical in
theorem cast_card_thetaReps (n : ℕ) :
    ((thetaReps n).card : ZMod 2) =
      (if ∃ i, 4 * triangularIndex i = n then 1 else 0) +
      (if ∃ i, 12 * triangularIndex i + 1 = n then 1 else 0) := by
  classical
  have hsplit := congrArg (fun a : ℕ ↦ (a : ZMod 2))
    (Finset.card_filter_add_card_filter_not (s := thetaReps n) (fun p ↦ thetaReflect p = p))
  push_cast at hsplit
  rw [cast_card_thetaReps_nonfixed, add_zero] at hsplit
  rw [← hsplit]
  have hfilter : (thetaReps n).filter (fun p ↦ thetaReflect p = p) =
      (thetaReps n).filter (fun p ↦ p.1 = p.2 ∨ p.1 = 3 * p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun h ↦
      (thetaReflect_properties p ((mem_thetaReps n p).mp h).1).2.2.2
  rw [hfilter, Finset.filter_or, Finset.card_union_of_disjoint, Nat.cast_add]
  · have h₁ := cast_card_thetaReps_proportional n 4 0 1 (by decide) (by decide) (by decide) (by
      intro i
      change (1 * oddRoot i) ^ 2 + 3 * oddRoot i ^ 2 = _
      simp only [one_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      rw [oddRoot_sq]
      ring)
    have h₃ := cast_card_thetaReps_proportional n 12 1 3 (by decide) (by decide) (by decide) (by
      intro i
      change (3 * oddRoot i) ^ 2 + 3 * oddRoot i ^ 2 = _
      push_cast
      rw [mul_pow, oddRoot_sq]
      ring)
    simpa only [one_mul, add_zero, h₃] using congrArg (· + _) h₁
  · rw [Finset.disjoint_filter]
    intro p hp hp' hp''
    have hy := ((mem_thetaReps n p).mp hp).1.2.1
    omega
theorem pow_four_eq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 4 = f.expand 4 (by decide) := by
  have hf : iterateFrobenius (ZMod 2) 2 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 4 = x) a
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f 2
  rw [hf, MvPowerSeries.map_id] at h
  exact h.symm
theorem triangularTheta_mul_expand_three :
    triangularTheta * triangularTheta.expand 3 (by decide) = triangularTheta ^ 4 +
      PowerSeries.X * (triangularTheta.expand 3 (by decide)) ^ 4 := by
  classical
  ext n
  rw [coeff_triangularTheta_mul_expand_three, cast_card_thetaReps, map_add, pow_four_eq_expand,
    pow_four_eq_expand, coeff_expand_triangularTheta]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    have hiff : (∃ i, 12 * triangularIndex i + 1 = n.succ) ↔
        ∃ i, 12 * triangularIndex i = n := by simp
    rw [if_congr hiff rfl rfl, ← pow_one (PowerSeries.X : PowerSeries (ZMod 2)),
      PowerSeries.coeff_X_pow_mul, ← PowerSeries.expand_mul, coeff_expand_triangularTheta]
end NewmanParity
end P6

section P7
open scoped LaurentSeries
namespace NewmanParity
theorem constantCoeff_triangularTheta : triangularTheta.constantCoeff = 1 := by
  rw [← etaProduct_cube_zmod_two, map_pow, constantCoeff_etaProduct, one_pow]
theorem constantCoeff_expand_three_triangularTheta :
    (triangularTheta.expand 3 (by decide)).constantCoeff = 1 := by
  rw [PowerSeries.constantCoeff_expand, constantCoeff_triangularTheta]
theorem X_mul_levelThreeT_mul_expand_triangularTheta_pow_four :
    ((PowerSeries.X : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) *
      levelThreeT (ZMod 2) *
      (((triangularTheta.expand 3 (by decide)) ^ 4 : PowerSeries (ZMod 2)) :
        LaurentSeries (ZMod 2)) = ((triangularTheta ^ 4 : PowerSeries (ZMod 2)) :
          LaurentSeries (ZMod 2)) := by
  let a := etaProduct (ZMod 2)
  let b := a.expand 3 (by decide)
  have hb : b.constantCoeff = 1 := by simp [b, a]
  have hthree : triangularTheta.expand 3 (by decide) = b ^ 3 := by
    rw [← etaProduct_cube_zmod_two, map_pow]
  have hpow : (etaRatio (ZMod 2)) ^ 12 * (b ^ 3) ^ 4 = (a ^ 3) ^ 4 := by
    change (a * b.invOfUnit 1) ^ 12 * (b ^ 3) ^ 4 = (a ^ 3) ^ 4
    rw [← pow_mul, ← pow_mul]
    change _ * b ^ 12 = a ^ 12
    rw [← mul_pow, mul_assoc, PowerSeries.invOfUnit_mul b 1 (by simpa using hb), mul_one]
  rw [levelThreeT, PowerSeries.coe_X, ← mul_assoc, HahnSeries.single_mul_single]
  simp only [show (1 + -1 : ℤ) = 0 by decide, mul_one, HahnSeries.single_zero_one, one_mul]
  rw [← PowerSeries.coe_mul, hthree, hpow, ← etaProduct_cube_zmod_two]
theorem admissibilitySeries_eq_theta_quotient :
    admissibilitySeries = PowerSeries.X * (triangularTheta.expand 3 (by decide)) ^ 4 *
      (triangularTheta * triangularTheta.expand 3 (by decide)).invOfUnit 1 := by
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let g := q * B ^ 4 * C.invOfUnit 1
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hCne : C ≠ 0 := by
    intro he
    rw [he, map_zero] at hC
    exact zero_ne_one hC
  have hprod : C = A ^ 4 + q * B ^ 4 := triangularTheta_mul_expand_three
  have hgC : g * C = q * B ^ 4 := by
    change (q * B ^ 4 * C.invOfUnit 1) * C = _
    rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
  have hg0 : g.coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g, q]
  have hpow (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
    have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
      ext a
      exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
    rw [← PowerSeries.expand_frob_quad 2 (by decide), hf]
    exact (congrFun PowerSeries.map_id _).symm
  have hC2 : C ^ 2 = A ^ 8 + q ^ 2 * B ^ 8 := by
    rw [hprod, hpow, map_add, ← hpow, ← hpow, mul_pow, ← pow_mul, ← pow_mul]
  have hgAS : g ^ 2 + g = q * C ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hCne)
    calc
      (g ^ 2 + g) * C ^ 2 = (g * C) ^ 2 + (g * C) * C := by ring
      _ = (q * B ^ 4) ^ 2 + (q * B ^ 4) * C := by rw [hgC]
      _ = (q * B ^ 4) * (q * B ^ 4 + C) := by ring
      _ = (q * B ^ 4) * A ^ 4 := by
        congr 1
        rw [hprod]
        have hz : q * B ^ 4 + q * B ^ 4 = 0 := by
          ext n
          rw [map_add, CharTwo.add_self_eq_zero, map_zero]
        calc
          _ = A ^ 4 + (q * B ^ 4 + q * B ^ 4) := by ac_rfl
          _ = A ^ 4 := by rw [hz, add_zero]
      _ = (q * C ^ 2) * C ^ 2 := by dsimp [C]; ring
  have htheta : oddSquareTheta = q * A ^ 8 := by
    rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour,
      show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two]
  have htheta3 : dilate 3 oddSquareTheta = q ^ 3 * B ^ 8 := by
    rw [htheta, dilate_eq_expand (d := 3) (by decide), map_mul, map_pow,
      PowerSeries.expand_X]
  change admissibilitySeries = g
  apply eq_of_pow_two_add_eq_of_coeff_zero (by simp [coeff_admissibilitySeries_eq_card]) hg0
  rw [admissibilitySeries_artin_schreier, hgAS, hC2, htheta3, htheta]
  ring
theorem admissibilitySeries_eq_inv_one_add_levelThreeT :
    (admissibilitySeries : LaurentSeries (ZMod 2)) = (1 + levelThreeT (ZMod 2))⁻¹ := by
  let q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let g := q * B ^ 4 * C.invOfUnit 1
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hCne : C ≠ 0 := by
    intro he
    rw [he, map_zero] at hC
    exact zero_ne_one hC
  have hgC : g * C = q * B ^ 4 := by
    change (q * B ^ 4 * C.invOfUnit 1) * C = _
    rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
  rw [admissibilitySeries_eq_theta_quotient]
  change (g : LaurentSeries (ZMod 2)) = _
  apply eq_inv_of_mul_eq_one_right
  apply mul_right_cancel₀ (show (C : LaurentSeries (ZMod 2)) ≠ 0 by
    intro hz
    apply hCne
    exact HahnSeries.ofPowerSeries_injective (hz.trans PowerSeries.coe_zero.symm))
  rw [mul_assoc, ← PowerSeries.coe_mul, hgC, one_mul, add_mul, one_mul,
    PowerSeries.coe_mul, PowerSeries.coe_pow]
  rw [mul_left_comm (levelThreeT _) _, ← mul_assoc]
  have h := X_mul_levelThreeT_mul_expand_triangularTheta_pow_four
  rw [PowerSeries.coe_pow] at h
  rw [h, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul,
    add_comm, ← PowerSeries.coe_add]
  exact congrArg (fun a : PowerSeries (ZMod 2) => (a : LaurentSeries (ZMod 2)))
    triangularTheta_mul_expand_three.symm
theorem oddSquareTheta_levelThreeT_identities :
    (oddSquareTheta : LaurentSeries (ZMod 2)) =
        levelThreeT (ZMod 2) ^ 3 / (1 + levelThreeT (ZMod 2)) ^ 4 ∧
    (dilate 3 oddSquareTheta : LaurentSeries (ZMod 2)) =
        levelThreeT (ZMod 2) / (1 + levelThreeT (ZMod 2)) ^ 4 := by
  let F := HahnSeries.ofPowerSeries ℤ (ZMod 2)
  let Q : PowerSeries (ZMod 2) := PowerSeries.X
  let A := triangularTheta
  let B := A.expand 3 (by decide)
  let C := A * B
  let q := F Q
  let a := F A
  let b := F B
  let c := F C
  let e := F admissibilitySeries
  let t := levelThreeT (ZMod 2)
  have hC : C.constantCoeff = 1 := by
    rw [show C = A * B from rfl, map_mul, constantCoeff_triangularTheta,
      constantCoeff_expand_three_triangularTheta, one_mul]
  have hc : c = a * b := map_mul F A B
  have hcne : c ≠ 0 := by
    intro h
    have h0 : C = 0 := HahnSeries.ofPowerSeries_injective (h.trans (map_zero F).symm)
    rw [h0, map_zero] at hC
    exact zero_ne_one hC
  have hT : q * t * b ^ 4 = a ^ 4 := by
    simpa only [PowerSeries.coe_pow] using
      X_mul_levelThreeT_mul_expand_triangularTheta_pow_four
  have hEC : e * c = q * b ^ 4 := by
    have h : admissibilitySeries * C = Q * B ^ 4 := by
      rw [admissibilitySeries_eq_theta_quotient]
      change (Q * B ^ 4 * C.invOfUnit 1) * C = _
      rw [mul_assoc, PowerSeries.invOfUnit_mul C 1 (by simpa using hC), mul_one]
    simpa only [map_mul, map_pow] using congrArg F h
  have hE : e = (1 + t)⁻¹ := admissibilitySeries_eq_inv_one_add_levelThreeT
  have htheta : oddSquareTheta = Q * A ^ 8 := by
    rw [oddSquareTheta_eq_X_mul_etaProduct_pow_twentyfour,
      show (24 : ℕ) = 3 * 8 by decide, pow_mul, etaProduct_cube_zmod_two]
  have htheta3 : dilate 3 oddSquareTheta = Q ^ 3 * B ^ 8 := by
    rw [htheta, dilate_eq_expand (d := 3) (by decide), map_mul, map_pow,
      PowerSeries.expand_X]
  have hθ : (oddSquareTheta : LaurentSeries (ZMod 2)) = q * a ^ 8 := by
    simpa only [map_mul, map_pow] using congrArg F htheta
  have hθ₃ : (dilate 3 oddSquareTheta : LaurentSeries (ZMod 2)) = q ^ 3 * b ^ 8 := by
    simpa only [map_mul, map_pow] using congrArg F htheta3
  change _ = t ^ 3 / (1 + t) ^ 4 ∧ _ = t / (1 + t) ^ 4
  constructor
  · rw [hθ, div_eq_mul_inv, ← inv_pow, ← hE]
    apply mul_right_cancel₀ (pow_ne_zero 4 hcne)
    symm
    calc
      t ^ 3 * e ^ 4 * c ^ 4 = t ^ 3 * (e * c) ^ 4 := by ring
      _ = t ^ 3 * (q * b ^ 4) ^ 4 := by rw [hEC]
      _ = q * b ^ 4 * (q * t * b ^ 4) ^ 3 := by ring
      _ = q * a ^ 8 * c ^ 4 := by rw [hT, hc]; ring
  · rw [hθ₃, div_eq_mul_inv, ← inv_pow, ← hE]
    apply mul_right_cancel₀ (pow_ne_zero 4 hcne)
    symm
    calc
      t * e ^ 4 * c ^ 4 = t * (e * c) ^ 4 := by ring
      _ = t * (q * b ^ 4) ^ 4 := by rw [hEC]
      _ = q ^ 3 * b ^ 12 * (q * t * b ^ 4) := by ring
      _ = q ^ 3 * b ^ 8 * c ^ 4 := by rw [hT, hc]; ring
end NewmanParity
end P7




section P11
namespace NewmanParity
open PowerSeries
section CommRing
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def faberFactor (A : PowerSeries R) (x : R) : PowerSeries R :=
  A - C x * X
@[simp] theorem constantCoeff_faberFactor (A : PowerSeries R) (x : R) :
    (faberFactor A x).constantCoeff = A.constantCoeff := by
  simp [faberFactor]
noncomputable def faberSeries (A : PowerSeries R) (x : R) : PowerSeries R :=
  (A - X * d⁄dX _ A) * (faberFactor A x).invOfUnit 1
noncomputable def faberPolynomial (A : PowerSeries R) (n : ℕ) : Polynomial R :=
  (faberSeries (PowerSeries.map Polynomial.C A) Polynomial.X).coeff n
theorem map_derivative_series (f : R →+* S) (A : PowerSeries R) :
    PowerSeries.map f (d⁄dX _ A) = d⁄dX _ (PowerSeries.map f A) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_one, map_natCast]
theorem constantCoeff_map_series (f : R →+* S) (A : PowerSeries R) :
    (PowerSeries.map f A).constantCoeff = f A.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
theorem map_invOfUnit_one_series (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (A.invOfUnit 1) = (PowerSeries.map f A).invOfUnit 1 := by
  have h : (PowerSeries.map f A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  symm
  calc
    _ = (PowerSeries.map f (A.invOfUnit 1) * PowerSeries.map f A) *
        (PowerSeries.map f A).invOfUnit 1 := by
      rw [← map_mul, invOfUnit_mul _ _ hA, map_one, one_mul]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ _ h, mul_one]
theorem map_faberFactor (f : R →+* S) (A : PowerSeries R) (x : R) :
    PowerSeries.map f (faberFactor A x) = faberFactor (PowerSeries.map f A) (f x) := by
  simp [faberFactor]
theorem map_faberSeries (f : R →+* S) (A : PowerSeries R) (x : R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (faberSeries A x) = faberSeries (PowerSeries.map f A) (f x) := by
  simp only [faberSeries, map_mul, map_sub, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f _ ((constantCoeff_faberFactor A x).trans hA), map_faberFactor]
theorem coeff_faberSeries_eval₂ (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) (x : S) (n : ℕ) :
    (faberSeries (PowerSeries.map f A) x).coeff n = (faberPolynomial A n).eval₂ f x := by
  let g : Polynomial R →+* S := Polynomial.eval₂RingHom f x
  have hg : g.comp Polynomial.C = f := by ext r; simp [g]
  have hc : (PowerSeries.map Polynomial.C A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  have h := map_faberSeries g (PowerSeries.map Polynomial.C A) Polynomial.X hc
  have hm : PowerSeries.map g (PowerSeries.map Polynomial.C A) = PowerSeries.map f A := by
    ext i
    rw [coeff_map, coeff_map, coeff_map, ← RingHom.comp_apply, hg]
  rw [hm] at h
  simpa [g, faberPolynomial, coeff_map] using (congrArg (PowerSeries.coeff n) h).symm
theorem coeff_faberSeries (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) (n : ℕ) :
    (faberSeries A x).coeff n = (faberPolynomial A n).eval x := by
  have hm : PowerSeries.map (RingHom.id R) A = A := by ext i; simp
  simpa [hm, Polynomial.eval₂_id] using coeff_faberSeries_eval₂ (RingHom.id R) A hA x n
@[simp] theorem faberPolynomial_zero (A : PowerSeries R) (hA : A.constantCoeff = 1) :
    faberPolynomial A 0 = 1 := by
  rw [faberPolynomial, coeff_zero_eq_constantCoeff_apply]
  simp [faberSeries, constantCoeff_map_series, hA]
theorem faberPolynomial_succ (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    faberPolynomial A (n + 1) = Polynomial.X * faberPolynomial A n +
      (Polynomial.C ((A - X * d⁄dX _ A).coeff (n + 1)) -
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (A.coeff (i + 1)) * faberPolynomial A (n - i)) := by
  let U := PowerSeries.map Polynomial.C A
  let F := faberSeries U Polynomial.X
  have hU : U.constantCoeff = 1 := by
    simp [U, constantCoeff_map_series, hA]
  have hF : faberFactor U Polynomial.X * F = U - X * d⁄dX _ U := by
    dsimp only [F, faberSeries]
    rw [mul_left_comm, mul_invOfUnit _ _ ((constantCoeff_faberFactor U _).trans hU), mul_one]
  have hh := congrArg (PowerSeries.coeff (n + 1)) hF
  have hCX : coeff (n + 1) ((C Polynomial.X * X) * F) = Polynomial.X * coeff n F := by
    rw [mul_assoc, coeff_C_mul, ← pow_one (X : PowerSeries (Polynomial R)), coeff_X_pow_mul]
  have hN : U - X * d⁄dX _ U = PowerSeries.map Polynomial.C (A - X * d⁄dX _ A) := by
    simp [U, map_derivative_series]
  simp only [faberFactor, sub_mul, map_sub, hCX, hN, coeff_map] at hh
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j F),
    Finset.sum_range_succ', Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, hU, one_mul] at hh
  simp only [Nat.add_sub_add_right, U, coeff_map] at hh
  change coeff (n + 1) F = Polynomial.X * coeff n F +
    (Polynomial.C ((A - X * d⁄dX _ A).coeff (n + 1)) -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (A.coeff (i + 1)) * coeff (n - i) F)
  rw [map_sub, map_sub, ← hh]
  abel
noncomputable def regularLogDerivative (A : PowerSeries R) : PowerSeries R :=
  X * d⁄dX _ A * A.invOfUnit 1
theorem map_regularLogDerivative (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (regularLogDerivative A) = regularLogDerivative (PowerSeries.map f A) := by
  simp only [regularLogDerivative, map_mul, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f A hA]
theorem regularLogDerivative_mul (A B : PowerSeries R)
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) :
    regularLogDerivative (A * B) = regularLogDerivative A + regularLogDerivative B := by
  have hc : (A * B).constantCoeff = 1 := by rw [map_mul, hA, hB, mul_one]
  have hinv : (A * B).invOfUnit 1 = A.invOfUnit 1 * B.invOfUnit 1 := by
    calc
      _ = (A * B).invOfUnit 1 * ((A * A.invOfUnit 1) * (B * B.invOfUnit 1)) := by
        rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, mul_one, mul_one]
      _ = ((A * B).invOfUnit 1 * (A * B)) * (A.invOfUnit 1 * B.invOfUnit 1) := by ac_rfl
      _ = _ := by rw [invOfUnit_mul _ _ hc, one_mul]
  rw [regularLogDerivative, Derivation.leibniz, hinv]
  simp only [smul_eq_mul, mul_add, add_mul]
  unfold regularLogDerivative
  calc
    _ = (A * A.invOfUnit 1) * (X * d⁄dX _ B * B.invOfUnit 1) +
        (B * B.invOfUnit 1) * (X * d⁄dX _ A * A.invOfUnit 1) := by ac_rfl
    _ = _ := by rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, one_mul, one_mul, add_comm]
theorem faberSeries_eq (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) :
    faberSeries A x = 1 - regularLogDerivative (faberFactor A x) := by
  have hf : faberFactor A x * (faberFactor A x).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ ((constantCoeff_faberFactor A x).trans hA)
  nth_rw 1 [← hf]
  simp only [faberSeries, regularLogDerivative, faberFactor, map_sub, Derivation.leibniz,
    derivative_C, derivative_X, smul_eq_mul, mul_zero, mul_one, add_zero]
  ring
theorem regularLogDerivative_prod {ι : Type*} (s : Finset ι) (B : ι → PowerSeries R)
    (h : ∀ i ∈ s, (B i).constantCoeff = 1) :
    regularLogDerivative (∏ i ∈ s, B i) = ∑ i ∈ s, regularLogDerivative (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [regularLogDerivative]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, regularLogDerivative_mul,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    · exact h a (Finset.mem_insert_self _ _)
    · rw [map_prod]
      exact Finset.prod_eq_one fun i hi => h i (Finset.mem_insert_of_mem hi)
theorem sum_faberSeries {ι : Type*} (s : Finset ι) (v : ι → R) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    (∑ i ∈ s, faberSeries A (v i)) =
      (s.card : PowerSeries R) - regularLogDerivative (∏ i ∈ s, faberFactor A (v i)) := by
  rw [regularLogDerivative_prod _ _ (fun i _ => (constantCoeff_faberFactor A (v i)).trans hA)]
  simp only [faberSeries_eq A hA, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
open scoped LaurentSeries
noncomputable def shiftedSeries (A : PowerSeries R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => A.coeff (n + k)
theorem shiftedSeries_zero (A : PowerSeries R) : shiftedSeries A 0 = A := by
  ext n
  simp [shiftedSeries]
theorem shiftedSeries_eq (A : PowerSeries R) (k : ℕ) :
    shiftedSeries A k = C (A.coeff k) + X * shiftedSeries A (k + 1) := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_C, ite_true, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul, add_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, shiftedSeries, coeff_mk, Nat.zero_add]
  | succ n =>
    rw [map_add, ← pow_one (X : PowerSeries R), coeff_X_pow_mul]
    simp [shiftedSeries, Nat.succ_add, Nat.add_assoc]
noncomputable def dividedDifference (A : PowerSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => if n = 0 then 1 else - X * shiftedSeries A (n + 1)
noncomputable abbrev poleMonomial : LaurentSeries R := HahnSeries.single (-1) 1
theorem pole_mul_ofPowerSeries_X :
    (poleMonomial : LaurentSeries R) * ((X : PowerSeries R) : LaurentSeries R) = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]
theorem constantCoeff_ofPowerSeries (x : R) :
    ((C x : PowerSeries R) : LaurentSeries R) = HahnSeries.C x := HahnSeries.ofPowerSeries_C x
theorem pole_mul_shiftedSeries (A : PowerSeries R) (k : ℕ) :
    (poleMonomial : LaurentSeries R) * (shiftedSeries A k : LaurentSeries R) =
      poleMonomial * HahnSeries.C (A.coeff k) + (shiftedSeries A (k + 1) : LaurentSeries R) := by
  nth_rw 1 [shiftedSeries_eq A k]
  rw [PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries, mul_add,
    ← mul_assoc, pole_mul_ofPowerSeries_X, one_mul]
theorem dividedDifference_factorization (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    faberFactor (PowerSeries.map HahnSeries.C A) (poleMonomial * (A : LaurentSeries R)) =
      faberFactor 1 poleMonomial *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (dividedDifference A) := by
  have h (k : ℕ) := pole_mul_shiftedSeries A k
  have hz := h 0
  rw [shiftedSeries_zero, coeff_zero_eq_constantCoeff_apply, hA, map_one, mul_one] at hz
  apply PowerSeries.ext
  intro n
  simp only [faberFactor, sub_mul, one_mul, map_sub, coeff_map, mul_assoc, coeff_C_mul]
  have hx := coeff_X_pow_mul' (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)
    (dividedDifference A)) 1 n
  rw [pow_one] at hx
  rw [hx, coeff_map, coeff_X]
  cases n with
  | zero => simp [dividedDifference, coeff_zero_eq_constantCoeff_apply, hA]
  | succ n =>
    cases n with
    | zero =>
      suffices HahnSeries.C (A.coeff 1) - poleMonomial * (A : LaurentSeries R) =
          -(HahnSeries.single 1 1 * (shiftedSeries A 2 : LaurentSeries R)) - poleMonomial by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [hz]
      have hs := congrArg (HahnSeries.ofPowerSeries ℤ R) (shiftedSeries_eq A 1)
      simp only [map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hs
      rw [hs]
      abel
    | succ n =>
      suffices HahnSeries.C (A.coeff (n + 2)) =
          -(((X : PowerSeries R) : LaurentSeries R) * (shiftedSeries A (n + 3) : LaurentSeries R)) +
            poleMonomial * (((X : PowerSeries R) : LaurentSeries R) *
              (shiftedSeries A (n + 2) : LaurentSeries R)) by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [← mul_assoc, pole_mul_ofPowerSeries_X, one_mul, shiftedSeries_eq A (n + 2),
        PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries]
      abel
theorem faberPolynomial_one (n : ℕ) :
    faberPolynomial (1 : PowerSeries R) n = Polynomial.X ^ n := by
  induction n with
  | zero => rw [pow_zero, faberPolynomial_zero _ (by simp)]
  | succ n ih =>
    rw [faberPolynomial_succ 1 (by simp), ih, pow_succ']
    simp [coeff_one]
theorem constCoeff_dividedDifference (A : PowerSeries R) :
    (dividedDifference A).constantCoeff = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, dividedDifference, -coeff_zero_eq_constantCoeff]
theorem map_constCoeff_dividedDifference (A : PowerSeries R) :
    PowerSeries.map (constantCoeff (R := R)) (dividedDifference A) = 1 := by
  ext n
  cases n <;> simp [dividedDifference]
theorem eval₂_faberPolynomial_polar (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (faberPolynomial A n).eval₂ HahnSeries.C
        (HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries R)) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  let D := dividedDifference A
  let j : LaurentSeries R := poleMonomial * (A : LaurentSeries R)
  let f := HahnSeries.ofPowerSeries ℤ R
  have hD : D.constantCoeff = 1 := constCoeff_dividedDifference A
  have hJ : (PowerSeries.map (HahnSeries.C (Γ := ℤ)) A).constantCoeff = (1 : LaurentSeries R) := by
    simp [constantCoeff_map_series, hA]
  have hmD : (PowerSeries.map f D).constantCoeff = 1 := by
    simp [constantCoeff_map_series, hD]
  have hs : faberSeries (PowerSeries.map HahnSeries.C A) j =
      faberSeries 1 poleMonomial - PowerSeries.map f (regularLogDerivative D) := by
    rw [faberSeries_eq _ hJ, dividedDifference_factorization A hA,
      regularLogDerivative_mul _ _ (by simp) hmD, ← map_regularLogDerivative f D hD,
      faberSeries_eq 1 (by simp), sub_add_eq_sub_sub]
  have hzero : PowerSeries.map (constantCoeff (R := R)) (regularLogDerivative D) = 0 := by
    rw [map_regularLogDerivative _ D hD, map_constCoeff_dividedDifference A]
    simp [regularLogDerivative]
  refine ⟨- (regularLogDerivative D).coeff n, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff n) hzero
    rw [coeff_map, map_zero] at h
    rw [map_neg, h, neg_zero]
  · change (faberPolynomial A n).eval₂ HahnSeries.C j =
      poleMonomial ^ n + f (- (regularLogDerivative D).coeff n)
    rw [← coeff_faberSeries_eval₂ (HahnSeries.C (Γ := ℤ)) A hA j n, hs, map_sub, coeff_map,
      coeff_faberSeries 1 (by simp), faberPolynomial_one, Polynomial.eval_pow,
      Polynomial.eval_X, map_neg, sub_eq_add_neg]
end CommRing
end NewmanParity
end P11

section P12
open PowerSeries
open scoped LaurentSeries
namespace NewmanParity
noncomputable def levelSixRegular (R : Type*) [CommRing R] : PowerSeries R :=
  etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 + 4 * X +
    81 * X ^ 2 * (etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4)
@[simp] theorem constantCoeff_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).constantCoeff = 1 := by
  simp [levelSixRegular]
@[simp] theorem map_levelSixRegular {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (levelSixRegular R) = levelSixRegular S := by
  simp only [levelSixRegular, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, map_etaRatio, map_etaRatioInv]
theorem coeff_one_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).coeff 1 = -1 := by
  have h' := PowerSeries.coeff_pentagonalSeries_pentagonal R (1 : ℤ)
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def]] at h'
  simpa [etaProduct] using h'
theorem coeff_one_etaRatio (R : Type*) [CommRing R] : (etaRatio R).coeff 1 = -1 := by
  let B := (etaProduct R).expand 3 (by decide)
  have hB : B.constantCoeff = 1 := by simp [B]
  have h1 : B.coeff 1 = 0 := by simp [B, coeff_expand]
  have h := congrArg (PowerSeries.coeff 1) (PowerSeries.invOfUnit_mul B 1 hB)
  rw [coeff_one_mul] at h
  simp [hB, h1] at h
  simp [etaRatio, ← show B = (etaProduct R).expand 3 (by decide) from rfl, coeff_one_mul,
    coeff_one_etaProduct, h, constantCoeff_invOfUnit]
@[simp] theorem coeff_one_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).coeff 1 = 0 := by
  have h₂ : ((etaRatio R).expand 2 (by decide)).coeff 1 = 0 := by
    simp [coeff_expand]
  have hlast (B : PowerSeries R) : (81 * X ^ 2 * B).coeff 1 = 0 := by
    rw [mul_assoc, coeff_one_mul, coeff_one_mul (X ^ 2), coeff_one_pow]
    simp
  simp [levelSixRegular, coeff_one_mul, coeff_one_pow, h₂,
    coeff_one_etaRatio, hlast, map_ofNat]
set_option maxHeartbeats 1200000 in
theorem levelSixJ_eq_single_mul_regular (R : Type*) [CommRing R] :
    levelSixJ R = HahnSeries.single (-1 : ℤ) 1 * (levelSixRegular R : LaurentSeries R) := by
  have h : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (X : PowerSeries R) = 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  simp only [levelSixJ, levelSixU, levelSixUInv, levelSixRegular, PowerSeries.coe_add,
    PowerSeries.coe_mul, PowerSeries.coe_pow, map_ofNat, mul_add]
  rw [show (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (4 * (X : PowerSeries R)) = 4 by
    rw [mul_left_comm, h, mul_one]]
  have h₂ : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) *
      ((X : PowerSeries R) : LaurentSeries R) ^ 2 = HahnSeries.single 1 1 := by
    rw [pow_two, ← mul_assoc, h, one_mul, HahnSeries.ofPowerSeries_X]
  congr 1
  rw [← h₂]
  ring
noncomputable def levelSixFaber (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  faberPolynomial (levelSixRegular R) n
theorem eval₂_levelSixFaber_polar (R : Type*) [CommRing R] (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (levelSixFaber R n).eval₂ HahnSeries.C (levelSixJ R) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  rw [levelSixJ_eq_single_mul_regular]
  exact eval₂_faberPolynomial_polar _ (constantCoeff_levelSixRegular R) n
end NewmanParity
end P12





section P17
open scoped LaurentSeries
namespace NewmanParity
section CommRing
variable (R : Type*) [CommRing R]
theorem support_eulerTheta_subset (f : LaurentSeries R) :
    (eulerTheta R f).support ⊆ f.support := by
  intro n hn
  simp only [HahnSeries.mem_support, coeff_eulerTheta] at hn ⊢
  exact right_ne_zero_of_mul hn
theorem eulerTheta_mul (f g : LaurentSeries R) :
    eulerTheta R (f * g) = f * eulerTheta R g + eulerTheta R f * g := by
  ext n
  rw [coeff_eulerTheta, HahnSeries.coeff_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_eulerTheta_subset R g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_eulerTheta_subset R f),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [coeff_eulerTheta, ← h, Int.cast_add]
  ring
noncomputable def eulerDerivation : Derivation R (LaurentSeries R) (LaurentSeries R) where
  toFun := eulerTheta R
  map_add' f g := by
    ext n
    simp [coeff_eulerTheta, mul_add]
  map_smul' r f := by
    rw [Algebra.smul_def r f, HahnSeries.algebraMap_apply' (Γ := ℤ),
      PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    ext n
    simp only [HahnSeries.C_apply, coeff_eulerTheta, HahnSeries.coeff_single_zero_mul,
      HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ac_rfl
  map_one_eq_zero' := by
    change eulerTheta R 1 = 0
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  leibniz' f g := by
    change eulerTheta R (f * g) = f * eulerTheta R g + g * eulerTheta R f
    rw [eulerTheta_mul, mul_comm (g : LaurentSeries R)]
@[simp] theorem eulerDerivation_apply (f : LaurentSeries R) :
    eulerDerivation R f = eulerTheta R f := by
  rw [eulerDerivation]
  rfl
theorem eulerTheta_aeval (P : Polynomial R) (f : LaurentSeries R) :
    eulerTheta R (Polynomial.aeval f P) =
      Polynomial.aeval f (Polynomial.derivative P) * eulerTheta R f := by
  simpa only [eulerDerivation_apply, smul_eq_mul] using (eulerDerivation R).map_aeval P f
theorem eulerTheta_eval₂ (P : Polynomial R) (f : LaurentSeries R) :
    eulerTheta R (P.eval₂ HahnSeries.C f) =
      P.derivative.eval₂ HahnSeries.C f * eulerTheta R f := by
  have hC : (algebraMap R (LaurentSeries R)) = HahnSeries.C := by
    ext r
    rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C]
  simpa only [Polynomial.aeval_def, hC] using eulerTheta_aeval R P f
end CommRing
theorem eulerTheta_pow_of_fixed {R : Type*} [CommRing R]
    {f : LaurentSeries R} (hf : eulerTheta R f = f) (n : ℕ) :
    eulerTheta R (f ^ n) = (n : LaurentSeries R) * f ^ n := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul, eulerDerivation_apply] using
      (eulerDerivation R).map_one_eq_zero
  | succ n ih =>
    rw [pow_succ, eulerTheta_mul, hf, ih, Nat.cast_succ]
    ring
theorem eulerTheta_eval₂_levelThreeT (P : Polynomial (ZMod 2)) :
    eulerTheta (ZMod 2) (P.eval₂ HahnSeries.C (levelThreeT (ZMod 2))) =
      (Polynomial.X * P.derivative).eval₂ HahnSeries.C (levelThreeT (ZMod 2)) := by
  rw [eulerTheta_eval₂, eulerTheta_levelThreeT_zmod_two, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, mul_comm]
theorem eulerTheta_eval₂_levelSixJ (P : Polynomial (ZMod 2)) :
    eulerTheta (ZMod 2) (P.eval₂ HahnSeries.C (levelSixJ (ZMod 2))) =
      levelSixJ (ZMod 2) * P.derivative.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) := by
  rw [eulerTheta_eval₂, eulerTheta_levelSixJ_zmod_two, mul_comm]
theorem logDerivative_levelThreeT_pow_mul_eval₂_levelSixJ (h : ℕ)
    (P : Polynomial (ZMod 2))
    (hP : P.eval₂ HahnSeries.C (levelSixJ (ZMod 2)) ≠ 0) :
    let t := levelThreeT (ZMod 2)
    let J := levelSixJ (ZMod 2)
    let f := t ^ h * P.eval₂ HahnSeries.C J
    eulerTheta (ZMod 2) f / f = (h : LaurentSeries (ZMod 2)) +
      J * P.derivative.eval₂ HahnSeries.C J / P.eval₂ HahnSeries.C J := by
  have ht : levelThreeT (ZMod 2) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (show (levelThreeT (ZMod 2)).coeff (-1) ≠ 0 by simp)
  dsimp only
  rw [eulerTheta_mul, eulerTheta_pow_of_fixed eulerTheta_levelThreeT_zmod_two,
    eulerTheta_eval₂_levelSixJ]
  field_simp
  ring
end NewmanParity
end P17

section P18
open PowerSeries
open scoped LaurentSeries
namespace NewmanParity
theorem eulerTheta_coe {R : Type*} [CommRing R] (A : PowerSeries R) :
    eulerTheta R (A : LaurentSeries R) = ((X * d⁄dX _ A : PowerSeries R) : LaurentSeries R) := by
  ext j
  by_cases hj : j < 0
  · rw [coeff_eulerTheta, PowerSeries.coeff_coe, if_pos hj, mul_zero,
      PowerSeries.coeff_coe, if_pos hj]
  · lift j to ℕ using le_of_not_gt hj
    rw [coeff_eulerTheta, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
    cases j with
    | zero => simp
    | succ j =>
        rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative]
        simp [mul_comm, Nat.cast_succ]
noncomputable abbrev polar {R : Type*} [CommRing R] (A : PowerSeries R) : LaurentSeries R :=
  HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries R)
end NewmanParity
end P18
namespace NewmanParity
open scoped Nat LaurentSeries
open Polynomial

theorem row_eq (A : PowerSeries (ZMod 2)) (n : ℕ) :
    (PowerSeries.map Polynomial.C (A - PowerSeries.X * PowerSeries.derivative _ A) *
    (PowerSeries.map Polynomial.C A - PowerSeries.C Polynomial.X * PowerSeries.X).invOfUnit 1).coeff n =
    faberPolynomial A n := by
  rw [map_sub,map_mul (PowerSeries.map Polynomial.C),PowerSeries.map_X,map_derivative_series]
  rfl

theorem reg2 : levelSixRegular (ZMod 2) =
    etaRatio (ZMod 2)^12 + PowerSeries.X^2 * etaRatioInv (ZMod 2)^12 := by
  let c : ZMod 2 →+* PowerSeries (ZMod 2) := PowerSeries.C
  have h4 : (4 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat c 4, show (4 : ZMod 2) = 0 by decide, map_zero]
  have h81 : (81 : PowerSeries (ZMod 2)) = 1 := by
    rw [← map_ofNat c 81, show (81 : ZMod 2) = 1 by decide, map_one]
  unfold levelSixRegular
  rw [h4,h81,zero_mul,add_zero,one_mul,← pow_two_eq_expand,← pow_two_eq_expand,
      ← pow_mul,← pow_mul,← pow_add,← pow_add]

variable {K : Type} [Field K] [CharP K 2]
theorem map_level_coeff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (m : ℕ) :
    f ((faberSeries (levelSixRegular R) x).coeff m) =
    (faberSeries (levelSixRegular S) (f x)).coeff m := by
  rw [← PowerSeries.coeff_map,map_faberSeries _ _ _ (constantCoeff_levelSixRegular R),
    map_levelSixRegular]

theorem eval_level_coeff (f : ZMod 2 →+* K) (x : K) (n : ℕ) :
    (levelSixFaber (ZMod 2) n).eval₂ f x =
    (faberSeries (levelSixRegular K) x).coeff n := by
  rw [levelSixFaber,← coeff_faberSeries_eval₂ f _ (constantCoeff_levelSixRegular _),map_levelSixRegular]

variable {I : Type} [Fintype I]

noncomputable def quad (a : K) : K[X] := X^2 + C a * X + 1
theorem quad_sep {a : K} (ha : a ≠ 0) : (quad a).Separable := by
  have hd : derivative (quad a) = C a := by
    have h : (2 : K[X]) = 0 := by
      rw [← map_ofNat C 2,show (2:K) = 0 from CharP.cast_eq_zero K 2,map_zero]
    simp [quad]
    exact (one_add_one_eq_two).trans h
  rw [separable_def,hd]
  exact ⟨0,C a⁻¹,by rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ ha,C_1]⟩

theorem quad_disj {a b : K} (h : a ≠ b) : IsCoprime (quad a) (quad b) := by
  let r := (X+C a)*C (b-a)⁻¹
  have hc : C (b-a)⁻¹ * (C b - C a) = 1 := by
    rw [← C_sub,← C_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), C_1]
  refine ⟨1+r, -r,?_⟩
  unfold quad r
  linear_combination -X*(X+C a)*hc

theorem quad_deg (a : K) : (quad a).natDegree = 2 := by
  simpa [quad] using (Polynomial.natDegree_quadratic (a:=(1:K)) (b:=a) (c:=1) one_ne_zero)

theorem descend (ι : ZMod 2 →+* K) (v : I → K) (e : Equiv.Perm I)
    (he : ∀ i, v (e i)=v i^2) : ∃ G : (ZMod 2)[X], G.map ι = ∏ i, quad (v i) := by
  classical
  let P := ∏ i, quad (v i)
  have hf : P.map (frobenius K 2) = P := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    apply Fintype.prod_equiv e
    intro i
    simp [quad,he,frobenius_def]
  have hc (n : ℕ) : ∃ a : ZMod 2, ι a = P.coeff n := by
    have h : P.coeff n ^ 2 = P.coeff n := by
      simpa only [Polynomial.coeff_map,frobenius_def] using congrArg (fun Q => Polynomial.coeff Q n) hf
    by_cases h0 : P.coeff n = 0
    · exact ⟨0,(map_zero ι).trans h0.symm⟩
    · refine ⟨1,(map_one ι).trans (mul_left_cancel₀ h0 ?_)⟩
      rw [mul_one,← pow_two,h]
  choose c hc using hc
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (c i) * X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hc]
  exact P.as_sum_range_C_mul_X_pow.symm

theorem good_poly [Nonempty I] (ι : ZMod 2 →+* K) (v : I → K)
    (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (G : (ZMod 2)[X]) (hg : G.map ι = ∏ i, quad (v i)) :
    G.Separable ∧ 0 < G.natDegree ∧ G.eval 0 ≠ 0 ∧ G.eval 1 ≠ 0 := by
  refine ⟨(separable_map ι).mp ?_,?_,?_,?_⟩
  · rw [hg]
    exact separable_prod (fun _ _ hij => quad_disj (hv.ne hij)) (fun i => quad_sep (hn i))
  · have hq (i : I) : quad (v i) ≠ 0 := fun h => by
      have hh := quad_deg (v i)
      rw [h,natDegree_zero] at hh
      omega
    rw [← natDegree_map ι,hg,Polynomial.natDegree_prod _ _ (fun i _ => hq i)]
    simp only [quad_deg, Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_pos Fintype.card_pos (by decide)
  · intro h
    have hh := congrArg (Polynomial.eval (ι 0)) hg
    rw [eval_map,eval₂_hom,h,map_zero] at hh
    simp [eval_prod,quad] at hh
  · intro h
    have hh := congrArg (Polynomial.eval (ι 1)) hg
    rw [eval_map,eval₂_hom,h,map_zero,map_one,eval_prod] at hh
    have hq (i : I) : (quad (v i)).eval 1 = v i := by
      simp only [quad,eval_add,eval_pow,eval_mul,eval_C,eval_X,eval_one,one_pow,mul_one]
      rw [add_comm (1:K) (v i),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    simp_rw [hq] at hh
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) hh.symm

theorem lambert_coeff_eq (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ZMod 2)) +
      (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0) = admissibilitySeries.coeff n := by
  have hmul : (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0) =
      ∑ d ∈ n.divisors.filter (fun d => 3 ∣ d), (d : ZMod 2) := by
    split
    · rename_i h
      obtain ⟨m,rfl⟩ := h
      rw [Nat.mul_div_cancel_left m (by decide : 0 < 3)]
      refine Finset.sum_bij' (fun d _ => 3*d) (fun d _ => d / 3) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Nat.mem_divisors] at hd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left _ hd.1,mul_ne_zero (by decide : 3 ≠ 0) hd.2⟩,dvd_mul_right _ _⟩
      · intro d hd
        obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
        obtain ⟨b,rfl⟩ := hd'
        simp only [Nat.mem_divisors,Nat.mul_div_cancel_left _ (by decide : 0 < 3),
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 3),ne_eq,mul_eq_zero] at hd ⊢
        exact ⟨hd.1,fun h => hd.2 (Or.inr h)⟩
      · exact fun d _ => Nat.mul_div_cancel_left _ (by decide : 0 < 3)
      · exact fun d hd => Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro d _
        rw [Nat.cast_mul, show ((3:ℕ):ZMod 2) = 1 by decide,one_mul]
    · rename_i hn
      rw [Finset.filter_eq_empty_iff.mpr (fun d hd h => hn (h.trans (Nat.dvd_of_mem_divisors hd))),
        Finset.sum_empty]
  rw [hmul,coeff_admissibilitySeries_eq_card,Finset.card_eq_sum_ones,Nat.cast_sum,
    Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [coprime_six_iff,Nat.cast_one]
  by_cases h : 3 ∣ d
  · simp [h,CharTwo.add_self_eq_zero]
  by_cases h' : 2 ∣ d
  · simp [h,h',(ZMod.natCast_eq_zero_iff d 2).mpr h']
  have hd : (d:ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d 2).mp h'
  simp [h,h',(by decide : ∀ a : ZMod 2, a ≠ 0 → a=1) _ hd]

theorem identify_t :
    ((PowerSeries.mk (fun n =>
      (∑ d ∈ n.divisors, (d : ZMod 2)) +
      (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0)) : PowerSeries (ZMod 2))
      : LaurentSeries (ZMod 2))⁻¹ - 1 = levelThreeT (ZMod 2) := by
  simp_rw [lambert_coeff_eq]
  have he : PowerSeries.mk (fun n => admissibilitySeries.coeff n) = admissibilitySeries := by
    ext n
    rw [PowerSeries.coeff_mk]
  rw [he,admissibilitySeries_eq_inv_one_add_levelThreeT,inv_inv,add_sub_cancel_left]

theorem ls_neg (x : LaurentSeries K) : -x = x := by
  ext n
  rw [HahnSeries.coeff_neg]
  exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)

theorem fact_laurent (a : K) :
    (faberFactor (levelSixRegular K) a : LaurentSeries K) =
      ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * (levelSixJ K + HahnSeries.C a) := by
  have h : ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * HahnSeries.single (-1 : ℤ) 1 = 1 := by
    rw [HahnSeries.ofPowerSeries_X,HahnSeries.single_mul_single]
    simp
  rw [faberFactor,PowerSeries.coe_sub,PowerSeries.coe_mul,PowerSeries.coe_C,
    sub_eq_add_neg,ls_neg,levelSixJ_eq_single_mul_regular,mul_add,← mul_assoc,h,one_mul,mul_comm _ (HahnSeries.C a)]

theorem quad_eval (a : K) (ht : levelThreeT K ≠ 0)
    (hJ : levelSixJ K = levelThreeT K + (levelThreeT K)⁻¹) :
    (quad a).eval₂ HahnSeries.C (levelThreeT K) = levelThreeT K * (levelSixJ K + HahnSeries.C a) := by
  rw [quad,eval₂_add,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,hJ,
    mul_add,mul_add,mul_inv_cancel₀ ht]
  ring

theorem theta_map (ι : ZMod 2 →+* K) (x : LaurentSeries (ZMod 2)) :
    mapLaurent ι (eulerTheta (ZMod 2) x) = eulerTheta K (mapLaurent ι x) := by
  ext n
  rw [coeff_mapLaurent,coeff_eulerTheta,coeff_eulerTheta,coeff_mapLaurent,map_mul,map_intCast]

theorem coe_log (A : PowerSeries K) (ha : A.constantCoeff = 1) (hz : (A : LaurentSeries K) ≠ 0) :
    (regularLogDerivative A : LaurentSeries K) =
      eulerTheta K (A : LaurentSeries K) / (A : LaurentSeries K) := by
  apply (eq_div_iff hz).mpr
  rw [regularLogDerivative,eulerTheta_coe,← PowerSeries.coe_mul,mul_assoc,
    PowerSeries.invOfUnit_mul _ _ ha,mul_one]

theorem log_pow (v B : LaurentSeries K) (hv : v ≠ 0) (hB : B ≠ 0)
    (hvθ : eulerTheta K v = v) (n : ℕ) :
    eulerTheta K (v ^ n * B) / (v ^ n * B) =
      (n : LaurentSeries K) + eulerTheta K B / B := by
  rw [eulerTheta_mul,eulerTheta_pow_of_fixed hvθ]
  field_simp
  ring

theorem faber_log_map (ι : ZMod 2 →+* K) (f : ℕ → ZMod 2) (hf : f 0 = 0) (v : I → K)
    (h : ∀ n : ℕ, 0 < n → ∑ i, (levelSixFaber (ZMod 2) n).eval₂ ι (v i) = ι (f n)) :
    PowerSeries.map ι (PowerSeries.mk f) =
    -regularLogDerivative (∏ i, faberFactor (levelSixRegular K) (v i)) := by
  ext n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp [hf,PowerSeries.coeff_zero_eq_constantCoeff_apply,regularLogDerivative]
  · rw [← h n (Nat.pos_of_ne_zero hn)]
    simp_rw [eval_level_coeff]
    rw [← map_sum,sum_faberSeries _ _ _ (constantCoeff_levelSixRegular K),map_sub,
      ← map_natCast (PowerSeries.C (R := K)),PowerSeries.coeff_C_of_ne_zero hn,zero_sub,map_neg]

theorem coe_prod_q (v : I → K) :
    ((∏ i, faberFactor (levelSixRegular K) (v i) : PowerSeries K) : LaurentSeries K) =
    ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ Fintype.card I *
      ∏ i, (levelSixJ K + HahnSeries.C (v i)) := by
  change HahnSeries.ofPowerSeries ℤ K _ = _
  rw [map_prod]
  change ∏ i, (faberFactor (levelSixRegular K) (v i) : LaurentSeries K) = _
  simp_rw [fact_laurent]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem eval_prod_t (ι : ZMod 2 →+* K) (v : I → K) (G : (ZMod 2)[X])
    (hg : G.map ι = ∏ i, quad (v i)) (ht : levelThreeT K ≠ 0) :
    mapLaurent ι (G.eval₂ HahnSeries.C (levelThreeT (ZMod 2))) =
      (levelThreeT K) ^ Fintype.card I * ∏ i, (levelSixJ K + HahnSeries.C (v i)) := by
  have hc : (mapLaurent ι).comp HahnSeries.C = HahnSeries.C.comp ι :=
    RingHom.ext (fun a => mapLaurent_single ι 0 a)
  have hJ : levelSixJ K = levelThreeT K + (levelThreeT K)⁻¹ := by
    simpa only [map_levelSixJ,map_levelThreeT,map_add,map_inv₀] using
      congrArg (mapLaurent ι) levelSixJ_zmod_two_eq_levelThreeT_add_inv
  rw [Polynomial.hom_eval₂,hc,map_levelThreeT,← eval₂_map,hg,eval₂_finsetProd]
  simp_rw [fun a => quad_eval a ht hJ]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem identity_log (ι : ZMod 2 →+* K) (v : I → K) (G : (ZMod 2)[X])
    (hg : G.map ι = ∏ i, quad (v i)) (f : ℕ → ZMod 2) (hf : f 0 = 0)
    (h : ∀ n : ℕ, 0 < n → ∑ i, (levelSixFaber (ZMod 2) n).eval₂ ι (v i) = ι (f n)) :
    ((PowerSeries.mk f : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) =
      (X * G.derivative).eval₂ HahnSeries.C (levelThreeT (ZMod 2)) /
        G.eval₂ HahnSeries.C (levelThreeT (ZMod 2)) := by
  let B := ∏ i, (levelSixJ K + HahnSeries.C (v i))
  let A := ∏ i, faberFactor (levelSixRegular K) (v i)
  let Q' := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  have hq : Q' ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero
    (show Q'.coeff 1 ≠ 0 by simp [Q',HahnSeries.ofPowerSeries_X])
  have hqθ : eulerTheta K Q' = Q' := by
    dsimp only [Q']; rw [eulerTheta_coe, PowerSeries.derivative_X,mul_one]
  have ht : levelThreeT K ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero
    (show (levelThreeT K).coeff (-1) ≠ 0 by simp)
  have htθ : eulerTheta K (levelThreeT K) = levelThreeT K := by
    simpa only [theta_map,map_levelThreeT] using congrArg (mapLaurent ι) eulerTheta_levelThreeT_zmod_two
  have ha : A.constantCoeff = 1 := by simp [A,map_prod]
  have hz : (A : LaurentSeries K) ≠ 0 := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ))
    rw [LaurentSeries.coeff_coe_powerSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply,ha]
    exact one_ne_zero
  have hb : B ≠ 0 := by
    intro he
    apply hz
    rw [show (A : LaurentSeries K) = Q'^Fintype.card I * B from coe_prod_q v,he,mul_zero]
  apply (mapLaurent ι).injective
  rw [mapLaurent_coe,faber_log_map ι f hf v h,PowerSeries.coe_neg,ls_neg,coe_log A ha hz,
    coe_prod_q,← eulerTheta_eval₂_levelThreeT,map_div₀,theta_map,eval_prod_t ι v G hg ht]
  exact (log_pow Q' B hq hb hqθ _).trans (log_pow (levelThreeT K) B ht hb htθ _).symm
end NewmanParity

open NewmanParity
open scoped Nat LaurentSeries

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1.H4 := by
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1.H4
  dsimp only
  rintro S hs f hf ⟨K,field,hK,v,e,inj,hv,h⟩
  letI : Field K := field
  letI : CharP K 2 := hK
  letI : Nonempty S := hs.to_subtype
  let ι := ZMod.castHom (dvd_refl 2) K
  obtain ⟨G,hg⟩ := descend ι v e (fun i => (hv i).2)
  obtain ⟨h1,h2,h3,h4⟩ := good_poly ι v inj (fun i => (hv i).1) G hg
  refine ⟨G,h1,h2,h3,h4,?_⟩
  have hm (n : ℕ) (hn : 0 < n) :
      ∑ i, (levelSixFaber (ZMod 2) n).eval₂ ι (v i) = ι (f n) := by
    rw [levelSixFaber,reg2,← row_eq]
    exact h n hn
  rw [identify_t]
  have hC : algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) = HahnSeries.C := by
    ext r
    rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C]
  simpa only [Polynomial.aeval_def,hC] using identity_log ι v G hg f hf hm
