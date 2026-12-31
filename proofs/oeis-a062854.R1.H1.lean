import OMAReductions.R_oeis_a062854_R1

namespace OMA.MultiplicationTableBound

open Finset OMA.S_oeis_a062854 OMA.R_oeis_a062854_R1

private def fresh (order multiplier : ℕ) : Bool :=
  (List.range' (multiplier + 1) (order - 1 - multiplier)).all
    fun divisor => decide (order * multiplier % divisor ≠ 0)

private def firstMultiplier (order : ℕ) : ℕ := if order ≤ 26 then 1 else 7 * order / 10 + 1

private def smallCount (order : ℕ) : ℕ :=
  ((Finset.Icc (firstMultiplier order) order).filter fun multiplier => fresh order multiplier).card

private theorem small_lower {order : ℕ} (positive : 0 < order) : smallCount order ≤ a order := by
  let table (bound : ℕ) := ((Finset.Icc 1 bound ×ˢ Finset.Icc 1 bound).image fun pair : ℕ × ℕ => pair.1 * pair.2)
  let multipliers := (Finset.Icc (firstMultiplier order) order).filter fun multiplier => fresh order multiplier
  have earlier : table (order - 1) ⊆ table order := by
    apply Finset.image_subset_image
    exact Finset.product_subset_product (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
      (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have subset : multipliers.image (fun multiplier => order * multiplier) ⊆ table order \ table (order - 1) := by
    rintro entry member
    obtain ⟨multiplier, hm, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨allowed, unused⟩ := Finset.mem_filter.mp hm
    obtain ⟨start, limit⟩ := Finset.mem_Icc.mp allowed
    have nonzero : 0 < multiplier := (show 1 ≤ firstMultiplier order by unfold firstMultiplier; split <;> omega).trans start
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(order, multiplier),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨positive, le_rfl⟩, Finset.mem_Icc.mpr ⟨nonzero, limit⟩⟩, rfl⟩, ?_⟩
    intro previous
    obtain ⟨⟨left, right⟩, pair, equal⟩ := Finset.mem_image.mp previous
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp pair
    have xl := (Finset.mem_Icc.mp hl).2
    have xr := (Finset.mem_Icc.mp hr).2
    change left * right = order * multiplier at equal
    have bigger : multiplier < left := by
      by_contra! smaller
      have impossible := (Nat.mul_le_mul_right right smaller).trans_lt
        (Nat.mul_lt_mul_of_pos_left (show right < order by omega) nonzero)
      rw [equal, Nat.mul_comm order multiplier] at impossible
      exact (lt_irrefl _) impossible
    have inside : left ∈ List.range' (multiplier + 1) (order - 1 - multiplier) :=
      List.mem_range'_1.mpr (by omega)
    have noDiv : order * multiplier % left ≠ 0 := of_decide_eq_true (List.all_eq_true.mp unused left inside)
    exact noDiv (Nat.mod_eq_zero_of_dvd ⟨right, equal.symm⟩)
  have card := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left positive eq),
    Finset.card_sdiff_of_subset earlier] at card
  exact card

set_option maxRecDepth 4000 in
private def smallExponents : List ℕ :=
  [101, 128, 148, 165, 179, 192, 202, 212, 221, 229, 236, 243, 250, 256, 261, 266, 271, 276, 281,
   285, 289, 293, 297, 300, 304, 307, 310, 314, 317, 320, 322, 325, 328, 330, 333, 335, 338, 340,
   342, 345, 347, 349, 351, 353, 355, 357, 359, 361, 363, 364, 366, 368, 370, 371, 373, 374, 376,
   378, 379, 381, 382, 384, 385, 386, 388, 389, 390, 392, 393, 394, 396, 397, 398, 399, 401, 402,
   403, 404, 405, 406, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 425, 426, 427, 427, 428, 429, 430, 431, 432, 433, 434, 434, 435, 436, 437, 438, 438,
   439, 440, 441, 442, 442, 443, 444, 445, 445, 446, 447, 448, 448, 449, 450, 450, 451, 452, 452,
   453, 454, 454, 455, 456, 456, 457, 458, 458, 459, 460, 460, 461, 462, 462, 463, 463, 464, 465,
   465, 466, 466, 467, 468, 468, 469, 469, 470, 470, 471, 472, 472, 473, 473, 474, 474, 475, 475,
   476, 476, 477, 477, 478, 478, 479, 479, 480, 481, 481, 482, 482, 483, 483, 483, 484, 484, 485,
   485, 486, 486, 487, 487, 488, 488, 489, 489, 490, 490, 491, 491, 491, 492, 492, 493, 493, 494,
   494, 495, 495, 495, 496, 496, 497, 497, 498, 498, 498]

private def primeExponents : List (ℕ × ℕ) :=
  [(223, 499), (227, 500), (233, 503), (246, 508), (259, 513), (273, 517), (289, 523),
   (306, 528), (315, 531), (334, 536), (349, 540), (363, 544), (377, 547), (391, 551),
   (412, 555), (433, 560), (461, 566), (497, 573), (529, 579), (565, 585), (596, 590),
   (633, 595), (683, 602), (750, 611), (814, 618), (877, 625), (955, 633), (1035, 640),
   (1130, 649), (1251, 658), (1369, 666), (1493, 674), (1650, 684), (1822, 693), (1997, 701),
   (2187, 710), (2399, 718), (2659, 728), (2909, 736), (3228, 746), (3547, 754), (3911, 763),
   (4321, 772), (4774, 782), (5259, 791)]

private def exponentAt (lower : ℕ) : ℕ :=
  if lower ≤ 222 then (smallExponents[lower - 3]?).getD 0 else (primeExponents.lookup lower).getD 0

private def margin (lower upper count : ℕ) : Bool :=
  let exponent := exponentAt lower
  decide (2 ^ exponent ≤ lower ^ 64 ∧ upper * 64000 < count * exponent * 693)

private theorem from_margin {order lower upper count : ℕ} (aboveTwo : 2 < order)
    (left : lower ≤ order) (right : order ≤ upper) (sufficient : count ≤ a order)
    (verified : margin lower upper count = true) : (order : ℝ) / Real.log order < a order := by
  let exponent := exponentAt lower
  have facts : 2 ^ exponent ≤ lower ^ 64 ∧ upper * 64000 < count * exponent * 693 := of_decide_eq_true verified
  have powers : 2 ^ exponent ≤ order ^ 64 := facts.1.trans (Nat.pow_le_pow_left left 64)
  have logPow := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ exponent)
    (show (2 : ℝ) ^ exponent ≤ (order : ℝ) ^ 64 by exact_mod_cast powers)
  rw [Real.log_pow, Real.log_pow] at logPow
  have logTwo : (693 : ℝ) / 1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have weaker := mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg exponent : (0 : ℝ) ≤ exponent)
  have dyadic : (exponent : ℝ) * 693 ≤ 64000 * Real.log order := by
    calc
      _ = ((exponent : ℝ) * (693 / 1000)) * 1000 := by ring
      _ ≤ (((64 : ℕ) : ℝ) * Real.log order) * 1000 :=
        mul_le_mul_of_nonneg_right (weaker.trans logPow) (by norm_num)
      _ = _ := by push_cast; ring
  have scale := mul_le_mul_of_nonneg_left dyadic (Nat.cast_nonneg count : (0 : ℝ) ≤ count)
  have arithmetic : (order : ℝ) * 64000 < (count : ℝ) * exponent * 693 := by
    exact_mod_cast (Nat.mul_le_mul_right 64000 right).trans_lt facts.2
  have positive := Real.log_pos (show (1 : ℝ) < order by exact_mod_cast (show 1 < order by omega))
  apply (div_lt_iff₀ positive).mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (show (count : ℝ) ≤ a order by exact_mod_cast sufficient) positive.le)
  nlinarith only [scale, arithmetic]

private def sieveModulus : ℕ := 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000

private theorem modulus_eq : sieveModulus = Nat.factorial 73 := by decide +kernel

private def screened (prime : ℕ) : Bool := if prime ≤ 73 then decide prime.Prime else
  decide (prime < 74 * 74 ∧ prime.Coprime sieveModulus)

private theorem prime_of_screened {prime : ℕ} (cert : screened prime = true) : prime.Prime := by
  unfold screened at cert
  split at cert
  · exact of_decide_eq_true cert
  · rename_i large
    have facts : prime < 74 * 74 ∧ prime.Coprime sieveModulus := of_decide_eq_true cert
    have root : prime.sqrt < 74 := Nat.sqrt_lt.mpr facts.1
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro divisor nontrivial bounded divides
    have mask : divisor ∣ sieveModulus := by
      rw [modulus_eq]
      exact Nat.dvd_factorial (by omega) (by omega)
    have common := Nat.dvd_gcd divides mask
    rw [show prime.gcd sieveModulus = 1 from facts.2] at common
    have tiny := Nat.le_of_dvd (by decide : 0 < 1) common
    omega

private def listed : List ℕ := (List.range' 2 5386).filter screened

private theorem listed_screened : listed.all screened = true :=
  List.all_eq_true.mpr fun _ hp => (List.mem_filter.mp hp).2

private theorem listed_distinct : listed.Nodup := (List.nodup_range' (s := 2) (n := 5386)).filter _

private def primeCount (lower upper : ℕ) : ℕ :=
  listed.countP fun prime => decide (upper.sqrt < prime ∧ prime ≤ lower)

private theorem prime_lower {order lower upper : ℕ} (positive : 0 < order)
    (left : lower ≤ order) (right : order ≤ upper) : primeCount lower upper ≤ a order := by
  unfold primeCount
  rw [← listed_distinct.card_eq_countP (P := fun prime => upper.sqrt < prime ∧ prime ≤ lower)]
  apply le_trans _ (large_prime_bound order positive)
  apply Finset.card_le_card
  intro prime member
  obtain ⟨inList, bigger, smaller⟩ := Finset.mem_filter.mp member
  have hp : prime.Prime := prime_of_screened (List.all_eq_true.mp listed_screened prime (List.mem_toFinset.mp inList))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.sqrt_le_sqrt right).trans_lt bigger, smaller.trans left⟩, hp⟩

private def chain (stop : ℕ) : ℕ → List ℕ → Bool
  | lower, [] => decide (stop < lower)
  | lower, upper :: rest => margin lower upper (primeCount lower upper) && chain stop (upper + 1) rest

private theorem from_chain {order stop : ℕ} (aboveTwo : 2 < order) (below : order ≤ stop)
    (bounds : List ℕ) (lower : ℕ) (start : lower ≤ order) (cert : chain stop lower bounds = true) :
    (order : ℝ) / Real.log order < a order := by
  induction bounds generalizing lower with
  | nil =>
    have tooLate : stop < lower := of_decide_eq_true cert
    omega
  | cons upper rest induction =>
    obtain ⟨now, later⟩ := Bool.and_eq_true_iff.mp cert
    by_cases within : order ≤ upper
    · exact from_margin aboveTwo start within (prime_lower (by omega) start within) now
    · exact induction (upper + 1) (by omega) later

private def cutoffs : List ℕ :=
  [226, 232, 245, 258, 272, 288, 305, 314, 333, 348, 362, 376, 390, 411, 432,
   460, 496, 528, 564, 595, 632, 682, 749, 813, 876, 954, 1034, 1129, 1250, 1368,
   1492, 1649, 1821, 1996, 2186, 2398, 2658, 2908, 3227, 3546, 3910, 4320, 4773, 5258, 5392]

set_option maxRecDepth 12000 in
private theorem small_verified : (List.range' 3 220).all (fun order => margin order order (smallCount order)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem chain_verified : chain 5392 223 cutoffs = true := by
  decide +kernel

theorem complete : OMA.R_oeis_a062854_R1.H1 := by
  intro order aboveTwo below
  by_cases small : order < 223
  · have member : order ∈ List.range' 3 220 := List.mem_range'_1.mpr (by omega)
    exact from_margin aboveTwo le_rfl le_rfl (small_lower (by omega)) (List.all_eq_true.mp small_verified order member)
  · exact from_chain aboveTwo (by omega) cutoffs 223 (by omega) chain_verified

end OMA.MultiplicationTableBound

theorem OMA.solution : OMA.R_oeis_a062854_R1.H1 := OMA.MultiplicationTableBound.complete

