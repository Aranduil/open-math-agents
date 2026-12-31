import OMAReductions.R_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Complete finite branch-cofactor exclusion 5 < k <= 25000 for MO 239499 same-branch tail d > 240.

Every k = 8 * j + 13 <= 24997 (3124 values) is eliminated by a kernel-checked certificate using:
- mod 25 and mod 4 prime factor obstructions;
- mod 9 obstructions via ord_13(2) = 12 or 3 | dr (forcing 3 | d);
- prime-order admissibility (badPrime);
- Wieferich / prime-square obstructions (lteBad and lte13);
- Aurifeuillean branch inheritance B_dr | B_d yielding missing small factors < 965,
  branch-5 conflicts, small-factor / Fermat compositeness of W = B_dr / gcd(B_dr, k)
  (with d <= dr <= 240 or small-modulus non-square obstruction for dr > 240),
  prime-W cross-order divisibility (primeWDiv, e.g. k = 21605),
  and the prime-W Zsigmondy size barrier for k in {557, 797, 5581}.
-/

namespace OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1_H1

private def powMod (a e m : ℕ) : ℕ :=
  if _ : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by omega

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with h0 hev
    · simp [h0]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

private def smallPrimes160 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def isPrimeLt25600 (r : ℕ) : Bool :=
  decide (2 ≤ r) && smallPrimes160.all (fun q => r == q || r % q != 0)

private theorem smallPrimes160_cover :
    ∀ j : Fin 160, j.val.Prime → j.val ∈ smallPrimes160 := by decide +kernel

private theorem isPrimeLt25600_sound {r : ℕ} (hlt : r < 25600) (h : isPrimeLt25600 r = true) :
    r.Prime := by
  unfold isPrimeLt25600 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hge2, hall⟩
  by_contra hnp
  set p := r.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpr : p ∣ r := Nat.minFac_dvd r
  have hpsq : p ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hp160 : p < 160 := by nlinarith
  have hmem : p ∈ smallPrimes160 := smallPrimes160_cover ⟨p, hp160⟩ hp
  rcases hall p hmem with heq | hndvd
  · exact hnp (heq ▸ hp)
  · exact hndvd (Nat.mod_eq_zero_of_dvd hpr)

private def aurBranch (d : ℕ) (isM : Bool) : ℕ :=
  if isM then 2 ^ d + 2 ^ ((d + 1) / 2) + 1 else 2 ^ d - 2 ^ ((d + 1) / 2) + 1

private def aurBranchMod (d : ℕ) (isM : Bool) (m : ℕ) : ℕ :=
  let t := (d + 1) / 2
  let p1 := powMod 2 d m
  let p2 := powMod 2 t m
  if isM then (p1 + p2 + 1) % m else (m + p1 - p2 + 1) % m

private theorem aurBranchMod_eq {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m) (isM : Bool) :
    aurBranchMod d isM m = aurBranch d isM % m := by
  dsimp only [aurBranchMod, aurBranch]
  rw [powMod_eq, powMod_eq]
  cases isM with
  | true =>
    simp only [↓reduceIte]
    have h1 := Nat.div_add_mod (2 ^ d) m
    have h2 := Nat.div_add_mod (2 ^ ((d + 1) / 2)) m
    have hmod : (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % m =
        (2 ^ d % m + 2 ^ ((d + 1) / 2) % m + 1) % m := by
      have : 2 ^ d + 2 ^ ((d + 1) / 2) + 1 =
          (2 ^ d % m + 2 ^ ((d + 1) / 2) % m + 1) + m * (2 ^ d / m + 2 ^ ((d + 1) / 2) / m) := by
        linarith
      rw [this, Nat.add_mul_mod_self_left]
    exact hmod.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlt2 : 2 ^ ((d + 1) / 2) % m < m := Nat.mod_lt _ hm
    have h1 := Nat.div_add_mod (2 ^ d) m
    have h2 := Nat.div_add_mod (2 ^ ((d + 1) / 2)) m
    have hle_m : 2 ^ ((d + 1) / 2) % m ≤ m + 2 ^ d % m := by omega
    have hdiv_ge : 2 ^ ((d + 1) / 2) / m ≤ 2 ^ d / m + 1 :=
      Nat.le_succ_of_le (Nat.div_le_div_right hle)
    have hsub : (m + 2 ^ d % m - 2 ^ ((d + 1) / 2) % m + 1) +
        m * (2 ^ d / m + 1 - 2 ^ ((d + 1) / 2) / m) =
        (2 ^ d - 2 ^ ((d + 1) / 2) + 1) + m * 2 := by
      zify [hle, hle_m, hdiv_ge]
      have h1z : (m : ℤ) * (2 ^ d / m : ℕ) + (2 ^ d % m : ℕ) = (2 ^ d : ℕ) := by exact_mod_cast h1
      have h2z : (m : ℤ) * (2 ^ ((d + 1) / 2) / m : ℕ) + (2 ^ ((d + 1) / 2) % m : ℕ) =
          (2 ^ ((d + 1) / 2) : ℕ) := by exact_mod_cast h2
      linarith
    have hmod := congrArg (· % m) hsub
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    exact hmod

private theorem aurBranch_mul {d : ℕ} (hd_odd : d % 2 = 1) :
    aurBranch d false * aurBranch d true = 4 ^ d + 1 := by
  unfold aurBranch
  simp only [Bool.false_eq_true, ↓reduceIte]
  set t := (d + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  zify [hle]
  have h4d : (4 : ℤ) ^ d = ((2 : ℤ) ^ d) ^ 2 := by
    rw [← pow_mul, show d * 2 = 2 * d by ring, pow_mul]; norm_num
  have h2t : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ d := by
    rw [← pow_mul, show t * 2 = d + 1 by omega, pow_succ]; ring
  nlinarith

private theorem aurBranch_odd {d : ℕ} (hd_odd : d % 2 = 1) (isM : Bool) :
    aurBranch d isM % 2 = 1 := by
  unfold aurBranch
  by_cases hd1 : d = 1
  · subst hd1; cases isM <;> decide
  · have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    have h2t : 2 ∣ 2 ^ ((d + 1) / 2) := dvd_pow_self 2 (by omega)
    obtain ⟨u, hu⟩ := h2d
    obtain ⟨v, hv⟩ := h2t
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    cases isM <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem aurBranch_coprime {d : ℕ} (hd_odd : d % 2 = 1) :
    Nat.Coprime (aurBranch d false) (aurBranch d true) := by
  set g := Nat.gcd (aurBranch d false) (aurBranch d true)
  have hgl : g ∣ aurBranch d false := Nat.gcd_dvd_left _ _
  have hgr : g ∣ aurBranch d true := Nat.gcd_dvd_right _ _
  have hdiff_eq : aurBranch d true - aurBranch d false = 2 ^ ((d + 1) / 2 + 1) := by
    unfold aurBranch
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [pow_succ]; omega
  have hgd : g ∣ 2 ^ ((d + 1) / 2 + 1) := by
    rw [← hdiff_eq]
    exact Nat.dvd_sub hgr hgl
  have hg_odd : ¬ 2 ∣ g := fun h2 => by
    have := Nat.mod_eq_zero_of_dvd (h2.trans hgl)
    have := aurBranch_odd hd_odd false
    omega
  have hcop2 : Nat.Coprime g (2 ^ ((d + 1) / 2 + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hg_odd).symm).pow_right _
  exact Nat.dvd_one.mp (hcop2.dvd_of_dvd_mul_right (by simpa using hgd))

private theorem aurBranch_bounds {d : ℕ} (hd3 : 3 ≤ d) (isM : Bool) :
    2 ^ (d - 1) < aurBranch d isM ∧ aurBranch d isM < 2 ^ (d + 1) := by
  unfold aurBranch
  have hle1 : 2 ^ ((d + 1) / 2) ≤ 2 ^ (d - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ', show d - 1 + 1 = d by omega]
  have h2d1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  have h4 : 4 ≤ 2 ^ (d - 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  cases isM with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h2d1, h2d]
    have hpos_t : 0 ≤ 2 ^ ((d + 1) / 2) := Nat.zero_le _
    omega
  | true =>
    simp only [↓reduceIte]
    rw [h2d1, h2d]
    have hpos_t : 0 ≤ 2 ^ ((d + 1) / 2) := Nat.zero_le _
    constructor <;> linarith only [hle1, h4, hpos_t]

private theorem aurBranch_z_eq {d : ℕ} (hd_odd : d % 2 = 1) (isM : Bool) :
    let x : ℤ := 2 ^ ((d - 1) / 2)
    let e : ℤ := if isM then 1 else -1
    (aurBranch d isM : ℤ) = 2 * x ^ 2 + 2 * e * x + 1 := by
  intro x e
  have h2x : 2 * x = (2 : ℤ) ^ ((d + 1) / 2) := by
    dsimp [x]; rw [mul_comm, ← pow_succ]; congr 1; omega
  have h2x2 : 2 * x ^ 2 = (2 : ℤ) ^ d := by
    dsimp [x]; rw [← pow_mul, mul_comm, ← pow_succ]; congr 1; omega
  unfold aurBranch
  cases isM with
  | true =>
    simp only [↓reduceIte, e]
    push_cast; rw [← h2x2, ← h2x]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, e]
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.cast_add, Nat.cast_sub hle]; push_cast
    rw [← h2x2, ← h2x]; ring

private theorem aurBranch_dvd_of_dvd_exact {d0 d : ℕ} (hd0_odd : d0 % 2 = 1) (hd_odd : d % 2 = 1)
    (hdvd : d0 ∣ d) (isM0 : Bool) :
    aurBranch d0 isM0 ∣
      aurBranch d (if (d / d0) % 8 = 1 ∨ (d / d0) % 8 = 7 then isM0 else !isM0) := by
  obtain ⟨s, rfl⟩ := hdvd
  have hd0_pos : 0 < d0 := by omega
  rw [Nat.mul_div_cancel_left s hd0_pos]
  have hs_odd : s % 2 = 1 := by
    by_contra h2
    have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2s d0)
    omega
  set j := s / 2
  have hs_eq : s = 2 * j + 1 := by omega
  set x : ℤ := 2 ^ ((d0 - 1) / 2)
  set y : ℤ := 2 ^ ((d0 * s - 1) / 2)
  set e : ℤ := if isM0 then 1 else -1
  have he2 : e ^ 2 = 1 := by dsimp [e]; cases isM0 <;> norm_num
  set M := aurBranch d0 isM0
  have hMz : (M : ℤ) = 2 * x ^ 2 + 2 * e * x + 1 := aurBranch_z_eq hd0_odd isM0
  have h2y_eq : 2 * y = (2 * x) * (2 * x ^ 2) ^ j := by
    dsimp [x, y]
    have h1 : (2 : ℤ) * (2 ^ ((d0 - 1) / 2)) ^ 2 = (2 : ℤ) ^ d0 := by
      rw [← pow_mul, mul_comm, ← pow_succ]; congr 1; omega
    rw [h1, ← pow_mul]
    have h2 : (2 : ℤ) * 2 ^ ((d0 - 1) / 2) = 2 ^ ((d0 - 1) / 2 + 1) := by
      rw [mul_comm, ← pow_succ]
    have h3 : (2 : ℤ) * 2 ^ ((d0 * s - 1) / 2) = 2 ^ ((d0 * s - 1) / 2 + 1) := by
      rw [mul_comm, ← pow_succ]
    rw [h2, h3, ← pow_add]
    congr 1
    have hd0_eq : d0 = 2 * ((d0 - 1) / 2) + 1 := by omega
    have hmul_eq : d0 * s = 2 * ((d0 - 1) / 2 + d0 * j) + 1 := by
      rw [hs_eq]
      calc d0 * (2 * j + 1) = 2 * (d0 * j) + d0 := by ring
        _ = 2 * (d0 * j) + (2 * ((d0 - 1) / 2) + 1) := by rw [← hd0_eq]
        _ = 2 * ((d0 - 1) / 2 + d0 * j) + 1 := by ring
    rw [hmul_eq]; omega
  have hsq_mod : (2 * x ^ 2) ^ 2 ≡ -1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * x ^ 2 - 2 * e * x + 1), ?_⟩
    rw [hMz]; linear_combination -4 * x ^ 2 * he2
  have h4_mod : (2 * x ^ 2) ^ 4 ≡ 1 [ZMOD (M : ℤ)] := by
    have h1 := hsq_mod.pow 2
    simpa [← pow_mul] using h1
  have hstep_mod : (2 * x ^ 2) ^ j ≡ (2 * x ^ 2) ^ (j % 4) [ZMOD (M : ℤ)] := by
    conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul]
    have hq := (h4_mod.pow (j / 4)).mul_right ((2 * x ^ 2) ^ (j % 4))
    simpa using hq
  have h2y_r : 2 * y ≡ (2 * x) * (2 * x ^ 2) ^ (j % 4) [ZMOD (M : ℤ)] := by
    rw [h2y_eq]; exact hstep_mod.mul_left (2 * x)
  have finish : ∀ (isM : Bool) (e' : ℤ),
      e' = (if isM then 1 else -1) →
      (M : ℤ) ∣ (2 * y) ^ 2 + 2 * e' * (2 * y) + 2 →
      M ∣ aurBranch (d0 * s) isM := by
    intro isM e' he' hdiv
    have htarget : (aurBranch (d0 * s) isM : ℤ) = 2 * y ^ 2 + 2 * e' * y + 1 := by
      rw [he']; exact aurBranch_z_eq hd_odd isM
    have h2mul : (M : ℤ) ∣ 2 * (aurBranch (d0 * s) isM : ℤ) := by
      have : 2 * (aurBranch (d0 * s) isM : ℤ) = (2 * y) ^ 2 + 2 * e' * (2 * y) + 2 := by
        rw [htarget]; ring
      rwa [this]
    have h2mul_nat : M ∣ 2 * aurBranch (d0 * s) isM := by exact_mod_cast h2mul
    have hcop2 : Nat.Coprime M 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
        have := Nat.mod_eq_zero_of_dvd h2
        have := aurBranch_odd hd0_odd isM0
        omega)).symm
    exact hcop2.dvd_of_dvd_mul_left h2mul_nat
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hr with h0 | h1 | h2 | h3
  · rw [if_pos (Or.inl (by omega))]
    rw [h0, pow_zero, mul_one] at h2y_r
    apply finish isM0 e rfl
    have hmod : (2 * y) ^ 2 + 2 * e * (2 * y) + 2 ≡ (2 * x) ^ 2 + 2 * e * (2 * x) + 2 [ZMOD (M : ℤ)] :=
      ((h2y_r.pow 2).add (h2y_r.mul_left (2 * e))).add_right 2
    have h0' : (M : ℤ) ∣ (2 * x) ^ 2 + 2 * e * (2 * x) + 2 := ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_neg (by omega)]
    rw [h1, pow_one] at h2y_r
    have hsimp : (2 * x) * (2 * x ^ 2) ≡ 2 * x + 2 * e [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(2 * x - 2 * e), ?_⟩
      rw [hMz]; linear_combination -4 * x * he2
    have h2y' := h2y_r.trans hsimp
    apply finish (!isM0) (-e) (by dsimp [e]; cases isM0 <;> rfl)
    have hmod : (2 * y) ^ 2 + 2 * (-e) * (2 * y) + 2 ≡
        (2 * x + 2 * e) ^ 2 + 2 * (-e) * (2 * x + 2 * e) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * (-e)))).add_right 2
    have h0' : (M : ℤ) ∣ (2 * x + 2 * e) ^ 2 + 2 * (-e) * (2 * x + 2 * e) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_neg (by omega)]
    rw [h2] at h2y_r
    have h2y' : 2 * y ≡ -(2 * x) [ZMOD (M : ℤ)] := by
      have := hsq_mod.mul_left (2 * x)
      exact h2y_r.trans (by simpa using this)
    apply finish (!isM0) (-e) (by dsimp [e]; cases isM0 <;> rfl)
    have hmod : (2 * y) ^ 2 + 2 * (-e) * (2 * y) + 2 ≡
        (-(2 * x)) ^ 2 + 2 * (-e) * (-(2 * x)) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * (-e)))).add_right 2
    have h0' : (M : ℤ) ∣ (-(2 * x)) ^ 2 + 2 * (-e) * (-(2 * x)) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_pos (Or.inr (by omega))]
    rw [h3] at h2y_r
    have hcube : (2 * x ^ 2) ^ 3 ≡ -(2 * x ^ 2) [ZMOD (M : ℤ)] := by
      have : (2 * x ^ 2) ^ 3 = (2 * x ^ 2) ^ 2 * (2 * x ^ 2) := by ring
      rw [this]
      simpa using hsq_mod.mul_right (2 * x ^ 2)
    have hsimp : (2 * x) * (-(2 * x ^ 2)) ≡ -(2 * x + 2 * e) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨2 * x - 2 * e, ?_⟩
      rw [hMz]; linear_combination 4 * x * he2
    have h2y' := (h2y_r.trans (hcube.mul_left (2 * x))).trans hsimp
    apply finish isM0 e rfl
    have hmod : (2 * y) ^ 2 + 2 * e * (2 * y) + 2 ≡
        (-(2 * x + 2 * e)) ^ 2 + 2 * e * (-(2 * x + 2 * e)) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * e))).add_right 2
    have h0' : (M : ℤ) ∣ (-(2 * x + 2 * e)) ^ 2 + 2 * e * (-(2 * x + 2 * e)) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))

private theorem exists_aurBranch_dvd {d0 d : ℕ} (hd0_odd : d0 % 2 = 1) (hd_odd : d % 2 = 1)
    (hdvd : d0 ∣ d) (isM : Bool) :
    ∃ isM0 : Bool, aurBranch d0 isM0 ∣ aurBranch d isM := by
  by_cases hcond : (d / d0) % 8 = 1 ∨ (d / d0) % 8 = 7
  · refine ⟨isM, ?_⟩
    simpa [hcond] using aurBranch_dvd_of_dvd_exact hd0_odd hd_odd hdvd isM
  · refine ⟨!isM, ?_⟩
    simpa [hcond] using aurBranch_dvd_of_dvd_exact hd0_odd hd_odd hdvd (!isM)

private theorem aurBranch_dvd_of_prime_dvd {d0 d r : ℕ} {isM0 isM : Bool}
    (hd0_odd : d0 % 2 = 1) (hd_odd : d % 2 = 1) (hdvd : d0 ∣ d)
    (hr : r.Prime) (hr0 : r ∣ aurBranch d0 isM0) (hr1 : r ∣ aurBranch d isM) :
    aurBranch d0 isM0 ∣ aurBranch d isM := by
  have hdiv := aurBranch_dvd_of_dvd_exact hd0_odd hd_odd hdvd isM0
  set isM' := if (d / d0) % 8 = 1 ∨ (d / d0) % 8 = 7 then isM0 else !isM0
  by_cases heq : isM' = isM
  · rwa [← heq]
  · exfalso
    have hcop := aurBranch_coprime hd_odd
    have hr' : r ∣ aurBranch d isM' := hr0.trans hdiv
    have hr_both : r ∣ aurBranch d false ∧ r ∣ aurBranch d true := by
      cases isM <;> cases isM' <;> simp_all
    have h1 : r ∣ 1 := hcop ▸ Nat.dvd_gcd hr_both.1 hr_both.2
    exact hr.not_dvd_one h1

private theorem exists_prime_mod4_three {m : ℕ} (hm : m % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ r % 4 = 3 ∧ r ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm2 : 2 ≤ m := by omega
    set r := m.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ m := Nat.minFac_dvd m
    have hr_odd : r % 2 = 1 := by
      by_contra h2
      have : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (this.trans hrd)
      omega
    by_cases hr3 : r % 4 = 3
    · exact ⟨r, hrp, hr3, hrd⟩
    · have hr1 : r % 4 = 1 := by omega
      set m' := m / r
      have hmul : r * m' = m := Nat.mul_div_cancel' hrd
      have hm'_lt : m' < m := by have := hrp.two_le; nlinarith
      have hm'3 : m' % 4 = 3 := by
        have h4 := congrArg (· % 4) hmul
        rw [Nat.mul_mod, hr1] at h4; omega
      obtain ⟨q, hqp, hq3, hqd⟩ := ih m' hm'_lt hm'3
      exact ⟨q, hqp, hq3, hqd.trans ⟨r, by rw [← hmul, mul_comm]⟩⟩

private theorem dvd_of_not_nine_dvd {g y : ℕ} (hnot9 : ¬ 9 ∣ g) (h3y : 3 ∣ y) (hd : g ∣ 3 * y) :
    g ∣ y := by
  by_cases h3g : 3 ∣ g
  · obtain ⟨g', rfl⟩ := h3g
    obtain ⟨y', rfl⟩ := h3y
    have hnot3 : ¬ 3 ∣ g' := fun ⟨t, ht⟩ => hnot9 ⟨t, by rw [ht]; ring⟩
    have hcop : Nat.Coprime g' 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
    have hg' : g' ∣ 3 * y' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    exact Nat.mul_dvd_mul_left 3 (hcop.dvd_of_dvd_mul_left hg')
  · have hcop : Nat.Coprime g 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3g).symm
    exact hcop.dvd_of_dvd_mul_left hd

private theorem gcd_dvd_of_bad_list {d g x : ℕ} {B : List ℕ}
    (hgd : g ∣ d) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ q : ℕ, q.Prime → q ∣ d → q = 3 ∨ q % 3 = 1)
    (hB : ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ x)))
    (hdvd : g ∣ x * B.prod) : g ∣ x := by
  induction B with
  | nil => simpa using hdvd
  | cons b bs ih =>
    simp only [List.prod_cons] at hdvd
    have hb := hB b (by simp)
    have hrew : x * (b * bs.prod) = b * (x * bs.prod) := by ring
    rw [hrew] at hdvd
    have hstep : g ∣ x * bs.prod := by
      rcases hb.2 with hmod2 | ⟨rfl, h3x⟩
      · have hnb : ¬ b ∣ d := fun hbd => by
          rcases hprim3 b hb.1 hbd with rfl | h1 <;> omega
        have hnbg : ¬ b ∣ g := fun hbg => hnb (hbg.trans hgd)
        exact ((hb.1.coprime_iff_not_dvd.mpr hnbg).symm).dvd_of_dvd_mul_left hdvd
      · exact dvd_of_not_nine_dvd (fun h9 => hnot9 (h9.trans hgd))
          (h3x.trans (dvd_mul_right x bs.prod)) hdvd
    exact ih (fun q hq => hB q (by simp [hq])) hstep

private theorem gcd_dvd_sgood {d r a s : ℕ} {B : List ℕ}
    (hd_odd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ q : ℕ, q.Prime → q ∣ d → q = 3 ∨ q % 3 = 1)
    (hfac : 2 ^ a * s * B.prod = r - 1)
    (hB : ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ s))) :
    Nat.gcd d (r - 1) ∣ s := by
  set g := Nat.gcd d (r - 1)
  have hgd : g ∣ d := Nat.gcd_dvd_left d (r - 1)
  have hgr : g ∣ 2 ^ a * (s * B.prod) := by
    rw [← mul_assoc, hfac]; exact Nat.gcd_dvd_right d (r - 1)
  have hg_odd : ¬ 2 ∣ g := fun h2 => by
    have := Nat.mod_eq_zero_of_dvd (h2.trans hgd); omega
  have hcop2 : Nat.Coprime g (2 ^ a) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hg_odd).symm).pow_right a
  exact gcd_dvd_of_bad_list hgd hnot9 hprim3 hB (hcop2.dvd_of_dvd_mul_left hgr)

private theorem powMod_four_eq_pred_of_gcd_dvd {d r t : ℕ}
    (hr : r.Prime) (hr4 : r % 4 = 1) (hrd : r ∣ 4 ^ d + 1)
    (ht_odd : t % 2 = 1) (hg : Nat.gcd d (r - 1) ∣ t) :
    powMod 4 t r = r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr5 : 5 ≤ r := by have := hr.two_le; omega
  have h4ne : (4 : ZMod r) ≠ 0 := by
    change ((4 : ℕ) : ZMod r) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 r).mp h)
    omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    omega
  have h4d : (4 : ZMod r) ^ d = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hrd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h4_2d : (4 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h4d]; norm_num
  have h4_r1 : (4 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4ne
  have ho_dvd : orderOf (4 : ZMod r) ∣ Nat.gcd (2 * d) (r - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4_2d) (orderOf_dvd_of_pow_eq_one h4_r1)
  have hgcd2 : Nat.gcd (2 * d) (r - 1) ∣ 2 * t := by
    have hr_even : r - 1 = 2 * ((r - 1) / 2) := by omega
    rw [hr_even, Nat.gcd_mul_left]
    apply Nat.mul_dvd_mul_left 2
    have hdiv : Nat.gcd d ((r - 1) / 2) ∣ Nat.gcd d (r - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ⟨2, by omega⟩)
    exact hdiv.trans hg
  have hsq : ((4 : ZMod r) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp (ho_dvd.trans hgcd2)
  have hne1 : (4 : ZMod r) ^ t ≠ 1 := by
    intro h1
    have hdt : ((4 : ZMod r) ^ d) ^ t = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
    rw [h4d, (Nat.odd_iff.mpr ht_odd).neg_one_pow] at hdt
    exact h2ne (by linear_combination -hdt)
  have hneg : (4 : ZMod r) ^ t = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr4t : r ∣ 4 ^ t + 1 := by
    apply (ZMod.natCast_eq_zero_iff (4 ^ t + 1) r).mp
    push_cast; rw [hneg, neg_add_cancel]
  rw [powMod_eq]
  have hmod0 : (4 ^ t + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hr4t
  have hlt : 4 ^ t % r < r := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod0
  by_contra hne
  have hsum_lt : 4 ^ t % r + 1 < r := by omega
  rw [Nat.mod_eq_of_lt hsum_lt] at hmod0
  omega

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hL : ∀ r ∈ L, r.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun s hs => hL s (by simp [hs])) h))

private theorem order_div_four_eq {r dr : ℕ} {Q : List ℕ}
    (hr : r.Prime) (hr4 : r % 4 = 1) (ho8 : orderOf (2 : ZMod r) % 8 = 4)
    (hdr_odd : dr % 2 = 1) (hQprod : Q.prod = dr) (hQp : ∀ q ∈ Q, q.Prime)
    (hpow : powMod 2 (2 * dr) r = r - 1)
    (hmin : ∀ q ∈ Q, powMod 2 (2 * (dr / q)) r ≠ r - 1) :
    orderOf (2 : ZMod r) / 4 = dr := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr5 : 5 ≤ r := by have := hr.two_le; omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    omega
  rw [powMod_eq] at hpow
  have hneg : (2 : ZMod r) ^ (2 * dr) = -1 := by
    have hdiv : r ∣ 2 ^ (2 * dr) + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hpow, Nat.mod_eq_of_lt (by omega : 1 < r),
        show r - 1 + 1 = r by omega, Nat.mod_self]
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 * dr) + 1) r).mpr hdiv
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  set o := orderOf (2 : ZMod r)
  have ho_eq : o = 4 * (o / 4) := by omega
  have ho_dvd : o ∣ 4 * dr := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * dr = 2 * dr * 2 by ring, pow_mul, hneg, neg_one_sq]
  have hd_dvd : o / 4 ∣ dr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (ho_eq ▸ ho_dvd)
  have hd_pos : 0 < o / 4 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hsq_o : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one (2 : ZMod r)
  have hne1_o : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h1
    have hd1 := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega) hd1
    omega
  have hneg_o : (2 : ZMod r) ^ (2 * (o / 4)) = -1 := (sq_eq_one_iff.mp hsq_o).resolve_left hne1_o
  by_contra hne
  have hlt : o / 4 < dr := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hne
  set m := dr / (o / 4)
  have hm_mul : (o / 4) * m = dr := Nat.mul_div_cancel' hd_dvd
  have hm2 : 2 ≤ m := by nlinarith
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqdr : q ∣ dr := hqm.trans ⟨o / 4, by rw [← hm_mul, mul_comm]⟩
  have hqmem : q ∈ Q := prime_mem_factors hq Q hQp (hQprod ▸ hqdr)
  have hdiv_q : (o / 4) * (m / q) = dr / q := by
    have h1 : q * ((o / 4) * (m / q)) = q * (dr / q) := by
      calc q * ((o / 4) * (m / q)) = (o / 4) * (q * (m / q)) := by ring
        _ = (o / 4) * m := by rw [Nat.mul_div_cancel' hqm]
        _ = dr := hm_mul
        _ = q * (dr / q) := (Nat.mul_div_cancel' hqdr).symm
    exact Nat.eq_of_mul_eq_mul_left hq.pos h1
  have hmq_odd : (m / q) % 2 = 1 := by
    by_contra h2
    have h2mq : 2 ∣ m / q := Nat.dvd_of_mod_eq_zero (by omega)
    have h2dr : 2 ∣ dr := (h2mq.trans (Nat.div_dvd_of_dvd hqm)).trans ⟨o / 4, by rw [← hm_mul, mul_comm]⟩
    have := Nat.mod_eq_zero_of_dvd h2dr
    omega
  have hneg_q : (2 : ZMod r) ^ (2 * (dr / q)) = -1 := by
    rw [← hdiv_q, show 2 * ((o / 4) * (m / q)) = 2 * (o / 4) * (m / q) by ring, pow_mul, hneg_o]
    exact (Nat.odd_iff.mpr hmq_odd).neg_one_pow
  have hdiv_r : r ∣ 2 ^ (2 * (dr / q)) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast; rw [hneg_q, neg_add_cancel]
  have hmod0 : (2 ^ (2 * (dr / q)) + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdiv_r
  have hlt_r : 2 ^ (2 * (dr / q)) % r < r := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod0
  have hpow_q : powMod 2 (2 * (dr / q)) r = r - 1 := by
    rw [powMod_eq]
    by_contra hne_q
    have hsum_lt : 2 ^ (2 * (dr / q)) % r + 1 < r := by omega
    rw [Nat.mod_eq_of_lt hsum_lt] at hmod0
    omega
  exact hmin q hqmem hpow_q

private theorem wieferich_of_sq_dvd {d r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hndvd : ¬ r ∣ d) (hsq : r * r ∣ 4 ^ d + 1) :
    powMod 4 (r - 1) (r * r) = 1 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hcop4 : Nat.Coprime 4 (r * r) := by
    have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega)
    have h4 : Nat.Coprime 4 r := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact h2.pow_left 2
    exact h4.mul_right h4
  have heuler : 4 ^ (r * (r - 1)) % (r * r) = 1 := by
    have htot : Nat.totient (r * r) = r * (r - 1) := by
      rw [show r * r = r ^ 2 by ring, Nat.totient_prime_pow hr (by decide)]
      ring
    have h1 := Nat.ModEq.pow_totient hcop4
    rw [htot] at h1
    change 4 ^ (r * (r - 1)) % (r * r) = 1 % (r * r) at h1
    rw [Nat.mod_eq_of_lt (by nlinarith : 1 < r * r)] at h1
    exact h1
  have hz4 : (4 : ZMod (r * r)) ^ d = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) (r * r)).mpr hsq
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2d : (4 : ZMod (r * r)) ^ (2 * d) = 1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hz4, neg_one_sq]
  have hr_phi : (4 : ZMod (r * r)) ^ (r * (r - 1)) = 1 := by
    have h1 : ((4 ^ (r * (r - 1)) % (r * r) : ℕ) : ZMod (r * r)) = (1 : ZMod (r * r)) := by
      rw [heuler]; norm_num
    have hdiv := Nat.div_add_mod (4 ^ (r * (r - 1))) (r * r)
    have hcast : ((4 ^ (r * (r - 1)) : ℕ) : ZMod (r * r)) =
        ((4 ^ (r * (r - 1)) % (r * r) : ℕ) : ZMod (r * r)) := by
      conv_lhs => rw [← hdiv]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    push_cast at hcast
    rw [hcast, h1]
  have ho_dvd : orderOf (4 : ZMod (r * r)) ∣ Nat.gcd (2 * d) (r * (r - 1)) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2d) (orderOf_dvd_of_pow_eq_one hr_phi)
  have hcop_r : Nat.Coprime (2 * d) r := by
    have h2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega)
    have hdr : Nat.Coprime d r := (hr.coprime_iff_not_dvd.mpr hndvd).symm
    exact h2r.mul_left hdr
  have hgcd_dvd : Nat.gcd (2 * d) (r * (r - 1)) ∣ r - 1 := by
    have hg_r : Nat.Coprime (Nat.gcd (2 * d) (r * (r - 1))) r :=
      hcop_r.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact hg_r.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have hpow1 : (4 : ZMod (r * r)) ^ (r - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (ho_dvd.trans hgcd_dvd)
  have hsub : r * r ∣ 4 ^ (r - 1) - 1 := by
    have h1le : 1 ≤ 4 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub h1le]; push_cast; rw [hpow1, sub_self]
  rw [powMod_eq]
  obtain ⟨u, hu⟩ := hsub
  have h1le : 1 ≤ 4 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
  have heq : 4 ^ (r - 1) = 1 + (r * r) * u := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith : 1 < r * r)]

private theorem not_prime_of_fermat3 {W : ℕ} (hW3 : 3 < W) (h : powMod 3 (W - 1) W ≠ 1) :
    ¬ W.Prime := by
  intro hWp
  let _ : Fact W.Prime := ⟨hWp⟩
  have h3ne : (3 : ZMod W) ≠ 0 := by
    change ((3 : ℕ) : ZMod W) ≠ 0
    intro h0
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 W).mp h0)
    omega
  have hflt : (3 : ZMod W) ^ (W - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3ne
  have h1le : 1 ≤ 3 ^ (W - 1) := Nat.one_le_pow _ _ (by decide)
  have hdiv : W ∣ 3 ^ (W - 1) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub h1le]; push_cast; rw [hflt, sub_self]
  obtain ⟨u, hu⟩ := hdiv
  have heq : 3 ^ (W - 1) = 1 + W * u := by omega
  apply h
  rw [powMod_eq, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < W)]

private theorem eq_pq_of_dvd_not_prime {p q W : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hW2 : 2 ≤ W) (hWnp : ¬ W.Prime) (hdvd : W ∣ p * q) : W = p * q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
  · omega
  · exfalso; exact hWnp (by simpa using hq)
  · exfalso; exact hWnp (by simpa using hp)
  · rfl

private theorem order_div_four_of_four_pow {r dr : ℕ} (hr : r.Prime) (h2 : 2 < r)
    (hdr_odd : dr % 2 = 1) (hdvd : r ∣ 4 ^ dr + 1) :
    4 ∣ orderOf (2 : ZMod r) ∧
      orderOf (2 : ZMod r) / 4 ∣ dr ∧
      r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ dr + 1) r).mpr hdvd
  push_cast at hz
  have hneg : (2 : ZMod r) ^ (2 * dr) = -1 := by
    have h4 : (4 : ZMod r) ^ dr = (2 : ZMod r) ^ (2 * dr) := by rw [pow_mul]; norm_num
    linear_combination hz - h4
  have h4dr : orderOf (2 : ZMod r) ∣ 4 * dr := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * dr = 2 * dr * 2 by ring, pow_mul, hneg, neg_one_sq]
  have hnot2dr : ¬ orderOf (2 : ZMod r) ∣ 2 * dr := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg] at h1
    exact h2ne (by linear_combination -h1)
  set o := orderOf (2 : ZMod r)
  have h4o : 4 ∣ o := by
    by_contra hnot4
    have hcase : o % 2 = 1 ∨ o % 4 = 2 := by omega
    rcases hcase with hodd | h2o
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
      exact hnot2dr (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * dr = 2 * (2 * dr) by ring] at h4dr))
    · obtain ⟨u, hu⟩ : ∃ u, o = 2 * u := ⟨o / 2, by omega⟩
      have hu_odd : u % 2 = 1 := by omega
      have hu_dvd : u ∣ 2 * dr := by
        rw [hu, show 4 * dr = 2 * (2 * dr) by ring] at h4dr
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4dr
      have hcop : Nat.Coprime u 2 :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
      exact hnot2dr (hu ▸ Nat.mul_dvd_mul_left 2 (hcop.dvd_of_dvd_mul_left hu_dvd))
  have ho_eq : o = 4 * (o / 4) := by omega
  have hd_dvd : o / 4 ∣ dr := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) (ho_eq ▸ h4dr)
  have ho_pos : 0 < o := by
    by_contra h0
    have : o = 0 := by omega
    rw [this] at h4dr
    have := Nat.eq_zero_of_zero_dvd h4dr
    omega
  have hsq : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one (2 : ZMod r)
  have hne1 : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h1
    have hd1 := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega) hd1
    omega
  have hneg' : (2 : ZMod r) ^ (2 * (o / 4)) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr4 : r ∣ 4 ^ (o / 4) + 1 := by
    apply (ZMod.natCast_eq_zero_iff (4 ^ (o / 4) + 1) r).mp
    push_cast
    have h4 : (4 : ZMod r) ^ (o / 4) = (2 : ZMod r) ^ (2 * (o / 4)) := by rw [pow_mul]; norm_num
    rw [h4, hneg', neg_add_cancel]
  exact ⟨h4o, hd_dvd, hr4⟩

private theorem W_comp_le240_false {d dr p q k W : ℕ} {isM0 : Bool}
    (hd240 : 240 < d) (hdr_odd : dr % 2 = 1) (hdr240 : dr ≤ 240)
    (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hplt : p < q)
    (hlcm : Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d)
    (hB_dvd : aurBranch dr isM0 ∣ (p * q) * k)
    (hW_eq : W = aurBranch dr isM0 / Nat.gcd (aurBranch dr isM0) k)
    (hW2 : 2 ≤ W) (hWnp : ¬ W.Prime) : False := by
  set B0 := aurBranch dr isM0
  set g := Nat.gcd B0 k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right B0 (by
    by_contra hk0
    have : k = 0 := by omega
    dsimp only [g] at hW_eq
    rw [this, Nat.gcd_zero_right] at hW_eq
    have hB0_pos : 0 < B0 := by have := aurBranch_odd hdr_odd isM0; omega
    rw [Nat.div_self hB0_pos] at hW_eq
    omega)
  have hcop : Nat.Coprime (B0 / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hW_dvd_mul : W ∣ (p * q) * (k / g) := by
    have h1 : g * W ∣ g * ((p * q) * (k / g)) := by
      rw [hW_eq, Nat.mul_div_cancel' (Nat.gcd_dvd_left B0 k)]
      have : g * ((p * q) * (k / g)) = (p * q) * (g * (k / g)) := by ring
      rw [this, Nat.mul_div_cancel' (Nat.gcd_dvd_right B0 k)]
      exact hB_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos h1
  have hW_dvd_pq : W ∣ p * q := (hW_eq ▸ hcop).dvd_of_dvd_mul_right hW_dvd_mul
  have hW_pq : W = p * q := eq_pq_of_dvd_not_prime hp hq hW2 hWnp hW_dvd_pq
  have hW_B0 : W ∣ B0 := by rw [hW_eq]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left B0 k)
  have hB0_4 : B0 ∣ 4 ^ dr + 1 := by
    cases isM0
    · exact ⟨aurBranch dr true, (aurBranch_mul hdr_odd).symm⟩
    · exact ⟨aurBranch dr false, by rw [mul_comm]; exact (aurBranch_mul hdr_odd).symm⟩
  have hp4 : p ∣ 4 ^ dr + 1 := ((dvd_mul_right p q).trans (hW_pq ▸ hW_B0)).trans hB0_4
  have hq4 : q ∣ 4 ^ dr + 1 := ((dvd_mul_left q p).trans (hW_pq ▸ hW_B0)).trans hB0_4
  have hdp := (order_div_four_of_four_pow hp (by omega) hdr_odd hp4).2.1
  have hdq := (order_div_four_of_four_pow hq (by omega) hdr_odd hq4).2.1
  have hd_dvd_dr : d ∣ dr := hlcm ▸ Nat.lcm_dvd hdp hdq
  have hd_le : d ≤ dr := Nat.le_of_dvd (by omega) hd_dvd_dr
  omega

private theorem W_zsig_false {d dr p q k B W : ℕ} {isM0 isM : Bool}
    (hd240 : 240 < d) (hd_odd : d % 2 = 1) (hdr_p : dr.Prime) (hdr3 : 3 ≤ dr) (hdr240 : dr ≤ 240)
    (hdr_d : dr ∣ d) (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hplt : p < q)
    (hpq5 : (p * q) % 5 = 3 ∨ (p * q) % 5 = 4)
    (h4dp : 4 * d ∣ p - 1) (h4dq : 4 * d ∣ q - 1)
    (hlcm : Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d)
    (hB_def : B = aurBranch d isM) (hB_eq : (p * q) * k = B)
    (hB0_dvd : aurBranch dr isM0 ∣ B)
    (hnot5k : ¬ 5 ∣ k) (hk_dvd : k ∣ aurBranch dr isM0)
    (hW_eq : W = aurBranch dr isM0 / k) (hW2 : 2 ≤ W)
    (hrem : ((W - 1) / (4 * dr)) % dr ≠ 0) : False := by
  have hdr_odd : dr % 2 = 1 := Nat.odd_iff.mp (hdr_p.odd_of_ne_two (by omega))
  set B0 := aurBranch dr isM0
  have hB0_eq : k * W = B0 := by rw [hW_eq]; exact Nat.mul_div_cancel' hk_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, zero_mul] at hB0_eq
    have := aurBranch_odd hdr_odd isM0; omega
  have hW_dvd_pq : W ∣ p * q := by
    have h1 : k * W ∣ k * (p * q) := by
      rw [hB0_eq, mul_comm k (p * q), hB_eq]; exact hB0_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hk_pos h1
  by_cases hWp : W.Prime
  · have hW_or : W = p ∨ W = q := by
      rcases hWp.dvd_mul.mp hW_dvd_pq with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hWp hp).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hWp hq).mp h)
    have h4dW : 4 * d ∣ W - 1 := by
      rcases hW_or with hWp_eq | hWq_eq
      · exact hWp_eq ▸ h4dp
      · exact hWq_eq ▸ h4dq
    obtain ⟨q', hq'_p, hpq_eq⟩ : ∃ q' : ℕ, q'.Prime ∧ p * q = W * q' := by
      rcases hW_or with hWp_eq | hWq_eq
      · exact ⟨q, hq, hWp_eq ▸ rfl⟩
      · exact ⟨p, hp, hWq_eq ▸ mul_comm p q⟩
    have hB_factor : B = B0 * q' := by
      rw [← hB_eq, hpq_eq, ← hB0_eq]; ring
    obtain ⟨s, hs_eq⟩ := hdr_d
    have hs_odd : s % 2 = 1 := by
      by_contra h2
      have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (hs_eq ▸ dvd_mul_of_dvd_right h2s dr)
      omega
    have hs_ge3 : 3 ≤ s := by
      by_contra hlt
      have hs1 : s = 1 := by omega
      rw [hs1, mul_one] at hs_eq
      omega
    by_cases hdr_s : dr ∣ s
    · obtain ⟨t, ht⟩ := hdr_s
      have h4dr2 : 4 * dr * dr ∣ W - 1 := by
        have : 4 * dr * dr ∣ 4 * d := ⟨t, by rw [hs_eq, ht]; ring⟩
        exact this.trans h4dW
      obtain ⟨u, hu⟩ := h4dr2
      have hdiv_eq : (W - 1) / (4 * dr) = dr * u := by
        rw [show W - 1 = (4 * dr) * (dr * u) by rw [hu]; ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv_eq] at hrem
      exact hrem (Nat.mul_mod_right dr u)
    · have hcop_ds : Nat.Coprime dr s := hdr_p.coprime_iff_not_dvd.mpr hdr_s
      obtain ⟨isMs, hBs_dvd⟩ := exists_aurBranch_dvd hs_odd hd_odd ⟨dr, by rw [mul_comm, hs_eq]⟩ isM
      set Bs := aurBranch s isMs
      rw [← hB_def] at hBs_dvd
      have hcop_B : Nat.Coprime B0 Bs := by
        by_contra hncop
        set g := Nat.gcd B0 Bs
        have hg2 : 2 ≤ g := by
          have hg0 : g ≠ 0 := by
            intro h0
            have hB0_0 : B0 = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
            have := aurBranch_odd hdr_odd isM0; omega
          have hg1 : g ≠ 1 := hncop
          omega
        set w := g.minFac
        have hw : w.Prime := Nat.minFac_prime (by omega)
        have hwg : w ∣ g := Nat.minFac_dvd g
        have hwB0 : w ∣ B0 := hwg.trans (Nat.gcd_dvd_left _ _)
        have hwBs : w ∣ Bs := hwg.trans (Nat.gcd_dvd_right _ _)
        have hw_ne2 : w ≠ 2 := by
          intro hw2
          rw [hw2] at hwB0
          have := Nat.mod_eq_zero_of_dvd hwB0
          have := aurBranch_odd hdr_odd isM0; omega
        have hw2 : 2 < w := by have := hw.two_le; omega
        have hB0_4 : B0 ∣ 4 ^ dr + 1 := by
          cases isM0
          · exact ⟨aurBranch dr true, (aurBranch_mul hdr_odd).symm⟩
          · exact ⟨aurBranch dr false, by rw [mul_comm]; exact (aurBranch_mul hdr_odd).symm⟩
        have hBs_4 : Bs ∣ 4 ^ s + 1 := by
          cases isMs
          · exact ⟨aurBranch s true, (aurBranch_mul hs_odd).symm⟩
          · exact ⟨aurBranch s false, by rw [mul_comm]; exact (aurBranch_mul hs_odd).symm⟩
        obtain ⟨_, hd_dr, hw4⟩ := order_div_four_of_four_pow hw hw2 hdr_odd (hwB0.trans hB0_4)
        obtain ⟨_, hd_s, _⟩ := order_div_four_of_four_pow hw hw2 hs_odd (hwBs.trans hBs_4)
        have hd1 : orderOf (2 : ZMod w) / 4 = 1 := by
          have h1 : orderOf (2 : ZMod w) / 4 ∣ Nat.gcd dr s := Nat.dvd_gcd hd_dr hd_s
          rw [hcop_ds] at h1
          exact Nat.dvd_one.mp h1
        rw [hd1] at hw4
        have hw5 : w = 5 :=
          (Nat.prime_dvd_prime_iff_eq hw (by decide : Nat.Prime 5)).mp (by simpa using hw4)
        have h5B0 : 5 ∣ B0 := hw5 ▸ hwB0
        have h5B : 5 ∣ (p * q) * k := hB_eq ▸ h5B0.trans hB0_dvd
        have hcop5 : Nat.Coprime 5 (p * q) :=
          (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h5 => by
            have := Nat.mod_eq_zero_of_dvd h5; omega)
        exact hnot5k (hcop5.dvd_of_dvd_mul_left h5B)
      have hmul_dvd : B0 * Bs ∣ B0 * q' := hB_factor ▸ hcop_B.mul_dvd_of_dvd_of_dvd hB0_dvd hBs_dvd
      have hB0_pos : 0 < B0 := by have := aurBranch_odd hdr_odd isM0; omega
      have hBs_dvd_q' : Bs ∣ q' := Nat.dvd_of_mul_dvd_mul_left hB0_pos hmul_dvd
      have hBs_bounds := aurBranch_bounds hs_ge3 isMs
      have hB0_bounds := aurBranch_bounds hdr3 isM0
      have hB_bounds := aurBranch_bounds (by omega : 3 ≤ d) isM
      have hBs_ge2 : 2 ≤ Bs := by
        have : 4 ≤ 2 ^ (s - 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hBs_eq_q' : Bs = q' := ((Nat.dvd_prime hq'_p).mp hBs_dvd_q').resolve_left (by omega)
      have hB_eq_mul : B = B0 * Bs := hBs_eq_q' ▸ hB_factor
      have hlt_prod : B0 * Bs < 2 ^ (dr + s + 2) := by
        calc B0 * Bs < 2 ^ (dr + 1) * 2 ^ (s + 1) := Nat.mul_lt_mul'' hB0_bounds.2 hBs_bounds.2
          _ = 2 ^ (dr + s + 2) := by rw [← pow_add]; congr 1; ring
      have hexp_le : dr + s + 2 ≤ d - 1 := by
        rw [hs_eq]
        have h1 : dr * 3 ≤ dr * s := Nat.mul_le_mul_left dr hs_ge3
        have h2 : 3 * s ≤ dr * s := Nat.mul_le_mul_right s hdr3
        omega
      have hpow_le : 2 ^ (dr + s + 2) ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
      rw [← hB_def] at hB_bounds
      omega
  · exact W_comp_le240_false hd240 hdr_odd hdr240 hp hq hp965 hplt hlcm
      (hB_eq ▸ hB0_dvd) (by rw [hW_eq, Nat.gcd_eq_right hk_dvd]) hW2 hWp

private inductive KCert
  | mod25 : KCert
  | mod4Three (r : ℕ) : KCert
  | mod9_13 : KCert
  | mod9_3div (r dr : ℕ) (isM : Bool) (Q : List ℕ) : KCert
  | badPrime (r a s : ℕ) (B : List ℕ) : KCert
  | lteBad (r : ℕ) : KCert
  | lte13 : KCert
  | missingSmall (r dr : ℕ) (isM : Bool) (Q : List ℕ) (r2 : ℕ) : KCert
  | branch5Conflict (r dr : ℕ) (isM : Bool) (Q : List ℕ) : KCert
  | smallFacLe (r dr : ℕ) (isM : Bool) (Q : List ℕ) (f : ℕ) : KCert
  | smallFacGt (r dr : ℕ) (isM : Bool) (Q : List ℕ) (f M : ℕ) : KCert
  | fermatLe (r dr : ℕ) (isM : Bool) (Q : List ℕ) : KCert
  | fermatGt (r dr : ℕ) (isM : Bool) (Q : List ℕ) (M : ℕ) : KCert
  | primeWDiv (r dr : ℕ) (isM : Bool) (Q : List ℕ) (r2 dr2 : ℕ) (isM2 : Bool) (Q2 : List ℕ) : KCert
  | zsig (r dr : ℕ) (isM : Bool) : KCert

private def checkBadList (s : ℕ) (B : List ℕ) : Bool :=
  B.all (fun b => decide (b < 25600) && isPrimeLt25600 b && (b % 3 == 2 || (b == 3 && s % 3 == 0)))

private def checkPrimeList (Q : List ℕ) : Bool :=
  Q.all (fun q => decide (q < 25600) && isPrimeLt25600 q)

private def checkExactOrder (k r dr : ℕ) (isM : Bool) (Q : List ℕ) : Bool :=
  decide (r < 25600) && isPrimeLt25600 r && (r % 4 == 1) && (k % r == 0) &&
  decide (3 ≤ dr) && (dr % 2 == 1) && (Q.prod == dr) && checkPrimeList Q &&
  (powMod 2 (2 * dr) r == r - 1) &&
  Q.all (fun q => powMod 2 (2 * (dr / q)) r != r - 1) &&
  (aurBranchMod dr isM r == 0)

private def checkNoSqMod (k dr : ℕ) (isM : Bool) (M : ℕ) : Bool :=
  decide (0 < M) &&
  let bmod := aurBranchMod dr isM M
  (List.range M).all (fun x => (k * (4 + x * x)) % M != bmod)

private def checkCert (k : ℕ) : KCert → Bool
  | .mod25 => k % 25 == 0
  | .mod4Three r => decide (0 < r) && (k % r == 0) && (r % 4 == 3)
  | .mod9_13 => (k % 13 == 0) && (k % 9 != 1) && (k % 9 != 8)
  | .mod9_3div r dr isM Q =>
      checkExactOrder k r dr isM Q && (dr % 3 == 0) && (k % 9 != 1) && (k % 9 != 8)
  | .badPrime r a s B =>
      decide (r < 25600) && isPrimeLt25600 r && (r % 4 == 1) && (k % r == 0) &&
      (2 ^ a * s * B.prod == r - 1) && (s % 2 == 1) && checkBadList s B &&
      (powMod 4 s r != r - 1)
  | .lteBad r =>
      decide (2 < r) && decide (r < 25600) && isPrimeLt25600 r && (r % 3 == 2) &&
      (k % (r * r) == 0) && (powMod 4 (r - 1) (r * r) != 1)
  | .lte13 => (k % 169 == 0) && (k % 53 != 0) && (k % 1613 != 0)
  | .missingSmall r dr isM Q r2 =>
      checkExactOrder k r dr isM Q &&
      decide (r2 < 965) && isPrimeLt25600 r2 && (aurBranchMod dr isM r2 == 0) && (k % r2 != 0)
  | .branch5Conflict r dr isM Q =>
      checkExactOrder k r dr isM Q && (k % 5 == 0) && (aurBranchMod dr isM 5 != 0)
  | .smallFacLe r dr isM Q f =>
      checkExactOrder k r dr isM Q && decide (dr ≤ 240) &&
      (aurBranchMod dr isM k == 0) && decide (1 < f) && (Nat.gcd f k == 1) &&
      decide (f * k < 2 ^ (min (dr - 1) 48)) && (aurBranchMod dr isM f == 0)
  | .smallFacGt r dr isM Q f M =>
      checkExactOrder k r dr isM Q && decide (240 < dr) &&
      (aurBranchMod dr isM k == 0) && decide (1 < f) && (Nat.gcd f k == 1) &&
      decide (f * k < 2 ^ (min (dr - 1) 48)) && (aurBranchMod dr isM f == 0) &&
      checkNoSqMod k dr isM M
  | .fermatLe r dr isM Q =>
      checkExactOrder k r dr isM Q && decide (dr ≤ 240) &&
      let B0 := aurBranch dr isM
      let W := B0 / Nat.gcd B0 k
      decide (3 < W) && (powMod 3 (W - 1) W != 1)
  | .fermatGt r dr isM Q M =>
      checkExactOrder k r dr isM Q && decide (240 < dr) &&
      (aurBranchMod dr isM k == 0) &&
      let B0 := aurBranch dr isM
      let W := B0 / k
      decide (3 < W) && (powMod 3 (W - 1) W != 1) && checkNoSqMod k dr isM M
  | .primeWDiv r dr isM Q r2 dr2 isM2 Q2 =>
      checkExactOrder k r dr isM Q && decide (dr ≤ 240) &&
      checkExactOrder k r2 dr2 isM2 Q2 &&
      let B0 := aurBranch dr isM
      let W := B0 / Nat.gcd B0 k
      decide (2 ≤ W) && ((W - 1) % dr2 != 0)
  | .zsig r dr isM =>
      decide (r < 25600) && isPrimeLt25600 r && (r % 4 == 1) && (k % r == 0) &&
      decide (3 ≤ dr) && decide (dr ≤ 240) && isPrimeLt25600 dr &&
      (powMod 2 (2 * dr) r == r - 1) && (powMod 2 2 r != r - 1) &&
      (aurBranchMod dr isM r == 0) && (k % 5 != 0) && (aurBranchMod dr isM k == 0) &&
      let W := aurBranch dr isM / k
      decide (2 ≤ W) && (((W - 1) / (4 * dr)) % dr != 0)

private theorem checkBadList_sound {s : ℕ} {B : List ℕ} (h : checkBadList s B = true) :
    ∀ b ∈ B, b.Prime ∧ (b % 3 = 2 ∨ (b = 3 ∧ 3 ∣ s)) := by
  unfold checkBadList at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at h
  intro b hb
  rcases h b hb with ⟨⟨hlt, hp⟩, hcond⟩
  refine ⟨isPrimeLt25600_sound hlt hp, ?_⟩
  rcases hcond with h2 | ⟨h3, hs3⟩
  · exact Or.inl h2
  · exact Or.inr ⟨h3, Nat.dvd_of_mod_eq_zero hs3⟩

private theorem checkPrimeList_sound {Q : List ℕ} (h : checkPrimeList Q = true) :
    ∀ q ∈ Q, q.Prime := by
  unfold checkPrimeList at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro q hq
  exact isPrimeLt25600_sound (h q hq).1 (h q hq).2

private theorem checkExactOrder_sound {d k r dr B : ℕ} {isM0 isM : Bool} {Q : List ℕ}
    (hd_odd : d % 2 = 1) (hB_def : B = aurBranch d isM) (hkB : k ∣ B)
    (hk_pr : ∀ w : ℕ, w.Prime → w ∣ k →
      w % 4 = 1 ∧ orderOf (2 : ZMod w) % 8 = 4 ∧ orderOf (2 : ZMod w) / 4 ∣ d)
    (h : checkExactOrder k r dr isM0 Q = true) :
    3 ≤ dr ∧ dr % 2 = 1 ∧ dr ∣ d ∧ aurBranch dr isM0 ∣ B := by
  unfold checkExactOrder at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrlt, hrp_b⟩, hr4⟩, hrk_m⟩, hdr3⟩, hdr_odd⟩, hQprod⟩, hQp_b⟩, hpow⟩, hmin⟩, hrmod⟩
  have hrp : r.Prime := isPrimeLt25600_sound hrlt hrp_b
  have hrk : r ∣ k := Nat.dvd_of_mod_eq_zero hrk_m
  have hpr := hk_pr r hrp hrk
  have hQp : ∀ q ∈ Q, q.Prime := checkPrimeList_sound hQp_b
  have ho_eq : orderOf (2 : ZMod r) / 4 = dr :=
    order_div_four_eq hrp hr4 hpr.2.1 hdr_odd hQprod hQp hpow hmin
  have hdr_d : dr ∣ d := ho_eq ▸ hpr.2.2
  have hr_B0 : r ∣ aurBranch dr isM0 := by
    rw [aurBranchMod_eq (by omega) hrp.pos isM0] at hrmod
    exact Nat.dvd_of_mod_eq_zero hrmod
  have hr_B : r ∣ aurBranch d isM := hB_def ▸ hrk.trans hkB
  have hB0_B : aurBranch dr isM0 ∣ B :=
    hB_def ▸ aurBranch_dvd_of_prime_dvd hdr_odd hd_odd hdr_d hrp hr_B0 hr_B
  exact ⟨hdr3, hdr_odd, hdr_d, hB0_B⟩

private theorem checkNoSqMod_false {k dr n M : ℕ} {isM0 : Bool}
    (hdr1 : 1 ≤ dr) (heq : k * (4 + n ^ 2) = aurBranch dr isM0)
    (h : checkNoSqMod k dr isM0 M = true) : False := by
  unfold checkNoSqMod at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hM, hall⟩
  have hx_mem : n % M ∈ List.range M := List.mem_range.mpr (Nat.mod_lt n hM)
  have hne := hall (n % M) hx_mem
  rw [aurBranchMod_eq hdr1 hM isM0, ← heq] at hne
  apply hne
  simp only [pow_two, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

private theorem cert_elim_false {d p q n k B : ℕ} {isM : Bool} {c : KCert}
    (hd240 : 240 < d) (hd_odd : d % 2 = 1) (hd9 : ¬ 9 ∣ d)
    (hd_pr : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hplt : p < q)
    (hpq5 : (p * q) % 5 = 3 ∨ (p * q) % 5 = 4)
    (h4dp : 4 * d ∣ p - 1) (h4dq : 4 * d ∣ q - 1)
    (hlcm : Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d)
    (hB_def : B = aurBranch d isM) (hBk : (4 + n ^ 2) * k = B)
    (hk5 : 5 < k) (hnot25 : ¬ 25 ∣ k)
    (hk9_3 : 3 ∣ d → k % 9 = 1 ∨ k % 9 = 8)
    (hk_pr : ∀ r : ℕ, r.Prime → r ∣ k →
      r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d)
    (hEq : p * q = 4 + n ^ 2)
    (hcert : checkCert k c = true) : False := by
  have hB_pqk : (p * q) * k = B := by rw [hEq, hBk]
  have hkB : k ∣ B := ⟨p * q, by rw [← hB_pqk, mul_comm]⟩
  have hB_4d : B ∣ 4 ^ d + 1 := by
    rw [hB_def]
    cases isM
    · exact ⟨aurBranch d true, (aurBranch_mul hd_odd).symm⟩
    · exact ⟨aurBranch d false, by rw [mul_comm]; exact (aurBranch_mul hd_odd).symm⟩
  have hk_4d : k ∣ 4 ^ d + 1 := hkB.trans hB_4d
  cases c with
  | mod25 =>
    unfold checkCert at hcert
    exact hnot25 (Nat.dvd_of_mod_eq_zero (by simpa using hcert))
  | mod4Three r =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨_, hrk_m⟩, hr3⟩
    obtain ⟨w, hwp, hw3, hwr⟩ := exists_prime_mod4_three hr3
    have hw1 := (hk_pr w hwp (hwr.trans (Nat.dvd_of_mod_eq_zero hrk_m))).1
    omega
  | mod9_13 =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨h13k_m, hne1⟩, hne8⟩
    have h13k : 13 ∣ k := Nat.dvd_of_mod_eq_zero h13k_m
    have h13p : Nat.Prime 13 := by decide
    have hpr13 := hk_pr 13 h13p h13k
    have ho13 : orderOf (2 : ZMod 13) / 4 = 3 :=
      order_div_four_eq h13p (by decide) hpr13.2.1 (by decide) (show [3].prod = 3 by decide)
        (fun q hq => by simp at hq; rw [hq]; decide) (by rw [powMod_eq]; decide)
        (fun q hq => by simp at hq; rw [hq, powMod_eq]; decide)
    have h3d : 3 ∣ d := ho13 ▸ hpr13.2.2
    rcases hk9_3 h3d with h1 | h8 <;> contradiction
  | mod9_3div r dr isM0 Q =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨hord, h3dr⟩, hne1⟩, hne8⟩
    obtain ⟨_, _, hdr_d, _⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    have h3d : 3 ∣ d := (Nat.dvd_of_mod_eq_zero h3dr).trans hdr_d
    rcases hk9_3 h3d with h1 | h8 <;> contradiction
  | badPrime r a s Blist =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hrlt, hrp_b⟩, hr4⟩, hrk_m⟩, hfac⟩, hs_odd⟩, hB_b⟩, hne⟩
    have hrp : r.Prime := isPrimeLt25600_sound hrlt hrp_b
    have hrk : r ∣ k := Nat.dvd_of_mod_eq_zero hrk_m
    have hB_s := checkBadList_sound hB_b
    have hg := gcd_dvd_sgood hd_odd hd9 hd_pr hfac hB_s
    exact hne (powMod_four_eq_pred_of_gcd_dvd hrp hr4 (hrk.trans hk_4d) hs_odd hg)
  | lteBad r =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨hr2, hrlt⟩, hrp_b⟩, hr3⟩, hsq_m⟩, hne⟩
    have hrp : r.Prime := isPrimeLt25600_sound hrlt hrp_b
    have hrndvd : ¬ r ∣ d := fun hrd => by
      rcases hd_pr r hrp hrd with rfl | h1 <;> omega
    have hsq_4d : r * r ∣ 4 ^ d + 1 := (Nat.dvd_of_mod_eq_zero hsq_m).trans hk_4d
    exact hne (wieferich_of_sq_dvd hrp (by omega) hrndvd hsq_4d)
  | lte13 =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨h169_m, hnot53⟩, hnot1613⟩
    have h169k : 169 ∣ k := Nat.dvd_of_mod_eq_zero h169_m
    have h13k : 13 ∣ k := (by decide : 13 ∣ 169).trans h169k
    have h13p : Nat.Prime 13 := by decide
    have hpr13 := hk_pr 13 h13p h13k
    have ho13 : orderOf (2 : ZMod 13) / 4 = 3 :=
      order_div_four_eq h13p (by decide) hpr13.2.1 (by decide) (show [3].prod = 3 by decide)
        (fun q hq => by simp at hq; rw [hq]; decide) (by rw [powMod_eq]; decide)
        (fun q hq => by simp at hq; rw [hq, powMod_eq]; decide)
    have h3d : 3 ∣ d := ho13 ▸ hpr13.2.2
    have h13d : 13 ∣ d := by
      by_contra hndvd
      have hsq : 13 * 13 ∣ 4 ^ d + 1 := h169k.trans hk_4d
      have hwief := wieferich_of_sq_dvd h13p (by decide) hndvd hsq
      have hne : powMod 4 12 169 ≠ 1 := by rw [powMod_eq]; decide
      exact hne hwief
    obtain ⟨isM0, hB13⟩ := exists_aurBranch_dvd (by decide : 13 % 2 = 1) hd_odd h13d isM
    rw [← hB_def, ← hB_pqk] at hB13
    cases isM0 with
    | false =>
      have h1613B : 1613 ∣ (p * q) * k := dvd_trans (show 1613 ∣ aurBranch 13 false from ⟨5, by unfold aurBranch; norm_num⟩) hB13
      have h1613p : Nat.Prime 1613 := by norm_num
      rcases h1613p.dvd_mul.mp h1613B with h1613pq | h1613k
      · have h4d_1612 : 4 * d ∣ 1612 := by
          rcases h1613p.dvd_mul.mp h1613pq with h1613p' | h1613q'
          · have heq := (Nat.prime_dvd_prime_iff_eq h1613p hp).mp h1613p'
            rwa [← heq] at h4dp
          · have heq := (Nat.prime_dvd_prime_iff_eq h1613p hq).mp h1613q'
            rwa [← heq] at h4dq
        have hd403 : d ∣ 403 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4d_1612
        exact (by decide : ¬ 3 ∣ 403) (h3d.trans hd403)
      · exact hnot1613 (Nat.mod_eq_zero_of_dvd h1613k)
    | true =>
      have h53B : 53 ∣ (p * q) * k := dvd_trans (show 53 ∣ aurBranch 13 true from ⟨157, by unfold aurBranch; norm_num⟩) hB13
      have hcop53 : Nat.Coprime 53 (p * q) :=
        (by norm_num : Nat.Prime 53).coprime_iff_not_dvd.mpr (fun h53 => by
          rcases (by norm_num : Nat.Prime 53).dvd_mul.mp h53 with h1 | h1
          · have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 53) hp).mp h1; omega
          · have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 53) hq).mp h1; omega)
      exact hnot53 (Nat.mod_eq_zero_of_dvd (hcop53.dvd_of_dvd_mul_left h53B))
  | missingSmall r dr isM0 Q r2 =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨hord, hr2lt⟩, hr2p_b⟩, hr2mod⟩, hndvd⟩
    obtain ⟨hdr3, _, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    have hr2p : r2.Prime := isPrimeLt25600_sound (by omega) hr2p_b
    rw [aurBranchMod_eq (by omega) hr2p.pos isM0] at hr2mod
    have hr2_B : r2 ∣ (p * q) * k := hB_pqk ▸ (Nat.dvd_of_mod_eq_zero hr2mod).trans hB0_B
    have hcop : Nat.Coprime r2 (p * q) :=
      hr2p.coprime_iff_not_dvd.mpr (fun h => by
        rcases hr2p.dvd_mul.mp h with h1 | h1
        · have := (Nat.prime_dvd_prime_iff_eq hr2p hp).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr2p hq).mp h1; omega)
    exact hndvd (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hr2_B))
  | branch5Conflict r dr isM0 Q =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨hord, h5k_m⟩, h5not⟩
    obtain ⟨hdr3, hdr_odd, hdr_d, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    have h5B : 5 ∣ aurBranch d isM := hB_def ▸ (Nat.dvd_of_mod_eq_zero h5k_m).trans hkB
    rw [aurBranchMod_eq (by omega) (by decide : 0 < 5) isM0] at h5not
    have h5_4dr : 5 ∣ 4 ^ dr + 1 := by
      have : (4 : ℕ) + 1 ∣ 4 ^ dr + 1 ^ dr :=
        (Nat.odd_iff.mpr hdr_odd).nat_add_dvd_pow_add_pow 4 1
      simpa using this
    rw [← aurBranch_mul hdr_odd] at h5_4dr
    have h5_other : 5 ∣ aurBranch dr (!isM0) := by
      rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_4dr with hL | hM
      · cases isM0
        · exfalso; exact h5not (Nat.mod_eq_zero_of_dvd hL)
        · exact hL
      · cases isM0
        · exact hM
        · exfalso; exact h5not (Nat.mod_eq_zero_of_dvd hM)
    have hdiv_other := aurBranch_dvd_of_dvd_exact hdr_odd hd_odd hdr_d (!isM0)
    have hdiv_same := aurBranch_dvd_of_dvd_exact hdr_odd hd_odd hdr_d isM0
    set s1 := if (d / dr) % 8 = 1 ∨ (d / dr) % 8 = 7 then isM0 else !isM0
    set s2 := if (d / dr) % 8 = 1 ∨ (d / dr) % 8 = 7 then !isM0 else !(!isM0)
    have hs_ne : s1 ≠ s2 := by
      dsimp [s1, s2]; split_ifs <;> cases isM0 <;> decide
    have hs1_eq : s1 = isM := by
      by_contra hne
      have hcop := aurBranch_coprime hd_odd
      have hB0_both : aurBranch dr isM0 ∣ aurBranch d false ∧ aurBranch dr isM0 ∣ aurBranch d true := by
        rw [hB_def] at hB0_B
        cases isM <;> cases s1 <;> simp_all
      have hB0_1 : aurBranch dr isM0 ∣ 1 := hcop ▸ Nat.dvd_gcd hB0_both.1 hB0_both.2
      have hB0_lb := (aurBranch_bounds hdr3 isM0).1
      have hle := Nat.le_of_dvd (by decide) hB0_1
      have : 4 ≤ 2 ^ (dr - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (dr - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have h5_s2 : 5 ∣ aurBranch d s2 := h5_other.trans hdiv_other
    have h5_both : 5 ∣ aurBranch d false ∧ 5 ∣ aurBranch d true := by
      cases isM <;> cases s2 <;> simp_all
    have h5_1 : 5 ∣ 1 := (aurBranch_coprime hd_odd) ▸ Nat.dvd_gcd h5_both.1 h5_both.2
    norm_num at h5_1
  | smallFacLe r dr isM0 Q f =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨hord, hdr240⟩, hkmod⟩, hf1⟩, hcop_fk⟩, hfk_lt⟩, hfmod⟩
    obtain ⟨hdr3, hdr_odd, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hkmod
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hfmod
    have hk_B0 : k ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hkmod
    have hf_B0 : f ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hfmod
    set W := aurBranch dr isM0 / k
    have hkW : k * W = aurBranch dr isM0 := Nat.mul_div_cancel' hk_B0
    have hfW : f ∣ W := Nat.Coprime.dvd_of_dvd_mul_left hcop_fk (hkW ▸ hf_B0)
    have hB0_gt : 2 ^ (dr - 1) < aurBranch dr isM0 := (aurBranch_bounds hdr3 isM0).1
    have hmin_le : 2 ^ min (dr - 1) 48 ≤ 2 ^ (dr - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_left _ _)
    have hf_lt_W : f < W := by nlinarith
    have hWnp : ¬ W.Prime := fun hWp => by
      rcases (Nat.dvd_prime hWp).mp hfW with h1 | h2 <;> omega
    exact W_comp_le240_false hd240 hdr_odd hdr240 hp hq hp965 hplt hlcm
      (hB_pqk ▸ hB0_B) (by rw [Nat.gcd_eq_right hk_B0]) (by omega) hWnp
  | smallFacGt r dr isM0 Q f M =>
    unfold checkCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hord, hdr240⟩, hkmod⟩, hf1⟩, hcop_fk⟩, hfk_lt⟩, hfmod⟩, hnosq⟩
    obtain ⟨hdr3, hdr_odd, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hkmod
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hfmod
    have hk_B0 : k ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hkmod
    have hf_B0 : f ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hfmod
    set W := aurBranch dr isM0 / k
    have hkW : k * W = aurBranch dr isM0 := Nat.mul_div_cancel' hk_B0
    have hfW : f ∣ W := Nat.Coprime.dvd_of_dvd_mul_left hcop_fk (hkW ▸ hf_B0)
    have hB0_gt : 2 ^ (dr - 1) < aurBranch dr isM0 := (aurBranch_bounds hdr3 isM0).1
    have hmin_le : 2 ^ min (dr - 1) 48 ≤ 2 ^ (dr - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_left _ _)
    have hf_lt_W : f < W := by nlinarith
    have hWnp : ¬ W.Prime := fun hWp => by
      rcases (Nat.dvd_prime hWp).mp hfW with h1 | h2 <;> omega
    have hW_dvd_pq : W ∣ p * q := by
      have h1 : k * W ∣ k * (p * q) := by
        rw [hkW, mul_comm k (p * q), hB_pqk]; exact hB0_B
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h1
    have hW_pq : W = p * q := eq_pq_of_dvd_not_prime hp hq (by omega) hWnp hW_dvd_pq
    exact checkNoSqMod_false (by omega) (by rw [← hEq, ← hW_pq, hkW]) hnosq
  | fermatLe r dr isM0 Q =>
    dsimp only [checkCert] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨hord, hdr240⟩, ⟨hW3, hferm⟩⟩
    obtain ⟨hdr3, hdr_odd, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    exact W_comp_le240_false hd240 hdr_odd hdr240 hp hq hp965 hplt hlcm
      (hB_pqk ▸ hB0_B) rfl (by omega) (not_prime_of_fermat3 hW3 hferm)
  | fermatGt r dr isM0 Q M =>
    dsimp only [checkCert] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨hord, hdr240⟩, hkmod⟩, ⟨⟨hW3, hferm⟩, hnosq⟩⟩
    obtain ⟨hdr3, _, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hkmod
    have hk_B0 : k ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hkmod
    set W := aurBranch dr isM0 / k
    have hkW : k * W = aurBranch dr isM0 := Nat.mul_div_cancel' hk_B0
    have hWnp : ¬ W.Prime := not_prime_of_fermat3 hW3 hferm
    have hW_dvd_pq : W ∣ p * q := by
      have h1 : k * W ∣ k * (p * q) := by
        rw [hkW, mul_comm k (p * q), hB_pqk]; exact hB0_B
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h1
    have hW_pq : W = p * q := eq_pq_of_dvd_not_prime hp hq (by omega) hWnp hW_dvd_pq
    exact checkNoSqMod_false (by omega) (by rw [← hEq, ← hW_pq, hkW]) hnosq
  | primeWDiv r dr isM0 Q r2 dr2 isM2 Q2 =>
    dsimp only [checkCert] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨hord, hdr240⟩, hord2⟩, ⟨hW2, hndvd⟩⟩
    obtain ⟨hdr3, hdr_odd, _, hB0_B⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord
    obtain ⟨_, _, hdr2_d, _⟩ := checkExactOrder_sound hd_odd hB_def hkB hk_pr hord2
    set B0 := aurBranch dr isM0
    set g := Nat.gcd B0 k
    set W := B0 / g
    by_cases hWp : W.Prime
    · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right B0 (by omega)
      have hcop : Nat.Coprime (B0 / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hW_dvd_mul : W ∣ (p * q) * (k / g) := by
        have h1 : g * W ∣ g * ((p * q) * (k / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left B0 k)]
          have : g * ((p * q) * (k / g)) = (p * q) * (g * (k / g)) := by ring
          rw [this, Nat.mul_div_cancel' (Nat.gcd_dvd_right B0 k)]
          exact hB_pqk ▸ hB0_B
        exact Nat.dvd_of_mul_dvd_mul_left hg_pos h1
      have hW_dvd_pq : W ∣ p * q := hcop.dvd_of_dvd_mul_right hW_dvd_mul
      have h4dW : 4 * d ∣ W - 1 := by
        rcases hWp.dvd_mul.mp hW_dvd_pq with h | h
        · have heq := (Nat.prime_dvd_prime_iff_eq hWp hp).mp h
          exact heq ▸ h4dp
        · have heq := (Nat.prime_dvd_prime_iff_eq hWp hq).mp h
          exact heq ▸ h4dq
      have hdr2_W : dr2 ∣ W - 1 := hdr2_d.trans ((dvd_mul_left d 4).trans h4dW)
      exact hndvd (Nat.mod_eq_zero_of_dvd hdr2_W)
    · exact W_comp_le240_false hd240 hdr_odd hdr240 hp hq hp965 hplt hlcm
        (hB_pqk ▸ hB0_B) rfl hW2 hWp
  | zsig r dr isM0 =>
    dsimp only [checkCert] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrlt, hrp_b⟩, hr4⟩, hrk_m⟩, hdr3⟩, hdr240⟩, hdrp_b⟩, hpow⟩, hpow2⟩, hrmod⟩, hnot5k_m⟩, hkmod⟩, ⟨hW2, hrem⟩⟩
    have hrp : r.Prime := isPrimeLt25600_sound hrlt hrp_b
    have hdrp : dr.Prime := isPrimeLt25600_sound (by omega) hdrp_b
    have hdr_odd : dr % 2 = 1 := Nat.odd_iff.mp (hdrp.odd_of_ne_two (by omega))
    have hrk : r ∣ k := Nat.dvd_of_mod_eq_zero hrk_m
    have hpr := hk_pr r hrp hrk
    have ho_eq : orderOf (2 : ZMod r) / 4 = dr :=
      order_div_four_eq (Q := [dr]) hrp hr4 hpr.2.1 hdr_odd (by simp)
        (fun q hq => by simp only [List.mem_singleton] at hq; exact hq ▸ hdrp) hpow
        (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq, Nat.div_self (by omega)]; exact hpow2)
    have hdr_d : dr ∣ d := ho_eq ▸ hpr.2.2
    rw [aurBranchMod_eq (by omega) hrp.pos isM0] at hrmod
    have hB0_B : aurBranch dr isM0 ∣ B :=
      hB_def ▸ aurBranch_dvd_of_prime_dvd hdr_odd hd_odd hdr_d hrp
        (Nat.dvd_of_mod_eq_zero hrmod) (hB_def ▸ hrk.trans hkB)
    rw [aurBranchMod_eq (by omega) (by omega) isM0] at hkmod
    have hk_B0 : k ∣ aurBranch dr isM0 := Nat.dvd_of_mod_eq_zero hkmod
    exact W_zsig_false hd240 hd_odd hdrp hdr3 hdr240 hdr_d hp hq hp965 hplt hpq5
      h4dp h4dq hlcm hB_def hB_pqk hB0_B (fun h5 => hnot5k_m (Nat.mod_eq_zero_of_dvd h5))
      hk_B0 rfl hW2 hrem

private def checkChunk (base : ℕ) (L : List KCert) : Bool :=
  (L.zipIdx base).all (fun p => checkCert (8 * p.2 + 13) p.1)

private theorem checkChunk_sound {base : ℕ} {L : List KCert}
    (h : checkChunk base L = true) {i : ℕ} (hi : i < L.length) :
    checkCert (8 * (base + i) + 13) L[i] = true := by
  unfold checkChunk at h
  rw [List.all_eq_true] at h
  have hmem : (L[i], base + i) ∈ L.zipIdx base := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simpa using hi, by simp⟩
  exact h (L[i], base + i) hmem


private def certChunk0 : List KCert := [
  .mod9_13,
  .mod4Three 3,
  .missingSmall 29 7 true [7] 5,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .missingSmall 53 13 true [13] 157,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 101 2 1 [5, 5],
  .badPrime 109 2 3 [3, 3],
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 149 37 false [37] 5,
  .missingSmall 157 13 true [13] 53,
  .mod4Three 3,
  .smallFacLe 173 43 true [43] 101653,
  .badPrime 181 2 3 [3, 5],
  .mod4Three 3,
  .missingSmall 197 49 true [7, 7] 5,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod9_13,
  .missingSmall 229 19 false [19] 5,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 269 67 false [67] 5,
  .badPrime 277 2 3 [23],
  .mod4Three 3,
  .missingSmall 293 73 true [73] 5,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 317 79 true [79] 5,
  .mod25,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 349 2 3 [29],
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod9_3div 373 93 true [3, 31],
  .mod4Three 3,
  .smallFacLe 389 97 false [97] 4657,
  .badPrime 397 2 3 [3, 11],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 421 2 21 [5],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .badPrime 461 2 1 [5, 23],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .smallFacLe 509 127 false [127] 26417,
  .mod4Three 11
]

private theorem certChunk0_ok : checkChunk 0 certChunk0 = true := by decide +kernel
private theorem certChunk0_len : certChunk0.length = 64 := by decide


private def certChunk1 : List KCert := [
  .mod25,
  .mod9_13,
  .badPrime 541 2 3 [3, 3, 5],
  .mod4Three 3,
  .zsig 557 139 true,
  .branch5Conflict 113 7 false [7],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 613 2 3 [3, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 653 163 false [163] 5,
  .badPrime 661 2 3 [5, 11],
  .mod4Three 3,
  .missingSmall 677 169 false [13, 13] 53,
  .badPrime 137 3 1 [17],
  .mod4Three 3,
  .badPrime 701 2 7 [5, 5],
  .badPrime 709 2 3 [59],
  .mod4Three 3,
  .mod25,
  .missingSmall 733 61 false [61] 5,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 757 2 21 [3, 3],
  .mod4Three 3,
  .fermatLe 773 193 false [193],
  .mod4Three 11,
  .mod4Three 3,
  .zsig 797 199 false,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 821 2 1 [5, 41],
  .badPrime 829 2 3 [3, 23],
  .mod4Three 3,
  .lte13,
  .badPrime 853 2 3 [71],
  .mod4Three 3,
  .mod4Three 11,
  .mod9_3div 877 219 false [3, 73],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .mod25,
  .mod4Three 3,
  .badPrime 941 2 1 [5, 47],
  .mod9_13,
  .mod4Three 3,
  .badPrime 193 6 3 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 997 2 3 [83],
  .mod4Three 3,
  .badPrime 1013 2 1 [11, 23],
  .badPrime 1021 2 3 [5, 17],
  .mod4Three 3
]

private theorem certChunk1_ok : checkChunk 64 certChunk1 = true := by decide +kernel
private theorem certChunk1_len : certChunk1.length = 64 := by decide


private def certChunk2 : List KCert := [
  .badPrime 17 4 1 [],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 1061 2 1 [5, 53],
  .badPrime 1069 2 3 [89],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 1093 91 false [7, 13] 5,
  .mod4Three 3,
  .missingSmall 1109 277 false [277] 5,
  .badPrime 1117 2 93 [3],
  .mod25,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .badPrime 233 3 1 [29],
  .mod4Three 3,
  .badPrime 1181 2 1 [5, 59],
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 241 4 3 [5],
  .badPrime 1213 2 3 [101],
  .mod4Three 3,
  .smallFacGt 1229 307 true [307] 7369 5,
  .mod9_3div 1237 309 true [3, 103],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 97 5 3 [],
  .mod4Three 3,
  .badPrime 1277 2 1 [11, 29],
  .badPrime 257 8 1 [],
  .mod4Three 3,
  .badPrime 1301 2 13 [5, 5],
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 23,
  .mod4Three 3,
  .missingSmall 1373 343 true [7, 7, 7] 5,
  .badPrime 1381 2 3 [5, 23],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 281 3 7 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 1429 21 true [3, 7],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 1453 2 3 [11, 11],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 1493 373 false [373] 5,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod25,
  .mod4Three 3,
  .mod4Three 23
]

private theorem certChunk2_ok : checkChunk 128 certChunk2 = true := by decide +kernel
private theorem certChunk2_len : certChunk2.length = 64 := by decide


private def certChunk3 : List KCert := [
  .badPrime 1549 2 129 [3],
  .mod4Three 3,
  .branch5Conflict 313 39 false [3, 13],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 1597 133 false [7, 19] 5,
  .mod4Three 3,
  .missingSmall 1613 13 false [13] 5,
  .badPrime 1621 2 3 [3, 3, 3, 5],
  .mod4Three 3,
  .smallFacGt 1637 409 false [409] 9817 13,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .mod9_3div 1669 417 false [3, 139],
  .mod4Three 3,
  .badPrime 337 4 21 [],
  .badPrime 1693 2 3 [3, 47],
  .mod4Three 3,
  .missingSmall 1709 61 false [61] 5,
  .badPrime 17 4 1 [],
  .mod25,
  .smallFacGt 1733 433 false [433] 5197 5,
  .badPrime 1741 2 3 [5, 29],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 353 5 1 [11],
  .mod4Three 3,
  .badPrime 137 3 1 [17],
  .badPrime 1789 2 3 [149],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 1861 2 93 [5],
  .mod4Three 3,
  .missingSmall 1877 469 true [7, 67] 113,
  .mod9_13,
  .mod4Three 3,
  .badPrime 1901 2 19 [5, 5],
  .mod4Three 23,
  .mod4Three 3,
  .mod25,
  .badPrime 1933 2 21 [23],
  .mod4Three 3,
  .fermatGt 1949 487 false [487] 5,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 1973 2 1 [17, 29],
  .mod4Three 7,
  .mod4Three 3,
  .fermatGt 1997 499 true [499] 13,
  .badPrime 401 4 1 [5, 5],
  .mod4Three 3,
  .mod4Three 43,
  .mod9_3div 2029 507 true [3, 13, 13],
  .mod4Three 3,
  .badPrime 409 3 3 [17],
  .badPrime 2053 2 57 [3, 3]
]

private theorem certChunk3_ok : checkChunk 192 certChunk3 = true := by decide +kernel
private theorem certChunk3_len : certChunk3.length = 64 := by decide


private def certChunk4 : List KCert := [
  .mod4Three 3,
  .badPrime 2069 2 1 [11, 47],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod25,
  .mod4Three 3,
  .badPrime 2141 2 1 [5, 107],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 433 4 3 [3, 3],
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 11,
  .lte13,
  .mod4Three 3,
  .missingSmall 2213 553 true [7, 79] 5,
  .badPrime 2221 2 111 [5],
  .mod4Three 3,
  .missingSmall 2237 559 true [13, 43] 5,
  .badPrime 449 6 7 [],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 2269 2 21 [3, 3, 3],
  .mod4Three 3,
  .missingSmall 457 19 false [19] 229,
  .badPrime 2293 2 3 [191],
  .mod4Three 3,
  .smallFacGt 2309 577 false [577] 92936237 17,
  .mod4Three 7,
  .mod25,
  .badPrime 2333 2 1 [11, 53],
  .badPrime 2341 2 39 [3, 5],
  .mod4Three 3,
  .missingSmall 2357 589 false [19, 31] 5,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 2381 2 7 [5, 17],
  .mod9_3div 2389 597 false [3, 199],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 2437 2 21 [29],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 23,
  .mod4Three 3,
  .smallFacGt 2477 619 true [619] 103993 7,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod9_13,
  .mod4Three 3,
  .mod25,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .missingSmall 2549 637 true [7, 7, 13] 53,
  .badPrime 2557 2 3 [3, 71],
  .mod4Three 3
]

private theorem certChunk4_ok : checkChunk 256 certChunk4 = true := by decide +kernel
private theorem certChunk4_len : certChunk4.length = 64 := by decide


private def certChunk5 : List KCert := [
  .mod4Three 31,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 521 3 13 [5],
  .mod4Three 3,
  .badPrime 2621 2 1 [5, 131],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9_3div 2677 669 true [3, 223],
  .mod4Three 3,
  .smallFacGt 2693 673 false [673] 26921 5,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod4Three 11,
  .mod25,
  .mod4Three 3,
  .badPrime 2741 2 1 [5, 137],
  .missingSmall 2749 229 false [229] 5,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 47,
  .mod4Three 3,
  .badPrime 2789 2 1 [17, 41],
  .badPrime 2797 2 3 [233],
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .mod4Three 7,
  .mod4Three 3,
  .fermatGt 2837 709 true [709] 9,
  .badPrime 569 3 1 [71],
  .mod4Three 3,
  .badPrime 2861 2 13 [5, 11],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 577 6 3 [3],
  .mod4Three 11,
  .mod4Three 3,
  .fermatGt 2909 727 false [727] 5,
  .badPrime 2917 2 3 [3, 3, 3, 3, 3],
  .mod25,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .smallFacGt 2957 739 true [739] 6139613 25,
  .branch5Conflict 593 37 true [37],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 601 3 3 [5, 5],
  .mod4Three 23,
  .mod4Three 3,
  .mod9_13,
  .badPrime 3037 2 3 [11, 23],
  .mod4Three 3,
  .mod4Three 43,
  .badPrime 3061 2 3 [3, 5, 17],
  .mod4Three 3,
  .badPrime 17 4 1 []
]

private theorem certChunk5_ok : checkChunk 320 certChunk5 = true := by decide +kernel
private theorem certChunk5_len : certChunk5.length = 64 := by decide


private def certChunk6 : List KCert := [
  .badPrime 617 3 7 [11],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 3109 111 true [3, 37],
  .mod4Three 3,
  .mod25,
  .badPrime 241 4 3 [5],
  .mod4Three 3,
  .mod4Three 47,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 3181 2 3 [5, 53],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 641 7 1 [5],
  .mod4Three 3,
  .badPrime 3221 2 7 [5, 23],
  .badPrime 3229 2 3 [269],
  .mod4Three 3,
  .mod4Three 11,
  .mod9_3div 3253 813 true [3, 271],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 29 7 true [7] 5,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 3301 2 3 [5, 5, 11],
  .mod4Three 3,
  .mod4Three 31,
  .mod25,
  .mod4Three 3,
  .mod9_13,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 673 5 21 [],
  .badPrime 3373 2 3 [281],
  .mod4Three 3,
  .badPrime 3389 2 7 [11, 11],
  .mod4Three 43,
  .mod4Three 3,
  .missingSmall 3413 853 false [853] 5,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_13,
  .mod4Three 3,
  .badPrime 3461 2 1 [5, 173],
  .badPrime 3469 2 3 [17, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 3517 2 3 [293],
  .mod25,
  .missingSmall 3533 883 false [883] 5,
  .badPrime 3541 2 3 [5, 59],
  .mod4Three 3,
  .missingSmall 3557 889 true [7, 127] 5,
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 3581 2 1 [5, 179],
  .badPrime 37 2 3 [3]
]

private theorem certChunk6_ok : checkChunk 384 certChunk6 = true := by decide +kernel
private theorem certChunk6_len : certChunk6.length = 64 := by decide


private def certChunk7 : List KCert := [
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 3613 903 false [3, 7, 43],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 3637 2 3 [3, 101],
  .mod4Three 3,
  .badPrime 281 3 7 [5],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 3677 919 true [919] 5,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 3701 2 37 [5, 5],
  .badPrime 3709 2 309 [3],
  .mod4Three 3,
  .mod25,
  .badPrime 3733 2 3 [311],
  .mod4Three 3,
  .mod4Three 23,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .missingSmall 3797 949 true [13, 73] 53,
  .badPrime 761 3 19 [5],
  .mod4Three 3,
  .badPrime 3821 2 1 [5, 191],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 769 8 3 [],
  .badPrime 3853 2 3 [3, 107],
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .badPrime 3877 2 57 [17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 47,
  .mod4Three 3,
  .badPrime 3917 2 1 [11, 89],
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .mod9_13,
  .badPrime 137 3 1 [17],
  .mod4Three 3,
  .missingSmall 3989 997 false [997] 5,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4013 2 1 [17, 59],
  .badPrime 4021 2 201 [5],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 809 3 1 [101],
  .mod4Three 3,
  .mod4Three 31,
  .missingSmall 313 39 false [3, 13] 53,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 4093 2 93 [11],
  .mod4Three 3
]

private theorem certChunk7_ok : checkChunk 448 certChunk7 = true := by decide +kernel
private theorem certChunk7_len : certChunk7.length = 64 := by decide


private def certChunk8 : List KCert := [
  .mod4Three 7,
  .mod4Three 23,
  .mod25,
  .missingSmall 4133 1033 true [1033] 5,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .smallFacGt 4157 1039 false [1039] 47577889 13,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 59,
  .mod4Three 3,
  .lteBad 29,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 4229 1057 true [7, 151] 5,
  .mod4Three 19,
  .mod4Three 3,
  .smallFacGt 4253 1063 false [1063] 119057 5,
  .badPrime 4261 2 3 [5, 71],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 857 3 1 [107],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 31,
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 4349 1087 true [1087] 5,
  .badPrime 4357 2 3 [3, 11, 11],
  .mod4Three 3,
  .fermatGt 4373 1093 true [1093] 5,
  .mod9_13,
  .mod4Three 3,
  .missingSmall 4397 1099 false [7, 157] 5,
  .badPrime 881 4 1 [5, 11],
  .mod4Three 3,
  .badPrime 4421 2 13 [5, 17],
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 11,
  .mod4Three 3,
  .smallFacGt 4493 1123 true [1123] 597437 5,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 4517 1129 true [1129] 5,
  .mod25,
  .mod4Three 3,
  .mod4Three 19,
  .missingSmall 4549 379 false [379] 5,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 353 5 1 [11],
  .badPrime 4597 2 3 [383],
  .mod4Three 3,
  .mod4Three 7
]

private theorem certChunk8_ok : checkChunk 512 certChunk8 = true := by decide +kernel
private theorem certChunk8_len : certChunk8.length = 64 := by decide


private def certChunk9 : List KCert := [
  .badPrime 4621 2 21 [5, 11],
  .mod4Three 3,
  .missingSmall 4637 1159 true [19, 61] 5,
  .badPrime 929 5 1 [29],
  .mod4Three 3,
  .mod4Three 59,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 937 3 39 [3],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 89 3 1 [11],
  .mod25,
  .missingSmall 4733 91 true [7, 13] 53,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 953 3 7 [17],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4789 2 399 [3],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 4813 2 3 [401],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 4861 2 3 [3, 3, 3, 3, 5],
  .mod4Three 3,
  .badPrime 4877 2 1 [23, 53],
  .badPrime 977 4 61 [],
  .mod4Three 3,
  .mod9_13,
  .missingSmall 4909 409 true [409] 5,
  .mod4Three 3,
  .mod25,
  .badPrime 4933 2 3 [3, 137],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4957 2 21 [59],
  .mod4Three 3,
  .badPrime 4973 2 1 [11, 113],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 5021 2 1 [5, 251],
  .mod4Three 47,
  .mod4Three 3,
  .badPrime 1009 4 21 [3],
  .mod4Three 31,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 5077 2 3 [3, 3, 47],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 5101 2 3 [5, 5, 17],
  .mod4Three 3,
  .mod4Three 7,
  .mod25
]

private theorem certChunk9_ok : checkChunk 576 certChunk9 = true := by decide +kernel
private theorem certChunk9_len : certChunk9.length = 64 := by decide


private def certChunk10 : List KCert := [
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 1033 3 129 [],
  .mod4Three 7,
  .mod4Three 3,
  .smallFacGt 5189 1297 false [1297] 83009 11,
  .smallFacGt 5197 433 false [433] 1733 9,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 5237 2 7 [11, 17],
  .badPrime 1049 3 1 [131],
  .mod4Three 3,
  .badPrime 5261 2 1 [5, 263],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 67,
  .mod4Three 3,
  .missingSmall 5309 1327 true [1327] 5,
  .mod9_13,
  .mod25,
  .missingSmall 5333 1333 true [31, 43] 173,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .badPrime 5381 2 1 [5, 269],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 5413 2 3 [11, 41],
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .missingSmall 5437 453 true [3, 151] 13,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 43,
  .mod4Three 3,
  .missingSmall 5477 1369 false [37, 37] 593,
  .badPrime 1097 3 1 [137],
  .mod4Three 3,
  .badPrime 5501 2 1 [5, 5, 5, 11],
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 31,
  .mod9_3div 5557 1389 false [3, 463],
  .mod4Three 3,
  .missingSmall 5573 1393 false [7, 199] 113,
  .zsig 5581 31 false,
  .mod4Three 3,
  .badPrime 193 6 3 [],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_13,
  .mod4Three 3
]

private theorem certChunk10_ok : checkChunk 640 certChunk10 = true := by decide +kernel
private theorem certChunk10_len : certChunk10.length = 64 := by decide


private def certChunk11 : List KCert := [
  .badPrime 1129 3 3 [47],
  .missingSmall 5653 471 false [3, 157] 13,
  .mod4Three 3,
  .fermatLe 5669 109 true [109],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 5693 1423 true [1423] 5,
  .badPrime 5701 2 57 [5, 5],
  .mod4Three 3,
  .missingSmall 5717 1429 false [1429] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 5741 2 7 [5, 41],
  .badPrime 5749 2 3 [479],
  .mod4Three 3,
  .badPrime 1153 7 3 [3],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 5813 1453 false [1453] 5,
  .missingSmall 5821 97 true [97] 5,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 5861 2 1 [5, 293],
  .badPrime 5869 2 489 [3],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 71,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 61 2 3 [5],
  .mod25,
  .badPrime 17 4 1 [],
  .missingSmall 457 19 false [19] 5,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 1193 3 1 [149],
  .mod4Three 3,
  .badPrime 5981 2 13 [5, 23],
  .missingSmall 53 13 true [13] 157,
  .mod4Three 3,
  .badPrime 1201 4 3 [5, 5],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 6029 2 1 [11, 137],
  .badPrime 6037 2 3 [503],
  .mod4Three 3,
  .badPrime 6053 2 1 [17, 89],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 59,
  .badPrime 1217 6 19 [],
  .mod4Three 3,
  .badPrime 6101 2 61 [5, 5],
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod25,
  .missingSmall 6133 511 false [7, 73] 113,
  .mod4Three 3,
  .mod4Three 11
]

private theorem certChunk11_ok : checkChunk 704 certChunk11 = true := by decide +kernel
private theorem certChunk11_len : certChunk11.length = 64 := by decide


private def certChunk12 : List KCert := [
  .mod4Three 47,
  .mod4Three 3,
  .smallFacGt 6173 1543 false [1543] 18517 5,
  .mod4Three 7,
  .mod4Three 3,
  .fermatGt 6197 1549 true [1549] 9,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 6221 2 1 [5, 311],
  .badPrime 6229 2 3 [3, 173],
  .mod4Three 3,
  .branch5Conflict 1249 39 false [3, 13],
  .mod9_13,
  .mod4Three 3,
  .fermatGt 6269 1567 false [1567] 5,
  .mod9_3div 6277 1569 false [3, 523],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 6301 2 21 [3, 5, 5],
  .mod4Three 3,
  .missingSmall 6317 1579 false [1579] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 6373 2 3 [3, 3, 59],
  .mod4Three 3,
  .missingSmall 6389 1597 false [1597] 5,
  .badPrime 6397 2 39 [41],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 6421 2 3 [5, 107],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 1289 3 7 [23],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 6469 2 147 [11],
  .mod4Three 3,
  .badPrime 1297 4 3 [3, 3, 3],
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 7,
  .mod25,
  .mod4Three 47,
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 79,
  .mod9_13,
  .mod4Three 3,
  .badPrime 6581 2 7 [5, 47],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 1321 3 3 [5, 11],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 6637 1659 false [3, 7, 79],
  .mod4Three 3,
  .missingSmall 6653 1663 true [1663] 5,
  .badPrime 6661 2 111 [3, 5]
]

private theorem certChunk12_ok : checkChunk 768 certChunk12 = true := by decide +kernel
private theorem certChunk12_len : certChunk12.length = 64 := by decide


private def certChunk13 : List KCert := [
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 6701 2 67 [5, 5],
  .mod9_3div 6709 1677 true [3, 13, 43],
  .mod4Three 3,
  .mod25,
  .badPrime 6733 2 3 [3, 11, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 233 3 1 [29],
  .mod4Three 3,
  .mod9_13,
  .badPrime 6781 2 3 [5, 113],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 1361 4 1 [5, 17],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 6829 2 3 [569],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 6869 2 1 [17, 101],
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .mod4Three 67,
  .mod4Three 3,
  .missingSmall 6917 1729 false [7, 13, 19] 53,
  .mod25,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 6949 2 579 [3],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 241 4 3 [5],
  .badPrime 6997 2 3 [11, 53],
  .mod4Three 3,
  .missingSmall 7013 1753 true [1753] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 1409 7 1 [11],
  .mod4Three 3,
  .mod4Three 23,
  .mod9_3div 7069 1767 false [3, 19, 31],
  .mod4Three 3,
  .mod9_13,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .smallFacGt 7109 1777 false [1777] 28433 7,
  .mod4Three 11,
  .mod25,
  .mod4Three 7,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 1433 3 1 [179],
  .mod4Three 3
]

private theorem certChunk13_ok : checkChunk 832 certChunk13 = true := by decide +kernel
private theorem certChunk13_len : certChunk13.length = 64 := by decide


private def certChunk14 : List KCert := [
  .mod4Three 43,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .fermatGt 7213 601 false [601] 5,
  .mod4Three 3,
  .missingSmall 7229 1807 true [13, 139] 5,
  .badPrime 7237 2 201 [3, 3],
  .mod4Three 3,
  .missingSmall 7253 1813 true [7, 7, 37] 113,
  .badPrime 137 3 1 [17],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 7309 2 21 [3, 29],
  .mod4Three 3,
  .mod25,
  .badPrime 7333 2 39 [47],
  .mod4Three 3,
  .badPrime 7349 2 1 [11, 167],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 569 3 1 [71],
  .badPrime 1481 3 37 [5],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 1489 4 93 [],
  .badPrime 257 8 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 7477 2 21 [89],
  .mod4Three 3,
  .mod4Three 59,
  .mod9_13,
  .mod4Three 3,
  .fermatGt 7517 1879 false [1879] 9,
  .mod25,
  .mod4Three 3,
  .badPrime 7541 2 13 [5, 29],
  .badPrime 7549 2 111 [17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9_3div 7573 1893 true [3, 631],
  .mod4Three 3,
  .missingSmall 7589 1897 false [7, 271] 113,
  .mod4Three 71,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 7621 2 381 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 47,
  .badPrime 7669 2 3 [3, 3, 71],
  .mod4Three 3,
  .branch5Conflict 53 13 true [13]
]

private theorem certChunk14_ok : checkChunk 896 certChunk14 = true := by decide +kernel
private theorem certChunk14_len : certChunk14.length = 64 := by decide


private def certChunk15 : List KCert := [
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .mod9_3div 7717 1929 true [3, 643],
  .mod25,
  .mod4Three 11,
  .badPrime 7741 2 129 [3, 5],
  .mod4Three 3,
  .missingSmall 7757 1939 false [7, 277] 5,
  .badPrime 1553 4 97 [],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 7789 2 3 [11, 59],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 601 3 3 [5, 5],
  .mod4Three 3,
  .smallFacGt 7829 1957 true [19, 103] 41201 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .missingSmall 7853 1963 false [13, 151] 5,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 7877 2 1 [11, 179],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 7901 2 79 [5, 5],
  .mod4Three 11,
  .mod4Three 3,
  .mod25,
  .mod9_3div 7933 1983 true [3, 661],
  .mod4Three 3,
  .fermatGt 7949 1987 true [1987] 5,
  .badPrime 73 3 3 [3],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 1601 6 1 [5, 5],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 1609 3 201 [],
  .badPrime 8053 2 183 [11],
  .mod4Three 3,
  .missingSmall 8069 2017 true [2017] 5,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 8093 2 7 [17, 17],
  .badPrime 8101 2 3 [3, 3, 3, 5, 5],
  .mod4Three 3,
  .smallFacGt 8117 2029 true [2029] 56813 7,
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 281 3 7 [5],
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7
]

private theorem certChunk15_ok : checkChunk 960 certChunk15 = true := by decide +kernel
private theorem certChunk15_len : certChunk15.length = 64 := by decide


private def certChunk16 : List KCert := [
  .mod4Three 3,
  .mod4Three 43,
  .badPrime 8221 2 3 [5, 137],
  .mod4Three 3,
  .badPrime 8237 2 1 [29, 71],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 8269 2 39 [53],
  .mod4Three 3,
  .badPrime 1657 3 3 [3, 23],
  .mod9_3div 8293 2073 true [3, 691],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 8317 2 21 [3, 3, 11],
  .mod25,
  .badPrime 641 7 1 [5],
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 8389 2 3 [3, 233],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 47,
  .mod4Three 3,
  .missingSmall 8429 2107 true [7, 7, 43] 113,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 79,
  .badPrime 8461 2 3 [3, 5, 47],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 1697 5 1 [53],
  .mod4Three 3,
  .badPrime 8501 2 1 [5, 5, 5, 17],
  .mod4Three 67,
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 83,
  .mod4Three 43,
  .mod4Three 3,
  .missingSmall 8573 2143 true [2143] 5,
  .badPrime 8581 2 39 [5, 11],
  .mod4Three 3,
  .missingSmall 8597 2149 false [7, 307] 5,
  .badPrime 1721 3 43 [5],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 8629 2 3 [719],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 8669 2 1 [11, 197],
  .badPrime 8677 2 723 [3],
  .mod4Three 3,
  .badPrime 8693 2 1 [41, 53],
  .mod4Three 7,
  .mod4Three 3
]

private theorem certChunk16_ok : checkChunk 1024 certChunk16 = true := by decide +kernel
private theorem certChunk16_len : certChunk16.length = 64 := by decide


private def certChunk17 : List KCert := [
  .mod4Three 23,
  .mod25,
  .mod4Three 3,
  .badPrime 8741 2 19 [5, 23],
  .badPrime 673 5 21 [],
  .mod4Three 3,
  .badPrime 1753 3 219 [],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 8821 2 147 [3, 5],
  .mod4Three 3,
  .badPrime 8837 2 1 [47, 47],
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .badPrime 8861 2 1 [5, 443],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 1777 4 111 [],
  .missingSmall 8893 741 false [3, 13, 19] 5,
  .mod4Three 3,
  .mod4Three 59,
  .badPrime 37 2 3 [3],
  .mod25,
  .badPrime 8933 2 7 [11, 29],
  .badPrime 8941 2 3 [5, 149],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .badPrime 1801 3 3 [3, 5, 5],
  .missingSmall 9013 751 true [751] 5,
  .mod4Three 3,
  .missingSmall 9029 2257 true [37, 61] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .mod9_13,
  .mod4Three 3,
  .mod9_3div 313 39 false [3, 13],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 9109 2 3 [3, 11, 23],
  .mod4Three 3,
  .mod25,
  .badPrime 9133 2 3 [761],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 9157 327 false [3, 109],
  .mod4Three 3,
  .fermatGt 9173 2293 true [2293] 5,
  .badPrime 9181 2 3 [3, 3, 5, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 9221 2 1 [5, 461]
]

private theorem certChunk17_ok : checkChunk 1088 certChunk17 = true := by decide +kernel
private theorem certChunk17_len : certChunk17.length = 64 := by decide


private def certChunk18 : List KCert := [
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 43,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 9277 2 3 [773],
  .mod4Three 3,
  .badPrime 9293 2 1 [23, 101],
  .mod4Three 71,
  .mod4Three 3,
  .mod4Three 7,
  .mod25,
  .mod4Three 3,
  .badPrime 9341 2 1 [5, 467],
  .badPrime 9349 2 57 [41],
  .mod4Three 3,
  .badPrime 1873 4 39 [3],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 9397 2 3 [3, 3, 3, 29],
  .mod4Three 3,
  .missingSmall 9413 181 false [181] 5,
  .badPrime 9421 2 471 [5],
  .mod4Three 3,
  .missingSmall 9437 2359 true [7, 337] 5,
  .badPrime 1889 5 1 [59],
  .mod4Three 3,
  .badPrime 9461 2 43 [5, 11],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 31,
  .mod25,
  .missingSmall 9533 2383 true [2383] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 1913 3 1 [239],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 43,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 9613 2 3 [3, 3, 89],
  .mod4Three 3,
  .badPrime 9629 2 1 [29, 83],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 9661 2 21 [5, 23],
  .mod4Three 3,
  .badPrime 9677 2 1 [41, 59],
  .branch5Conflict 13 3 true [3],
  .mod4Three 3,
  .badPrime 89 3 1 [11],
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .mod9_3div 9733 2433 true [3, 811]
]

private theorem certChunk18_ok : checkChunk 1152 certChunk18 = true := by decide +kernel
private theorem certChunk18_len : certChunk18.length = 64 := by decide


private def certChunk19 : List KCert := [
  .mod4Three 3,
  .smallFacGt 9749 2437 true [2437] 643369 9,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 337 4 21 [],
  .missingSmall 9781 163 false [163] 5,
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 9829 2 273 [3, 3],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 59,
  .mod4Three 3,
  .mod4Three 71,
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .badPrime 9901 2 3 [3, 5, 5, 11],
  .mod4Three 3,
  .mod4Three 47,
  .mod25,
  .mod4Three 3,
  .badPrime 9941 2 7 [5, 71],
  .mod9_3div 9949 2487 false [3, 829],
  .mod4Three 3,
  .badPrime 1993 3 3 [83],
  .missingSmall 9973 831 false [3, 277] 13,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 10037 2509 true [13, 193] 53,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 10061 2 1 [5, 503],
  .badPrime 10069 2 3 [839],
  .mod4Three 3,
  .badPrime 2017 5 21 [3],
  .badPrime 10093 2 3 [29, 29],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 67,
  .mod25,
  .badPrime 10133 2 1 [17, 149],
  .badPrime 10141 2 507 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 10181 2 1 [5, 509],
  .mod4Three 23,
  .mod4Three 3,
  .branch5Conflict 13 3 true [3],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 193 6 3 [],
  .badPrime 353 5 1 [11],
  .mod4Three 3
]

private theorem certChunk19_ok : checkChunk 1216 certChunk19 = true := by decide +kernel
private theorem certChunk19_len : certChunk19.length = 64 := by decide


private def certChunk20 : List KCert := [
  .badPrime 10253 2 1 [11, 233],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 43,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 10301 2 103 [5, 5],
  .mod9_13,
  .mod4Three 3,
  .mod25,
  .badPrime 10333 2 21 [3, 41],
  .mod4Three 3,
  .mod4Three 79,
  .badPrime 10357 2 3 [863],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 2081 5 13 [5],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 10429 2 237 [11],
  .mod4Three 3,
  .badPrime 2089 3 3 [3, 29],
  .mod9_3div 10453 201 true [3, 67],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 10477 2 291 [3, 3],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 10501 2 21 [5, 5, 5],
  .mod4Three 3,
  .mod9_13,
  .mod25,
  .mod4Three 3,
  .mod4Three 83,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 2113 6 3 [11],
  .badPrime 97 5 3 [],
  .mod4Three 3,
  .smallFacGt 10589 2647 false [2647] 18486649 5,
  .missingSmall 10597 883 false [883] 5,
  .mod4Three 3,
  .missingSmall 10613 2653 true [7, 379] 113,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 11,
  .branch5Conflict 2129 133 true [7, 19],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 47,
  .mod4Three 3,
  .badPrime 2137 3 3 [89],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .missingSmall 10709 2677 false [2677] 5,
  .mod4Three 7,
  .mod25,
  .smallFacGt 10733 2683 true [2683] 295570013 5,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 31
]

private theorem certChunk20_ok : checkChunk 1280 certChunk20 = true := by decide +kernel
private theorem certChunk20_len : certChunk20.length = 64 := by decide


private def certChunk21 : List KCert := [
  .badPrime 2153 3 1 [269],
  .mod4Three 3,
  .badPrime 10781 2 49 [5, 11],
  .badPrime 10789 2 93 [29],
  .mod4Three 3,
  .badPrime 2161 4 3 [3, 3, 5],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 10837 2 903 [3],
  .mod4Three 3,
  .smallFacGt 10853 2713 false [2713] 586009 5,
  .badPrime 10861 2 543 [5],
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 10909 2 3 [3, 3, 101],
  .mod4Three 3,
  .mod25,
  .mod9_13,
  .mod4Three 3,
  .badPrime 10949 2 7 [17, 23],
  .badPrime 10957 2 3 [11, 83],
  .mod4Three 3,
  .missingSmall 10973 2743 true [13, 211] 5,
  .mod4Three 79,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 103,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 47,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 11069 2767 true [2767] 5,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 11093 2 1 [47, 59],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .missingSmall 11117 397 false [397] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 857 3 1 [107],
  .badPrime 11149 2 3 [929],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 11173 931 true [7, 7, 19] 113,
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 11197 2 3 [3, 311],
  .mod4Three 3,
  .smallFacGt 11213 2803 true [2803] 24229133 5,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9_13,
  .mod4Three 3,
  .badPrime 11261 2 1 [5, 563],
  .mod4Three 59
]

private theorem certChunk21_ok : checkChunk 1344 certChunk21 = true := by decide +kernel
private theorem certChunk21_len : certChunk21.length = 64 := by decide


private def certChunk22 : List KCert := [
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 43,
  .badPrime 11317 2 3 [23, 41],
  .mod25,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 2273 5 1 [71],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 2281 3 57 [5],
  .badPrime 101 2 1 [5, 5],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 11437 2 3 [953],
  .mod4Three 3,
  .mod9_13,
  .badPrime 73 3 3 [3],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 2297 3 7 [41],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod25,
  .mod4Three 19,
  .mod4Three 3,
  .smallFacGt 11549 2887 false [2887] 3406661 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 71,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .missingSmall 11597 223 true [223] 5,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 11621 2 7 [5, 83],
  .badPrime 401 4 1 [5, 5],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 11677 2919 false [3, 7, 139],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 11701 2 39 [3, 5, 5],
  .mod4Three 3,
  .badPrime 11717 2 1 [29, 101],
  .mod25,
  .mod4Three 3,
  .mod4Three 59,
  .mod4Three 31,
  .mod4Three 3,
  .mod9_13,
  .badPrime 61 2 3 [5],
  .mod4Three 3
]

private theorem certChunk22_ok : checkChunk 1408 certChunk22 = true := by decide +kernel
private theorem certChunk22_len : certChunk22.length = 64 := by decide


private def certChunk23 : List KCert := [
  .missingSmall 11789 2947 false [7, 421] 5,
  .mod4Three 47,
  .mod4Three 3,
  .missingSmall 11813 2953 true [2953] 5,
  .badPrime 11821 2 3 [5, 197],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 409 3 3 [17],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 2377 3 3 [3, 3, 11],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 11909 2977 true [13, 229] 5,
  .badPrime 17 4 1 [],
  .mod25,
  .smallFacGt 11933 2983 false [19, 157] 2613109 5,
  .mod9_3div 11941 597 true [3, 199],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 2393 3 13 [23],
  .mod4Three 3,
  .badPrime 11981 2 1 [5, 599],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 12037 2 3 [17, 59],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 929 5 1 [29],
  .badPrime 2417 4 151 [],
  .mod4Three 3,
  .badPrime 12101 2 1 [5, 5, 11, 11],
  .fermatGt 12109 1009 false [1009] 9,
  .mod4Three 3,
  .mod25,
  .mod4Three 11,
  .mod4Three 3,
  .fermatGt 12149 3037 true [3037] 7,
  .badPrime 12157 2 3 [1013],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_13,
  .mod4Three 3,
  .fermatGt 12197 3049 false [3049] 13,
  .badPrime 2441 3 61 [5],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 31,
  .mod9_3div 12253 3063 false [3, 1021],
  .mod4Three 3,
  .fermatGt 12269 3067 true [3067] 5,
  .badPrime 12277 2 93 [3, 11],
  .mod4Three 3,
  .mod4Three 19
]

private theorem certChunk23_ok : checkChunk 1472 certChunk23 = true := by decide +kernel
private theorem certChunk23_len : certChunk23.length = 64 := by decide


private def certChunk24 : List KCert := [
  .badPrime 12301 2 3 [5, 5, 41],
  .mod4Three 3,
  .badPrime 109 2 3 [3, 3],
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 233 3 1 [29],
  .mod4Three 3,
  .badPrime 2473 3 309 [],
  .badPrime 12373 2 3 [1031],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 12413 2 1 [29, 107],
  .badPrime 12421 2 3 [3, 3, 5, 23],
  .mod4Three 3,
  .missingSmall 12437 3109 false [3109] 5,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 12517 2 21 [149],
  .mod25,
  .mod4Three 83,
  .badPrime 12541 2 57 [5, 11],
  .mod4Three 3,
  .badPrime 433 4 3 [3, 3],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 12589 2 3 [1049],
  .mod4Three 3,
  .badPrime 2521 3 21 [3, 5],
  .mod9_3div 12613 3153 false [3, 1051],
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .badPrime 12637 2 39 [3, 3, 3, 3],
  .mod4Three 3,
  .smallFacGt 12653 3163 true [3163] 21179449 5,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 43,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 71,
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .mod9_3div 12757 3189 false [3, 1063],
  .mod4Three 3,
  .badPrime 241 4 3 [5],
  .badPrime 12781 2 3 [3, 5, 71],
  .mod4Three 3,
  .mod4Three 67,
  .mod9_13
]

private theorem certChunk24_ok : checkChunk 1536 certChunk24 = true := by decide +kernel
private theorem certChunk24_len : certChunk24.length = 64 := by decide


private def certChunk25 : List KCert := [
  .mod4Three 3,
  .badPrime 12821 2 1 [5, 641],
  .mod9_3div 12829 3207 true [3, 1069],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 12853 2 21 [3, 3, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 79,
  .mod4Three 3,
  .badPrime 12893 2 1 [11, 293],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 12917 3229 false [3229] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 12941 2 1 [5, 647],
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 2593 5 3 [3, 3, 3],
  .badPrime 12973 2 3 [23, 47],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 449 6 7 [],
  .mod4Three 3,
  .fermatGt 13037 3259 true [3259] 13,
  .badPrime 2609 4 163 [],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 7,
  .mod4Three 3,
  .fermatGt 2617 327 true [3, 109] 7,
  .badPrime 13093 2 3 [1091],
  .mod4Three 3,
  .badPrime 13109 2 1 [29, 113],
  .mod9_13,
  .mod25,
  .mod4Three 23,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 59,
  .badPrime 2633 3 7 [47],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 73 3 3 [3],
  .mod4Three 3,
  .smallFacGt 13229 3307 true [3307] 10476577 5,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 29 7 true [7] 5,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 2657 5 1 [83],
  .mod4Three 3,
  .mod4Three 47,
  .badPrime 13309 2 3 [1109],
  .mod4Three 3
]

private theorem certChunk25_ok : checkChunk 1600 certChunk25 = true := by decide +kernel
private theorem certChunk25_len : certChunk25.length = 64 := by decide


private def certChunk26 : List KCert := [
  .mod25,
  .mod4Three 67,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 43,
  .mod9_3div 13381 669 false [3, 223],
  .mod4Three 3,
  .badPrime 13397 2 1 [17, 197],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 13421 2 61 [5, 11],
  .badPrime 1033 3 129 [],
  .mod4Three 3,
  .badPrime 2689 7 21 [],
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 13469 3367 true [7, 13, 37] 5,
  .mod9_3div 13477 3369 true [3, 1123],
  .mod4Three 3,
  .mod4Three 103,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .mod25,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 2713 3 3 [113],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 107,
  .badPrime 13597 2 309 [11],
  .mod4Three 3,
  .badPrime 13613 2 1 [41, 83],
  .badPrime 257 8 1 [],
  .mod4Three 3,
  .mod9_13,
  .badPrime 2729 3 31 [11],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 13669 2 201 [17],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 13693 1141 false [7, 163] 5,
  .mod4Three 3,
  .badPrime 13709 2 1 [23, 149],
  .mod4Three 11,
  .mod25,
  .mod4Three 31,
  .mod4Three 7,
  .mod4Three 3,
  .smallFacGt 13757 3439 false [19, 181] 591509 9,
  .badPrime 2753 6 43 [],
  .mod4Three 3,
  .badPrime 13781 2 13 [5, 53],
  .badPrime 13789 2 3 [3, 383],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 19,
  .mod4Three 3,
  .missingSmall 13829 3457 true [3457] 5
]

private theorem certChunk26_ok : checkChunk 1664 certChunk26 = true := by decide +kernel
private theorem certChunk26_len : certChunk26.length = 64 := by decide


private def certChunk27 : List KCert := [
  .badPrime 101 2 1 [5, 5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 83,
  .mod4Three 3,
  .fermatGt 13877 3469 true [3469] 11,
  .badPrime 2777 3 1 [347],
  .mod4Three 3,
  .badPrime 13901 2 139 [5, 5],
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .badPrime 13933 2 129 [3, 3, 3],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 89 3 1 [11],
  .mod4Three 11,
  .mod4Three 3,
  .smallFacGt 13997 3499 true [3499] 797773 7,
  .badPrime 2801 4 7 [5, 5],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 14029 2 21 [167],
  .mod4Three 3,
  .lteBad 53,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 59,
  .mod4Three 3,
  .mod4Three 19,
  .mod25,
  .mod4Three 3,
  .mod4Three 79,
  .badPrime 14149 2 3 [3, 3, 131],
  .mod4Three 3,
  .badPrime 2833 4 3 [59],
  .badPrime 14173 2 3 [1181],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 14197 1183 true [7, 13, 13] 5,
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .badPrime 14221 2 237 [3, 5],
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 2857 3 21 [17],
  .smallFacGt 14293 397 true [397] 25409 5,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 103,
  .mod25,
  .mod4Three 11,
  .badPrime 14341 2 3 [5, 239]
]

private theorem certChunk27_ok : checkChunk 1728 certChunk27 = true := by decide +kernel
private theorem certChunk27_len : certChunk27.length = 64 := by decide


private def certChunk28 : List KCert := [
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .badPrime 14389 2 327 [11],
  .mod4Three 3,
  .mod4Three 43,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 47,
  .badPrime 14437 2 3 [3, 401],
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .badPrime 14461 2 723 [5],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 2897 4 181 [],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 11,
  .mod4Three 3,
  .mod25,
  .badPrime 14533 2 21 [173],
  .mod4Three 3,
  .missingSmall 14549 3637 false [3637] 5,
  .mod9_3div 14557 3639 true [3, 1213],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 14621 2 43 [5, 17],
  .badPrime 14629 2 3 [23, 53],
  .mod4Three 3,
  .badPrime 101 2 1 [5, 5],
  .badPrime 14653 2 111 [3, 11],
  .mod4Three 3,
  .missingSmall 14669 3667 false [19, 193] 5,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .missingSmall 14717 3679 false [13, 283] 53,
  .mod25,
  .mod4Three 3,
  .badPrime 14741 2 67 [5, 11],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 2953 3 3 [3, 41],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 14797 2 3 [3, 3, 137],
  .mod4Three 3,
  .badPrime 14813 2 7 [23, 23],
  .badPrime 14821 2 741 [5],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 2969 3 7 [53],
  .mod4Three 3
]

private theorem certChunk28_ok : checkChunk 1792 certChunk28 = true := by decide +kernel
private theorem certChunk28_len : certChunk28.length = 64 := by decide


private def certChunk29 : List KCert := [
  .mod4Three 7,
  .badPrime 14869 2 21 [3, 59],
  .mod4Three 3,
  .branch5Conflict 13 3 true [3],
  .badPrime 281 3 7 [5],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod25,
  .badPrime 109 2 3 [3, 3],
  .mod4Three 67,
  .mod4Three 3,
  .missingSmall 14957 3739 false [3739] 5,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 71,
  .mod9_13,
  .mod4Three 3,
  .badPrime 3001 3 3 [5, 5, 5],
  .badPrime 15013 2 417 [3, 3],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 15053 2 1 [53, 71],
  .badPrime 15061 2 3 [5, 251],
  .mod4Three 3,
  .missingSmall 15077 3769 true [3769] 5,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 15101 2 151 [5, 5],
  .badPrime 521 3 13 [5],
  .mod4Three 3,
  .mod25,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .missingSmall 15149 3787 false [7, 541] 5,
  .mod4Three 23,
  .mod4Three 3,
  .fermatGt 15173 3793 false [3793] 5,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 3041 5 19 [5],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 97 5 3 [],
  .mod4Three 3,
  .badPrime 3049 3 381 [],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 15269 2 1 [11, 347],
  .missingSmall 15277 1273 true [19, 67] 5,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod25,
  .mod4Three 3,
  .mod4Three 23,
  .mod9_3div 15349 3837 true [3, 1279],
  .mod4Three 3,
  .mod4Three 7
]

private theorem certChunk29_ok : checkChunk 1856 certChunk29 = true := by decide +kernel
private theorem certChunk29_len : certChunk29.length = 64 := by decide


private def certChunk30 : List KCert := [
  .badPrime 15373 2 1281 [3],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .missingSmall 15413 3853 false [3853] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 43,
  .smallFacLe 3089 193 true [193] 148997,
  .mod4Three 3,
  .badPrime 15461 2 1 [5, 773],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 19,
  .missingSmall 15493 1291 false [1291] 5,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 59,
  .mod25,
  .mod4Three 7,
  .mod9_3div 15541 777 false [3, 7, 37],
  .mod4Three 3,
  .mod4Three 47,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 15581 2 19 [5, 41],
  .mod4Three 7,
  .mod4Three 3,
  .smallFacLe 3121 39 true [3, 13] 1613,
  .mod9_13,
  .mod4Three 3,
  .smallFacGt 15629 3907 true [3907] 7829629 5,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 15661 2 3 [3, 3, 5, 29],
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .badPrime 3137 6 49 [],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 23,
  .mod4Three 3,
  .mod25,
  .badPrime 15733 2 57 [3, 23],
  .mod4Three 3,
  .missingSmall 15749 3937 true [31, 127] 5,
  .mod4Three 7,
  .mod4Three 3,
  .smallFacGt 15773 3943 false [3943] 851689 5,
  .mod4Three 43,
  .mod4Three 3,
  .badPrime 15797 2 1 [11, 359],
  .badPrime 109 2 3 [3, 3],
  .mod4Three 3,
  .badPrime 1217 6 19 [],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 3169 5 3 [3, 11],
  .mod4Three 83,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 15877 2 147 [3, 3, 3]
]

private theorem certChunk30_ok : checkChunk 1920 certChunk30 = true := by decide +kernel
private theorem certChunk30_len : certChunk30.length = 64 := by decide


private def certChunk31 : List KCert := [
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 15901 2 3 [5, 5, 53],
  .mod4Three 3,
  .mod4Three 11,
  .mod25,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 15973 2 3 [11, 11, 11],
  .mod4Three 3,
  .mod4Three 59,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 3209 3 1 [401],
  .mod4Three 3,
  .badPrime 16061 2 73 [5, 11],
  .mod9_3div 16069 4017 true [3, 13, 103],
  .mod4Three 3,
  .mod9_3div 3217 201 false [3, 67],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 89 3 1 [11],
  .mod4Three 71,
  .mod25,
  .mod9_13,
  .badPrime 16141 2 3 [5, 269],
  .mod4Three 3,
  .mod4Three 107,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 16189 2 57 [71],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 31,
  .mod4Three 3,
  .smallFacGt 16229 4057 false [4057] 4787261 11,
  .missingSmall 1249 39 false [3, 13] 53,
  .mod4Three 3,
  .badPrime 16253 2 1 [17, 239],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 3257 3 37 [11],
  .mod4Three 3,
  .badPrime 16301 2 163 [5, 5],
  .mod4Three 47,
  .mod4Three 3,
  .mod25,
  .badPrime 16333 2 3 [1361],
  .mod4Three 3,
  .smallFacGt 16349 4087 false [61, 67] 196177 5,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 16381 2 273 [3, 5],
  .mod4Three 3
]

private theorem certChunk31_ok : checkChunk 1984 certChunk31 = true := by decide +kernel
private theorem certChunk31_len : certChunk31.length = 64 := by decide


private def certChunk32 : List KCert := [
  .mod4Three 19,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 16421 2 1 [5, 821],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 16453 2 1371 [3],
  .mod4Three 3,
  .mod4Three 43,
  .badPrime 16477 2 3 [1373],
  .mod4Three 3,
  .missingSmall 16493 4123 true [7, 19, 31] 113,
  .badPrime 569 3 1 [71],
  .mod4Three 3,
  .mod4Three 83,
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 3313 4 3 [3, 23],
  .mod9_3div 16573 4143 false [3, 1381],
  .mod4Three 3,
  .mod9_3div 313 39 false [3, 13],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 127,
  .badPrime 3329 8 13 [],
  .mod4Three 3,
  .badPrime 16661 2 49 [5, 17],
  .mod4Three 79,
  .mod4Three 3,
  .mod4Three 47,
  .badPrime 16693 2 39 [107],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 73 3 3 [3],
  .mod25,
  .badPrime 577 6 3 [3],
  .badPrime 16741 2 93 [3, 3, 5],
  .mod4Three 3,
  .badPrime 1289 3 7 [23],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .mod4Three 103,
  .mod4Three 3,
  .badPrime 3361 5 21 [5],
  .mod4Three 23,
  .mod4Three 3,
  .missingSmall 16829 4207 true [7, 601] 5,
  .missingSmall 149 37 false [37] 5,
  .mod4Three 3,
  .mod4Three 19,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 16901 2 169 [5, 5]
]

private theorem certChunk32_ok : checkChunk 2048 certChunk32 = true := by decide +kernel
private theorem certChunk32_len : certChunk32.length = 64 := by decide


private def certChunk33 : List KCert := [
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 16981 2 849 [5],
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 17021 2 37 [5, 23],
  .missingSmall 17029 129 true [3, 43] 5,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17053 2 147 [29],
  .mod4Three 3,
  .mod9_13,
  .mod9_3div 17077 4269 false [3, 1423],
  .mod4Three 3,
  .smallFacGt 17093 4273 false [4273] 17280013 5,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17117 2 1 [11, 389],
  .mod25,
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 3433 3 39 [11],
  .badPrime 1321 3 3 [5, 11],
  .mod4Three 3,
  .missingSmall 17189 4297 true [4297] 5,
  .missingSmall 29 7 true [7] 5,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 3449 3 1 [431],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 3457 7 3 [3, 3],
  .badPrime 17293 2 3 [11, 131],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 17317 2 1443 [3],
  .mod25,
  .missingSmall 17333 4333 true [7, 619] 113,
  .badPrime 17341 2 3 [5, 17, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17389 2 21 [3, 3, 23],
  .mod4Three 3,
  .mod4Three 59,
  .mod4Three 11
]

private theorem certChunk33_ok : checkChunk 2112 certChunk33 = true := by decide +kernel
private theorem certChunk33_len : certChunk33.length = 64 := by decide


private def certChunk34 : List KCert := [
  .mod4Three 3,
  .badPrime 601 3 3 [5, 5],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 17477 2 1 [17, 257],
  .mod9_13,
  .mod4Three 3,
  .mod4Three 11,
  .mod9_3div 17509 4377 false [3, 1459],
  .mod4Three 3,
  .mod25,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 97 5 3 [],
  .mod4Three 3,
  .badPrime 17573 2 1 [23, 191],
  .badPrime 17581 2 3 [5, 293],
  .mod4Three 3,
  .badPrime 17597 2 1 [53, 83],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 3529 3 147 [3],
  .mod4Three 127,
  .mod4Three 3,
  .missingSmall 17669 4417 false [7, 631] 113,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 1361 4 1 [5, 17],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 7,
  .mod25,
  .mod4Three 3,
  .missingSmall 157 13 true [13] 53,
  .badPrime 17749 2 3 [3, 17, 29],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .smallFacGt 17789 4447 false [4447] 160093 5,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 47,
  .mod4Three 71,
  .mod4Three 3,
  .missingSmall 17837 4459 false [7, 7, 7, 13] 5,
  .mod4Three 43,
  .mod4Three 3,
  .badPrime 337 4 21 [],
  .mod4Three 107,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 617 3 7 [11],
  .mod4Three 3,
  .badPrime 17909 2 37 [11, 11],
  .mod4Three 19,
  .mod25
]

private theorem certChunk34_ok : checkChunk 2176 certChunk34 = true := by decide +kernel
private theorem certChunk34_len : certChunk34.length = 64 := by decide


private def certChunk35 : List KCert := [
  .mod4Three 79,
  .mod4Three 7,
  .mod4Three 3,
  .fermatGt 17957 4489 false [67, 67] 11,
  .badPrime 3593 3 1 [449],
  .mod4Three 3,
  .badPrime 17981 2 31 [5, 29],
  .badPrime 17989 2 3 [1499],
  .mod4Three 3,
  .mod9_13,
  .mod9_3div 18013 4503 true [3, 19, 79],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 18061 301 true [7, 43] 113,
  .mod4Three 3,
  .fermatGt 18077 4519 false [4519] 9,
  .badPrime 3617 5 1 [113],
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .badPrime 18133 2 3 [1511],
  .mod4Three 3,
  .missingSmall 18149 4537 false [13, 349] 53,
  .mod4Three 67,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 18181 2 3 [3, 5, 101],
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 18229 4557 true [3, 7, 7, 31],
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 18253 2 507 [3, 3],
  .mod4Three 3,
  .missingSmall 18269 4567 true [4567] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 18301 2 183 [5, 5],
  .mod4Three 3,
  .mod9_13,
  .mod25,
  .mod4Three 3,
  .badPrime 18341 2 7 [5, 131],
  .mod4Three 59,
  .mod4Three 3,
  .badPrime 3673 3 3 [3, 3, 17],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 18397 1533 true [3, 7, 73] 13,
  .mod4Three 3,
  .missingSmall 18413 4603 false [4603] 5,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 103
]

private theorem certChunk35_ok : checkChunk 2240 certChunk35 = true := by decide +kernel
private theorem certChunk35_len : certChunk35.length = 64 := by decide


private def certChunk36 : List KCert := [
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 18461 2 13 [5, 71],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 3697 4 21 [11],
  .badPrime 18493 2 201 [23],
  .mod4Three 3,
  .mod4Three 83,
  .smallFacGt 18517 1543 false [1543] 6173 17,
  .mod25,
  .mod4Three 43,
  .badPrime 18541 2 309 [3, 5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 47,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 641 7 1 [5],
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 1433 3 1 [179],
  .badPrime 18637 2 3 [1553],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 18661 2 3 [5, 311],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .badPrime 18701 2 1 [5, 5, 11, 17],
  .badPrime 353 5 1 [11],
  .mod4Three 3,
  .mod25,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 18749 4687 true [43, 109] 5,
  .badPrime 18757 2 3 [3, 521],
  .mod4Three 3,
  .missingSmall 18773 4693 true [13, 19, 19] 53,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 18797 127 true [127] 5,
  .badPrime 3761 4 1 [5, 47],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 19,
  .mod4Three 3,
  .fermatGt 3769 471 true [3, 157] 11,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .badPrime 18869 2 1 [53, 89],
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .smallFacGt 18917 4729 false [4729] 416153 11,
  .mod25,
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 7
]

private theorem certChunk36_ok : checkChunk 2304 certChunk36 = true := by decide +kernel
private theorem certChunk36_len : certChunk36.length = 64 := by decide


private def certChunk37 : List KCert := [
  .mod4Three 3,
  .badPrime 3793 4 237 [],
  .badPrime 18973 2 93 [3, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 19013 4753 true [7, 7, 97] 5,
  .mod4Three 23,
  .mod4Three 3,
  .missingSmall 19037 4759 true [4759] 5,
  .branch5Conflict 13 3 true [3],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 19069 2 21 [227],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .badPrime 97 5 3 [],
  .mod4Three 7,
  .mod25,
  .mod4Three 19,
  .badPrime 19141 2 3 [5, 11, 29],
  .mod4Three 3,
  .missingSmall 19157 4789 false [4789] 5,
  .badPrime 3833 3 1 [479],
  .mod4Three 3,
  .badPrime 19181 2 7 [5, 137],
  .mod4Three 31,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 19213 2 3 [1601],
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 19237 4809 true [3, 7, 229],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 19301 2 193 [5, 5],
  .smallFacGt 19309 1609 false [1609] 24694933 9,
  .mod4Three 3,
  .mod25,
  .badPrime 19333 2 3 [3, 3, 179],
  .mod4Three 3,
  .mod4Three 11,
  .mod9_13,
  .mod4Three 3,
  .badPrime 19373 2 1 [29, 167],
  .badPrime 19381 2 57 [5, 17],
  .mod4Three 3,
  .mod4Three 7,
  .smallFacLe 3881 97 true [97] 5821,
  .mod4Three 3,
  .badPrime 19421 2 1 [5, 971],
  .badPrime 19429 2 3 [1619],
  .mod4Three 3,
  .badPrime 3889 4 3 [3, 3, 3, 3],
  .mod4Three 7,
  .mod4Three 3
]

private theorem certChunk37_ok : checkChunk 2368 certChunk37 = true := by decide +kernel
private theorem certChunk37_len : certChunk37.length = 64 := by decide


private def certChunk38 : List KCert := [
  .smallFacGt 19469 4867 true [31, 157] 5581 5,
  .missingSmall 19477 1623 true [3, 541] 5,
  .mod4Three 3,
  .badPrime 101 2 1 [5, 5],
  .badPrime 19501 2 39 [5, 5, 5],
  .mod4Three 3,
  .badPrime 673 5 21 [],
  .mod25,
  .mod4Three 3,
  .badPrime 19541 2 1 [5, 977],
  .fermatLe 173 43 true [43],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 19597 2 3 [23, 71],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .badPrime 3929 3 1 [491],
  .mod4Three 3,
  .badPrime 19661 2 1 [5, 983],
  .mod9_13,
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 47,
  .mod4Three 3,
  .missingSmall 19709 4927 true [13, 379] 5,
  .badPrime 19717 2 93 [53],
  .mod25,
  .mod4Three 7,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 59,
  .mod4Three 3,
  .mod4Three 131,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9_3div 19813 4953 false [3, 13, 127],
  .mod4Three 3,
  .mod4Three 79,
  .mod4Three 83,
  .mod4Three 3,
  .missingSmall 19853 4963 false [7, 709] 5,
  .badPrime 19861 2 993 [5],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 43,
  .mod4Three 3,
  .mod25,
  .mod4Three 31,
  .mod4Three 3,
  .smallFacGt 19949 4987 true [4987] 1037297 5,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 19973 4993 true [4993] 5
]

private theorem certChunk38_ok : checkChunk 2432 certChunk38 = true := by decide +kernel
private theorem certChunk38_len : certChunk38.length = 64 := by decide


private def certChunk39 : List KCert := [
  .missingSmall 29 7 true [7] 5,
  .mod4Three 3,
  .smallFacGt 19997 4999 false [4999] 299941 7,
  .badPrime 4001 5 1 [5, 5, 5],
  .mod4Three 3,
  .badPrime 20021 2 91 [5, 11],
  .mod9_3div 20029 5007 false [3, 1669],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 71,
  .badPrime 20101 2 201 [5, 5],
  .mod4Three 3,
  .badPrime 20117 2 1 [47, 107],
  .mod25,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 20149 2 219 [23],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 20173 2 3 [41, 41],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 73 3 3 [3],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4049 4 1 [11, 23],
  .mod4Three 3,
  .badPrime 20261 2 1 [5, 1013],
  .badPrime 20269 2 3 [3, 563],
  .mod4Three 3,
  .badPrime 4057 3 507 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 11,
  .mod25,
  .badPrime 20333 2 13 [17, 23],
  .badPrime 20341 2 3 [3, 5, 113],
  .mod4Three 3,
  .missingSmall 20357 5089 false [7, 727] 113,
  .badPrime 4073 3 1 [509],
  .mod4Three 3,
  .badPrime 89 3 1 [11],
  .missingSmall 20389 1699 false [1699] 5,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 137 3 1 [17],
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 107,
  .mod4Three 3,
  .badPrime 181 2 3 [3, 5],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 20477 5119 true [5119] 5,
  .badPrime 17 4 1 []
]

private theorem certChunk39_ok : checkChunk 2496 certChunk39 = true := by decide +kernel
private theorem certChunk39_len : certChunk39.length = 64 := by decide


private def certChunk40 : List KCert := [
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 20509 2 3 [1709],
  .mod4Three 3,
  .mod25,
  .badPrime 20533 2 3 [29, 59],
  .mod4Three 3,
  .badPrime 20549 2 1 [11, 467],
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 43,
  .mod9_13,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4129 5 129 [],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 23,
  .mod4Three 3,
  .missingSmall 20693 5173 true [7, 739] 113,
  .mod4Three 127,
  .mod4Three 3,
  .fermatGt 20717 5179 true [5179] 7,
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 20749 5187 true [3, 7, 13, 19],
  .mod4Three 3,
  .badPrime 4153 3 3 [173],
  .badPrime 20773 2 1731 [3],
  .mod4Three 3,
  .smallFacGt 20789 5197 true [5197] 436549 7,
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 47,
  .mod4Three 3,
  .mod4Three 67,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 4177 4 3 [3, 29],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 1609 3 201 [],
  .mod25,
  .mod4Three 11,
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 20981 2 1 [5, 1049],
  .mod4Three 139,
  .mod4Three 3
]

private theorem certChunk40_ok : checkChunk 2560 certChunk40 = true := by decide +kernel
private theorem certChunk40_len : certChunk40.length = 64 := by decide


private def certChunk41 : List KCert := [
  .badPrime 4201 3 21 [5, 5],
  .badPrime 21013 2 309 [17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 109 2 3 [3, 3],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 21061 2 39 [3, 3, 3, 5],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4217 3 31 [17],
  .mod4Three 3,
  .badPrime 21101 2 211 [5, 5],
  .mod4Three 11,
  .mod4Three 3,
  .mod25,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 21149 2 1 [17, 311],
  .badPrime 21157 2 129 [41],
  .mod4Three 3,
  .mod4Three 31,
  .mod4Three 59,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 4241 4 1 [5, 53],
  .mod4Three 3,
  .badPrime 21221 2 1 [5, 1061],
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 401 4 1 [5, 5],
  .mod4Three 3,
  .missingSmall 21269 5317 true [13, 409] 53,
  .badPrime 21277 2 3 [3, 3, 197],
  .mod4Three 3,
  .mod4Three 107,
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 21317 5329 true [73, 73] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 21341 2 97 [5, 11],
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .badPrime 4273 4 3 [89],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod9_3div 21397 5349 true [3, 1783],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 31,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 4289 6 67 [],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4297 3 3 [179],
  .badPrime 21493 2 597 [3, 3],
  .mod4Three 3,
  .badPrime 137 3 1 [17]
]

private theorem certChunk41_ok : checkChunk 2624 certChunk41 = true := by decide +kernel
private theorem certChunk41_len : certChunk41.length = 64 := by decide


private def certChunk42 : List KCert := [
  .badPrime 21517 2 489 [11],
  .mod25,
  .badPrime 61 2 3 [5],
  .mod9_13,
  .mod4Three 3,
  .badPrime 21557 2 1 [17, 317],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 21589 2 21 [257],
  .mod4Three 3,
  .primeWDiv 149 37 false [37] 29 7 true [7],
  .mod9_3div 21613 5403 true [3, 1801],
  .mod4Three 3,
  .mod4Three 43,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 59,
  .badPrime 21661 2 1083 [5],
  .mod4Three 3,
  .badPrime 409 3 3 [17],
  .badPrime 4337 4 271 [],
  .mod4Three 3,
  .badPrime 21701 2 217 [5, 5],
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod25,
  .mod4Three 103,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_3div 21757 777 true [3, 7, 37],
  .mod4Three 3,
  .missingSmall 21773 5443 false [5443] 5,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 71,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 21821 2 1 [5, 1091],
  .mod4Three 83,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 131,
  .mod4Three 3,
  .missingSmall 21893 5473 false [13, 421] 53,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .mod25,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod4Three 47,
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 21997 2 39 [3, 47],
  .mod4Three 3,
  .missingSmall 22013 5503 true [5503] 5,
  .mod4Three 19
]

private theorem certChunk42_ok : checkChunk 2688 certChunk42 = true := by decide +kernel
private theorem certChunk42_len : certChunk42.length = 64 := by decide


private def certChunk43 : List KCert := [
  .mod4Three 3,
  .missingSmall 22037 5509 false [7, 787] 5,
  .badPrime 4409 3 19 [29],
  .mod4Three 3,
  .mod9_13,
  .badPrime 761 3 19 [5],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 22093 2 21 [263],
  .mod4Three 3,
  .fermatGt 22109 5527 false [5527] 5,
  .badPrime 17 4 1 [],
  .mod25,
  .badPrime 22133 2 1 [11, 503],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 22157 2 1 [29, 191],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .mod9_3div 22189 5547 true [3, 43, 43],
  .mod4Three 3,
  .badPrime 4441 3 111 [5],
  .badPrime 97 5 3 [],
  .mod4Three 3,
  .smallFacGt 22229 5557 true [5557] 2000521 7,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 197 49 true [7, 7] 5,
  .mod4Three 3,
  .missingSmall 22277 5569 true [5569] 5,
  .badPrime 4457 3 1 [557],
  .mod4Three 3,
  .badPrime 769 8 3 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod25,
  .mod4Three 23,
  .mod4Three 3,
  .missingSmall 22349 5587 true [37, 151] 593,
  .mod4Three 79,
  .mod4Three 3,
  .badPrime 1721 3 43 [5],
  .mod9_3div 22381 1119 false [3, 373],
  .mod4Three 3,
  .badPrime 22397 2 1 [11, 509],
  .badPrime 4481 7 7 [5],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 22453 2 3 [1871],
  .mod4Three 3,
  .badPrime 22469 2 1 [41, 137],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 83,
  .badPrime 22501 2 3 [3, 5, 5, 5, 5],
  .mod4Three 3,
  .mod4Three 11,
  .mod25,
  .mod4Three 3
]

private theorem certChunk43_ok : checkChunk 2752 certChunk43 = true := by decide +kernel
private theorem certChunk43_len : certChunk43.length = 64 := by decide


private def certChunk44 : List KCert := [
  .badPrime 22541 2 49 [5, 23],
  .mod9_3div 22549 5637 false [3, 1879],
  .mod4Three 3,
  .badPrime 4513 5 3 [47],
  .badPrime 22573 2 57 [3, 3, 11],
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 59,
  .mod4Three 3,
  .fermatGt 22613 5653 true [5653] 5,
  .badPrime 22621 2 39 [5, 29],
  .mod4Three 3,
  .missingSmall 22637 5659 false [5659] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 31,
  .badPrime 22669 2 3 [1889],
  .mod4Three 3,
  .mod9_13,
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 22709 5677 true [7, 811] 113,
  .badPrime 22717 2 1893 [3],
  .mod25,
  .mod4Three 127,
  .badPrime 22741 2 1137 [5],
  .mod4Three 3,
  .mod4Three 7,
  .branch5Conflict 157 13 true [13],
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 1753 3 219 [],
  .mod4Three 3,
  .badPrime 4561 4 57 [5],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .badPrime 41 3 1 [5],
  .mod4Three 3,
  .badPrime 22853 2 1 [29, 197],
  .badPrime 22861 2 381 [3, 5],
  .mod4Three 3,
  .missingSmall 22877 5719 false [7, 19, 43] 113,
  .mod4Three 23,
  .mod4Three 3,
  .badPrime 22901 2 229 [5, 5],
  .mod4Three 31,
  .mod4Three 3,
  .mod25,
  .mod4Three 19,
  .mod4Three 3,
  .badPrime 433 4 3 [3, 3],
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 22973 5743 true [5743] 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod9_13,
  .mod4Three 43,
  .mod4Three 3,
  .badPrime 23021 2 1 [5, 1151],
  .badPrime 23029 2 57 [101],
  .mod4Three 3,
  .mod4Three 11
]

private theorem certChunk44_ok : checkChunk 2816 certChunk44 = true := by decide +kernel
private theorem certChunk44_len : certChunk44.length = 64 := by decide


private def certChunk45 : List KCert := [
  .badPrime 23053 2 3 [17, 113],
  .mod4Three 3,
  .mod4Three 23,
  .mod4Three 47,
  .mod4Three 3,
  .mod4Three 7,
  .mod9_13,
  .mod4Three 3,
  .missingSmall 23117 5779 false [5779] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 73 3 3 [3],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 41 3 1 [5],
  .badPrime 23173 2 3 [1931],
  .mod4Three 3,
  .badPrime 23189 2 31 [11, 17],
  .mod9_3div 23197 5799 true [3, 1933],
  .mod4Three 3,
  .mod4Three 139,
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 4649 3 7 [83],
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 23269 1939 true [7, 277] 113,
  .mod4Three 3,
  .branch5Conflict 4657 97 false [97],
  .badPrime 23293 2 3 [3, 647],
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 7,
  .mod25,
  .smallFacGt 23333 5833 false [19, 307] 1229 5,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .missingSmall 23357 5839 true [5839] 5,
  .badPrime 4673 6 73 [],
  .mod4Three 3,
  .mod4Three 103,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 31,
  .mod9_13,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 23,
  .mod4Three 3,
  .mod4Three 47,
  .badPrime 809 3 1 [101],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 71,
  .badPrime 23509 2 3 [3, 653],
  .mod4Three 3,
  .mod25,
  .badPrime 101 2 1 [5, 5],
  .mod4Three 3,
  .badPrime 23549 2 7 [29, 29],
  .mod9_3div 23557 453 true [3, 151]
]

private theorem certChunk45_ok : checkChunk 2880 certChunk45 = true := by decide +kernel
private theorem certChunk45_len : certChunk45.length = 64 := by decide


private def certChunk46 : List KCert := [
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 23581 2 3 [3, 5, 131],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4721 4 1 [5, 59],
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 23629 2 3 [11, 179],
  .mod4Three 3,
  .badPrime 4729 3 3 [197],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 23669 5917 false [61, 97] 5,
  .badPrime 23677 2 3 [1973],
  .mod4Three 3,
  .mod4Three 19,
  .badPrime 137 3 1 [17],
  .mod4Three 3,
  .badPrime 37 2 3 [3],
  .mod25,
  .mod4Three 3,
  .badPrime 23741 2 1 [5, 1187],
  .mod4Three 11,
  .mod4Three 3,
  .mod4Three 7,
  .missingSmall 23773 1981 false [7, 283] 5,
  .mod4Three 3,
  .smallFacGt 23789 5947 true [19, 313] 42569 5,
  .badPrime 449 6 7 [],
  .mod4Three 3,
  .smallFacGt 23813 5953 false [5953] 142873 5,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 107,
  .badPrime 23869 2 39 [3, 3, 17],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod9_3div 23893 543 true [3, 181],
  .mod4Three 3,
  .missingSmall 23909 5977 false [43, 139] 173,
  .mod9_3div 23917 5979 true [3, 1993],
  .mod25,
  .mod4Three 7,
  .badPrime 89 3 1 [11],
  .mod4Three 3,
  .badPrime 23957 2 1 [53, 113],
  .badPrime 4793 3 1 [599],
  .mod4Three 3,
  .badPrime 23981 2 109 [5, 11],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4801 6 3 [5, 5],
  .mod4Three 11,
  .mod4Three 3,
  .missingSmall 24029 6007 true [6007] 5,
  .mod4Three 43,
  .mod4Three 3,
  .mod4Three 67,
  .badPrime 24061 2 3 [5, 401],
  .mod4Three 3
]

private theorem certChunk46_ok : checkChunk 2944 certChunk46 = true := by decide +kernel
private theorem certChunk46_len : certChunk46.length = 64 := by decide


private def certChunk47 : List KCert := [
  .missingSmall 24077 6019 false [13, 463] 5,
  .branch5Conflict 4817 301 true [7, 43],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 24109 2 147 [41],
  .mod4Three 3,
  .mod25,
  .missingSmall 24133 2011 false [2011] 5,
  .mod4Three 3,
  .mod4Three 19,
  .mod4Three 7,
  .mod4Three 3,
  .mod4Three 23,
  .badPrime 24181 2 1209 [5],
  .mod4Three 3,
  .badPrime 24197 2 1 [23, 263],
  .mod4Three 47,
  .mod4Three 3,
  .missingSmall 53 13 true [13] 157,
  .badPrime 24229 2 2019 [3],
  .mod4Three 3,
  .branch5Conflict 13 3 true [3],
  .mod4Three 79,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .mod4Three 19,
  .mod4Three 3,
  .missingSmall 24317 6079 true [6079] 5,
  .mod25,
  .mod4Three 3,
  .badPrime 101 2 1 [5, 5],
  .mod9_13,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 24373 2 3 [3, 677],
  .mod4Three 3,
  .lteBad 29,
  .mod4Three 31,
  .mod4Three 3,
  .badPrime 24413 2 1 [17, 359],
  .badPrime 24421 2 111 [5, 11],
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 4889 3 13 [47],
  .mod4Three 3,
  .badPrime 61 2 3 [5],
  .badPrime 24469 2 3 [2039],
  .mod4Three 3,
  .mod4Three 59,
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 24509 2 1 [11, 557],
  .badPrime 24517 2 3 [3, 3, 227],
  .mod25,
  .missingSmall 24533 6133 false [6133] 5,
  .mod4Three 11,
  .mod4Three 3,
  .mod9_13,
  .badPrime 17 4 1 [],
  .mod4Three 3,
  .mod4Three 47
]

private theorem certChunk47_ok : checkChunk 3008 certChunk47 = true := by decide +kernel
private theorem certChunk47_len : certChunk47.length = 64 := by decide


private def certChunk48 : List KCert := [
  .mod4Three 67,
  .mod4Three 3,
  .mod4Three 7,
  .mod4Three 151,
  .mod4Three 3,
  .mod4Three 11,
  .mod4Three 71,
  .mod4Three 3,
  .badPrime 89 3 1 [11],
  .mod4Three 7,
  .mod4Three 3,
  .missingSmall 24677 6169 false [31, 199] 797,
  .badPrime 4937 3 1 [617],
  .mod4Three 3,
  .badPrime 17 4 1 [],
  .badPrime 24709 2 3 [29, 71],
  .mod4Three 3,
  .mod25,
  .badPrime 24733 2 687 [3, 3],
  .mod4Three 3,
  .badPrime 24749 2 1 [23, 269],
  .mod4Three 19,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 24781 2 21 [5, 59],
  .mod4Three 3,
  .badPrime 137 3 1 [17],
  .mod4Three 11,
  .mod4Three 3,
  .badPrime 24821 2 73 [5, 17],
  .mod4Three 7,
  .mod4Three 3,
  .badPrime 4969 3 3 [3, 3, 23],
  .badPrime 857 3 1 [107],
  .mod4Three 3,
  .mod9_13,
  .missingSmall 24877 2073 false [3, 691] 13,
  .mod4Three 3,
  .mod4Three 11,
  .badPrime 37 2 3 [3],
  .mod4Three 3,
  .smallFacGt 24917 6229 true [6229] 149497 7,
  .mod25,
  .mod4Three 3,
  .mod4Three 7,
  .badPrime 61 2 3 [5],
  .mod4Three 3,
  .badPrime 4993 7 39 [],
  .mod9_13,
  .mod4Three 3,
  .missingSmall 24989 6247 true [6247] 5,
  .mod4Three 7
]

private theorem certChunk48_ok : checkChunk 3072 certChunk48 = true := by decide +kernel
private theorem certChunk48_len : certChunk48.length = 52 := by decide


private theorem h1_proved : OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro d p q n k B ε hd240 hd_odd hd9 hd_pr _ hp hq hp965 hplt _ hpq5
    h4dp h4dq hlcm hBeps hBk hk5 hk25000 hk8 hnot25 hk9_3 _ hk_pr _ hEq
  have ⟨isM, hB_def⟩ : ∃ isM : Bool, B = aurBranch d isM := by
    rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  set j := (k - 13) / 8
  have hj_lt : j < 3124 := by omega
  have hk_j : k = 8 * j + 13 := by omega
  by_cases hj_0_48 : j < 1600
  ·
    by_cases hj_0_24 : j < 832
    ·
      by_cases hj_0_12 : j < 448
      ·
        by_cases hj_0_6 : j < 256
        ·
          by_cases hj_0_3 : j < 128
          ·
            by_cases hj_0_1 : j < 64
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk0_ok (i := j - 0) (by rw [certChunk0_len]; omega)
                  have hk_eq : 8 * (0 + (j - 0)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk1_ok (i := j - 64) (by rw [certChunk1_len]; omega)
                  have hk_eq : 8 * (64 + (j - 64)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            by_cases hj_2_3 : j < 192
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk2_ok (i := j - 128) (by rw [certChunk2_len]; omega)
                  have hk_eq : 8 * (128 + (j - 128)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk3_ok (i := j - 192) (by rw [certChunk3_len]; omega)
                  have hk_eq : 8 * (192 + (j - 192)) + 13 = k := by omega
                  rwa [hk_eq] at h)
        ·
          by_cases hj_4_6 : j < 384
          ·
            by_cases hj_4_5 : j < 320
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk4_ok (i := j - 256) (by rw [certChunk4_len]; omega)
                  have hk_eq : 8 * (256 + (j - 256)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk5_ok (i := j - 320) (by rw [certChunk5_len]; omega)
                  have hk_eq : 8 * (320 + (j - 320)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk6_ok (i := j - 384) (by rw [certChunk6_len]; omega)
                have hk_eq : 8 * (384 + (j - 384)) + 13 = k := by omega
                rwa [hk_eq] at h)
      ·
        by_cases hj_7_12 : j < 640
        ·
          by_cases hj_7_9 : j < 576
          ·
            by_cases hj_7_8 : j < 512
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk7_ok (i := j - 448) (by rw [certChunk7_len]; omega)
                  have hk_eq : 8 * (448 + (j - 448)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk8_ok (i := j - 512) (by rw [certChunk8_len]; omega)
                  have hk_eq : 8 * (512 + (j - 512)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk9_ok (i := j - 576) (by rw [certChunk9_len]; omega)
                have hk_eq : 8 * (576 + (j - 576)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_10_12 : j < 768
          ·
            by_cases hj_10_11 : j < 704
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk10_ok (i := j - 640) (by rw [certChunk10_len]; omega)
                  have hk_eq : 8 * (640 + (j - 640)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk11_ok (i := j - 704) (by rw [certChunk11_len]; omega)
                  have hk_eq : 8 * (704 + (j - 704)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk12_ok (i := j - 768) (by rw [certChunk12_len]; omega)
                have hk_eq : 8 * (768 + (j - 768)) + 13 = k := by omega
                rwa [hk_eq] at h)
    ·
      by_cases hj_13_24 : j < 1216
      ·
        by_cases hj_13_18 : j < 1024
        ·
          by_cases hj_13_15 : j < 960
          ·
            by_cases hj_13_14 : j < 896
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk13_ok (i := j - 832) (by rw [certChunk13_len]; omega)
                  have hk_eq : 8 * (832 + (j - 832)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk14_ok (i := j - 896) (by rw [certChunk14_len]; omega)
                  have hk_eq : 8 * (896 + (j - 896)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk15_ok (i := j - 960) (by rw [certChunk15_len]; omega)
                have hk_eq : 8 * (960 + (j - 960)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_16_18 : j < 1152
          ·
            by_cases hj_16_17 : j < 1088
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk16_ok (i := j - 1024) (by rw [certChunk16_len]; omega)
                  have hk_eq : 8 * (1024 + (j - 1024)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk17_ok (i := j - 1088) (by rw [certChunk17_len]; omega)
                  have hk_eq : 8 * (1088 + (j - 1088)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk18_ok (i := j - 1152) (by rw [certChunk18_len]; omega)
                have hk_eq : 8 * (1152 + (j - 1152)) + 13 = k := by omega
                rwa [hk_eq] at h)
      ·
        by_cases hj_19_24 : j < 1408
        ·
          by_cases hj_19_21 : j < 1344
          ·
            by_cases hj_19_20 : j < 1280
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk19_ok (i := j - 1216) (by rw [certChunk19_len]; omega)
                  have hk_eq : 8 * (1216 + (j - 1216)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk20_ok (i := j - 1280) (by rw [certChunk20_len]; omega)
                  have hk_eq : 8 * (1280 + (j - 1280)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk21_ok (i := j - 1344) (by rw [certChunk21_len]; omega)
                have hk_eq : 8 * (1344 + (j - 1344)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_22_24 : j < 1536
          ·
            by_cases hj_22_23 : j < 1472
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk22_ok (i := j - 1408) (by rw [certChunk22_len]; omega)
                  have hk_eq : 8 * (1408 + (j - 1408)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk23_ok (i := j - 1472) (by rw [certChunk23_len]; omega)
                  have hk_eq : 8 * (1472 + (j - 1472)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk24_ok (i := j - 1536) (by rw [certChunk24_len]; omega)
                have hk_eq : 8 * (1536 + (j - 1536)) + 13 = k := by omega
                rwa [hk_eq] at h)
  ·
    by_cases hj_25_48 : j < 2368
    ·
      by_cases hj_25_36 : j < 1984
      ·
        by_cases hj_25_30 : j < 1792
        ·
          by_cases hj_25_27 : j < 1728
          ·
            by_cases hj_25_26 : j < 1664
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk25_ok (i := j - 1600) (by rw [certChunk25_len]; omega)
                  have hk_eq : 8 * (1600 + (j - 1600)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk26_ok (i := j - 1664) (by rw [certChunk26_len]; omega)
                  have hk_eq : 8 * (1664 + (j - 1664)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk27_ok (i := j - 1728) (by rw [certChunk27_len]; omega)
                have hk_eq : 8 * (1728 + (j - 1728)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_28_30 : j < 1920
          ·
            by_cases hj_28_29 : j < 1856
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk28_ok (i := j - 1792) (by rw [certChunk28_len]; omega)
                  have hk_eq : 8 * (1792 + (j - 1792)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk29_ok (i := j - 1856) (by rw [certChunk29_len]; omega)
                  have hk_eq : 8 * (1856 + (j - 1856)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk30_ok (i := j - 1920) (by rw [certChunk30_len]; omega)
                have hk_eq : 8 * (1920 + (j - 1920)) + 13 = k := by omega
                rwa [hk_eq] at h)
      ·
        by_cases hj_31_36 : j < 2176
        ·
          by_cases hj_31_33 : j < 2112
          ·
            by_cases hj_31_32 : j < 2048
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk31_ok (i := j - 1984) (by rw [certChunk31_len]; omega)
                  have hk_eq : 8 * (1984 + (j - 1984)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk32_ok (i := j - 2048) (by rw [certChunk32_len]; omega)
                  have hk_eq : 8 * (2048 + (j - 2048)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk33_ok (i := j - 2112) (by rw [certChunk33_len]; omega)
                have hk_eq : 8 * (2112 + (j - 2112)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_34_36 : j < 2304
          ·
            by_cases hj_34_35 : j < 2240
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk34_ok (i := j - 2176) (by rw [certChunk34_len]; omega)
                  have hk_eq : 8 * (2176 + (j - 2176)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk35_ok (i := j - 2240) (by rw [certChunk35_len]; omega)
                  have hk_eq : 8 * (2240 + (j - 2240)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk36_ok (i := j - 2304) (by rw [certChunk36_len]; omega)
                have hk_eq : 8 * (2304 + (j - 2304)) + 13 = k := by omega
                rwa [hk_eq] at h)
    ·
      by_cases hj_37_48 : j < 2752
      ·
        by_cases hj_37_42 : j < 2560
        ·
          by_cases hj_37_39 : j < 2496
          ·
            by_cases hj_37_38 : j < 2432
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk37_ok (i := j - 2368) (by rw [certChunk37_len]; omega)
                  have hk_eq : 8 * (2368 + (j - 2368)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk38_ok (i := j - 2432) (by rw [certChunk38_len]; omega)
                  have hk_eq : 8 * (2432 + (j - 2432)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk39_ok (i := j - 2496) (by rw [certChunk39_len]; omega)
                have hk_eq : 8 * (2496 + (j - 2496)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_40_42 : j < 2688
          ·
            by_cases hj_40_41 : j < 2624
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk40_ok (i := j - 2560) (by rw [certChunk40_len]; omega)
                  have hk_eq : 8 * (2560 + (j - 2560)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk41_ok (i := j - 2624) (by rw [certChunk41_len]; omega)
                  have hk_eq : 8 * (2624 + (j - 2624)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk42_ok (i := j - 2688) (by rw [certChunk42_len]; omega)
                have hk_eq : 8 * (2688 + (j - 2688)) + 13 = k := by omega
                rwa [hk_eq] at h)
      ·
        by_cases hj_43_48 : j < 2944
        ·
          by_cases hj_43_45 : j < 2880
          ·
            by_cases hj_43_44 : j < 2816
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk43_ok (i := j - 2752) (by rw [certChunk43_len]; omega)
                  have hk_eq : 8 * (2752 + (j - 2752)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk44_ok (i := j - 2816) (by rw [certChunk44_len]; omega)
                  have hk_eq : 8 * (2816 + (j - 2816)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk45_ok (i := j - 2880) (by rw [certChunk45_len]; omega)
                have hk_eq : 8 * (2880 + (j - 2880)) + 13 = k := by omega
                rwa [hk_eq] at h)
        ·
          by_cases hj_46_48 : j < 3072
          ·
            by_cases hj_46_47 : j < 3008
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk46_ok (i := j - 2944) (by rw [certChunk46_len]; omega)
                  have hk_eq : 8 * (2944 + (j - 2944)) + 13 = k := by omega
                  rwa [hk_eq] at h)
            ·
              exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
                h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
                (by
                  have h := checkChunk_sound certChunk47_ok (i := j - 3008) (by rw [certChunk47_len]; omega)
                  have hk_eq : 8 * (3008 + (j - 3008)) + 13 = k := by omega
                  rwa [hk_eq] at h)
          ·
            exact cert_elim_false hd240 hd_odd hd9 hd_pr hp hq hp965 hplt hpq5
              h4dp h4dq hlcm hB_def hBk hk5 hnot25 hk9_3 hk_pr hEq
              (by
                have h := checkChunk_sound certChunk48_ok (i := j - 3072) (by rw [certChunk48_len]; omega)
                have hk_eq : 8 * (3072 + (j - 3072)) + 13 = k := by omega
                rwa [hk_eq] at h)

end OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1_H1.h1_proved
