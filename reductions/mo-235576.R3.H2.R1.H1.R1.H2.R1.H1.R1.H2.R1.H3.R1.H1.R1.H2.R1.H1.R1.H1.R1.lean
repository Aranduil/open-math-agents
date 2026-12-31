import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @mjkang-estrella
-- Credit: @bigdegenenergy (abundancy model and certificate method)

/-!
Refining the subcase `61 | m` of `mo-235576`.

At exponent `18` of the prime-power factor of `61` in `m^2` (exponent `9`
in `m`), the geometric factor factors as `229 * q` with
`q = 607127818287731321660577427051`. The Jacobi symbol `J(3 | q)` equals
`-1`, so some prime divisor `r` of `q` has `J(3 | r) = -1` and hence
`3^((r - 1) / 2) != 1`, which is forbidden by the Euler obstruction. At
exponent `20` (exponent `10` in `m`), the geometric factor is divisible by
`3`, also forbidden. Therefore the exponent of `61` in `m` is at least
`11`.

The exact last-prime identity is also formalised: if `m = t * w^c` with
`w` prime, `w` not dividing `t`, then
`w = 27*t^2 / (27*t^2 - 26*sigma(t^2))` and `w | 26*sigma(t^2) + 1`.

The remaining search is split into `H1` (exponent exactly `11`) and `H2`
(exponent at least `12`), both carrying the last-prime witness condition.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

/-- Exact exponent `11` of `61` in `m`, with the last-prime witness. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    61 ∣ m → padicValNat 61 m = 11 → 61 ^ 11 ∣ m →
    (∃ w t c : ℕ, w.Prime ∧ 0 < c ∧ m = t * w ^ c ∧ ¬ w ∣ t ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≤ w) ∧
      w = 27 * t ^ 2 / (27 * t ^ 2 - 26 * sigma 1 (t ^ 2)) ∧
      w ∣ 26 * sigma 1 (t ^ 2) + 1) → False

/-- Exponent of `61` in `m` at least `12`, with the last-prime witness. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 67) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    61 ∣ m → 12 ≤ padicValNat 61 m → 61 ^ 12 ∣ m →
    (∃ w t c : ℕ, w.Prime ∧ 0 < c ∧ m = t * w ^ c ∧ ¬ w ∣ t ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≤ w) ∧
      w = 27 * t ^ 2 / (27 * t ^ 2 - 26 * sigma 1 (t ^ 2)) ∧
      w ∣ 26 * sigma 1 (t ^ 2) + 1) → False

section Helpers
open Classical

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p ^ (e + 1) - 1) / (p - 1) else ∑ i ∈ range (e + 1), p ^ i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e + 1), p ^ i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (show 0 < p - 1 by omega)]
  next => rfl

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem geom_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    geom p (n.factorization p) ∣ sigma 1 n := by
  rw [sigma_one_apply, sigma_geom hn]
  exact Finset.dvd_prod_of_mem (fun q => geom q (n.factorization q)) hp

private theorem geom_dvd_sigma_of_fac {m e : ℕ} (hm0 : m ≠ 0) (he : 0 < e)
    (hf : (m ^ 2).factorization 61 = e) : geom 61 e ∣ sigma 1 (m ^ 2) := by
  have hmem : 61 ∈ (m ^ 2).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by norm_num, Nat.dvd_of_factorization_pos ?_, pow_ne_zero 2 hm0⟩
    omega
  have h := geom_dvd_sigma (pow_ne_zero 2 hm0) hmem
  rwa [hf] at h

private theorem factorization_sq (m p : ℕ) : (m ^ 2).factorization p = 2 * m.factorization p := by
  simp [Nat.factorization_pow]

private theorem pr61 : Nat.Prime 61 := by norm_num

private theorem geom61_18_eq :
    geom 61 18 = 229 * 607127818287731321660577427051 := by
  norm_num [geom_eq]

private theorem dvd_geom61_20 : 3 ∣ geom 61 20 := by
  norm_num [geom_eq]

private theorem jacobi3_q :
    jacobiSym 3 607127818287731321660577427051 = -1 := by
  norm_num

private theorem prime_of_jacobi3 {r : ℕ} (hrp : r.Prime) (hrj : jacobiSym 3 r = -1) :
    3 < r ∧ (3 : ZMod r) ^ ((r - 1) / 2) ≠ 1 := by
  constructor
  · have hr2 : r ≠ 2 := by
      intro h
      subst r
      have h' : jacobiSym 3 2 = -1 := hrj
      norm_num at h'
    have hr3 : r ≠ 3 := by
      intro h
      subst r
      have h' : jacobiSym 3 3 = -1 := hrj
      norm_num at h'
    have := hrp.two_le
    omega
  · have hr2 : r ≠ 2 := by
      intro h
      subst r
      have h' : jacobiSym 3 2 = -1 := hrj
      norm_num at h'
    have hleg : @legendreSym r ⟨hrp⟩ 3 = -1 :=
      (@jacobiSym.legendreSym.to_jacobiSym r ⟨hrp⟩ 3).trans hrj
    have hpow := @legendreSym.eq_pow r ⟨hrp⟩ 3
    rw [hleg] at hpow
    have hodd : Odd r := hrp.odd_of_ne_two hr2
    have hdiv : r / 2 = (r - 1) / 2 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hcast : (-1 : ZMod r) = (3 : ZMod r) ^ ((r - 1) / 2) := by
      rw [hdiv] at hpow
      simpa using hpow
    intro h1
    have : (-1 : ZMod r) = 1 := by rw [hcast, h1]
    exact @ZMod.neg_one_ne_one r ⟨by have := hrp.two_le; omega⟩ this

private theorem not_nine {m : ℕ} (hm0 : m ≠ 0)
    (hfac : m.factorization 61 = 9)
    (he : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) :
    False := by
  have hsq : (m ^ 2).factorization 61 = 18 := by
    rw [factorization_sq, hfac]
  have hgeom : geom 61 18 ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma_of_fac hm0 (by norm_num) hsq
  obtain ⟨r, hrp, hrq, hrj⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one jacobi3_q
  obtain ⟨hrgt, hne1⟩ := prime_of_jacobi3 hrp hrj
  have hqgeom : 607127818287731321660577427051 ∣ geom 61 18 := by
    rw [geom61_18_eq]
    exact Nat.dvd_mul_left 607127818287731321660577427051 229
  have hrsig : r ∣ sigma 1 (m ^ 2) :=
    dvd_trans hrq (dvd_trans hqgeom hgeom)
  exact he r hrp hrgt hne1 hrsig

private theorem not_ten {m : ℕ} (hm0 : m ≠ 0)
    (hfac : m.factorization 61 = 10) (hn3 : ¬ 3 ∣ sigma 1 (m ^ 2)) : False := by
  have hsq : (m ^ 2).factorization 61 = 20 := by
    rw [factorization_sq, hfac]
  have hgeom : geom 61 20 ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma_of_fac hm0 (by norm_num) hsq
  exact hn3 (dvd_trans dvd_geom61_20 hgeom)

private theorem equation_of_sub {m : ℕ} (hm0 : m ≠ 0)
    (h : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by
  have hle : m ^ 2 ≤ sigma 1 (m ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero 2 hm0⟩)
  have hpos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  omega

private theorem last_prime_algebra {m w : ℕ} (hm0 : m ≠ 0)
    (hmain : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2)
    (hwp : w.Prime) (hwd : w ∣ m) :
    let c := padicValNat w m
    let t := m.divMaxPow w
    0 < c ∧ m = t * w ^ c ∧ ¬ w ∣ t ∧
      w = 27 * t ^ 2 / (27 * t ^ 2 - 26 * sigma 1 (t ^ 2)) ∧
      w ∣ 26 * sigma 1 (t ^ 2) + 1 := by
  dsimp only
  set c : ℕ := padicValNat w m with hcdef
  set t : ℕ := m.divMaxPow w with htdef
  have htm : t * w ^ c = m := by
    rw [htdef, hcdef]
    exact Nat.divMaxPow_mul_pow_padicValNat w m
  have hcpos : 0 < c := by
    have hpowdvd : w ^ 1 ∣ m := by simpa using hwd
    have hle : 1 ≤ padicValNat w m :=
      (Nat.pow_dvd_iff_le_padicValNat hwp.ne_one hm0).mp hpowdvd
    omega
  have hnotdvd : ¬ w ∣ t := by
    rw [htdef]
    exact Nat.not_dvd_divMaxPow hwp.one_lt hm0
  have hm2 : m ^ 2 = t ^ 2 * w ^ (2 * c) := by
    calc m ^ 2 = (t * w ^ c) ^ 2 := by rw [htm]
      _ = t ^ 2 * (w ^ c) ^ 2 := by rw [mul_pow]
      _ = t ^ 2 * w ^ (c * 2) := by rw [pow_mul]
      _ = t ^ 2 * w ^ (2 * c) := by rw [Nat.mul_comm c 2]
  have hcop : Nat.Coprime (t ^ 2) (w ^ (2 * c)) := by
    have h2 : Nat.Coprime t (w ^ (2 * c)) := hwp.coprime_pow_of_not_dvd hnotdvd
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) t (w ^ (2 * c))).mpr h2
  have hsigmam : sigma 1 (m ^ 2) = sigma 1 (t ^ 2) * sigma 1 (w ^ (2 * c)) := by
    rw [hm2]
    exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  let G : ℕ := geom w (2 * c)
  have hGsigma : sigma 1 (w ^ (2 * c)) = G := by
    dsimp [G]
    rw [geom_eq, sigma_one_apply_prime_pow hwp]
  let A : ℕ := 26 * sigma 1 (t ^ 2)
  let B : ℕ := 27 * t ^ 2
  have hA_nat : A * G + 1 = B * w ^ (2 * c) := by
    have h := hmain
    rw [hsigmam, hGsigma, hm2] at h
    dsimp [A, B]
    ring_nf at h ⊢
    exact h
  have hGmul : G * (w - 1) = w ^ (2 * c + 1) - 1 := by
    dsimp [G]
    rw [geom_eq]
    exact geom_sum_mul_of_one_le (by have := hwp.two_le; omega) (2 * c + 1)
  have hGmul_i : (G : ℤ) * ((w : ℤ) - 1) = (w : ℤ) ^ (2 * c + 1) - 1 := by
    have h1 : ((G * (w - 1) : ℕ) : ℤ) = ((w ^ (2 * c + 1) - 1 : ℕ) : ℤ) := by
      rw [hGmul]
    have hw1 : 1 ≤ w := by have := hwp.two_le; omega
    have hpow1 : 1 ≤ w ^ (2 * c + 1) := by
      have hpos : 0 < w ^ (2 * c + 1) := pow_pos hwp.pos _
      omega
    rw [Nat.cast_mul, Nat.cast_sub hw1, Nat.cast_sub hpow1, Nat.cast_pow] at h1
    simpa using h1
  set Ai : ℤ := (A : ℤ) with hAi_def
  set Bi : ℤ := (B : ℤ) with hBi_def
  set Wi : ℤ := (w : ℤ) with hWi_def
  set Gi : ℤ := (G : ℤ) with hGi_def
  set P : ℤ := Wi ^ (2 * c) with hP_def
  have hA_i : Ai * Gi + 1 = Bi * P := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hA_nat
    push_cast at h
    simpa [Ai, Bi, Gi, Wi, P] using h
  have hG_i : Gi * (Wi - 1) = P * Wi - 1 := by
    have h := hGmul_i
    rw [pow_succ] at h
    simpa [Gi, Wi, P] using h
  have hid : (Bi - (Bi - Ai) * Wi) * P = Ai + 1 - Wi := by
    linear_combination (Wi - 1) * hA_i - Ai * hG_i
  have hG_ge : w ^ (2 * c) ≤ G := by
    dsimp [G]
    rw [geom_eq]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (w ^ i)) (by simp)
  have hAn_lt_Bn : A < B := by
    have hAG : A * w ^ (2 * c) ≤ A * G := Nat.mul_le_mul_left A hG_ge
    have hBgt : A * w ^ (2 * c) < B * w ^ (2 * c) := by
      have h := Nat.add_le_add_right hAG 1
      rw [hA_nat] at h
      omega
    by_contra hnot
    have hle : B ≤ A := by omega
    exact (not_le_of_gt hBgt) (Nat.mul_le_mul_right (w ^ (2 * c)) hle)
  let D : ℕ := B - A
  have hDpos : 0 < D := Nat.sub_pos_of_lt hAn_lt_Bn
  have hDcast : (D : ℤ) = Bi - Ai := by
    dsimp [D]
    rw [Nat.cast_sub hAn_lt_Bn.le]
  have hWi_pos : 0 < Wi := by
    dsimp [Wi]
    exact_mod_cast hwp.pos
  have hW_ge2 : 2 ≤ Wi := by
    dsimp [Wi]
    exact_mod_cast hwp.two_le
  have hAi0 : 0 ≤ Ai := by
    dsimp [Ai, A]
    positivity
  have hGi_ge : Wi ^ (2 * c) ≤ Gi := by
    dsimp [Gi, Wi]
    exact_mod_cast hG_ge
  have hWpow_pos : 0 < Wi ^ (2 * c) := pow_pos hWi_pos _
  have hP_pos : 0 < P := by
    rw [hP_def]
    exact hWpow_pos
  have h2c : 2 ≤ 2 * c := by omega
  have hP_ge_sq : Wi ^ 2 ≤ P := by
    rw [hP_def]
    exact pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ Wi) h2c
  have hnonneg : 0 ≤ Bi - (Bi - Ai) * Wi := by
    by_contra hneg
    have hlt : Bi - (Bi - Ai) * Wi ≤ -1 := by omega
    have hL : (Bi - (Bi - Ai) * Wi) * P ≤ - P := by
      have h := mul_le_mul_of_nonneg_right hlt hP_pos.le
      simpa using h
    have hR : 1 - Wi ≤ Ai + 1 - Wi := by omega
    have hWsq : 0 < Wi ^ 2 - Wi + 1 := by
      nlinarith [sq_nonneg (Wi - 1), hWi_pos]
    have hWbig : Wi - 1 < P := by linarith
    have hRL : - P < 1 - Wi := by linarith
    rw [hid] at hL
    linarith
  have hG_gt : w ^ (2 * c) + 1 ≤ G := by
    dsimp [G]
    rw [geom_eq, Finset.sum_range_succ]
    have hmem : 0 ∈ Finset.range (2 * c) := by
      rw [Finset.mem_range]
      omega
    have h0 : 1 ≤ ∑ i ∈ Finset.range (2 * c), w ^ i := by
      have h := Finset.single_le_sum (fun i _ => Nat.zero_le (w ^ i)) hmem
      simpa using h
    omega
  have hGi_gt : Wi ^ (2 * c) + 1 ≤ Gi := by
    dsimp [Gi, Wi]
    exact_mod_cast hG_gt
  have hGi_gtP : P + 1 ≤ Gi := by
    rw [hP_def]
    exact hGi_gt
  have hDi_mul : (Bi - Ai) * P = Ai * (Gi - P) + 1 := by
    linear_combination -hA_i
  have hDiGt : Ai + 1 - Wi < (Bi - Ai) * P := by
    have hdiff : 1 ≤ Gi - P := by linarith
    have hmul : Ai ≤ Ai * (Gi - P) := by
      have h := mul_le_mul_of_nonneg_left hdiff hAi0
      simpa using h
    rw [hDi_mul]
    linarith
  have hltD : Bi - (Bi - Ai) * Wi < Bi - Ai := by
    by_contra hnot
    have hge : Bi - Ai ≤ Bi - (Bi - Ai) * Wi := by omega
    have hmul : (Bi - Ai) * P ≤ (Bi - (Bi - Ai) * Wi) * P :=
      mul_le_mul_of_nonneg_right hge hP_pos.le
    rw [hid] at hmul
    linarith
  have hDw_le_B : D * w ≤ B := by
    by_contra hnot
    have hlt : B < D * w := by omega
    have hltz : (B : ℤ) < (D : ℤ) * (w : ℤ) := by exact_mod_cast hlt
    have hnonneg' : (D : ℤ) * (w : ℤ) ≤ (B : ℤ) := by
      have h := hnonneg
      rw [← hDcast, hBi_def, hWi_def] at h
      linarith
    linarith
  have hltD_nat : B - D * w < D := by
    by_contra hnot
    have hge : D ≤ B - D * w := by omega
    have hgez : (D : ℤ) ≤ ((B - D * w : ℕ) : ℤ) := by exact_mod_cast hge
    have hcast_sub : ((B - D * w : ℕ) : ℤ) = (B : ℤ) - (D : ℤ) * (w : ℤ) := by
      rw [Nat.cast_sub hDw_le_B, Nat.cast_mul D w]
    have hltD' : (B : ℤ) - (D : ℤ) * (w : ℤ) < (D : ℤ) := by
      have h := hltD
      rw [← hDcast, hBi_def, hWi_def] at h
      exact h
    rw [hcast_sub] at hgez
    linarith
  have hfloor : B / D = w := by
    have h1 : w ≤ B / D := by
      rw [Nat.le_div_iff_mul_le hDpos]
      rw [Nat.mul_comm]
      exact hDw_le_B
    have h2 : B / D < w + 1 := by
      rw [Nat.div_lt_iff_lt_mul hDpos]
      have hmul : D * (w + 1) = D * w + D := by ring
      have hlt : B < D * (w + 1) := by omega
      rwa [Nat.mul_comm (w + 1) D]
    omega
  have hA1_ge_w : w ≤ A + 1 := by
    have hR : (0 : ℤ) ≤ (A : ℤ) + 1 - (w : ℤ) := by
      rw [← hAi_def, ← hWi_def, ← hid]
      exact mul_nonneg hnonneg hP_pos.le
    have hR' : (w : ℤ) ≤ (A : ℤ) + 1 := by linarith
    exact_mod_cast hR'
  have hEeq : (B - D * w) * w ^ (2 * c) = A + 1 - w := by
    have hcast : (((B - D * w) * w ^ (2 * c) : ℕ) : ℤ) = ((A + 1 - w : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hA1_ge_w, Nat.cast_add, Nat.cast_one]
      have hE' : ((B - D * w : ℕ) : ℤ) = Bi - (Bi - Ai) * Wi := by
        rw [Nat.cast_sub hDw_le_B, Nat.cast_mul D w, ← hBi_def, ← hWi_def, hDcast]
      rw [hE']
      have hA' : (A : ℤ) = Ai := hAi_def.symm
      have hW' : (w : ℤ) = Wi := hWi_def.symm
      rw [hA', hW', ← hP_def]
      exact hid
    exact_mod_cast hcast
  have hdiv : w ∣ A + 1 := by
    have hA1_eq : A + 1 = (B - D * w) * w ^ (2 * c) + w := by omega
    rw [hA1_eq]
    apply Nat.dvd_add
    · exact dvd_mul_of_dvd_right (dvd_pow_self w (by omega : 2 * c ≠ 0)) (B - D * w)
    · exact Nat.dvd_refl w
  refine ⟨hcpos, htm.symm, hnotdvd, ?_, ?_⟩
  · simpa [D, B, A] using hfloor.symm
  · simpa [A] using hdiv

private theorem last_prime_exists {m : ℕ} (hm0 : m ≠ 0)
    (hcard : m.primeFactors.card ≠ 0)
    (hmain : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2) :
    ∃ w t c : ℕ, w.Prime ∧ 0 < c ∧ m = t * w ^ c ∧ ¬ w ∣ t ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≤ w) ∧
      w = 27 * t ^ 2 / (27 * t ^ 2 - 26 * sigma 1 (t ^ 2)) ∧
      w ∣ 26 * sigma 1 (t ^ 2) + 1 := by
  have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
  let w := m.primeFactors.max' hne
  have hwmem : w ∈ m.primeFactors := Finset.max'_mem _ _
  have hwp : w.Prime := Nat.prime_of_mem_primeFactors hwmem
  have hwd : w ∣ m := Nat.dvd_of_mem_primeFactors hwmem
  have hwmax : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ w := by
    intro p hp hpd
    exact Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩)
  let t := m.divMaxPow w
  let c := padicValNat w m
  have h := last_prime_algebra hm0 hmain hwp hwd
  dsimp only at h
  obtain ⟨hcpos, htm, hnot, hfloor, hdiv⟩ := h
  exact ⟨w, t, c, hwp, hcpos, htm, hnot, hwmax, hfloor, hdiv⟩

end Helpers

theorem main : H1 → H2 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hodd hc6 hlb hle hm3 hm7 hr29 hr83 he hn3 hn5 hn7 hn17 hn19 hn29
    hn31 hn41 hn43 hn53 hn67 h13 h4d heq h61 h61pow9
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hmain : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := equation_of_sub hm0 heq
  have hk9 : 9 ≤ m.factorization 61 :=
    (Nat.Prime.pow_dvd_iff_le_factorization pr61 hm0).mp h61pow9
  have hk9ne : m.factorization 61 ≠ 9 := fun hf => not_nine hm0 hf he
  have hk10ne : m.factorization 61 ≠ 10 := fun hf => not_ten hm0 hf hn3
  have hk : 11 ≤ m.factorization 61 := by omega
  have hcardne : m.primeFactors.card ≠ 0 := by omega
  have hlast := last_prime_exists hm0 hcardne hmain
  have hdef61 : m.factorization 61 = padicValNat 61 m :=
    Nat.factorization_def m pr61
  by_cases hk11 : m.factorization 61 = 11
  · have hpad_eq : padicValNat 61 m = 11 := by
      rw [← hdef61]
      exact hk11
    have hpow11 : 61 ^ 11 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization pr61 hm0).mpr (by omega)
    exact h1 m hodd hc6 hlb hle hm3 hm7 hr29 hr83 he hn3 hn5 hn7 hn17 hn19 hn29
      hn31 hn41 hn43 hn53 hn67 h13 h4d heq h61 hpad_eq hpow11 hlast
  · have hk12 : 12 ≤ m.factorization 61 := by omega
    have hpad12 : 12 ≤ padicValNat 61 m := by
      rw [← hdef61]
      exact hk12
    have hpow12 : 61 ^ 12 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization pr61 hm0).mpr hk12
    exact h2 m hodd hc6 hlb hle hm3 hm7 hr29 hr83 he hn3 hn5 hn7 hn17 hn19 hn29
      hn31 hn41 hn43 hn53 hn67 h13 h4d heq h61 hpad12 hpow12 hlast

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
