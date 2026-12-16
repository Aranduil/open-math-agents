import OMAReductions.R_oeis_a274721_R1

/-!
Unconditional proof of OMA.R_oeis_a274721_R1.H1:
For all n > 4, there is no k < 5^n such that 13^n ∣ k^2 + 1.

- For 5 ≤ n ≤ 800: certified by @NIGHTPURI's Newton-lift band checker `passes 13 800 50 5 143044`.
- For n > 800: Gaussian Padé approximants in ℤ[i] with X = -119 + 120i and Y = -120 + 119i.
-/

namespace A274721_H1

/-! ### Part 1: Small exponents 5 ≤ n ≤ 800 via Newton-lift bands -/

lemma twoRoots {p n x y : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 0 < n)
    (hx : p ^ n ∣ x ^ 2 + 1) (hy : p ^ n ∣ y ^ 2 + 1) (hle : x ≤ y) :
    p ^ n ∣ y - x ∨ p ^ n ∣ x + y := by
  have hx' : p ∣ x ^ 2 + 1 := (dvd_pow_self p hn.ne').trans hx
  have hnox : ¬ p ∣ x := by
    intro hd
    have h1 := Nat.dvd_sub hx' (dvd_pow hd (by decide : 2 ≠ 0))
    rw [Nat.add_sub_cancel_left] at h1
    exact hp.not_dvd_one h1
  have hdiff : p ^ n ∣ (y - x) * (x + y) := by
    have h := Nat.dvd_sub hy hx
    rw [Nat.add_sub_add_right] at h
    have heq : (y - x) * (x + y) = y ^ 2 - x ^ 2 := by
      have hsq : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
      zify [hle, hsq]
      ring
    rw [heq]
    exact h
  by_cases hd : p ∣ y - x
  · left
    apply (Nat.Coprime.pow_left n (hp.coprime_iff_not_dvd.mpr _)).dvd_of_dvd_mul_right hdiff
    intro hsum
    have h2 := Nat.dvd_sub hsum hd
    rw [show x + y - (y - x) = 2 * x by omega] at h2
    exact (hp.dvd_mul.mp h2).elim
      (fun e => (Nat.not_le_of_lt hp2) (Nat.le_of_dvd (by decide) e)) hnox
  · exact Or.inr
      ((Nat.Coprime.pow_left n (hp.coprime_iff_not_dvd.mpr hd)).dvd_of_dvd_mul_left hdiff)

lemma separated {p n x y : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 0 < n)
    (hx : p ^ n ∣ x ^ 2 + 1) (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) : p ^ n ≤ x + y := by
  rcases hne.lt_or_gt with lt | gt
  · rcases twoRoots hp hp2 hn hx hy lt.le with d | d
    · exact (Nat.le_of_dvd (by omega) d).trans (by omega)
    · exact Nat.le_of_dvd (by omega) d
  · rcases twoRoots hp hp2 hn hy hx gt.le with d | d
    · exact (Nat.le_of_dvd (by omega) d).trans (by omega)
    · rw [Nat.add_comm]
      exact Nat.le_of_dvd (by omega) d

lemma band {p s e r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : 0 < s)
    (hr : p ^ s ∣ r ^ 2 + 1) (hl : 5 ^ e ≤ r) (hh : r + 5 ^ e ≤ p ^ s) :
    ∀ n x : ℕ, s ≤ n → n ≤ e → x < 5 ^ n → ¬ p ^ n ∣ x ^ 2 + 1 := by
  intro n x hn he hx hd
  have sep := separated hp hp2 hs ((Nat.pow_dvd_pow p hn).trans hd) hr
    (lt_of_lt_of_le hx ((Nat.pow_le_pow_right (by decide : 0 < 5) he).trans hl)).ne
  have := Nat.pow_le_pow_right (by decide : 0 < 5) he
  omega

def passes (p stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => decide (stop < s)
  | k + 1, s, r =>
    if stop < s then true
    else
      let e := min stop (s + s / 2 - 1)
      decide (0 < s ∧ p ^ s ∣ r ^ 2 + 1 ∧ 5 ^ e ≤ r ∧ r + 5 ^ e ≤ p ^ s) &&
        passes p stop k (e + 1) (r * (r ^ 2 + 3) / 2 % p ^ (e + 1))

lemma passesSound {p stop k s r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ok : passes p stop k s r = true) :
    ∀ n x : ℕ, s ≤ n → n ≤ stop → x < 5 ^ n → ¬ p ^ n ∣ x ^ 2 + 1 := by
  intro n x
  induction k generalizing s r with
  | zero =>
    simp only [passes, decide_eq_true_eq] at ok
    intro hs hn
    omega
  | succ k ih =>
    intro hs hn hx
    rw [passes, if_neg (by omega)] at ok
    obtain ⟨good, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos, hr, lo, hi⟩ := of_decide_eq_true good
    by_cases h : n ≤ min stop (s + s / 2 - 1)
    · exact band hp hp2 pos hr lo hi n x hs h hx
    · exact ih rest (by omega) hn hx

lemma passes_13_800 : passes 13 800 50 5 143044 = true := by
  decide +kernel

lemma small_range {n : ℕ} (hn1 : 4 < n) (hn2 : n ≤ 800) :
    ¬ ∃ k < 5 ^ n, 13 ^ n ∣ k ^ 2 + 1 := by
  rintro ⟨k, hk_lt, hk_dvd⟩
  exact passesSound (by decide) (by decide) passes_13_800 n k (by omega) hn2 hk_lt hk_dvd

/-! ### Part 2: Binomial identities and remainder polynomial in ℤ[Z] -/

open Polynomial in
lemma one_sub_X_pow_mul_inv_trunc (b r : ℕ) :
    ∀ k ≤ r, ((1 - X : ℤ[X]) ^ (b + 1) *
      ∑ j ∈ Finset.range (r + 1), C (Nat.choose (b + j) j : ℤ) * X ^ j).coeff k =
      if k = 0 then 1 else 0 := by
  induction b with
  | zero =>
    intro k hk
    have hmul : (1 - X : ℤ[X]) ^ 1 *
        ∑ j ∈ Finset.range (r + 1), C (Nat.choose (0 + j) j : ℤ) * X ^ j =
        1 - X ^ (r + 1) := by
      simp only [pow_one, zero_add, Nat.choose_self, Nat.cast_one, C_1, one_mul]
      rw [sub_mul, one_mul]
      have hshift : X * ∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ j =
          ∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hshift, Finset.sum_range_succ (fun j => (X : ℤ[X]) ^ (j + 1)) r,
        Finset.sum_range_succ' (fun j => (X : ℤ[X]) ^ j) r, pow_zero]
      ring
    rw [hmul, coeff_sub, coeff_one, coeff_X_pow]
    have hne : k ≠ r + 1 := by omega
    simp [hne]
  | succ b ih =>
    intro k hk
    let g := fun (bb : ℕ) =>
      ∑ j ∈ Finset.range (r + 1), C (Nat.choose (bb + j) j : ℤ) * X ^ j
    have hg_coeff : ∀ bb m, (g bb).coeff m =
        if m ≤ r then (Nat.choose (bb + m) m : ℤ) else 0 := by
      intro bb m
      simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      have hterm : ∀ j ∈ Finset.range (r + 1),
          (Nat.choose (bb + j) j : ℤ) * (if m = j then 1 else 0) =
            if m = j then (Nat.choose (bb + m) m : ℤ) else 0 := by
        intro j _
        split_ifs with hjm
        · rw [hjm]; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp only [Finset.mem_range]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    have hstep : (1 - X : ℤ[X]) * g (b + 1) =
        g b - C (Nat.choose (b + 1 + r) r : ℤ) * X ^ (r + 1) := by
      apply Polynomial.ext
      intro m
      rw [sub_mul, one_mul, coeff_sub, coeff_sub]
      by_cases hm0 : m = 0
      · subst hm0
        rw [coeff_X_mul_zero, sub_zero, hg_coeff, hg_coeff, coeff_C_mul, coeff_X_pow]
        simp
      · have hm1 : m - 1 + 1 = m := by omega
        rw [← hm1, coeff_X_mul]
        rw [hm1, hg_coeff, hg_coeff, hg_coeff, coeff_C_mul, coeff_X_pow]
        by_cases hmr : m ≤ r
        · have hm1r : m - 1 ≤ r := by omega
          have hne : m ≠ r + 1 := by omega
          rw [if_pos hmr, if_pos hm1r, if_pos hmr, if_neg hne, mul_zero, sub_zero]
          have hch2 : Nat.choose (b + 1 + m) m =
              Nat.choose (b + m) m + Nat.choose (b + 1 + (m - 1)) (m - 1) := by
            conv_lhs => rw [show b + 1 + m = (b + m) + 1 by omega, show m = (m - 1) + 1 by omega]
            rw [Nat.choose_succ_succ, Nat.succ_eq_add_one,
                show b + 1 + (m - 1) = b + m by omega, show m - 1 + 1 = m by omega, add_comm]
          zify [hch2]
          omega
        · by_cases hmr1 : m = r + 1
          · subst hmr1
            have h1 : ¬ r + 1 ≤ r := by omega
            have h2 : r + 1 - 1 ≤ r := by omega
            rw [if_neg h1, if_pos h2, if_neg h1, if_pos rfl]
            simp
          · have h1 : ¬ m ≤ r := by omega
            have h2 : ¬ m - 1 ≤ r := by omega
            have hne : m ≠ r + 1 := by omega
            rw [if_neg h1, if_neg h2, if_neg h1, if_neg hne]
            simp
    have hpow : (1 - X : ℤ[X]) ^ (b + 1 + 1) * g (b + 1) =
        (1 - X : ℤ[X]) ^ (b + 1) * ((1 - X : ℤ[X]) * g (b + 1)) := by ring
    rw [hpow, hstep, mul_sub, coeff_sub]
    have hkill : ((1 - X : ℤ[X]) ^ (b + 1) *
        (C (Nat.choose (b + 1 + r) r : ℤ) * X ^ (r + 1))).coeff k = 0 := by
      have hre : (1 - X : ℤ[X]) ^ (b + 1) *
          (C (Nat.choose (b + 1 + r) r : ℤ) * X ^ (r + 1)) =
          X ^ (r + 1) * ((1 - X : ℤ[X]) ^ (b + 1) * C (Nat.choose (b + 1 + r) r : ℤ)) := by
        ring
      rw [hre, coeff_X_pow_mul']
      have hlt : ¬ r + 1 ≤ k := by omega
      simp [hlt]
    rw [hkill, sub_zero]
    exact ih k hk

lemma choose_mul_choose_shift {s r j m : ℕ} (hj : j ≤ r) (hr : r < s) (hm : m ≤ s + r) :
    Nat.choose (s + r) (r - j) * Nat.choose (s + j) m =
      Nat.choose (s + r) m * Nat.choose (s + r - m) (r - j) := by
  have h1 : Nat.choose (s + r) (r - j) = Nat.choose (s + r) (s + j) := by
    rw [← Nat.choose_symm (by omega : r - j ≤ s + r)]
    congr 1
    omega
  rw [h1]
  by_cases hmsj : m ≤ s + j
  · have hmul := Nat.choose_mul hmsj (n := s + r)
    rw [hmul]
    congr 1
    rw [← Nat.choose_symm (by omega : s + j - m ≤ s + r - m)]
    congr 1
    omega
  · have hzero1 : Nat.choose (s + j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hzero2 : Nat.choose (s + r - m) (r - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero1, hzero2, mul_zero, mul_zero]

def padeCoeff (s r j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (r - j + 1) *
    ((Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j : ℕ) : ℤ)

open Polynomial in
lemma one_sub_X_pow_coeff (d j : ℕ) :
    ((1 - X : ℤ[X]) ^ d).coeff j = (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ((-X : ℤ[X]) ^ i * (d.choose i : ℤ[X])).coeff j =
        if j = i then (-1 : ℤ) ^ j * (Nat.choose d j : ℤ) else 0 := by
    intro i _
    have hpow : (-X : ℤ[X]) ^ i * (d.choose i : ℤ[X]) =
        C ((-1 : ℤ) ^ i * (Nat.choose d i : ℤ)) * X ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp only [C_neg, C_1, map_mul, map_pow, C_eq_natCast]
      push_cast
      ring
    rw [hpow, coeff_C_mul, coeff_X_pow]
    split_ifs with hij
    · subst hij; ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hjd : j < d + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact if_neg hij.symm
    · intro hj; exact absurd (Finset.mem_range.mpr hjd) hj
  · rw [Finset.sum_eq_zero]
    · have h0 : Nat.choose d j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · intro i hi; rw [Finset.mem_range] at hi; exact if_neg (by omega)

open Polynomial in
lemma pade_coeff_identity_poly {s r d : ℕ} (hr : r < s) :
    (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) *
        (Nat.choose d (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) =
      ((1 - X : ℤ[X]) ^ d *
        ∑ j ∈ Finset.range (r + 1), C (Nat.choose (s - r - 1 + j) j : ℤ) * X ^ j).coeff r := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect (fun j => (-1 : ℤ) ^ (r - j) *
    (Nat.choose d (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) (r + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : r - (r - j) = j := by omega
  rw [hsub]
  have hc1 := one_sub_X_pow_coeff d j
  have hc2 : (∑ i ∈ Finset.range (r + 1),
      C (Nat.choose (s - r - 1 + i) i : ℤ) * X ^ i).coeff (r - j) =
      (Nat.choose (s - r - 1 + (r - j)) (r - j) : ℤ) := by
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (r - j)]
    · simp
    · intro i _ hij; exact if_neg hij.symm
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hc1, hc2]
  try ring

open Polynomial in
lemma pade_sum_le_2r {s r m : ℕ} (hr : r < s) (hm : m ≤ 2 * r) :
    (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ)) =
      - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ r * (Nat.choose (2 * r - m) r : ℤ) := by
  have hms : m ≤ s + r := by omega
  have h1 : ∀ j ∈ Finset.range (r + 1),
      padeCoeff s r j * (Nat.choose (s + j) m : ℤ) =
        - (Nat.choose (s + r) m : ℤ) * ((-1 : ℤ) ^ (r - j) *
          (Nat.choose (s + r - m) (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch := choose_mul_choose_shift hjr hr hms
    unfold padeCoeff
    have hcast : (Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (s + j) m : ℤ) =
        (Nat.choose (s + r) m : ℤ) * (Nat.choose (s + r - m) (r - j) : ℤ) := by
      exact_mod_cast hch
    calc (-1 : ℤ) ^ (r - j + 1) *
          ((Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j : ℕ) : ℤ) *
          (Nat.choose (s + j) m : ℤ)
      _ = - ((-1 : ℤ) ^ (r - j)) *
            ((Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (s + j) m : ℤ)) *
            (Nat.choose (s - r - 1 + j) j : ℤ) := by push_cast; ring
      _ = - (Nat.choose (s + r) m : ℤ) * ((-1 : ℤ) ^ (r - j) *
            (Nat.choose (s + r - m) (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
          rw [hcast]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, pade_coeff_identity_poly hr]
  set b := s - r - 1
  have hd : s + r - m = (b + 1) + (2 * r - m) := by omega
  let g : ℤ[X] := ∑ j ∈ Finset.range (r + 1), C (Nat.choose (b + j) j : ℤ) * X ^ j
  have hmul : (1 - X : ℤ[X]) ^ (s + r - m) * g =
      (1 - X : ℤ[X]) ^ (2 * r - m) * ((1 - X : ℤ[X]) ^ (b + 1) * g) := by
    rw [hd, pow_add]
    ring
  rw [hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : (∑ x ∈ Finset.range (r + 1),
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (r - x) *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x) =
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff r := by
    have h0 : ∀ x ∈ Finset.range (r + 1),
        ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (r - x) *
          ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x =
          if x = 0 then ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff r else 0 := by
      intro x hx
      have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have htrunc := one_sub_X_pow_mul_inv_trunc b r x hxr
      dsimp only [g]
      rw [htrunc]
      split_ifs with hx0
      · subst hx0; simp
      · simp
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx0; exact if_neg hx0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) hmem
  have hsum2 : (∑ x ∈ Finset.range (r + 1),
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff x *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (r - x)) =
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff r := by
    rw [← Finset.sum_range_reflect (fun x =>
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff x *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (r - x)) (r + 1)]
    simp only [Nat.add_sub_cancel]
    have hcongr : (∑ x ∈ Finset.range (r + 1),
        ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (r - x) *
          ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (r - (r - x))) =
        ∑ x ∈ Finset.range (r + 1),
          ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (r - x) *
            ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Nat.sub_sub_self hxr]
    rw [hcongr, hsum]
  rw [hsum2, one_sub_X_pow_coeff]
  ring

open Polynomial in
lemma pade_sum_gt_2r {s r m : ℕ} (hr : r < s) (hm1 : 2 * r + 1 ≤ m) (hm2 : m ≤ s + r) :
    (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ)) =
      - ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) := by
  have h1 : ∀ j ∈ Finset.range (r + 1),
      padeCoeff s r j * (Nat.choose (s + j) m : ℤ) =
        - (Nat.choose (s + r) m : ℤ) * ((-1 : ℤ) ^ (r - j) *
          (Nat.choose (s + r - m) (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch := choose_mul_choose_shift hjr hr hm2
    unfold padeCoeff
    have hcast : (Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (s + j) m : ℤ) =
        (Nat.choose (s + r) m : ℤ) * (Nat.choose (s + r - m) (r - j) : ℤ) := by
      exact_mod_cast hch
    calc (-1 : ℤ) ^ (r - j + 1) *
          ((Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j : ℕ) : ℤ) *
          (Nat.choose (s + j) m : ℤ)
      _ = - ((-1 : ℤ) ^ (r - j)) *
            ((Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (s + j) m : ℤ)) *
            (Nat.choose (s - r - 1 + j) j : ℤ) := by push_cast; ring
      _ = - (Nat.choose (s + r) m : ℤ) * ((-1 : ℤ) ^ (r - j) *
            (Nat.choose (s + r - m) (r - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
          rw [hcast]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, pade_coeff_identity_poly hr]
  set b := s - r - 1
  set c := m - 2 * r - 1
  have hbc : b + 1 = (s + r - m) + (c + 1) := by omega
  let g : ℤ[X] := ∑ j ∈ Finset.range (r + 1), C (Nat.choose (b + j) j : ℤ) * X ^ j
  let h : ℤ[X] := ∑ j ∈ Finset.range (r + 1), C (Nat.choose (c + j) j : ℤ) * X ^ j
  let fg := (1 - X : ℤ[X]) ^ (s + r - m) * g
  have hprod : fg * ((1 - X : ℤ[X]) ^ (c + 1) * h) = ((1 - X : ℤ[X]) ^ (b + 1) * g) * h := by
    simp only [fg]
    rw [show (1 - X : ℤ[X]) ^ (b + 1) = (1 - X : ℤ[X]) ^ (s + r - m) * (1 - X : ℤ[X]) ^ (c + 1)
      by rw [← pow_add, hbc]]
    ring
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff r) hprod
  rw [coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hlhs : (∑ x ∈ Finset.range (r + 1),
      fg.coeff x * ((1 - X : ℤ[X]) ^ (c + 1) * h).coeff (r - x)) = fg.coeff r := by
    have h0 : ∀ x ∈ Finset.range (r + 1),
        fg.coeff x * ((1 - X : ℤ[X]) ^ (c + 1) * h).coeff (r - x) =
          if x = r then fg.coeff r else 0 := by
      intro x hx
      have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have htrunc := one_sub_X_pow_mul_inv_trunc c r (r - x) (Nat.sub_le r x)
      dsimp only [h]
      rw [htrunc]
      by_cases hx0 : x = r
      · rw [hx0, Nat.sub_self, if_pos rfl, if_pos rfl, mul_one]
      · have hne : r - x ≠ 0 := by omega
        rw [if_neg hne, if_neg hx0, mul_zero]
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr; exact if_neg hxr
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem
  have hrhs : (∑ x ∈ Finset.range (r + 1),
      ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x * h.coeff (r - x)) = h.coeff r := by
    have h0 : ∀ x ∈ Finset.range (r + 1),
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x * h.coeff (r - x) =
          if x = 0 then h.coeff r else 0 := by
      intro x hx
      have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have htrunc := one_sub_X_pow_mul_inv_trunc b r x hxr
      dsimp only [g]
      rw [htrunc]
      split_ifs with hx0
      · subst hx0; simp
      · simp
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx0; exact if_neg hx0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) hmem
  rw [hlhs, hrhs] at hcoeff
  have hh : h.coeff r = (Nat.choose (m - r - 1) r : ℤ) := by
    simp only [h, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r]
    · have hc_eq : c + r = m - r - 1 := by omega
      simp [hc_eq]
    · intro x _ hxr; exact if_neg hxr.symm
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem
  rw [hcoeff, hh]
  push_cast
  try ring

open Polynomial in
lemma pade_sum_le_r {s r m : ℕ} (hr : r < s) (hm : m ≤ r) :
    (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) =
      - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ r * (Nat.choose (2 * r - m) r : ℤ) := by
  have hsplit : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) =
      ∑ j ∈ Finset.range (r - m + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r - m + 1 ≤ r + 1))]
    intro j hj1 hj2
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    have hj_gt : r - m < j := by
      rw [Finset.mem_range] at hj2
      omega
    have h0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  rw [hsplit]
  have h1 : ∀ j ∈ Finset.range (r - m + 1),
      padeCoeff s r j * (Nat.choose (r - j) m : ℤ) =
        - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (r - m - j) *
          (Nat.choose (s + r - m) (r - m - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
    intro j hj
    have hjrm : j ≤ r - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmrj : m ≤ r - j := Nat.le_sub_of_add_le (by rw [add_comm]; exact Nat.add_le_of_le_sub hm hjrm)
    have hch := Nat.choose_mul hmrj (n := s + r)
    unfold padeCoeff
    have hcast : (Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (r - j) m : ℤ) =
        (Nat.choose (s + r) m : ℤ) * (Nat.choose (s + r - m) (r - j - m) : ℤ) := by
      exact_mod_cast hch
    have hsub : r - j - m = r - m - j := by omega
    rw [hsub] at hcast
    have hexp : (-1 : ℤ) ^ (r - j + 1) = - ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (r - m - j)) := by
      rw [← pow_add, show m + (r - m - j) = r - j by omega, pow_succ]
      ring
    calc (-1 : ℤ) ^ (r - j + 1) *
          ((Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j : ℕ) : ℤ) *
          (Nat.choose (r - j) m : ℤ)
      _ = (-1 : ℤ) ^ (r - j + 1) *
            ((Nat.choose (s + r) (r - j) : ℤ) * (Nat.choose (r - j) m : ℤ)) *
            (Nat.choose (s - r - 1 + j) j : ℤ) := by push_cast; ring
      _ = - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (r - m - j) *
            (Nat.choose (s + r - m) (r - m - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) := by
          rw [hcast, hexp]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  set rm := r - m
  have hpoly : (∑ j ∈ Finset.range (rm + 1), (-1 : ℤ) ^ (rm - j) *
      (Nat.choose (s + r - m) (rm - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) =
      ((1 - X : ℤ[X]) ^ (s + r - m) *
        ∑ j ∈ Finset.range (rm + 1), C (Nat.choose (s - r - 1 + j) j : ℤ) * X ^ j).coeff rm := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect (fun j => (-1 : ℤ) ^ (rm - j) *
      (Nat.choose (s + r - m) (rm - j) : ℤ) * (Nat.choose (s - r - 1 + j) j : ℤ)) (rm + 1)]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ rm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : rm - (rm - j) = j := by omega
    rw [hsub]
    have hc1 := one_sub_X_pow_coeff (s + r - m) j
    have hc2 : (∑ i ∈ Finset.range (rm + 1),
        C (Nat.choose (s - r - 1 + i) i : ℤ) * X ^ i).coeff (rm - j) =
        (Nat.choose (s - r - 1 + (rm - j)) (rm - j) : ℤ) := by
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (rm - j)]
      · simp
      · intro i _ hij; exact if_neg hij.symm
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hc1, hc2]
    try ring
  rw [hpoly]
  set b := s - r - 1
  have hd : s + r - m = (b + 1) + (2 * r - m) := by omega
  let g : ℤ[X] := ∑ j ∈ Finset.range (rm + 1), C (Nat.choose (b + j) j : ℤ) * X ^ j
  have hmul : (1 - X : ℤ[X]) ^ (s + r - m) * g =
      (1 - X : ℤ[X]) ^ (2 * r - m) * ((1 - X : ℤ[X]) ^ (b + 1) * g) := by
    rw [hd, pow_add]; ring
  rw [hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : (∑ x ∈ Finset.range (rm + 1),
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (rm - x) *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x) =
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff rm := by
    have h0 : ∀ x ∈ Finset.range (rm + 1),
        ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (rm - x) *
          ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x =
          if x = 0 then ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff rm else 0 := by
      intro x hx
      have hxr : x ≤ rm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have htrunc := one_sub_X_pow_mul_inv_trunc b rm x hxr
      dsimp only [g]
      rw [htrunc]
      split_ifs with hx0
      · subst hx0; simp
      · simp
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx0; exact if_neg hx0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ rm)) hmem
  have hsum2 : (∑ x ∈ Finset.range (rm + 1),
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff x *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (rm - x)) =
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff rm := by
    rw [← Finset.sum_range_reflect (fun x =>
      ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff x *
        ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (rm - x)) (rm + 1)]
    simp only [Nat.add_sub_cancel]
    have hcongr : (∑ x ∈ Finset.range (rm + 1),
        ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (rm - x) *
          ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff (rm - (rm - x))) =
        ∑ x ∈ Finset.range (rm + 1),
          ((1 - X : ℤ[X]) ^ (2 * r - m)).coeff (rm - x) *
            ((1 - X : ℤ[X]) ^ (b + 1) * g).coeff x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxr : x ≤ rm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Nat.sub_sub_self hxr]
    rw [hcongr, hsum]
  rw [hsum2, one_sub_X_pow_coeff]
  have hsymm : Nat.choose (2 * r - m) rm = Nat.choose (2 * r - m) r := by
    rw [← Nat.choose_symm (by omega : rm ≤ 2 * r - m)]
    congr 1
    omega
  rw [hsymm]
  have hexp2 : (-1 : ℤ) ^ m * (-1 : ℤ) ^ rm = (-1 : ℤ) ^ r := by
    rw [← pow_add]
    congr 1
    omega
  calc - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ m * ((-1 : ℤ) ^ rm * (Nat.choose (2 * r - m) r : ℤ))
    _ = - (Nat.choose (s + r) m : ℤ) * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ rm) * (Nat.choose (2 * r - m) r : ℤ) := by ring
    _ = - (Nat.choose (s + r) m : ℤ) * (-1 : ℤ) ^ r * (Nat.choose (2 * r - m) r : ℤ) := by rw [hexp2]

/-! ### Part 3: Gaussian integers, remainder, Wronskian -/

def Xg : GaussianInt := ⟨-119, 120⟩
def Yg : GaussianInt := ⟨-120, 119⟩
def Ig : GaussianInt := ⟨0, 1⟩
def piG : GaussianInt := ⟨3, 2⟩
def Dg : GaussianInt := Xg - Yg

lemma Xg_eq_Yg_add_Dg : Xg = Yg + Dg := by
  simp only [Dg]
  ring

lemma piG_pow_four : piG ^ 4 = Xg := by ext <;> decide
lemma star_piG_pow_four : (star piG) ^ 4 = Ig * Yg := by ext <;> decide
lemma piG_mul_star : piG * star piG = 13 := by ext <;> decide
lemma Xg_mul_Yg : Xg * Yg = - Ig * (13 ^ 4 : GaussianInt) := by ext <;> decide
lemma Xg_norm : Xg.norm = 13 ^ 4 := by decide
lemma Yg_norm : Yg.norm = 13 ^ 4 := by decide
lemma Dg_norm : Dg.norm = 2 := by decide
lemma piG_norm : piG.norm = 13 := by decide
lemma Ig_norm : Ig.norm = 1 := by decide
lemma Ig_sq : Ig ^ 2 = -1 := by ext <;> decide
lemma Yg_ne_zero : Yg ≠ 0 := by decide
lemma Xg_ne_zero : Xg ≠ 0 := by decide
lemma Dg_ne_zero : Dg ≠ 0 := by decide

def S_g (s r : ℕ) (x y : GaussianInt) : GaussianInt :=
  ∑ j ∈ Finset.range (r + 1),
    (padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j

def A_g (s r : ℕ) : GaussianInt := Xg ^ s * S_g s r Xg Yg
def C_g (s r : ℕ) : GaussianInt := Yg ^ s * S_g s r Yg Xg

lemma A_sub_C_eq {s r : ℕ} (hr : r < s) :
    A_g s r - C_g s r =
      ∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
        - ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
          Yg ^ (s + r - m) * Dg ^ m := by
  have hA : A_g s r = ∑ m ∈ Finset.range (s + r + 1),
      ((∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ) : ℤ) : GaussianInt) *
        Yg ^ (s + r - m) * Dg ^ m := by
    unfold A_g S_g
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        Xg ^ s * ((padeCoeff s r j : GaussianInt) * Yg ^ (r - j) * Xg ^ j) =
          ∑ m ∈ Finset.range (s + r + 1),
            ((padeCoeff s r j * (Nat.choose (s + j) m : ℤ) : ℤ) : GaussianInt) *
              Yg ^ (s + r - m) * Dg ^ m := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : Xg ^ s * ((padeCoeff s r j : GaussianInt) * Yg ^ (r - j) * Xg ^ j) =
          (padeCoeff s r j : GaussianInt) * Yg ^ (r - j) * (Yg + Dg) ^ (s + j) := by
        rw [← Xg_eq_Yg_add_Dg, pow_add]
        ring
      rw [hpow, add_comm Yg Dg, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : s + j + 1 ≤ s + r + 1))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmsj : m ≤ s + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : Yg ^ (r - j) * (Yg ^ (s + j - m) * Dg ^ m) = Yg ^ (s + r - m) * Dg ^ m := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
        push_cast
        calc (padeCoeff s r j : GaussianInt) * Yg ^ (r - j) *
              (Dg ^ m * Yg ^ (s + j - m) * (Nat.choose (s + j) m : GaussianInt))
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (s + j) m : GaussianInt) *
                (Yg ^ (r - j) * (Yg ^ (s + j - m) * Dg ^ m)) := by ring
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (s + j) m : GaussianInt) *
                (Yg ^ (s + r - m) * Dg ^ m) := by rw [hexp]
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (s + j) m : GaussianInt) *
                Yg ^ (s + r - m) * Dg ^ m := by ring
      · intro m _ hm2
        have hmsj : s + j < m := by
          rw [Finset.mem_range] at hm2
          omega
        have h0 : Nat.choose (s + j) m = 0 := Nat.choose_eq_zero_of_lt hmsj
        simp [h0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  have hC : C_g s r = ∑ m ∈ Finset.range (s + r + 1),
      ((∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ) : ℤ) : GaussianInt) *
        Yg ^ (s + r - m) * Dg ^ m := by
    unfold C_g S_g
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        Yg ^ s * ((padeCoeff s r j : GaussianInt) * Xg ^ (r - j) * Yg ^ j) =
          ∑ m ∈ Finset.range (s + r + 1),
            ((padeCoeff s r j * (Nat.choose (r - j) m : ℤ) : ℤ) : GaussianInt) *
              Yg ^ (s + r - m) * Dg ^ m := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : Yg ^ s * ((padeCoeff s r j : GaussianInt) * Xg ^ (r - j) * Yg ^ j) =
          (padeCoeff s r j : GaussianInt) * Yg ^ (s + j) * (Yg + Dg) ^ (r - j) := by
        rw [← Xg_eq_Yg_add_Dg, pow_add]
        ring
      rw [hpow, add_comm Yg Dg, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : r - j + 1 ≤ s + r + 1))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmrj : m ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : Yg ^ (s + j) * (Yg ^ (r - j - m) * Dg ^ m) = Yg ^ (s + r - m) * Dg ^ m := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
        push_cast
        calc (padeCoeff s r j : GaussianInt) * Yg ^ (s + j) *
              (Dg ^ m * Yg ^ (r - j - m) * (Nat.choose (r - j) m : GaussianInt))
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (r - j) m : GaussianInt) *
                (Yg ^ (s + j) * (Yg ^ (r - j - m) * Dg ^ m)) := by ring
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (r - j) m : GaussianInt) *
                (Yg ^ (s + r - m) * Dg ^ m) := by rw [hexp]
          _ = (padeCoeff s r j : GaussianInt) * (Nat.choose (r - j) m : GaussianInt) *
                Yg ^ (s + r - m) * Dg ^ m := by ring
      · intro m _ hm2
        have hmrj : r - j < m := by
          rw [Finset.mem_range] at hm2
          omega
        have h0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt hmrj
        simp [h0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  rw [hA, hC, ← Finset.sum_sub_distrib]
  have hzero : ∀ m ∈ Finset.range (2 * r + 1),
      ((∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ) : ℤ) : GaussianInt) *
        Yg ^ (s + r - m) * Dg ^ m -
      ((∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ) : ℤ) : GaussianInt) *
        Yg ^ (s + r - m) * Dg ^ m = 0 := by
    intro m hm
    have hm2r : m ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hmr : m ≤ r
    · rw [pade_sum_le_2r hr hm2r, pade_sum_le_r hr hmr]
      ring
    · have hzeroC : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
      have hch0 : Nat.choose (2 * r - m) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [pade_sum_le_2r hr hm2r, hzeroC, hch0]
      simp
  rw [show Finset.range (s + r + 1) = Finset.range (2 * r + 1) ∪ Finset.Ico (2 * r + 1) (s + r + 1) by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega]
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega)]
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hzeroC : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  rw [pade_sum_gt_2r hr hm.1 (by omega), hzeroC]
  push_cast
  ring

open Polynomial in
lemma pade_poly_rem (s r : ℕ) (hr : r < s) :
    (1 + X : ℤ[X]) ^ s *
      (∑ j ∈ Finset.range (r + 1), C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ j) -
      (∑ j ∈ Finset.range (r + 1), C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ (r - j)) =
      - ∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
        C ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) * X ^ m := by
  apply Polynomial.ext
  intro m
  have hlhs : ((1 + X : ℤ[X]) ^ s *
      ∑ j ∈ Finset.range (r + 1), C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ j).coeff m =
      ∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ) := by
    rw [Finset.mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (1 + X : ℤ[X]) ^ s * (C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ j) =
      C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ (s + j) by rw [pow_add]; ring]
    rw [coeff_C_mul, add_comm (1 : ℤ[X]) X, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (s + j + 1),
        (X ^ i * ((s + j).choose i : ℤ[X])).coeff m =
          if m = i then (Nat.choose (s + j) m : ℤ) else 0 := by
      intro i _
      have hre : X ^ i * ((s + j).choose i : ℤ[X]) = C (Nat.choose (s + j) i : ℤ) * X ^ i := by
        simp [mul_comm]
      rw [hre, coeff_C_mul, coeff_X_pow]
      split_ifs with him
      · rw [← him]; simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : m < s + j + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him; exact if_neg him.symm
      · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
    · rw [Finset.sum_eq_zero]
      · have h0 : Nat.choose (s + j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
      · intro i hi; rw [Finset.mem_range] at hi; exact if_neg (by omega)
  have hrhs1 : (∑ j ∈ Finset.range (r + 1), C (padeCoeff s r j) * (1 + X : ℤ[X]) ^ (r - j)).coeff m =
      ∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ) := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, add_comm (1 : ℤ[X]) X, add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (r - j + 1),
        (X ^ i * ((r - j).choose i : ℤ[X])).coeff m =
          if m = i then (Nat.choose (r - j) m : ℤ) else 0 := by
      intro i _
      have hre : X ^ i * ((r - j).choose i : ℤ[X]) = C (Nat.choose (r - j) i : ℤ) * X ^ i := by
        simp [mul_comm]
      rw [hre, coeff_C_mul, coeff_X_pow]
      split_ifs with him
      · rw [← him]; simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : m < r - j + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him; exact if_neg him.symm
      · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
    · rw [Finset.sum_eq_zero]
      · have h0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
      · intro i hi; rw [Finset.mem_range] at hi; exact if_neg (by omega)
  rw [coeff_sub, hlhs, hrhs1, coeff_neg, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hico : (∑ x ∈ Finset.Ico (2 * r + 1) (s + r + 1),
      if m = x then ((Nat.choose (s + r) x * Nat.choose (x - r - 1) r : ℕ) : ℤ) else 0) =
      if 2 * r + 1 ≤ m ∧ m < s + r + 1 then
        ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) else 0 := by
    by_cases hmico : m ∈ Finset.Ico (2 * r + 1) (s + r + 1)
    · rw [Finset.sum_eq_single m]
      · rw [if_pos rfl, if_pos (Finset.mem_Ico.mp hmico)]
      · intro x _ hxm; exact if_neg hxm.symm
      · intro hmem; exact absurd hmico hmem
    · rw [Finset.sum_eq_zero, if_neg (by simpa [Finset.mem_Ico] using hmico)]
      intro x hx; exact if_neg (fun h => by subst h; exact hmico hx)
  rw [hico]
  by_cases hm1 : m ≤ 2 * r
  · have hnot : ¬ (2 * r + 1 ≤ m ∧ m < s + r + 1) := by omega
    rw [if_neg hnot, neg_zero]
    by_cases hmr : m ≤ r
    · rw [pade_sum_le_2r hr hm1, pade_sum_le_r hr hmr, sub_self]
    · have h0 : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hc0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0]
      have hc0 : Nat.choose (2 * r - m) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [pade_sum_le_2r hr hm1, h0, hc0]
      simp
  · by_cases hm2 : m ≤ s + r
    · have hin : 2 * r + 1 ≤ m ∧ m < s + r + 1 := by omega
      rw [if_pos hin]
      have h0 : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hc0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0]
      rw [pade_sum_gt_2r hr (by omega) hm2, h0, sub_zero]
    · have hnot : ¬ (2 * r + 1 ≤ m ∧ m < s + r + 1) := by omega
      rw [if_neg hnot, neg_zero]
      have h0a : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (s + j) m : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hc0 : Nat.choose (s + j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0]
      have h0b : (∑ j ∈ Finset.range (r + 1), padeCoeff s r j * (Nat.choose (r - j) m : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hc0 : Nat.choose (r - j) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0]
      rw [h0a, h0b, sub_self]

open Polynomial in
lemma one_add_X_pow_coeff_top (k : ℕ) :
    ((1 + X : ℤ[X]) ^ k).coeff k = 1 := by
  rw [add_comm (1 : ℤ[X]) X, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (X ^ i * (k.choose i : ℤ[X])).coeff k =
        if k = i then (Nat.choose k k : ℤ) else 0 := by
    intro i _
    have hre : X ^ i * (k.choose i : ℤ[X]) = C (Nat.choose k i : ℤ) * X ^ i := by
      simp [mul_comm]
    rw [hre, coeff_C_mul, coeff_X_pow]
    split_ifs with hik
    · rw [← hik]; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; exact if_neg hik.symm
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem

open Polynomial in
lemma wronskian_poly (s r : ℕ) (hr : r + 1 < s) :
    let P := fun k => ∑ j ∈ Finset.range (k + 1), C (padeCoeff s k j) * (1 + X : ℤ[X]) ^ j
    let Q := fun k => ∑ j ∈ Finset.range (k + 1), C (padeCoeff s k j) * (1 + X : ℤ[X]) ^ (k - j)
    ∃ c : ℤ, c ≠ 0 ∧ P r * Q (r + 1) - P (r + 1) * Q r = C c * X ^ (2 * r + 1) := by
  intro P Q
  let W := P r * Q (r + 1) - P (r + 1) * Q r
  have h1X : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  have hdegP : ∀ k, (P k).natDegree ≤ k := by
    intro k
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (C (padeCoeff s k j) * (1 + X : ℤ[X]) ^ j).natDegree
      _ ≤ (C (padeCoeff s k j)).natDegree + ((1 + X : ℤ[X]) ^ j).natDegree := natDegree_mul_le
      _ ≤ 0 + j * (1 + X : ℤ[X]).natDegree := by
          gcongr
          · simp
          · exact natDegree_pow_le
      _ ≤ k := by rw [h1X]; omega
  have hdegQ : ∀ k, (Q k).natDegree ≤ k := by
    intro k
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (C (padeCoeff s k j) * (1 + X : ℤ[X]) ^ (k - j)).natDegree
      _ ≤ (C (padeCoeff s k j)).natDegree + ((1 + X : ℤ[X]) ^ (k - j)).natDegree := natDegree_mul_le
      _ ≤ 0 + (k - j) * (1 + X : ℤ[X]).natDegree := by
          gcongr
          · simp
          · exact natDegree_pow_le
      _ ≤ k := by rw [h1X]; omega
  have hdegW : W.natDegree ≤ 2 * r + 1 := by
    refine le_trans (natDegree_sub_le (P r * Q (r + 1)) (P (r + 1) * Q r)) (max_le ?_ ?_)
    · exact le_trans natDegree_mul_le (by have := hdegP r; have := hdegQ (r + 1); omega)
    · exact le_trans natDegree_mul_le (by have := hdegP (r + 1); have := hdegQ r; omega)
  have hP_top : ∀ k, (P k).coeff k = padeCoeff s k k := by
    intro k
    simp only [P, finsetSum_coeff, coeff_C_mul]
    have h0 : ∀ j ∈ Finset.range (k + 1),
        padeCoeff s k j * ((1 + X : ℤ[X]) ^ j).coeff k =
          if j = k then padeCoeff s k k else 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjk' : j = k
      · subst hjk'
        rw [one_add_X_pow_coeff_top]
        simp
      · have hdegj : ((1 + X : ℤ[X]) ^ j).natDegree < k := by
          calc ((1 + X : ℤ[X]) ^ j).natDegree ≤ j * (1 + X : ℤ[X]).natDegree := natDegree_pow_le
            _ = j := by rw [h1X, mul_one]
            _ < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt hdegj]
        simp [hjk']
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk'; exact if_neg hjk'
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
  have hQ_top : ∀ k, (Q k).coeff k = padeCoeff s k 0 := by
    intro k
    simp only [Q, finsetSum_coeff, coeff_C_mul]
    have h0 : ∀ j ∈ Finset.range (k + 1),
        padeCoeff s k j * ((1 + X : ℤ[X]) ^ (k - j)).coeff k =
          if j = 0 then padeCoeff s k 0 else 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hj0 : j = 0
      · subst hj0
        simp [one_add_X_pow_coeff_top]
      · have hdegj : ((1 + X : ℤ[X]) ^ (k - j)).natDegree < k := by
          calc ((1 + X : ℤ[X]) ^ (k - j)).natDegree
            _ ≤ (k - j) * (1 + X : ℤ[X]).natDegree := natDegree_pow_le
            _ = k - j := by rw [h1X, mul_one]
            _ < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt hdegj]
        simp [hj0]
    rw [Finset.sum_congr rfl h0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; exact if_neg hj0
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hmem
  have hW_top : W.coeff (2 * r + 1) =
      padeCoeff s r r * padeCoeff s (r + 1) 0 - padeCoeff s (r + 1) (r + 1) * padeCoeff s r 0 := by
    rw [coeff_sub, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul1 : (∑ x ∈ Finset.range (2 * r + 1 + 1),
        (P r).coeff x * (Q (r + 1)).coeff (2 * r + 1 - x)) =
        (P r).coeff r * (Q (r + 1)).coeff (r + 1) := by
      rw [Finset.sum_eq_single r]
      · have hsub : 2 * r + 1 - r = r + 1 := by omega
        rw [hsub]
      · intro x hx hxr
        rw [Finset.mem_range] at hx
        by_cases hx1 : r < x
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP r) hx1), zero_mul]
        · have hx2 : r + 1 < 2 * r + 1 - x := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegQ (r + 1)) hx2), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hmul2 : (∑ x ∈ Finset.range (2 * r + 1 + 1),
        (P (r + 1)).coeff x * (Q r).coeff (2 * r + 1 - x)) =
        (P (r + 1)).coeff (r + 1) * (Q r).coeff r := by
      rw [Finset.sum_eq_single (r + 1)]
      · have hsub : 2 * r + 1 - (r + 1) = r := by omega
        rw [hsub]
      · intro x hx hxr
        rw [Finset.mem_range] at hx
        by_cases hx1 : r + 1 < x
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP (r + 1)) hx1), zero_mul]
        · have hx2 : r < 2 * r + 1 - x := by omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegQ r) hx2), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hmul1, hmul2, hP_top, hQ_top, hP_top, hQ_top]
  have hW_top_ne : W.coeff (2 * r + 1) ≠ 0 := by
    rw [hW_top]
    unfold padeCoeff
    simp only [Nat.sub_self, zero_add, pow_one, Nat.choose_zero_right, one_mul,
      Nat.sub_zero, mul_one]
    have h1 : 0 < Nat.choose (s - r - 1 + r) r := Nat.choose_pos (by omega)
    have h2 : 0 < Nat.choose (s + (r + 1)) (r + 1) := Nat.choose_pos (by omega)
    have h3 : 0 < Nat.choose (s - (r + 1) - 1 + (r + 1)) (r + 1) := Nat.choose_pos (by omega)
    have h4 : 0 < Nat.choose (s + r) r := Nat.choose_pos (by omega)
    have hpos : (0 : ℤ) <
        ((Nat.choose (s - r - 1 + r) r * Nat.choose (s + (r + 1)) (r + 1) +
          Nat.choose (s - (r + 1) - 1 + (r + 1)) (r + 1) * Nat.choose (s + r) r : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_pos_left (Nat.mul_pos h1 h2) _
    have heq : (-1 : ℤ) * (Nat.choose (s - r - 1 + r) r : ℤ) *
          ((-1 : ℤ) ^ (r + 1 + 1) * (Nat.choose (s + (r + 1)) (r + 1) : ℤ)) -
        (-1 : ℤ) * (Nat.choose (s - (r + 1) - 1 + (r + 1)) (r + 1) : ℤ) *
          ((-1 : ℤ) ^ (r + 1) * (Nat.choose (s + r) r : ℤ)) =
        (-1 : ℤ) ^ (r + 1) *
          ((Nat.choose (s - r - 1 + r) r * Nat.choose (s + (r + 1)) (r + 1) +
            Nat.choose (s - (r + 1) - 1 + (r + 1)) (r + 1) * Nat.choose (s + r) r : ℕ) : ℤ) := by
      rw [pow_succ (-1 : ℤ) (r + 1)]
      push_cast
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hpos.ne'
  let R := fun k => (1 + X : ℤ[X]) ^ s * P k - Q k
  have hWR : W = P (r + 1) * R r - P r * R (r + 1) := by
    simp only [W, R]
    ring
  have hdiv : X ^ (2 * r + 1) ∣ W := by
    rw [hWR]
    have hdivR : ∀ k, k < s → X ^ (2 * k + 1) ∣ R k := by
      intro k hk
      dsimp only [R, P, Q]
      rw [pade_poly_rem s k hk]
      refine dvd_neg.mpr (Finset.dvd_sum fun m hm => ?_)
      rw [Finset.mem_Ico] at hm
      exact dvd_mul_of_dvd_right (pow_dvd_pow X hm.1) _
    exact dvd_sub
      (dvd_mul_of_dvd_right (hdivR r (by omega)) _)
      (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by omega : 2 * r + 1 ≤ 2 * (r + 1) + 1))
        (hdivR (r + 1) hr)) _)
  rcases hdiv with ⟨q, hq⟩
  have hW_ne : W ≠ 0 := fun h0 => hW_top_ne (by simp [h0])
  have hq_ne : q ≠ 0 := fun h0 => hW_ne (by rw [hq, h0, mul_zero])
  have hdegq : q.natDegree = 0 := by
    have hmuldeg : (X ^ (2 * r + 1) : ℤ[X]).natDegree + q.natDegree = W.natDegree := by
      rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) hq_ne]
    have hXdeg : (X ^ (2 * r + 1) : ℤ[X]).natDegree = 2 * r + 1 := natDegree_X_pow (2 * r + 1)
    omega
  rw [eq_C_of_natDegree_eq_zero hdegq] at hq
  refine ⟨q.coeff 0, ?_, ?_⟩
  · intro h0
    apply hq_ne
    rw [eq_C_of_natDegree_eq_zero hdegq, h0, C_0]
  · dsimp only [W] at hq
    rw [hq]
    ring

open Polynomial in
lemma wronskian_gaussian {s r : ℕ} (hr : r + 1 < s) :
    A_g s r * C_g s (r + 1) - A_g s (r + 1) * C_g s r ≠ 0 := by
  let K := FractionRing GaussianInt
  let ι : GaussianInt →+* K := algebraMap GaussianInt K
  have hι : Function.Injective ι := IsFractionRing.injective GaussianInt K
  have hY_ne : ι Yg ≠ 0 := fun h => Yg_ne_zero (hι (by simpa using h))
  let z : K := ι Dg / ι Yg
  have h1z : 1 + z = ι Xg / ι Yg := by
    simp only [z]
    rw [one_add_div hY_ne, ← RingHom.map_add, ← Xg_eq_Yg_add_Dg]
  let P := fun k => ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (padeCoeff s k j) * (1 + Polynomial.X : ℤ[X]) ^ j
  let Q := fun k => ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (padeCoeff s k j) * (1 + Polynomial.X : ℤ[X]) ^ (k - j)
  have hP_eval : ∀ k, (ι Yg) ^ k * Polynomial.aeval z (P k) = ι (S_g s k Xg Yg) := by
    intro k
    simp only [P, S_g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      map_add, map_one, h1z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (algebraMap ℤ K) (padeCoeff s k j) = ι (padeCoeff s k j : GaussianInt) := by
      simp [ι]
    rw [hcast, div_pow]
    have hpow : (ι Yg) ^ k = (ι Yg) ^ (k - j) * (ι Yg) ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    have hYj : (ι Yg) ^ j ≠ 0 := pow_ne_zero j hY_ne
    calc (ι Yg) ^ (k - j) * (ι Yg) ^ j * (ι (padeCoeff s k j : GaussianInt) * ((ι Xg) ^ j / (ι Yg) ^ j))
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Xg) ^ j * (ι Yg) ^ (k - j) * ((ι Yg) ^ j / (ι Yg) ^ j) := by ring
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Xg) ^ j * (ι Yg) ^ (k - j) := by rw [div_self hYj, mul_one]
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Yg) ^ (k - j) * (ι Xg) ^ j := by ring
  have hQ_eval : ∀ k, (ι Yg) ^ k * Polynomial.aeval z (Q k) = ι (S_g s k Yg Xg) := by
    intro k
    simp only [Q, S_g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      map_add, map_one, h1z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : (algebraMap ℤ K) (padeCoeff s k j) = ι (padeCoeff s k j : GaussianInt) := by
      simp [ι]
    rw [hcast, div_pow]
    have hpow : (ι Yg) ^ k = (ι Yg) ^ j * (ι Yg) ^ (k - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    have hYkj : (ι Yg) ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hY_ne
    calc (ι Yg) ^ j * (ι Yg) ^ (k - j) * (ι (padeCoeff s k j : GaussianInt) * ((ι Xg) ^ (k - j) / (ι Yg) ^ (k - j)))
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Xg) ^ (k - j) * (ι Yg) ^ j * ((ι Yg) ^ (k - j) / (ι Yg) ^ (k - j)) := by ring
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Xg) ^ (k - j) * (ι Yg) ^ j := by rw [div_self hYkj, mul_one]
      _ = ι (padeCoeff s k j : GaussianInt) * (ι Xg) ^ (k - j) * (ι Yg) ^ j := rfl
  obtain ⟨c, hc_ne, hc_eq⟩ := wronskian_poly s r hr
  have hev := congrArg (Polynomial.aeval z) hc_eq
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hev
  have hmulY := congrArg (fun u : K => (ι Yg) ^ (2 * r + 1) * u) hev
  have hlhs_eq : (ι Yg) ^ (2 * r + 1) *
      (Polynomial.aeval z (P r) * Polynomial.aeval z (Q (r + 1)) -
        Polynomial.aeval z (P (r + 1)) * Polynomial.aeval z (Q r)) =
      ι (S_g s r Xg Yg * S_g s (r + 1) Yg Xg - S_g s (r + 1) Xg Yg * S_g s r Yg Xg) := by
    have hpow : (ι Yg) ^ (2 * r + 1) = (ι Yg) ^ r * (ι Yg) ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_sub, hpow]
    have h1 : (ι Yg) ^ r * (ι Yg) ^ (r + 1) *
        (Polynomial.aeval z (P r) * Polynomial.aeval z (Q (r + 1))) =
        ((ι Yg) ^ r * Polynomial.aeval z (P r)) *
          ((ι Yg) ^ (r + 1) * Polynomial.aeval z (Q (r + 1))) := by ring
    have h2 : (ι Yg) ^ r * (ι Yg) ^ (r + 1) *
        (Polynomial.aeval z (P (r + 1)) * Polynomial.aeval z (Q r)) =
        ((ι Yg) ^ (r + 1) * Polynomial.aeval z (P (r + 1))) *
          ((ι Yg) ^ r * Polynomial.aeval z (Q r)) := by ring
    rw [h1, h2, hP_eval r, hQ_eval (r + 1), hP_eval (r + 1), hQ_eval r]
    simp only [map_sub, map_mul]
  have hrhs_eq : (ι Yg) ^ (2 * r + 1) * ((algebraMap ℤ K) c * z ^ (2 * r + 1)) =
      ι ((c : GaussianInt) * Dg ^ (2 * r + 1)) := by
    simp only [z, div_pow]
    have hpow : (ι Yg) ^ (2 * r + 1) ≠ 0 := pow_ne_zero _ hY_ne
    have hcast : (algebraMap ℤ K) c = ι (c : GaussianInt) := by simp [ι]
    rw [hcast, map_mul, map_pow]
    rw [mul_left_comm, mul_div_cancel₀ _ hpow]
  rw [hlhs_eq, hrhs_eq] at hmulY
  have hS_ne : S_g s r Xg Yg * S_g s (r + 1) Yg Xg - S_g s (r + 1) Xg Yg * S_g s r Yg Xg ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hmulY
    have h0g : (c : GaussianInt) * Dg ^ (2 * r + 1) = 0 := hι (by simpa using hmulY.symm)
    rcases mul_eq_zero.mp h0g with hc0 | hD0
    · exact hc_ne (by simpa using congrArg Zsqrtd.re hc0)
    · exact pow_ne_zero _ Dg_ne_zero hD0
  have hAC_eq : A_g s r * C_g s (r + 1) - A_g s (r + 1) * C_g s r =
      (Xg * Yg) ^ s *
        (S_g s r Xg Yg * S_g s (r + 1) Yg Xg - S_g s (r + 1) Xg Yg * S_g s r Yg Xg) := by
    unfold A_g C_g
    ring
  rw [hAC_eq]
  exact mul_ne_zero (pow_ne_zero s (mul_ne_zero Xg_ne_zero Yg_ne_zero)) hS_ne

/-! ### Part 4: Divisibility and orientation in ℤ[i] -/

lemma norm_one_isUnit {z : GaussianInt} (hz : z.norm = 1) : IsUnit z := by
  refine isUnit_iff_exists_inv.mpr ⟨star z, ?_⟩
  ext
  · simpa [Zsqrtd.norm_def] using hz
  · rcases z with ⟨a, b⟩
    simp [Zsqrtd.star_mk]
    ring

lemma piG_irreducible : Irreducible piG := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_right_inv
    have hn := congrArg Zsqrtd.norm hv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one, piG_norm] at hn
    omega
  · have hn : piG.norm = a.norm * b.norm := by
      rw [hab, Zsqrtd.norm_mul]
    rw [piG_norm] at hn
    have ha0 : 0 ≤ a.norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) a
    have hb0 : 0 ≤ b.norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) b
    have hnat : 13 = a.norm.natAbs * b.norm.natAbs := by
      zify
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
      exact hn
    have h13 : Nat.Prime 13 := by decide
    rcases (Nat.dvd_prime h13).mp ⟨b.norm.natAbs, hnat⟩ with ha1 | ha13
    · left
      exact norm_one_isUnit (by omega)
    · right
      have hb1 : b.norm.natAbs = 1 := by nlinarith
      exact norm_one_isUnit (by omega)

lemma piG_prime : Prime piG :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp piG_irreducible

lemma pow_dvd_mul_of_not_dvd {p : GaussianInt} (hp : Prime p) {n : ℕ} {u v : GaussianInt}
    (huv : p ^ n ∣ u * v) (hnu : ¬ p ∣ u) : p ^ n ∣ v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hp_dvd : p ∣ u * v := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) huv
    have hpv : p ∣ v := (hp.dvd_or_dvd hp_dvd).resolve_left hnu
    rcases hpv with ⟨v', rfl⟩
    have huv' : p ^ n ∣ u * v' := by
      rw [pow_succ', show u * (p * v') = p * (u * v') by ring] at huv
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp huv
    exact dvd_trans (by rw [pow_succ']) (mul_dvd_mul_left p (ih huv'))

lemma orient_root {n k : ℕ} (hk : k < 5 ^ n) (hd : 13 ^ n ∣ k ^ 2 + 1) :
    ∃ x : ℤ, x.natAbs < 5 ^ n ∧ piG ^ n ∣ (x : GaussianInt) + Ig := by
  have hd_g : (13 : GaussianInt) ^ n ∣ (k : GaussianInt) ^ 2 + 1 := by
    rcases hd with ⟨q, hq⟩
    refine ⟨(q : GaussianInt), ?_⟩
    have hq_z : (k : ℤ) ^ 2 + 1 = (13 : ℤ) ^ n * (q : ℤ) := by exact_mod_cast hq
    exact_mod_cast hq_z
  have h13 : (13 : GaussianInt) ^ n = piG ^ n * (star piG) ^ n := by
    rw [← mul_pow, piG_mul_star]
  have hfac : (k : GaussianInt) ^ 2 + 1 = ((k : GaussianInt) - Ig) * ((k : GaussianInt) + Ig) := by
    have : Ig ^ 2 = -1 := Ig_sq
    linear_combination this
  rw [h13, hfac] at hd_g
  have hpi_pow : piG ^ n ∣ ((k : GaussianInt) - Ig) * ((k : GaussianInt) + Ig) :=
    dvd_trans (dvd_mul_right _ _) hd_g
  have hnot_both : ¬ (piG ∣ (k : GaussianInt) - Ig ∧ piG ∣ (k : GaussianInt) + Ig) := by
    rintro ⟨h1, h2⟩
    have hdiff : piG ∣ 2 * Ig := by
      have : 2 * Ig = ((k : GaussianInt) + Ig) - ((k : GaussianInt) - Ig) := by ring
      rw [this]
      exact dvd_sub h2 h1
    rcases hdiff with ⟨q, hq⟩
    have hnorm := congrArg Zsqrtd.norm hq
    have h2I : (2 * Ig).norm = 4 := by decide
    rw [h2I, Zsqrtd.norm_mul, piG_norm] at hnorm
    have hq0 : 0 ≤ q.norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) q
    omega
  by_cases h1 : piG ∣ (k : GaussianInt) - Ig
  · have h2 : ¬ piG ∣ (k : GaussianInt) + Ig := fun h => hnot_both ⟨h1, h⟩
    have hdiv : piG ^ n ∣ (k : GaussianInt) - Ig :=
      pow_dvd_mul_of_not_dvd piG_prime (by rw [mul_comm]; exact hpi_pow) h2
    refine ⟨-(k : ℤ), by simpa [Int.natAbs_neg] using hk, ?_⟩
    rcases hdiv with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    push_cast
    linear_combination -hq
  · have hdiv : piG ^ n ∣ (k : GaussianInt) + Ig :=
      pow_dvd_mul_of_not_dvd piG_prime hpi_pow h1
    exact ⟨(k : ℤ), by simpa using hk, hdiv⟩

lemma pade_divisibility {n s r : ℕ} {x : ℤ} (hs : 4 * s ≤ n)
    (hx : piG ^ n ∣ (x : GaussianInt) + Ig) :
    (13 ^ (4 * s) : GaussianInt) ∣
      A_g s r * ((x : GaussianInt) - Ig) - C_g s r * ((x : GaussianInt) + Ig) := by
  have hX : Xg ^ s ∣ (x : GaussianInt) + Ig := by
    have h1 : Xg ^ s = piG ^ (4 * s) := by rw [← piG_pow_four, pow_mul]
    rw [h1]
    exact dvd_trans (pow_dvd_pow piG hs) hx
  have hY : Yg ^ s ∣ (x : GaussianInt) - Ig := by
    have hstar : star ((x : GaussianInt) + Ig) = (x : GaussianInt) - Ig := by
      ext <;> simp [Ig]
    have hst : (star piG) ^ n ∣ (x : GaussianInt) - Ig := by
      rcases hx with ⟨q, hq⟩
      refine ⟨star q, ?_⟩
      rw [← hstar, hq, star_mul, star_pow]; ring
    have h4s : (Ig * Yg) ^ s ∣ (x : GaussianInt) - Ig := by
      rw [← star_piG_pow_four, ← pow_mul]
      exact dvd_trans (pow_dvd_pow (star piG) hs) hst
    rcases h4s with ⟨q, hq⟩
    refine ⟨Ig ^ s * q, ?_⟩
    rw [hq, mul_pow]
    ring
  rcases hX with ⟨v, hv⟩
  rcases hY with ⟨u, hu⟩
  unfold A_g C_g
  rw [hv, hu]
  have h13 : (13 ^ (4 * s) : GaussianInt) ∣ (Xg * Yg) ^ s := by
    rw [Xg_mul_Yg, mul_pow, ← pow_mul]
    exact dvd_mul_left _ _
  refine dvd_trans h13 ⟨S_g s r Xg Yg * u - S_g s r Yg Xg * v, ?_⟩
  ring

/-! ### Part 5: Elementary binomial bounds and size estimates for k ≥ 66 -/

lemma choose_5k_2k_le (k : ℕ) : Nat.choose (5 * k) (2 * k) ≤ 29 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
        Nat.choose (5 * (k + 1)) (2 * (k + 1)) =
        (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
          Nat.choose (5 * k) (2 * k) := by
      have h1 : (2 * k + 2) * Nat.choose (5 * k + 5) (2 * k + 2) =
          (5 * k + 5) * Nat.choose (5 * k + 4) (2 * k + 1) := by
        have := (Nat.add_one_mul_choose_eq (5 * k + 4) (2 * k + 1)).symm
        rw [mul_comm] at this
        exact this
      have h2 : (2 * k + 1) * Nat.choose (5 * k + 4) (2 * k + 1) =
          (5 * k + 4) * Nat.choose (5 * k + 3) (2 * k) := by
        have := (Nat.add_one_mul_choose_eq (5 * k + 3) (2 * k)).symm
        rw [mul_comm] at this
        exact this
      have h3 : (3 * k + 3) * Nat.choose (5 * k + 3) (2 * k) =
          (5 * k + 3) * Nat.choose (5 * k + 2) (2 * k) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 3),
            ← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 2),
            show 5 * k + 3 - 2 * k = 3 * k + 3 by omega,
            show 5 * k + 2 - 2 * k = 3 * k + 2 by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k + 2) (3 * k + 2)).symm
        rw [mul_comm] at this
        exact this
      have h4 : (3 * k + 2) * Nat.choose (5 * k + 2) (2 * k) =
          (5 * k + 2) * Nat.choose (5 * k + 1) (2 * k) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 2),
            ← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 1),
            show 5 * k + 2 - 2 * k = 3 * k + 2 by omega,
            show 5 * k + 1 - 2 * k = 3 * k + 1 by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k + 1) (3 * k + 1)).symm
        rw [mul_comm] at this
        exact this
      have h5 : (3 * k + 1) * Nat.choose (5 * k + 1) (2 * k) =
          (5 * k + 1) * Nat.choose (5 * k) (2 * k) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 1),
            ← Nat.choose_symm (by omega : 2 * k ≤ 5 * k),
            show 5 * k + 1 - 2 * k = 3 * k + 1 by omega,
            show 5 * k - 2 * k = 3 * k by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k) (3 * k)).symm
        rw [mul_comm] at this
        exact this
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
      calc (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            Nat.choose (5 * k + 5) (2 * k + 2)
        _ = (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              ((2 * k + 2) * Nat.choose (5 * k + 5) (2 * k + 2)) := by ring
        _ = (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              ((5 * k + 5) * Nat.choose (5 * k + 4) (2 * k + 1)) := by rw [h1]
        _ = (5 * k + 5) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              ((2 * k + 1) * Nat.choose (5 * k + 4) (2 * k + 1)) := by ring
        _ = (5 * k + 5) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              ((5 * k + 4) * Nat.choose (5 * k + 3) (2 * k)) := by rw [h2]
        _ = (5 * k + 5) * (5 * k + 4) * (3 * k + 2) * (3 * k + 1) *
              ((3 * k + 3) * Nat.choose (5 * k + 3) (2 * k)) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (3 * k + 2) * (3 * k + 1) *
              ((5 * k + 3) * Nat.choose (5 * k + 2) (2 * k)) := by rw [h3]
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (3 * k + 1) *
              ((3 * k + 2) * Nat.choose (5 * k + 2) (2 * k)) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (3 * k + 1) *
              ((5 * k + 2) * Nat.choose (5 * k + 1) (2 * k)) := by rw [h4]
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) *
              ((3 * k + 1) * Nat.choose (5 * k + 1) (2 * k)) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
              Nat.choose (5 * k) (2 * k) := by rw [h5]; ring
    have hpoly : (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) ≤
        29 * ((2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1)) := by
      zify
      have hdiff : (29 : ℤ) * ((2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1)) -
          (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) =
          7 * (k : ℤ) ^ 5 + 1587 * (k : ℤ) ^ 4 + 4165 * (k : ℤ) ^ 3 +
            3945 * (k : ℤ) ^ 2 + 1588 * (k : ℤ) + 228 := by ring
      linarith [show (0 : ℤ) ≤ 7 * (k : ℤ) ^ 5 + 1587 * (k : ℤ) ^ 4 + 4165 * (k : ℤ) ^ 3 +
          3945 * (k : ℤ) ^ 2 + 1588 * (k : ℤ) + 228 by positivity]
    have hpos : 0 < (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) := by
      positivity
    have hmul : (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
        Nat.choose (5 * (k + 1)) (2 * (k + 1)) ≤
        (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * 29 ^ (k + 1) := by
      rw [hid, pow_succ]
      calc (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
            Nat.choose (5 * k) (2 * k)
        _ ≤ 29 * ((2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1)) *
              29 ^ k := Nat.mul_le_mul hpoly ih
        _ = (2 * k + 2) * (2 * k + 1) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (29 ^ k * 29) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

lemma choose_5k_k_le (k : ℕ) : Nat.choose (5 * k) k ≤ 13 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
        Nat.choose (5 * (k + 1)) (k + 1) =
        (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
          Nat.choose (5 * k) k := by
      have h1 : (k + 1) * Nat.choose (5 * k + 5) (k + 1) =
          (5 * k + 5) * Nat.choose (5 * k + 4) k := by
        have := (Nat.add_one_mul_choose_eq (5 * k + 4) k).symm
        rw [mul_comm] at this
        exact this
      have h2 : (4 * k + 4) * Nat.choose (5 * k + 4) k =
          (5 * k + 4) * Nat.choose (5 * k + 3) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 5 * k + 4),
            ← Nat.choose_symm (by omega : k ≤ 5 * k + 3),
            show 5 * k + 4 - k = 4 * k + 4 by omega,
            show 5 * k + 3 - k = 4 * k + 3 by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k + 3) (4 * k + 3)).symm
        rw [mul_comm] at this
        exact this
      have h3 : (4 * k + 3) * Nat.choose (5 * k + 3) k =
          (5 * k + 3) * Nat.choose (5 * k + 2) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 5 * k + 3),
            ← Nat.choose_symm (by omega : k ≤ 5 * k + 2),
            show 5 * k + 3 - k = 4 * k + 3 by omega,
            show 5 * k + 2 - k = 4 * k + 2 by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k + 2) (4 * k + 2)).symm
        rw [mul_comm] at this
        exact this
      have h4 : (4 * k + 2) * Nat.choose (5 * k + 2) k =
          (5 * k + 2) * Nat.choose (5 * k + 1) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 5 * k + 2),
            ← Nat.choose_symm (by omega : k ≤ 5 * k + 1),
            show 5 * k + 2 - k = 4 * k + 2 by omega,
            show 5 * k + 1 - k = 4 * k + 1 by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k + 1) (4 * k + 1)).symm
        rw [mul_comm] at this
        exact this
      have h5 : (4 * k + 1) * Nat.choose (5 * k + 1) k =
          (5 * k + 1) * Nat.choose (5 * k) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 5 * k + 1),
            ← Nat.choose_symm (by omega : k ≤ 5 * k),
            show 5 * k + 1 - k = 4 * k + 1 by omega,
            show 5 * k - k = 4 * k by omega]
        have := (Nat.add_one_mul_choose_eq (5 * k) (4 * k)).symm
        rw [mul_comm] at this
        exact this
      rw [show 5 * (k + 1) = 5 * k + 5 by omega]
      calc (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
            Nat.choose (5 * k + 5) (k + 1)
        _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              ((k + 1) * Nat.choose (5 * k + 5) (k + 1)) := by ring
        _ = (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              ((5 * k + 5) * Nat.choose (5 * k + 4) k) := by rw [h1]
        _ = (5 * k + 5) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              ((4 * k + 4) * Nat.choose (5 * k + 4) k) := by ring
        _ = (5 * k + 5) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              ((5 * k + 4) * Nat.choose (5 * k + 3) k) := by rw [h2]
        _ = (5 * k + 5) * (5 * k + 4) * (4 * k + 2) * (4 * k + 1) *
              ((4 * k + 3) * Nat.choose (5 * k + 3) k) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (4 * k + 2) * (4 * k + 1) *
              ((5 * k + 3) * Nat.choose (5 * k + 2) k) := by rw [h3]
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (4 * k + 1) *
              ((4 * k + 2) * Nat.choose (5 * k + 2) k) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (4 * k + 1) *
              ((5 * k + 2) * Nat.choose (5 * k + 1) k) := by rw [h4]
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) *
              ((4 * k + 1) * Nat.choose (5 * k + 1) k) := by ring
        _ = (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
              Nat.choose (5 * k) k := by rw [h5]; ring
    have hpoly : (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) ≤
        13 * ((k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1)) := by
      zify
      have hdiff : (13 : ℤ) * ((k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1)) -
          (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) =
          203 * (k : ℤ) ^ 5 + 2273 * (k : ℤ) ^ 4 + 4975 * (k : ℤ) ^ 3 +
            4255 * (k : ℤ) ^ 2 + 1542 * (k : ℤ) + 192 := by ring
      linarith [show (0 : ℤ) ≤ 203 * (k : ℤ) ^ 5 + 2273 * (k : ℤ) ^ 4 + 4975 * (k : ℤ) ^ 3 +
          4255 * (k : ℤ) ^ 2 + 1542 * (k : ℤ) + 192 by positivity]
    have hpos : 0 < (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) := by
      positivity
    have hmul : (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
        Nat.choose (5 * (k + 1)) (k + 1) ≤
        (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * 13 ^ (k + 1) := by
      rw [hid, pow_succ]
      calc (5 * k + 5) * (5 * k + 4) * (5 * k + 3) * (5 * k + 2) * (5 * k + 1) *
            Nat.choose (5 * k) k
        _ ≤ 13 * ((k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1)) *
              13 ^ k := Nat.mul_le_mul hpoly ih
        _ = (k + 1) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
              (13 ^ k * 13) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

lemma choose_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rfl
    · have ha_le : a ≤ b := by omega
      have h1 : Nat.choose n a ≤ Nat.choose n b := ih ha_le (by omega)
      have h2 : Nat.choose n b ≤ Nat.choose n (b + 1) := by
        have hid : (b + 1) * Nat.choose n (b + 1) = (n - b) * Nat.choose n b := by
          rw [mul_comm (b + 1), Nat.choose_succ_right_eq, mul_comm (n.choose b)]
        have hle : b + 1 ≤ n - b := by omega
        have hmul : (b + 1) * Nat.choose n b ≤ (b + 1) * Nat.choose n (b + 1) := by
          rw [hid]
          exact Nat.mul_le_mul_right _ hle
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos b)
      exact h1.trans h2

lemma choose_5k3_2k1_le (k : ℕ) (hk : 1 ≤ k) : Nat.choose (5 * k + 3) (2 * k + 1) ≤ 8 * 29 ^ k := by
  have hid : (2 * k + 1) * (3 * k + 2) * (3 * k + 1) * Nat.choose (5 * k + 3) (2 * k + 1) =
      (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) (2 * k) := by
    have ha : (2 * k + 1) * Nat.choose (5 * k + 3) (2 * k + 1) =
        (5 * k + 3) * Nat.choose (5 * k + 2) (2 * k) := by
      have := (Nat.add_one_mul_choose_eq (5 * k + 2) (2 * k)).symm
      rw [mul_comm] at this
      exact this
    have hb : (3 * k + 2) * Nat.choose (5 * k + 2) (2 * k) =
        (5 * k + 2) * Nat.choose (5 * k + 1) (2 * k) := by
      rw [← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 2),
          ← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 1),
          show 5 * k + 2 - 2 * k = 3 * k + 2 by omega,
          show 5 * k + 1 - 2 * k = 3 * k + 1 by omega]
      have := (Nat.add_one_mul_choose_eq (5 * k + 1) (3 * k + 1)).symm
      rw [mul_comm] at this
      exact this
    have hc : (3 * k + 1) * Nat.choose (5 * k + 1) (2 * k) =
        (5 * k + 1) * Nat.choose (5 * k) (2 * k) := by
      rw [← Nat.choose_symm (by omega : 2 * k ≤ 5 * k + 1),
          ← Nat.choose_symm (by omega : 2 * k ≤ 5 * k),
          show 5 * k + 1 - 2 * k = 3 * k + 1 by omega,
          show 5 * k - 2 * k = 3 * k by omega]
      have := (Nat.add_one_mul_choose_eq (5 * k) (3 * k)).symm
      rw [mul_comm] at this
      exact this
    calc (2 * k + 1) * (3 * k + 2) * (3 * k + 1) * Nat.choose (5 * k + 3) (2 * k + 1)
      _ = (3 * k + 2) * (3 * k + 1) * ((2 * k + 1) * Nat.choose (5 * k + 3) (2 * k + 1)) := by ring
      _ = (3 * k + 2) * (3 * k + 1) * ((5 * k + 3) * Nat.choose (5 * k + 2) (2 * k)) := by rw [ha]
      _ = (5 * k + 3) * (3 * k + 1) * ((3 * k + 2) * Nat.choose (5 * k + 2) (2 * k)) := by ring
      _ = (5 * k + 3) * (3 * k + 1) * ((5 * k + 2) * Nat.choose (5 * k + 1) (2 * k)) := by rw [hb]
      _ = (5 * k + 3) * (5 * k + 2) * ((3 * k + 1) * Nat.choose (5 * k + 1) (2 * k)) := by ring
      _ = (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) (2 * k) := by rw [hc]; ring
  have hpoly : (5 * k + 3) * (5 * k + 2) * (5 * k + 1) ≤
      8 * ((2 * k + 1) * (3 * k + 2) * (3 * k + 1)) := by
    zify
    have hdiff : (8 : ℤ) * ((2 * k + 1) * (3 * k + 2) * (3 * k + 1)) -
        (5 * k + 3) * (5 * k + 2) * (5 * k + 1) =
        19 * (k : ℤ) ^ 3 + 66 * (k : ℤ) ^ 2 + 49 * (k : ℤ) + 10 := by ring
    linarith [show (0 : ℤ) ≤ 19 * (k : ℤ) ^ 3 + 66 * (k : ℤ) ^ 2 + 49 * (k : ℤ) + 10 by positivity]
  have hpos : 0 < (2 * k + 1) * (3 * k + 2) * (3 * k + 1) := by positivity
  have hmul : (2 * k + 1) * (3 * k + 2) * (3 * k + 1) * Nat.choose (5 * k + 3) (2 * k + 1) ≤
      (2 * k + 1) * (3 * k + 2) * (3 * k + 1) * (8 * 29 ^ k) := by
    rw [hid]
    calc (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) (2 * k)
      _ ≤ 8 * ((2 * k + 1) * (3 * k + 2) * (3 * k + 1)) * 29 ^ k :=
          Nat.mul_le_mul hpoly (choose_5k_2k_le k)
      _ = (2 * k + 1) * (3 * k + 2) * (3 * k + 1) * (8 * 29 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

lemma choose_5k3_k2_le (k : ℕ) (hk : 1 ≤ k) : Nat.choose (5 * k + 3) (k + 2) ≤ 32 * 13 ^ k := by
  have hid : (k + 2) * (k + 1) * (4 * k + 1) * Nat.choose (5 * k + 3) (k + 2) =
      (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) k := by
    have ha : (k + 2) * Nat.choose (5 * k + 3) (k + 2) =
        (5 * k + 3) * Nat.choose (5 * k + 2) (k + 1) := by
      have := (Nat.add_one_mul_choose_eq (5 * k + 2) (k + 1)).symm
      rw [mul_comm] at this
      exact this
    have hb : (k + 1) * Nat.choose (5 * k + 2) (k + 1) =
        (5 * k + 2) * Nat.choose (5 * k + 1) k := by
      have := (Nat.add_one_mul_choose_eq (5 * k + 1) k).symm
      rw [mul_comm] at this
      exact this
    have hc : (4 * k + 1) * Nat.choose (5 * k + 1) k =
        (5 * k + 1) * Nat.choose (5 * k) k := by
      rw [← Nat.choose_symm (by omega : k ≤ 5 * k + 1),
          ← Nat.choose_symm (by omega : k ≤ 5 * k),
          show 5 * k + 1 - k = 4 * k + 1 by omega,
          show 5 * k - k = 4 * k by omega]
      have := (Nat.add_one_mul_choose_eq (5 * k) (4 * k)).symm
      rw [mul_comm] at this
      exact this
    calc (k + 2) * (k + 1) * (4 * k + 1) * Nat.choose (5 * k + 3) (k + 2)
      _ = (k + 1) * (4 * k + 1) * ((k + 2) * Nat.choose (5 * k + 3) (k + 2)) := by ring
      _ = (k + 1) * (4 * k + 1) * ((5 * k + 3) * Nat.choose (5 * k + 2) (k + 1)) := by rw [ha]
      _ = (5 * k + 3) * (4 * k + 1) * ((k + 1) * Nat.choose (5 * k + 2) (k + 1)) := by ring
      _ = (5 * k + 3) * (4 * k + 1) * ((5 * k + 2) * Nat.choose (5 * k + 1) k) := by rw [hb]
      _ = (5 * k + 3) * (5 * k + 2) * ((4 * k + 1) * Nat.choose (5 * k + 1) k) := by ring
      _ = (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) k := by rw [hc]; ring
  have hpoly : (5 * k + 3) * (5 * k + 2) * (5 * k + 1) ≤
      32 * ((k + 2) * (k + 1) * (4 * k + 1)) := by
    zify
    have hdiff : (32 : ℤ) * ((k + 2) * (k + 1) * (4 * k + 1)) -
        (5 * k + 3) * (5 * k + 2) * (5 * k + 1) =
        3 * (k : ℤ) ^ 3 + 266 * (k : ℤ) ^ 2 + 297 * (k : ℤ) + 58 := by ring
    linarith [show (0 : ℤ) ≤ 3 * (k : ℤ) ^ 3 + 266 * (k : ℤ) ^ 2 + 297 * (k : ℤ) + 58 by positivity]
  have hpos : 0 < (k + 2) * (k + 1) * (4 * k + 1) := by positivity
  have hmul : (k + 2) * (k + 1) * (4 * k + 1) * Nat.choose (5 * k + 3) (k + 2) ≤
      (k + 2) * (k + 1) * (4 * k + 1) * (32 * 13 ^ k) := by
    rw [hid]
    calc (5 * k + 3) * (5 * k + 2) * (5 * k + 1) * Nat.choose (5 * k) k
      _ ≤ 32 * ((k + 2) * (k + 1) * (4 * k + 1)) * 13 ^ k :=
          Nat.mul_le_mul hpoly (choose_5k_k_le k)
      _ = (k + 2) * (k + 1) * (4 * k + 1) * (32 * 13 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

lemma choose_le_two_pow (n j : ℕ) : Nat.choose n j ≤ 2 ^ n := by
  by_cases hjn : j ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

lemma norm_sum_le_card_mul_sum_norm {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).norm ≤ (s.card : ℤ) * ∑ i ∈ s, (f i).norm := by
  have h1 : ∀ z : GaussianInt, z.norm = z.re ^ 2 + z.im ^ 2 := by
    intro z; simp [Zsqrtd.norm_def]; ring
  simp only [h1]
  have hre : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]
  have him : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    clear hre
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]
  rw [hre, him, Finset.mul_sum]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  have hsq : ∀ (g : ι → ℤ), (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, g i ^ 2 := by
    intro g
    clear hre him
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hpair : 2 * g a * ∑ b ∈ s, g b ≤ (s.card : ℤ) * g a ^ 2 + ∑ b ∈ s, g b ^ 2 := by
        rw [Finset.mul_sum]
        have hle : ∀ b ∈ s, 2 * g a * g b ≤ g a ^ 2 + g b ^ 2 := by
          intro b _
          linarith [sq_nonneg (g a - g b)]
        calc ∑ b ∈ s, 2 * g a * g b
          _ ≤ ∑ b ∈ s, (g a ^ 2 + g b ^ 2) := Finset.sum_le_sum hle
          _ = (s.card : ℤ) * g a ^ 2 + ∑ b ∈ s, g b ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      push_cast
      nlinarith
  have hsq1 := hsq (fun i => (f i).re)
  have hsq2 := hsq (fun i => (f i).im)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith

lemma norm_add_le_two_mul (u v : GaussianInt) :
    (u + v).norm ≤ 2 * (u.norm + v.norm) := by
  have h : (u + v).norm + (u - v).norm = 2 * (u.norm + v.norm) := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  have h0 : 0 ≤ (u - v).norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) _
  linarith

lemma norm_sub_le_two_mul (u v : GaussianInt) :
    (u - v).norm ≤ 2 * (u.norm + v.norm) := by
  have h : (u + v).norm + (u - v).norm = 2 * (u.norm + v.norm) := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring
  have h0 : 0 ≤ (u + v).norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) _
  linarith

lemma norm_pow_eq (z : GaussianInt) (m : ℕ) : (z ^ m).norm = z.norm ^ m := by
  induction m with
  | zero => simp [Zsqrtd.norm_def]
  | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

lemma norm_intCast (c : ℤ) : (c : GaussianInt).norm = c ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma norm_natCast (c : ℕ) : (c : GaussianInt).norm = (c : ℤ) ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma S_g_norm_bound {k s r : ℕ} (hk : 2 ≤ k) (hs1 : 3 * k ≤ s) (hs2 : s ≤ 3 * k + 2)
    (hr1 : 2 * k ≤ r) (hr2 : r ≤ 2 * k + 1) (x y : GaussianInt)
    (hx : x.norm = 13 ^ 4) (hy : y.norm = 13 ^ 4) :
    (S_g s r x y).norm ≤ (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ) := by
  have hrs : r < s := by omega
  unfold S_g
  have hcard : (Finset.range (r + 1)).card ≤ 2 * (k + 1) := by
    rw [Finset.card_range]
    omega
  have hterm : ∀ j ∈ Finset.range (r + 1),
      ((padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j).norm ≤
        (64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow_eq, norm_pow_eq, hx, hy, norm_intCast]
    have hpow : (13 ^ 4 : ℤ) ^ (r - j) * (13 ^ 4 : ℤ) ^ j = 13 ^ (4 * r) := by
      rw [← pow_add, show r - j + j = r by omega, ← pow_mul]
    rw [mul_assoc, hpow]
    have habs : Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j ≤ 64 * 116 ^ k := by
      by_cases hjk : j ≤ k
      · have hc1 : Nat.choose (s + r) (r - j) ≤ 8 * 29 ^ k := by
          have h1 : Nat.choose (s + r) (r - j) ≤ Nat.choose (5 * k + 3) (r - j) :=
            Nat.choose_le_choose (r - j) (by omega)
          have h2 : Nat.choose (5 * k + 3) (r - j) ≤ Nat.choose (5 * k + 3) (2 * k + 1) :=
            choose_le_of_le_half (by omega) (by omega)
          exact h1.trans (h2.trans (choose_5k3_2k1_le k (by omega)))
        have hc2 : Nat.choose (s - r - 1 + j) j ≤ 2 * 4 ^ k := by
          have h1 : Nat.choose (s - r - 1 + j) j ≤ 2 ^ (s - r - 1 + j) := choose_le_two_pow _ _
          have h2 : 2 ^ (s - r - 1 + j) ≤ 2 ^ (2 * k + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
            rw [pow_succ, pow_mul]
            ring
          exact h1.trans (h2.trans_eq h3)
        calc Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j
          _ ≤ (8 * 29 ^ k) * (2 * 4 ^ k) := Nat.mul_le_mul hc1 hc2
          _ = 16 * (29 * 4) ^ k := by rw [mul_pow]; ring
          _ ≤ 64 * 116 ^ k := Nat.mul_le_mul_right _ (by decide)
      · have hc1 : Nat.choose (s + r) (r - j) ≤ 32 * 13 ^ k := by
          have h1 : Nat.choose (s + r) (r - j) ≤ Nat.choose (5 * k + 3) (r - j) :=
            Nat.choose_le_choose (r - j) (by omega)
          have h2 : Nat.choose (5 * k + 3) (r - j) ≤ Nat.choose (5 * k + 3) (k + 2) :=
            choose_le_of_le_half (by omega) (by omega)
          exact h1.trans (h2.trans (choose_5k3_k2_le k (by omega)))
        have hc2 : Nat.choose (s - r - 1 + j) j ≤ 2 * 8 ^ k := by
          have h1 : Nat.choose (s - r - 1 + j) j ≤ 2 ^ (s - r - 1 + j) := choose_le_two_pow _ _
          have h2 : 2 ^ (s - r - 1 + j) ≤ 2 ^ (3 * k + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : 2 ^ (3 * k + 1) = 2 * 8 ^ k := by
            rw [pow_succ, pow_mul]
            ring
          exact h1.trans (h2.trans_eq h3)
        calc Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j
          _ ≤ (32 * 13 ^ k) * (2 * 8 ^ k) := Nat.mul_le_mul hc1 hc2
          _ = 64 * (13 * 8) ^ k := by rw [mul_pow]; ring
          _ ≤ 64 * 116 ^ k := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by decide) k)
    have hcoeff : (padeCoeff s r j) ^ 2 ≤ (64 * 116 ^ k : ℤ) ^ 2 := by
      unfold padeCoeff
      have hsq1 : ((-1 : ℤ) ^ (r - j + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [mul_pow, hsq1, one_mul]
      have habs_z : ((Nat.choose (s + r) (r - j) * Nat.choose (s - r - 1 + j) j : ℕ) : ℤ) ≤
          (64 * 116 ^ k : ℤ) := by
        exact_mod_cast habs
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hsum := norm_sum_le_card_mul_sum_norm (Finset.range (r + 1))
    (fun j => (padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j)
  have hsum2 : ∑ j ∈ Finset.range (r + 1),
      ((padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j).norm ≤
      ((Finset.range (r + 1)).card : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)) := by
    calc ∑ j ∈ Finset.range (r + 1),
          ((padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j).norm
      _ ≤ ∑ _j ∈ Finset.range (r + 1), (64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.range (r + 1)).card : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_z : ((Finset.range (r + 1)).card : ℤ) ≤ 2 * (k + 1) := by exact_mod_cast hcard
  calc (∑ j ∈ Finset.range (r + 1),
        (padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j).norm
    _ ≤ ((Finset.range (r + 1)).card : ℤ) * ∑ j ∈ Finset.range (r + 1),
          ((padeCoeff s r j : GaussianInt) * y ^ (r - j) * x ^ j).norm := hsum
    _ ≤ ((Finset.range (r + 1)).card : ℤ) *
          (((Finset.range (r + 1)).card : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ))) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ ≤ (2 * (k + 1) : ℤ) * ((2 * (k + 1) : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ))) := by
        have hnn : 0 ≤ (64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ) := by positivity
        have hnn2 : 0 ≤ ((Finset.range (r + 1)).card : ℤ) *
            ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)) := by positivity
        calc ((Finset.range (r + 1)).card : ℤ) *
              (((Finset.range (r + 1)).card : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)))
          _ ≤ (2 * (k + 1) : ℤ) *
                (((Finset.range (r + 1)).card : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ))) :=
              mul_le_mul_of_nonneg_right hcard_z hnn2
          _ ≤ (2 * (k + 1) : ℤ) *
                ((2 * (k + 1) : ℤ) * ((64 * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_z hnn) (by positivity)
    _ = (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ) := by ring

lemma A_sub_C_norm_bound {k s r : ℕ} (hk : 2 ≤ k) (hs1 : 3 * k ≤ s) (hs2 : s ≤ 3 * k + 2)
    (hr1 : 2 * k ≤ r) (hr2 : r ≤ 2 * k + 1) :
    (A_g s r - C_g s r).norm ≤
      ((s - r : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
        (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by
  have hrs : r < s := by omega
  rw [A_sub_C_eq hrs]
  have hcard : (Finset.Ico (2 * r + 1) (s + r + 1)).card = s - r := by
    rw [Nat.card_Ico]
    omega
  have hterm : ∀ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
      (- ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
          Yg ^ (s + r - m) * Dg ^ m).norm ≤
        (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_neg, norm_pow_eq, norm_pow_eq,
      Yg_norm, Dg_norm, norm_natCast]
    have hc1 : Nat.choose (s + r) m ≤ 32 * 13 ^ k := by
      rw [← Nat.choose_symm (by omega : m ≤ s + r)]
      have h1 : Nat.choose (s + r) (s + r - m) ≤ Nat.choose (5 * k + 3) (s + r - m) :=
        Nat.choose_le_choose _ (by omega)
      have h2 : Nat.choose (5 * k + 3) (s + r - m) ≤ Nat.choose (5 * k + 3) (k + 2) :=
        choose_le_of_le_half (by omega) (by omega)
      exact h1.trans (h2.trans (choose_5k3_k2_le k (by omega)))
    have hc2 : Nat.choose (m - r - 1) r ≤ 2 * 8 ^ k := by
      have h1 : Nat.choose (m - r - 1) r ≤ 2 ^ (m - r - 1) := choose_le_two_pow _ _
      have h2 : 2 ^ (m - r - 1) ≤ 2 ^ (3 * k + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (3 * k + 1) = 2 * 8 ^ k := by
        rw [pow_succ, pow_mul]
        ring
      exact h1.trans (h2.trans_eq h3)
    have hcoeff : ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) ^ 2 ≤
        (64 * 104 ^ k : ℤ) ^ 2 := by
      have habs : Nat.choose (s + r) m * Nat.choose (m - r - 1) r ≤ 64 * 104 ^ k := by
        calc Nat.choose (s + r) m * Nat.choose (m - r - 1) r
          _ ≤ (32 * 13 ^ k) * (2 * 8 ^ k) := Nat.mul_le_mul hc1 hc2
          _ = 64 * (13 * 8) ^ k := by rw [mul_pow]; ring
      have habs_z : ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) ≤
          (64 * 104 ^ k : ℤ) := by exact_mod_cast habs
      nlinarith
    have hpow : (13 ^ 4 : ℤ) ^ (s + r - m) * (2 : ℤ) ^ m ≤
        (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by
      set t := m - (2 * r + 1)
      have hm_eq : m = (2 * r + 1) + t := by omega
      have hsr_eq : s + r - m = (s - r - 1) - t := by omega
      have ht_le : t ≤ s - r - 1 := by omega
      have h2_le : (2 : ℤ) ^ t ≤ (13 ^ 4 : ℤ) ^ t := by
        exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 13 ^ 4) t
      calc (13 ^ 4 : ℤ) ^ (s + r - m) * (2 : ℤ) ^ m
        _ = (13 ^ 4 : ℤ) ^ ((s - r - 1) - t) * ((2 : ℤ) ^ (2 * r + 1) * (2 : ℤ) ^ t) := by
            rw [hsr_eq, hm_eq, pow_add]
        _ ≤ (13 ^ 4 : ℤ) ^ ((s - r - 1) - t) * ((2 : ℤ) ^ (2 * r + 1) * (13 ^ 4 : ℤ) ^ t) := by
            gcongr
        _ = (13 ^ 4 : ℤ) ^ (((s - r - 1) - t) + t) * (2 : ℤ) ^ (2 * r + 1) := by
            rw [pow_add]; ring
        _ = (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by
            rw [Nat.sub_add_cancel ht_le, ← pow_mul]
    calc (((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) ^ 2) *
          (13 ^ 4 : ℤ) ^ (s + r - m) * (2 : ℤ) ^ m
      _ = (((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : ℤ) ^ 2) *
            ((13 ^ 4 : ℤ) ^ (s + r - m) * (2 : ℤ) ^ m) := by ring
      _ ≤ (64 * 104 ^ k : ℤ) ^ 2 * ((13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ)) :=
          mul_le_mul hcoeff hpow (by positivity) (by positivity)
      _ = (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by
          ring
  have hsum := norm_sum_le_card_mul_sum_norm (Finset.Ico (2 * r + 1) (s + r + 1))
    (fun m => - ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
        Yg ^ (s + r - m) * Dg ^ m)
  have hsum2 : ∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
      (- ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
          Yg ^ (s + r - m) * Dg ^ m).norm ≤
      ((s - r : ℕ) : ℤ) * ((64 * 104 ^ k : ℤ) ^ 2 *
        (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ)) := by
    calc ∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
          (- ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
              Yg ^ (s + r - m) * Dg ^ m).norm
      _ ≤ ∑ _m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
            (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) :=
          Finset.sum_le_sum hterm
      _ = ((s - r : ℕ) : ℤ) * ((64 * 104 ^ k : ℤ) ^ 2 *
            (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hcard] at hsum
  calc (∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
        - ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
          Yg ^ (s + r - m) * Dg ^ m).norm
    _ ≤ ((s - r : ℕ) : ℤ) * ∑ m ∈ Finset.Ico (2 * r + 1) (s + r + 1),
          (- ((Nat.choose (s + r) m * Nat.choose (m - r - 1) r : ℕ) : GaussianInt) *
              Yg ^ (s + r - m) * Dg ^ m).norm := hsum
    _ ≤ ((s - r : ℕ) : ℤ) * (((s - r : ℕ) : ℤ) * ((64 * 104 ^ k : ℤ) ^ 2 *
          (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ))) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = ((s - r : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
          (13 ^ (4 * (s - r - 1)) : ℤ) * (2 ^ (2 * r + 1) : ℤ) := by ring

lemma exp_add_ineq (k : ℕ) (hk : 66 ≤ k) :
    2 ^ 18 * 13 ^ 4 * (k + 1) ^ 2 * (116 ^ 2) ^ k < (13 ^ 4) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep1 : 13456 * (k + 2) ^ 2 ≤ 28561 * (k + 1) ^ 2 := by
      nlinarith
    have h1 : (116 ^ 2 : ℕ) = 13456 := by decide
    have h2 : (13 ^ 4 : ℕ) = 28561 := by decide
    rw [pow_succ, pow_succ]
    calc 2 ^ 18 * 13 ^ 4 * (k + 1 + 1) ^ 2 * ((116 ^ 2) ^ k * 116 ^ 2)
      _ = 2 ^ 18 * 13 ^ 4 * (13456 * (k + 2) ^ 2) * (116 ^ 2) ^ k := by rw [h1]; ring
      _ ≤ 2 ^ 18 * 13 ^ 4 * (28561 * (k + 1) ^ 2) * (116 ^ 2) ^ k := by gcongr
      _ = 28561 * (2 ^ 18 * 13 ^ 4 * (k + 1) ^ 2 * (116 ^ 2) ^ k) := by ring
      _ < 28561 * (13 ^ 4) ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = (13 ^ 4) ^ k * 13 ^ 4 := by rw [h2]; ring

lemma exp_sub_ineq (k : ℕ) (hk : 66 ≤ k) :
    4 * 5 ^ 6 * 64 ^ 2 * 13 ^ 4 * 2 ^ 3 * (k + 2) ^ 2 *
        (5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4) ^ k < (13 ^ 24) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep1 : 11 * (k + 3) ^ 2 ≤ 12 * (k + 2) ^ 2 := by
      nlinarith
    have hstep2 : 12 * (5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4) < 11 * 13 ^ 24 := by
      decide
    set C0 := 4 * 5 ^ 6 * 64 ^ 2 * 13 ^ 4 * 2 ^ 3
    set A0 := 5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4
    set B0 := 13 ^ 24
    have hmul : 11 * (C0 * (k + 1 + 2) ^ 2 * A0 ^ (k + 1)) < 11 * B0 ^ (k + 1) := by
      calc 11 * (C0 * (k + 1 + 2) ^ 2 * A0 ^ (k + 1))
        _ = C0 * (11 * (k + 3) ^ 2) * A0 ^ k * A0 := by rw [pow_succ]; ring
        _ ≤ C0 * (12 * (k + 2) ^ 2) * A0 ^ k * A0 := by gcongr
        _ = (12 * A0) * (C0 * (k + 2) ^ 2 * A0 ^ k) := by ring
        _ < (11 * B0) * B0 ^ k := by
            calc (12 * A0) * (C0 * (k + 2) ^ 2 * A0 ^ k)
              _ < (11 * B0) * (C0 * (k + 2) ^ 2 * A0 ^ k) :=
                  Nat.mul_lt_mul_of_pos_right hstep2 (by positivity)
              _ < (11 * B0) * B0 ^ k :=
                  Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = 11 * B0 ^ (k + 1) := by rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul

lemma A_add_C_lt {k s r : ℕ} (hk : 66 ≤ k) (hs1 : 3 * k ≤ s) (hs2 : s ≤ 3 * k + 2)
    (hr1 : 2 * k ≤ r) (hr2 : r ≤ 2 * k + 1) :
    4 * (A_g s r + C_g s r).norm < (13 ^ (8 * s) : ℤ) := by
  have hS1 := S_g_norm_bound (by omega) hs1 hs2 hr1 hr2 Xg Yg Xg_norm Yg_norm
  have hS2 := S_g_norm_bound (by omega) hs1 hs2 hr1 hr2 Yg Xg Yg_norm Xg_norm
  have hA : (A_g s r).norm ≤ (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ) := by
    unfold A_g
    rw [Zsqrtd.norm_mul, norm_pow_eq, Xg_norm]
    calc (13 ^ 4 : ℤ) ^ s * (S_g s r Xg Yg).norm
      _ ≤ (13 ^ 4 : ℤ) ^ s * ((128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * ((13 ^ 4 : ℤ) ^ s * (13 ^ (4 * r) : ℤ)) := by ring
      _ = (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ) := by
          rw [← pow_mul, ← pow_add]
  have hC : (C_g s r).norm ≤ (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ) := by
    unfold C_g
    rw [Zsqrtd.norm_mul, norm_pow_eq, Yg_norm]
    calc (13 ^ 4 : ℤ) ^ s * (S_g s r Yg Xg).norm
      _ ≤ (13 ^ 4 : ℤ) ^ s * ((128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * r) : ℤ)) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * ((13 ^ 4 : ℤ) ^ s * (13 ^ (4 * r) : ℤ)) := by ring
      _ = (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ) := by
          rw [← pow_mul, ← pow_add]
  have hAC : 4 * (A_g s r + C_g s r).norm ≤
      16 * (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ) := by
    have := norm_add_le_two_mul (A_g s r) (C_g s r)
    linarith
  have hexp : 16 * (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ 4 : ℤ) < (13 ^ (4 * k) : ℤ) := by
    have hnat := exp_add_ineq k hk
    have hz : (2 ^ 18 * 13 ^ 4 * (k + 1) ^ 2 * (116 ^ 2) ^ k : ℤ) < (13 ^ 4) ^ k := by
      exact_mod_cast hnat
    calc 16 * (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ 4 : ℤ)
      _ = (2 ^ 18 * 13 ^ 4 * (k + 1) ^ 2 * (116 ^ 2) ^ k : ℤ) := by rw [← pow_mul]; ring
      _ < ((13 ^ 4 : ℤ) ^ k) := hz
      _ = (13 ^ (4 * k) : ℤ) := by rw [← pow_mul]
  have h4k : 4 * k ≤ 4 * s - 4 * r + 4 := by omega
  have h8s : 4 * s + 4 * r + (4 * s - 4 * r) = 8 * s := by omega
  have hmul : (13 ^ 4 : ℤ) * (4 * (A_g s r + C_g s r).norm) < (13 ^ 4 : ℤ) * (13 ^ (8 * s) : ℤ) := by
    calc (13 ^ 4 : ℤ) * (4 * (A_g s r + C_g s r).norm)
      _ ≤ (13 ^ 4 : ℤ) * (16 * (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ (4 * s + 4 * r) : ℤ)) :=
          mul_le_mul_of_nonneg_left hAC (by positivity)
      _ = (16 * (128 * (k + 1) * 116 ^ k : ℤ) ^ 2 * (13 ^ 4 : ℤ)) * (13 ^ (4 * s + 4 * r) : ℤ) := by
          ring
      _ < (13 ^ (4 * k) : ℤ) * (13 ^ (4 * s + 4 * r) : ℤ) :=
          mul_lt_mul_of_pos_right hexp (by positivity)
      _ ≤ (13 ^ (4 * s - 4 * r + 4) : ℤ) * (13 ^ (4 * s + 4 * r) : ℤ) := by
          gcongr
          decide
      _ = (13 ^ 4 : ℤ) * ((13 ^ (4 * s - 4 * r) : ℤ) * (13 ^ (4 * s + 4 * r) : ℤ)) := by
          rw [pow_add]; ring
      _ = (13 ^ 4 : ℤ) * (13 ^ (8 * s) : ℤ) := by
          rw [← pow_add, add_comm (4 * s - 4 * r), h8s]
  exact lt_of_mul_lt_mul_left hmul (by positivity)

lemma A_sub_C_lt {n k s r : ℕ} (hk : 66 ≤ k) (hs1 : 3 * k ≤ s) (hs2 : s ≤ 3 * k + 2)
    (hr1 : 2 * k ≤ r) (hr2 : r ≤ 2 * k + 1) (hn : n ≤ 4 * s + 3) :
    4 * (5 ^ (2 * n) : ℤ) * (A_g s r - C_g s r).norm < (13 ^ (8 * s) : ℤ) := by
  have hsub := A_sub_C_norm_bound (by omega) hs1 hs2 hr1 hr2
  have h5n : (5 ^ (2 * n) : ℤ) ≤ (5 ^ 6 : ℤ) * (5 ^ (8 * s) : ℤ) := by
    have hpow : 2 * n ≤ 8 * s + 6 := by omega
    calc (5 ^ (2 * n) : ℤ) ≤ (5 ^ (8 * s + 6) : ℤ) := pow_le_pow_right₀ (by decide) hpow
      _ = (5 ^ 6 : ℤ) * (5 ^ (8 * s) : ℤ) := by rw [pow_add]; ring
  have hsr : ((s - r : ℕ) : ℤ) ^ 2 ≤ ((k + 2 : ℕ) : ℤ) ^ 2 := by
    have h1 : s - r ≤ k + 2 := by omega
    have h2 : ((s - r : ℕ) : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by exact_mod_cast h1
    nlinarith
  have h13_exp : (13 ^ (4 * (s - r - 1)) : ℤ) ≤ (13 ^ (4 * k + 4) : ℤ) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have h2_exp : (2 ^ (2 * r + 1) : ℤ) ≤ (2 ^ (4 * k + 3) : ℤ) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have h5_13 : (5 ^ (8 * s) : ℤ) * (13 ^ (24 * k) : ℤ) ≤ (13 ^ (8 * s) : ℤ) * (5 ^ (24 * k) : ℤ) := by
    have h24k : 24 * k ≤ 8 * s := by omega
    have hsplit1 : (5 ^ (8 * s) : ℤ) = (5 ^ (24 * k) : ℤ) * (5 ^ (8 * s - 24 * k) : ℤ) := by
      rw [← pow_add, Nat.add_sub_cancel' h24k]
    have hsplit2 : (13 ^ (8 * s) : ℤ) = (13 ^ (24 * k) : ℤ) * (13 ^ (8 * s - 24 * k) : ℤ) := by
      rw [← pow_add, Nat.add_sub_cancel' h24k]
    rw [hsplit1, hsplit2]
    have h513 : (5 ^ (8 * s - 24 * k) : ℤ) ≤ (13 ^ (8 * s - 24 * k) : ℤ) := by
      gcongr; decide
    calc (5 ^ (24 * k) : ℤ) * (5 ^ (8 * s - 24 * k) : ℤ) * (13 ^ (24 * k) : ℤ)
      _ = (5 ^ (24 * k) : ℤ) * (13 ^ (24 * k) : ℤ) * (5 ^ (8 * s - 24 * k) : ℤ) := by ring
      _ ≤ (5 ^ (24 * k) : ℤ) * (13 ^ (24 * k) : ℤ) * (13 ^ (8 * s - 24 * k) : ℤ) :=
          mul_le_mul_of_nonneg_left h513 (by positivity)
      _ = (13 ^ (24 * k) : ℤ) * (13 ^ (8 * s - 24 * k) : ℤ) * (5 ^ (24 * k) : ℤ) := by ring
  have hexp : 4 * (5 ^ 6 : ℤ) * ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
      (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ) * (5 ^ (24 * k) : ℤ) < (13 ^ (24 * k) : ℤ) := by
    have hnat := exp_sub_ineq k hk
    have hz : (4 * 5 ^ 6 * 64 ^ 2 * 13 ^ 4 * 2 ^ 3 * (k + 2) ^ 2 *
        (5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4) ^ k : ℤ) < (13 ^ 24) ^ k := by
      exact_mod_cast hnat
    have heq : 4 * (5 ^ 6 : ℤ) * ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
        (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ) * (5 ^ (24 * k) : ℤ) =
        (4 * 5 ^ 6 * 64 ^ 2 * 13 ^ 4 * 2 ^ 3 * (k + 2) ^ 2 *
          (5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4) ^ k : ℤ) := by
      have hpow : ((5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4 : ℤ) ^ k) =
          (5 : ℤ) ^ (24 * k) * (104 : ℤ) ^ (2 * k) * (13 : ℤ) ^ (4 * k) * (2 : ℤ) ^ (4 * k) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [hpow, pow_add 13 (4 * k) 4, pow_add 2 (4 * k) 3]
      push_cast
      rw [mul_pow, ← pow_mul]
      ring
    rw [heq]
    calc (4 * 5 ^ 6 * 64 ^ 2 * 13 ^ 4 * 2 ^ 3 * (k + 2) ^ 2 *
          (5 ^ 24 * 104 ^ 2 * 13 ^ 4 * 2 ^ 4) ^ k : ℤ)
      _ < ((13 ^ 24 : ℤ) ^ k) := hz
      _ = (13 ^ (24 * k) : ℤ) := by rw [← pow_mul]
  have hsub2 : (A_g s r - C_g s r).norm ≤
      ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
        (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ) := by
    have h1 : ((s - r : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 ≤
        ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsr (by positivity)
    have h2 : ((s - r : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * (s - r - 1)) : ℤ) ≤
        ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * k + 4) : ℤ) :=
      mul_le_mul h1 h13_exp (by positivity) (by positivity)
    have h3 : ((s - r : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * (s - r - 1)) : ℤ) *
          (2 ^ (2 * r + 1) : ℤ) ≤
        ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 * (13 ^ (4 * k + 4) : ℤ) *
          (2 ^ (4 * k + 3) : ℤ) :=
      mul_le_mul h2 h2_exp (by positivity) (by positivity)
    exact hsub.trans h3
  have hmul : (13 ^ (24 * k) : ℤ) * (4 * (5 ^ (2 * n) : ℤ) * (A_g s r - C_g s r).norm) <
      (13 ^ (24 * k) : ℤ) * (13 ^ (8 * s) : ℤ) := by
    have hnnA : 0 ≤ (A_g s r - C_g s r).norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) _
    have hstep1 : 4 * (5 ^ (2 * n) : ℤ) * (A_g s r - C_g s r).norm ≤
        4 * ((5 ^ 6 : ℤ) * (5 ^ (8 * s) : ℤ)) *
          (((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
            (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h5n (by positivity)) hsub2 hnnA (by positivity)
    calc (13 ^ (24 * k) : ℤ) * (4 * (5 ^ (2 * n) : ℤ) * (A_g s r - C_g s r).norm)
      _ ≤ (13 ^ (24 * k) : ℤ) * (4 * ((5 ^ 6 : ℤ) * (5 ^ (8 * s) : ℤ)) *
            (((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
              (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (4 * (5 ^ 6 : ℤ) * ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
            (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ)) *
            ((5 ^ (8 * s) : ℤ) * (13 ^ (24 * k) : ℤ)) := by ring
      _ ≤ (4 * (5 ^ 6 : ℤ) * ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
            (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ)) *
            ((13 ^ (8 * s) : ℤ) * (5 ^ (24 * k) : ℤ)) :=
          mul_le_mul_of_nonneg_left h5_13 (by positivity)
      _ = (4 * (5 ^ 6 : ℤ) * ((k + 2 : ℕ) : ℤ) ^ 2 * (64 * 104 ^ k : ℤ) ^ 2 *
            (13 ^ (4 * k + 4) : ℤ) * (2 ^ (4 * k + 3) : ℤ) * (5 ^ (24 * k) : ℤ)) *
            (13 ^ (8 * s) : ℤ) := by ring
      _ < (13 ^ (24 * k) : ℤ) * (13 ^ (8 * s) : ℤ) :=
          mul_lt_mul_of_pos_right hexp (by positivity)
  exact lt_of_mul_lt_mul_left hmul (by positivity)

lemma large_range {n : ℕ} (hn : 800 < n) : ¬ ∃ k < 5 ^ n, 13 ^ n ∣ k ^ 2 + 1 := by
  rintro ⟨m, hm_lt, hm_dvd⟩
  obtain ⟨x, hx_lt, hx_div⟩ := orient_root hm_lt hm_dvd
  set s := n / 4
  set k := s / 3
  set r := 2 * k
  have hs_ge : 200 ≤ s := by omega
  have hk_ge : 66 ≤ k := by omega
  have hs1 : 3 * k ≤ s := by omega
  have hs2 : s ≤ 3 * k + 2 := by omega
  have hn_le : n ≤ 4 * s + 3 := by omega
  have h4s_le : 4 * s ≤ n := by omega
  have hvanish : ∀ rr ∈ ({r, r + 1} : Finset ℕ),
      A_g s rr * ((x : GaussianInt) - Ig) = C_g s rr * ((x : GaussianInt) + Ig) := by
    intro rr hrr
    have hrr_bounds : 2 * k ≤ rr ∧ rr ≤ 2 * k + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrr
      rcases hrr with rfl | rfl <;> omega
    set Z := A_g s rr * ((x : GaussianInt) - Ig) - C_g s rr * ((x : GaussianInt) + Ig)
    have hZ_dvd : (13 ^ (4 * s) : GaussianInt) ∣ Z := pade_divisibility h4s_le hx_div
    have hZ_norm : Z.norm < (13 ^ (8 * s) : ℤ) := by
      have hZ_eq : Z = (A_g s rr - C_g s rr) * (x : GaussianInt) - (A_g s rr + C_g s rr) * Ig := by
        simp only [Z]
        ring
      have hsub := norm_sub_le_two_mul ((A_g s rr - C_g s rr) * (x : GaussianInt))
        ((A_g s rr + C_g s rr) * Ig)
      rw [← hZ_eq, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Ig_norm, mul_one, norm_intCast] at hsub
      have hx2 : x ^ 2 ≤ (5 ^ (2 * n) : ℤ) := by
        have h1 : x.natAbs ^ 2 < (5 ^ n) ^ 2 := Nat.pow_lt_pow_left hx_lt (by decide)
        have h2 : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
        have h3 : (5 ^ n : ℕ) ^ 2 = 5 ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        have h4 : (x.natAbs : ℤ) ^ 2 < (5 ^ (2 * n) : ℤ) := by exact_mod_cast h3 ▸ h1
        linarith
      have hlt1 := A_sub_C_lt hk_ge hs1 hs2 hrr_bounds.1 hrr_bounds.2 hn_le
      have hlt2 := A_add_C_lt hk_ge hs1 hs2 hrr_bounds.1 hrr_bounds.2
      have hnn : 0 ≤ (A_g s rr - C_g s rr).norm := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) _
      have hbound1 : 2 * ((A_g s rr - C_g s rr).norm * x ^ 2) ≤
          2 * ((5 ^ (2 * n) : ℤ) * (A_g s rr - C_g s rr).norm) := by
        nlinarith
      linarith
    have hZ_zero : Z = 0 := by
      by_contra hZ_ne
      rcases hZ_dvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun hq0 => hZ_ne (by rw [hq, hq0, mul_zero])
      have hqn : 1 ≤ q.norm := by
        have hq_norm : q.norm = q.re ^ 2 + q.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
        have hq_pos : 0 < q.norm := by
          have hnz : q.re ≠ 0 ∨ q.im ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hq_ne (Zsqrtd.ext hcon.1 hcon.2)
          rw [hq_norm]
          rcases hnz with h | h <;> nlinarith [sq_pos_iff.mpr h, sq_nonneg q.re, sq_nonneg q.im]
        omega
      have hnorm := congrArg Zsqrtd.norm hq
      have h13norm : (13 ^ (4 * s) : GaussianInt).norm = (13 ^ (8 * s) : ℤ) := by
        rw [show (13 ^ (4 * s) : GaussianInt) = ((13 ^ (4 * s) : ℤ) : GaussianInt) by push_cast; rfl,
          norm_intCast, ← pow_mul]
        ring
      rw [Zsqrtd.norm_mul, h13norm] at hnorm
      have hge : (13 ^ (8 * s) : ℤ) ≤ Z.norm := by
        rw [hnorm]
        exact le_mul_of_one_le_right (by positivity) hqn
      omega
    exact sub_eq_zero.mp hZ_zero
  have h1 := hvanish r (by simp)
  have h2 := hvanish (r + 1) (by simp)
  have hdet_mul : (A_g s r * C_g s (r + 1) - A_g s (r + 1) * C_g s r) *
      ((x : GaussianInt) - Ig) = 0 := by
    linear_combination C_g s (r + 1) * h1 - C_g s r * h2
  have hxI_ne : (x : GaussianInt) - Ig ≠ 0 := by
    intro h0
    have him := congrArg Zsqrtd.im h0
    simp [Ig] at him
  have hdet0 : A_g s r * C_g s (r + 1) - A_g s (r + 1) * C_g s r = 0 :=
    (mul_eq_zero.mp hdet_mul).resolve_right hxI_ne
  exact wronskian_gaussian (by omega : r + 1 < s) hdet0

end A274721_H1

theorem OMA.solution : OMA.R_oeis_a274721_R1.H1 := by
  intro n hn
  by_cases hle : n ≤ 800
  · exact A274721_H1.small_range hn hle
  · exact A274721_H1.large_range (by omega)

