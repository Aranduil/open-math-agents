import OMAStatements.S_mo_445534_c2

namespace OMA.P_mo_445534_c2

/-- Rational Raney number `(a / (a + b * d)) * C(a + b * d, d)` (equal to `1` at `d = 0`,
and `0` at `a = 0, d > 0`). -/
private def raney (b a d : ℕ) : ℚ :=
  if d = 0 then 1
  else if a = 0 then 0
  else ((a : ℚ) / ((a + b * d : ℕ) : ℚ)) * ((Nat.choose (a + b * d) d : ℕ) : ℚ)

private lemma raney_zero_right (b a : ℕ) : raney b a 0 = 1 := by simp [raney]

private lemma raney_zero_left (b d : ℕ) : raney b 0 d = if d = 0 then 1 else 0 := by
  cases d <;> simp [raney]

private lemma raney_b_zero (a d : ℕ) : raney 0 a d = (Nat.choose a d : ℚ) := by
  cases d with
  | zero => simp [raney]
  | succ d =>
    cases a with
    | zero => simp [raney]
    | succ a =>
      have hne : (a + 1 : ℚ) ≠ 0 := by positivity
      simp only [raney, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      rw [div_self hne, one_mul]

/-- Key Raney shift identity: `raney b 1 (d + 1) = raney b b d` (for `b ≥ 1`). -/
private lemma raney_one_succ (b d : ℕ) (hb : 1 ≤ b) :
    raney b 1 (d + 1) = raney b b d := by
  cases d with
  | zero =>
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have h1 : (1 + (b : ℚ)) ≠ 0 := by positivity
    simp only [raney, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show b ≠ 0 by omega, mul_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
      mul_zero, add_zero, Nat.choose_zero_right]
    field_simp [hb0, h1]
  | succ d =>
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have h1 : ((1 + b * (d + 2) : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((b + b * (d + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have h3 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hd2 : d + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
    have hd1 : d + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [raney, hd2, hd1, one_ne_zero, ↓reduceIte,
      show b ≠ 0 by omega, Nat.cast_one]
    have hch : (d + 2) * Nat.choose (1 + b * (d + 2)) (d + 2) =
        (1 + b * (d + 2)) * Nat.choose (b * (d + 2)) (d + 1) := by
      have h := Nat.add_one_mul_choose_eq (b * (d + 2)) (d + 1)
      rw [show b * (d + 2) + 1 = 1 + b * (d + 2) by omega] at h
      linarith
    have hchQ : ((d + 2 : ℕ) : ℚ) * ((Nat.choose (1 + b * (d + 2)) (d + 2) : ℕ) : ℚ) =
        ((1 + b * (d + 2) : ℕ) : ℚ) * ((Nat.choose (b * (d + 2)) (d + 1) : ℕ) : ℚ) := by
      exact_mod_cast hch
    have heq : b + b * (d + 1) = b * (d + 2) := by ring
    rw [heq] at h2 ⊢
    have heq2 : ((b * (d + 2) : ℕ) : ℚ) = (b : ℚ) * ((d + 2 : ℕ) : ℚ) := by push_cast; ring
    rw [heq2]
    field_simp [h1, hb0, h3]
    rw [show 1 + b * (d + 1 + 1) = 1 + b * (d + 2) by ring]
    linarith [hchQ]

/-- Step weight for Łukasiewicz words (`true ↦ b - 1`, `false ↦ -1`). -/
private def lstep (b : ℕ) (x : Bool) : ℤ := if x then (b : ℤ) - 1 else -1

/-- Prefix sum of a finite word `w : Fin n → Bool`. -/
private def psum (b : ℕ) {n : ℕ} (w : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k), lstep b (w i)

/-- A word is valid for parameter `a` if all proper prefixes `1 ≤ k < n` stay strictly above `-a`. -/
private def isValid (b a d : ℕ) (w : Fin (a + b * d) → Bool) : Prop :=
  (Finset.univ.filter (fun i => w i = true)).card = d ∧
  ∀ k : ℕ, k < a + b * d → -(a : ℤ) < psum b w k

/-- Total weight of any word with `d` occurrences of `true` is `-a`. -/
private lemma psum_full (b a d : ℕ) (w : Fin (a + b * d) → Bool)
    (hc : (Finset.univ.filter (fun i => w i = true)).card = d) :
    psum b w (a + b * d) = -(a : ℤ) := by
  have hfilt : (Finset.univ : Finset (Fin (a + b * d))).filter (fun i => i.val < a + b * d) =
      Finset.univ := Finset.filter_eq_self.mpr fun i _ => i.isLt
  rw [psum, hfilt]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (a + b * d)))
    (fun i => w i = true) (fun i => lstep b (w i))
  rw [← hsplit]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => w i = true), lstep b (w i) =
      (d : ℤ) * ((b : ℤ) - 1) := by
    trans (∑ _i ∈ Finset.univ.filter (fun i => w i = true), ((b : ℤ) - 1))
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [lstep, (Finset.mem_filter.mp hi).2]
    · rw [Finset.sum_const, hc, nsmul_eq_mul]
  have hcf : (Finset.univ.filter (fun i => ¬ w i = true)).card = a + b * d - d := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + b * d))))
      (p := fun i => w i = true)
    rw [hc, Finset.card_univ, Fintype.card_fin] at h
    omega
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ w i = true), lstep b (w i) =
      ((a + b * d - d : ℕ) : ℤ) * (-1) := by
    trans (∑ _i ∈ Finset.univ.filter (fun i => ¬ w i = true), (-1 : ℤ))
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hf : w i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [lstep, hf]
    · rw [Finset.sum_const, hcf, nsmul_eq_mul]
  rw [h1, h2]
  have hdle : d ≤ a + b * d := by
    by_contra hgt; push Not at hgt
    have := hc ▸ Finset.card_le_univ (Finset.univ.filter (fun i => w i = true))
    simp only [Fintype.card_fin] at this
    omega
  have hd_cast : ((a + b * d - d : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) * (d : ℤ) - (d : ℤ) := by
    have h := Nat.cast_sub (R := ℤ) hdle; push_cast at h; exact h
  rw [hd_cast]; ring

set_option maxHeartbeats 800000 in
open Classical in
/-- Raney's Lemma: for `b ≥ 1`, `a ≥ 1`, and any word `w` with `d` trues in length `n = a + b * d`,
exactly `a` cyclic rotations of `w` satisfy `isValid b a d`. -/
private lemma card_valid_rotations (b a d : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a)
    (w : Fin (a + b * d) → Bool)
    (hc : (Finset.univ.filter (fun i => w i = true)).card = d) :
    ((Finset.univ : Finset (Fin (a + b * d))).filter (fun r : Fin (a + b * d) =>
      isValid b a d (fun i => w ⟨(r.val + i.val) % (a + b * d), Nat.mod_lt _ (by omega)⟩))).card = a := by
  classical
  let n : ℕ := a + b * d
  have hn : 0 < n := by omega
  let stepZ : ℤ → ℤ := fun i => lstep b (w ⟨(i % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
    omega⟩)
  have hstep_per : ∀ i : ℤ, stepZ (i + n) = stepZ i := fun i => by
    simp [stepZ, Int.add_emod_right]
  have hstep_ge : ∀ i : ℤ, -1 ≤ stepZ i := fun i => by
    dsimp only [stepZ, lstep]
    split_ifs <;> omega
  -- Quasi-periodic running sum s : ℤ → ℤ with s 0 = 0 and s (i + 1) = s i + stepZ i
  let s : ℤ → ℤ := fun i => -(a : ℤ) * (i / (n : ℤ)) + psum b w (i % (n : ℤ)).toNat
  have hs_zero : s 0 = 0 := by simp [s, psum, Finset.filter_eq_empty_iff.mpr]
  have hs_per : ∀ i : ℤ, s (i + n) = s i - (a : ℤ) := fun i => by
    dsimp only [s]
    have hdiv : (i + (n : ℤ)) / (n : ℤ) = i / (n : ℤ) + 1 := by rw [show i + (n : ℤ) = i + 1 * (n : ℤ) by ring, Int.add_mul_ediv_right _ _ (by omega)]
    have hmod : (i + (n : ℤ)) % (n : ℤ) = i % (n : ℤ) := Int.add_emod_right i _
    rw [hdiv, hmod]; ring
  have hs_step : ∀ i : ℤ, s (i + 1) = s i + stepZ i := fun i => by
    let q : ℤ := i / (n : ℤ)
    let r : ℕ := (i % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
      omega
    have hi_eq : i = (n : ℤ) * q + (r : ℤ) := by
      have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
      have h := Int.mul_ediv_add_emod i (n : ℤ)
      rw [show (r : ℤ) = i % (n : ℤ) from Int.toNat_of_nonneg h1]
      exact h.symm
    have hpsum_step : psum b w (r + 1) = psum b w r + lstep b (w ⟨r, hr_lt⟩) := by
      dsimp only [psum]
      have heq : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < r + 1) =
          insert ⟨r, hr_lt⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨r, hr_lt⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < r) := by
        simp
      rw [heq, Finset.sum_insert hnm]; ring
    have hstep_r : stepZ i = lstep b (w ⟨r, hr_lt⟩) := by simp [stepZ, r]
    rw [hstep_r]
    by_cases hlast : r + 1 < n
    · have hi1 : i + 1 = (n : ℤ) * q + ((r + 1 : ℕ) : ℤ) := by push_cast; omega
      have hq1 : (i + 1) / (n : ℤ) = q := by
        rw [hi1, Int.mul_add_ediv_left q _ (by omega : (n : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hr1 : ((i + 1) % (n : ℤ)).toNat = r + 1 := by
        rw [hi1, Int.add_comm ((n : ℤ) * q), Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by omega)]; omega
      dsimp only [s]; rw [hq1, hr1, hpsum_step]; ring
    · have hreq : r + 1 = n := by omega
      have hi1 : i + 1 = (n : ℤ) * (q + 1) := by
        have : (r : ℤ) + 1 = (n : ℤ) := by exact_mod_cast hreq
        linarith
      have hq1 : (i + 1) / (n : ℤ) = q + 1 := by
        rw [hi1, Int.mul_ediv_cancel_left _ (by omega : (n : ℤ) ≠ 0)]
      have hr1 : ((i + 1) % (n : ℤ)).toNat = 0 := by
        rw [hi1, Int.mul_emod_right]; simp
      have hpn : psum b w (r + 1) = -(a : ℤ) := by rw [hreq]; exact psum_full b a d w hc
      have hp0 : psum b w 0 = 0 := by simp [psum, Finset.filter_eq_empty_iff.mpr]
      have hsi : s i = -(a : ℤ) * q + psum b w r := rfl
      rw [hsi]; dsimp only [s]; rw [hq1, hr1, hp0]; linarith [hpn, hpsum_step]
  have hs_diff_ge : ∀ i k : ℤ, 0 ≤ k → s (i + k) ≥ s i - k := fun i k hk => by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep_ge (i + (m : ℤ))
      have h2 := hs_step (i + (m : ℤ))
      push_cast at ih ⊢
      rw [show i + ((m : ℤ) + 1) = (i + (m : ℤ)) + 1 by ring, h2]
      linarith
  have hs_rot_psum : ∀ (r : Fin n) (k : ℕ), k ≤ n →
      psum b (fun i : Fin n => w ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩) k =
        s ((r.val : ℤ) + (k : ℤ)) - s (r.val : ℤ) := fun r k _ => by
    induction k with
    | zero => simp [psum]
    | succ k ih =>
      by_cases hkn : k < n
      · have heq : (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k + 1) =
            insert ⟨k, hkn⟩ ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnm : (⟨k, hkn⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k) := by simp
        dsimp only [psum] at ih ⊢
        rw [heq, Finset.sum_insert hnm, ih (by omega)]
        rw [show (r.val : ℤ) + ((k + 1 : ℕ) : ℤ) = ((r.val : ℤ) + (k : ℤ)) + 1 by push_cast; ring, hs_step]
        have hst : stepZ ((r.val : ℤ) + (k : ℤ)) = lstep b (w ⟨(r.val + k) % n, Nat.mod_lt _ hn⟩) := by
          dsimp only [stepZ]
          have hidx : (((r.val : ℤ) + (k : ℤ)) % (n : ℤ)).toNat = (r.val + k) % n := by
            have hz : (r.val : ℤ) + (k : ℤ) = ((r.val + k : ℕ) : ℤ) := by push_cast; rfl
            rw [hz, ← Int.natCast_emod, Int.toNat_natCast]
          exact congrArg (lstep b) (congrArg w (Fin.ext hidx))
        rw [hst]; ring
      · omega
  -- A rotation r is valid iff p = r + n is a strict left-to-right global minimum: ∀ m < p, s p < s m
  let isRecLow : ℤ → Prop := fun p => ∀ m : ℤ, m < p → s p < s m
  have hs_shift_per : ∀ (p : ℤ) (t : ℤ), s (p + t * (n : ℤ)) = s p - t * (a : ℤ) := fun p t => by
    induction t using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show p + ((m : ℤ) + 1) * (n : ℤ) = (p + (m : ℤ) * (n : ℤ)) + (n : ℤ) by ring, hs_per, ih]; ring
    | pred m ih =>
      have h := hs_per (p + (-(m : ℤ) - 1) * (n : ℤ))
      rw [show p + (-(m : ℤ) - 1) * (n : ℤ) + (n : ℤ) = p + (-(m : ℤ)) * (n : ℤ) by ring, ih] at h
      linarith
  have hvalid_iff : ∀ r : Fin n,
      isValid b a d (fun i => w ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩) ↔
        isRecLow ((r.val : ℤ) + (n : ℤ)) := fun r => by
    have hcard_rot : (Finset.univ.filter (fun i : Fin n => w ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩ = true)).card = d := by
      refine (Finset.card_bij (fun i _ => (⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) ?_ ?_ ?_).trans hc
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i _ j _ heq
        have hv : (r.val + i.val) % n = (r.val + j.val) % n := congrArg Fin.val heq
        have h1 := Nat.modEq_iff_dvd.mp (show r.val + i.val ≡ r.val + j.val [MOD n] from hv)
        have h2 : (i.val : ℤ) = (j.val : ℤ) := by
          obtain ⟨t, ht⟩ := h1
          have hi_lt := i.isLt; have hj_lt := j.isLt
          have h3 : (j.val : ℤ) - (i.val : ℤ) = (n : ℤ) * t := by push_cast at ht; linarith
          have ht0 : t = 0 := by nlinarith
          subst ht0; linarith
        exact Fin.ext (by exact_mod_cast h2)
      · intro j hj
        refine ⟨⟨(j.val + n - r.val) % n, Nat.mod_lt _ hn⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have heq : (r.val + (j.val + n - r.val) % n) % n = j.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show r.val + (j.val + n - r.val) = j.val + n by have := r.isLt; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          simpa [heq] using hj
        · ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show r.val + (j.val + n - r.val) = j.val + n by have := r.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    constructor
    · rintro ⟨_, hv⟩ m hm
      have hpr := hs_per (r.val : ℤ)
      -- Write m = (r + k) - t * n with 0 ≤ k < n and t ≥ 0
      let diff : ℤ := (r.val : ℤ) + (n : ℤ) - 1 - m
      have hdiff_nn : 0 ≤ diff := by omega
      let t : ℤ := diff / (n : ℤ)
      let u : ℤ := diff % (n : ℤ)
      have ht_nn : 0 ≤ t := Int.ediv_nonneg hdiff_nn (by omega)
      have hu_nn : 0 ≤ u := Int.emod_nonneg diff (by omega)
      have hu_lt : u < (n : ℤ) := Int.emod_lt_of_pos diff (by omega)
      let k : ℕ := ((n : ℤ) - 1 - u).toNat
      have hk_lt : k < n := by omega
      have hm_eq : m = ((r.val : ℤ) + (k : ℤ)) + (-t) * (n : ℤ) := by
        have hdm := Int.mul_ediv_add_emod diff (n : ℤ)
        have : (k : ℤ) = (n : ℤ) - 1 - u := Int.toNat_of_nonneg (by omega)
        linarith
      rw [hm_eq, hs_shift_per]
      have hvk := hv k hk_lt
      rw [hs_rot_psum r k (by omega)] at hvk
      nlinarith
    · intro hrec
      refine ⟨hcard_rot, fun k hk => ?_⟩
      rw [hs_rot_psum r k (by omega)]
      have hlt := hrec ((r.val : ℤ) + (k : ℤ)) (by omega)
      rw [hs_per] at hlt; linarith
  -- RecLows are periodic by n with s(p+n) = s(p) - a, and s maps RecLow bijectively to ℤ!
  have hrec_per : ∀ p : ℤ, isRecLow (p + n) ↔ isRecLow p := fun p => by
    constructor
    · intro h m hm
      have := h (m + n) (by omega)
      rw [hs_per, hs_per] at this; linarith
    · intro h m hm
      have := h (m - n) (by omega)
      have hm' := hs_per (m - n)
      rw [show m - n + (n : ℤ) = m by ring] at hm'
      rw [hs_per]; linarith
  -- Every integer h is attained uniquely at a record low p (the least index where s i ≤ h)
  have huniq_rec : ∀ h : ℤ, ∃! p : ℤ, isRecLow p ∧ s p = h := fun h => by
    -- Find a lower bound i0 where s m > h for all m ≤ i0
    let M : ℤ := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => s j.val)
    let L : ℤ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => s j.val)
    have hbd_hi : ∀ i : ℤ, s i ≤ M - (i / (n : ℤ)) * (a : ℤ) := fun i => by
      let q := i / (n : ℤ)
      let r : ℕ := (i % (n : ℤ)).toNat
      have hr : r < n := by
        have := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n); omega
      have hle : s (r : ℤ) ≤ M := Finset.le_sup' (fun j : Fin n => s j.val) (Finset.mem_univ ⟨r, hr⟩)
      have hs_eq : s i = s (r : ℤ) - q * (a : ℤ) := by
        have hi : i = (r : ℤ) + q * (n : ℤ) := by
          have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
          have h := Int.mul_ediv_add_emod i (n : ℤ)
          have hr' : (r : ℤ) = i % (n : ℤ) := Int.toNat_of_nonneg h1
          linarith
        rw [hi, hs_shift_per]
      linarith
    have hbd_lo : ∀ i : ℤ, L - (i / (n : ℤ)) * (a : ℤ) ≤ s i := fun i => by
      let q := i / (n : ℤ)
      let r : ℕ := (i % (n : ℤ)).toNat
      have hr : r < n := by
        have := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n); omega
      have hle : L ≤ s (r : ℤ) := Finset.inf'_le (fun j : Fin n => s j.val) (Finset.mem_univ ⟨r, hr⟩)
      have hs_eq : s i = s (r : ℤ) - q * (a : ℤ) := by
        have hi : i = (r : ℤ) + q * (n : ℤ) := by
          have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
          have h := Int.mul_ediv_add_emod i (n : ℤ)
          have hr' : (r : ℤ) = i % (n : ℤ) := Int.toNat_of_nonneg h1
          linarith
        rw [hi, hs_shift_per]
      linarith
    let q_lo : ℤ := (L - h) / (a : ℤ) - 1
    have hall_gt : ∀ m : ℤ, m < q_lo * (n : ℤ) → h < s m := fun m hm => by
      have hqm : m / (n : ℤ) < q_lo := by
        by_contra hge; push Not at hge
        have h1 := Int.mul_ediv_add_emod m (n : ℤ)
        have h2 := Int.emod_nonneg m (by omega : (n : ℤ) ≠ 0)
        nlinarith
      have hb1 := hbd_lo m
      have hqa : (q_lo + 1) * (a : ℤ) ≤ L - h := by
        dsimp [q_lo]; nlinarith [Int.mul_ediv_add_emod (L - h) (a : ℤ), Int.emod_nonneg (L - h) (by omega : (a : ℤ) ≠ 0)]
      nlinarith
    let q_hi : ℤ := (M - h) / (a : ℤ) + 1
    have hex_le : ∃ k : ℕ, s (q_lo * (n : ℤ) + (k : ℤ)) ≤ h := by
      have hLM : L ≤ M :=
        (Finset.inf'_le (fun j : Fin n => s j.val) (Finset.mem_univ ⟨0, hn⟩)).trans
        (Finset.le_sup' (fun j : Fin n => s j.val) (Finset.mem_univ ⟨0, hn⟩))
      have hqle : q_lo ≤ q_hi := by
        dsimp only [q_lo, q_hi]
        have := Int.ediv_le_ediv (by omega : (0 : ℤ) < a) (show L - h ≤ M - h by linarith)
        omega
      have hk_val : 0 ≤ (q_hi - q_lo) * (n : ℤ) := mul_nonneg (by omega) (by omega)
      refine ⟨((q_hi - q_lo) * (n : ℤ)).toNat, ?_⟩
      have heq : q_lo * (n : ℤ) + (((q_hi - q_lo) * (n : ℤ)).toNat : ℤ) = q_hi * (n : ℤ) := by
        rw [Int.toNat_of_nonneg hk_val]; ring
      rw [heq]
      have h1 := hbd_hi (q_hi * (n : ℤ))
      have h2 : q_hi * (n : ℤ) / (n : ℤ) = q_hi := Int.mul_ediv_cancel _ (by omega)
      rw [h2] at h1
      have h3 : (M - h) < q_hi * (a : ℤ) := by
        dsimp [q_hi]
        nlinarith [Int.mul_ediv_add_emod (M - h) (a : ℤ), Int.emod_lt_of_pos (M - h) (by omega : (0 : ℤ) < a)]
      linarith
    classical
    let k0 : ℕ := Nat.find hex_le
    let p0 : ℤ := q_lo * (n : ℤ) + (k0 : ℤ)
    have hp0_le : s p0 ≤ h := Nat.find_spec hex_le
    have hlt_all : ∀ m : ℤ, m < p0 → h < s m := fun m hm => by
      by_cases h1 : m < q_lo * (n : ℤ)
      · exact hall_gt m h1
      · push Not at h1
        have hkm : (m - q_lo * (n : ℤ)).toNat < k0 := by omega
        have hns := Nat.find_min hex_le hkm
        push Not at hns
        have heq : q_lo * (n : ℤ) + ((m - q_lo * (n : ℤ)).toNat : ℤ) = m := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        rwa [heq] at hns
    have hp0_eq : s p0 = h := by
      have hprev := hlt_all (p0 - 1) (by omega)
      have hdg := hs_diff_ge (p0 - 1) 1 (by omega)
      rw [show p0 - 1 + 1 = p0 by ring] at hdg
      omega
    refine ⟨p0, ⟨fun m hm => by rw [hp0_eq]; exact hlt_all m hm, hp0_eq⟩, ?_⟩
    rintro p ⟨hpr, hps⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hlt_all p hlt; rw [hps] at h1; exact lt_irrefl h h1
    · have h1 := hpr p0 hgt; rw [hps, hp0_eq] at h1; exact lt_irrefl h h1
  -- Wait: fixed typo in uniqueness above; map valid rotations bijectively to Fin a via (s r) % a!
  have hbij : ((Finset.univ : Finset (Fin n)).filter (fun r => isRecLow ((r.val : ℤ) + (n : ℤ)))).card = a := by
    rw [show a = (Finset.univ : Finset (Fin a)).card by simp]
    refine Finset.card_bij (fun r _ => ⟨((s r.val) % (a : ℤ)).toNat, by
      have := Int.emod_nonneg (s r.val) (by omega : (a : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (s r.val) (by omega : (0 : ℤ) < a)
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r1 hr1 r2 hr2 heq
      have h1 : isRecLow r1.val := (hrec_per r1.val).mp (Finset.mem_filter.mp hr1).2
      have h2 : isRecLow r2.val := (hrec_per r2.val).mp (Finset.mem_filter.mp hr2).2
      have hmod : s r1.val % (a : ℤ) = s r2.val % (a : ℤ) := by
        have hv : ((s r1.val % (a : ℤ)).toNat : ℤ) = ((s r2.val % (a : ℤ)).toNat : ℤ) := by
          exact_mod_cast congrArg Fin.val heq
        rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
             Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at hv
      have hdm : s r1.val - s r2.val = (s r1.val / (a : ℤ) - s r2.val / (a : ℤ)) * (a : ℤ) := by
        have e1 := Int.mul_ediv_add_emod (s r1.val) (a : ℤ)
        have e2 := Int.mul_ediv_add_emod (s r2.val) (a : ℤ)
        linarith
      let t : ℤ := s r1.val / (a : ℤ) - s r2.val / (a : ℤ)
      have hshift_abs : ∀ (R : ℤ → Prop), (∀ z : ℤ, R (z + (n : ℤ)) ↔ R z) → ∀ z0 : ℤ, R z0 → ∀ u : ℤ, R (z0 + u * (n : ℤ)) := by
        intro R hRp z0 hz0 u
        induction u using Int.induction_on with
        | zero => simpa using hz0
        | succ m ih =>
          have heq : (z0 + (m : ℤ) * (n : ℤ)) + (n : ℤ) = z0 + ((m : ℤ) + 1) * (n : ℤ) := by
            rw [add_mul, one_mul, add_assoc]
          exact heq ▸ (hRp (z0 + (m : ℤ) * (n : ℤ))).mpr ih
        | pred m ih =>
          have heq : (z0 + (-(m : ℤ) - 1) * (n : ℤ)) + (n : ℤ) = z0 + (-(m : ℤ)) * (n : ℤ) := by
            rw [sub_mul, one_mul, add_assoc, sub_add_cancel]
          exact (hRp (z0 + (-(m : ℤ) - 1) * (n : ℤ))).mp (heq.symm ▸ ih)
      have h2t : isRecLow ((r2.val : ℤ) + (-t) * (n : ℤ)) := hshift_abs isRecLow hrec_per (r2.val : ℤ) h2 (-t)
      have hs2t : s ((r2.val : ℤ) + (-t) * (n : ℤ)) = s r1.val := by
        have hsp := hs_shift_per (r2.val : ℤ) (-t)
        rw [neg_mul, neg_mul, sub_neg_eq_add] at hsp
        rw [neg_mul, hsp]
        have hta : t * (a : ℤ) = s r1.val - s r2.val := hdm.symm
        linarith only [hta]
      obtain ⟨p0, _, huniq⟩ := huniq_rec (s r1.val)
      have heq1 : (r1.val : ℤ) = p0 := huniq (r1.val : ℤ) ⟨h1, rfl⟩
      have heq2 : (r2.val : ℤ) + (-t) * (n : ℤ) = p0 := huniq ((r2.val : ℤ) + (-t) * (n : ℤ)) ⟨h2t, hs2t⟩
      have heq_z : (r1.val : ℤ) = (r2.val : ℤ) + (-t) * (n : ℤ) := heq1.trans heq2.symm
      have ht0 : t = 0 := by
        have h1lt : (r1.val : ℤ) < n := by exact_mod_cast r1.isLt
        have h2lt : (r2.val : ℤ) < n := by exact_mod_cast r2.isLt
        have h1nn : (0 : ℤ) ≤ r1.val := Nat.cast_nonneg _
        have h2nn : (0 : ℤ) ≤ r2.val := Nat.cast_nonneg _
        by_contra ht
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · have hge : (n : ℤ) ≤ (-t) * (n : ℤ) := le_mul_of_one_le_left (by omega) (by omega)
          omega
        · have hle : t * (n : ℤ) ≥ (n : ℤ) := le_mul_of_one_le_left (by omega) (by omega)
          rw [neg_mul] at heq_z; omega
      rw [ht0] at heq_z; simp at heq_z; exact Fin.ext (by exact_mod_cast heq_z)
    · intro c _
      obtain ⟨p, ⟨hp_rec, hp_val⟩, _⟩ := huniq_rec (c.val : ℤ)
      let t : ℤ := p / (n : ℤ)
      let r : Fin n := ⟨(p % (n : ℤ)).toNat, by
        have := Int.emod_nonneg p (by omega : (n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < n); omega⟩
      have hp_eq : p = (r.val : ℤ) + t * (n : ℤ) := by
        have h1 := Int.emod_nonneg p (by omega : (n : ℤ) ≠ 0)
        have h := Int.mul_ediv_add_emod p (n : ℤ)
        have hr' : (r.val : ℤ) = p % (n : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hr_rec : isRecLow r.val := by
        rw [hp_eq] at hp_rec
        have hgen : ∀ (t' : ℤ) (x : ℤ), isRecLow (x + t' * (n : ℤ)) → isRecLow x := fun t' => by
          induction t' using Int.induction_on with
          | zero => intro x hx; simpa using hx
          | succ m ih =>
            intro x hx
            exact ih x ((hrec_per _).mp (by rwa [show x + (m : ℤ) * (n : ℤ) + (n : ℤ) = x + ((m : ℤ) + 1) * (n : ℤ) by ring]))
          | pred m ih =>
            intro x hx
            have h1 := (hrec_per _).mpr hx
            rw [show x + (-(m : ℤ) - 1) * (n : ℤ) + (n : ℤ) = x + (-(m : ℤ)) * (n : ℤ) by ring] at h1
            exact ih x h1
        exact hgen t r.val hp_rec

      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrec_per r.val).mpr hr_rec⟩, ?_⟩
      ext; dsimp
      have hsr : s r.val = (c.val : ℤ) + t * (a : ℤ) := by
        have hsh := hs_shift_per r.val t
        rw [← hp_eq, hp_val] at hsh; linarith
      rw [hsr, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast c.isLt)]
      simp
  refine Eq.trans ?_ hbij
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hvalid_iff r

open Classical in
/-- Counting valid words: `#{w | isValid b a d w} = raney b a d` (for `b ≥ 1`, `a ≥ 1`). -/
private lemma card_isValid_eq_raney (b a d : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a) :
    ((Finset.univ.filter (fun w : Fin (a + b * d) → Bool => isValid b a d w)).card : ℚ) =
      raney b a d := by
  classical
  let n := a + b * d
  have hn : 0 < n := by omega
  let W := Finset.univ.filter (fun w : Fin n → Bool => (Finset.univ.filter (fun i => w i = true)).card = d)
  let V := Finset.univ.filter (fun w : Fin n → Bool => isValid b a d w)
  have hW_card : W.card = Nat.choose n d := by
    trans (Finset.powersetCard d (Finset.univ : Finset (Fin n))).card
    swap
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w1 _ w2 _ heq
      ext i
      have hi : (w1 i = true) ↔ (w2 i = true) := by
        simpa [Finset.ext_iff] using congrArg (i ∈ ·) heq
      cases h1 : w1 i <;> cases h2 : w2 i <;> simp_all
    · intro S hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        simpa using (Finset.mem_powersetCard.mp hS).2
      · ext i; simp
  -- Double count {(w, r) ∈ W × univ | isValid (rot w r)}
  let rot : (Fin n → Bool) → Fin n → (Fin n → Bool) :=
    fun w r i => w ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩
  let P := (W ×ˢ (Finset.univ : Finset (Fin n))).filter (fun p => isValid b a d (rot p.1 p.2))
  have hsum_w : P.card = a * W.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := W) (g := Prod.fst)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    trans (∑ w ∈ W, a)
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.card_eq_sum_ones]
      have hw_c : (Finset.univ.filter (fun i => w i = true)).card = d := (Finset.mem_filter.mp hw).2
      have hbij : (P.filter (fun p => p.1 = w)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun r => isValid b a d (rot w r))).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hp ⊢
          rcases hp with ⟨⟨_, hval⟩, hpw⟩; rwa [hpw] at hval
        · intro p1 hp1 p2 hp2 heq
          have e1 := (Finset.mem_filter.mp hp1).2
          have e2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext (e1.trans e2.symm) heq
        · intro r hr
          refine ⟨(w, r), ?_, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hr ⊢
          exact ⟨hw, hr.2⟩
      rw [hbij]; exact card_valid_rotations b a d hb ha w hw_c
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_r : P.card = n * V.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n))) (g := Prod.snd)
      (fun _ _ => Finset.mem_univ _)]
    trans (∑ r ∈ (Finset.univ : Finset (Fin n)), V.card)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => rot p.1 r) ?_ ?_ ?_
      · intro p hp
        simp only [P, V, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨_, hval⟩, hpr⟩; rwa [hpr] at hval
      · intro p1 hp1 p2 hp2 heq
        have r1 := (Finset.mem_filter.mp hp1).2
        have r2 := (Finset.mem_filter.mp hp2).2
        refine Prod.ext ?_ (r1.trans r2.symm)
        ext i
        have h := congrFun heq ⟨(i.val + n - r.val) % n, Nat.mod_lt _ hn⟩
        have hidx : (r.val + (i.val + n - r.val) % n) % n = i.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show r.val + (i.val + n - r.val) = i.val + n by have := r.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        simpa [rot, hidx] using h
      · intro v hv
        let w : Fin n → Bool := fun i => v ⟨(i.val + n - r.val) % n, Nat.mod_lt _ hn⟩
        have hrot_w : rot w r = v := by
          ext i; dsimp only [rot, w]; congr 1; ext; dsimp
          have h2 : (r.val + i.val) % n + n - r.val = (r.val + i.val) % n + (n - r.val) := by
            have := r.isLt; omega
          rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show r.val + i.val + (n - r.val) = i.val + n by have := r.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hw_W : w ∈ W := by
          simp only [W, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [← hv.1]
          refine Finset.card_bij (fun i _ => (⟨(i.val + n - r.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
          · intro i _ j _ heq
            have h1 := congrArg Fin.val heq
            have h1' : (i.val + n - r.val) % n = (j.val + n - r.val) % n := h1
            have e1 : (r.val + (i.val + n - r.val) % n) % n = (r.val + (j.val + n - r.val) % n) % n := by rw [h1']
            have simp_idx : ∀ x : Fin n, (r.val + (x.val + n - r.val) % n) % n = x.val := fun x => by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show r.val + (x.val + n - r.val) = x.val + n by have := r.isLt; omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
            rw [simp_idx i, simp_idx j] at e1; exact Fin.ext e1
          · intro j hj
            refine ⟨⟨(r.val + j.val) % n, Nat.mod_lt _ hn⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have : (((r.val + j.val) % n) + n - r.val) % n = j.val := by
                have h2 : (r.val + j.val) % n + n - r.val = (r.val + j.val) % n + (n - r.val) := by
                  have := r.isLt; omega
                rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show r.val + j.val + (n - r.val) = j.val + n by have := r.isLt; omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              simpa [w, this] using hj
            · ext; dsimp
              have h2 : (r.val + j.val) % n + n - r.val = (r.val + j.val) % n + (n - r.val) := by
                have := r.isLt; omega
              rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show r.val + j.val + (n - r.val) = j.val + n by have := r.isLt; omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        refine ⟨(w, r), ?_, hrot_w⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨hw_W, hrot_w ▸ (Finset.mem_filter.mp hv).2⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul : n * V.card = a * Nat.choose n d := by rw [← hsum_r, hsum_w, hW_card]
  have hmulQ : (n : ℚ) * (V.card : ℚ) = (a : ℚ) * ((Nat.choose n d : ℕ) : ℚ) := by
    exact_mod_cast hmul
  cases d with
  | zero =>
    have hn_eq : n = a := by dsimp [n]
    have hnQ : (n : ℚ) = (a : ℚ) := by exact_mod_cast hn_eq
    rw [hnQ, Nat.choose_zero_right, Nat.cast_one, mul_one] at hmulQ
    have ha0 : (a : ℚ) ≠ 0 := by positivity
    simp only [raney, ↓reduceIte]
    exact mul_left_cancel₀ ha0 (by linarith)
  | succ d =>
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    simp only [raney, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show a ≠ 0 by omega]
    change (V.card : ℚ) = (a : ℚ) / (n : ℚ) * ((Nat.choose n (d + 1) : ℕ) : ℚ)
    field_simp [hn0]; linarith

open Classical in
/-- Raney convolution identity: `∑_{i=0}^d raney b a1 i * raney b a2 (d - i) = raney b (a1 + a2) d`. -/
private lemma raney_conv (b a1 a2 d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), raney b a1 i * raney b a2 (d - i) = raney b (a1 + a2) d := by
  by_cases hb : b = 0
  · subst hb
    simp_rw [raney_b_zero]
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (Nat.choose a1 x : ℚ) * (Nat.choose a2 y : ℚ))]
    exact_mod_cast (Nat.add_choose_eq a1 a2 d).symm
  have hb1 : 1 ≤ b := by omega
  by_cases ha1 : a1 = 0
  · subst ha1
    simp only [raney_zero_left, zero_add]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  by_cases ha2 : a2 = 0
  · subst ha2
    simp only [raney_zero_left, add_zero]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have : d - i ≠ 0 := by simp only [Finset.mem_range] at hi; omega
      simp [this]
    · simp
  have ha1' : 1 ≤ a1 := by omega
  have ha2' : 1 ≤ a2 := by omega
  have ha12' : 1 ≤ a1 + a2 := by omega
  rw [← card_isValid_eq_raney b (a1 + a2) d hb1 ha12']
  trans (∑ i ∈ Finset.range (d + 1),
      ((Finset.univ.filter (fun w : Fin (a1 + b * i) → Bool => isValid b a1 i w)).card *
       (Finset.univ.filter (fun w : Fin (a2 + b * (d - i)) → Bool => isValid b a2 (d - i) w)).card : ℚ))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_isValid_eq_raney b a1 i hb1 ha1', ← card_isValid_eq_raney b a2 (d - i) hb1 ha2']
  norm_cast
  -- Bijection between Valid(a1+a2, b, d) and Σ_{i ≤ d} Valid(a1, b, i) × Valid(a2, b, d - i):
  -- split at the unique first index k where psum w k = -a1!
  let V := Finset.univ.filter (fun w : Fin ((a1 + a2) + b * d) → Bool => isValid b (a1 + a2) d w)
  let S := (Finset.range (d + 1)).sigma fun i =>
    Finset.univ.filter (fun w : Fin (a1 + b * i) → Bool => isValid b a1 i w) ×ˢ
    Finset.univ.filter (fun w : Fin (a2 + b * (d - i)) → Bool => isValid b a2 (d - i) w)
  have hScard : S.card = ∑ i ∈ Finset.range (d + 1),
      (Finset.univ.filter (fun w : Fin (a1 + b * i) → Bool => isValid b a1 i w)).card *
      (Finset.univ.filter (fun w : Fin (a2 + b * (d - i)) → Bool => isValid b a2 (d - i) w)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.card_product _ _
  rw [← hScard]
  refine (Finset.card_bij (s := S) (t := V)
    (fun p hp =>
      fun j : Fin ((a1 + a2) + b * d) =>
        if h : j.val < a1 + b * p.1 then p.2.1 ⟨j.val, h⟩
        else p.2.2 ⟨j.val - (a1 + b * p.1), by
          have hi : p.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
          have hbd : b * p.1 + b * (d - p.1) = b * d := by rw [← mul_add, Nat.add_sub_cancel' hi]
          have hj := j.isLt; omega⟩) ?_ ?_ ?_)
  · -- Maps into V
    intro ⟨i, w1, w2⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hi_lt, ⟨hc1, hv1⟩, ⟨hc2, hv2⟩⟩
    have hi : i ≤ d := Nat.lt_succ_iff.mp hi_lt
    have hbd : b * i + b * (d - i) = b * d := by rw [← mul_add, Nat.add_sub_cancel' hi]
    let w : Fin ((a1 + a2) + b * d) → Bool := fun j =>
      if h : j.val < a1 + b * i then w1 ⟨j.val, h⟩
      else w2 ⟨j.val - (a1 + b * i), by have := j.isLt; omega⟩

    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · -- Card of trues is i + (d - i) = d
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true))
        (p := fun j => j.val < a1 + b * i)
      rw [← hpart]
      have c1 : ((Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true)).filter (fun j => j.val < a1 + b * i)).card = i := by
        refine (Finset.card_bij (t := Finset.univ.filter (fun j : Fin (a1 + b * i) => w1 j = true))
          (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (a1 + b * i))) ?_ ?_ ?_).trans hc1
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [w, hj.2] using hj.1
        · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j hj
          refine ⟨⟨j.val, by have := j.isLt; omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨by simpa [w, j.isLt] using hj, j.isLt⟩
      have c2 : ((Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true)).filter (fun j => ¬ j.val < a1 + b * i)).card = d - i := by
        refine (Finset.card_bij (t := Finset.univ.filter (fun j : Fin (a2 + b * (d - i)) => w2 j = true))
          (fun j hj => (⟨j.val - (a1 + b * i), by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩ : Fin (a2 + b * (d - i)))) ?_ ?_ ?_).trans hc2
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [w, hj.2] using hj.1
        · intro j1 hj1 j2 hj2 h
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro j hj
          refine ⟨⟨a1 + b * i + j.val, by have := j.isLt; omega⟩, ?_, by ext; dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          refine ⟨?_, by omega⟩
          dsimp only [w]; rw [dif_neg (by omega)]
          simpa [show a1 + b * i + j.val - (a1 + b * i) = j.val by omega] using hj
      rw [c1, c2]; omega
    · -- Prefix sums stay > -(a1 + a2)
      intro k hk
      by_cases hkl : k < a1 + b * i
      · have h1 := hv1 k hkl
        have hpeq : psum b w k = psum b w1 k := by
          dsimp only [psum]
          refine Finset.sum_bij (fun j hj => (⟨j.val, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hkl.le⟩ : Fin (a1 + b * i)))
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j hj => ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
            (fun j hj => by have := (Finset.mem_filter.mp hj).2; simp [w, show j.val < a1 + b * i by omega])
        rw [hpeq]; omega
      · push Not at hkl
        let k2 := k - (a1 + b * i)
        have hk2_lt : k2 < a2 + b * (d - i) := by omega
        have hsplit_ps : psum b w k = psum b w1 (a1 + b * i) + psum b w2 k2 := by
          dsimp only [psum]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k))
            (p := fun j => j.val < a1 + b * i)]
          congr 1
          · refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (a1 + b * i)))
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
              (fun j hj => ⟨⟨j.val, by have := j.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩, j.isLt⟩, rfl⟩)
              (fun j hj => by simp [w, (Finset.mem_filter.mp hj).2])
          · refine Finset.sum_bij (fun j hj => (⟨j.val - (a1 + b * i), by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                have h2 := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (a2 + b * (d - i))))
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                have h2 := (Finset.mem_filter.mp hj).2; dsimp [k2]; omega⟩)
              (fun j1 hj1 j2 hj2 h => by
                have h1 := (Finset.mem_filter.mp hj1).2
                have h2 := (Finset.mem_filter.mp hj2).2
                have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun j hj => ⟨⟨a1 + b * i + j.val, by have := j.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hjm := (Finset.mem_filter.mp hj).2; dsimp [k2] at hjm; dsimp; omega⟩, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
              (fun j hj => by simp [w, (Finset.mem_filter.mp hj).2])
        rw [hsplit_ps, psum_full b a1 i w1 hc1]
        have h2 := hv2 k2 hk2_lt
        omega
  · -- Injective
    intro ⟨i1, w1, u1⟩ hp1 ⟨i2, w2, u2⟩ hp2 heq
    have hfirst_eq : i1 = i2 := by
      by_contra hne
      wlog hlt : i1 < i2 generalizing i1 w1 u1 i2 w2 u2
      · exact this i2 w2 u2 hp2 i1 w1 u1 hp1 heq.symm (Ne.symm hne) (by omega)
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp1 hp2
      have hi2 : i2 ≤ d := Nat.lt_succ_iff.mp hp2.1
      have hlen_lt : a1 + b * i1 < a1 + b * i2 := by nlinarith
      have hbd2 : b * i2 + b * (d - i2) = b * d := by rw [← mul_add, Nat.add_sub_cancel' hi2]
      have hps : psum b w1 (a1 + b * i1) = psum b w2 (a1 + b * i1) := by
        dsimp only [psum]
        refine Finset.sum_bij (fun j hj => (⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 hlen_lt⟩ : Fin (a1 + b * i2)))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
          (fun j hj => by
            have hjlt := (Finset.mem_filter.mp hj).2
            have hfun := congrFun heq ⟨j.val, by omega⟩
            dsimp at hfun
            rw [dif_pos hjlt, dif_pos (lt_trans hjlt hlen_lt)] at hfun
            simp [hfun])
      rw [psum_full b a1 i1 w1 hp1.2.1.1] at hps
      have hv := hp2.2.1.2 (a1 + b * i1) hlen_lt
      omega
    subst hfirst_eq
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp1 hp2
    have hi1 : i1 ≤ d := Nat.lt_succ_iff.mp hp1.1
    have hbd1 : b * i1 + b * (d - i1) = b * d := by rw [← mul_add, Nat.add_sub_cancel' hi1]
    have hw1 : w1 = w2 := by
      ext j
      have hfun := congrFun heq ⟨j.val, by have := j.isLt; omega⟩
      dsimp at hfun; rw [dif_pos j.isLt, dif_pos j.isLt] at hfun; exact hfun
    have hu1 : u1 = u2 := by
      ext j
      have hfun := congrFun heq ⟨a1 + b * i1 + j.val, by have := j.isLt; omega⟩
      dsimp at hfun
      rw [dif_neg (by omega), dif_neg (by omega)] at hfun
      simpa [show a1 + b * i1 + j.val - (a1 + b * i1) = j.val by omega] using hfun
    subst hw1; subst hu1; rfl
  · -- Surjective: find the first index k where psum b w k = -a1!
    intro w hw
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hcw, hvw⟩
    have hex : ∃ k : ℕ, k ≤ (a1 + a2) + b * d ∧ psum b w k ≤ -(a1 : ℤ) :=
      ⟨(a1 + a2) + b * d, le_rfl, by rw [psum_full b (a1 + a2) d w hcw]; omega⟩
    classical
    let k0 := Nat.find hex
    have hk0_spec := Nat.find_spec hex
    have hps_step : ∀ (k : ℕ) (hk : k < (a1 + a2) + b * d),
        psum b w (k + 1) = psum b w k + lstep b (w ⟨k, hk⟩) := fun k hk => by
      dsimp only [psum]
      have heq : (Finset.univ : Finset (Fin ((a1 + a2) + b * d))).filter (fun j => j.val < k + 1) =
          insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin ((a1 + a2) + b * d))).filter (fun j => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [heq, Finset.sum_insert (by simp)]; ring
    have hk0_pos : 0 < k0 := by
      by_contra h0; push Not at h0
      have hkeq : k0 = 0 := by omega
      have hspec : psum b w k0 ≤ -(a1 : ℤ) := hk0_spec.2
      rw [hkeq] at hspec
      simp only [psum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty] at hspec
      omega
    have hk0_eq : psum b w k0 = -(a1 : ℤ) := by
      have hprev := Nat.find_min hex (show k0 - 1 < k0 by omega)
      push Not at hprev
      have hpg : -(a1 : ℤ) < psum b w (k0 - 1) := hprev (by omega)
      have hst := hps_step (k0 - 1) (by omega)
      rw [show k0 - 1 + 1 = k0 by omega] at hst
      have hl : -1 ≤ lstep b (w ⟨k0 - 1, by omega⟩) := by dsimp [lstep]; split_ifs <;> omega
      have hle_k0 : psum b w k0 ≤ -(a1 : ℤ) := hk0_spec.2
      omega
    -- Count trues in [0, k0) to get i
    let i : ℕ := ((Finset.univ : Finset (Fin ((a1 + a2) + b * d))).filter (fun j => j.val < k0 ∧ w j = true)).card
    have hi_le : i ≤ d := by
      rw [← hcw]
      exact Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
    have hbd : b * i + b * (d - i) = b * d := by rw [← mul_add, Nat.add_sub_cancel' hi_le]
    have hk0_len : k0 = a1 + b * i := by
      have hsum_eq : psum b w k0 = (i : ℤ) * ((b : ℤ) - 1) + ((k0 - i : ℕ) : ℤ) * (-1) := by
        dsimp only [psum]
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0))
          (p := fun j => w j = true)]
        congr 1
        · trans (∑ _j ∈ Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0 ∧ w j = true), ((b : ℤ) - 1))
          · refine Finset.sum_congr (by ext j; simp [Finset.mem_filter]) fun j hj => by
              simp [lstep, (Finset.mem_filter.mp hj).2.2]
          · rw [Finset.sum_const, nsmul_eq_mul]
        · have hcard_all : (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).card = k0 := by
            have hk0_le := hk0_spec.1
            refine (Finset.card_bij (t := Finset.range k0) (fun (j : Fin ((a1 + a2) + b * d)) _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans (Finset.card_range k0)
          have hcard_not : ((Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).filter (fun j => ¬ w j = true)).card = k0 - i := by
            have h := Finset.card_filter_add_card_filter_not
              (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0))
              (p := fun j => w j = true)
            rw [hcard_all] at h
            have hfilt_eq : (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).filter (fun j => w j = true) =
                Finset.univ.filter (fun j => j.val < k0 ∧ w j = true) := by ext j; simp [Finset.mem_filter]
            rw [hfilt_eq] at h; dsimp [i]; omega
          trans (∑ _j ∈ (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).filter (fun j => ¬ w j = true), (-1 : ℤ))
          · refine Finset.sum_congr rfl fun j hj => by
              have hf : w j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
              simp [lstep, hf]
          · rw [Finset.sum_const, hcard_not, nsmul_eq_mul]
      have hik : i ≤ k0 := by
        have h1 : i ≤ (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).card :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
        have h2 : (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0)).card = k0 := by
          have hk0_le := hk0_spec.1
          refine (Finset.card_bij (t := Finset.range k0) (fun (j : Fin ((a1 + a2) + b * d)) _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans (Finset.card_range k0)
        omega
      rw [hk0_eq, Nat.cast_sub hik] at hsum_eq
      have : (k0 : ℤ) = (a1 : ℤ) + (b : ℤ) * (i : ℤ) := by linarith
      exact_mod_cast this
    have hk0_le := hk0_spec.1
    let w1 : Fin (a1 + b * i) → Bool := fun j => w ⟨j.val, by omega⟩
    let w2 : Fin (a2 + b * (d - i)) → Bool := fun j => w ⟨a1 + b * i + j.val, by have := j.isLt; omega⟩
    have hps_w1 : ∀ k : ℕ, k ≤ a1 + b * i → psum b w1 k = psum b w k := fun k hk => by
      dsimp only [psum]
      refine Finset.sum_bij (fun j hj => (⟨j.val, by omega⟩ : Fin ((a1 + a2) + b * d)))
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.val, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hps_w2 : ∀ k : ℕ, k ≤ a2 + b * (d - i) → psum b w2 k = psum b w (a1 + b * i + k) - psum b w (a1 + b * i) := fun k hk => by
      dsimp only [psum]
      have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < a1 + b * i + k))
        (p := fun j => j.val < a1 + b * i) (f := fun j => lstep b (w j))
      have hlo : ∑ j ∈ (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < a1 + b * i + k)).filter (fun j => j.val < a1 + b * i), lstep b (w j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < a1 + b * i), lstep b (w j) := by
        refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) (fun _ _ => rfl)
      rw [hlo] at hsp
      have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin (a2 + b * (d - i)) => j.val < k), lstep b (w2 j) =
          ∑ j ∈ (Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < a1 + b * i + k)).filter (fun j => ¬ j.val < a1 + b * i), lstep b (w j) := by
        refine Finset.sum_bij (fun j _ => (⟨a1 + b * i + j.val, by have := j.isLt; omega⟩ : Fin ((a1 + a2) + b * d)))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩, by dsimp; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun j hj => ⟨⟨j.val - (a1 + b * i), by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have h2 := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
              have h2 := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
            by ext; dsimp; have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ => rfl)
      rw [hhi]; linarith
    refine ⟨⟨i, w1, w2⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · -- w1 has i trues
        have hk0_eq' : k0 = a1 + b * i := hk0_len
        refine Finset.card_bij (t := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => j.val < k0 ∧ w j = true))
          (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin ((a1 + a2) + b * d)))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j hj => ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2.1; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
      · -- w1 valid
        intro k hk
        rw [hps_w1 k hk.le]
        have hns := Nat.find_min hex (show k < k0 by omega)
        push Not at hns; exact hns (by omega)
      · -- w2 has d - i trues
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true))
          (p := fun j => j.val < k0)
        have hc_lo : ((Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true)).filter (fun j => j.val < k0)).card = i := by
          dsimp only [i]; congr 1; ext j; simp [Finset.mem_filter, and_comm]
        rw [hcw, hc_lo] at hpart
        have hc_hi : (Finset.univ.filter (fun j : Fin (a2 + b * (d - i)) => w2 j = true)).card =
            ((Finset.univ.filter (fun j : Fin ((a1 + a2) + b * d) => w j = true)).filter (fun j => ¬ j.val < k0)).card := by
          refine Finset.card_bij (fun j _ => (⟨a1 + b * i + j.val, by have := j.isLt; omega⟩ : Fin ((a1 + a2) + b * d)))
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by dsimp; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.val - (a1 + b * i), by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
                have h2 := (Finset.mem_filter.mp hj).2
                simpa [w2, show a1 + b * i + (j.val - (a1 + b * i)) = j.val by omega] using h1⟩,
              by ext; dsimp; have := (Finset.mem_filter.mp hj).2; omega⟩)
        omega
      · -- w2 valid
        intro k hk
        rw [hps_w2 k hk.le, ← hk0_len, hk0_eq]
        have hv := hvw (k0 + k) (by omega)
        omega
    · ext j; dsimp only [w1, w2]
      by_cases h : j.val < a1 + b * i
      · rw [dif_pos h]
      · rw [dif_neg h]; congr 1; ext; dsimp; omega

/-- Derivative convolution identity for Raney numbers:
`∑_{t=0}^D t * raney b a1 t * raney b a2 (D - t) = (a1 / (a1 + a2)) * D * raney b (a1 + a2) D`. -/
private lemma raney_weighted_conv (b a1 a2 D : ℕ) (hpos : 0 < a1 + a2) :
    ∑ t ∈ Finset.range (D + 1), (t : ℚ) * raney b a1 t * raney b a2 (D - t) =
      ((a1 : ℚ) / ((a1 + a2 : ℕ) : ℚ)) * (D : ℚ) * raney b (a1 + a2) D := by
  -- Use PowerSeries F := mk (raney b 1), so mk (raney b a) = F^a and derivative gives the identity!
  let F : ℕ → PowerSeries ℚ := fun a => PowerSeries.mk (raney b a)
  have hF_mul : ∀ x y : ℕ, F x * F y = F (x + y) := fun x y => by
    ext d
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (F x) * PowerSeries.coeff j (F y))]
    simp only [F, PowerSeries.coeff_mk]
    exact raney_conv b x y d
  have hF_zero : F 0 = 1 := by ext d; simp [F, raney_zero_left, PowerSeries.coeff_one]
  have hF_pow : ∀ a : ℕ, F a = (F 1) ^ a := fun a => by
    induction a with
    | zero => simp [hF_zero]
    | succ a ih => rw [pow_succ, ← ih, hF_mul]
  have hderiv_pow : ∀ (a : ℕ), PowerSeries.derivative ℚ (F a) = (a : ℚ) • (F (a - 1) * PowerSeries.derivative ℚ (F 1)) := fun a => by
    cases a with
    | zero => simp [hF_zero]
    | succ a =>
      rw [hF_pow (a + 1), Nat.add_sub_cancel, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, ← hF_pow a, nsmul_eq_mul, Nat.cast_smul_eq_nsmul, smul_eq_mul]
  have hkey : ((a1 + a2 : ℕ) : ℚ) • (PowerSeries.derivative ℚ (F a1) * F a2) =
      (a1 : ℚ) • PowerSeries.derivative ℚ (F (a1 + a2)) := by
    cases a1 with
    | zero => simp [hF_zero]
    | succ a1 =>
      rw [hderiv_pow (a1 + 1), hderiv_pow (a1 + 1 + a2), Nat.add_sub_cancel,
          show a1 + 1 + a2 - 1 = a1 + a2 by omega, smul_mul_assoc,
          mul_right_comm (F a1) (PowerSeries.derivative ℚ (F 1)) (F a2), hF_mul,
          smul_smul, smul_smul, mul_comm]
  have hcoeff : ∀ (P : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (PowerSeries.derivative ℚ P) = ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) P := fun P m => by
    simp [PowerSeries.coeff_derivative, mul_comm]
  cases D with
  | zero => simp
  | succ D =>
    have hc := congrArg (PowerSeries.coeff D) hkey
    simp only [map_smul, PowerSeries.coeff_mul, hcoeff, F, PowerSeries.coeff_mk, smul_eq_mul] at hc
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((i + 1 : ℕ) : ℚ) * raney b a1 (i + 1) * raney b a2 j)] at hc
    have hsum_eq : ∑ i ∈ Finset.range (D + 1),
        ((i + 1 : ℕ) : ℚ) * raney b a1 (i + 1) * raney b a2 (D - i) =
        ∑ t ∈ Finset.range (D + 2), (t : ℚ) * raney b a1 t * raney b a2 (D + 1 - t) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.cast_zero, zero_mul, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [show D + 1 - (i + 1) = D - i by omega]
    rw [hsum_eq] at hc
    have hposQ : ((a1 + a2 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hposQ]; linarith

/-- Key combinatorial kernel: `c(n, r, s) = ((s + 1) / (r + 1)) * C(n, r) * raney b (n - r) (r - s)`. -/
private def ccoef (b n r s : ℕ) : ℚ :=
  if s ≤ r ∧ r ≤ n then
    (((s + 1 : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ)) * ((Nat.choose n r : ℕ) : ℚ) * raney b (n - r) (r - s)
  else 0

/-- Exact recurrence for `ccoef`. -/
private lemma ccoef_step (b n r s : ℕ) (hs : s ≤ r) (hr : r ≤ n + 1) :
    ccoef b (n + 1) r s =
      (if 1 ≤ r ∧ 1 ≤ s then ccoef b n (r - 1) (s - 1) else 0) +
      ∑ j ∈ Finset.Icc s r, raney b 1 (j - s) * ccoef b n r j := by
  by_cases hrn : r = n + 1
  · subst hrn
    have hsum0 : ∑ j ∈ Finset.Icc s (n + 1), raney b 1 (j - s) * ccoef b n (n + 1) j = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [ccoef]
    rw [hsum0, add_zero]
    cases s with
    | zero =>
      simp [ccoef, raney_zero_left]
    | succ s =>
      have hs' : s ≤ n := by omega
      simp [ccoef, hs', raney_zero_left]
      by_cases heq : s = n
      · subst heq
        simp only [Nat.sub_self, ↓reduceIte]
        rw [div_self (by positivity : ((s : ℚ) + 1 + 1) ≠ 0), div_self (by positivity : ((s : ℚ) + 1) ≠ 0)]
      · have hne2 : n - s ≠ 0 := by omega
        simp [hne2]
  have hr_le : r ≤ n := by omega
  let D := r - s
  have hsum_rw : ∑ j ∈ Finset.Icc s r, raney b 1 (j - s) * ccoef b n r j =
      ((Nat.choose n r : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) *
        ∑ t ∈ Finset.range (D + 1),
          (((r + 1 : ℕ) : ℚ) - (t : ℚ)) * raney b (n - r) t * raney b 1 (D - t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j1 hj1 j2 hj2 h
      simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      exact ⟨r - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hjr : j ≤ r := hj.2
      simp only [ccoef, hjr, hr_le, and_self, ↓reduceIte]
      have h1 : D - (r - j) = j - s := by omega
      have h2 : ((r + 1 : ℕ) : ℚ) - ((r - j : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub hjr]; push_cast; ring
      rw [h1, h2]; ring
  rw [hsum_rw]
  have hconv := raney_conv b (n - r) 1 D
  have hsum1 : ∑ t ∈ Finset.range (D + 1),
      (((r + 1 : ℕ) : ℚ) - (t : ℚ)) * raney b (n - r) t * raney b 1 (D - t) =
      ((r + 1 : ℕ) : ℚ) * raney b (n - r + 1) D -
        ((n - r : ℕ) : ℚ) / ((n - r + 1 : ℕ) : ℚ) * (D : ℚ) * raney b (n - r + 1) D := by
    have hsp : ∑ t ∈ Finset.range (D + 1),
        (((r + 1 : ℕ) : ℚ) - (t : ℚ)) * raney b (n - r) t * raney b 1 (D - t) =
        ((r + 1 : ℕ) : ℚ) * ∑ t ∈ Finset.range (D + 1), raney b (n - r) t * raney b 1 (D - t) -
        ∑ t ∈ Finset.range (D + 1), (t : ℚ) * raney b (n - r) t * raney b 1 (D - t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsp, hconv, raney_weighted_conv b (n - r) 1 D (by omega)]
  rw [hsum1]
  have hch : ((n + 1 : ℕ) : ℚ) * ((Nat.choose n r : ℕ) : ℚ) =
      ((n - r + 1 : ℕ) : ℚ) * ((Nat.choose (n + 1) r : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq n (r) -- wait: (n+1) * C(n, r) = (n+1-r) * C(n+1, r)
    have hnat : (n + 1) * Nat.choose n r = (n - r + 1) * Nat.choose (n + 1) r := by
      have hm := Nat.choose_mul_succ_eq n r
      have h1 : n + 1 - r = n - r + 1 := by omega
      have h2 := Nat.choose_succ_right_eq n r
      have h3 : (n + 1) * Nat.choose n r = (r + 1) * Nat.choose (n + 1) (r + 1) := by
        have := Nat.add_one_mul_choose_eq n r; linarith
      have h4 : (r + 1) * Nat.choose (n + 1) (r + 1) = (n + 1 - r) * Nat.choose (n + 1) r := by
        have := Nat.choose_succ_right_eq (n + 1) r; linarith
      nlinarith
    exact_mod_cast hnat
  have hterm1 : (if 1 ≤ r ∧ 1 ≤ s then ccoef b n (r - 1) (s - 1) else 0) =
      ((s : ℚ) / ((n - r + 1 : ℕ) : ℚ)) * ((Nat.choose n r : ℕ) : ℚ) * raney b (n - r + 1) D := by
    by_cases h1 : 1 ≤ r ∧ 1 ≤ s
    · rw [if_pos h1]
      simp only [ccoef, show s - 1 ≤ r - 1 by omega, show r - 1 ≤ n by omega, and_self, ↓reduceIte]
      rw [show r - 1 + 1 = r by omega, show s - 1 + 1 = s by omega,
          show n - (r - 1) = n - r + 1 by omega, show r - 1 - (s - 1) = D by omega]
      have hcr : (r : ℚ) * ((Nat.choose n r : ℕ) : ℚ) =
          ((n - r + 1 : ℕ) : ℚ) * ((Nat.choose n (r - 1) : ℕ) : ℚ) := by
        have hnat := Nat.choose_succ_right_eq n (r - 1)
        rw [show r - 1 + 1 = r by omega, show n - (r - 1) = n - r + 1 by omega] at hnat
        have hnat' : r * Nat.choose n r = (n - r + 1) * Nat.choose n (r - 1) := by linarith
        exact_mod_cast hnat'
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn0 : ((n - r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hr0, hn0]
      push_cast at hcr ⊢
      linear_combination (s : ℚ) * raney b (n - r + 1) D * hcr.symm
    · rw [if_neg h1]
      have hs0 : s = 0 := by omega
      subst hs0; simp
  rw [hterm1]
  simp only [ccoef, hs, hr, and_self, ↓reduceIte]
  rw [show n + 1 - r = n - r + 1 by omega]
  have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1 : ((n - r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hD_cast : (D : ℚ) = (r : ℚ) - (s : ℚ) := by
    have h := Nat.cast_sub (R := ℚ) hs; exact h
  have hnr_cast : ((n - r : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) := Nat.cast_sub hr_le
  field_simp [hr1, hn1]
  push_cast [hnr_cast] at hch ⊢
  rw [hD_cast]
  linear_combination ((s : ℚ) + 1) * raney b (n - r + 1) D * hch.symm

/-- Raney hockey-stick sum: `∑_{q=0}^{m-1} raney b (q + b) s = raney b m (s + 1)`. -/
private lemma raney_sum_eq (b m s : ℕ) :
    ∑ q ∈ Finset.range m, raney b (q + b) s = raney b m (s + 1) := by
  by_cases hb : b = 0
  · subst hb
    simp_rw [add_zero, raney_b_zero]
    exact_mod_cast (by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ])
  have hb1 : 1 ≤ b := by omega
  let F : ℕ → PowerSeries ℚ := fun a => PowerSeries.mk (raney b a)
  have hF_mul : ∀ x y : ℕ, F x * F y = F (x + y) := fun x y => by
    ext d
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (F x) * PowerSeries.coeff j (F y))]
    simp only [F, PowerSeries.coeff_mk]
    exact raney_conv b x y d
  have hF_zero : F 0 = 1 := by ext d; simp [F, raney_zero_left, PowerSeries.coeff_one]
  have hF_pow : ∀ a : ℕ, F a = (F 1) ^ a := fun a => by
    induction a with
    | zero => simp [hF_zero]
    | succ a ih => rw [pow_succ, ← ih, hF_mul]
  have hF1_eq : F 1 - 1 = PowerSeries.X * F b := by
    ext d
    cases d with
    | zero => simp [F, raney_zero_right]
    | succ d =>
      rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d), sub_zero,
          PowerSeries.coeff_succ_X_mul]
      simp only [F, PowerSeries.coeff_mk]
      exact raney_one_succ b d hb1
  have hgeom : F m - 1 = PowerSeries.X * ∑ q ∈ Finset.range m, F (q + b) := by
    have hmul : (F 1 - 1) * ∑ q ∈ Finset.range m, F q = F m - 1 := by
      have hsum_eq : ∑ q ∈ Finset.range m, F q = ∑ q ∈ Finset.range m, (F 1) ^ q :=
        Finset.sum_congr rfl fun q _ => hF_pow q
      rw [hsum_eq, hF_pow m]
      exact mul_geom_sum (F 1) m
    rw [← hmul, hF1_eq, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hF_mul, add_comm]
  have hc := congrArg (PowerSeries.coeff (s + 1)) hgeom
  rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero s), sub_zero,
      PowerSeries.coeff_succ_X_mul, map_sum] at hc
  simpa only [F, PowerSeries.coeff_mk] using hc.symm

/-- Final evaluation identity at `p = 0`. -/
private lemma eval_zero_term (b n r : ℕ) (hr : r ≤ n) :
    ∑ s ∈ Finset.range (r + 1), ccoef b n r s * raney b b s =
      (1 / ((n : ℚ) + 1)) *
        (if 0 ≤ (n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ) then
          ((Nat.choose (n + 1) (r + 1) *
            Nat.choose ((n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ)).toNat r : ℕ) : ℚ)
         else 0) := by
  have hsum_rw : ∑ s ∈ Finset.range (r + 1), ccoef b n r s * raney b b s =
      (((Nat.choose n r : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ)) *
        (∑ s ∈ Finset.range (r + 1), (s : ℚ) * raney b b s * raney b (n - r) (r - s) +
         ∑ s ∈ Finset.range (r + 1), raney b b s * raney b (n - r) (r - s)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [ccoef, hsr, hr, and_self, ↓reduceIte]
    push_cast; ring
  rw [hsum_rw]
  have hch_eq : ((Nat.choose n r : ℕ) : ℚ) / ((r + 1 : ℕ) : ℚ) =
      (1 / ((n : ℚ) + 1)) * ((Nat.choose (n + 1) (r + 1) : ℕ) : ℚ) := by
    have hnat : (n + 1) * Nat.choose n r = (r + 1) * Nat.choose (n + 1) (r + 1) := by
      have := Nat.add_one_mul_choose_eq n r; linarith
    have hcast : ((n + 1 : ℕ) : ℚ) * ((Nat.choose n r : ℕ) : ℚ) =
        ((r + 1 : ℕ) : ℚ) * ((Nat.choose (n + 1) (r + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    have h1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [h1, h2]
    push_cast at hcast ⊢
    linarith
  rw [hch_eq, mul_assoc]
  congr 1
  by_cases hpos : n - r + b = 0
  · -- Only possible when b = 0 and r = n
    have hb0 : b = 0 := by omega
    have hrn : r = n := by omega
    subst hb0; subst hrn
    simp only [Nat.sub_self, raney_zero_left]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp only [Nat.sub_self, ↓reduceIte, mul_one]
        cases r with
        | zero => simp
        | succ m =>
          simp
      · intro s hs hne
        have : r - s ≠ 0 := by simp only [Finset.mem_range] at hs; omega
        simp [this]
      · simp
    · intro s hs hne
      have : r - s ≠ 0 := by simp only [Finset.mem_range] at hs; omega
      simp [this]
    · simp
  · have hpos' : 0 < b + (n - r) := by omega
    rw [raney_weighted_conv b b (n - r) r hpos', raney_conv b b (n - r) r]
    have harg_nn : 0 ≤ (n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ) := by
      have : (n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ) = ((b + (n - r) + b * r : ℕ) : ℤ) := by
        have := Nat.cast_sub (R := ℤ) hr; push_cast at this ⊢; linarith
      omega
    have harg_eq : ((n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ)).toNat = b + (n - r) + b * r := by
      have h : (n + 1 : ℤ) + ((b : ℤ) - 1) * (r + 1 : ℤ) = ((b + (n - r) + b * r : ℕ) : ℤ) := by
        have := Nat.cast_sub (R := ℤ) hr; push_cast at this ⊢; linarith
      omega
    rw [if_pos harg_nn, harg_eq, Nat.cast_mul]
    congr 1
    cases r with
    | zero => simp [raney]
    | succ r =>
      have ha1 : ((b + (n - r.succ) : ℕ) : ℚ) ≠ 0 := by positivity
      have hd1 : ((b + (n - r.succ) + b * (r + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [raney, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show b + (n - r.succ) ≠ 0 by omega]
      field_simp [ha1, hd1]
      push_cast; ring

end OMA.P_mo_445534_c2

open OMA.P_mo_445534_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_445534_c2.main := by
  intro m k hm hk c hc0 hcrec n
  let b : ℕ := (k + 1).toNat
  have hb_eq : (b : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
  have hk_eq : k = (b : ℤ) - 1 := by omega
  let T : ℕ → ℕ → ℕ := fun t p => ∑ x ∈ Finset.range (m ^ t), c (m ^ p * x)
  have hT_zero : ∀ p : ℕ, T 0 p = 1 := fun p => by simp [T, hc0]
  have hT_step : ∀ t p : ℕ,
      T (t + 1) p = T t (p + 1) + (m - 1) * ∑ q ∈ Finset.range (p + b), T t q := fun t p => by
    dsimp only [T]
    have hsplit : ∑ x ∈ Finset.range (m ^ (t + 1)), c (m ^ p * x) =
        ∑ y ∈ Finset.range (m ^ t), ∑ r ∈ Finset.range m, c (m ^ p * (m * y + r)) := by
      have hm_pos : 0 < m := by omega
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun x _ => (x / m, x % m)) ?_ ?_ ?_ ?_
      · intro x hx
        have hxlt : x < m ^ (t + 1) := Finset.mem_range.mp hx
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
          rw [pow_succ] at hxlt; exact (Nat.div_lt_iff_lt_mul hm_pos).mpr hxlt),
          Finset.mem_range.mpr (Nat.mod_lt x hm_pos)⟩
      · intro x1 _ x2 _ heq
        have h1 : x1 / m = x2 / m := congrArg Prod.fst heq
        have h2 : x1 % m = x2 % m := congrArg Prod.snd heq
        rw [← Nat.div_add_mod x1 m, ← Nat.div_add_mod x2 m, h1, h2]
      · intro ⟨y, r⟩ hp
        have hy : y < m ^ t := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hr : r < m := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        refine ⟨m * y + r, Finset.mem_range.mpr ?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · ext
          · dsimp; rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr, add_zero]
          · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro x _; congr 2; exact (Nat.div_add_mod x m).symm
    rw [hsplit]
    have hinner : ∀ y : ℕ, ∑ r ∈ Finset.range m, c (m ^ p * (m * y + r)) =
        c (m ^ (p + 1) * y) + (m - 1) * ∑ q ∈ Finset.range (p + b), c (m ^ q * y) := fun y => by
      have hm_pos : 0 < m := by omega
      rw [show Finset.range m = Finset.range (1 + (m - 1)) by congr 1; omega, Finset.sum_range_add]
      congr 1
      · simp [pow_succ, mul_assoc]
      · have hconst : ∀ r ∈ Finset.range (m - 1),
            c (m ^ p * (m * y + (1 + r))) = ∑ q ∈ Finset.range (p + b), c (m ^ q * y) := fun r hr => by
          have hr_lt : r < m - 1 := Finset.mem_range.mp hr
          have h := hcrec p y (1 + r) (by omega) (by omega)
          rwa [show ((p : ℤ) + k + 1).toNat = p + b by omega] at h
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    exact Finset.sum_comm
  -- Main induction: T t p expressed in the Raney basis!
  have hT_eq : ∀ t p : ℕ,
      (T t p : ℚ) =
        ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
          ∑ s ∈ Finset.range (r + 1), ccoef b t r s * raney b (p + b) s := by
    intro t
    induction t with
    | zero =>
      intro p
      simp [hT_zero, ccoef, raney_zero_right]
    | succ t ih =>
      intro p
      rw [hT_step t p, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have hL1 : (∑ x ∈ Finset.range (m ^ t), ((c (m ^ (p + 1) * x) : ℕ) : ℚ)) = (T t (p + 1) : ℚ) := by
        dsimp [T]; rw [Nat.cast_sum]
      rw [hL1, ih (p + 1)]
      have hL2 : (∑ q ∈ Finset.range (p + b), ((T t q : ℕ) : ℚ)) =
          ∑ q ∈ Finset.range (p + b), ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
            ∑ s ∈ Finset.range (r + 1), ccoef b t r s * raney b (q + b) s :=
        Finset.sum_congr rfl fun q _ => ih q
      rw [Nat.cast_sum, hL2]
      -- Swap sums in the second term and apply raney_sum_eq
      have hterm2 : ((m - 1 : ℕ) : ℚ) * ∑ q ∈ Finset.range (p + b),
          ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
            ∑ s ∈ Finset.range (r + 1), ccoef b t r s * raney b (q + b) s =
          ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ (r + 1) *
            ∑ s ∈ Finset.range (r + 1), ccoef b t r s * raney b (p + b) (s + 1) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm, pow_succ', mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, raney_sum_eq]
      rw [hterm2]
      -- Shift raney b (p + 1 + b) s via raney_conv b 1 (p + b) s
      have hterm1 : ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
          ∑ j ∈ Finset.range (r + 1), ccoef b t r j * raney b (p + 1 + b) j =
          ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
            ∑ s ∈ Finset.range (r + 1),
              (∑ j ∈ Finset.Icc s r, raney b 1 (j - s) * ccoef b t r j) * raney b (p + b) s := by
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have hconv_step : ∀ j : ℕ, raney b (p + 1 + b) j =
            ∑ s ∈ Finset.range (j + 1), raney b 1 (j - s) * raney b (p + b) s := fun j => by
          rw [show p + 1 + b = (p + b) + 1 by omega, ← raney_conv b (p + b) 1 j]
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        simp_rw [hconv_step, Finset.mul_sum]
        trans (∑ j ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1),
            if s ≤ j then ccoef b t r j * (raney b 1 (j - s) * raney b (p + b) s) else 0)
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr (by ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega) (fun _ _ => rfl)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_mul]
          refine Finset.sum_bij (fun j _ => j)
            (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ _ h => h)
            (fun j hj => ⟨j, by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega, rfl⟩)
            (fun _ _ => by ring)
      rw [hterm1]
      -- Pad both sums to Finset.range (t + 2) and combine using ccoef_step!
      have hpad1 : ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ r *
          ∑ s ∈ Finset.range (r + 1),
            (∑ j ∈ Finset.Icc s r, raney b 1 (j - s) * ccoef b t r j) * raney b (p + b) s =
          ∑ r ∈ Finset.range (t + 2), ((m - 1 : ℕ) : ℚ) ^ r *
            ∑ s ∈ Finset.range (r + 1),
              (∑ j ∈ Finset.Icc s r, raney b 1 (j - s) * ccoef b t r j) * raney b (p + b) s := by
        conv_rhs => rw [Finset.sum_range_succ]
        have hz : ∑ s ∈ Finset.range (t + 2),
            (∑ j ∈ Finset.Icc s (t + 1), raney b 1 (j - s) * ccoef b t (t + 1) j) * raney b (p + b) s = 0 :=
          Finset.sum_eq_zero fun s _ => by
            rw [Finset.sum_eq_zero (fun j _ => by simp [ccoef]), zero_mul]
        rw [hz, mul_zero, add_zero]
      have hpad2 : ∑ r ∈ Finset.range (t + 1), ((m - 1 : ℕ) : ℚ) ^ (r + 1) *
          ∑ s ∈ Finset.range (r + 1), ccoef b t r s * raney b (p + b) (s + 1) =
          ∑ r ∈ Finset.range (t + 2), ((m - 1 : ℕ) : ℚ) ^ r *
            ∑ s ∈ Finset.range (r + 1),
              (if 1 ≤ r ∧ 1 ≤ s then ccoef b t (r - 1) (s - 1) else 0) * raney b (p + b) s := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
          mul_zero, add_zero, Nat.add_sub_cancel, show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => Nat.succ_le_succ (Nat.zero_le _), true_and]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
          show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => Nat.succ_le_succ (Nat.zero_le _), Nat.add_sub_cancel]
      rw [hpad1, hpad2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ≤ t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [← add_mul, add_comm, ← ccoef_step b t r s hs' hr']
  -- Specialize to p = 0 and apply eval_zero_term!
  have h0 := hT_eq n 0
  simp only [T, pow_zero, one_mul, zero_add] at h0
  rw [h0]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [eval_zero_term b n r hr', hk_eq]
  split_ifs <;> push_cast <;> ring
