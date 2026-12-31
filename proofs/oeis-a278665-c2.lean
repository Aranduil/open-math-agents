import OMAStatements.S_oeis_a278665_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_oeis_a278665_c2
open PowerSeries

namespace OMA.P_oeis_a278665_c2

private def predAbs (n : ℕ) : ℕ :=
  if n = 0 then 1 else n - 1

private lemma pair_natAbs_sum (f : ℕ → ℕ) (x : ℤ) :
    f (x - 1).natAbs + f (x + 1).natAbs = f (predAbs x.natAbs) + f (x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : (x - 1).natAbs = x.natAbs + 1 := by omega
    have h2 : (x + 1).natAbs = x.natAbs - 1 := by omega
    have h3 : predAbs x.natAbs = x.natAbs - 1 := by simp [predAbs]; omega
    rw [h1, h2, h3, Nat.add_comm]
  · simp [predAbs]
  · have h1 : (x - 1).natAbs = x.natAbs - 1 := by omega
    have h2 : (x + 1).natAbs = x.natAbs + 1 := by omega
    have h3 : predAbs x.natAbs = x.natAbs - 1 := by simp [predAbs]; omega
    rw [h1, h2, h3]

private lemma ca62_false_zero : ca 62 false 0 = false := by decide

private theorem state_outside (t : ℕ) :
    ∀ x y : ℤ, t < x.natAbs + y.natAbs → state t x y = false := by
  induction t with
  | zero =>
    intro x y h
    simp only [state]
    have : ¬(x = 0 ∧ y = 0) := by omega
    simp [this]
  | succ t ih =>
    intro x y h
    simp only [state]
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
        ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

-- Bitmasks encoding state t u v for 0 <= t <= 7, 0 <= u, v <= 7 at bit 8 * u + v.
private def mask : ℕ → ℕ
  | 0 => 1
  | 1 => 259
  | 2 => 66310
  | 3 => 16975372
  | 4 => 4345695768
  | 5 => 1112497986354
  | 6 => 284799518194534
  | 7 => 72908668017142468
  | _ => 0

private def GNat (t u v : ℕ) : Bool :=
  if u < 8 ∧ v < 8 then Nat.testBit (mask t) (8 * u + v) else false

private def G (t : ℕ) (x y : ℤ) : Bool := GNat t x.natAbs y.natAbs

private theorem GNat_outside :
    ∀ t : Fin 8, ∀ u : Fin 8, ∀ v : Fin 8,
      t.val < u.val + v.val → GNat t.val u.val v.val = false := by
  decide +kernel

private theorem GNat_step :
    ∀ t : Fin 7, ∀ u : Fin 8, ∀ v : Fin 8,
      ca 62 (GNat t.val u.val v.val)
        ((GNat t.val (predAbs u.val) v.val).toNat + (GNat t.val (u.val + 1) v.val).toNat +
         (GNat t.val u.val (predAbs v.val)).toNat + (GNat t.val u.val (v.val + 1)).toNat) =
      GNat (t.val + 1) u.val v.val := by
  decide +kernel

private theorem state_eq_G (t : ℕ) (ht : t ≤ 7) :
    ∀ x y : ℤ, state t x y = G t x y := by
  induction t with
  | zero =>
    intro x y
    by_cases h0 : x = 0 ∧ y = 0
    · rcases h0 with ⟨rfl, rfl⟩
      decide
    · have hst : state 0 x y = false := by simp [state, h0]
      rw [hst]
      simp only [G, GNat]
      split_ifs with hlt
      · have hpos : 0 < x.natAbs + y.natAbs := by omega
        exact (GNat_outside ⟨0, by omega⟩ ⟨x.natAbs, hlt.1⟩ ⟨y.natAbs, hlt.2⟩ hpos).symm.trans (by simp [GNat, hlt])
      · rfl
  | succ t ih =>
    intro x y
    by_cases hout : t + 1 < x.natAbs + y.natAbs
    · rw [state_outside (t + 1) x y hout]
      simp only [G, GNat]
      split_ifs with hlt
      · have hG := GNat_outside ⟨t + 1, by omega⟩ ⟨x.natAbs, hlt.1⟩ ⟨y.natAbs, hlt.2⟩ hout
        simpa [GNat, hlt] using hG.symm
      · rfl
    · have hle : x.natAbs + y.natAbs ≤ t + 1 := by omega
      have hu : x.natAbs < 8 := by omega
      have hv : y.natAbs < 8 := by omega
      have ht' : t ≤ 7 := by omega
      simp only [state]
      rw [ih ht' x y, ih ht' (x - 1) y, ih ht' (x + 1) y, ih ht' x (y - 1), ih ht' x (y + 1)]
      simp only [G]
      have hx :
          (GNat t (x - 1).natAbs y.natAbs).toNat + (GNat t (x + 1).natAbs y.natAbs).toNat =
          (GNat t (predAbs x.natAbs) y.natAbs).toNat + (GNat t (x.natAbs + 1) y.natAbs).toNat :=
        pair_natAbs_sum (fun u => (GNat t u y.natAbs).toNat) x
      have hy :
          (GNat t x.natAbs (y - 1).natAbs).toNat + (GNat t x.natAbs (y + 1).natAbs).toNat =
          (GNat t x.natAbs (predAbs y.natAbs)).toNat + (GNat t x.natAbs (y.natAbs + 1)).toNat :=
        pair_natAbs_sum (fun v => (GNat t x.natAbs v).toNat) y
      have hsum :
          (GNat t (x - 1).natAbs y.natAbs).toNat + (GNat t (x + 1).natAbs y.natAbs).toNat +
          (GNat t x.natAbs (y - 1).natAbs).toNat + (GNat t x.natAbs (y + 1).natAbs).toNat =
          (GNat t (predAbs x.natAbs) y.natAbs).toNat + (GNat t (x.natAbs + 1) y.natAbs).toNat +
          (GNat t x.natAbs (predAbs y.natAbs)).toNat + (GNat t x.natAbs (y.natAbs + 1)).toNat := by
        omega
      rw [hsum]
      exact GNat_step ⟨t, by omega⟩ ⟨x.natAbs, hu⟩ ⟨y.natAbs, hv⟩

-- Closed-form 2D pattern for all stages t >= 7.
private def F (t u v : ℕ) : Bool :=
  let r := u + v
  if t < r then false
  else
    let d := t - r
    if 0 < u ∧ 0 < v then
      decide (d ≤ 1 ∨ r % 2 = 0)
    else if r ≤ 1 then false
    else if d ≤ 5 then
      match t % 4 with
      | 0 => decide (d = 0 ∨ d = 1)
      | 1 => decide (d = 0 ∨ d = 1 ∨ d = 4)
      | 2 => decide (d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5)
      | _ => decide (d = 0 ∨ d = 1 ∨ d = 5)
    else
      decide (r % 2 = 0)

private def FZ (t : ℕ) (x y : ℤ) : Bool := F t x.natAbs y.natAbs

private lemma F_comm (t u v : ℕ) : F t u v = F t v u := by
  simp only [F, Nat.add_comm u v, and_comm]

private lemma F_outside (t u v : ℕ) (h : t < u + v) : F t u v = false := by
  simp [F, h]

private lemma F_eq_int (t u v : ℕ) (h : u + v + 6 ≤ t) :
    F t u v = decide (2 ≤ u + v ∧ (u + v) % 2 = 0) := by
  have h1 : ¬(t < u + v) := by omega
  have h2 : ¬(t - (u + v) ≤ 1) := by omega
  have h3 : ¬(t - (u + v) ≤ 5) := by omega
  simp only [F, h1, ↓reduceIte, h2, false_or, h3]
  split_ifs with huv hr
  · have : 2 ≤ u + v := by omega
    simp [this]
  · have : ¬(2 ≤ u + v) := by omega
    simp [this]
  · have : 2 ≤ u + v := by omega
    simp [this]

private lemma F_eq_of_params (t u v t' u' v' : ℕ)
    (hr : 2 ≤ u + v) (hr' : 2 ≤ u' + v')
    (hm : t % 4 = t' % 4)
    (hp : (u + v) % 2 = (u' + v') % 2)
    (hd : t + (u' + v') = t' + (u + v))
    (hpos : (0 < u ∧ 0 < v) ↔ (0 < u' ∧ 0 < v')) :
    F t u v = F t' u' v' := by
  simp only [F]
  by_cases hlt : t < u + v
  · have hlt' : t' < u' + v' := by omega
    simp [hlt, hlt']
  · have hlt' : ¬(t' < u' + v') := by omega
    have hdeq : t - (u + v) = t' - (u' + v') := by omega
    have hr1 : ¬(u + v ≤ 1) := by omega
    have hr1' : ¬(u' + v' ≤ 1) := by omega
    simp only [hlt, hlt', ↓reduceIte, hr1, hr1', hdeq, hp, hm]
    by_cases hp1 : 0 < u ∧ 0 < v
    · have hp2 : 0 < u' ∧ 0 < v' := hpos.mp hp1
      simp [hp1, hp2]
    · have hp2 : ¬(0 < u' ∧ 0 < v') := fun h => hp1 (hpos.mpr h)
      simp [hp1, hp2]

private theorem F_step_small :
    ∀ dt : Fin 2, ∀ u : Fin 3, ∀ v : Fin 3,
      let t := 7 + dt.val
      ca 62 (F t u.val v.val)
        ((F t (predAbs u.val) v.val).toNat + (F t (u.val + 1) v.val).toNat +
         (F t u.val (predAbs v.val)).toNat + (F t u.val (v.val + 1)).toNat) =
      F (t + 1) u.val v.val := by
  decide +kernel

private theorem F_step_band :
    ∀ m : Fin 4, ∀ k : Fin 8, ∀ vc : Fin 3,
      let t := 16 + m.val
      let r := t + 1 - k.val
      let v := vc.val
      let u := r - v
      ca 62 (F t u v)
        ((F t (predAbs u) v).toNat + (F t (u + 1) v).toNat +
         (F t u (predAbs v)).toNat + (F t u (v + 1)).toNat) =
      F (t + 1) u v := by
  decide +kernel

private lemma F_step_le (t u v : ℕ) (ht : 7 ≤ t) (hvu : v ≤ u) :
    ca 62 (F t u v)
      ((F t (predAbs u) v).toNat + (F t (u + 1) v).toNat +
       (F t u (predAbs v)).toNat + (F t u (v + 1)).toNat) =
    F (t + 1) u v := by
  by_cases hout : t + 2 ≤ u + v
  · have hpu : t < predAbs u + v := by unfold predAbs; split_ifs <;> omega
    have hpv : t < u + predAbs v := by unfold predAbs; split_ifs <;> omega
    rw [F_outside t u v (by omega), F_outside t (predAbs u) v hpu,
        F_outside t (u + 1) v (by omega), F_outside t u (predAbs v) hpv,
        F_outside t u (v + 1) (by omega), F_outside (t + 1) u v (by omega)]
    decide
  · by_cases hint : u + v + 7 ≤ t
    · have hpu : predAbs u + v + 6 ≤ t := by unfold predAbs; split_ifs <;> omega
      have hpv : u + predAbs v + 6 ≤ t := by unfold predAbs; split_ifs <;> omega
      rw [F_eq_int t u v (by omega), F_eq_int t (predAbs u) v hpu,
          F_eq_int t (u + 1) v (by omega), F_eq_int t u (predAbs v) hpv,
          F_eq_int t u (v + 1) (by omega), F_eq_int (t + 1) u v (by omega)]
      by_cases hr0 : u + v = 0
      · have hu0 : u = 0 := by omega
        have hv0 : v = 0 := by omega
        subst hu0; subst hv0
        decide
      · by_cases hr1 : u + v = 1
        · have hu1 : u = 1 := by omega
          have hv0 : v = 0 := by omega
          subst hu1; subst hv0
          decide
        · have hge2 : 2 ≤ u + v := by omega
          have hu1 : 1 ≤ u := by omega
          have hpu_eq : predAbs u = u - 1 := by simp [predAbs]; omega
          rw [hpu_eq]
          by_cases hpar : (u + v) % 2 = 0
          · have h1 : ¬((u - 1 + v) % 2 = 0) := by omega
            have h2 : ¬((u + 1 + v) % 2 = 0) := by omega
            have h3 : ¬((u + predAbs v) % 2 = 0) := by unfold predAbs; split_ifs <;> omega
            have h4 : ¬((u + (v + 1)) % 2 = 0) := by omega
            simp [hge2, hpar, h1, h2, h3, h4]
            decide
          · have hge3 : 3 ≤ u + v := by omega
            have h1 : 2 ≤ u - 1 + v ∧ (u - 1 + v) % 2 = 0 := by omega
            have h2 : 2 ≤ u + 1 + v ∧ (u + 1 + v) % 2 = 0 := by omega
            have h3 : 2 ≤ u + predAbs v ∧ (u + predAbs v) % 2 = 0 := by
              unfold predAbs; split_ifs <;> omega
            have h4 : 2 ≤ u + (v + 1) ∧ (u + (v + 1)) % 2 = 0 := by omega
            simp [hge2, hpar, h1, h2, h3, h4]
            decide
    · by_cases hsmall : u + v ≤ 2
      · have ht8 : t ≤ 8 := by omega
        have hstep := F_step_small ⟨t - 7, by omega⟩ ⟨u, by omega⟩ ⟨v, by omega⟩
        have hteq : 7 + (t - 7) = t := by omega
        simpa [hteq] using hstep
      · -- Boundary band: 3 <= u + v, t <= u + v + 6, u + v <= t + 1, v <= u
        set m := t % 4 with hm_def
        set k := t + 1 - (u + v) with hk_def
        set vc := min v 2 with hvc_def
        have hm4 : m < 4 := Nat.mod_lt t (by omega)
        have hk8 : k < 8 := by omega
        have hvc3 : vc < 3 := by omega
        set t0 := 16 + m
        set r0 := t0 + 1 - k
        set v0 := vc
        set u0 := r0 - v0
        have hu2 : 2 ≤ u := by omega
        have hr0_ge : 10 ≤ r0 := by omega
        have hu0_ge : 8 ≤ u0 := by omega
        have huv0 : u0 + v0 = r0 := by omega
        have htd : t + r0 = t0 + (u + v) := by omega
        have htm : t % 4 = t0 % 4 := by omega
        have htp : (u + v) % 2 = r0 % 2 := by omega
        have hv_pos : (0 < v) ↔ (0 < v0) := by omega
        have hpu_eq : predAbs u = u - 1 := by simp [predAbs]; omega
        have hpu0_eq : predAbs u0 = u0 - 1 := by simp [predAbs]; omega
        have hpv_diff : (u + predAbs v) + r0 = (u0 + predAbs v0) + (u + v) := by
          unfold predAbs
          by_cases hv0 : v = 0
          · have : v0 = 0 := by omega
            simp [hv0, this]; omega
          · have : v0 ≠ 0 := by omega
            simp [hv0, this]; omega
        have hpv_pos : (0 < predAbs v) ↔ (0 < predAbs v0) := by
          unfold predAbs
          by_cases hv0 : v = 0
          · have : v0 = 0 := by omega
            simp [hv0, this]
          · by_cases hv1 : v = 1
            · have : v0 = 1 := by omega
              simp [hv1, this]
            · have : v0 = 2 := by omega
              simp [hv0, this]; omega
        have e0 : F t u v = F t0 u0 v0 :=
          F_eq_of_params t u v t0 u0 v0 (by omega) (by omega) htm (by omega) (by omega)
            (by constructor <;> intro h <;> omega)
        have e1 : F t (predAbs u) v = F t0 (predAbs u0) v0 := by
          rw [hpu_eq, hpu0_eq]
          exact F_eq_of_params t (u - 1) v t0 (u0 - 1) v0 (by omega) (by omega) htm (by omega) (by omega)
            (by constructor <;> intro h <;> omega)
        have e2 : F t (u + 1) v = F t0 (u0 + 1) v0 :=
          F_eq_of_params t (u + 1) v t0 (u0 + 1) v0 (by omega) (by omega) htm (by omega) (by omega)
            (by constructor <;> intro h <;> omega)
        have e3 : F t u (predAbs v) = F t0 u0 (predAbs v0) :=
          F_eq_of_params t u (predAbs v) t0 u0 (predAbs v0)
            (by unfold predAbs; split_ifs <;> omega)
            (by unfold predAbs; split_ifs <;> omega)
            htm (by omega) (by omega)
            (by constructor <;> intro h <;> exact ⟨by omega, by tauto⟩)
        have e4 : F t u (v + 1) = F t0 u0 (v0 + 1) :=
          F_eq_of_params t u (v + 1) t0 u0 (v0 + 1) (by omega) (by omega) htm (by omega) (by omega)
            (by constructor <;> intro h <;> omega)
        have e5 : F (t + 1) u v = F (t0 + 1) u0 v0 :=
          F_eq_of_params (t + 1) u v (t0 + 1) u0 v0 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by constructor <;> intro h <;> omega)
        rw [e0, e1, e2, e3, e4, e5]
        exact F_step_band ⟨m, hm4⟩ ⟨k, hk8⟩ ⟨vc, hvc3⟩

private lemma F_step (t u v : ℕ) (ht : 7 ≤ t) :
    ca 62 (F t u v)
      ((F t (predAbs u) v).toNat + (F t (u + 1) v).toNat +
       (F t u (predAbs v)).toNat + (F t u (v + 1)).toNat) =
    F (t + 1) u v := by
  by_cases hvu : v ≤ u
  · exact F_step_le t u v ht hvu
  · have huv : u ≤ v := by omega
    have h := F_step_le t v u ht huv
    rw [F_comm t v u, F_comm (t + 1) v u,
        F_comm t (predAbs v) u, F_comm t (v + 1) u,
        F_comm t v (predAbs u), F_comm t v (u + 1)] at h
    have hsum :
        (F t (predAbs u) v).toNat + (F t (u + 1) v).toNat +
        (F t u (predAbs v)).toNat + (F t u (v + 1)).toNat =
        (F t u (predAbs v)).toNat + (F t u (v + 1)).toNat +
        (F t (predAbs u) v).toNat + (F t (u + 1) v).toNat := by omega
    rw [hsum]
    exact h

private theorem GNat_seven_eq_F :
    ∀ u : Fin 8, ∀ v : Fin 8, GNat 7 u.val v.val = F 7 u.val v.val := by
  decide +kernel

private theorem state_seven_eq_FZ (x y : ℤ) : state 7 x y = FZ 7 x y := by
  by_cases hout : 7 < x.natAbs + y.natAbs
  · rw [state_outside 7 x y hout, FZ, F_outside 7 x.natAbs y.natAbs hout]
  · rw [state_eq_G 7 (le_refl 7) x y, G, FZ]
    exact GNat_seven_eq_F ⟨x.natAbs, by omega⟩ ⟨y.natAbs, by omega⟩

private theorem state_eq_FZ (t : ℕ) (ht : 7 ≤ t) :
    ∀ x y : ℤ, state t x y = FZ t x y := by
  induction t, ht using Nat.le_induction with
  | base => exact state_seven_eq_FZ
  | succ t ht ih =>
    intro x y
    simp only [state]
    rw [ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
    simp only [FZ]
    have hx := pair_natAbs_sum (fun u => (F t u y.natAbs).toNat) x
    have hy := pair_natAbs_sum (fun v => (F t x.natAbs v).toNat) y
    have hsum :
        (F t (x - 1).natAbs y.natAbs).toNat + (F t (x + 1).natAbs y.natAbs).toNat +
        (F t x.natAbs (y - 1).natAbs).toNat + (F t x.natAbs (y + 1).natAbs).toNat =
        (F t (predAbs x.natAbs) y.natAbs).toNat + (F t (x.natAbs + 1) y.natAbs).toNat +
        (F t x.natAbs (predAbs y.natAbs)).toNat + (F t x.natAbs (y.natAbs + 1)).toNat := by
      omega
    rw [hsum]
    exact F_step t x.natAbs y.natAbs ht

private lemma a_eq_G (n : ℕ) (hn : n ≤ 7) :
    a n = ∑ k ∈ Finset.range (n + 1), (if GNat n k 0 then 1 else 0) * 10 ^ (n - k) := by
  unfold a
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [state_eq_G n hn (k : ℤ) 0]
  simp only [G, Int.natAbs_natCast, Int.natAbs_zero]
  rfl

private lemma a_eq_F (n : ℕ) (hn : 7 ≤ n) :
    a n = ∑ k ∈ Finset.range (n + 1), (if F n k 0 then 1 else 0) * 10 ^ (n - k) := by
  unfold a
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [state_eq_FZ n hn (k : ℤ) 0]
  simp only [FZ, Int.natAbs_natCast, Int.natAbs_zero]
  rfl

private lemma a0 : a 0 = 1 := by rw [a_eq_G 0 (by omega)]; decide +kernel
private lemma a1 : a 1 = 11 := by rw [a_eq_G 1 (by omega)]; decide +kernel
private lemma a2 : a 2 = 11 := by rw [a_eq_G 2 (by omega)]; decide +kernel
private lemma a3 : a 3 = 11 := by rw [a_eq_G 3 (by omega)]; decide +kernel
private lemma a4 : a 4 = 11 := by rw [a_eq_G 4 (by omega)]; decide +kernel
private lemma a5 : a 5 = 10011 := by rw [a_eq_G 5 (by omega)]; decide +kernel
private lemma a6 : a 6 = 110011 := by rw [a_eq_G 6 (by omega)]; decide +kernel
private lemma a7 : a 7 = 100011 := by rw [a_eq_F 7 (by omega)]; decide +kernel
private lemma a8 : a 8 = 1000011 := by rw [a_eq_F 8 (by omega)]; decide +kernel
private lemma a9 : a 9 = 10010011 := by rw [a_eq_F 9 (by omega)]; decide +kernel
private lemma a10 : a 10 = 101110011 := by rw [a_eq_F 10 (by omega)]; decide +kernel

private def valB (n : ℕ) : ℤ :=
  match n % 4 with
  | 0 => -99
  | 1 => 9901
  | 2 => 1009901
  | _ => -1000099

private lemma F_axis_tail_eq (n k : ℕ) (hk : k + 7 ≤ n) :
    F n k 0 = F (n - 1) k 0 := by
  rw [F_eq_int n k 0 (by omega), F_eq_int (n - 1) k 0 (by omega)]

private lemma F_axis_near_eq (n j : ℕ) (hn : 8 ≤ n) (hj : j ≤ 6) :
    F n (n - 6 + j) 0 = F (8 + n % 4) (2 + n % 4 + j) 0 := by
  exact F_eq_of_params n (n - 6 + j) 0 (8 + n % 4) (2 + n % 4 + j) 0
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp)

private lemma F_axis_near_prev_eq (n j : ℕ) (hn : 8 ≤ n) (hj : j ≤ 5) :
    F (n - 1) (n - 6 + j) 0 = F (7 + n % 4) (2 + n % 4 + j) 0 := by
  exact F_eq_of_params (n - 1) (n - 6 + j) 0 (7 + n % 4) (2 + n % 4 + j) 0
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp)

private lemma tail_diff_val :
    ∀ m : Fin 4,
      (∑ j ∈ Finset.range 7, (if F (8 + m.val) (2 + m.val + j) 0 then (1 : ℤ) else 0) * 10 ^ (6 - j)) -
      10 * (∑ j ∈ Finset.range 6, (if F (7 + m.val) (2 + m.val + j) 0 then (1 : ℤ) else 0) * 10 ^ (5 - j)) =
      valB m.val := by
  decide +kernel

private theorem a_diff (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℤ) - 10 * (a (n - 1) : ℤ) = valB n := by
  rw [a_eq_F n (by omega), a_eq_F (n - 1) (by omega)]
  have h1 : n + 1 = (n - 6) + 7 := by omega
  have h2 : (n - 1) + 1 = (n - 6) + 6 := by omega
  rw [h1, Finset.sum_range_add, h2, Finset.sum_range_add]
  push_cast
  have hprefix :
      (∑ k ∈ Finset.range (n - 6), (if F n k 0 then (1 : ℤ) else 0) * 10 ^ (n - k)) =
      10 * (∑ k ∈ Finset.range (n - 6), (if F (n - 1) k 0 then (1 : ℤ) else 0) * 10 ^ (n - 1 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [F_axis_tail_eq n k (by omega)]
    have hpow : (10 : ℤ) ^ (n - k) = 10 * (10 : ℤ) ^ (n - 1 - k) := by
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ']
    rw [hpow]
    ring
  have hsuff1 :
      (∑ j ∈ Finset.range 7, (if F n (n - 6 + j) 0 then (1 : ℤ) else 0) * 10 ^ (n - (n - 6 + j))) =
      (∑ j ∈ Finset.range 7, (if F (8 + n % 4) (2 + n % 4 + j) 0 then (1 : ℤ) else 0) * 10 ^ (6 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [F_axis_near_eq n j hn (by omega)]
    have hexp : n - (n - 6 + j) = 6 - j := by omega
    rw [hexp]
  have hsuff2 :
      (∑ j ∈ Finset.range 6, (if F (n - 1) (n - 6 + j) 0 then (1 : ℤ) else 0) * 10 ^ (n - 1 - (n - 6 + j))) =
      (∑ j ∈ Finset.range 6, (if F (7 + n % 4) (2 + n % 4 + j) 0 then (1 : ℤ) else 0) * 10 ^ (5 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [F_axis_near_prev_eq n j hn (by omega)]
    have hexp : n - 1 - (n - 6 + j) = 5 - j := by omega
    rw [hexp]
  have hval : valB n = valB (n % 4) := by simp [valB]
  have htail := tail_diff_val ⟨n % 4, Nat.mod_lt n (by omega)⟩
  rw [hprefix, hsuff1, hsuff2, hval]
  linarith

private theorem a_rec (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5) := by
  by_cases h11 : n = 11
  · subst h11
    have hdiff11 := a_diff 11 (by omega)
    have hvb11 : valB 11 = -1000099 := by decide
    have h6 : (a 6 : ℤ) = 110011 := by exact_mod_cast a6
    have h7 : (a 7 : ℤ) = 100011 := by exact_mod_cast a7
    change (a 11 : ℤ) - 10 * (a 10 : ℤ) = valB 11 at hdiff11
    change (a 11 : ℤ) = 10 * a 10 + a 7 - 10 * a 6
    rw [hvb11] at hdiff11
    omega
  · have hn12 : 12 ≤ n := by omega
    have h1 := a_diff n (by omega)
    have h2 := a_diff (n - 4) (by omega)
    have hmod : n % 4 = (n - 4) % 4 := by omega
    have hvb : valB n = valB (n - 4) := by simp [valB, hmod]
    have hsub : n - 4 - 1 = n - 5 := by omega
    rw [hsub] at h2
    omega

private theorem gf_eq :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      (1 + X - 99 * X ^ 2 - 99 * X ^ 3 - 100 * X ^ 4 + 9900 * X ^ 5 + 10000 * X ^ 6
        - 1000000 * X ^ 7 + 1000000 * X ^ 10 : PowerSeries ℤ) := by
  set P : PowerSeries ℤ := mk (fun n => (a n : ℤ))
  have hlhs :
      P * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      P - C (10 : ℤ) * (P * X ^ 1) - P * X ^ 4 + C (10 : ℤ) * (P * X ^ 5) := by
    simp only [map_ofNat]
    ring
  have hrhs :
      (1 + X - 99 * X ^ 2 - 99 * X ^ 3 - 100 * X ^ 4 + 9900 * X ^ 5 + 10000 * X ^ 6
        - 1000000 * X ^ 7 + 1000000 * X ^ 10 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 - C (99 : ℤ) * X ^ 2 - C (99 : ℤ) * X ^ 3
        - C (100 : ℤ) * X ^ 4 + C (9900 : ℤ) * X ^ 5 + C (10000 : ℤ) * X ^ 6
        - C (1000000 : ℤ) * X ^ 7 + C (1000000 : ℤ) * X ^ 10 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', P, PowerSeries.coeff_mk]
  by_cases hn : 10 < n
  · have h1 : 1 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have hrec := a_rec n hn
    simp only [h1, h4, h5, ↓reduceIte]
    have ne0 : n ≠ 0 := by omega
    have ne1 : n ≠ 1 := by omega
    have ne2 : n ≠ 2 := by omega
    have ne3 : n ≠ 3 := by omega
    have ne4 : n ≠ 4 := by omega
    have ne5 : n ≠ 5 := by omega
    have ne6 : n ≠ 6 := by omega
    have ne7 : n ≠ 7 := by omega
    have ne10 : n ≠ 10 := by omega
    simp only [ne0, ne1, ne2, ne3, ne4, ne5, ne6, ne7, ne10, ↓reduceIte]
    omega
  · have hle : n ≤ 10 := by omega
    interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]

end OMA.P_oeis_a278665_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a278665_c2.main :=
  ⟨OMA.P_oeis_a278665_c2.a_rec, OMA.P_oeis_a278665_c2.gf_eq⟩
