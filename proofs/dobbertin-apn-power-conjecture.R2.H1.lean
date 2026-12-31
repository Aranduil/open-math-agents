import OMAReductions.R_dobbertin_apn_power_conjecture_R2
import Mathlib

/-!
Proof of `OMA.R_dobbertin_apn_power_conjecture_R2.H1` (Dobbertin's GCD theorem):
for every `n >= 3` and `1 <= d < 2^n - 1`, if `x -> x^d` is APN on `GF(2^n)`,
then `gcd(d, 2^n - 1) = 1` when `n` is odd and `gcd(d, 2^n - 1) = 3` when `n` is even.
-/


open OMA.S_dobbertin_apn_power_conjecture
open OMA.R_dobbertin_apn_power_conjecture_R2
open Finset

private lemma pow_two_sub_one_mod_three_odd {t : ℕ} :
    (2 ^ (2 * t + 1) - 1) % 3 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hge : 1 ≤ 2 ^ (2 * t + 1) := Nat.one_le_two_pow
    have heq : 2 ^ (2 * (t + 1) + 1) - 1 = 4 * (2 ^ (2 * t + 1) - 1) + 3 := by
      have : 2 ^ (2 * (t + 1) + 1) = 4 * 2 ^ (2 * t + 1) := by ring
      omega
    omega

private lemma three_dvd_pow_two_sub_one_even {t : ℕ} :
    3 ∣ (2 ^ (2 * t) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hge : 1 ≤ 2 ^ (2 * t) := Nat.one_le_two_pow
    have heq : 2 ^ (2 * (t + 1)) - 1 = 4 * (2 ^ (2 * t) - 1) + 3 := by
      have : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by ring
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)

private lemma gcd_le_three {n d : ℕ} (hn : 3 ≤ n) (hapn : IsAPNPow n d) :
    Nat.gcd d (2 ^ n - 1) ≤ 3 := by
  classical
  set q := 2 ^ n with hq_def
  set g := Nat.gcd d (q - 1) with hg_def
  have hcard : Fintype.card (GaloisField 2 n) = q := by
    simpa [hq_def] using GaloisField.card 2 n (by omega)
  have hcard_units : Fintype.card (GaloisField 2 n)ˣ = q - 1 := by
    rw [Fintype.card_units, hcard]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
  have hordζ : orderOf ζ = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcard_units]
  have hg_dvd_q : g ∣ q - 1 := Nat.gcd_dvd_right d (q - 1)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (q - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by
    have : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega)
  let u : (GaloisField 2 n)ˣ := ζ ^ ((q - 1) / g)
  have hordu : orderOf u = g := by
    dsimp only [u]
    rw [orderOf_pow, hordζ]
    have hmul : (q - 1) / g * g = q - 1 := Nat.div_mul_cancel hg_dvd_q
    have hgcd : Nat.gcd (q - 1) ((q - 1) / g) = (q - 1) / g :=
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hg_dvd_q)
    rw [hgcd]
    have hq1_pos : 0 < q - 1 := by
      have : 8 ≤ 2 ^ n := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    exact Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hq1_pos hg_dvd_q) hg_pos) (by linarith [hmul])
  have hu_pow_d : u ^ d = 1 := by
    rcases hg_dvd_d with ⟨m, hm⟩
    rw [hm, pow_mul, ← hordu, pow_orderOf_eq_one, one_pow]
  let S : Finset (Fin g) := Finset.univ.filter fun k : Fin g => k.val ≠ 0
  let f : Fin g → GaloisField 2 n := fun k => (((u ^ k.val : (GaloisField 2 n)ˣ) : GaloisField 2 n) + 1)⁻¹
  have hmaps : ∀ k ∈ S, f k ∈ Finset.univ.filter (fun x : GaloisField 2 n => (x + 1) ^ d + x ^ d = 0) := by
    intro k hk
    have hk0 : k.val ≠ 0 := (mem_filter.mp hk).2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    set w : GaloisField 2 n := ((u ^ k.val : (GaloisField 2 n)ˣ) : GaloisField 2 n)
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      have hu1 : u ^ k.val = 1 := Units.ext hw1
      have hdvd : g ∣ k.val := by
        have hdiv : orderOf u ∣ k.val := orderOf_dvd_of_pow_eq_one hu1
        rwa [hordu] at hdiv
      have hlt : k.val < g := k.isLt
      have hge : g ≤ k.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
      omega
    have hw1_ne0 : w + 1 ≠ 0 := by
      intro h0
      apply hw_ne1
      have h2 := char_two_add_self n (1 : GaloisField 2 n)
      calc
        w = (w + 1) + 1 := by rw [add_assoc, h2, add_zero]
        _ = 1 := by rw [h0, zero_add]
    have hwd : w ^ d = 1 := by
      dsimp only [w]
      rw [← Units.val_pow_eq_pow_val, pow_right_comm, hu_pow_d, one_pow, Units.val_one]
    have hx_add : f k + 1 = f k * w := by
      dsimp only [f]
      have hchar : (w + 1) + 1 = w := by
        rw [add_assoc, char_two_add_self n 1, add_zero]
      change (w + 1)⁻¹ + 1 = (w + 1)⁻¹ * w
      field_simp [hw1_ne0]
      rw [add_comm, hchar]
    rw [hx_add, mul_pow, hwd, mul_one, char_two_add_self]
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have ha0 : a.val ≠ 0 := (mem_filter.mp ha).2
    have hb0 : b.val ≠ 0 := (mem_filter.mp hb).2
    have hinv : (((u ^ a.val : (GaloisField 2 n)ˣ) : GaloisField 2 n) + 1) =
        (((u ^ b.val : (GaloisField 2 n)ˣ) : GaloisField 2 n) + 1) := inv_injective hab
    have hw : ((u ^ a.val : (GaloisField 2 n)ˣ) : GaloisField 2 n) =
        ((u ^ b.val : (GaloisField 2 n)ˣ) : GaloisField 2 n) := add_right_cancel hinv
    have hu_eq : u ^ a.val = u ^ b.val := Units.ext hw
    have hval_eq : a.val = b.val := by
      have hpow_inj := pow_injOn_Iio_orderOf (x := u)
      rw [hordu] at hpow_inj
      exact hpow_inj a.isLt b.isLt hu_eq
    exact Fin.ext hval_eq
  have hcard_S : S.card = g - 1 := by
    have hS : S = Finset.univ.erase ⟨0, hg_pos⟩ := by
      ext k
      simp [S, Fin.ext_iff]
    rw [hS, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hle1 : S.card ≤ (Finset.univ.filter (fun x : GaloisField 2 n => (x + 1) ^ d + x ^ d = 0)).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hle2 := hapn 1 0 one_ne_zero
  omega

theorem OMA.solution : OMA.R_dobbertin_apn_power_conjecture_R2.H1 := by
  intro n d hn hd1 hd2 hapn
  classical
  set q := 2 ^ n with hq_def
  set g := Nat.gcd d (q - 1) with hg_def
  have hle3 : g ≤ 3 := gcd_le_three hn hapn
  have hq_ge : 8 ≤ q := by
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hq1_odd : Odd (q - 1) := by
    have hev : Even q := by
      rw [hq_def]
      exact Even.pow_of_ne_zero even_two (by omega)
    rcases hev with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hg_odd : Odd g := hq1_odd.of_dvd_nat (Nat.gcd_dvd_right d (q - 1))
  have hg_13 : g = 1 ∨ g = 3 := by
    rcases hg_odd with ⟨k, hk⟩
    omega
  constructor
  · intro hodd
    rcases hodd with ⟨t, ht⟩
    have hmod : (q - 1) % 3 = 1 := by
      rw [hq_def, ht]
      exact pow_two_sub_one_mod_three_odd
    rcases hg_13 with h1 | h3
    · exact h1
    · exfalso
      have h3dvd : 3 ∣ q - 1 := by
        rw [← h3]
        exact Nat.gcd_dvd_right d (q - 1)
      omega
  · intro heven
    rcases heven with ⟨t, ht⟩
    have h3dvd_q : 3 ∣ q - 1 := by
      rw [hq_def, ht, show t + t = 2 * t by ring]
      exact three_dvd_pow_two_sub_one_even
    rcases hg_13 with h1 | h3
    · exfalso
      have hnot3 : ¬ (3 ∣ d) := by
        intro h3d
        have h3g : 3 ∣ g := Nat.dvd_gcd h3d h3dvd_q
        rw [h1] at h3g
        omega
      have hcard : Fintype.card (GaloisField 2 n) = q := by
        simpa [hq_def] using GaloisField.card 2 n (by omega)
      have hcard_units : Fintype.card (GaloisField 2 n)ˣ = q - 1 := by
        rw [Fintype.card_units, hcard]
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
      have hordζ : orderOf ζ = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcard_units]
      let u : (GaloisField 2 n)ˣ := ζ ^ ((q - 1) / 3)
      have hordu : orderOf u = 3 := by
        dsimp only [u]
        rw [orderOf_pow, hordζ]
        have hmul : (q - 1) / 3 * 3 = q - 1 := Nat.div_mul_cancel h3dvd_q
        have hgcd : Nat.gcd (q - 1) ((q - 1) / 3) = (q - 1) / 3 :=
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd h3dvd_q)
        rw [hgcd]
        exact Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) h3dvd_q) (by norm_num)) (by linarith [hmul])
      set ω : GaloisField 2 n := (u : GaloisField 2 n)
      have hω0 : ω ≠ 0 := Units.ne_zero u
      have hω1 : ω ≠ 1 := by
        intro h
        have hu1 : u = 1 := Units.ext h
        rw [hu1, orderOf_one] at hordu
        omega
      have hω3 : ω ^ 3 = 1 := by
        dsimp only [ω]
        rw [← Units.val_pow_eq_pow_val, ← hordu, pow_orderOf_eq_one, Units.val_one]
      have hω_quad : ω ^ 2 + ω + 1 = 0 := by
        have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
          calc
            (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
            _ = 0 := by rw [hω3, sub_self]
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
      have hω_add1 : ω + 1 = ω ^ 2 := by
        have h2 := char_two_add_self n (ω ^ 2)
        calc
          ω + 1 = (ω ^ 2 + ω ^ 2) + (ω + 1) := by rw [h2, zero_add]
          _ = ω ^ 2 + (ω ^ 2 + ω + 1) := by ring
          _ = ω ^ 2 := by rw [hω_quad, add_zero]
      have hω_pow_mod : ∀ k : ℕ, ω ^ k = ω ^ (k % 3) := by
        intro k
        conv_lhs => rw [← Nat.div_add_mod k 3]
        rw [pow_add, pow_mul, hω3, one_pow, one_mul]
      have hω_sol : (ω + 1) ^ d + ω ^ d = 1 := by
        rw [hω_add1, ← pow_mul, hω_pow_mod (2 * d), hω_pow_mod d]
        have hmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases hmod with hm1 | hm2
        · have hm2d : (2 * d) % 3 = 2 := by omega
          rw [hm1, hm2d, pow_one]
          have h2 := char_two_add_self n (1 : GaloisField 2 n)
          calc
            ω ^ 2 + ω = (ω ^ 2 + ω + 1) + 1 := by rw [add_assoc, h2, add_zero]
            _ = 1 := by rw [hω_quad, zero_add]
        · have hm2d : (2 * d) % 3 = 1 := by omega
          rw [hm2, hm2d, pow_one]
          have h2 := char_two_add_self n (1 : GaloisField 2 n)
          calc
            ω + ω ^ 2 = (ω ^ 2 + ω + 1) + 1 := by
              have : ω + ω ^ 2 = ω ^ 2 + ω := add_comm _ _
              rw [this, add_assoc, h2, add_zero]
            _ = 1 := by rw [hω_quad, zero_add]
      have hω1_sol : ((ω + 1) + 1) ^ d + (ω + 1) ^ d = 1 := by
        have hsimp : (ω + 1) + 1 = ω := by
          rw [add_assoc, char_two_add_self n 1, add_zero]
        rw [hsimp, add_comm]
        exact hω_sol
      have h0_sol : ((0 : GaloisField 2 n) + 1) ^ d + (0 : GaloisField 2 n) ^ d = 1 := by
        rw [zero_add, one_pow, zero_pow (by omega), add_zero]
      have h1_sol : ((1 : GaloisField 2 n) + 1) ^ d + (1 : GaloisField 2 n) ^ d = 1 := by
        rw [char_two_add_self n 1, zero_pow (by omega), one_pow, zero_add]
      let T : Finset (GaloisField 2 n) := {0, 1, ω, ω + 1}
      have hT_sub : T ⊆ Finset.univ.filter (fun x : GaloisField 2 n => (x + 1) ^ d + x ^ d = 1) := by
        intro x hx
        simp only [T, mem_insert, mem_singleton] at hx
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl | rfl
        · exact h0_sol
        · exact h1_sol
        · exact hω_sol
        · exact hω1_sol
      have hω1_ne0 : ω + 1 ≠ 0 := by rw [hω_add1]; exact pow_ne_zero 2 hω0
      have hω1_ne1 : ω + 1 ≠ 1 := by
        intro h
        exact hω0 (by simpa using add_right_cancel (by simpa using h : ω + 1 = 0 + 1))
      have hω1_neω : ω + 1 ≠ ω := by
        intro h
        exact (one_ne_zero : (1 : GaloisField 2 n) ≠ 0) (by simpa using add_left_cancel (by simpa using h : ω + 1 = ω + 0))
      have hT_card : T.card = 4 := by
        dsimp only [T]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hω1_neω.symm]
        · simp [hω1.symm, hω1_ne1.symm]
        · simp [hω0.symm, hω1_ne0.symm]
      have hle4 := Finset.card_le_card hT_sub
      have hle2 := hapn 1 1 one_ne_zero
      omega
    · exact h3


