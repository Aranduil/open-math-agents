import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
Proof of Beal branch 10 leaf H2.R1.H1 (150 < u ≤ 300).
-/

namespace BealBranch10H3

private lemma coprime_mul_eq_pow {a b c k : ℕ} (hk : k ≠ 0) (hco : a.Coprime b)
    (h : a * b = c ^ k) : ∃ x y, a = x ^ k ∧ b = y ^ k ∧ x * y = c := by
  have hu1 : IsUnit (gcd a b) := by
    change IsUnit (a.gcd b); rw [hco.gcd_eq_one]; exact isUnit_one
  have hu2 : IsUnit (gcd b a) := by
    change IsUnit (b.gcd a); rw [hco.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hu1 h
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hu2 (mul_comm a b ▸ h)
  refine ⟨x, y, hx, hy, ?_⟩
  have hpow : (x * y) ^ k = c ^ k := by rw [mul_pow, ← hx, ← hy, h]
  exact Nat.pow_left_injective hk hpow

private lemma odd_of_mul_odd {a b : ℕ} (h : (a * b) % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] at h ⊢

private lemma coprime_of_sq_coprime {a b : ℕ} (h : (a ^ 2).Coprime (b ^ 2)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : a.gcd b ∣ a ^ 2 := dvd_pow (Nat.gcd_dvd_left a b) (by decide)
  have h2 : a.gcd b ∣ b ^ 2 := dvd_pow (Nat.gcd_dvd_right a b) (by decide)
  exact Nat.dvd_one.mp (h.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

private def isqrtSearch (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if Nat.ble (mid * mid) n then isqrtSearch n mid hi fuel
    else isqrtSearch n lo mid fuel

private def notSq (n : ℕ) : Bool :=
  let m5 := n % 5
  if m5 == 2 || m5 == 3 then true
  else
    let m7 := n % 7
    if m7 == 3 || m7 == 5 || m7 == 6 then true
    else
      let m11 := n % 11
      if m11 == 2 || m11 == 6 || m11 == 7 || m11 == 8 || m11 == 10 then true
      else
        let r := isqrtSearch n 0 274877906944 38
        Nat.ble (r * r + 1) n && Nat.ble (n + 1) ((r + 1) * (r + 1))

private def checkPair (c u k : ℕ) : Bool :=
  if u % k != 0 then true
  else
    let y := u / k
    notSq (c * k ^ 8 + y ^ 8) && notSq (c * y ^ 8 + k ^ 8)

private def checkDivs (c u : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkPair c u (k + 1) && checkDivs c u k

private def checkRange (c B lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkDivs c (lo + n) B && checkRange c B lo n

private lemma sq_mod_false {m : ℕ} (hm : 0 < m) (f : ℕ → Bool)
    (hf : ∀ r : Fin m, f (r.1 ^ 2 % m) = false) (v : ℕ) : f (v ^ 2 % m) = false := by
  rw [Nat.pow_mod]
  exact hf ⟨v % m, Nat.mod_lt v hm⟩

private lemma notSq_spec {n v : ℕ} (h : notSq n = true) : v ^ 2 ≠ n := by
  intro hv
  subst hv
  unfold notSq at h
  dsimp only at h
  split at h
  · have := sq_mod_false (by decide : 0 < 5) (fun x => x == 2 || x == 3) (by decide) v
    simp_all
  · split at h
    · have := sq_mod_false (by decide : 0 < 7) (fun x => x == 3 || x == 5 || x == 6) (by decide) v
      simp_all
    · split at h
      · have := sq_mod_false (by decide : 0 < 11)
          (fun x => x == 2 || x == 6 || x == 7 || x == 8 || x == 10) (by decide) v
        simp_all
      · simp only [Bool.and_eq_true, Nat.ble_eq] at h
        set r := isqrtSearch (v ^ 2) 0 274877906944 38
        have hsq : v ^ 2 = v * v := sq v
        by_cases hvr : v ≤ r
        · have : v * v ≤ r * r := Nat.mul_le_mul hvr hvr; omega
        · have hrv : r + 1 ≤ v := by omega
          have : (r + 1) * (r + 1) ≤ v * v := Nat.mul_le_mul hrv hrv; omega

private lemma checkDivs_spec {c u B k : ℕ} (h : checkDivs c u B = true) (hk0 : 0 < k) (hk : k ≤ B) :
    checkPair c u k = true := by
  induction B with
  | zero => omega
  | succ m ih =>
    simp only [checkDivs, Bool.and_eq_true] at h
    by_cases hkm : k = m + 1
    · rw [hkm]; exact h.1
    · exact ih h.2 (by omega)

private lemma checkRange_spec {c B lo len u : ℕ} (h : checkRange c B lo len = true)
    (hlo : lo ≤ u) (hhi : u < lo + len) : checkDivs c u B = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hun : u = lo + n
    · rw [hun]; exact h.1
    · exact ih h.2 (by omega)

private lemma no_sq_of_checkRange {c B lo len u x y w : ℕ}
    (hcheck : checkRange c B lo len = true) (hu0 : 0 < u)
    (hlo : lo ≤ u) (hhi : u < lo + len) (hB : u < (B + 1) ^ 2)
    (hxy : x * y = u) (hw : w ^ 2 = c * x ^ 8 + y ^ 8) : False := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hxy; omega)
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hxy; omega)
  have hdivs := checkRange_spec hcheck hlo hhi
  by_cases hxB : x ≤ B
  · have hp := checkDivs_spec hdivs hx0 hxB
    have hmod : u % x = 0 := by rw [← hxy, Nat.mul_mod_right]
    have hdiv : u / x = y := by rw [← hxy, Nat.mul_div_cancel_left y hx0]
    simp only [checkPair, hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hdiv, Bool.and_eq_true] at hp
    exact notSq_spec hp.1 hw
  · have hyB : y ≤ B := by nlinarith
    have hp := checkDivs_spec hdivs hy0 hyB
    have hmod : u % y = 0 := by rw [← hxy, Nat.mul_mod_left]
    have hdiv : u / y = x := by rw [← hxy, Nat.mul_div_cancel x hy0]
    simp only [checkPair, hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hdiv, Bool.and_eq_true] at hp
    exact notSq_spec hp.2 hw

private lemma odd_sq_mod4 {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  have : n = 2 * (n / 2) + 1 := by omega
  rw [this]
  have : (2 * (n / 2) + 1) ^ 2 = 4 * ((n / 2) ^ 2 + n / 2) + 1 := by ring
  omega

private lemma odd_pow4_mod4 {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 4 = 1 := by
  have h2 := odd_sq_mod4 h
  have : n ^ 4 = (n ^ 2) ^ 2 := by ring
  rw [this, Nat.pow_mod, h2]

private lemma disjunct1_ab {u v t : ℕ} (hv_odd : Odd v) (hv3 : ¬ 3 ∣ v)
    (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (ht_gt : u ^ 4 < t) (hu3 : ¬ 3 ∣ u) (heq : 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) :
    ∃ a b : ℕ, u % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ 0 < b ∧ a * b = t ∧
      a ^ 2 + u ^ 4 = 2 * v ^ 2 ∧ 4 * v ^ 2 = a ^ 2 + 3 * b ^ 2 ∧
      2 * u ^ 4 + a ^ 2 = 3 * b ^ 2 := by
  have hv_mod2 : v % 2 = 1 := Nat.odd_iff.mp hv_odd
  have hu_odd : u % 2 = 1 := by
    by_contra hu_ne
    have hu2 : u = 2 * (u / 2) := by omega
    have ht2 : t = 2 * (t / 2) := by omega
    have hdiv : v ^ 4 = 64 * (u / 2) ^ 8 + 3 * (t / 2) ^ 2 := by
      have : 4 * v ^ 4 = 4 * (64 * (u / 2) ^ 8 + 3 * (t / 2) ^ 2) := by
        calc 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2 := heq
          _ = (2 * (u / 2)) ^ 8 + 3 * (2 * (t / 2)) ^ 2 := by rw [← hu2, ← ht2]
          _ = 4 * (64 * (u / 2) ^ 8 + 3 * (t / 2) ^ 2) := by ring
      omega
    have hv4 : v ^ 4 % 4 = 1 := odd_pow4_mod4 hv_mod2
    have ht' : (t / 2) ^ 2 % 4 = 0 ∨ (t / 2) ^ 2 % 4 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (t / 2) with h | h
      · left
        have h0 : t / 2 = 2 * ((t / 2) / 2) := by omega
        rw [h0]
        have : (2 * ((t / 2) / 2)) ^ 2 = 4 * ((t / 2) / 2) ^ 2 := by ring
        omega
      · right; exact odd_sq_mod4 h
    omega
  have ht_odd : t % 2 = 1 := by omega
  have hu4_lt : u ^ 4 < 2 * v ^ 2 := by
    have ht0 : 0 < t := by omega
    have h1 : (u ^ 4) ^ 2 = u ^ 8 := by ring
    have h2 : (2 * v ^ 2) ^ 2 = 4 * v ^ 4 := by ring
    have hlt : (u ^ 4) ^ 2 < (2 * v ^ 2) ^ 2 := by nlinarith
    nlinarith
  set x := 2 * v ^ 2 - u ^ 4
  set y := 2 * v ^ 2 + u ^ 4
  have hx_add : x + u ^ 4 = 2 * v ^ 2 := Nat.sub_add_cancel (le_of_lt hu4_lt)
  have hxy_mul : x * y = 3 * t ^ 2 := by
    have h1 : x * y + u ^ 8 = (x + u ^ 4) ^ 2 := by dsimp [y]; rw [← hx_add]; ring
    have h2 : (x + u ^ 4) ^ 2 = 4 * v ^ 4 := by rw [hx_add]; ring
    omega
  have hu4_odd : u ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hu_odd]
  have hxy_co : x.Coprime y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := x.gcd y
    have hgx : g ∣ x := Nat.gcd_dvd_left x y
    have hgy : g ∣ y := Nat.gcd_dvd_right x y
    have hg_odd : g % 2 = 1 := by
      have hy_odd : y % 2 = 1 := by dsimp [y]; omega
      by_contra h
      have h2y : 2 ∣ y := (Nat.dvd_of_mod_eq_zero (by omega)).trans hgy
      omega
    have hg2 : g.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)
    have hg4 : g.Coprime 4 := by simpa using hg2.pow_right 2
    have hgv2 : g ∣ v ^ 2 := by
      have hsum : g ∣ 4 * v ^ 2 := by
        have : x + y = 4 * v ^ 2 := by dsimp [y]; omega
        rw [← this]; exact dvd_add hgx hgy
      exact hg4.dvd_of_dvd_mul_left hsum
    have hgu4 : g ∣ u ^ 4 := by
      have hdiff : g ∣ 2 * u ^ 4 := by
        have : x + 2 * u ^ 4 = y := by dsimp [y]; omega
        exact (Nat.dvd_add_right hgx).mp (this.symm ▸ hgy)
      exact hg2.dvd_of_dvd_mul_left hdiff
    have hcop : (u ^ 4).Coprime (v ^ 2) := (huv.pow_left 4).pow_right 2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgu4 hgv2)
  have hy3 : 3 ∣ y := by
    have hv2_3 : v ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have : v % 3 = 1 ∨ v % 3 = 2 := by omega
      rcases this with h | h <;> simp [h]
    have hu4_3 : u ^ 4 % 3 = 1 := by
      rw [Nat.pow_mod]
      have : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases this with h | h <;> simp [h]
    apply Nat.dvd_of_mod_eq_zero
    dsimp [y]
    rw [Nat.add_mod, Nat.mul_mod, hv2_3, hu4_3]
  obtain ⟨y', hy'⟩ := hy3
  have hxy'_mul : x * y' = t ^ 2 := by rw [hy'] at hxy_mul; linarith
  have hxy'_co : x.Coprime y' := (hy' ▸ hxy_co).coprime_mul_left_right
  obtain ⟨a, b, hxa, hy'b, hab⟩ := coprime_mul_eq_pow (by decide : 2 ≠ 0) hxy'_co hxy'_mul
  obtain ⟨ha_odd, hb_odd⟩ := odd_of_mul_odd (hab.symm ▸ ht_odd)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
  refine ⟨a, b, hu_odd, ha_odd, hb_odd, hb0, hab, ?_, ?_, ?_⟩
  · rw [← hxa]; exact hx_add
  · have : x + y = 4 * v ^ 2 := by dsimp [y]; omega
    linarith
  · have : x + 2 * u ^ 4 = y := by dsimp [y]; omega
    linarith

private lemma disjunct1_cd {u v a b : ℕ} (huv : u.Coprime v)
    (ha_odd : a % 2 = 1) (hb_odd : b % 2 = 1) (hb0 : 0 < b)
    (ha_u4 : a ^ 2 + u ^ 4 = 2 * v ^ 2) (h4v2 : 4 * v ^ 2 = a ^ 2 + 3 * b ^ 2) :
    ∃ c d : ℕ, c.Coprime d ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ c * d = b ∧
      4 * (a : ℤ) ^ 2 = (3 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2 := by
  have ha_lt : a < 2 * v := by
    have : a ^ 2 < (2 * v) ^ 2 := by nlinarith
    nlinarith
  set p := 2 * v - a
  set q := 2 * v + a
  have hp_add : p + a = 2 * v := Nat.sub_add_cancel (le_of_lt ha_lt)
  have hpq_mul : p * q = 3 * b ^ 2 := by
    have h1 : p * q + a ^ 2 = (p + a) ^ 2 := by dsimp [q]; rw [← hp_add]; ring
    have h2 : (p + a) ^ 2 = 4 * v ^ 2 := by rw [hp_add]; ring
    omega
  have hpq_co : p.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := p.gcd q
    have hgp : g ∣ p := Nat.gcd_dvd_left p q
    have hgq : g ∣ q := Nat.gcd_dvd_right p q
    have hg_odd : g % 2 = 1 := by
      have hq_odd : q % 2 = 1 := by dsimp [q]; omega
      by_contra h
      have h2q : 2 ∣ q := (Nat.dvd_of_mod_eq_zero (by omega)).trans hgq
      omega
    have hg2 : g.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)
    have hg4 : g.Coprime 4 := by simpa using hg2.pow_right 2
    have hgv : g ∣ v := by
      have hsum : g ∣ 4 * v := by
        have : p + q = 4 * v := by dsimp [q]; omega
        rw [← this]; exact dvd_add hgp hgq
      exact hg4.dvd_of_dvd_mul_left hsum
    have hga : g ∣ a := by
      have hdiff : g ∣ 2 * a := by
        have : p + 2 * a = q := by dsimp [q]; omega
        exact (Nat.dvd_add_right hgp).mp (this.symm ▸ hgq)
      exact hg2.dvd_of_dvd_mul_left hdiff
    have hgu4 : g ∣ u ^ 4 := by
      have h2v2 : g ∣ 2 * v ^ 2 := dvd_mul_of_dvd_right (dvd_pow hgv (by decide)) 2
      have ha2 : g ∣ a ^ 2 := dvd_pow hga (by decide)
      exact (Nat.dvd_add_right ha2).mp (ha_u4.symm ▸ h2v2)
    have hcop : (u ^ 4).Coprime v := huv.pow_left 4
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgu4 hgv)
  have h3pq : 3 ∣ p * q := ⟨b ^ 2, hpq_mul⟩
  have hdiff : p + 2 * a = q := by dsimp [q]; omega
  rcases Nat.prime_three.dvd_mul.mp h3pq with ⟨p', hp'⟩ | ⟨q', hq'⟩
  · have hp'q : p' * q = b ^ 2 := by rw [hp'] at hpq_mul; linarith
    have hp'q_co : p'.Coprime q := (hp' ▸ hpq_co).coprime_mul_left
    obtain ⟨c, d, hc, hd, hcd_eq⟩ := coprime_mul_eq_pow (by decide : 2 ≠ 0) hp'q_co hp'q
    obtain ⟨hc_odd, hd_odd⟩ := odd_of_mul_odd (hcd_eq.symm ▸ hb_odd)
    refine ⟨c, d, coprime_of_sq_coprime (hc ▸ hd ▸ hp'q_co), hc_odd, hd_odd, hcd_eq, ?_⟩
    rw [hp', hc, hd] at hdiff
    have hdiffZ : 3 * (c : ℤ) ^ 2 + 2 * (a : ℤ) = (d : ℤ) ^ 2 := by exact_mod_cast hdiff
    have h2a : 2 * (a : ℤ) = (d : ℤ) ^ 2 - 3 * (c : ℤ) ^ 2 := by linarith
    rw [show 4 * (a : ℤ) ^ 2 = (2 * (a : ℤ)) ^ 2 by ring, h2a]; ring
  · have hpq' : p * q' = b ^ 2 := by rw [hq'] at hpq_mul; linarith
    have hpq'_co : p.Coprime q' := (hq' ▸ hpq_co).coprime_mul_left_right
    obtain ⟨d, c, hd, hc, hdc_eq⟩ := coprime_mul_eq_pow (by decide : 2 ≠ 0) hpq'_co hpq'
    obtain ⟨hd_odd, hc_odd⟩ := odd_of_mul_odd (hdc_eq.symm ▸ hb_odd)
    refine ⟨c, d, (coprime_of_sq_coprime (hd ▸ hc ▸ hpq'_co)).symm, hc_odd, hd_odd,
      mul_comm d c ▸ hdc_eq, ?_⟩
    rw [hq', hd, hc] at hdiff
    have hdiffZ : (d : ℤ) ^ 2 + 2 * (a : ℤ) = 3 * (c : ℤ) ^ 2 := by exact_mod_cast hdiff
    have h2a : 2 * (a : ℤ) = 3 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by linarith
    rw [show 4 * (a : ℤ) ^ 2 = (2 * (a : ℤ)) ^ 2 by ring, h2a]

private lemma disjunct1_Z {u t a b c d : ℕ} (hu0 : 0 < u) (ht_gt : u ^ 4 < t)
    (hu3 : ¬ 3 ∣ u) (hab : a * b = t) (h2u4 : 2 * u ^ 4 + a ^ 2 = 3 * b ^ 2)
    (hcd_co : c.Coprime d) (hc_odd : c % 2 = 1) (hd_odd : d % 2 = 1) (hcdb : c * d = b)
    (ha_cd : 4 * (a : ℤ) ^ 2 = (3 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) :
    ∃ Z : ℕ, 0 < Z ∧ u ^ 4 + 2 * Z ^ 2 = d ^ 4 ∧ d.Coprime u := by
  have h2u4Z : 2 * (u : ℤ) ^ 4 + (a : ℤ) ^ 2 = 3 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by
    have hnat : 2 * u ^ 4 + a ^ 2 = 3 * (c * d) ^ 2 := hcdb.symm ▸ h2u4
    have hZ : (2 * (u : ℤ) ^ 4 + (a : ℤ) ^ 2) = 3 * ((c : ℤ) * (d : ℤ)) ^ 2 := by exact_mod_cast hnat
    linear_combination hZ
  have hid : 16 * (u : ℤ) ^ 4 + 18 * ((c : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2 = 16 * (d : ℤ) ^ 4 := by
    linear_combination 8 * h2u4Z - 2 * ha_cd
  have hk_ex : ∃ k : ℤ, (c : ℤ) ^ 2 - (d : ℤ) ^ 2 = 4 * k := by
    refine ⟨((c / 2 : ℕ) : ℤ) ^ 2 + ((c / 2 : ℕ) : ℤ) - ((d / 2 : ℕ) : ℤ) ^ 2 - ((d / 2 : ℕ) : ℤ), ?_⟩
    have hc1 : (c : ℤ) = 2 * ((c / 2 : ℕ) : ℤ) + 1 := by omega
    have hd1 : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) + 1 := by omega
    rw [hc1, hd1]; ring
  obtain ⟨k, hk⟩ := hk_ex
  set Z : ℕ := (3 * k).natAbs
  have hZ_sq : (Z : ℤ) ^ 2 = 9 * k ^ 2 := by
    dsimp [Z]; rw [Int.natAbs_sq]; ring
  have hduZ_Z : (u : ℤ) ^ 4 + 2 * (Z : ℤ) ^ 2 = (d : ℤ) ^ 4 := by
    have : 16 * ((u : ℤ) ^ 4 + 2 * (Z : ℤ) ^ 2) = 16 * (d : ℤ) ^ 4 := by
      rw [hZ_sq]; linear_combination hid - 18 * ((c : ℤ) ^ 2 - (d : ℤ) ^ 2 + 4 * k) * hk
    linarith
  have hduZ : u ^ 4 + 2 * Z ^ 2 = d ^ 4 := by exact_mod_cast hduZ_Z
  have hZ0 : 0 < Z := by
    by_contra hZ_eq
    have hk0 : k = 0 := by
      have : (3 * k).natAbs = 0 := by omega
      have := Int.natAbs_eq_zero.mp this
      omega
    have hcd_eq : c = d := by
      have : (c : ℤ) ^ 2 = (d : ℤ) ^ 2 := by rw [hk0] at hk; linarith
      have hnat : c ^ 2 = d ^ 2 := by exact_mod_cast this
      nlinarith
    have hc1 : c = 1 := by
      have : c.gcd c = 1 := hcd_eq ▸ hcd_co.gcd_eq_one
      simpa using this
    have hd1 : d = 1 := hcd_eq ▸ hc1
    have hb1 : b = 1 := by rw [← hcdb, hc1, hd1]
    have ha1 : a = 1 := by
      rw [hc1, hd1] at ha_cd
      simp only [Nat.cast_one] at ha_cd
      have : (a : ℤ) ^ 2 = 1 := by linarith
      have hnat : a ^ 2 = 1 := by exact_mod_cast this
      nlinarith
    have ht1 : t = 1 := by rw [← hab, ha1, hb1]
    have hu4_ge : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u hu0
    omega
  have hdu_co : d.Coprime u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set pf := (d.gcd u).minFac
    have hpf : pf.Prime := Nat.minFac_prime hne
    have hpfd : pf ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d u)
    have hpfu : pf ∣ u := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d u)
    have hpf2 : pf ≠ 2 := by intro h; rw [h] at hpfd; omega
    have hpf3 : pf ≠ 3 := by intro h; rw [h] at hpfu; exact hu3 hpfu
    have hpf_2Z2 : pf ∣ 2 * Z ^ 2 := by
      have h1 : pf ∣ u ^ 4 := dvd_pow hpfu (by decide)
      have h2 : pf ∣ d ^ 4 := dvd_pow hpfd (by decide)
      exact (Nat.dvd_add_right h1).mp (hduZ.symm ▸ h2)
    have hpf_Z : pf ∣ Z := by
      rcases hpf.dvd_mul.mp hpf_2Z2 with h2 | hZ2
      · have hle := Nat.le_of_dvd (by decide) h2
        have hge := hpf.two_le
        omega
      · exact hpf.dvd_of_dvd_pow hZ2
    have hZ_eq : Z = 3 * k.natAbs := by dsimp [Z]; rw [Int.natAbs_mul]; rfl
    have hpf_k : pf ∣ k.natAbs := by
      rw [hZ_eq] at hpf_Z
      rcases hpf.dvd_mul.mp hpf_Z with h3 | hk'
      · have hle := Nat.le_of_dvd (by decide) h3
        have hge := hpf.two_le
        omega
      · exact hk'
    have hpf_kZ : (pf : ℤ) ∣ k := Int.natCast_dvd.mpr hpf_k
    have hpf_c2 : (pf : ℤ) ∣ (c : ℤ) ^ 2 := by
      have h1 : (pf : ℤ) ∣ (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := hk ▸ dvd_mul_of_dvd_right hpf_kZ 4
      have h2 : (pf : ℤ) ∣ (d : ℤ) ^ 2 := dvd_pow (Int.natCast_dvd_natCast.mpr hpfd) (by decide)
      have : (c : ℤ) ^ 2 = ((c : ℤ) ^ 2 - (d : ℤ) ^ 2) + (d : ℤ) ^ 2 := by ring
      rw [this]; exact dvd_add h1 h2
    have hpf_c : pf ∣ c := hpf.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast hpf_c2))
    have : pf ∣ 1 := hcd_co.gcd_eq_one ▸ Nat.dvd_gcd hpf_c hpfd
    exact hpf.not_dvd_one this
  exact ⟨Z, hZ0, hduZ, hdu_co⟩

private lemma disjunct1_flt {u d Z : ℕ} (hu_odd : u % 2 = 1) (hd_odd : d % 2 = 1)
    (hZ0 : 0 < Z) (hduZ : u ^ 4 + 2 * Z ^ 2 = d ^ 4) (hdu_co : d.Coprime u) : False := by
  have hu2_lt : u ^ 2 < d ^ 2 := by
    have h1 : (u ^ 2) ^ 2 = u ^ 4 := by ring
    have h2 : (d ^ 2) ^ 2 = d ^ 4 := by ring
    have hlt : (u ^ 2) ^ 2 < (d ^ 2) ^ 2 := by nlinarith
    nlinarith
  set e := d ^ 2 - u ^ 2
  set w := (d ^ 2 + u ^ 2) / 2
  have hd2_4 : d ^ 2 % 4 = 1 := odd_sq_mod4 hd_odd
  have hu2_4 : u ^ 2 % 4 = 1 := odd_sq_mod4 hu_odd
  have h2w : 2 * w = d ^ 2 + u ^ 2 := by dsimp [w]; omega
  have hw_odd : w % 2 = 1 := by omega
  have he_add : e + u ^ 2 = d ^ 2 := Nat.sub_add_cancel (le_of_lt hu2_lt)
  have hew_mul : e * w = Z ^ 2 := by
    have h1 : 2 * (e * w) + u ^ 4 = d ^ 4 := by
      calc 2 * (e * w) + u ^ 4 = e * (2 * w) + u ^ 4 := by ring
        _ = e * (d ^ 2 + u ^ 2) + u ^ 4 := by rw [h2w]
        _ = e * ((e + u ^ 2) + u ^ 2) + u ^ 4 := by rw [← he_add]
        _ = (e + u ^ 2) ^ 2 := by ring
        _ = (d ^ 2) ^ 2 := by rw [he_add]
        _ = d ^ 4 := by ring
    omega
  have hew_co : e.Coprime w := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := e.gcd w
    have hge : g ∣ e := Nat.gcd_dvd_left e w
    have hgw : g ∣ w := Nat.gcd_dvd_right e w
    have hg_odd : g % 2 = 1 := by
      by_contra h
      have h2w' : 2 ∣ w := (Nat.dvd_of_mod_eq_zero (by omega)).trans hgw
      omega
    have hg2 : g.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)
    have hgd2 : g ∣ d ^ 2 := by
      have : g ∣ 2 * d ^ 2 := by
        have hsum : e + 2 * w = 2 * d ^ 2 := by omega
        rw [← hsum]; exact dvd_add hge (dvd_mul_of_dvd_right hgw 2)
      exact hg2.dvd_of_dvd_mul_left this
    have hgu2 : g ∣ u ^ 2 := by
      have : g ∣ 2 * u ^ 2 := by
        have hdiff : e + 2 * u ^ 2 = 2 * w := by omega
        exact (Nat.dvd_add_right hge).mp (hdiff.symm ▸ dvd_mul_of_dvd_right hgw 2)
      exact hg2.dvd_of_dvd_mul_left this
    have hcop : (d ^ 2).Coprime (u ^ 2) := (hdu_co.pow_left 2).pow_right 2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgd2 hgu2)
  obtain ⟨r, s, hre, hsw, hrs⟩ := coprime_mul_eq_pow (by decide : 2 ≠ 0) hew_co hew_mul
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hrs; omega)
  have hru_co : r.Coprime u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := r.gcd u
    have hgr : g ∣ r := Nat.gcd_dvd_left r u
    have hgu : g ∣ u := Nat.gcd_dvd_right r u
    have hgd2 : g ∣ d ^ 2 := by
      have : r ^ 2 + u ^ 2 = d ^ 2 := by rw [← hre]; exact he_add
      rw [← this]; exact dvd_add (dvd_pow hgr (by decide)) (dvd_pow hgu (by decide))
    have hgu2 : g ∣ u ^ 2 := dvd_pow hgu (by decide)
    have hcop : (d ^ 2).Coprime (u ^ 2) := (hdu_co.pow_left 2).pow_right 2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgd2 hgu2)
  have hpyth : PythagoreanTriple (r : ℤ) (u : ℤ) (d : ℤ) := by
    change (r : ℤ) * (r : ℤ) + (u : ℤ) * (u : ℤ) = (d : ℤ) * (d : ℤ)
    have : r * r + u * u = d * d := by
      have h1 : r ^ 2 + u ^ 2 = d ^ 2 := by rw [← hre]; exact he_add
      linarith [sq r, sq u, sq d]
    exact_mod_cast this
  have hgcd_ru : Int.gcd (r : ℤ) (u : ℤ) = 1 := by
    simpa [Int.gcd] using hru_co.gcd_eq_one
  obtain ⟨m, n, hmn, _, _⟩ := hpyth.isPrimitiveClassified_of_coprime hgcd_ru
  rcases hmn with ⟨_, hu_even⟩ | ⟨hr_eq, hu_eq⟩
  · have h2u : (u : ℤ) % 2 = 0 := by rw [hu_even, mul_assoc]; omega
    omega
  · have hm : m ≠ 0 := by intro h; rw [h] at hr_eq; omega
    have hn : n ≠ 0 := by intro h; rw [h] at hr_eq; omega
    have hd2 : (d : ℤ) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
      have h1 : (r : ℤ) ^ 2 + (u : ℤ) ^ 2 = (d : ℤ) ^ 2 := by
        have := hpyth.eq; linarith [sq (r : ℤ), sq (u : ℤ), sq (d : ℤ)]
      rw [hr_eq, hu_eq] at h1
      linarith
    have h2s2 : 2 * (s : ℤ) ^ 2 = (d : ℤ) ^ 2 + (u : ℤ) ^ 2 := by
      have : 2 * s ^ 2 = d ^ 2 + u ^ 2 := by rw [← hsw]; exact h2w
      exact_mod_cast this
    have hfermat : m ^ 4 + n ^ 4 = (s : ℤ) ^ 2 := by
      rw [hd2, hu_eq] at h2s2
      linarith
    exact not_fermat_42 hm hn hfermat

private lemma disjunct1 {u v t : ℕ} (hu0 : 0 < u) (hv_odd : Odd v)
    (hv3 : ¬ 3 ∣ v) (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (ht_gt : u ^ 4 < t) (hu3 : ¬ 3 ∣ u) (heq : 4 * v ^ 4 = u ^ 8 + 3 * t ^ 2) : False := by
  obtain ⟨a, b, hu_odd, ha_odd, hb_odd, hb0, hab, ha_u4, h4v2, h2u4⟩ :=
    disjunct1_ab hv_odd hv3 huv htu ht_gt hu3 heq
  obtain ⟨c, d, hcd_co, hc_odd, hd_odd, hcdb, ha_cd⟩ :=
    disjunct1_cd huv ha_odd hb_odd hb0 ha_u4 h4v2
  obtain ⟨Z, hZ0, hduZ, hdu_co⟩ :=
    disjunct1_Z hu0 ht_gt hu3 hab h2u4 hcd_co hc_odd hd_odd hcdb ha_cd
  exact disjunct1_flt hu_odd hd_odd hZ0 hduZ hdu_co

private lemma no_mixed_3888 {A B v u' : ℕ} (hv : Odd v) (hco : A.Coprime B)
    (hsum : A + B = v ^ 2) (hmul : A * B = 3888 * u' ^ 8) (h2 : 16 ∣ B) (h3 : 243 ∣ A) : False := by
  obtain ⟨A', rfl⟩ := h3
  obtain ⟨B', rfl⟩ := h2
  have hAB' : A' * B' = u' ^ 8 := by linarith
  have hco' : A'.Coprime B' := (hco.coprime_mul_left).coprime_mul_left_right
  obtain ⟨x, _, rfl, _, _⟩ := coprime_mul_eq_pow (by decide : 8 ≠ 0) hco' hAB'
  have hx_odd : x % 2 = 1 := by
    have h2n : ¬ 2 ∣ 243 * x ^ 8 := fun h => by
      have : 2 ∣ (243 * x ^ 8).gcd (16 * B') := Nat.dvd_gcd h (dvd_mul_of_dvd_left (by decide) B')
      rw [hco.gcd_eq_one] at this; omega
    have hpow : x ^ 8 % 2 = 1 := by omega
    rw [Nat.pow_mod] at hpow
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] at hpow ⊢
  have hv2 : v ^ 2 % 4 = 1 := odd_sq_mod4 (Nat.odd_iff.mp hv)
  have hx8 : x ^ 8 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases this with h | h <;> simp [h]
  have hmod : (243 * x ^ 8 + 16 * B') % 4 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hx8]; omega
  omega

private lemma disjunct2_even {B lo2 len2 u v t : ℕ}
    (hcheck2 : checkRange 3888 B lo2 len2 = true)
    (hlo2 : ∀ u', u = 2 * u' → lo2 ≤ u' ∧ u' < lo2 + len2 ∧ u' < (B + 1) ^ 2)
    (hu0 : 0 < u) (hu_ev : u % 2 = 0) (hv_odd : Odd v)
    (hv3 : ¬ 3 ∣ v) (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (heq : 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2) : False := by
  have hv_mod2 : v % 2 = 1 := Nat.odd_iff.mp hv_odd
  set u' := u / 2
  set t' := t / 2
  have hu2 : u = 2 * u' := by omega
  have ht2 : t = 2 * t' := by omega
  have hu'0 : 0 < u' := by omega
  obtain ⟨hlo2', hhi2', hB2'⟩ := hlo2 u' hu2
  have heq' : v ^ 4 = 243 * 64 * u' ^ 8 + t' ^ 2 := by
    have : 4 * v ^ 4 = 4 * (243 * 64 * u' ^ 8 + t' ^ 2) := by
      calc 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2 := heq
        _ = 243 * (2 * u') ^ 8 + (2 * t') ^ 2 := by rw [← hu2, ← ht2]
        _ = 4 * (243 * 64 * u' ^ 8 + t' ^ 2) := by ring
    omega
  have ht'_odd : t' % 2 = 1 := by
    have hv4 : v ^ 4 % 4 = 1 := odd_pow4_mod4 hv_mod2
    by_contra h
    have h0 : t' = 2 * (t' / 2) := by omega
    have : t' ^ 2 % 4 = 0 := by
      rw [h0]
      have : (2 * (t' / 2)) ^ 2 = 4 * (t' / 2) ^ 2 := by ring
      omega
    omega
  have ht'_lt : t' < v ^ 2 := by
    have h1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
    have hu'8 : 0 < u' ^ 8 := pow_pos hu'0 8
    have hlt : t' ^ 2 < (v ^ 2) ^ 2 := by omega
    nlinarith
  have hv2_odd : v ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hv_mod2]
  set D := v ^ 2 - t'
  have hsub : D + t' = v ^ 2 := Nat.sub_add_cancel (le_of_lt ht'_lt)
  set A := D / 2
  set B' := (v ^ 2 + t') / 2
  have h2A : 2 * A = D := by dsimp [A, D]; omega
  have h2B : 2 * B' = D + 2 * t' := by dsimp [B']; omega
  have hAB_sum : A + B' = v ^ 2 := by omega
  have hAB_mul : A * B' = 3888 * u' ^ 8 := by
    have h1 : 4 * (A * B') + t' ^ 2 = v ^ 4 := by
      calc 4 * (A * B') + t' ^ 2 = (2 * A) * (2 * B') + t' ^ 2 := by ring
        _ = D * (D + 2 * t') + t' ^ 2 := by rw [h2A, h2B]
        _ = (D + t') ^ 2 := by ring
        _ = (v ^ 2) ^ 2 := by rw [hsub]
        _ = v ^ 4 := by ring
    omega
  have hAB_co : A.Coprime B' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := A.gcd B'
    have hgv2 : g ∣ v ^ 2 := hAB_sum ▸ dvd_add (Nat.gcd_dvd_left A B') (Nat.gcd_dvd_right A B')
    have hg_odd : g % 2 = 1 := by
      by_contra h
      have : 2 ∣ v ^ 2 := (Nat.dvd_of_mod_eq_zero (by omega)).trans hgv2
      omega
    have hg3 : ¬ 3 ∣ g := fun h => hv3 (Nat.prime_three.dvd_of_dvd_pow (h.trans hgv2))
    have hg16 : g.Coprime 16 := by
      simpa using (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)).pow_right 4
    have hg243 : g.Coprime 243 := by
      simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr hg3).symm.pow_right 5
    have hg3888 : g.Coprime 3888 := by
      simpa using hg16.mul_right hg243
    have hgu'8 : g ∣ u' ^ 8 :=
      hg3888.dvd_of_dvd_mul_left (hAB_mul ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B') B')
    have hu'v : u'.Coprime v := (hu2 ▸ huv).coprime_mul_left
    have hcop : (u' ^ 8).Coprime (v ^ 2) := (hu'v.pow_left 8).pow_right 2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgu'8 hgv2)
  have h16 : 16 ∣ A ∨ 16 ∣ B' := by
    have h16AB : 16 ∣ A * B' := ⟨243 * u' ^ 8, by linarith⟩
    by_cases h2A' : 2 ∣ A
    · left
      have h2B' : ¬ 2 ∣ B' := fun h => by
        have : 2 ∣ A.gcd B' := Nat.dvd_gcd h2A' h
        rw [hAB_co.gcd_eq_one] at this; omega
      have hco16 : B'.Coprime 16 := by
        simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr h2B').symm.pow_right 4
      exact hco16.symm.dvd_of_dvd_mul_right h16AB
    · right
      have hco16 : A.Coprime 16 := by
        simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr h2A').symm.pow_right 4
      exact hco16.symm.dvd_of_dvd_mul_left h16AB
  have h243 : 243 ∣ A ∨ 243 ∣ B' := by
    have h243AB : 243 ∣ A * B' := ⟨16 * u' ^ 8, by linarith⟩
    by_cases h3A' : 3 ∣ A
    · left
      have h3B' : ¬ 3 ∣ B' := fun h => by
        have : 3 ∣ A.gcd B' := Nat.dvd_gcd h3A' h
        rw [hAB_co.gcd_eq_one] at this; omega
      have hco243 : B'.Coprime 243 := by
        simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3B').symm.pow_right 5
      exact hco243.symm.dvd_of_dvd_mul_right h243AB
    · right
      have hco243 : A.Coprime 243 := by
        simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3A').symm.pow_right 5
      exact hco243.symm.dvd_of_dvd_mul_left h243AB
  rcases h16 with h16A | h16B <;> rcases h243 with h243A | h243B
  · have h3888A : 3888 ∣ A := (by decide : Nat.Coprime 16 243).mul_dvd_of_dvd_of_dvd h16A h243A
    obtain ⟨A', hA'⟩ := h3888A
    have hmul' : A' * B' = u' ^ 8 := by rw [hA'] at hAB_mul; linarith
    have hco' : A'.Coprime B' := (hA' ▸ hAB_co).coprime_mul_left
    obtain ⟨x, y, hx, hy, hxy⟩ := coprime_mul_eq_pow (by decide : 8 ≠ 0) hco' hmul'
    exact no_sq_of_checkRange hcheck2 hu'0 hlo2' hhi2' hB2' hxy (by rw [← hAB_sum, hA', hx, hy])
  · exact no_mixed_3888 hv_odd hAB_co.symm (add_comm A B' ▸ hAB_sum)
      (mul_comm A B' ▸ hAB_mul) h16A h243B
  · exact no_mixed_3888 hv_odd hAB_co hAB_sum hAB_mul h16B h243A
  · have h3888B : 3888 ∣ B' := (by decide : Nat.Coprime 16 243).mul_dvd_of_dvd_of_dvd h16B h243B
    obtain ⟨B'', hB''⟩ := h3888B
    have hmul' : A * B'' = u' ^ 8 := by rw [hB''] at hAB_mul; linarith
    have hco' : A.Coprime B'' := (hB'' ▸ hAB_co).coprime_mul_left_right
    obtain ⟨y, x, hy, hx, hyx⟩ := coprime_mul_eq_pow (by decide : 8 ≠ 0) hco' hmul'
    exact no_sq_of_checkRange hcheck2 hu'0 hlo2' hhi2' hB2' (mul_comm y x ▸ hyx)
      (by rw [← hAB_sum, hB'', hx, hy]; ring)

private lemma disjunct2_odd {B lo len u v t : ℕ}
    (hcheck1 : checkRange 243 B lo len = true)
    (hlo : lo ≤ u) (hhi : u < lo + len) (hB : u < (B + 1) ^ 2)
    (hu0 : 0 < u) (hu_odd : u % 2 = 1)
    (hv3 : ¬ 3 ∣ v) (huv : u.Coprime v) (htu : t % 2 = u % 2)
    (heq : 4 * v ^ 4 = 243 * u ^ 8 + t ^ 2) : False := by
  have ht_odd : t % 2 = 1 := by omega
  have ht_lt : t < 2 * v ^ 2 := by
    have h1 : (2 * v ^ 2) ^ 2 = 4 * v ^ 4 := by ring
    have hu8 : 0 < u ^ 8 := pow_pos hu0 8
    have hlt : t ^ 2 < (2 * v ^ 2) ^ 2 := by omega
    nlinarith
  set A := 2 * v ^ 2 - t
  set B' := 2 * v ^ 2 + t
  have hA_add : A + t = 2 * v ^ 2 := Nat.sub_add_cancel (le_of_lt ht_lt)
  have hAB_sum : A + B' = 4 * v ^ 2 := by dsimp [B']; omega
  have hAB_mul : A * B' = 243 * u ^ 8 := by
    have h1 : A * B' + t ^ 2 = (A + t) ^ 2 := by dsimp [B']; rw [← hA_add]; ring
    have h2 : (A + t) ^ 2 = 4 * v ^ 4 := by rw [hA_add]; ring
    omega
  have hAB_co : A.Coprime B' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := A.gcd B'
    have hg_odd : g % 2 = 1 := by
      have hB'_odd : B' % 2 = 1 := by dsimp [B']; omega
      by_contra h
      have : 2 ∣ B' := (Nat.dvd_of_mod_eq_zero (by omega)).trans (Nat.gcd_dvd_right A B')
      omega
    have hg4 : g.Coprime 4 := by
      simpa using (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hg_odd)).pow_right 2
    have hgv2 : g ∣ v ^ 2 :=
      hg4.dvd_of_dvd_mul_left (hAB_sum ▸ dvd_add (Nat.gcd_dvd_left A B') (Nat.gcd_dvd_right A B'))
    have hg3 : ¬ 3 ∣ g := fun h => hv3 (Nat.prime_three.dvd_of_dvd_pow (h.trans hgv2))
    have hg243 : g.Coprime 243 := by
      simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr hg3).symm.pow_right 5
    have hgu8 : g ∣ u ^ 8 :=
      hg243.dvd_of_dvd_mul_left (hAB_mul ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B') B')
    have hcop : (u ^ 8).Coprime (v ^ 2) := (huv.pow_left 8).pow_right 2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgu8 hgv2)
  have h243 : 243 ∣ A ∨ 243 ∣ B' := by
    have h243AB : 243 ∣ A * B' := ⟨u ^ 8, hAB_mul⟩
    by_cases h3A : 3 ∣ A
    · left
      have h3B : ¬ 3 ∣ B' := fun h => by
        have : 3 ∣ A.gcd B' := Nat.dvd_gcd h3A h
        rw [hAB_co.gcd_eq_one] at this; omega
      have hco243 : B'.Coprime 243 := by
        simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3B).symm.pow_right 5
      exact hco243.symm.dvd_of_dvd_mul_right h243AB
    · right
      have hco243 : A.Coprime 243 := by
        simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr h3A).symm.pow_right 5
      exact hco243.symm.dvd_of_dvd_mul_left h243AB
  have h2v : (2 * v) ^ 2 = 4 * v ^ 2 := by ring
  rcases h243 with ⟨A', hA'⟩ | ⟨B'', hB''⟩
  · have hmul' : A' * B' = u ^ 8 := by rw [hA'] at hAB_mul; linarith
    have hco' : A'.Coprime B' := (hA' ▸ hAB_co).coprime_mul_left
    obtain ⟨x, y, hx, hy, hxy⟩ := coprime_mul_eq_pow (by decide : 8 ≠ 0) hco' hmul'
    exact no_sq_of_checkRange hcheck1 hu0 hlo hhi hB hxy (by rw [h2v, ← hAB_sum, hA', hx, hy])
  · have hmul' : A * B'' = u ^ 8 := by rw [hB''] at hAB_mul; linarith
    have hco' : A.Coprime B'' := (hB'' ▸ hAB_co).coprime_mul_left_right
    obtain ⟨y, x, hy, hx, hyx⟩ := coprime_mul_eq_pow (by decide : 8 ≠ 0) hco' hmul'
    exact no_sq_of_checkRange hcheck1 hu0 hlo hhi hB (mul_comm y x ▸ hyx)
      (by rw [h2v, ← hAB_sum, hB'', hx, hy]; ring)

private lemma hcheck1_225 : checkRange 243 17 151 75 = true := by decide
private lemma hcheck1_300 : checkRange 243 17 226 75 = true := by decide
private lemma hcheck2_150 : checkRange 3888 17 76 75 = true := by decide

end BealBranch10H3

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro u v t hu_lo hu_hi _hu_hi2 hu0 _hv0 hv_odd hv3 huv htu h
  rcases h with ⟨ht_gt, hu3, heq⟩ | ⟨_, _, heq⟩
  · exact BealBranch10H3.disjunct1 hu0 hv_odd hv3 huv htu ht_gt hu3 heq
  · rcases Nat.mod_two_eq_zero_or_one u with hu_ev | hu_odd
    · exact BealBranch10H3.disjunct2_even BealBranch10H3.hcheck2_150
        (fun u' hu' => ⟨by omega, by omega, by omega⟩)
        hu0 hu_ev hv_odd hv3 huv htu heq
    · by_cases hmid : u ≤ 225
      · exact BealBranch10H3.disjunct2_odd BealBranch10H3.hcheck1_225
          (by omega) (by omega) (by omega) hu0 hu_odd hv3 huv htu heq
      · exact BealBranch10H3.disjunct2_odd BealBranch10H3.hcheck1_300
          (by omega) (by omega) (by omega) hu0 hu_odd hv3 huv htu heq
