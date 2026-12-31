import OMAReductions.R_oeis_a079390_R1
import Mathlib

-- Reduction oeis-a079390.R1.H2.R3 of step oeis-a079390.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a079390_R1_H2_R3

open OMA.S_oeis_a079390 Finset

/-- A lower bound for primes whose shift survives sieving to its cube root. -/
def H1 : Prop := ∀ n : ℕ, 137 < n →
  let S := (Ico 3 n).filter fun p =>
    p.Prime ∧ n * (n + 2) ^ 2 ≤ (p * (p + 2)) ^ 2
  let R := S.filter fun p => p + 2 < (p + 2).minFac ^ 3
  2 * S.card < n.log2 * R.card

/-- A bilinear upper bound for two prime factors, counting squares once. -/
def H2 : Prop := ∀ n : ℕ, 137 < n →
  let S := (Ico 3 n).filter fun p =>
    p.Prime ∧ n * (n + 2) ^ 2 ≤ (p * (p + 2)) ^ 2
  let B := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧ z.1 * z.2 - 2 ∈ S
  n.log2 * B.card ≤ 2 * S.card

lemma least_of_ordered {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (hle : u ≤ v) :
    (u * v).minFac = u := by
  have h2 := hu.two_le
  have h4 := Nat.mul_le_mul h2 hv.two_le
  have hp := Nat.minFac_prime (by omega : u * v ≠ 1)
  refine le_antisymm (Nat.minFac_le_of_dvd h2 (dvd_mul_right u v)) ?_
  rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with ha | hb
  · exact (Nat.prime_dvd_prime_iff_eq hp hu).mp ha |>.symm.le
  · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hp hv).mp hb).symm.le

lemma factor_shift {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 3) (hc : ¬ x.Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < u ^ 2 ∧ x = u * v := by
  let u := x.minFac
  let v := x / u
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have huv : u ≤ v := Nat.minFac_le_div (by omega) hc
  have hprod : x = u * v := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have hv : v < u ^ 2 := by
    apply (Nat.mul_lt_mul_left hu.pos).mp
    rw [← hprod, ← pow_succ']
    exact hr
  refine ⟨u, v, hu, ?_, huv, hv, hprod⟩
  by_contra hn
  have hv2 := hu.two_le.trans huv
  have hd : v.minFac ∣ x := dvd_trans (Nat.minFac_dvd v) (by
    rw [hprod]
    exact dvd_mul_left _ _)
  have hm : u ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : v ≠ 1)).two_le hd
  exact (not_le_of_gt hv) ((Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

/-- The exact decomposition works for every subset of the window.
    Its two terms have no error from repeated factors or from the sieve boundary. -/
lemma count_shift (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p < n) :
  let R := S.filter fun p => p + 2 < (p + 2).minFac ^ 3
  let B := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧ z.1 * z.2 - 2 ∈ S
  R.card = (S.filter fun p => (p + 2).Prime).card + B.card := by
  intro R B
  have ht : (R.filter fun p => (p + 2).Prime) =
      (S.filter fun p => (p + 2).Prime) := by
    ext p
    simp only [R, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [h.2.minFac_eq]
    have h4 : 4 ≤ (p + 2) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ p + 2 by omega) 2
    rw [pow_succ]
    exact lt_of_lt_of_le (by omega : p + 2 < 4 * (p + 2)) (Nat.mul_le_mul_right _ h4)
  have hb : B.card = (R.filter fun p => ¬ (p + 2).Prime).card := by
    apply card_bij (fun z _ => z.1 * z.2 - 2)
    · rintro ⟨u, v⟩ h
      simp only [B, R, mem_filter] at h ⊢
      obtain ⟨_, hu, hv, hle, hl, hm⟩ := h
      have h4 := Nat.mul_le_mul hu.two_le hv.two_le
      rw [Nat.sub_add_cancel (by omega : 2 ≤ u * v), least_of_ordered hu hv hle]
      exact ⟨⟨hm, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hl hu.pos⟩,
        Nat.not_prime_mul hu.ne_one hv.ne_one⟩
    · rintro ⟨u, v⟩ h ⟨s, t⟩ g he
      simp only [B, mem_filter] at h g
      obtain ⟨_, hu, hv, hle, _⟩ := h
      obtain ⟨_, hs', ht', hle', _⟩ := g
      have h4 := Nat.mul_le_mul hu.two_le hv.two_le
      have h4' := Nat.mul_le_mul hs'.two_le ht'.two_le
      change u * v - 2 = s * t - 2 at he
      have eq : u * v = s * t := by omega
      have e := congrArg Nat.minFac eq
      rw [least_of_ordered hu hv hle, least_of_ordered hs' ht' hle'] at e
      subst s
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hu.pos eq)
    · intro p hp
      simp only [R, mem_filter] at hp
      obtain ⟨⟨hm, hr⟩, hc⟩ := hp
      obtain ⟨u, v, hu, hv, hle, hl, eq⟩ := factor_shift (by omega) hr hc
      have hp' := hs p hm
      have hv' : v ≤ p + 2 := Nat.le_of_dvd (by omega) (eq.symm ▸ dvd_mul_left v u)
      have he : u * v - 2 = p := by omega
      refine ⟨(u, v), ?_, he⟩
      simp only [B, mem_filter, mem_product, mem_Icc, he]
      exact ⟨⟨⟨hu.two_le, by omega⟩, ⟨hv.two_le, by omega⟩⟩, hu, hv, hle, hl, hm⟩
  rw [← ht, hb, card_filter_add_card_filter_not]

/-- The two estimates imply a twin in the whole required range, without
    conditioning the sieve on which endpoint is composite. -/
lemma window (lower : H1) (upper : H2) (n : ℕ) (hn : 137 < n) :
    ∃ p : ℕ, 2 < p ∧ p < n ∧ p.Prime ∧ (p + 2).Prime ∧
      n * (n + 2) ^ 2 ≤ (p * (p + 2)) ^ 2 := by
  let S := (Ico 3 n).filter fun p =>
    p.Prime ∧ n * (n + 2) ^ 2 ≤ (p * (p + 2)) ^ 2
  let R := S.filter fun p => p + 2 < (p + 2).minFac ^ 3
  let B := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1 ^ 2 ∧ z.1 * z.2 - 2 ∈ S
  have hr : 2 * S.card < n.log2 * R.card := lower n hn
  have hb : n.log2 * B.card ≤ 2 * S.card := upper n hn
  have he : R.card = (S.filter fun p => (p + 2).Prime).card + B.card :=
    count_shift n S (fun _ h => (mem_Ico.mp (mem_filter.mp h).1).2)
  have ht : 0 < (S.filter fun p => (p + 2).Prime).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_add] at he
    rw [he] at hr
    exact (not_le_of_gt hr) hb
  obtain ⟨p, hp⟩ := card_pos.mp ht
  simp only [S, mem_filter, mem_Ico] at hp
  exact ⟨p, hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.2, hp.1.2.2⟩

lemma exclude_record (n p : ℕ) (hn : 2 < n) (ho : n % 2 = 1)
    (rec' : ∀ m, 1 ≤ m → m < n → a m < a n)
    (hp : 2 < p) (hlt : p < n) (hu : p.Prime) (hv : (p + 2).Prime)
    (hb : n * (n + 2) ^ 2 ≤ (p * (p + 2)) ^ 2) :
    n.Prime ∧ (n + 2).Prime := by
  have hm := rec' p (by omega) hlt
  have hodd := hu.odd_of_ne_two (by omega)
  have e : (p + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by
    obtain ⟨k, hk⟩ := hodd
    omega)
  have f : (n + 1).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by omega)
  unfold a at hm
  rw [hu.minFac_eq, hv.minFac_eq, e, f, mul_comm p, mul_comm n.minFac, mul_assoc,
    mul_assoc 2 n.minFac] at hm
  have hgt := (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp hm
  have hs := hb.trans_lt (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0))
  rw [mul_pow] at hs
  have hn' : n.Prime := by
    by_contra hc
    exact (not_le_of_gt hs) (Nat.mul_le_mul (Nat.minFac_sq_le_self (by omega) hc)
      (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _))
  refine ⟨hn', ?_⟩
  by_contra hc
  rw [hn'.minFac_eq] at hs
  have h := (Nat.mul_le_mul_left (n ^ 2) (Nat.minFac_sq_le_self (by omega) hc))
  exact (not_le_of_gt hs) (h.trans (by
    calc
      _ = n * (n * (n + 2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))))

lemma cover (n p b : ℕ) (hn : 2 < n) (ho : n % 2 = 1)
    (rec' : ∀ m, 1 ≤ m → m < n → a m < a n)
    (hp : 2 < p) (hlt : p < n) (hu : p.Prime) (hv : (p + 2).Prime)
    (hl : n ≤ b) (hb : b * (b + 2) ^ 2 ≤ (p * (p + 2)) ^ 2) :
    n.Prime ∧ (n + 2).Prime :=
  exclude_record n p hn ho rec' hp hlt hu hv ((Nat.mul_le_mul hl
    (Nat.pow_le_pow_left (Nat.add_le_add_right hl 2) 2)).trans hb)

theorem main : H1 → H2 → OMA.R_oeis_a079390_R1.H2 := by
  intro lower upper n hn ho hrec
  by_cases h : 137 < n
  · obtain ⟨p, hp, hlt, hu, hv, hb⟩ := window lower upper n h
    exact exclude_record n p hn ho hrec hp hlt hu hv hb
  by_cases h59 : 59 < n
  · exact cover n 59 137 hn ho hrec (by decide) h59 (by norm_num) (by norm_num)
      (by omega) (by decide)
  by_cases h29 : 29 < n
  · exact cover n 29 59 hn ho hrec (by decide) h29 (by norm_num) (by norm_num)
      (by omega) (by decide)
  by_cases h17 : 17 < n
  · exact cover n 17 29 hn ho hrec (by decide) h17 (by norm_num) (by norm_num)
      (by omega) (by decide)
  by_cases h11 : 11 < n
  · exact cover n 11 17 hn ho hrec (by decide) h11 (by norm_num) (by norm_num)
      (by omega) (by decide)
  by_cases hsmall : 5 < n ∧ n ≤ 9
  · exact cover n 5 9 hn ho hrec (by decide) hsmall.1 (by norm_num) (by norm_num)
      hsmall.2 (by decide)
  have : n = 3 ∨ n = 5 ∨ n = 11 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a079390_R1_H2_R3
