import OMAStatements.S_oeis_a323712_c2
import Mathlib

/-
Route. Positions are given coordinates in `ZMod M` (even `n`: `M = n + 1`, position `i` gets `i + 1`; odd `n`:
`M = 3 * n`, position `i` gets `3 * i + 1`) in which one shuffle is division by `-2`. Hence `a n` is the order
of `-2` modulo `n + 1` (even `n`) or modulo `3 * n` (odd `n`); this is the route of the earlier proof of
oeis-a323712. Everything else is arithmetic of `(-2) ^ k - 1` in the integers.
-/

namespace OMA.P_oeis_a323712_c2

open OMA.S_oeis_a323712_c2

/-- The order of `-2` modulo `M`. -/
noncomputable def o (M : ℕ) : ℕ := orderOf (-2 : ZMod M)

theorem iter {n M : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → ZMod M) (g : ZMod M)
    (hrel : ∀ i, c (σ i) * g = c i) : ∀ k : ℕ, ∀ i, c ((σ ^ k) i) * g ^ k = c i := by
  intro k
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, ← mul_assoc, ih (σ i), hrel]

theorem pow_one_iff {n M : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → ZMod M) (g : ZMod M)
    (hc : Function.Injective c) (hrel : ∀ i, c (σ i) * g = c i) (t : Fin n) (ht : c t = 1) (k : ℕ) :
    σ ^ k = 1 ↔ g ^ k = 1 := by
  constructor
  · intro h
    have h1 := iter σ c g hrel k t
    rw [h, Equiv.Perm.one_apply, ht, one_mul] at h1
    exact h1
  · intro h
    apply Equiv.ext
    intro i
    have h1 := iter σ c g hrel k i
    rw [h, mul_one] at h1
    rw [Equiv.Perm.one_apply]
    exact hc h1

theorem order_coord {n M : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n → ZMod M) (g : ZMod M)
    (hc : Function.Injective c) (hrel : ∀ i, c (σ i) * g = c i) (t : Fin n) (ht : c t = 1) :
    orderOf σ = orderOf g ∧ orderOf σ ≤ n := by
  have key := pow_one_iff σ c g hc hrel t ht
  have hord : orderOf σ = orderOf g := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, key]; exact pow_orderOf_eq_one g
    · rw [orderOf_dvd_iff_pow_eq_one, ← key]; exact pow_orderOf_eq_one σ
  refine ⟨hord, ?_⟩
  have hinj : Set.InjOn (fun k : ℕ => (σ ^ k) t) (Finset.range (orderOf σ)) := by
    intro x hx y hy hxy
    have hxy' : (σ ^ x) t = (σ ^ y) t := hxy
    have h1 := iter σ c g hrel x t
    have h2 := iter σ c g hrel y t
    rw [ht] at h1 h2
    rw [hxy'] at h1
    have h3 : g ^ x = g ^ y := by
      calc g ^ x = g ^ x * (c ((σ ^ y) t) * g ^ y) := by rw [h2, mul_one]
        _ = (c ((σ ^ y) t) * g ^ x) * g ^ y := by ring
        _ = g ^ y := by rw [h1, one_mul]
    have hx' : x ∈ Set.Iio (orderOf g) := by rw [← hord]; simpa using hx
    have hy' : y ∈ Set.Iio (orderOf g) := by rw [← hord]; simpa using hy
    exact pow_injOn_Iio_orderOf hx' hy' h3
  have h := Finset.card_le_card_of_injOn (fun k : ℕ => (σ ^ k) t) (fun _ _ => Finset.mem_univ _) hinj
  simpa using h

theorem coord_even (n : ℕ) (hn : 1 ≤ n) (hpar : n % 2 = 0) : a n = o (n + 1) ∧ a n ≤ n := by
  refine order_coord (shuf n) (fun i => ((i.val + 1 : ℕ) : ZMod (n + 1))) (-2) ?_ ?_ ⟨0, hn⟩ ?_
  · intro i j h
    have h' : ((i.val + 1 : ℕ) : ZMod (n + 1)) = ((j.val + 1 : ℕ) : ZMod (n + 1)) := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext (by omega)
  · intro i
    show ((newPos n i.val + 1 : ℕ) : ZMod (n + 1)) * (-2) = ((i.val + 1 : ℕ) : ZMod (n + 1))
    have hi := i.isLt
    have he : ∃ e : ℕ, i.val + 1 + 2 * (newPos n i.val + 1) = e * (n + 1) := by
      unfold newPos
      split_ifs
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨e, he⟩ := he
    have h0 : ((i.val + 1 + 2 * (newPos n i.val + 1) : ℕ) : ZMod (n + 1)) = 0 := by
      rw [he, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    push_cast at h0 ⊢
    linear_combination -h0
  · simp

theorem coord_odd (n : ℕ) (hpar : n % 2 = 1) : a n = o (3 * n) ∧ a n ≤ n := by
  have hn : 1 ≤ n := by omega
  refine order_coord (shuf n) (fun i => ((3 * i.val + 1 : ℕ) : ZMod (3 * n))) (-2) ?_ ?_ ⟨0, hn⟩ ?_
  · intro i j h
    have h' : ((3 * i.val + 1 : ℕ) : ZMod (3 * n)) = ((3 * j.val + 1 : ℕ) : ZMod (3 * n)) := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext (by omega)
  · intro i
    show ((3 * newPos n i.val + 1 : ℕ) : ZMod (3 * n)) * (-2) = ((3 * i.val + 1 : ℕ) : ZMod (3 * n))
    have hi := i.isLt
    have he : ∃ e : ℕ, 3 * i.val + 1 + 2 * (3 * newPos n i.val + 1) = e * (3 * n) := by
      unfold newPos
      split_ifs
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    obtain ⟨e, he⟩ := he
    have h0 : ((3 * i.val + 1 + 2 * (3 * newPos n i.val + 1) : ℕ) : ZMod (3 * n)) = 0 := by
      rw [he, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    push_cast at h0 ⊢
    linear_combination -h0
  · simp

theorem a_pos (n : ℕ) : 0 < a n := orderOf_pos _

theorem o_dvd (M k : ℕ) : o M ∣ k ↔ (M : ℤ) ∣ (-2) ^ k - 1 := by
  unfold o
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]

theorem o_self (M : ℕ) : (M : ℤ) ∣ (-2) ^ (o M) - 1 := (o_dvd M (o M)).1 dvd_rfl

theorem o_mono {M N : ℕ} (h : M ∣ N) : o M ∣ o N := by
  rw [o_dvd]
  exact dvd_trans (Int.natCast_dvd_natCast.2 h) (o_self N)

theorem three_dvd (k : ℕ) : (3 : ℤ) ∣ (-2) ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow (-2 : ℤ) 1 k
  rw [one_pow] at h
  exact dvd_trans ⟨-1, by norm_num⟩ h

theorem pow_dvd_of_dvd {M : ℤ} {k : ℕ} (j : ℕ) (h : M ∣ (-2) ^ k - 1) : M ∣ (-2) ^ (k * j) - 1 := by
  have h2 := sub_dvd_pow_sub_pow ((-2 : ℤ) ^ k) 1 j
  rw [one_pow, ← pow_mul] at h2
  exact dvd_trans h h2

theorem o_three_mul (m : ℕ) (h : ¬ 3 ∣ m) : o (3 * m) = o m := by
  apply Nat.dvd_antisymm
  · rw [o_dvd]
    have hc : IsCoprime (3 : ℤ) (m : ℤ) := by
      have := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h)
      simpa using this
    have := hc.mul_dvd (three_dvd (o m)) (o_self m)
    push_cast
    exact this
  · exact o_mono (Dvd.intro_left 3 rfl)

/-- If `M` and `3` divide `X - 1`, then `3 * M` divides `X ^ 3 - 1`. -/
theorem cube {M X : ℤ} (h : M ∣ X - 1) (h3 : (3 : ℤ) ∣ X - 1) : 3 * M ∣ X ^ 3 - 1 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h3
  refine ⟨u * (v * (X + 2) + 1), ?_⟩
  have e : X ^ 3 - 1 = (X - 1) * ((X - 1) * (X + 2) + 3) := by ring
  rw [e]
  nth_rewrite 1 [hu]
  rw [hv]
  ring

theorem a_even (n : ℕ) (hn : 1 ≤ n) (h : n % 2 = 0) : a n = o (n + 1) := (coord_even n hn h).1

theorem a_odd (n : ℕ) (h : n % 2 = 1) : a n = o (3 * n) := (coord_odd n h).1

theorem c1 (n : ℕ) (hn : 1 ≤ n) : a n ≤ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact (coord_even n hn h).2
  · exact (coord_odd n h).2

/-- Euler: for odd `M > 2` the order of `-2` divides `φ(M)`, because `φ(M)` is even. -/
theorem o_tot (M : ℕ) (hodd : M % 2 = 1) (hM : 2 < M) : o M ∣ Nat.totient M := by
  rw [o_dvd, (Nat.totient_even hM).neg_pow]
  have hc : Nat.Coprime 2 M := Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
  obtain ⟨c, hc'⟩ := Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient hc)
  refine ⟨-c, ?_⟩
  push_cast at hc'
  linear_combination -hc'

theorem c2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : a p = a (p - 1) ∧ a p ∣ p - 1 := by
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  have e1 : a p = o p := by rw [a_odd p hodd, o_three_mul p h3]
  have e2 : a (p - 1) = o p := by
    rw [a_even (p - 1) (by omega) (by omega)]
    congr 1
    omega
  refine ⟨by rw [e1, e2], ?_⟩
  rw [e1]
  have h := o_tot p hodd (by omega)
  rwa [Nat.totient_prime hp] at h

theorem c6 (n : ℕ) (hn : 1 ≤ n) : a (2 * n + 1) = 3 * a (2 * n) ∨ a (2 * n + 1) = a (2 * n) := by
  have e1 : a (2 * n + 1) = o (3 * (2 * n + 1)) := a_odd _ (by omega)
  have e2 : a (2 * n) = o (2 * n + 1) := a_even _ (by omega) (by omega)
  have hd : a (2 * n) ∣ a (2 * n + 1) := by
    rw [e1, e2]
    exact o_mono (Dvd.intro_left 3 rfl)
  have hD : a (2 * n + 1) ∣ a (2 * n) * 3 := by
    rw [e1, e2, o_dvd]
    have h := cube (o_self (2 * n + 1)) (three_dvd _)
    rw [← pow_mul] at h
    have h3 : ((3 * (2 * n + 1) : ℕ) : ℤ) = 3 * ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h3]
    exact h
  obtain ⟨j, hj⟩ := hd
  rw [hj] at hD ⊢
  have hj3 : j ∣ 3 := Nat.dvd_of_mul_dvd_mul_left (a_pos (2 * n)) hD
  rcases (Nat.dvd_prime Nat.prime_three).1 hj3 with h | h
  · right; rw [h, mul_one]
  · left; rw [h, mul_comm]

/-- `3 ^ (e + 1)` divides `(-2) ^ (3 ^ e) - 1`. -/
theorem lift (e : ℕ) : (3 ^ (e + 1) : ℤ) ∣ (-2) ^ (3 ^ e) - 1 := by
  induction e with
  | zero => exact ⟨-1, by norm_num⟩
  | succ e ih =>
    have h := cube ih (three_dvd _)
    rw [show (3 : ℤ) ^ (e + 1 + 1) = 3 * 3 ^ (e + 1) from pow_succ' _ _,
      show 3 ^ (e + 1) = 3 ^ e * 3 from pow_succ _ _, pow_mul]
    exact h

/-- and `3 ^ (e + 2)` does not. -/
theorem lift_exact (e : ℕ) : ¬ (3 ^ (e + 2) : ℤ) ∣ (-2) ^ (3 ^ e) - 1 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    intro h
    apply ih
    obtain ⟨v, hv⟩ := three_dvd (3 ^ e)
    have hX : ((-2 : ℤ) ^ (3 ^ (e + 1))) - 1
        = 3 * (((-2) ^ (3 ^ e) - 1) * (1 + 3 * (v * (v + 1)))) := by
      rw [pow_succ 3 e, pow_mul]
      have e1 : ∀ X : ℤ, X ^ 3 - 1 = (X - 1) * ((X - 1) * (X - 1 + 3) + 3) := by intro X; ring
      rw [e1, hv]
      ring
    rw [hX, show (3 : ℤ) ^ (e + 1 + 2) = 3 * 3 ^ (e + 2) from pow_succ' _ _] at h
    have h2 : (3 : ℤ) ^ (e + 2) ∣ ((-2) ^ (3 ^ e) - 1) * (1 + 3 * (v * (v + 1))) :=
      (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).1 h
    have hc : IsCoprime ((3 : ℤ) ^ (e + 2)) (1 + 3 * (v * (v + 1))) :=
      IsCoprime.pow_left ⟨-(v * (v + 1)), 1, by ring⟩
    exact hc.dvd_of_dvd_mul_right h2

theorem c5b (i : ℕ) : a (3 ^ i) = 3 ^ i := by
  have hodd : 3 ^ i % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide : Odd 3))
  rw [a_odd _ hodd, ← pow_succ']
  have h1 : o (3 ^ (i + 1)) ∣ 3 ^ i := by
    rw [o_dvd]
    push_cast
    exact lift i
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h1
  rcases Nat.lt_or_ge j i with hlt | hge
  · exfalso
    have h2 := o_self (3 ^ (i + 1))
    rw [hj'] at h2
    push_cast at h2
    apply lift_exact j
    exact dvd_trans (pow_dvd_pow 3 (by omega)) h2
  · rw [hj']
    congr 1
    omega

theorem c5a (n : ℕ) (hn : 1 ≤ n) (han : a n = n) :
    (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ n = p - 1) ∨ ∃ i : ℕ, n = 3 ^ i := by
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · left
    have h1 := o_tot (n + 1) (by omega) (by omega)
    rw [← a_even n hn hpar, han] at h1
    have h2 := Nat.totient_lt (n + 1) (by omega)
    have h3 := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) h1
    have h4 : Nat.totient (n + 1) = n + 1 - 1 := by omega
    exact ⟨n + 1, (Nat.totient_eq_iff_prime (by omega)).1 h4, by omega, by omega⟩
  · right
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by norm_num)
    by_cases hm1 : m = 1
    · exact ⟨e, by rw [hnm, hm1, mul_one]⟩
    · exfalso
      have hmodd : m % 2 = 1 := by
        by_contra hc
        have h2 : 2 ∣ m := by omega
        have h3 : 2 ∣ n := by rw [hnm]; exact Dvd.dvd.mul_left h2 _
        omega
      have hm2 : 2 < m := by omega
      have hkey : o (3 * n) ∣ 3 ^ e * Nat.totient m := by
        rw [o_dvd]
        have h1 : (3 ^ (e + 1) : ℤ) ∣ (-2) ^ (3 ^ e * Nat.totient m) - 1 :=
          pow_dvd_of_dvd (Nat.totient m) (lift e)
        have h2 : (m : ℤ) ∣ (-2) ^ (3 ^ e * Nat.totient m) - 1 := by
          rw [mul_comm]
          exact pow_dvd_of_dvd (3 ^ e) ((o_dvd m _).1 (o_tot m hmodd hm2))
        have hc : IsCoprime ((3 : ℤ) ^ (e + 1)) (m : ℤ) := by
          apply IsCoprime.pow_left
          have := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm)
          simpa using this
        have h3 := hc.mul_dvd h1 h2
        have e3 : ((3 * n : ℕ) : ℤ) = 3 ^ (e + 1) * m := by rw [hnm]; push_cast; ring
        rw [e3]
        exact h3
      rw [← a_odd n hpar, han] at hkey
      have hφ := Nat.totient_lt m (by omega)
      have hpos : 0 < 3 ^ e * Nat.totient m :=
        Nat.mul_pos (by positivity) (Nat.totient_pos.2 (by omega))
      have h5 := Nat.le_of_dvd hpos hkey
      have h6 : 3 ^ e * Nat.totient m < 3 ^ e * m := mul_lt_mul_of_pos_left hφ (by positivity)
      omega

/-- For a Mersenne prime `p = 2 ^ q - 1` with `q` an odd prime, `p ∣ (-2) ^ k - 1` forces `2 * q ∣ k`. -/
theorem mersenne_order (p q : ℕ) (hp : p.Prime) (hqp : q.Prime) (hq : q % 2 = 1) (h2q : 2 ^ q = p + 1)
    (hp3 : 3 ≤ p) (k : ℕ) (hk : (p : ℤ) ∣ (-2) ^ k - 1) : 2 * q ∣ k := by
  have := Fact.mk hp
  have := Fact.mk hqp
  have two_q : (2 : ZMod p) ^ q = 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) h2q
    push_cast at h
    rw [h]
    simp
  have two_ne : (2 : ZMod p) ≠ 1 := by
    intro h
    have h1 : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero h1
  have ord2 : orderOf (2 : ZMod p) = q := orderOf_eq_prime two_q two_ne
  have hk1 : (-2 : ZMod p) ^ k = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hk
    push_cast at h
    exact sub_eq_zero.1 h
  have hk2 : (2 : ZMod p) ^ (2 * k) = 1 := by
    have h : (2 : ZMod p) ^ (2 * k) = ((-2) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    rw [h, hk1, one_pow]
  have hc2 : Nat.Coprime q 2 := (Nat.coprime_primes hqp Nat.prime_two).2 (by omega)
  have hqk : q ∣ k := by
    have h := orderOf_dvd_of_pow_eq_one hk2
    rw [ord2] at h
    exact hc2.dvd_of_dvd_mul_left h
  have hkev : 2 ∣ k := by
    by_contra hodd
    obtain ⟨s, hs⟩ := hqk
    have h1 : (2 : ZMod p) ^ k = 1 := by rw [hs, pow_mul, two_q, one_pow]
    have hneg : (-2 : ZMod p) ^ k = -1 := by
      rw [Odd.neg_pow (Nat.odd_iff.2 (by omega)), h1]
    rw [hneg] at hk1
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -hk1
    rw [ZMod.natCast_eq_zero_iff] at h20
    have := Nat.le_of_dvd (by norm_num) h20
    omega
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc2.symm hkev hqk

theorem c4 (p q : ℕ) (hp : p.Prime) (hpq : p = 2 ^ q - 1) (h31 : 31 ≤ p) :
    a (p * ((p + 2) / 3)) = a (p * ((p + 2) / 3) - 1) ∧ a (p * ((p + 2) / 3)) ∣ p * ((p + 2) / 3) - 1 := by
  have hq1 : q ≠ 1 := by
    rintro rfl
    norm_num at hpq
    omega
  have hqp : q.Prime := (Nat.prime_of_pow_sub_one_prime hq1 (hpq ▸ hp)).2
  have hq5 : 5 ≤ q := by
    by_contra hc
    have h : 2 ^ q ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h
    omega
  have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h <;> omega
  have h2q : 2 ^ q = p + 1 := by
    have : 0 < 2 ^ q := by positivity
    omega
  have h3 : 3 ∣ 2 ^ q + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.2 hqodd)
    simpa using h
  obtain ⟨r, hr⟩ := h3
  have hr' : (p + 2) / 3 = r := by omega
  rw [hr']
  have hpodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hrodd : r % 2 = 1 := by omega
  have hNodd : (p * r) % 2 = 1 := by rw [Nat.mul_mod, hpodd, hrodd]
  have hN1 : 31 ≤ p * r := le_trans h31 (Nat.le_mul_of_pos_right p (by omega))
  have e1 : a (p * r) = o (3 * (p * r)) := a_odd _ hNodd
  have e2 : a (p * r - 1) = o (p * r) := by
    rw [a_even (p * r - 1) (by omega) (by omega)]
    congr 1
    omega
  have hpZ : (p : ℤ) = 2 ^ q - 1 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) h2q
    push_cast at h
    linarith
  have hrZ : (3 : ℤ) * r = 2 ^ q + 1 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hr
    push_cast at h
    linarith
  have hA : o (3 * (p * r)) ∣ 2 * q := by
    rw [o_dvd]
    have h4 : (4 : ℤ) ^ q = (2 ^ q) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h : ((-2 : ℤ)) ^ (2 * q) - 1 = ((3 * (p * r) : ℕ) : ℤ) := by
      rw [pow_mul]
      norm_num
      linear_combination h4 - (3 * (r : ℤ)) * hpZ - (2 ^ q - 1) * hrZ
    rw [h]
  have hmono : o (p * r) ∣ o (3 * (p * r)) := o_mono (Dvd.intro_left 3 rfl)
  have hB : 2 * q ∣ o (p * r) :=
    mersenne_order p q hp hqp hqodd h2q (by omega) _
      (dvd_trans (Int.natCast_dvd_natCast.2 (Dvd.intro r rfl)) (o_self (p * r)))
  have ho1 : o (p * r) = 2 * q := Nat.dvd_antisymm (dvd_trans hmono hA) hB
  have ho3 : o (3 * (p * r)) = 2 * q := Nat.dvd_antisymm hA (dvd_trans hB hmono)
  refine ⟨by rw [e1, e2, ho1, ho3], ?_⟩
  rw [e1, ho3]
  have hc2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).2 (by omega)
  have hc4 : Nat.Coprime (2 ^ 2) q := Nat.Coprime.pow_left 2 hc2
  have hfer := Nat.ModEq.pow_totient hc4
  rw [Nat.totient_prime hqp] at hfer
  have hT1 : 1 ≤ (2 ^ 2) ^ (q - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hqT : q ∣ (2 ^ 2) ^ (q - 1) - 1 := (Nat.modEq_iff_dvd' hT1).1 hfer.symm
  have hu : (p + 1) * (p + 1) = 4 * (2 ^ 2) ^ (q - 1) := by
    rw [← h2q, ← pow_mul]
    have h : 2 * (q - 1) = q + q - 2 := by omega
    rw [h, ← pow_add]
    have h' : q + q = (q + q - 2) + 2 := by omega
    nth_rewrite 1 [h']
    rw [pow_add]
    ring
  have h3N : 3 * (p * r) = p * (p + 2) := by
    have h : 3 * r = p + 2 := by omega
    calc 3 * (p * r) = p * (3 * r) := by ring
      _ = p * (p + 2) := by rw [h]
  have h5 : p * (p + 2) + 1 = (p + 1) * (p + 1) := by ring
  have h6 : 3 * (p * r - 1) = 4 * ((2 ^ 2) ^ (q - 1) - 1) := by omega
  have h7 : q ∣ 3 * (p * r - 1) := by rw [h6]; exact Dvd.dvd.mul_left hqT 4
  have hc3 : Nat.Coprime q 3 := (Nat.coprime_primes hqp Nat.prime_three).2 (by omega)
  have h8 : q ∣ p * r - 1 := hc3.dvd_of_dvd_mul_left h7
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc2 (by omega) h8

theorem c4n : ¬ (a 21 ∣ 20) := by
  rw [a_odd 21 (by norm_num)]
  intro h
  have h6 : o (3 * 21) ∣ 6 := by
    rw [o_dvd]
    norm_num
  have h2 : o (3 * 21) ∣ Nat.gcd 20 6 := Nat.dvd_gcd h h6
  have h2' : o (3 * 21) ∣ 2 := by
    norm_num at h2
    exact h2
  rw [o_dvd] at h2'
  norm_num at h2'

theorem c3 : (a 341 = a 340 ∧ a 341 ∣ 340) ∧ (a 22369621 = a 22369620 ∧ a 22369621 ∣ 22369620) := by
  have h1 := c4 31 5 (by norm_num) (by norm_num) (by norm_num)
  have h2 := c4 8191 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end OMA.P_oeis_a323712_c2

open OMA.P_oeis_a323712_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a323712_c2.main :=
  ⟨c1, c2, c3, ⟨c4, c4n⟩, ⟨c5a, c5b⟩, c6⟩
