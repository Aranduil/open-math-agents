import OMAReductions.R_oeis_a188672_R1_H2_R1_H2_R1

/-!
For an odd exponent a, write 2n+1 = 3^a. If every open interval has
a prime power, the intervals of lengths 3 and 9 force successively
a+1 = 2^k and k = 2^l (after ruling out odd k using length 5).
The classes of l modulo 12 then give obstructions at lengths 4, 5, 7, 8.

We use the repunit and modular arithmetic lemmas of the parent reduction.
-/

namespace OMA.OddExponentWindow
open OMA.R_oeis_a188672_R1_H2_R1_H2_R1

private lemma growth (x t : ℕ) (hx : 9 ≤ x) (ht : 2 ≤ t) :
    2 * ((x+1)*t) < x^t := by
  induction t, ht using Nat.le_induction with
  | base => nlinarith
  | succ t ht ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (x^t) hx
    nlinarith

/-- An odd multiplier of the exponent would give too large a prime
power for the valuation of the sum. -/
private lemma twoExponent {b q : ℕ} (hb : 0 < b) (he : b%2 = 0)
    (hq : IsPrimePow q) (h : 3^b+1 = 2*q) : ∃ k, b = 2^k := by
  obtain ⟨k,t,ht,bt⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hk : 0 < k := by
    by_contra! h0
    have eq : b = t := by simpa [show k = 0 by omega] using bt
    exact ht.not_two_dvd_nat (eq ▸ Nat.dvd_of_mod_eq_zero he)
  refine ⟨k, ?_⟩
  by_cases h1 : t = 1
  · simpa [h1] using bt
  have ht2 : 2 ≤ t := by have := ht.pos; omega
  let x := 3^(2^k)
  have hx : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 2 ≤ 2^k from
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk)
  have hx4 : x % 4 = 1 := by
    apply compose 3 (2^k) 2 0 4 1 _ (by decide) (by decide)
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk.ne')
  have hxt : x^t+1 = 2*q := by simpa only [x, ← pow_mul, ← bt] using h
  have hdiv := ht.nat_add_dvd_pow_add_pow x 1
  rw [one_pow, hxt] at hdiv
  have hd : (x+1)/2 ∣ q := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rwa [show 2*((x+1)/2)=x+1 by omega]
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show (x+1)/2 ≠ 1 by omega)
  have hpo : Odd p := hp.odd_of_ne_two (by
    intro h2
    rw [h2] at hpd
    omega)
  have hp1 : p ∣ x+1 := by
    rw [show x+1 = (x+1)/2 * 2 by omega]
    exact dvd_mul_of_dvd_left hpd _
  have hpx : ¬ p ∣ x := fun hx' => hp.not_dvd_one
    ((Nat.dvd_add_iff_right hx').mpr hp1)
  obtain ⟨e,_,heq⟩ := extract hp hq (hpd.trans hd)
  have hval := Nat.emultiplicity_pow_add_pow hp hpo hp1 hpx ht
  rw [one_pow, hxt, ← emultiplicity_mul hp.prime] at hval
  have hsmall : q ∣ (x+1)*t := by
    rw [← heq, pow_dvd_iff_le_emultiplicity, ← hval, ← pow_dvd_iff_le_emultiplicity]
    exact heq ▸ dvd_mul_left _ _
  have := Nat.le_of_dvd (by positivity) hsmall
  have := growth x t hx ht2
  omega

private lemma cycle {x i b t m r : ℕ} (hi : b ≤ i)
    (h : i % t = b % t) (h0 : x^b % m = r) (h1 : x^(b+t) % m = r) :
    x^i % m = r := by
  have hd : t ∣ i-b := (Nat.modEq_iff_dvd' hi).mp (show Nat.ModEq t b i from h.symm)
  obtain ⟨k,hk⟩ := hd
  rw [show i = b + t*k by omega]
  exact repeatPower x b t m r h0 h1 k

private lemma block {q : ℕ} (p m b t r : ℕ)
    (hp : p.Prime) (hd : q % p = 0) (hr : q % m = r)
    (hb : 1 ≤ b) (ht : 0 < t) (hs : p^(b+t) % m = p^b % m)
    (hn : ∀ i : Fin (b+t), 0 < i.val → p^i.val % m ≠ r) :
    ¬ IsPrimePow q := by
  intro h
  obtain ⟨e,he,heq⟩ := extract hp h (Nat.dvd_of_mod_eq_zero hd)
  rw [← heq] at hr
  by_cases hlt : e < b
  · exact hn ⟨e,by omega⟩ he hr
  let j := b + (e-b)%t
  have hj : j < b+t := Nat.add_lt_add_left (Nat.mod_lt _ ht) _
  have hje : j ≤ e := by
    unfold j
    have := Nat.mod_le (e-b) t
    omega
  have hjm : e%t=j%t := by
    unfold j
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (by omega : b ≤ e)]
  have hjcycle : p^(j+t)%m = p^j%m := by
    unfold j
    rw [Nat.add_right_comm, pow_add _ (b+t), Nat.mul_mod, hs, ← Nat.mul_mod, ← pow_add]
  exact hn ⟨j,hj⟩ (show 0 < j by unfold j; omega)
    ((cycle hje hjm rfl hjcycle).symm.trans hr)

private lemma affine {n m u : ℕ} (r j : ℕ) (hu : n % m = u) :
    (r*n+j)%m = (r*u+j)%m := by
  subst u
  rw [Nat.add_mod, Nat.add_mod (r * (n%m)), Nat.mul_mod, Nat.mul_mod r (n%m), Nat.mod_mod]


set_option maxHeartbeats 1800000 in
private lemma nine {n a k : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hm : k % 2 = 0)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    (2^k+1).Prime := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 4) (t := 1) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 4) (t := 1) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha5 : 3^a % 10 = 7 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn5 : n % 5 = 3 := by clear * - hx ha5; omega
  have hk6 : 2^k % 6 = 4 :=
    cycle (b := 4) (t := 2) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 13 :=
    cycle (b := 3) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 6 := by clear * - hx ha7; omega
  have ha9 : 3^a % 18 = 9 :=
    cycle (b := 2) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn9 : n % 9 = 4 := by clear * - hx ha9; omega
  have hk24 : 2^k % 24 = 16 :=
    cycle (b := 4) (t := 2) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha208 : 3^a % 416 = 235 :=
    cycle (b := 15) (t := 24) (by clear * - ha he hk24; omega)
      (by clear * - ha he hk24; omega) (by decide +kernel) (by decide +kernel)
  have hn208 : n % 208 = 117 := by clear * - hx ha208; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 9 (by decide)
  interval_cases j
  · exfalso
    exact block 2 7 1 3 6 (by norm_num)
      (affine 9 1 hn2) (affine 9 1 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exfalso
    exact block 7 3 1 1 2 (by norm_num)
      (affine 9 2 hn7) (affine 9 2 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exfalso
    exact block 2 3 1 2 0 (by norm_num)
      (affine 9 3 hn2) (affine 9 3 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · obtain ⟨p,e,pp,_,hpe⟩ := (isPrimePow_nat_iff _).mp hp
    rw [← he, Nat.add_assoc, show (1:ℕ)+1=2 by decide]
    apply repunit_prime (by omega) pp (k := e)
    rw [pow_add, ← hx]
    clear * - hpe
    omega
  · exfalso
    exact block 2 7 1 3 3 (by norm_num)
      (affine 9 5 hn2) (affine 9 5 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exfalso
    exact block 3 9 2 1 6 (by norm_num)
      (affine 9 6 hn3) (affine 9 6 hn9)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exfalso
    exact block 2 7 1 3 5 (by norm_num)
      (affine 9 7 hn2) (affine 9 7 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exfalso
    exact block 5 208 1 4 21 (by norm_num)
      (affine 9 8 hn5) (affine 9 8 hn208)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma oddK {n a k : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hm : k % 2 = 1)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 5) (t := 1) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have hk6 : 2^k % 6 = 2 :=
    cycle (b := 5) (t := 2) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 3 :=
    cycle (b := 1) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 1 := by clear * - hx ha7; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 5) (t := 1) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha8 : 3^a % 16 = 11 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn8 : n % 8 = 5 := by clear * - hx ha8; omega
  have hk8 : 2^k % 8 = 0 :=
    cycle (b := 5) (t := 1) (by clear * - hk hm; omega)
      (by clear * - hk hm; omega) (by decide +kernel) (by decide +kernel)
  have ha16 : 3^a % 32 = 11 :=
    cycle (b := 7) (t := 8) (by clear * - ha he hk8; omega)
      (by clear * - ha he hk8; omega) (by decide +kernel) (by decide +kernel)
  have hn16 : n % 16 = 5 := by clear * - hx ha16; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 5 (by decide)
  interval_cases j
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 5 1 hn2) (affine 5 1 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 7 8 1 2 3 (by norm_num)
      (affine 5 2 hn7) (affine 5 2 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 16 4 1 12 (by norm_num)
      (affine 5 3 hn2) (affine 5 3 hn16)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3 8 1 2 5 (by norm_num)
      (affine 5 4 hn3) (affine 5 4 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma evenL {n a k l : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hl : k = 2^l) (hlb : 2 ≤ l) (hm : l % 2 = 0)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 1) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have ha4 : 3^a % 8 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn4 : n % 4 = 1 := by clear * - hx ha4; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 2) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha5 : 3^a % 10 = 7 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn5 : n % 5 = 3 := by clear * - hx ha5; omega
  have hl6 : 2^l % 6 = 4 :=
    cycle (b := 2) (t := 2) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk42 : 2^k % 42 = 16 :=
    cycle (b := 4) (t := 6) (by clear * - hk hl hl6; omega)
      (by clear * - hk hl hl6; omega) (by decide +kernel) (by decide +kernel)
  have ha43 : 3^a % 86 = 65 :=
    cycle (b := 15) (t := 42) (by clear * - ha he hk42; omega)
      (by clear * - ha he hk42; omega) (by decide +kernel) (by decide +kernel)
  have hn43 : n % 43 = 32 := by clear * - hx ha43; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 4 (by decide)
  interval_cases j
  · exact block 43 3 1 1 2 (by norm_num)
      (affine 4 1 hn43) (affine 4 1 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 4 2 hn2) (affine 4 2 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 5 4 1 1 3 (by norm_num)
      (affine 4 3 hn5) (affine 4 3 hn4)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma oneFour {n a k l : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hl : k = 2^l) (hlb : 5 ≤ l) (hm : l % 4 = 1)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 1) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have hl2 : 2^l % 2 = 0 :=
    cycle (b := 5) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk6 : 2^k % 6 = 4 :=
    cycle (b := 2) (t := 2) (by clear * - hk hl hl2; omega)
      (by clear * - hk hl hl2; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 13 :=
    cycle (b := 3) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 6 := by clear * - hx ha7; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 2) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha8 : 3^a % 16 = 11 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn8 : n % 8 = 5 := by clear * - hx ha8; omega
  have hl4 : 2^l % 4 = 0 :=
    cycle (b := 5) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk5 : 2^k % 5 = 1 :=
    cycle (b := 0) (t := 4) (by clear * - hk hl hl4; omega)
      (by clear * - hk hl hl4; omega) (by decide +kernel) (by decide +kernel)
  have ha11 : 3^a % 22 = 1 :=
    cycle (b := 0) (t := 5) (by clear * - ha he hk5; omega)
      (by clear * - ha he hk5; omega) (by decide +kernel) (by decide +kernel)
  have hn11 : n % 11 = 0 := by clear * - hx ha11; omega
  have hl10 : 2^l % 10 = 2 :=
    cycle (b := 5) (t := 4) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk22 : 2^k % 22 = 4 :=
    cycle (b := 2) (t := 10) (by clear * - hk hl hl10; omega)
      (by clear * - hk hl hl10; omega) (by decide +kernel) (by decide +kernel)
  have ha67 : 3^a % 134 = 27 :=
    cycle (b := 3) (t := 22) (by clear * - ha he hk22; omega)
      (by clear * - ha he hk22; omega) (by decide +kernel) (by decide +kernel)
  have hn67 : n % 67 = 13 := by clear * - hx ha67; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 5 (by decide)
  interval_cases j
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 5 1 hn2) (affine 5 1 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 67 11 1 1 2 (by norm_num)
      (affine 5 2 hn67) (affine 5 2 hn11)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 7 1 3 5 (by norm_num)
      (affine 5 3 hn2) (affine 5 3 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3 8 1 2 5 (by norm_num)
      (affine 5 4 hn3) (affine 5 4 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma threeTwelve {n a k l : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hl : k = 2^l) (hlb : 3 ≤ l) (hm : l % 12 = 3)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 1) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have ha4 : 3^a % 8 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn4 : n % 4 = 1 := by clear * - hx ha4; omega
  have hl2 : 2^l % 2 = 0 :=
    cycle (b := 3) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk6 : 2^k % 6 = 4 :=
    cycle (b := 2) (t := 2) (by clear * - hk hl hl2; omega)
      (by clear * - hk hl hl2; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 13 :=
    cycle (b := 3) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 6 := by clear * - hx ha7; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 2) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha8 : 3^a % 16 = 11 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn8 : n % 8 = 5 := by clear * - hx ha8; omega
  have hl140 : 2^l % 140 = 8 :=
    cycle (b := 3) (t := 12) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk2130 : 2^k % 2130 = 256 :=
    cycle (b := 8) (t := 140) (by clear * - hk hl hl140; omega)
      (by clear * - hk hl hl140; omega) (by decide +kernel) (by decide +kernel)
  have ha4261 : 3^a % 8522 = 3409 :=
    cycle (b := 255) (t := 2130) (by clear * - ha he hk2130; omega)
      (by clear * - ha he hk2130; omega) (by decide +kernel) (by decide +kernel)
  have hn4261 : n % 4261 = 1704 := by clear * - hx ha4261; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 5 (by decide)
  interval_cases j
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 5 1 hn2) (affine 5 1 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 4261 4 1 1 3 (by norm_num)
      (affine 5 2 hn4261) (affine 5 2 hn4)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 7 1 3 5 (by norm_num)
      (affine 5 3 hn2) (affine 5 3 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3 8 1 2 5 (by norm_num)
      (affine 5 4 hn3) (affine 5 4 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma sevenTwelve {n a k l : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hl : k = 2^l) (hlb : 7 ≤ l) (hm : l % 12 = 7)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 1) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have hl2 : 2^l % 2 = 0 :=
    cycle (b := 7) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk6 : 2^k % 6 = 4 :=
    cycle (b := 2) (t := 2) (by clear * - hk hl hl2; omega)
      (by clear * - hk hl hl2; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 13 :=
    cycle (b := 3) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 6 := by clear * - hx ha7; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 2) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha8 : 3^a % 16 = 11 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn8 : n % 8 = 5 := by clear * - hx ha8; omega
  have ha9 : 3^a % 18 = 9 :=
    cycle (b := 2) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn9 : n % 9 = 4 := by clear * - hx ha9; omega
  have hl4 : 2^l % 4 = 0 :=
    cycle (b := 7) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk5 : 2^k % 5 = 1 :=
    cycle (b := 0) (t := 4) (by clear * - hk hl hl4; omega)
      (by clear * - hk hl hl4; omega) (by decide +kernel) (by decide +kernel)
  have ha11 : 3^a % 22 = 1 :=
    cycle (b := 0) (t := 5) (by clear * - ha he hk5; omega)
      (by clear * - ha he hk5; omega) (by decide +kernel) (by decide +kernel)
  have hn11 : n % 11 = 0 := by clear * - hx ha11; omega
  have ha12 : 3^a % 24 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn12 : n % 12 = 1 := by clear * - hx ha12; omega
  have hl18 : 2^l % 18 = 2 :=
    cycle (b := 7) (t := 6) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk27 : 2^k % 27 = 4 :=
    cycle (b := 2) (t := 18) (by clear * - hk hl hl18; omega)
      (by clear * - hk hl hl18; omega) (by decide +kernel) (by decide +kernel)
  have ha109 : 3^a % 218 = 27 :=
    cycle (b := 3) (t := 27) (by clear * - ha he hk27; omega)
      (by clear * - ha he hk27; omega) (by decide +kernel) (by decide +kernel)
  have hn109 : n % 109 = 13 := by clear * - hx ha109; omega
  have hl780 : 2^l % 780 = 128 :=
    cycle (b := 7) (t := 12) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk47411 : 2^k % 47411 = 18365 :=
    cycle (b := 128) (t := 780) (by clear * - hk hl hl780; omega)
      (by clear * - hk hl hl780; omega) (by decide +kernel) (by decide +kernel)
  have ha94823 : 3^a % 189646 = 118529 :=
    cycle (b := 18364) (t := 47411) (by clear * - ha he hk47411; omega)
      (by clear * - ha he hk47411; omega) (by decide +kernel) (by decide +kernel)
  have hn94823 : n % 94823 = 59264 := by clear * - hx ha94823; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 8 (by decide)
  interval_cases j
  · exact block 3 9 2 1 6 (by norm_num)
      (affine 8 1 hn3) (affine 8 1 hn9)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 12 2 2 10 (by norm_num)
      (affine 8 2 hn2) (affine 8 2 hn12)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 94823 7 1 1 2 (by norm_num)
      (affine 8 3 hn94823) (affine 8 3 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 8 4 hn2) (affine 8 4 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 109 11 1 2 5 (by norm_num)
      (affine 8 5 hn109) (affine 8 5 hn11)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 7 1 3 5 (by norm_num)
      (affine 8 6 hn2) (affine 8 6 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3 8 1 2 7 (by norm_num)
      (affine 8 7 hn3) (affine 8 7 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp


set_option maxHeartbeats 1800000 in
private lemma elevenTwelve {n a k l : ℕ}
    (ha : 10 ≤ a) (hx : 2*n+1 = 3^a) (hk : 4 ≤ k) (he : a+1 = 2^k)
    (hl : k = 2^l) (hlb : 11 ≤ l) (hm : l % 12 = 11)
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    False := by
  have hk2 : 2^k % 2 = 0 :=
    cycle (b := 1) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha2 : 3^a % 4 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn2 : n % 2 = 1 := by clear * - hx ha2; omega
  have ha3 : 3^a % 6 = 3 :=
    cycle (b := 1) (t := 1) (by clear * - ha he; omega)
      (by clear * - ha he; omega) (by decide +kernel) (by decide +kernel)
  have hn3 : n % 3 = 1 := by clear * - hx ha3; omega
  have ha4 : 3^a % 8 = 3 :=
    cycle (b := 1) (t := 2) (by clear * - ha he hk2; omega)
      (by clear * - ha he hk2; omega) (by decide +kernel) (by decide +kernel)
  have hn4 : n % 4 = 1 := by clear * - hx ha4; omega
  have hk4 : 2^k % 4 = 0 :=
    cycle (b := 2) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha5 : 3^a % 10 = 7 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn5 : n % 5 = 3 := by clear * - hx ha5; omega
  have hl2 : 2^l % 2 = 0 :=
    cycle (b := 11) (t := 1) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk6 : 2^k % 6 = 4 :=
    cycle (b := 2) (t := 2) (by clear * - hk hl hl2; omega)
      (by clear * - hk hl hl2; omega) (by decide +kernel) (by decide +kernel)
  have ha7 : 3^a % 14 = 13 :=
    cycle (b := 3) (t := 6) (by clear * - ha he hk6; omega)
      (by clear * - ha he hk6; omega) (by decide +kernel) (by decide +kernel)
  have hn7 : n % 7 = 6 := by clear * - hx ha7; omega
  have ha8 : 3^a % 16 = 11 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn8 : n % 8 = 5 := by clear * - hx ha8; omega
  have hk16 : 2^k % 16 = 0 :=
    cycle (b := 4) (t := 1) (by clear * - hk ; omega)
      (by clear * - hk ; omega) (by decide +kernel) (by decide +kernel)
  have ha17 : 3^a % 34 = 23 :=
    cycle (b := 15) (t := 16) (by clear * - ha he hk16; omega)
      (by clear * - ha he hk16; omega) (by decide +kernel) (by decide +kernel)
  have hn17 : n % 17 = 11 := by clear * - hx ha17; omega
  have ha24 : 3^a % 48 = 27 :=
    cycle (b := 3) (t := 4) (by clear * - ha he hk4; omega)
      (by clear * - ha he hk4; omega) (by decide +kernel) (by decide +kernel)
  have hn24 : n % 24 = 13 := by clear * - hx ha24; omega
  have hl72 : 2^l % 72 = 32 :=
    cycle (b := 11) (t := 6) (by clear * - hlb hm; omega)
      (by clear * - hlb hm; omega) (by decide +kernel) (by decide +kernel)
  have hk1938 : 2^k % 1938 = 766 :=
    cycle (b := 32) (t := 72) (by clear * - hk hl hl72; omega)
      (by clear * - hk hl hl72; omega) (by decide +kernel) (by decide +kernel)
  have ha3877 : 3^a % 7754 = 1107 :=
    cycle (b := 765) (t := 1938) (by clear * - ha he hk1938; omega)
      (by clear * - ha he hk1938; omega) (by decide +kernel) (by decide +kernel)
  have hn3877 : n % 3877 = 553 := by clear * - hx ha3877; omega
  obtain ⟨j,hj,hlt,hp⟩ := forceWindow H 7 (by decide)
  interval_cases j
  · exact block 2 24 3 2 20 (by norm_num)
      (affine 7 1 hn2) (affine 7 1 hn24)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3 8 1 2 5 (by norm_num)
      (affine 7 2 hn3) (affine 7 2 hn8)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 7 1 3 3 (by norm_num)
      (affine 7 3 hn2) (affine 7 3 hn7)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 5 4 1 1 3 (by norm_num)
      (affine 7 4 hn5) (affine 7 4 hn4)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 2 3 1 2 0 (by norm_num)
      (affine 7 5 hn2) (affine 7 5 hn3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp
  · exact block 3877 17 1 1 15 (by norm_num)
      (affine 7 6 hn3877) (affine 7 6 hn17)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) hp

end OMA.OddExponentWindow

open OMA.OddExponentWindow OMA.R_oeis_a188672_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a188672_R1_H2_R1_H2_R1.H2 := by
  intro n a hn ha _ hx h3 _ _
  by_contra H
  have ha10 : 10 ≤ a := by
    by_contra! h
    have h' : 3^a ≤ 19683 := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show a ≤ 9 by omega)
    omega
  have hplus : IsPrimePow (3*n+2) := by
    rcases h3 with h | h
    · obtain ⟨p,e,hp,_,he⟩ := (isPrimePow_nat_iff _).mp h
      have hprime : (a+1).Prime := by
        apply repunit_prime (by omega) hp (k := e)
        rw [pow_succ, ← hx]
        omega
      have := (hprime.eq_one_or_self_of_dvd 2 (by omega))
      omega
    · exact h.2
  obtain ⟨k,he⟩ := twoExponent (b := a+1) (by omega) (by omega) hplus (by
    rw [pow_succ, ← hx]
    omega)
  have hk : 4 ≤ k := by
    by_contra! h
    have h' : 2^k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k ≤ 3 by omega)
    omega
  by_cases hko : k % 2 = 1
  · exact oddK ha10 hx hk he hko H
  have hF := nine ha10 hx hk he (by omega) H
  obtain ⟨l,hl⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < (2:ℕ)) (by omega) hF
  have hl2 : 2 ≤ l := by
    by_contra! h
    have h' : 2^l ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show l ≤ 1 by omega)
    omega
  by_cases hle : l % 2 = 0
  · exact evenL ha10 hx hk he hl hl2 hle H
  by_cases ho : l % 4 = 1
  · exact oneFour ha10 hx hk he hl (by omega) ho H
  by_cases h3 : l % 12 = 3
  · exact threeTwelve ha10 hx hk he hl (by omega) h3 H
  by_cases h7 : l % 12 = 7
  · exact sevenTwelve ha10 hx hk he hl (by omega) h7 H
  exact elevenTwelve ha10 hx hk he hl (by omega) (by omega) H
