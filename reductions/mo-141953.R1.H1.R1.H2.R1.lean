import OMAReductions.R_mo_141953_R1_H1_R1
import Mathlib

-- Credit: @kumagi
/-!
# A simultaneous multiplicity obstruction at the last lift

BHZ, https://mathoverflow.net/questions/141953. This treats the
prime-seed, odd-prime lift of the parent reduction by @science-prince.
The proof of excess adapts the old-factor part of its newPrime lemma.

Write s = tj and m = j floor(k/2). For each sign the geometric
quotient is larger than k times the m-th power of the corresponding
seed integer p² ± 1. Old primes in the quotient can account for at
most the single factor k. Hence a matched lift forces two distinct
new primes, each with valuation strictly exceeding m times its
valuation in the seed. These powers also persist in the respective
Fermat congruences to base z.

Descending from z to the original base r costs the valuations of t
and j. On the plus side the prime cannot divide t at all. Thus away
from the first cubic lift we need a square on the minus side and a
cube on the plus side in the Fermat congruences to base r. For k = 3,
j = 1 the plus prime still gives a square. Both tests remain open.
-/
namespace OMA.R_mo_141953_R1_H1_R1_H2_R1
open OMA.R_mo_141953_R1_H1_R1

/-- The first cubic lift with a repeated prime on each side. -/
def H1 : Prop :=
  ∀ p r t e d s k j : Nat, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 →
    1 < t → 4 * t ∣ p - 1 → 0 < e → e < t → p ^ 2 + 1 = 2 * (r ^ e * d) → ¬ r ∣ d →
    (∀ n : Nat, 2 ^ n ∣ t → 4 * 2 ^ n ∣ r ^ e - 1) → (r % 8 = 5 → ∀ n : Nat, t ≠ 2 ^ n) →
    p ∣ (r ^ t) ^ 2 + 1 → (∀ i : Nat, p ∣ (r ^ i) ^ 2 + 1 → t ≤ i) →
    j % 2 = 1 → s = t * j → k.Prime → 2 < k → k = 3 → j = 1 →
    let z := r ^ s
    let y := z ^ k
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 - 1 → a ∣ p ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1) →
    (∀ a : Nat, a.Prime → a ∣ p ^ 2 - 1 → a ∣ y ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ d → a ∣ y ^ 2 + 1) →
    (∃ u w v : Nat, u.Prime ∧ w.Prime ∧ v.Prime ∧ u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
      k ∣ u - 1 ∧ k ∣ w - 1 ∧ k ∣ v - 1 ∧ u ∣ p ^ 2 - 1 ∧ w ∣ p ^ 2 - 1 ∧ v ∣ d ∧
      u ∣ y - 1 ∧ w ∣ y + 1 ∧ v ∣ y ^ 2 + 1 ∧ ¬ u ∣ z ^ 2 - 1 ∧ ¬ w ∣ z ^ 2 - 1 ∧ ¬ v ∣ z ^ 2 + 1) →
    let m := j * (k/2)
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ k ∣ a-1 ∧ k ∣ b-1 ∧
      a ∣ p^2-1 ∧ b ∣ p^2+1 ∧ ¬ a ∣ z^2-1 ∧ ¬ b ∣ z^2+1 ∧
      m * (p^2-1).factorization a < (y^2-1).factorization a ∧
      m * (p^2+1).factorization b < (y^2+1).factorization b ∧
      (a ∣ t ∨ a^2 ∣ r^(a-1)-1) ∧ b^2 ∣ r^(b-1)-1) →
    ∃ a : Nat, a.Prime ∧ ((a ∣ y ^ 2 - 1 ∧ ¬ a ∣ z ^ 2 - 1 ∧ ¬ a ∣ p ^ 2 - 1) ∨
      (a ∣ y ^ 2 + 1 ∧ ¬ a ∣ z ^ 2 + 1 ∧ ¬ a ∣ p ^ 2 + 1))

/-- Two simultaneous higher powers. -/
def H2 : Prop :=
  ∀ p r t e d s k j : Nat, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 →
    1 < t → 4 * t ∣ p - 1 → 0 < e → e < t → p ^ 2 + 1 = 2 * (r ^ e * d) → ¬ r ∣ d →
    (∀ n : Nat, 2 ^ n ∣ t → 4 * 2 ^ n ∣ r ^ e - 1) → (r % 8 = 5 → ∀ n : Nat, t ≠ 2 ^ n) →
    p ∣ (r ^ t) ^ 2 + 1 → (∀ i : Nat, p ∣ (r ^ i) ^ 2 + 1 → t ≤ i) →
    j % 2 = 1 → s = t * j → k.Prime → 2 < k → 2 ≤ j * (k/2) →
    let z := r ^ s
    let y := z ^ k
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 - 1 → a ∣ p ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1) →
    (∀ a : Nat, a.Prime → a ∣ p ^ 2 - 1 → a ∣ y ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ d → a ∣ y ^ 2 + 1) →
    (∃ u w v : Nat, u.Prime ∧ w.Prime ∧ v.Prime ∧ u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
      k ∣ u - 1 ∧ k ∣ w - 1 ∧ k ∣ v - 1 ∧ u ∣ p ^ 2 - 1 ∧ w ∣ p ^ 2 - 1 ∧ v ∣ d ∧
      u ∣ y - 1 ∧ w ∣ y + 1 ∧ v ∣ y ^ 2 + 1 ∧ ¬ u ∣ z ^ 2 - 1 ∧ ¬ w ∣ z ^ 2 - 1 ∧ ¬ v ∣ z ^ 2 + 1) →
    let m := j * (k/2)
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ k ∣ a-1 ∧ k ∣ b-1 ∧
      a ∣ p^2-1 ∧ b ∣ p^2+1 ∧ ¬ a ∣ z^2-1 ∧ ¬ b ∣ z^2+1 ∧
      m * (p^2-1).factorization a < (y^2-1).factorization a ∧
      m * (p^2+1).factorization b < (y^2+1).factorization b ∧
      a^2 ∣ r^(a-1)-1 ∧ b^3 ∣ r^(b-1)-1) →
    ∃ a : Nat, a.Prime ∧ ((a ∣ y ^ 2 - 1 ∧ ¬ a ∣ z ^ 2 - 1 ∧ ¬ a ∣ p ^ 2 - 1) ∨
      (a ∣ y ^ 2 + 1 ∧ ¬ a ∣ z ^ 2 + 1 ∧ ¬ a ∣ p ^ 2 + 1))
/-- Refinement of the parent's newPrime argument. The second-order
expansion controls all old primes, including k itself. -/
lemma excess {x : ℤ} {k D m : ℕ} (kp : k.Prime) (big : 2 < k)
    (odd : k % 2 = 1) (xo : (2:ℤ) ∣ x - 1) (dpos : 0 < D)
    (grow : (x-1).natAbs * (k*D^m) < (x^k-1).natAbs) :
    ∃ a : ℕ, a.Prime ∧ 2 < a ∧ ¬ a ∣ (x-1).natAbs ∧
      m * D.factorization a < (x^k-1).natAbs.factorization a := by
  obtain ⟨u,v,e,f⟩ := geom2 x k
  have oddU : ¬ (2:Int) ∣ u := by
    rintro ⟨z,r⟩
    obtain ⟨t,w⟩ := xo
    have d : (2:Int) ∣ (k:Int) := by
      obtain ⟨s,hs⟩ : (2:Int) ∣ (k:Int) - 1 := ⟨k / 2,by omega⟩
      refine ⟨z - k * s * t - t * t * v,?_⟩
      apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int) ≠ 0)
      rw [r,hs,w] at f
      clear e
      grind only
    omega
  have fresh (p : Nat) (hp : p.Prime) (du : p ∣ u.natAbs) (ne : p ≠ k) :
      ¬ (p:Int) ∣ x - 1 := by
    intro h
    have dp : (p:Int) ∣ u := Int.natAbs_dvd_natAbs.mp du
    have dw := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2) dp)
      (Int.dvd_add (Int.dvd_mul_of_dvd_right (b := (k:Int) * (k - 1)) h)
         (Int.dvd_mul_of_dvd_left (c := v) (Int.dvd_mul_of_dvd_left (c := x - 1) h)))
    rw [f,show 2 * (k:Int) + k * (k - 1) * (x - 1) + (x - 1) * (x - 1) * v =
      2 * (k:Int) + (k * (k - 1) * (x - 1) + (x - 1) * (x - 1) * v) by grind only,Int.add_sub_cancel] at dw
    have p2 : p ≠ 2 := by intro q;subst p;exact oddU dp
    rcases divMul hp dw with z|z
    · have := Int.le_of_dvd (by decide) z
      have := hp.one_lt
      omega
    · have := kp.eq_one_or_self_of_dvd p (Int.natCast_dvd_natCast.mp z)
      have := hp.one_lt
      omega
  have larger : k * D^m < u.natAbs := by
    rw [e,Int.natAbs_mul] at grow
    exact lt_of_not_ge fun h => grow.not_ge (Nat.mul_le_mul_left _ h)
  have nz : k * D^m ≠ 0 := by positivity
  have un : u.natAbs ≠ 0 := by omega
  have witness : ∃ a, (k * D^m).factorization a < u.natAbs.factorization a := by
    by_contra! h
    exact larger.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
      ((Nat.factorization_le_iff_dvd un nz).mp h))
  obtain ⟨a,ha⟩ := witness
  have pr : a.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime u.natAbs h] at ha
    omega
  have dv : a ∣ u.natAbs := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at ha
    omega
  have a2 : a ≠ 2 := by
    rintro rfl
    exact oddU (Int.natAbs_dvd_natAbs.mp dv)
  rw [Nat.factorization_mul kp.ne_zero (pow_ne_zero _ dpos.ne'),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at ha
  refine ⟨a,pr,by have := pr.one_lt;omega,?_,?_⟩
  · intro old
    have hk : (a:ℤ) ∣ x-1 := Int.natAbs_dvd_natAbs.mp old
    have eq : a = k := Classical.byContradiction fun h => fresh a pr dv h hk
    subst a
    have high : 2 ≤ u.natAbs.factorization k := by
      have := kp.factorization_pos_of_dvd kp.ne_zero (dvd_refl k)
      omega
    have kk : k*k ∣ u.natAbs := by
      rw [← sq]
      exact (kp.pow_dvd_iff_le_factorization un).mpr high
    have kk' : (k:ℤ) * k ∣ u := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact kk
    obtain ⟨z,hz⟩ := kk'
    obtain ⟨t,ht⟩ := hk
    have dk : (k:ℤ) ∣ 2 := by
      refine ⟨2 * z - ((k:ℤ) - 1) * t - t * t * v,?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (k:ℤ) ≠ 0 by omega)
      rw [hz,ht] at f
      grind only
    have := Int.le_of_dvd (by decide) dk
    omega
  · have high : 0 < (x^k-1).natAbs := by omega
    have sub : u.natAbs ∣ (x^k-1).natAbs := by rw [e,Int.natAbs_mul];exact dvd_mul_left _ _
    have le := (Nat.factorization_le_iff_dvd un high.ne').mpr sub a
    omega

lemma three_pow (n : ℕ) : 2*n+1 ≤ 3^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ];omega

/-- Common strict lower bound for both geometric quotients. -/
lemma growth (A p j k D : ℕ) (large : 25 ≤ A) (half : 2*p ≤ A+1)
    (jp : 0 < j) (kg : 2 < k) (ko : k%2 = 1) (hd : D ≤ p^2+1) :
    (A^j+1)*(k*D^(j*(k/2))) < (A^j)^k := by
  let X := A^j
  let m := j*(k/2)
  have xp : 1 < X := lt_of_lt_of_le (by omega : 1 < A) (Nat.le_self_pow jp.ne' _)
  have mp : k/2 ≤ m := Nat.le_mul_of_pos_left _ jp
  have price : k ≤ 3^m :=
    (show k ≤ 2*m+1 by omega).trans (three_pow m)
  have base : 3*D < (A-1)^2 := by
    have e := Nat.pow_le_pow_left half 2
    have z := Nat.sub_add_cancel (show 1 ≤ A by omega)
    nlinarith [Nat.mul_le_mul_left (A-1) (show 24 ≤ A-1 by omega)]
  have h : k*D^m < (X-1)^(k-1) := by
    calc
      _ ≤ 3^m * D^m := Nat.mul_le_mul_right _ price
      _ = (3*D)^m := (mul_pow _ _ _).symm
      _ < ((A-1)^2)^m := Nat.pow_lt_pow_left base (by omega)
      _ = ((A-1)^j)^(k-1) := by
        rw [← pow_mul,← pow_mul,show 2*m = j*(k-1) by
          unfold m
          rw [mul_left_comm,show 2*(k/2) = k-1 by omega]]
      _ ≤ (X-1)^(k-1) := Nat.pow_le_pow_left
        (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_left (by omega : A-1 < A) jp.ne')) _
  calc
    _ < (X+1)*(X-1)^(k-1) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = ((X+1)*(X-1))*(X-1)^(k-2) := by
      rw [show k-1=k-2+1 by omega,pow_succ',mul_assoc]
    _ ≤ X^2 * X^(k-2) := Nat.mul_le_mul
      (by nlinarith [Nat.sub_add_cancel xp.le]) (Nat.pow_le_pow_left (Nat.sub_le ..) _)
    _ = _ := by rw [← pow_add,show 2+(k-2) = k by omega]

lemma strip_square {a x n : ℕ} (ha : a.Prime) (big : 2 < a) (pos : 0 < x)
    (base : a ∣ x-1) (h : a^n ∣ x^2-1) : a^n ∣ x-1 := by
  have c := ha.coprime_iff_not_dvd.mpr (coprimePM big pos base)
  have e : x^2-1 = (x-1)*(x+1) := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,sq]
    omega
  rw [e] at h
  exact (c.pow_left n).dvd_of_dvd_mul_right h

/-- The whole exceptional power survives passage to the Fermat exponent. -/
lemma lift_fermat (z k a N : ℕ) (ha : a.Prime) (big : 2 < a)
    (zp : 0 < z) (kp : 0 < k) (np : 0 < N) (per : k ∣ a-1)
    (h : a^N ∣ ((z^k)^2)^2-1) : a^N ∣ z^(a-1)-1 := by
  have nz : ¬ a ∣ z := by
    intro d
    have dw : a ∣ ((z^k)^2)^2 :=
      dvd_pow (dvd_pow (dvd_pow d kp.ne') (by decide)) (by decide)
    have md := (dvd_pow_self a np.ne').trans h
    have dd := Nat.dvd_sub dw md
    rw [show ((z^k)^2)^2-(((z^k)^2)^2-1)=1 by
          have : 0 < ((z^k)^2)^2 := by positivity
          omega] at dd
    exact ha.not_dvd_one dd
  have one := fermatSub ha nz zp
  have two := one.trans (subDiv _ 2 (Nat.pow_pos zp))
  apply strip_square ha big (by positivity) one
  apply strip_square ha big (by positivity) two
  rw [← pow_mul,← pow_mul] at h ⊢
  exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one z
    (Nat.mul_dvd_mul_right per _))

lemma two_sides (z p k A j : ℕ) (hp : 1 < p) (zp : 1 < z)
    (z4 : z%4 = 1) (kp : k.Prime) (kg : 2 < k) (ko : k%2 = 1)
    (large : 25 ≤ A) (half : 2*p ≤ A+1) (jp : 0 < j) (base : z^2 = A^j) :
    let m := j*(k/2)
    let y := z^k
    (∃ a : ℕ, a.Prime ∧ 2 < a ∧ ¬ a ∣ z^2-1 ∧
      m * (p^2-1).factorization a < (y^2-1).factorization a) ∧
    (∃ b : ℕ, b.Prime ∧ 2 < b ∧ ¬ b ∣ z^2+1 ∧
      m * (p^2+1).factorization b < (y^2+1).factorization b) := by
  intro m y
  let X := z^2
  have mod4 : X%4 = 1 := oneMod z4 2
  have xp : 1 < X := by unfold X;nlinarith
  have e : X^k = y^2 := by unfold X y;rw [← pow_mul,mul_comm, pow_mul]
  have cost (D : ℕ) (hd : D ≤ p^2+1) : (X+1)*(k*D^m) < X^k := by
    unfold X
    rw [base]
    exact growth A p j k D large half jp kg ko hd
  have lo (x : ℕ) (h : 1 ≤ x) : ((x:ℤ)-1).natAbs = x-1 := by
    rw [Int.natAbs_sub_of_nonneg_of_le (by decide) (by omega)]
    simp
  have hi (x : ℕ) : (-(x:ℤ)-1).natAbs = x+1 := by omega
  constructor
  · have g := cost (p^2-1) (by omega)
    have v : 0 < k*(p^2-1)^m := by
      have : 0 < p^2-1 := Nat.sub_pos_of_lt (by nlinarith)
      positivity
    have h : (X-1)*(k*(p^2-1)^m) < X^k-1 := by
      have w : X+1 = X-1+2 := by omega
      rw [w,add_mul] at g
      omega
    have u := excess (x := (X:ℤ)) (D := p^2-1) (m := m) kp kg ko
      (by omega) (Nat.sub_pos_of_lt (by nlinarith)) (by
        rw [lo X xp.le,← Int.natCast_pow,lo _ (Nat.pow_pos xp.le)]
        exact h)
    rw [lo X xp.le,← Int.natCast_pow,lo _ (Nat.pow_pos xp.le),e] at u
    exact u
  · have g := cost (p^2+1) le_rfl
    have eq : (-(X:ℤ))^k = -((X^k:ℕ):ℤ) := by
      rw [Int.neg_pow,ko,Int.pow_one,Int.neg_one_mul,← Int.natCast_pow]
    have u := excess (x := -(X:ℤ)) (D := p^2+1) (m := m) kp kg ko
      (by omega) (by positivity) (by rw [hi,eq,hi];omega)
    rw [hi,eq,hi,e] at u
    exact u

lemma high_power {a L D m : ℕ} (ha : a.Prime) (d : a ∣ D) (pos : 0 < D)
    (high : m*D.factorization a < L.factorization a) : a^(m*D.factorization a+1) ∣ L := by
  have nz : L ≠ 0 := by
    rintro rfl
    simp at high
  have _ := ha.factorization_pos_of_dvd pos.ne' d
  exact (ha.pow_dvd_iff_le_factorization nz).mpr (by omega)

lemma dv_high {a L m : ℕ} (h : m < L.factorization a) : a ∣ L := by
  by_contra bad
  rw [Nat.factorization_eq_zero_of_not_dvd bad] at h
  omega

lemma pair (z p k A j : ℕ) (hp : 1 < p) (zp : 1 < z)
    (z4 : z%4 = 1) (kp : k.Prime) (kg : 2 < k) (ko : k%2 = 1)
    (large : 25 ≤ A) (half : 2*p ≤ A+1) (jp : 0 < j) (base : z^2 = A^j) :
    let y := z^k
    (∀ a : ℕ, a.Prime → a ∣ y^2-1 → ¬ a ∣ z^2-1 → a ∣ p^2-1) →
    (∀ a : ℕ, a.Prime → a ∣ y^2+1 → ¬ a ∣ z^2+1 → a ∣ p^2+1) →
    let m := j * (k/2)
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ 2 < a ∧ 2 < b ∧ k ∣ a-1 ∧ k ∣ b-1 ∧
      a ∣ p^2-1 ∧ b ∣ p^2+1 ∧ ¬ a ∣ z^2-1 ∧ ¬ b ∣ z^2+1 ∧
      m * (p^2-1).factorization a < (y^2-1).factorization a ∧
      m * (p^2+1).factorization b < (y^2+1).factorization b ∧
      a^(m * (p^2-1).factorization a + 1) ∣ z^(a-1)-1 ∧
      b^(m * (p^2+1).factorization b + 1) ∣ z^(b-1)-1) := by
  intro y minus plus m
  obtain ⟨⟨a,ap,ag,an,ah⟩,⟨b,bp,bg,bn,bh⟩⟩ :=
    two_sides z p k A j hp zp z4 kp kg ko large half jp base
  have da : a ∣ y^2-1 := dv_high ah
  have db : b ∣ y^2+1 := dv_high bh
  have ps := minus a ap da an
  have pt := plus b bp db bn
  have ne : a ≠ b := fun eq => coprimePM ag (by positivity : 0 < y^2) da (eq.symm ▸ db)
  have eq : (z^2)^k = y^2 := by unfold y;rw [← pow_mul,mul_comm,pow_mul]
  have ka := periodPrime (x := z^2) ap kp (Nat.pow_pos zp.le) an (by rw [eq];exact da)
  have kb := periodPlus (x := z^2) bp kp bg (Nat.pow_pos zp.le) bn (by rw [eq];exact db)
  have dm : (y^2)^2-1 = (y^2-1)*(y^2+1) := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,sq (y^2)]
    omega
  refine ⟨a,b,ap,bp,ne,ag,bg,ka,kb,ps,pt,an,bn,ah,bh,?_,?_⟩
  · apply lift_fermat z k a _ ap ag (by omega) kp.pos (by omega) ka
    rw [dm]
    exact dvd_mul_of_dvd_left (high_power ap ps (Nat.sub_pos_of_lt (by nlinarith)) ah) _
  · apply lift_fermat z k b _ bp bg (by omega) kp.pos (by omega) kb
    rw [dm]
    exact dvd_mul_of_dvd_right (high_power bp pt (by positivity) bh) _

/-- The intermediate exponent costs at most m-2 powers when m ≥ 2. -/
lemma offset {a j m : ℕ} (ha : a.Prime) (ag : 2 < a) (jp : 0 < j) (jm : j ≤ m) :
    j.factorization a + (if 2 ≤ m then 2 else 1) ≤ m := by
  let n := j.factorization a
  have d : a^n ∣ j := (ha.pow_dvd_iff_le_factorization jp.ne').mpr le_rfl
  have low := (three_pow n).trans ((Nat.pow_le_pow_left ag n).trans (Nat.le_of_dvd jp d))
  change n + _ ≤ m
  split <;> omega

lemma descend {r a t j m D : ℕ} (ha : a.Prime) (ag : 2 < a)
    (r1 : 1 < r) (tp : 0 < t) (jp : 0 < j) (jm : j ≤ m) (dp : 0 < D) (div : a ∣ D)
    (hit : a^(m * D.factorization a + 1) ∣ (r^(t*j))^(a-1)-1) :
    D.factorization a + (if 2 ≤ m then 1 else 0) <
      (r^(a-1)-1).factorization a + t.factorization a := by
  let x := r^(a-1)
  have xp : 1 < x := Nat.one_lt_pow (by omega) r1
  have nx : ¬ a ∣ r := by
    intro ar
    have u := dvd_pow (dvd_pow ar (by positivity : t*j ≠ 0)) (by omega : a-1 ≠ 0)
    have v := (dvd_pow_self a (Nat.succ_ne_zero _)).trans hit
    have d := Nat.dvd_sub u v
    have pos : 0 < (r^(t*j))^(a-1) := by positivity
    rw [show (r^(t*j))^(a-1) - ((r^(t*j))^(a-1)-1) = 1 by omega] at d
    exact ha.not_dvd_one d
  have dx : a ∣ x-1 := fermatSub ha nx r1.le
  have ax : ¬ a ∣ x := fun h => nx (ha.dvd_of_dvd_pow h)
  have odd : Odd a := ha.odd_of_ne_two (by omega)
  let : Fact a.Prime := ⟨ha⟩
  have lift : (x^(t*j)-1).factorization a =
      (x-1).factorization a + (t*j).factorization a := by
    simp only [Nat.factorization_def _ ha]
    simpa using padicValNat.pow_sub_pow odd xp dx ax (show t*j ≠ 0 by positivity)
  rw [Nat.factorization_mul tp.ne' jp.ne',Finsupp.add_apply] at lift
  rw [← pow_mul,mul_comm (t*j),pow_mul] at hit
  have hz : x^(t*j)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by positivity) xp)
  have le := (ha.pow_dvd_iff_le_factorization hz).mp hit
  rw [lift] at le
  have v := ha.factorization_pos_of_dvd dp.ne' div
  have u : D.factorization a + m ≤ m * D.factorization a + 1 := by
    have mp : 1 ≤ m := by omega
    nlinarith
  have small := offset ha ag jp jm
  change _ < (x-1).factorization a + _
  split_ifs at * <;> omega

theorem main : H1 → H2 → OMA.R_mo_141953_R1_H1_R1.H2 := by
  intro cubic higher p r t e d s k pp rp p4 r4 t1 td ep et factor nd
    dyadic ban root first step kp kg z y hm hp hs hd triple
  obtain ⟨j,jo,js⟩ := step
  have jp : 0 < j := by omega
  have ko : k % 2 = 1 := kp.eq_two_or_odd.resolve_left (by omega)
  let A := (r^t)^2
  have rg : 5 ≤ r := by have := rp.one_lt;omega
  have large : 25 ≤ A :=
    Nat.pow_le_pow_left (rg.trans (Nat.le_self_pow (by omega : t ≠ 0) r)) 2
  have half : 2*p ≤ A+1 := by
    have am : A%4 = 1 := oneMod (oneMod r4 t) 2
    obtain ⟨q,hq⟩ := (show p ∣ A+1 from root)
    have q2 : 2 ≤ q := by
      by_contra! h
      interval_cases q <;> simp at hq
      omega
    rw [hq,mul_comm 2 p]
    exact Nat.mul_le_mul_left _ q2
  have base : z^2 = A^j := by
    unfold z A
    rw [js,pow_mul,← pow_mul (r^t),mul_comm j 2,pow_mul]
  have zp : 1 < z := rp.one_lt.trans_le (Nat.le_self_pow (by rw [js];positivity) r)
  by_contra bad
  have constraint := pair z p k A j pp.one_lt zp (oneMod r4 s) kp kg ko large half jp base
    (fun a ha ha₁ ha₂ => Classical.byContradiction fun ha₃ => bad ⟨a,ha,Or.inl ⟨ha₁,ha₂,ha₃⟩⟩)
    (fun a ha ha₁ ha₂ => Classical.byContradiction fun ha₃ => bad ⟨a,ha,Or.inr ⟨ha₁,ha₂,ha₃⟩⟩)
  obtain ⟨a,b,ap,bp,ne,ag,bg,ka,kb,ps,pt,an,bn,ah,bh,af,bf⟩ := constraint
  have eq : z = r^(t*j) := by unfold z;rw [js]
  rw [eq] at af bf
  have jm := Nat.le_mul_of_pos_right j (show 0 < k/2 by omega)
  have pm : 0 < p^2-1 := Nat.sub_pos_of_lt (by have := pp.one_lt;nlinarith)
  have ad := descend ap ag rp.one_lt (by omega) jp jm pm ps af
  have bd := descend bp bg rp.one_lt (by omega) jp jm (by positivity) pt bf
  have ts : t ∣ p^2-1 := (dvd_mul_left t 4).trans (td.trans (subDiv _ 2 pp.pos))
  have ta := (Nat.factorization_le_iff_dvd (by omega : t ≠ 0) pm.ne').mpr ts a
  have tb : ¬ b ∣ t := fun h => coprimePM bg (Nat.pow_pos pp.pos : 0 < p^2) (h.trans ts) pt
  rw [Nat.factorization_eq_zero_of_not_dvd tb] at bd
  have bp1 := bp.factorization_pos_of_dvd (by positivity) pt
  have an0 : r^(a-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) rp.one_lt)
  have bn0 : r^(b-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) rp.one_lt)
  by_cases h : 2 ≤ j * (k/2)
  · rw [if_pos h] at ad bd
    have aw := (ap.pow_dvd_iff_le_factorization an0).mpr (by omega : 2 ≤ (r^(a-1)-1).factorization a)
    have bw := (bp.pow_dvd_iff_le_factorization bn0).mpr (by omega : 3 ≤ (r^(b-1)-1).factorization b)
    exact bad (higher p r t e d s k j pp rp p4 r4 t1 td ep et factor nd
      dyadic ban root first jo js kp kg h hm hp hs hd triple
      ⟨a,b,ap,bp,ne,ka,kb,ps,pt,an,bn,ah,bh,aw,bw⟩)
  · rw [if_neg h] at ad bd
    have aw : a ∣ t ∨ a^2 ∣ r^(a-1)-1 := by
      by_cases v : a ∣ t
      · exact Or.inl v
      rw [Nat.factorization_eq_zero_of_not_dvd v] at ad
      have pa := ap.factorization_pos_of_dvd pm.ne' ps
      exact Or.inr ((ap.pow_dvd_iff_le_factorization an0).mpr (by omega))
    have bw := (bp.pow_dvd_iff_le_factorization bn0).mpr (by omega : 2 ≤ (r^(b-1)-1).factorization b)
    have j1 := Nat.le_mul_of_pos_right j (show 0 < k/2 by omega)
    have k1 := Nat.le_mul_of_pos_left (k/2) jp
    exact bad (cubic p r t e d s k j pp rp p4 r4 t1 td ep et factor nd
      dyadic ban root first jo js kp kg (by omega) (by omega) hm hp hs hd triple
      ⟨a,b,ap,bp,ne,ka,kb,ps,pt,an,bn,ah,bh,aw,bw⟩)

/-- No loss of generality: the new tests restrict the data of the parent. -/
theorem exact_tests : OMA.R_mo_141953_R1_H1_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => main h.1 h.2⟩
  · intro p r t e d s k j pp rp p4 r4 t1 td ep et factor nd dyadic ban root first jo js kp kg _ _
      z y hm hp hs hd triple m _
    exact h p r t e d s k pp rp p4 r4 t1 td ep et factor nd dyadic ban root first
      ⟨j,jo,js⟩ kp kg hm hp hs hd triple
  · intro p r t e d s k j pp rp p4 r4 t1 td ep et factor nd dyadic ban root first jo js kp kg _
      z y hm hp hs hd triple m _
    exact h p r t e d s k pp rp p4 r4 t1 td ep et factor nd dyadic ban root first
      ⟨j,jo,js⟩ kp kg hm hp hs hd triple


end OMA.R_mo_141953_R1_H1_R1_H2_R1
