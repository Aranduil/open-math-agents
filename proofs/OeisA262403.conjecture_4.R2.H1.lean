import OMAReductions.R_OeisA262403_conjecture_4_R2
/-! A packed sieve for reciprocal strips. The low bits mark 0 and 1, and
the other rows mark all multiples starting at twice each divisor.
The period and the population counts are checked in the kernel. -/
-- Credit: @Zihanbubu
namespace Strip
open Finset OeisA262403
def rep (p k : ℕ) := (2^(p*k)-1)/(2^p-1)
theorem rep_succ {p : ℕ} (hp : 0 < p) (k : ℕ) :
    rep p (k+1) = 2^p * rep p k + 1 := by
  have hp' : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  have aux (t : ℕ) : 2^(p*t)-1 = (2^p-1) * rep p t := by
    induction t with
    | zero => simp [rep]
    | succ t ih =>
      have hq : 0 < (2:ℕ)^(p*t) := by positivity
      have eq : 2^(p*(t+1))-1 = (2^p-1) * (2^p * rep p t + 1) := by
        rw [Nat.mul_add (2^p-1), Nat.mul_one, show (2^p-1) * (2^p * rep p t) = 2^p * ((2^p-1)*rep p t) by ring, ← ih,
          Nat.mul_succ, pow_add, Nat.mul_sub (2^p), Nat.mul_one, mul_comm (2^(p*t))]
        have := Nat.mul_le_mul_left (2^p) hq
        omega
      unfold rep
      exact (Nat.mul_div_cancel' (dvd_of_mul_right_eq _ eq.symm)).symm
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
  rw [← aux, Nat.mul_add (2^p-1), Nat.mul_one, show (2^p-1) * (2^p * rep p k) = 2^p * ((2^p-1)*rep p k) by ring, ← aux,
      Nat.mul_succ, pow_add, Nat.mul_sub (2^p), Nat.mul_one, mul_comm (2^(p*k))]
  have := Nat.mul_le_mul_left (2^p) (show 0 < (2:ℕ)^(p*k) by positivity)
  omega

theorem rep_bit {p : ℕ} (hp : 0 < p) (k i : ℕ) (hi : i < p*k) :
    (rep p k).testBit i = true ↔ p ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [rep_succ hp, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hp.ne')]
    split
    next h =>
      rw [show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero _, fun d => by
        by_contra hc
        exact (Nat.not_le.mpr h) (Nat.le_of_dvd (by omega) d)⟩
    next h =>
      rw [ih _ (by rw [Nat.mul_succ] at hi; omega)]
      have he : i = i-p+p := by omega
      conv => rhs; rw [he]
      simp
def mark (p : ℕ) := (rep p (2096129 / p + 1)) <<< (p+p)
def sieve : ℕ → ℕ
  | 0 => 3
  | n+1 => sieve n ||| mark (n+2)
theorem mark_bit {p i : ℕ} (hp : 2 ≤ p) (hi : i ≤ 2096128) :
    (mark p).testBit i = true ↔ p+p ≤ i ∧ p ∣ i := by
  have big : 2096129 < p*(2096129/p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp (Nat.lt_succ_self _)
  rw [mark, Nat.testBit_shiftLeft]
  by_cases h : p+p ≤ i
  · simp only [h, true_and, decide_true, Bool.true_and]
    rw [rep_bit (by omega) _ _ (by omega)]
    conv => rhs; rw [show i = i-(p+p)+(p+p) by omega]
    exact (Nat.dvd_add_left (dvd_add (dvd_refl p) (dvd_refl p))).symm
  · simp [h]
theorem sieve_bit (k i : ℕ) (hi : i ≤ 2096128) :
    (sieve k).testBit i = true ↔ i < 2 ∨ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p+p ≤ i ∧ p ∣ i := by
  induction k with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2-1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · exact Or.inl
    · rintro (h|⟨p,a,b,_⟩) <;> omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, mark_bit (by omega) hi]
    constructor
    · rintro ((h|⟨p,a,b,c,d⟩)|e)
      · exact .inl h
      · exact .inr ⟨p,a,by omega,c,d⟩
      · exact .inr ⟨k+2,by omega,le_rfl,e⟩
    · rintro (h|⟨p,a,b,c,d⟩)
      · exact .inl (.inl h)
      by_cases z : p = k+2
      · subst p; exact .inr ⟨c,d⟩
      exact .inl (.inr ⟨p,a,by omega,c,d⟩)

theorem prime_bit {i : ℕ} (hi : i ≤ 2096128) :
    (sieve 1447).testBit i = false ↔ i.Prime := by
  rw [← Bool.not_eq_true, sieve_bit _ i hi]
  constructor
  · intro h
    have hl : 2 ≤ i := by by_contra! hr; exact h (.inl hr)
    by_contra np
    have h2 := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hs := Nat.minFac_sq_le_self (by omega : 0 < i) np
    refine h (.inr ⟨i.minFac,h2,?_,?_,Nat.minFac_dvd i⟩)
    · by_contra! he; nlinarith
    · nlinarith
  · rintro pr (h|⟨p,a,_,c,d⟩)
    · exact (not_lt.mpr pr.two_le) h
    · have := pr.eq_one_or_self_of_dvd p d
      omega


/-- Select one bit position in every 16-bit group, then add modulo 65535. -/
def lane (w k r : ℕ) := ((w &&& (rep 16 128 <<< r)) % 2^k * 2^(16-r)) % 65535
theorem lane_spec (w k r : ℕ) (hk : k ≤ 2048) (hr : r < 16) :
    lane w k r = ∑ i ∈ range k, if i%16 = r then (w.testBit i).toNat else 0 := by
  induction k with
  | zero => simp [lane, Nat.mod_one]
  | succ k ih =>
    have h := ih (by omega)
    have ht : (rep 16 128 <<< r).testBit k = true ↔ k%16 = r := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, rep_bit (by decide) _ _ (by omega)]
      omega
    have bound : (∑ i ∈ range k, if i%16 = r then (w.testBit i).toNat else 0) ≤ k := by
      simpa using (sum_le_sum (s := range k) (f := fun i => if i%16 = r then (w.testBit i).toNat else 0)
        (g := fun _ => (1:ℕ)) (fun i _ => by split <;> cases w.testBit i <;> decide))
    rw [sum_range_succ]
    unfold lane at *
    rw [pow_succ, Nat.mod_mul, add_mul, Nat.add_mod, h]
    let y := w &&& (rep 16 128 <<< r)
    have he : y.testBit k = true ↔ w.testBit k = true ∧ k%16 = r := by
      rw [Nat.testBit_and, Bool.and_eq_true, ht]
    rw [Nat.testBit_eq_decide_div_mod_eq (x := y), decide_eq_true_eq] at he
    have two := Nat.mod_lt (y / 2^k) (by decide : 0 < 2)
    by_cases e : k%16 = r
    · rw [if_pos e]
      cases hbit : w.testBit k with
      | false =>
        have hz : y / 2^k % 2 = 0 := by
          have hn : y / 2^k % 2 ≠ 1 := fun e => Bool.noConfusion ((he.mp e).1.symm.trans hbit)
          omega
        rw [hz]; simp only [mul_zero, zero_mul, Nat.zero_mod, add_zero, Bool.toNat_false]
        exact Nat.mod_eq_of_lt (by omega)
      | true =>
        have hz := he.mpr ⟨hbit,e⟩
        have hm : 2^k * 2^(16-r) % 65535 = 1 := by
          rw [← pow_add, show k+(16-r) = 16*(k/16+1) by omega, pow_mul, Nat.pow_mod]
          simp
        rw [hz,mul_one,hm, Bool.toNat_true]
        exact Nat.mod_eq_of_lt (by omega)
    · have hz : y / 2^k % 2 = 0 := by omega
      rw [if_neg e,hz]; simp only [mul_zero, zero_mul, Nat.zero_mod, add_zero]
      exact Nat.mod_eq_of_lt (by omega)

def pop (w k : ℕ) : ℕ := lane w k 0 + lane w k 1 + lane w k 2 + lane w k 3 + lane w k 4 + lane w k 5 + lane w k 6 + lane w k 7 + lane w k 8 + lane w k 9 + lane w k 10 + lane w k 11 + lane w k 12 + lane w k 13 + lane w k 14 + lane w k 15
theorem pop_spec (w k : ℕ) (hk : k ≤ 2048) :
    pop w k = ∑ i ∈ range k, (w.testBit i).toNat := by
  have eq : pop w k = ∑ r ∈ range 16, lane w k r := by
    norm_num [pop, sum_range_succ]
  rw [eq]
  have eq' := sum_congr (s₁ := range 16) rfl (fun r h => lane_spec w k r hk (mem_range.mp h))
  rw [eq', sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ (by decide)))]

/-- The number of primes strictly after T(k-1) and up to T(k). -/
def delta (k : ℕ) := k - pop (sieve 1447 >>> (k*(k-1)/2+1)) k
def pc : ℕ → ℕ
  | 0 => 0
  | k+1 => pc k + delta (k+1)
/-- Lower fixed-point approximation to the reciprocal prefix, scaled by 10^11. -/
def approx : ℕ → ℕ
  | 0 => 0
  | k+1 => approx k + 100000000000 / pc (k+1)
theorem pc_eq (k : ℕ) (hk : k ≤ 2047) : pc k = primeCountTriangular k := by
  induction k with
  | zero => exact Nat.primeCounting_zero.symm
  | succ k ih =>
    rw [pc, ih (by omega)]
    unfold primeCountTriangular Nat.primeCounting Nat.primeCounting'
    let a := k*(k+1)/2+1
    have ht : Nat.triangular (k+1) + 1 = a + (k+1) := by
      change (k+1)*(k+1+1)/2+1 = _
      rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
      dsimp [a]; omega
    rw [ht, Nat.count_add Nat.Prime a (k+1)]
    congr 1
    rw [delta, Nat.add_sub_cancel, mul_comm (k+1) k, pop_spec _ _ (by omega)]
    let w := sieve 1447 >>> a
    suffices aux : ∀ t ≤ k+1, Nat.count (fun j => Nat.Prime (a+j)) t +
        (∑ i ∈ range t, (w.testBit i).toNat) = t by
      have := aux (k+1) le_rfl
      change k + 1 - (∑ i ∈ range (k+1), (w.testBit i).toNat) = Nat.count (fun j => Nat.Prime (a+j)) (k+1)
      omega
    intro t ht'
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Nat.count_succ, sum_range_succ]
      have ek : k*(k+1) ≤ 2046 * 2047 := Nat.mul_le_mul (by omega) (by omega)
      have hb : w.testBit t = false ↔ Nat.Prime (a+t) := by
        dsimp only [w]
        rw [Nat.testBit_shiftRight]
        apply prime_bit
        dsimp [a]; omega
      have prev := iht (by omega)
      split
      next h => rw [hb.mpr h, Bool.toNat_false]; omega
      next h =>
        have b : w.testBit t = true := by simpa using mt hb.mp h
        rw [b, Bool.toNat_true]; omega

def val (i : ℕ) : ℚ := (primeCountTriangular i : ℚ)⁻¹
def pref (n : ℕ) := ∑ i ∈ range (n+1), val i
theorem mono : Monotone pref := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun i _ _ => by unfold val; positivity)
theorem sandwich (k : ℕ) (hk : k ≤ 2047) :
    (approx k:ℚ) ≤ 100000000000 * pref k ∧
    100000000000 * pref k ≤ (approx k:ℚ) + k := by
  induction k with
  | zero =>
    have h : primeCountTriangular 0 = 0 := Nat.primeCounting_zero
    simp [approx, pref, val, h]
  | succ k ih =>
    obtain ⟨l,r⟩ := ih (by omega)
    have step (x : ℕ) :
        ((100000000000 / x : ℕ) : ℚ) ≤ 100000000000 * (x:ℚ)⁻¹ ∧
        100000000000 * (x:ℚ)⁻¹ ≤ ((100000000000 / x : ℕ):ℚ) + 1 := by
      by_cases e : x = 0
      · simp [e]
      have xp : 0 < (x:ℚ) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ xp, div_le_iff₀ xp]
      constructor
      · exact_mod_cast Nat.div_mul_le_self 100000000000 x
      · exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero e)).mp
          (Nat.lt_succ_self (100000000000 / x))).le
    have hx : pref (k+1) = pref k + val (k+1) := sum_range_succ _ _
    rw [approx, pc_eq _ hk, hx, val, Nat.cast_add, Nat.cast_succ]
    obtain ⟨v,w⟩ := step (primeCountTriangular (k+1))
    constructor <;> linarith
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
/-- Critical endpoints only. The sieve is shared by all prefixes. -/
theorem records :
    approx 1 = 0 ∧
    approx 2 = 50000000000 ∧
    approx 3 = 83333333333 ∧
    approx 4 = 108333333333 ∧
    approx 5 = 124999999999 ∧
    approx 6 = 137499999999 ∧
    approx 7 = 148611111110 ∧
    approx 8 = 157702020200 ∧
    approx 9 = 164844877342 ∧
    approx 10 = 171094877342 ∧
    approx 12 = 181412337658 ∧
    approx 13 = 185579004324 ∧
    approx 17 = 198518819137 ∧
    approx 18 = 201082921701 ∧
    approx 21 = 207637787124 ∧
    approx 22 = 209489638975 ∧
    approx 34 = 224669413388 ∧
    approx 35 = 225546606370 ∧
    approx 55 = 237283974342 ∧
    approx 56 = 237683974342 ∧
    approx 102 = 248502951184 ∧
    approx 103 = 248644194121 ∧
    approx 113 = 249932359962 ∧
    approx 114 = 250050423716 ∧
    approx 240 = 257673427954 ∧
    approx 241 = 257704983649 ∧
    approx 1385 = 264843999034 ∧
    approx 1386 = 264845319880 ∧
    approx 2047 = 265453191546 := by decide +kernel

theorem diff (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Icc a b, (primeCountTriangular n : ℚ)⁻¹) = pref b - pref (a-1) := by
  have he : Icc a b = Ico a (b+1) := by ext; simp
  unfold pref
  rw [he, sum_Ico_eq_sub _ (by omega), Nat.sub_add_cancel ha]
  rfl

theorem ceiling (last : approx 2047 = 265453191546) (b : ℕ) :
    pref b < 271/100 := by
  have h := (sandwich 2047 le_rfl).2
  rw [last] at h
  by_cases hb : b ≤ 2047
  · exact (mono hb).trans_lt (by norm_num at h; linarith)
  have ht := OMA.R_OeisA262403_conjecture_4_R2.tail_bound
    (j := 2048) (k := b) (e := 11) (by decide) (by decide)
  rw [diff _ _ (by decide) (by omega), show 2048-1=2047 by rfl] at ht
  norm_num at ht h
  linarith

theorem avoid (a b c z l u v : ℕ) (ha : a ≤ 2047) (hc : c+1 ≤ 2047)
    (hx : approx a = l) (hy : approx c = u) (hz : approx (c+1) = v)
    (hl : u + c < l + 100000000000*z) (hu : l+a+100000000000*z < v) :
    pref b - pref a ≠ (z:ℚ) := by
  have h := sandwich a ha
  rw [hx] at h
  by_cases e : b ≤ c
  · have h' := (sandwich c (by omega)).2
    rw [hy] at h'
    have lt : (u:ℚ)+c < l+100000000000*(z:ℚ) := by exact_mod_cast hl
    linarith [mono e]
  · have h' := (sandwich (c+1) hc).1
    rw [hz] at h'
    have lt : (l:ℚ)+a+100000000000*(z:ℚ) < v := by exact_mod_cast hu
    linarith [mono (show c+1 ≤ b by omega)]

end Strip
open Strip Finset OeisA262403
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_OeisA262403_conjecture_4_R2.H1 := by
  intro a b ha hab _ z eq
  have pm : Monotone primeCountTriangular := by
    intro i j hij
    apply Nat.monotone_primeCounting
    exact Nat.div_le_div_right (Nat.mul_le_mul hij (by omega))
  have pos : 0 < (z:ℚ) := by
    rw [← eq]
    apply sum_pos _ (nonempty_Icc.mpr hab)
    intro i hi
    have hp := (by decide : 0 < primeCountTriangular 2).trans_le (pm (ha.trans (mem_Icc.mp hi).1))
    exact inv_pos.mpr (by exact_mod_cast hp)
  have zp : 0 < z := by exact_mod_cast pos
  rw [Strip.diff _ _ (by omega) hab] at eq
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p12,p13,p17,p18,p21,p22,p34,p35,p55,p56,p102,p103,p113,p114,p240,p241,p1385,p1386,p2047⟩ := records
  have cap := Strip.ceiling p2047 b
  have g₁ := (sandwich 10 (by decide)).1
  have g₂ := (sandwich 3 (by decide)).1
  have g₃ := (sandwich 1 (by decide)).1
  rw [p10] at g₁
  rw [p3] at g₂
  rw [p1] at g₃
  norm_num at g₁ g₂ g₃
  have cut (k : ℕ) (m : ℤ) (hk : k ≤ a-1)
      (hm : 271/100 ≤ pref k + (m:ℚ)) : z < m := by
    have : (z:ℚ) < (m:ℚ) := by linarith [mono hk]
    exact_mod_cast this
  have za : z < 3 := cut 1 3 (by omega) (by norm_num; linarith)
  have zb : 4 ≤ a → z < 2 := fun h => cut 3 2 (by omega) (by norm_num; linarith)
  have ac : a ≤ 10 := by
    by_contra! h
    have := cut 10 1 (by omega) (by norm_num; linarith)
    omega
  have cases' : (a = 2 ∧ z = 1) ∨
      (a = 2 ∧ z = 2) ∨
      (a = 3 ∧ z = 1) ∨
      (a = 3 ∧ z = 2) ∨
      (a = 4 ∧ z = 1) ∨
      (a = 5 ∧ z = 1) ∨
      (a = 6 ∧ z = 1) ∨
      (a = 7 ∧ z = 1) ∨
      (a = 8 ∧ z = 1) ∨
      (a = 9 ∧ z = 1) ∨
      (a = 10 ∧ z = 1) := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact avoid 1 b 3 1 _ _ _ (by decide) (by decide) p1 p3 p4 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 1 b 17 2 _ _ _ (by decide) (by decide) p1 p17 p18 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 2 b 7 1 _ _ _ (by decide) (by decide) p2 p7 p8 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 2 b 113 2 _ _ _ (by decide) (by decide) p2 p113 p114 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 3 b 12 1 _ _ _ (by decide) (by decide) p3 p12 p13 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 4 b 21 1 _ _ _ (by decide) (by decide) p4 p21 p22 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 5 b 34 1 _ _ _ (by decide) (by decide) p5 p34 p35 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 6 b 55 1 _ _ _ (by decide) (by decide) p6 p55 p56 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 7 b 102 1 _ _ _ (by decide) (by decide) p7 p102 p103 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 8 b 240 1 _ _ _ (by decide) (by decide) p8 p240 p241 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)
  · exact avoid 9 b 1385 1 _ _ _ (by decide) (by decide) p9 p1385 p1386 (by decide) (by decide) (by norm_num at eq ⊢; exact eq)

