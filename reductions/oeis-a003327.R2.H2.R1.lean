import OMAReductions.R_oeis_a003327_R2

-- Reduction oeis-a003327.R2.H2.R1 of step oeis-a003327.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a003327_R2_H2_R1

open OMA.S_oeis_a003327 (IsSumOfFourPositiveCubes)

/-!
Write P(t) for membership in A003327. For each n in the tail, consider
the pairs (i,j) of natural numbers for which P(n * 8^i * 27^j) holds.

The unconditional lemma smooth_multiple constructs a point of this set, with explicit
bounds on both coordinates. The identity comes from reflecting the four
signed roots 4+x, 4-x, 1+2x, -3-2x along (-1,-1,1,1). The cube sum before
and after reflection is 102-48x. Use x = X/Y in [0,1/8] and clear 3Y².

The two exchanges below take this point to each coordinate axis separately.
The third hypothesis fills a missing corner when both of its direct
successors are available. Induction then gives the origin.
-/

/-- Replace the denominator 2 by some power of 3. -/
def H1 : Prop :=
  ∀ n a b c d : ℕ, 7373170279914 < n →
    0 < a → 0 < b → 0 < c → 0 < d → n*8 = a^3+b^3+c^3+d^3 →
    ¬(2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d) →
    ∃ j x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      n*27^j = x^3+y^3+z^3+w^3

/-- Replace the denominator 3 by some power of 2. -/
def H2 : Prop :=
  ∀ n a b c d : ℕ, 7373170279914 < n →
    0 < a → 0 < b → 0 < c → 0 < d → n*27 = a^3+b^3+c^3+d^3 →
    ¬(3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d) →
    ∃ i x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      n*8^i = x^3+y^3+z^3+w^3

/-- Combine separate divisibility by 2 and by 3 on one level of the cubic form. -/
def H3 : Prop :=
  ∀ N a b c d u v w t : ℕ, 216*7373170279914 < N →
    0 < a → 0 < b → 0 < c → 0 < d →
    0 < u → 0 < v → 0 < w → 0 < t →
    N = (3*a)^3+(3*b)^3+(3*c)^3+(3*d)^3 →
    N = (2*u)^3+(2*v)^3+(2*w)^3+(2*t)^3 →
    ¬(2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d) →
    ¬(3 ∣ u ∧ 3 ∣ v ∧ 3 ∣ w ∧ 3 ∣ t) →
    ∃ x y z r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < r ∧
        N = (6*x)^3+(6*y)^3+(6*z)^3+(6*r)^3

/-- Each row extends coverage from l to h, after rescaling by 27^j / 8^i. -/
lemma cover {l n D : ℕ} (L : List (ℕ × ℕ × ℕ)) (hv :
    (L.foldr (fun z (f : ℕ → Bool) k =>
      decide (z.2.1 ≤ 83 ∧ z.2.2 ≤ 52 ∧ 96*8^z.2.1 ≤ k*27^z.2.2 ∧
        z.1*27^z.2.2 ≤ 102*8^z.2.1) && f z.1) (fun k => decide (768 ≤ k))) l = true)
    (hl : l*D ≤ n) (hu : n < 768*D) :
    ∃ i j : ℕ, i ≤ 83 ∧ j ≤ 52 ∧
      96*D*8^i ≤ n*27^j ∧ n*27^j ≤ 102*D*8^i := by
  induction L generalizing l with
  | nil =>
    have hh : 768 ≤ l := by simpa [List.foldr] using hv
    exact False.elim (hu.not_ge ((Nat.mul_le_mul_right D hh).trans hl))
  | cons z tail ih =>
    obtain ⟨h,i,j⟩ := z
    simp only [List.foldr, Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hi,hj,h₁,h₂⟩,ht⟩ := hv
    by_cases he : h*D ≤ n
    · exact ih ht he
    refine ⟨i,j,hi,hj,?_,?_⟩
    · linarith only [Nat.mul_le_mul_right D h₁, Nat.mul_le_mul_right (27^j) hl]
    · linarith only [Nat.mul_le_mul_right D h₂, Nat.mul_le_mul_right (27^j) (le_of_not_ge he)]

/-- A certificate covering [96, 768) with 53 overlapping intervals. -/
lemma annulus {n D : ℕ} (hl : 96*D ≤ n) (hu : n < 768*D) :
    ∃ i j : ℕ, i ≤ 83 ∧ j ≤ 52 ∧
      96*D*8^i ≤ n*27^j ∧ n*27^j ≤ 102*D*8^i := by
  exact cover [
    (102,0,0), (105,65,41), (109,46,29), (114,27,17), (119,8,5),
    (123,73,46), (128,54,34), (133,35,22), (139,16,10), (144,81,51),
    (150,62,39), (156,43,27), (163,24,15), (169,5,3), (175,70,44),
    (183,51,32), (190,32,20), (198,13,8), (205,78,49), (214,59,37),
    (222,40,25), (232,21,13), (241,2,1), (250,67,42), (260,48,30),
    (271,29,18), (282,10,6), (292,75,47), (304,56,35), (317,37,23),
    (330,18,11), (342,83,52), (356,64,40), (371,45,28), (386,26,16),
    (402,7,4), (416,72,45), (433,53,33), (451,34,21), (470,15,9),
    (487,80,50), (507,61,38), (528,42,26), (550,23,14), (573,4,2),
    (593,69,43), (617,50,31), (643,31,19), (670,12,7), (693,77,48),
    (722,58,36), (752,39,24), (783,20,12)] (by decide +kernel) hl hu

lemma choose_powers {n : ℕ} (hn : 96 ≤ n) :
    ∃ i j : ℕ, i ≤ Nat.log 8 n + 83 ∧ j ≤ 52 ∧
      96*(2^i)^3 ≤ n*(3^j)^3 ∧ n*(3^j)^3 ≤ 102*(2^i)^3 := by
  let k := Nat.log 8 (n/96)
  have hk : 8^k ≤ n/96 := Nat.pow_log_le_self _ (by omega)
  have hk' : n/96 < 8^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hh : k ≤ Nat.log 8 n := Nat.log_mono_right (Nat.div_le_self _ _)
  rw [pow_succ] at hk'
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := annulus (n:=n) (D:=8^k) (by omega) (by omega)
  refine ⟨k+i,j,by omega,hj,?_,?_⟩ <;>
    rw [pow_right_comm 2, pow_right_comm 3, pow_add,←mul_assoc] <;> assumption

lemma identity (X Y : ℤ) :
    (Y^2+11*X*Y+3*X^2)^3 + (Y^2+5*X*Y+3*X^2)^3 +
    (14*Y^2-2*X*Y-3*X^2)^3 + (2*Y^2-14*X*Y-3*X^2)^3 =
    27*Y^5*(102*Y-48*X) := by ring

lemma make {n u v : ℕ} (hu : 0 < u) (hl : 96*u^3 ≤ n*v^3) (hh : n*v^3 ≤ 102*u^3) :
    IsSumOfFourPositiveCubes (n*(6912*u^5*v)^3) := by
  let Y : ℤ := 48*(u:ℤ)^3
  let X : ℤ := 102*(u:ℤ)^3 - (n:ℤ)*v^3
  have hy : 0 < Y := by dsimp [Y];positivity
  have hx : 0 ≤ X := sub_nonneg.mpr (by exact_mod_cast hh)
  have hxy : 8*X ≤ Y := by
    have h : (96:ℤ)*u^3 ≤ (n:ℤ)*v^3 := by exact_mod_cast hl
    dsimp [X,Y]
    linarith
  have h₁ : 0 < Y^2+11*X*Y+3*X^2 := by positivity
  have h₂ : 0 < Y^2+5*X*Y+3*X^2 := by positivity
  have h₃ : 0 < 14*Y^2-2*X*Y-3*X^2 := by nlinarith
  have h₄ : 0 < 2*Y^2-14*X*Y-3*X^2 := by nlinarith
  refine ⟨(Y^2+11*X*Y+3*X^2).toNat,(Y^2+5*X*Y+3*X^2).toNat,
    (14*Y^2-2*X*Y-3*X^2).toNat,(2*Y^2-14*X*Y-3*X^2).toNat,
    by omega, by omega, by omega, by omega, ?_⟩
  zify
  rw [Int.toNat_of_nonneg h₁.le,Int.toNat_of_nonneg h₂.le,
    Int.toNat_of_nonneg h₃.le,Int.toNat_of_nonneg h₄.le,identity]
  dsimp [X,Y]
  ring

/-- Unconditional positive solution with no denominator primes outside 2 and 3. -/
lemma smooth_multiple {n : ℕ} (hn : 96 ≤ n) :
    ∃ a b : ℕ, a ≤ 5*Nat.log 8 n + 423 ∧ b ≤ 55 ∧ IsSumOfFourPositiveCubes (n*(2^a*3^b)^3) := by
  obtain ⟨i,j,hi,hj,hl,hu⟩ := choose_powers hn
  have h := make (by positivity) hl hu
  refine ⟨8+i*5,3+j,by omega,by omega,?_⟩
  rw [show 2^(8+i*5)*3^(3+j) = 6912*(2^i)^5*3^j by rw [pow_add,pow_add,pow_mul];ring]
  exact h

lemma clear_factor {p n a b c d : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : n*p^3 = a^3+b^3+c^3+d^3)
    (hh : p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d) : IsSumOfFourPositiveCubes n := by
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,⟨w,rfl⟩⟩ := hh
  refine ⟨x,y,z,w,Nat.pos_of_mul_pos_left ha,Nat.pos_of_mul_pos_left hb,
    Nat.pos_of_mul_pos_left hc,Nat.pos_of_mul_pos_left hd,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp 3)
  rw [he]
  ring

lemma up {n p : ℕ} (hp : 0 < p) (h : IsSumOfFourPositiveCubes n) :
    IsSumOfFourPositiveCubes (n*p^3) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := h
  exact ⟨p*a,p*b,p*c,p*d,by positivity,by positivity,by positivity,by positivity,by ring⟩

lemma trade_two (h : H1) (n : ℕ) (hn : 7373170279914 < n)
    (hf : IsSumOfFourPositiveCubes (n*8)) :
    ∃ j : ℕ, IsSumOfFourPositiveCubes (n*27^j) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := hf
  by_cases hdv : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d
  · exact ⟨0,by simpa using clear_factor (n:=n) (by decide) ha hb hc hd he hdv⟩
  exact h n a b c d hn ha hb hc hd he hdv

lemma trade_three (h : H2) (n : ℕ) (hn : 7373170279914 < n)
    (hf : IsSumOfFourPositiveCubes (n*27)) :
    ∃ i : ℕ, IsSumOfFourPositiveCubes (n*8^i) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := hf
  by_cases hdv : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d
  · exact ⟨0,by simpa using clear_factor (n:=n) (by decide) ha hb hc hd he hdv⟩
  exact h n a b c d hn ha hb hc hd he hdv

/-- Each exchange decreases the first exponent by one. The second may grow. -/
lemma transfer {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (step : ∀ t : ℕ, 7373170279914 < t → IsSumOfFourPositiveCubes (t*p) →
      ∃ k : ℕ, IsSumOfFourPositiveCubes (t*q^k))
    {n : ℕ} (hn : 7373170279914 < n) (i j : ℕ)
    (h : IsSumOfFourPositiveCubes (n*p^i*q^j)) :
    ∃ k : ℕ, IsSumOfFourPositiveCubes (n*q^k) := by
  induction i generalizing j with
  | zero => exact ⟨j,by simpa using h⟩
  | succ i ih =>
    have hlt : 7373170279914 < n*p^i*q^j :=
      (hn.trans_le (Nat.le_mul_of_pos_right n (pow_pos hp _))).trans_le
        (Nat.le_mul_of_pos_right _ (pow_pos hq _))
    rw [pow_succ,←mul_assoc,mul_right_comm _ p] at h
    obtain ⟨k,hk⟩ := step _ hlt h
    exact ih (j+k) (by rw [pow_add,←mul_assoc]; exact hk)

lemma meet (h : H3) {n : ℕ} (hn : 7373170279914 < n)
    (hy : IsSumOfFourPositiveCubes (n*8)) (hz : IsSumOfFourPositiveCubes (n*27)) :
    IsSumOfFourPositiveCubes n := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := hy
  obtain ⟨u,v,w,t,hu,hv,hw,ht,hf⟩ := hz
  by_cases h₂ : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d
  · exact clear_factor (by decide) ha hb hc hd he h₂
  by_cases h₃ : 3 ∣ u ∧ 3 ∣ v ∧ 3 ∣ w ∧ 3 ∣ t
  · exact clear_factor (by decide) hu hv hw ht hf h₃
  obtain ⟨x,y,z,r,hx,hy,hz,hr,hg⟩ := h (216*n) a b c d u v w t
    (by omega) ha hb hc hd hu hv hw ht (by linarith only [he]) (by linarith only [hf]) h₂ h₃
  exact ⟨x,y,z,r,hx,hy,hz,hr,by linarith only [hg]⟩

/-- Fill the corner below one immediate 2-lift and a possibly distant 3-lift. -/
lemma column (h : H3) {n : ℕ} (hn : 7373170279914 < n)
    (hx : IsSumOfFourPositiveCubes (n*8)) (j : ℕ)
    (hy : IsSumOfFourPositiveCubes (n*27^j)) : IsSumOfFourPositiveCubes n := by
  induction j generalizing n with
  | zero => simpa using hy
  | succ j ih =>
    rw [pow_succ',←mul_assoc] at hy
    have hh := up (by decide : 0 < 3) hx
    apply meet h hn hx
    exact ih (by omega) (by rw [mul_right_comm]; exact hh) hy

/-- Two inductions suffice even when the two axis intercepts are very large. -/
lemma patch (h : H3) {n : ℕ} (hn : 7373170279914 < n)
    (i j : ℕ) (hx : IsSumOfFourPositiveCubes (n*8^i))
    (hy : IsSumOfFourPositiveCubes (n*27^j)) : IsSumOfFourPositiveCubes n := by
  induction i generalizing n with
  | zero => simpa using hx
  | succ i ih =>
    rw [pow_succ',←mul_assoc] at hx
    have hh := up (by decide : 0 < 2) hy
    apply column h hn _ j hy
    exact ih (by omega) hx (by rw [mul_right_comm]; exact hh)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003327_R2.H2 := by
  intro ht hu hv n hn
  obtain ⟨a,b,_,_,hf⟩ := smooth_multiple (n:=n) (by omega)
  rw [mul_pow,pow_right_comm 2,pow_right_comm 3,←mul_assoc] at hf
  change IsSumOfFourPositiveCubes (n*8^a*27^b) at hf
  obtain ⟨j,hj⟩ := transfer (by decide) (by decide) (trade_two ht) hn a b hf
  rw [mul_right_comm] at hf
  obtain ⟨i,hi⟩ := transfer (by decide) (by decide) (trade_three hu) hn b a hf
  exact patch hv hn i j hi hj

end OMA.R_oeis_a003327_R2_H2_R1
