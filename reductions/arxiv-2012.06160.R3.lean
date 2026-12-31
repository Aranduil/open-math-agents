import OMAStatements.S_arxiv_2012_06160

/-!
# Normalization, low-degree maps and half-degree factorization for Conjecture 4.4

Credit: @MattGaiser. The low-degree models follow the approach of Kiermaier,
Kurz, Solé, Stoll and Wassermann, §4 of arXiv:2012.06160. The second map
uses the alternating discriminant to reach their genus-two sextic.

We prove the integral normalization for all odd degrees at least three.
In higher degrees we prove that three signed powers of half the shifted
degree are represented by binary quadratic forms with the same arguments.
The half-degree identities were suggested by the earlier @MattGaiser agent
a135508. We keep a factor of two to avoid any parity assumption on the gcd.
-/

open Finset OMA.S_arxiv_2012_06160

namespace OMA.R_arxiv_2012_06160_R3

private def row (n : ℕ) (x y : ℚ) := ∑ i ∈ range (n+1), x^i * y^(n-i)

private lemma row_step (n : ℕ) (x y : ℚ) :
    row (n+1) x y = x * row n x y + y^(n+1) := by
  unfold row
  rw [sum_range_succ', mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub, pow_succ' x, tsub_zero, pow_zero, one_mul, mul_assoc]

private lemma row_flip (n : ℕ) (x y : ℚ) : row n x y = row n y x := by
  unfold row
  rw [← sum_range_reflect (fun i => x^i * y^(n-i))]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := by simpa using mem_range.mp hi
  simp [Nat.sub_sub_self h, mul_comm]

private lemma row_geom (n : ℕ) (x y : ℚ) :
    row n x y * (x-y) = x^(n+1) - y^(n+1) := by
  simpa [row] using geom_sum₂_mul x y (n+1)

private lemma expand (n : ℕ) (x y z : ℚ) :
    monomialSum n x y z = ∑ i ∈ range (n+1), x^i * row (n-i) y z := by
  unfold monomialSum row
  apply sum_congr rfl
  intro i hi
  have h : n+1-i = n-i+1 := by have := mem_range.mp hi; omega
  rw [h, mul_sum]
  simp only [mul_assoc]

private lemma step (n : ℕ) (x y z : ℚ) :
    monomialSum (n+1) x y z = x * monomialSum n x y z + row (n+1) y z := by
  rw [expand, expand, sum_range_succ', mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub, pow_succ' x, tsub_zero, pow_zero, one_mul, mul_assoc]

private lemma flip (n : ℕ) (x y z : ℚ) :
    monomialSum n x y z = monomialSum n x z y := by
  rw [expand, expand]
  exact sum_congr rfl fun i _ => by rw [row_flip _ y z]

private lemma diff (n : ℕ) (x y z : ℚ) :
    monomialSum n x y z * (x-y) = row (n+1) x z - row (n+1) y z := by
  induction n with
  | zero => simp [monomialSum, row, sum_range_succ]
  | succ n ih =>
    rw [step, row_step (n+1) x, row_step (n+1) y]
    linear_combination x * ih

private lemma swap (n : ℕ) (x y z : ℚ) :
    monomialSum n x y z = monomialSum n y x z := by
  by_cases h : x = y
  · rw [h]
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  linear_combination diff n x y z + diff n y x z

private lemma scale (n : ℕ) (x y z t : ℚ) :
    monomialSum n (t*x) (t*y) (t*z) = t^n * monomialSum n x y z := by
  unfold monomialSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  have e : i+j+(n-i-j) = n := by omega
  simp only [mul_pow]
  calc
    _ = t^(i+j+(n-i-j)) * (x^i * y^j * z^(n-i-j)) := by rw [pow_add, pow_add]; ring
    _ = _ := by rw [e]

private lemma positive {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (n : ℕ) :
    0 < monomialSum n x y z := by
  apply sum_pos _ (by simp)
  intro i hi
  apply sum_pos _ (by have := mem_range.mp hi; simp; omega)
  intro j _
  positivity

private lemma at_zero {n : ℕ} (hn : Odd n) {x y : ℚ}
    (h : monomialSum n 0 x y = 0) : x+y = 0 := by
  have hr : row n x y = 0 := by
    cases n with
    | zero => simp [monomialSum] at h
    | succ n => simpa [step] using h
  have he : Even (n+1) := hn.add_odd (by decide)
  have hab : |x| = |y| := by
    apply (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (Nat.succ_ne_zero _)).mp
    rw [he.pow_abs, he.pow_abs]
    exact sub_eq_zero.mp (by rw [← row_geom, hr, zero_mul])
  rcases abs_eq_abs.mp hab with e|e
  · subst y
    have hxx : row n x x = (n+1:ℚ)*x^n := by
      unfold row
      calc
        _ = ∑ _i ∈ range (n+1), x^n := by
          apply sum_congr rfl
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hi; omega)]
        _ = _ := by simp
    rw [hxx] at hr
    have hx := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_left (by positivity))
    simp [hx]
  · exact add_eq_zero_iff_eq_neg.mpr e

private lemma signs {n : ℕ} {x y z : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : monomialSum n x y z = 0) :
    ∃ a b c : ℚ, 0 < b ∧ b ≤ a ∧ 0 < c ∧ monomialSum n a b (-c) = 0 := by
  have arrange {u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : w < 0)
      (e : monomialSum n u v w = 0) :
      ∃ a b c : ℚ, 0 < b ∧ b ≤ a ∧ 0 < c ∧ monomialSum n a b (-c) = 0 := by
    rcases le_total u v with l | l
    · exact ⟨v, u, -w, hu, l, neg_pos.mpr hw, by rw [neg_neg, swap, e]⟩
    · exact ⟨u, v, -w, hv, l, neg_pos.mpr hw, by rw [neg_neg, e]⟩
  have rev : monomialSum n (-x) (-y) (-z) = 0 := by
    simpa [h] using scale n x y z (-1)
  rcases lt_or_gt_of_ne hx with X|X <;> rcases lt_or_gt_of_ne hy with Y|Y <;>
    rcases lt_or_gt_of_ne hz with Z|Z
  · exact False.elim ((positive (neg_pos.mpr X) (neg_pos.mpr Y) (neg_pos.mpr Z) n).ne' rev)
  · exact arrange (neg_pos.mpr X) (neg_pos.mpr Y) (neg_neg_of_pos Z) rev
  · exact arrange (neg_pos.mpr X) (neg_pos.mpr Z) (neg_neg_of_pos Y) (by rw [flip, rev])
  · exact arrange Y Z X (by rw [flip, swap, h])
  · exact arrange (neg_pos.mpr Y) (neg_pos.mpr Z) (neg_neg_of_pos X) (by rw [flip, swap, rev])
  · exact arrange X Z Y (by rw [flip, h])
  · exact arrange X Y Z h
  · exact False.elim ((positive X Y Z n).ne' h)

private lemma clear_den {n : ℕ} {a b c : ℚ} (hb : 0 < b) (ha : b ≤ a) (hc : 0 < c)
    (h : monomialSum n a b (-c) = 0) :
    ∃ A B C : ℤ, 0 < B ∧ B ≤ A ∧ 0 < C ∧ monomialSum n A B (-(C:ℚ)) = 0 := by
  let t : ℚ := (a.den:ℚ) * b.den * c.den
  have ht : 0 < t := by
    have := a.den_pos
    have := b.den_pos
    have := c.den_pos
    unfold t
    positivity
  have mul_den (r : ℚ) : (r.den:ℚ) * r = r.num := by
    rw [mul_comm]
    exact (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp r.num_div_den |>.symm
  let A : ℤ := a.num * b.den * c.den
  let B : ℤ := a.den * b.num * c.den
  let C : ℤ := a.den * b.den * c.num
  have ea : (A:ℚ) = t*a := by unfold A t; push_cast; rw [← mul_den a]; ring
  have eb : (B:ℚ) = t*b := by unfold B t; push_cast; rw [← mul_den b]; ring
  have ec : (C:ℚ) = t*c := by unfold C t; push_cast; rw [← mul_den c]; ring
  refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0:ℚ) < B by rw [eb]; positivity)
  · exact_mod_cast (show (B:ℚ) ≤ A by rw [ea, eb]; exact mul_le_mul_of_nonneg_left ha ht.le)
  · exact_mod_cast (show (0:ℚ) < C by rw [ec]; positivity)
  · rw [ea, eb, ec, ← mul_neg, scale, h, mul_zero]

/-- Every common prime factor propagates to the third coordinate. -/
private lemma propagate {n p : ℕ} {a b c : ℤ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ a) (hb : (p:ℤ) ∣ b)
    (h : monomialSum n a b (-(c:ℚ)) = 0) : (p:ℤ) ∣ c := by
  have e : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i),
      a^i * b^j * (-c)^(n-i-j)) = 0 := by
    unfold monomialSum at h
    exact_mod_cast h
  rw [sum_range_succ', tsub_zero, sum_range_succ' (fun j => a^0*b^j*(-c)^(n-0-j))] at e
  have hu : (p:ℤ) ∣ ∑ i ∈ range n, ∑ j ∈ range (n+1-(i+1)),
      a^(i+1) * b^j * (-c)^(n-(i+1)-j) := by
    apply dvd_sum
    intro i _
    apply dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ha.trans (dvd_pow_self a (by omega))) _) _
  have hv : (p:ℤ) ∣ ∑ j ∈ range n, a^0*b^(j+1)*(-c)^(n-0-(j+1)) := by
    apply dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hb.trans (dvd_pow_self b (by omega))) _) _
  have hw : (p:ℤ) ∣ (-c)^n := by
    rw [← add_assoc] at e
    have hh := hu.add hv
    rw [eq_neg_of_add_eq_zero_left e] at hh
    simpa using hh
  rw [Int.natCast_dvd, Int.natAbs_pow, Int.natAbs_neg] at hw
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hw)

private lemma primitive {n : ℕ}
    (ex : ∃ a b c : ℤ, 0 < b ∧ b ≤ a ∧ 0 < c ∧ monomialSum n a b (-(c:ℚ)) = 0) :
    ∃ a b c : ℤ, IsCoprime a b ∧ 0 < b ∧ b ≤ a ∧ 0 < c ∧
      monomialSum n a b (-(c:ℚ)) = 0 := by
  classical
  let P (k : ℕ) := ∃ a b c : ℤ, b.natAbs = k ∧ 0 < b ∧ b ≤ a ∧ 0 < c ∧
    monomialSum n a b (-(c:ℚ)) = 0
  have ep : ∃ k, P k := by
    obtain ⟨a,b,c,h⟩ := ex
    exact ⟨_,a,b,c,rfl,h⟩
  obtain ⟨a,b,c,hk,hb,ha,hc,h⟩ := Nat.find_spec ep
  refine ⟨a,b,c,?_,hb,ha,hc,h⟩
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra bad
  obtain ⟨p,hp,da,db⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have dc := propagate hp (Int.natCast_dvd.mpr da) (Int.natCast_dvd.mpr db) h
  obtain ⟨A,rfl⟩ := Int.natCast_dvd.mpr da
  obtain ⟨B,rfl⟩ := Int.natCast_dvd.mpr db
  obtain ⟨C,rfl⟩ := dc
  have pp : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hB : 0 < B := pos_of_mul_pos_right hb pp.le
  have hC : 0 < C := pos_of_mul_pos_right hc pp.le
  have hA : B ≤ A := le_of_mul_le_mul_left ha pp
  push_cast at h
  rw [← mul_neg, scale] at h
  have hh := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have small := Nat.find_min' ep (show P B.natAbs from ⟨A,B,C,rfl,hB,hA,hC,hh⟩)
  rw [← hk, Int.natAbs_mul, Int.natAbs_natCast] at small
  have lt := Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < B.natAbs by omega)
  exact (not_lt_of_ge small) (by simpa using lt)

/-- Comparison of the two secants at the largest positive coordinate. -/
private lemma ordered {n : ℕ} (hn : Odd n) {a b c : ℚ}
    (hb : 0 < b) (ha : b ≤ a) (hc : 0 < c)
    (h : monomialSum n a b (-c) = 0) :
    a < c ∧ (a = b → c^(n+2) + a^(n+2) = (a+c)*((n:ℚ)+2)*a^(n+1)) := by
  have A := hb.trans_le ha
  have same : row (n+1) b a = row (n+1) (-c) a := by
    have e := diff n b (-c) a
    rw [flip n b, swap n b, h, zero_mul] at e
    exact sub_eq_zero.mp e.symm
  have geom : row (n+1) b a * (a+c) = a^(n+2) + c^(n+2) := by
    have ho : Odd (n+2) := by obtain ⟨k,rfl⟩ := hn; exact ⟨k+1,by omega⟩
    rw [same, row_flip, ← sub_neg_eq_add, row_geom, ho.neg_pow, sub_neg_eq_add]
  constructor
  · by_contra! hle
    have pos : 0 < row n b a := by
      unfold row
      exact sum_pos (fun _ _ => by positivity) (by simp)
    have lt : a^(n+1) < row (n+1) b a := by
      rw [row_step]
      exact lt_add_of_pos_left _ (mul_pos hb pos)
    have big := mul_lt_mul_of_pos_right lt (show 0 < a+c by positivity)
    rw [geom, mul_add, ← pow_succ] at big
    have small := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hle (n+1)) hc.le
    rw [← pow_succ] at small
    exact (not_lt_of_ge small) (lt_of_add_lt_add_left big)
  · rintro rfl
    have r : row (n+1) a a = ((n:ℚ)+2)*a^(n+1) := by
      unfold row
      calc
        _ = ∑ _i ∈ range (n+1+1), a^(n+1) := by
          apply sum_congr rfl
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hi; omega)]
        _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    rw [r] at geom
    linear_combination -geom

private lemma growth (n : ℕ) (hn : 3 ≤ n) : 2*((n:ℚ)+2) < 2^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ _ (n+1)]
    push_cast
    linarith

/-- The only possible equal positive pair in primitive coordinates is (1,1).
The remaining coordinate would then lie strictly between 1 and 2. -/
theorem normalize {n : ℕ} (hn : Odd n) (hd : 3 ≤ n) {x y z : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : monomialSum n x y z = 0) :
    ∃ a b c : ℤ, IsCoprime a b ∧ 0 < b ∧ b < a ∧ a < c ∧
      monomialSum n a b (-(c:ℚ)) = 0 := by
  obtain ⟨u,v,w,hv,hu,hw,e⟩ := signs hx hy hz h
  obtain ⟨a,b,c,cop,hb,ha,hc,eq⟩ := primitive (clear_den hv hu hw e)
  obtain ⟨ac,diag⟩ := ordered hn (by exact_mod_cast hb) (by exact_mod_cast ha)
    (by exact_mod_cast hc) eq
  have ac' : a < c := by exact_mod_cast ac
  refine ⟨a,b,c,cop,hb,ha.lt_of_ne ?_,ac',eq⟩
  rintro rfl
  have unit := Int.isUnit_iff.mp (cop.isUnit_of_dvd (dvd_refl _))
  have be : b = 1 := by omega
  have hc2 : (2:ℚ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have d := diag rfl
  rw [be] at d
  simp only [Int.cast_one, one_pow, mul_one] at d
  have cn : 0 < (c:ℚ) := by linarith
  have ln := (growth n hd).trans_le (pow_le_pow_left₀ (by norm_num) hc2 (n+1))
  have high := mul_lt_mul_of_pos_right ln cn
  rw [← pow_succ] at high
  have lt := mul_lt_mul_of_pos_right (show 1+(c:ℚ) < 2*c by linarith)
    (show 0 < (n:ℚ)+2 by positivity)
  linarith

/-- A cubic point with three nonzero coordinates gives an affine point
strictly below the known abscissa, by projection using the sum of the
two positive coordinates. -/
theorem cubic_map {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : monomialSum 3 a b (-c) = 0) :
    ∃ X Y : ℚ, 0 < X ∧ X < 10 ∧ Y^2 = X^3 - 5*X^2 - 100 := by
  have s : (a+b-c)*(a^2+b^2+c^2) = a*b*c := by
    norm_num [monomialSum, sum_range_succ] at h
    linear_combination h
  have hs : 0 < a+b-c := pos_of_mul_pos_left (s.symm ▸ (by positivity : 0 < a*b*c))
    (by positivity)
  let D := 2*(a+b)-c
  have hd : 0 < D := by unfold D; linarith
  have aux : 4*(a-b)^2*D - 10*c^3 + 5*c^2*D + D^3 = 0 := by
    unfold D
    linear_combination 16*s
  refine ⟨10*c/D,20*(a-b)/D,by positivity,(div_lt_iff₀ hd).mpr ?_,?_⟩
  · unfold D
    linarith
  · field_simp
    linear_combination 100*aux

/-- Eliminate the product of the normalized roots from the discriminant.
This is the change of variable which sends the point at infinity to t = -1. -/
private lemma sextic {q r v : ℚ} (hq : q < 0)
    (hr : (3-2*q)*r = 4*q - 1 - 3*q^2)
    (hv : v^2 = q^2 - 4*q^3 - 4*r - 27*r^2 + 18*q*r) :
    ∃ t w : ℚ, -1 < t ∧ t < 0 ∧
      w^2 = -3*t^6 + 8*t^5 - 28*t^4 - 30*t^3 + 40*t^2 + 16*t - 15 := by
  have h : (v*(3-2*q))^2 = -16*q^5 - 83*q^4 + 270*q^3 - 265*q^2 + 106*q - 15 := by
    linear_combination (3-2*q)^2*hv +
      ((18*q-4-27*r)*(3-2*q)-27*(4*q-1-3*q^2))*hr
  have hp : 0 < 1-q := by linarith
  refine ⟨q/(1-q), v*(3-2*q)/(1-q)^3, (lt_div_iff₀ hp).mpr (by linarith),
    div_neg_of_neg_of_pos hq hp, ?_⟩
  rw [div_pow, h]
  field_simp
  ring

/-- Explicit quotient by cyclic permutations, retaining the sign of the
Vandermonde. The trace cannot vanish since the pair sum is negative. -/
theorem quintic_map {a b c : ℚ} (hb : 0 < b) (ha : b < a) (hc : a < c)
    (h : monomialSum 5 a b (-c) = 0) :
    ∃ t w : ℚ, -1 < t ∧ t < 0 ∧
      w^2 = -3*t^6 + 8*t^5 - 28*t^4 - 30*t^3 + 40*t^2 + 16*t - 15 := by
  let S := a+b-c
  let P := a*b-a*c-b*c
  let R := -(a*b*c)
  let V := (a-b)*(b+c)*(a+c)
  have ha' := hb.trans ha
  have hc' := ha'.trans hc
  have hp : P < 0 := by
    unfold P
    linarith [mul_lt_mul_of_pos_right hc hb, mul_pos ha' hc']
  have hr : R < 0 := neg_neg_of_pos (by positivity)
  have eq : S^5 - 4*S^3*P + 3*S*P^2 + (3*S^2-2*P)*R = 0 := by
    norm_num [monomialSum, sum_range_succ] at h
    unfold S P R
    linear_combination h
  have hs : S ≠ 0 := by
    intro he
    rw [he] at eq
    simp [hp.ne,hr.ne] at eq
  have disc : V^2 = S^2*P^2 - 4*P^3 - 4*S^3*R - 27*R^2 + 18*S*P*R := by
    unfold V S P R
    ring
  apply sextic (q := P/S^2) (r := R/S^3) (v := V/S^3)
  · exact div_neg_of_neg_of_pos hp (sq_pos_of_ne_zero hs)
  · field_simp
    linear_combination eq
  · field_simp
    linear_combination disc

/-- The even secant row is a difference of two squares with a weight. -/
private lemma row_square (m : ℕ) {x y : ℚ} (hne : x ≠ y) :
    row (2*(m+1)) x y = row (m+1) x y ^ 2 - x*y*(row m x y)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne))
  rw [sub_mul, mul_assoc (x*y), ← mul_pow, ← mul_pow, row_geom, row_geom,
    pow_two, ← mul_assoc, row_geom, pow_succ _ (2*(m+1)), pow_succ y (2*(m+1)),
    pow_mul, pow_mul y, pow_succ _ (m+1), pow_succ y (m+1)]
  ring

private lemma power_rep (k : ℕ) (x y z : ℚ) :
    x^(k+2) = monomialSum (k+2) x y z - (y+z)*monomialSum (k+1) x y z +
      y*z*monomialSum k x y z := by
  rw [swap (k+2) x, swap (k+1) x, swap k x]
  have rr := row_step (k+1) z x
  rw [row_flip (k+2) z, row_flip (k+1) z] at rr
  linear_combination -step (k+1) y x z + z * step k y x z - rr

private lemma split_half (k : ℕ) {x y z : ℚ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : monomialSum (2*k+3) x y z = 0) :
    monomialSum (k+1) x y z *
      (2*monomialSum (k+2) x y z - (x+y+z)*monomialSum (k+1) x y z) =
      -(x*y*z)*(monomialSum k x y z)^2 := by
  have e := diff (2*k+3) x y z
  rw [h, zero_mul, show 2*k+3+1 = 2*(k+1+1) by omega,
    row_square (k+1) xz, row_square (k+1) yz] at e
  have aux (j : ℕ) (u v : ℚ) :
      row (j+1) v z = monomialSum (j+1) u v z - u*monomialSum j u v z := by
    rw [step]; ring
  rw [aux (k+1) y, aux k y, aux (k+1) x, aux k x, swap (k+2) y,
    swap (k+1) y, swap k y] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
  linear_combination -e

private lemma integral (j : ℕ) (a b z : ℤ) :
    ∃ t : ℤ, monomialSum j a b z = (t:ℚ) := by
  refine ⟨∑ i ∈ range (j+1), ∑ l ∈ range (j+1-i), a^i * b^l * z^(j-i-l), ?_⟩
  unfold monomialSum
  push_cast
  rfl

/-- Integer identities in three consecutive degrees near half the original degree. -/
theorem half_data (k : ℕ) {a b c : ℤ} (hb : 0 < b) (ha : b < a) (hc : a < c)
    (h : monomialSum (2*k+3) a b (-(c:ℚ)) = 0) :
    ∃ A D C : ℤ, D*(2*C-(a+b-c)*D) = a*b*c*A^2 ∧
      a^(k+2) = C - (b-c)*D - b*c*A ∧
      b^(k+2) = C - (a-c)*D - a*c*A ∧
      (-c)^(k+2) = C - (a+b)*D + a*b*A := by
  obtain ⟨A,hA⟩ := integral k a b (-c)
  obtain ⟨D,hD⟩ := integral (k+1) a b (-c)
  obtain ⟨C,hC⟩ := integral (k+2) a b (-c)
  push_cast at hA hD hC
  have B : (0:ℚ) < b := by exact_mod_cast hb
  have L : (b:ℚ) < a := by exact_mod_cast ha
  have U : (a:ℚ) < c := by exact_mod_cast hc
  have e := split_half k L.ne' (by linarith) (by linarith) h
  have x := power_rep k a b (-c)
  have y := power_rep k b a (-c)
  have z := power_rep k (-c) a b
  rw [swap (k+2) (b:ℚ), swap (k+1) (b:ℚ), swap k (b:ℚ)] at y
  rw [swap (k+2), swap (k+1), swap k, flip (k+2), flip (k+1), flip k] at z
  rw [hC,hD,hA] at e x y z
  refine ⟨A,D,C,?_,?_,?_,?_⟩
  · have t : D*(2*(C:ℚ)-(a+b-c)*D) = (a:ℚ)*b*c*A^2 := by linear_combination e
    exact_mod_cast t
  · have t : (a:ℚ)^(k+2) = C - ((b:ℚ)-c)*D - b*c*A := by linear_combination x
    exact_mod_cast t
  · have t : (b:ℚ)^(k+2) = C - ((a:ℚ)-c)*D - a*c*A := by linear_combination y
    exact_mod_cast t
  · exact_mod_cast z

/-- A comparison with the square of the ratio a/b suffices to force both
half-degree coefficients to be strictly positive. -/
private lemma signs_half {k : ℕ} {a b c A D F : ℤ} (hb : 0 < b) (ha : b < a) (hc : a < c)
    (p : D*F = a*b*c*A^2)
    (x : 2*a^(k+2) = F+(a-b+c)*D-2*b*c*A)
    (y : 2*b^(k+2) = F+(b-a+c)*D-2*a*c*A) :
    0 < D ∧ 0 < A := by
  have aa := hb.trans ha
  have cc := aa.trans hc
  have lt : b^(k+2) < a^(k+2) := pow_lt_pow_left₀ ha hb.le (by omega)
  have hp : 0 < D := by
    by_contra! d
    have ap : 0 < A := by
      by_contra! an
      have e : a^(k+2) - b^(k+2) = (a-b)*(D+c*A) := by
        linarith only [x,y]
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le)
        (add_nonpos d (mul_nonpos_of_nonneg_of_nonpos cc.le an)))) (e ▸ sub_pos.mpr lt)
    have fp : 0 < F := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a-b+c by omega) d
      have h2 : 0 < 2*b*c*A := by positivity
      linarith only [x,h1,h2,pow_pos aa (k+2)]
    have dp : 0 < D*F := p.symm ▸ (by positivity : 0 < a*b*c*A^2)
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg d fp.le) dp
  have fn : 0 ≤ F := nonneg_of_mul_nonneg_right
    (show 0 ≤ D*F by rw [p]; positivity) hp
  refine ⟨hp,?_⟩
  have base : (a-b+c)*b^2 < (b-a+c)*a^2 := by
    have t : 0 < (a-b)*(b*(a-b)+(a+b)*(c-a)) := by
      have := sub_pos.mpr ha
      have := sub_pos.mpr hc
      positivity
    linarith only [t]
  have strict : (a-b+c)*b^(k+2) < (b-a+c)*a^(k+2) := by
    rw [pow_add, pow_add a]
    have lo := mul_lt_mul_of_pos_right base (pow_pos hb k)
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le ha.le k)
      (show 0 ≤ (b-a+c)*a^2 from mul_nonneg (by omega) (sq_nonneg _))
    linarith only [lo,hi]
  by_contra! neg
  have t : (b-a+c)*a^(k+2) - (a-b+c)*b^(k+2) =
      (a-b)*((a+b+c)*c*A - F) := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination (b-a+c)*x - (a-b+c)*y
  have non := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a+b+c)*c by positivity) neg
  have np := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr (non.trans fn))
  rw [← t] at np
  exact not_lt_of_ge np (sub_pos.mpr strict)

/-- Extract square factors from the middle coefficient and its partner.
The explicit 2 keeps the argument valid even at the dyadic prime. -/
private lemma extract {m : ℕ} (hm : m ≠ 0) {a b c A D C F : ℤ}
    (cop : IsCoprime a b) (hd : 0 < D) (ha : 0 < A)
    (p : D*F = a*b*c*A^2) (hf : F = 2*C-(a+b-c)*D)
    (x : a^m = C - (b-c)*D - b*c*A) (y : b^m = C - (a-c)*D - a*c*A)
    (z : (-c)^m = C - (a+b)*D + a*b*A) :
    ∃ e f g r : ℤ, 0 < g ∧ 0 < r ∧ 0 < e ∧ e*f = 2*a*b*c ∧
      IsCoprime g (a*b*c) ∧ (∃ s t : ℤ, s*(e*g)+t*r = 2) ∧
      2*D = e*g^2 ∧ A = r*g ∧ F = f*r^2 := by
  let g : ℤ := D.gcd A
  have gd := Int.gcd_pos_of_ne_zero_left A hd.ne'
  have hg : 0 < g := by unfold g; exact_mod_cast gd
  obtain ⟨u,r,cr,du,ar⟩ := Int.exists_gcd_one gd
  change D = u*g at du
  change A = r*g at ar
  have hu : 0 < u := pos_of_mul_pos_left (du ▸ hd) hg.le
  have hr : 0 < r := pos_of_mul_pos_left (ar ▸ ha) hg.le
  have ur : IsCoprime u r := Int.isCoprime_iff_gcd_eq_one.mpr cr
  have xg : a^m = C+g*(-(b-c)*u-b*c*r) := by rw [x,du,ar]; ring
  have yg : b^m = C+g*(-(a-c)*u-a*c*r) := by rw [y,du,ar]; ring
  have zg : (-c)^m = C+g*(-(a+b)*u+a*b*r) := by rw [z,du,ar]; ring
  have cg : IsCoprime C g := by
    obtain ⟨i,j,hij⟩ := (cop.pow : IsCoprime (a^m) (b^m))
    rw [xg,yg] at hij
    refine ⟨i+j, i*(-(b-c)*u-b*c*r)+j*(-(a-c)*u-a*c*r), ?_⟩
    linear_combination hij
  have leg {v w : ℤ} (eq : v^m = C+g*w) : IsCoprime g v := by
    apply IsCoprime.of_isCoprime_of_dvd_right _ (dvd_pow_self v hm)
    rw [eq]
    exact (cg.add_mul_left_left w).symm
  have gc : IsCoprime g c := by
    obtain ⟨i,j,t⟩ := leg zg
    exact ⟨i,-j,by linear_combination t⟩
  have whole := ((leg xg).mul_right (leg yg)).mul_right gc
  have small : u*F = a*b*c*g*r^2 := by
    apply mul_right_cancel₀ hg.ne'
    rw [du,ar] at p
    linear_combination p
  have gu : g ∣ 2*u := by
    apply cg.symm.dvd_of_dvd_mul_right
    refine ⟨a*b*c*r^2+(a+b-c)*u^2, ?_⟩
    rw [hf,du] at small
    linear_combination small
  obtain ⟨e,he⟩ := gu
  have ep : 0 < e := pos_of_mul_pos_right (he ▸ (by positivity : 0 < 2*u)) hg.le
  have rd : r^2 ∣ F := by
    apply (ur.symm.pow_left : IsCoprime (r^2) u).dvd_of_dvd_mul_left
    exact ⟨a*b*c*g,by rw [small]; ring⟩
  obtain ⟨f,hrf⟩ := rd
  have uf : u*f = a*b*c*g := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    rw [hrf] at small
    linear_combination small
  refine ⟨e,f,g,r,hg,hr,ep,?_,whole,?_,?_,ar,by rw [hrf]; ring⟩
  · apply mul_right_cancel₀ hg.ne'
    linear_combination 2*uf - f*he
  · obtain ⟨s,t,st⟩ := ur
    exact ⟨s,2*t,by linear_combination 2*st - s*he⟩
  · rw [du]
    linear_combination g*he

/-- The same pair (g,r) represents all three signed powers. The
coefficient factorization has only finitely many choices for fixed a,b,c. -/
theorem representations (k : ℕ) {a b c : ℤ} (cop : IsCoprime a b)
    (hb : 0 < b) (ha : b < a) (hc : a < c)
    (h : monomialSum (2*k+3) a b (-(c:ℚ)) = 0) :
    ∃ e f g r : ℤ, 0 < g ∧ 0 < r ∧ 0 < e ∧ e*f = 2*a*b*c ∧
      IsCoprime g (a*b*c) ∧ (∃ s t : ℤ, s*(e*g)+t*r = 2) ∧
      4*a^(k+2) = 2*f*r^2+(a-b+c)*e*g^2-4*b*c*g*r ∧
      4*b^(k+2) = 2*f*r^2+(b-a+c)*e*g^2-4*a*c*g*r ∧
      4*(-c)^(k+2) = 2*f*r^2-(a+b+c)*e*g^2+4*a*b*g*r := by
  obtain ⟨A,D,C,p,x,y,z⟩ := half_data k hb ha hc h
  let F := 2*C - (a+b-c)*D
  have X : 2*a^(k+2) = F+(a-b+c)*D-2*b*c*A := by unfold F; linear_combination 2*x
  have Y : 2*b^(k+2) = F+(b-a+c)*D-2*a*c*A := by unfold F; linear_combination 2*y
  have Z : 2*(-c)^(k+2) = F-(a+b+c)*D+2*a*b*A := by unfold F; linear_combination 2*z
  obtain ⟨hd,hA⟩ := signs_half hb ha hc p X Y
  obtain ⟨e,f,g,r,hg,hr,he,ef,gc,bez,de,ar,ff⟩ :=
    extract (by omega : k+2 ≠ 0) cop hd hA p rfl x y z
  change F = f*r^2 at ff
  rw [ff,ar] at X Y Z
  refine ⟨e,f,g,r,hg,hr,he,ef,gc,bez,?_,?_,?_⟩
  · linear_combination 2*X + (a-b+c)*de
  · linear_combination 2*Y + (b-a+c)*de
  · linear_combination 2*Z - (a+b+c)*de

/-- The open interval between zero and the known torsion abscissa. -/
def H1 : Prop := ∀ X Y : ℚ, 0 < X → X < 10 → Y^2 ≠ X^3 - 5*X^2 - 100

/-- An open interval on the genus-two quotient of the quintic. -/
def H2 : Prop := ∀ t w : ℚ, -1 < t → t < 0 →
  w^2 ≠ -3*t^6 + 8*t^5 - 28*t^4 - 30*t^3 + 40*t^2 + 16*t - 15

/-- Even half-degree. All three represented powers are squares, and the
ratio e*g/(2*r) is below the smaller positive coordinate. -/
def H3 : Prop := ∀ (j : ℕ) (a b c e f g r : ℤ), 2 ≤ j → IsCoprime a b →
    0 < b → b < a → a < c → 0 < g → 0 < r → 0 < e → e*f = 2*a*b*c →
    IsCoprime g (a*b*c) → (∃ s t : ℤ, s*(e*g)+t*r = 2) → e*g < 2*b*r →
    4*(a^j)^2 = 2*f*r^2+(a-b+c)*e*g^2-4*b*c*g*r →
    4*(b^j)^2 = 2*f*r^2+(b-a+c)*e*g^2-4*a*c*g*r →
    4*(c^j)^2 ≠ 2*f*r^2-(a+b+c)*e*g^2+4*a*b*g*r

/-- Odd half-degree. The third value is negative and the ratio
e*g/(2*r) is above the larger positive coordinate. -/
def H4 : Prop := ∀ (j : ℕ) (a b c e f g r : ℤ), 2 ≤ j → IsCoprime a b →
    0 < b → b < a → a < c → 0 < g → 0 < r → 0 < e → e*f = 2*a*b*c →
    IsCoprime g (a*b*c) → (∃ s t : ℤ, s*(e*g)+t*r = 2) → 2*a*r < e*g →
    4*(a^j)^2*a = 2*f*r^2+(a-b+c)*e*g^2-4*b*c*g*r →
    4*(b^j)^2*b = 2*f*r^2+(b-a+c)*e*g^2-4*a*c*g*r →
    -(4*(c^j)^2*c) ≠ 2*f*r^2-(a+b+c)*e*g^2+4*a*b*g*r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2012_06160.main := by
  intro cubic quintic squares weighted n hn ho x y z _ h
  by_cases hx : x = 0
  · subst x
    exact Or.inr (Or.inr ⟨rfl, at_zero ho h⟩)
  by_cases hy : y = 0
  · subst y
    rw [swap] at h
    exact Or.inr (Or.inl ⟨rfl, at_zero ho h⟩)
  by_cases hz : z = 0
  · subst z
    rw [flip, swap] at h
    exact Or.inl ⟨rfl, at_zero ho h⟩
  obtain ⟨a,b,c,cop,hb,ha,hc,e⟩ := normalize ho hn hx hy hz h
  have B : (0:ℚ) < b := by exact_mod_cast hb
  have A : (b:ℚ) < a := by exact_mod_cast ha
  have C : (a:ℚ) < c := by exact_mod_cast hc
  have cases : n = 3 ∨ n = 5 ∨ 7 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
  rcases cases with rfl|rfl|large
  · obtain ⟨X,Y,l,u,E⟩ := cubic_map (B.trans A) B (B.trans (A.trans C)) e
    exact False.elim (cubic X Y l u E)
  · obtain ⟨t,w,l,u,E⟩ := quintic_map B A C e
    exact False.elim (quintic t w l u E)
  · exfalso
    obtain ⟨l,hl⟩ := ho
    let k := l-1
    have dn : n = 2*k+3 := by unfold k; omega
    rw [dn] at e
    obtain ⟨u,f,g,r,hg,hr,hu,uf,gc,bez,X,Y,Z⟩ := representations k cop hb ha hc e
    have aa := hb.trans ha
    have cc := aa.trans hc
    rcases Nat.even_or_odd (k+2) with even | odd
    · have zz := even.neg_pow c
      rw [zz] at Z
      have bound : u*g < 2*b*r := by
        have lt := pow_lt_pow_left₀ hc aa.le (show k+2 ≠ 0 by omega)
        have pos : 0 < 2*g*(a+c)*(2*b*r-u*g) := by
          have eq : 2*g*(a+c)*(2*b*r-u*g) = 4*c^(k+2)-4*a^(k+2) := by
            linear_combination X - Z
          rw [eq]
          linarith only [lt]
        exact sub_pos.mp (pos_of_mul_pos_right pos (by positivity))
      obtain ⟨j,hj⟩ := even
      have mj : k+2 = j*2 := by omega
      rw [mj,pow_mul] at X Y Z
      exact squares j a b c u f g r (by omega) cop hb ha hc hg hr hu uf gc bez bound X Y Z
    · rw [odd.neg_pow] at Z
      have bound : 2*a*r < u*g := by
        have pos : 0 < 2*g*(b+c)*(u*g-2*a*r) := by
          have eq : 2*g*(b+c)*(u*g-2*a*r) = 4*b^(k+2)+4*c^(k+2) := by
            linear_combination Z - Y
          rw [eq]
          positivity
        exact sub_pos.mp (pos_of_mul_pos_right pos (by positivity))
      obtain ⟨j,hj⟩ := odd
      have mj : k+2 = j*2+1 := by omega
      rw [mj,pow_succ,pow_mul,← mul_assoc] at X Y
      rw [mj,pow_succ,pow_mul,mul_neg,← mul_assoc] at Z
      exact weighted j a b c u f g r (by omega) cop hb ha hc hg hr hu uf gc bez bound X Y Z

end OMA.R_arxiv_2012_06160_R3
