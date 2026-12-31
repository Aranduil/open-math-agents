import OMAStatements.S_oeis_a333473

/-! The generalized ballot numbers are those of the original A333473
proof. Compare consecutive integer exponents coefficient by coefficient,
then use reflection to get the quadratic congruence directly. Arithmetic
adapted from A375180.R1.H4 and A333592. -/

namespace LtsLagrange
open OMA.S_oeis_a333473

open PowerSeries

theorem coeff_sq (G : PowerSeries ℤ) (n : ℕ) :
    coeff n (G ^ 2) = ∑ i : Fin (n + 1), coeff i G * coeff (n - i) G := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Fin.sum_univ_eq_sum_range (fun i => coeff i G * coeff (n - i) G)]

/-- The quadratic `F = 1 + X + X * F^2`. -/
theorem F_quad : F = 1 + X + X * F ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [F, fc]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_sq]
    simp only [F, coeff_mk, coeff_one, coeff_X]
    rw [fc]
    split_ifs <;> simp_all

theorem F_unit : IsUnit F := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [F, fc]

theorem F_inv : F * Ring.inverse F = 1 := Ring.mul_inverse_cancel F F_unit

private lemma fs (q : ℤ) : Fpow (q+1) = Fpow q * F := by
  have neg (n : ℕ) : Fpow (-(n:ℤ)) = Ring.inverse F ^ n := by
    cases n with
    | zero => simp [Fpow]
    | succ n => rw [Fpow,if_neg (by omega)]; simp
  cases q with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Fpow,Fpow,if_pos (by omega),if_pos (by omega)]
    simp [pow_succ]
  | negSucc n =>
    rw [show Int.negSucc n + 1 = -(n:ℤ) by omega,
      show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg,neg,pow_succ,
      mul_assoc,mul_comm (Ring.inverse F),F_inv,mul_one]

private lemma fr (q : ℤ) : Fpow q = (1+X)*Fpow (q-1) + X*Fpow (q+1) := by
  have v := fs (q-1)
  rw [sub_add_cancel] at v
  rw [fs,v]
  linear_combination Fpow (q-1)*F_quad

/-- generalized ballot numbers b(q,k) = C(2k+q-1,k) - C(2k+q-1,k-1). -/
def bb (q : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => Ring.choose (2 * (k : ℤ) + q + 1) (k + 1) - Ring.choose (2 * (k : ℤ) + q + 1) k

theorem bb_rec (q : ℤ) (j : ℕ) : bb q (j + 1) - bb (q - 1) (j + 1) = bb (q + 1) j := by
  rcases j with _ | i
  · simp only [bb, Nat.cast_zero, mul_zero, zero_add, Ring.choose_one_right, Ring.choose_zero_right]
    ring
  · simp only [bb]
    have e1 : (2 * ((i + 1 : ℕ) : ℤ) + q + 1) = (2 * (i : ℤ) + q + 2) + 1 := by push_cast; ring
    have e2 : (2 * ((i + 1 : ℕ) : ℤ) + (q - 1) + 1) = (2 * (i : ℤ) + q + 2) := by push_cast; ring
    have e3 : (2 * (i : ℤ) + (q + 1) + 1) = (2 * (i : ℤ) + q + 2) := by ring
    rw [e1, e2, e3, Ring.choose_succ_succ, Ring.choose_succ_succ]
    ring

def gq (q : ℤ) (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), bb q k * Ring.choose (q + k) (m - k)

open Finset
private lemma gr (q : ℤ) (m : ℕ) :
    gq q (m+1) = gq (q-1) (m+1) + gq (q-1) m + gq (q+1) m := by
    have h : gq (q-1) (m+1) + gq (q-1) m =
        ∑ j ∈ range (m+2), bb (q-1) j * Ring.choose (q+j) (m+1-j) := by
      rw [gq,gq,sum_range_succ,sum_range_succ (fun j => bb (q-1) j * Ring.choose (q+j) (m+1-j)),
        add_right_comm,← sum_add_distrib]
      simp only [Nat.sub_self,Ring.choose_zero_right]
      congr 1
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show m+1-j=m-j+1 by omega,show q+(j:ℤ)=q-1+j+1 by ring,
        Ring.choose_succ_succ,mul_add]
      ring
    rw [← sub_eq_iff_eq_add',h,gq,← sum_sub_distrib,sum_range_succ',gq]
    rw [show bb q 0 = bb (q-1) 0 from rfl,sub_self,add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul,bb_rec,show m+1-(j+1)=m-j by omega]
    push_cast
    rw [show q+(j+1)=q+1+j by ring]

theorem bb_zero (k : ℕ) : bb 0 (k + 1) = 0 := by
  simp only [bb, add_zero]
  rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
    Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm_half]
  ring

private lemma g0 (m : ℕ) : gq 0 m = coeff m (1 : PowerSeries ℤ) := by
  rw [gq,Finset.sum_range_succ',coeff_one]
  simp only [bb_zero,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [bb,one_mul,Nat.cast_zero,Nat.sub_zero]
  rw [show (0:ℤ) = ((0:ℕ):ℤ) by rfl,Ring.choose_natCast]
  cases m <;> simp

/-- In each degree the recurrence determines the difference between
consecutive exponents from the previous degree, with anchor q = 0. -/
theorem coeff_Fpow (q : ℤ) (m : ℕ) : coeff m (Fpow q) = gq q m := by
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    let good (q : ℤ) := coeff m (Fpow q) = gq q m
    have step (t : ℤ) : good t ↔ good (t-1) := by
      unfold good
      rw [fr t,add_mul,one_mul]
      cases m with
      | zero => simp [gq,bb]
      | succ n =>
        rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,gr,
          ih n (by omega),ih n (by omega)]
        simp
    have base : good 0 := by simp [good,Fpow,g0]
    change good q
    induction q using Int.induction_on
    · exact base
    · rename_i n h
      exact (step (n+1)).mpr (by simpa using h)
    · rename_i n h
      exact (step (-n)).mp h

end LtsLagrange

namespace LtsJacobsthal
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

lemma D.int (z : ℤ) : D p 0 (z : ℚ) := ⟨z, 1, hp.out.not_dvd_one, by simp⟩

lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

omit hp in
lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1

lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    have h4 := Nat.isCoprime_iff_coprime.mpr h3
    simpa using h4
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

/-! ### index sets -/

/-- the integers `0 < i < L` prime to `p` -/
def U (p L : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => ¬ p ∣ i)

lemma mem_U {p L i : ℕ} : i ∈ U p L ↔ i < L ∧ ¬ p ∣ i := by
  simp [U]

lemma prod_range_mul_split {M : Type*} [CommMonoid M] (m n : ℕ) (hm : 0 < m)
    (f : ℕ → M) :
    ∏ k ∈ Finset.range (m * n), f k =
      (∏ k ∈ (Finset.range (m * n)).filter (fun k => ¬ m ∣ k), f k) *
        ∏ c ∈ Finset.range n, f (m * c) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m * n)) (fun k => m ∣ k), mul_comm]
  congr 1
  have h1 : (Finset.range (m * n)).filter (fun k => m ∣ k) =
      (Finset.range n).image (fun c => m * c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, c, rfl⟩
      exact ⟨c, lt_of_mul_lt_mul_left hk (Nat.zero_le m), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right m c⟩
  rw [h1, Finset.prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-! ### binomials as products -/

/-- `Gp n m = ∏_{0 < i < m} (1 - n / i)` (the factor `i = 0` is `1`). -/
def Gp (n : ℚ) (m : ℕ) : ℚ := ∏ i ∈ Finset.range m, (1 - n / (i : ℚ))

/-- `R p x L = ∏_{0 < i < L, p ∤ i} (1 - x / i)` -/
def R (p : ℕ) (x : ℚ) (L : ℕ) : ℚ := ∏ i ∈ U p L, (1 - x / (i : ℚ))

omit hp in
lemma Gp_split (hp0 : 0 < p) (x : ℚ) (j : ℕ) :
    Gp x (p * j) = R p x (p * j) * Gp (x / p) j := by
  unfold Gp R U
  rw [prod_range_mul_split p j hp0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  push_cast
  rw [div_div]

omit hp in
lemma D.congr {e : ℕ} {x y : ℚ} (h : D p e x) (hxy : x = y) : D p e y := hxy ▸ h

lemma D.zcancel {e : ℕ} {u : ℤ} {x : ℚ} (hu : ¬ (p:ℤ) ∣ u) (h : D p e ((u:ℚ)*x)) :
    D p e x := by
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg u
  · exact D.ucancel (u:=m) (by simpa [Int.natCast_dvd_natCast] using hu) (by simpa using h)
  · exact D.ucancel (u:=m) (by simpa [Int.natCast_dvd_natCast] using hu) (by simpa using h.neg)

private lemma D.of_dvd {t n : ℕ} (h : p^t ∣ n) : D p t (n:ℚ) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,1,hp.out.not_dvd_one,by simp⟩

omit hp in
private lemma nz {p i : ℕ} (h : ¬p ∣ i) : (i:ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun e => h (e ▸ dvd_zero _)

private lemma linear_prod {ι : Type*} [DecidableEq ι] {s : ℕ} (I : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p s x) (h : ∀ i ∈ I, D p 0 (a i)) :
    D p (s+s) ((∏ i ∈ I, (1+x*a i)) - 1 - x*(∑ i ∈ I, a i)) := by
  induction I using Finset.induction_on with
  | empty => simpa using D.zero (p:=p) (s+s)
  | @insert i I hi ih =>
    have u := h i (mem_insert_self i I)
    have v : ∀ j ∈ I, D p 0 (a j) := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi]
    exact (((ih v).mul0 (D.one.add ((hx.le (Nat.zero_le _)).mul0 u))).add
      ((hx.mul hx).mul0 (u.mul0 (D.sum _ _ v)))).congr (by ring)

/-- Reflecting the unit indices shows that their reciprocal sum is
divisible by the p-part of L. The terms of degree two or more in x
then give the same bound as the linear term. -/
private lemma R_Dz (h5 : 5 ≤ p) {s L : ℕ} (hs : 0 < s) (dl : p^s ∣ L)
    {x : ℚ} (dx : D p s x) : D p (2*s) (R p x L-1) := by
  have d := (dvd_pow_self p hs.ne').trans dl
  let I := U p L
  let f (i : ℕ) := (i:ℚ)⁻¹
  have step (i : ℕ) (hi : i ∈ I) : L-i ∈ I ∧ L-(L-i)=i := by
    obtain ⟨a,b⟩ := mem_U.mp hi
    have z : i ≠ 0 := fun h => b (h ▸ dvd_zero _)
    exact ⟨mem_U.mpr ⟨by omega,(Nat.dvd_sub_iff_right a.le d).not.mpr b⟩,by omega⟩
  have e : ∑ i ∈ I, f (L-i) = ∑ i ∈ I, f i :=
    sum_nbij' (fun i => L-i) (fun i => L-i) (fun i h => (step i h).1)
      (fun i h => (step i h).1) (fun i h => (step i h).2) (fun i h => (step i h).2) (fun _ _ => rfl)
  have u (i : ℕ) (hi : i ∈ I) : D p 0 (f i) := D.inv (mem_U.mp hi).2
  have b : D p s (∑ i ∈ I, f i) := by
    apply D.ucancel (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    rw [Nat.cast_ofNat,two_mul]
    have q (i : ℕ) (hi : i ∈ I) : D p s (f i+f (L-i)) := by
      have a := step i hi
      have l := nz (mem_U.mp hi).2
      have w := nz (mem_U.mp a.1).2
      refine ((D.of_dvd dl).mul0 ((u i hi).mul0 (u _ a.1))).congr ?_
      unfold f
      field_simp
      rw [Nat.cast_sub (mem_U.mp hi).1.le]
      ring
    simpa only [sum_add_distrib,e] using D.sum I _ q
  have r := (linear_prod I f (-x) dx.neg u).add (dx.neg.mul b)
  exact (r.le (by omega)).congr (by simp [R,I,f,sub_eq_add_neg,div_eq_mul_inv])

lemma choose_step (x : ℤ) (k : ℕ) :
    Ring.choose x (k + 1) * ((k : ℤ) + 1) = Ring.choose x k * (x - k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h0] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one,
    pow_zero, nsmul_eq_mul, Nat.factorial_succ, mul_one] at h1
  push_cast at h1
  have hf : ((k.factorial : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply mul_left_cancel₀ hf
  linear_combination -h1

/-- The shifted product identity works for signed tops, including
zero. It avoids dividing by the top of a binomial coefficient. -/
private lemma gp_prev (z : ℤ) (k : ℕ) :
    ((Ring.choose (z-1) k:ℤ):ℚ) = -(-1:ℚ)^(k+1)*Gp z (k+1) := by
  induction k with
  | zero => simp [Gp]
  | succ k ih =>
    have h := congrArg (Int.cast : ℤ → ℚ) (choose_step (z-1) k)
    push_cast at h
    rw [ih] at h
    rw [show Gp z (k+1+1) = Gp z (k+1)*(1-(z:ℚ)/(k+1)) by
      unfold Gp; rw [prod_range_succ]; push_cast; ring,pow_succ (-1:ℚ) (k+1)]
    field_simp
    linear_combination h

private lemma ratio (hp2 : p ≠ 2) (B : ℤ → ℕ → ℤ) (c : ℤ)
    (h0 : ∀ z, B z 0 = 1)
    (hs : ∀ (z : ℤ) (k : ℕ), B z (k+1)*(k+1:ℤ) = z*Ring.choose (z+c*(k+1)-1) k)
    (z : ℤ) (j : ℕ) :
    (B (p*z) (p*j):ℚ) = (B z j:ℚ)*R p ((p:ℚ)*((z+c*j:ℤ):ℚ)) (p*j) := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp [R,U,h0]
  have e (x : ℤ) (m : ℕ) (hm : 0 < m) :
      (B x m:ℚ)*m = -(x:ℚ)*(-1)^m*Gp (x+c*m:ℤ) m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have v := congrArg (Int.cast : ℤ → ℚ) (hs x k)
    rw [Int.cast_mul,Int.cast_mul,gp_prev] at v
    rw [Nat.succ_eq_add_one]
    push_cast at v ⊢
    linear_combination v
  have h := e (p*z) (p*j) (Nat.mul_pos hp.out.pos hj)
  have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [show (p:ℤ)*z+c*((p*j:ℕ):ℤ)=p*(z+c*j) by push_cast;ring,Int.cast_mul,
    Int.cast_mul,Int.cast_natCast,pow_mul,(hp.out.odd_of_ne_two hp2).neg_one_pow,
    Gp_split hp.out.pos,mul_div_cancel_left₀ _ hp0] at h
  apply mul_right_cancel₀ (show ((p*j:ℕ):ℚ) ≠ 0 from Nat.cast_ne_zero.mpr
    (Nat.mul_pos hp.out.pos hj).ne')
  rw [h,Nat.cast_mul]
  linear_combination - (p:ℚ)*R p ((p:ℚ)*((z+c*j:ℤ):ℚ)) (p*j) * e z j hj

lemma choose_ratio_int (hp2 : p ≠ 2) (x : ℤ) (j : ℕ) :
    ((Ring.choose ((p:ℤ)*x) (p*j):ℤ):ℚ) = ((Ring.choose x j:ℤ):ℚ)*R p ((p:ℚ)*x) (p*j) := by
  have aux (z : ℤ) (k : ℕ) : Ring.choose z (k+1)*(k+1:ℤ) =
      z*Ring.choose (z+0*(k+1:ℤ)-1) k := by
    have e := Ring.choose_succ_succ (z-1) k
    rw [sub_add_cancel] at e
    rw [e,zero_mul,add_zero]
    linear_combination choose_step (z-1) k
  simpa using ratio hp2 (fun z => Ring.choose z) 0 (by simp) aux x j

end LtsJacobsthal

namespace A333473P
open Finset LtsJacobsthal LtsLagrange

lemma bbM (Q : ℤ) (j : ℕ) : bb Q j * (Q + 2 * j) = Q * Ring.choose (Q + 2 * j) j := by
  rcases j with _ | k
  · simp [bb]
  · simp only [bb]
    have hs := choose_step (2 * (k : ℤ) + Q + 1) k
    have hp := Ring.choose_succ_succ (2 * (k : ℤ) + Q + 1) k
    rw [show Q + 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + Q + 1 + 1 by push_cast; ring, hp]
    apply mul_left_cancel₀ (show ((k : ℤ) + 1) ≠ 0 by positivity)
    linear_combination (2 * ((k : ℤ) + 1)) * hs

lemma Tid (Q : ℤ) (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    bb Q j * Ring.choose (Q + j) (N - j) * (Q + 2 * j) * j =
      Q * N * (((N - 1).choose (j - 1) : ℤ) * Ring.choose (Q + 2 * j) N) := by
  have h1 := bbM Q j
  have h2 := Ring.choose_smul_choose (Q + 2 * (j : ℤ)) hjN
  rw [nsmul_eq_mul, show Q + 2 * (j : ℤ) - j = Q + j by ring] at h2
  have h4 : ((N.choose j : ℕ) : ℤ) * j = N * ((N - 1).choose (j - 1) : ℤ) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq n i
    simp only [Nat.add_sub_cancel]
    exact_mod_cast this.symm
  linear_combination (Ring.choose (Q + j) (N - j) * j) * h1 - (Q * j) * h2 +
    (Q * Ring.choose (Q + 2 * j) N) * h4

variable {p : ℕ} [hp : Fact p.Prime]

lemma not_dvd_add (h5 : 5 ≤ p) {a : ℤ} {u : ℕ} (ha : (p : ℤ) ∣ a) (hu : ¬ p ∣ u) :
    ¬ (p : ℤ) ∣ a + 2 * u := by
  intro h
  have h2 : (p : ℤ) ∣ ((2 * u : ℕ) : ℤ) := by
    have := (dvd_add_right ha).mp h
    push_cast; exact this
  rw [Int.natCast_dvd_natCast] at h2
  rcases (Nat.Prime.dvd_mul hp.out).mp h2 with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · exact hu h

lemma lay (Q : ℤ) (N j g j1 N1 : ℕ) (Q1 : ℤ) (c1 c2 : ℕ) (hg : 1 ≤ g) (hN : N = g * N1)
    (hQ : Q = g * Q1) (hj : j = g * j1) (hj1 : ¬ p ∣ j1) (hM : ¬ (p : ℤ) ∣ Q1 + 2 * j1)
    (hjN : j ≤ N) (hQ1 : D p c1 (Q1 : ℚ)) (hN1 : D p c2 (N1 : ℚ)) :
    D p (c1 + c2) ((bb Q j * Ring.choose (Q + j) (N - j) : ℤ) : ℚ) := by
  have hj10 : 1 ≤ j1 := by
    rcases Nat.eq_zero_or_pos j1 with h | h
    · exact absurd (h ▸ dvd_zero p) hj1
    · exact h
  have hj0 : 1 ≤ j := by rw [hj]; exact Nat.mul_pos hg hj10
  have h := Tid Q N j hj0 hjN
  set X := bb Q j * Ring.choose (Q + j) (N - j) with hX
  set Y := (((N - 1).choose (j - 1) : ℕ) : ℤ) * Ring.choose (Q + 2 * j) N with hY
  clear_value X Y
  subst hN hQ hj
  have hq : (X : ℚ) * ((g : ℚ) * Q1 + 2 * ((g : ℚ) * j1)) * ((g : ℚ) * j1) =
      (g : ℚ) * Q1 * ((g : ℚ) * N1) * (Y : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this
    linear_combination this
  have hg0 : (g : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  have key : (((Q1 + 2 * j1 : ℤ)) : ℚ) * ((j1 : ℚ) * X) = (Q1 : ℚ) * N1 * Y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    push_cast
    linear_combination hq
  have hR : D p (c1 + c2) ((((Q1 + 2 * j1 : ℤ)) : ℚ) * ((j1 : ℚ) * X)) := by
    rw [key]; exact (hQ1.mul hN1).mul0 (D.int Y)
  exact D.ucancel hj1 (D.zcancel hM hR)

lemma bb_ratio (hp2 : p ≠ 2) (Q0 : ℤ) (J : ℕ) :
    (bb ((p:ℤ)*Q0) (p*J):ℚ) = (bb Q0 J:ℚ)*R p ((p:ℚ)*((Q0+2*J:ℤ):ℚ)) (p*J) := by
  refine ratio hp2 bb 2 (fun _ => rfl) ?_ Q0 J
  intro z k
  rw [bb,show z+2*(k+1:ℤ)-1 = 2*k+z+1 by ring]
  linear_combination choose_step (2*(k:ℤ)+z+1) k

lemma T_ratio (hp2 : p ≠ 2) (Q0 : ℤ) (N0 J : ℕ) (hJ : J ≤ N0) :
    ((bb ((p : ℤ) * Q0) (p * J) * Ring.choose ((p : ℤ) * Q0 + ((p * J : ℕ) : ℤ)) (p * N0 - p * J)
      : ℤ) : ℚ) =
      ((bb Q0 J * Ring.choose (Q0 + J) (N0 - J) : ℤ) : ℚ) *
        R p ((p : ℚ) * ((Q0 + 2 * J : ℤ) : ℚ)) (p * J) *
        R p ((p : ℚ) * ((Q0 + J : ℤ) : ℚ)) (p * (N0 - J)) := by
  obtain ⟨d, rfl⟩ : ∃ d, N0 = J + d := ⟨N0 - J, by omega⟩
  have e1 : p * (J + d) - p * J = p * d := by rw [mul_add, Nat.add_sub_cancel_left]
  have e2 : (p : ℤ) * Q0 + ((p * J : ℕ) : ℤ) = (p : ℤ) * (Q0 + J) := by push_cast; ring
  have e3 : J + d - J = d := by omega
  rw [e1, e2, e3, Int.cast_mul, Int.cast_mul, bb_ratio hp2, choose_ratio_int hp2]
  ring

omit hp in
lemma sum_split (f : ℕ → ℤ) (N0 : ℕ) (hp0 : 0 < p) :
    ∑ j ∈ range (p * N0 + 1), f j =
      ∑ j ∈ (range (p * N0 + 1)).filter (fun j => ¬ p ∣ j), f j +
        ∑ J ∈ range (N0 + 1), f (p * J) := by
  rw [← Finset.sum_filter_add_sum_filter_not (range (p * N0 + 1)) (fun j => p ∣ j), add_comm]
  congr 1
  symm
  apply Finset.sum_nbij (fun J => p * J)
  · intro J hJ
    simp only [mem_filter, mem_range] at hJ ⊢
    refine ⟨?_, dvd_mul_right p J⟩
    nlinarith
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp0 h
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨hj1, J, rfl⟩ := hj
    refine ⟨J, ?_, rfl⟩
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    have : p * (N0 + 1) ≤ p * J := Nat.mul_le_mul_left p (by omega)
    nlinarith
  · intro J _; rfl

lemma combine {c0 ca e : ℕ} {T0 Ra Rb : ℚ} (h : e ≤ c0 + ca) (hT : D p c0 T0)
    (ha : D p ca (Ra - 1)) (hb : D p ca (Rb - 1)) : D p e (T0 * Ra * Rb - T0) := by
  have hb0 : D p 0 Rb := ((hb.le (Nat.zero_le _)).add D.one).congr (by ring)
  exact ((hT.mul ((ha.mul0 hb0).add hb)).le h).congr (by ring)

lemma pair_term (h5 : 5 ≤ p) (E R : ℕ) (S : ℤ) (J : ℕ) (hJ : J ≤ R * p ^ E) :
    D p (2 * (E + 1))
      (((bb ((p : ℤ) * (S * (p : ℤ) ^ E)) (p * J) *
        Ring.choose ((p : ℤ) * (S * (p : ℤ) ^ E) + ((p * J : ℕ) : ℤ)) (p * (R * p ^ E) - p * J)
          : ℤ) : ℚ) -
        ((bb (S * (p : ℤ) ^ E) J * Ring.choose (S * (p : ℤ) ^ E + J) (R * p ^ E - J) : ℤ) : ℚ)) := by
  have hp2 : p ≠ 2 := by omega
  have hp0 : 0 < p := hp.out.pos
  rw [T_ratio hp2 _ _ _ hJ]
  obtain ⟨t,ht,d,w⟩ : ∃ t ≤ E, p^t ∣ J ∧ D p (2*(E-t))
      ((bb (S*(p:ℤ)^E) J * Ring.choose (S*(p:ℤ)^E+J) (R*p^E-J) : ℤ) : ℚ) := by
    by_cases b : p^E ∣ J
    · exact ⟨E,le_rfl,b,by rw [Nat.sub_self,mul_zero]; exact D.int _⟩
    have z : J ≠ 0 := fun e => b (e ▸ dvd_zero _)
    obtain ⟨t,u,hu,eu⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p hp.out.ne_one
    have dt : p^t ∣ J := ⟨u,eu⟩
    have l : t < E := lt_of_not_ge fun v => b ((pow_dvd_pow p v).trans dt)
    refine ⟨t,l.le,dt,?_⟩
    rw [two_mul]
    refine lay _ _ _ (p^t) u (R*p^(E-t)) (S*(p:ℤ)^(E-t)) _ _
      (pow_pos hp0 _) ?_ ?_ eu hu ?_ hJ ?_ ?_
    · rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]
    · push_cast
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le l.le]
    · exact not_dvd_add h5 ((dvd_pow_self _ (by omega)).mul_left _) hu
    · exact ((D.int S).mul0' (D.ppow (p:=p) (E-t))).congr (by push_cast; ring)
    · exact ((D.nat R).mul0' (D.ppow (p:=p) (E-t))).congr (by push_cast; ring)
  have j := D.of_dvd d
  have q : D p t (((S*(p:ℤ)^E):ℤ):ℚ) :=
    (((D.int S).mul0' (D.ppow (p:=p) E)).le ht).congr (by push_cast; ring)
  have a : D p 1 (p:ℚ) := by simpa using D.ppow (p:=p) 1
  apply combine (ca:=2*(t+1)) (by omega) w
  · apply R_Dz h5 (by omega)
    · rw [pow_succ']; exact Nat.mul_dvd_mul_left p d
    · exact ((a.mul (q.add ((D.nat 2).mul0' j))).le (by omega)).congr (by push_cast; ring)
  · apply R_Dz h5 (by omega)
    · rw [pow_succ']
      exact Nat.mul_dvd_mul_left p (Nat.dvd_sub ((pow_dvd_pow p ht).mul_left R) d)
    · exact ((a.mul (q.add j)).le (by omega)).congr (by push_cast; ring)

lemma core (h5 : 5 ≤ p) (E R : ℕ) (S : ℤ) :
    (p : ℤ) ^ (2 * (E + 1)) ∣
      gq ((p : ℤ) * (S * (p : ℤ) ^ E)) (p * (R * p ^ E)) - gq (S * (p : ℤ) ^ E) (R * p ^ E) := by
  apply D.dvd
  rw [gq,gq,sum_split _ (R*p^E) hp.out.pos,Int.cast_sub,Int.cast_add,
    Int.cast_sum,Int.cast_sum,Int.cast_sum,add_sub_assoc,← sum_sub_distrib]
  apply D.add
  · apply D.sum
    intro j hj
    simp only [mem_filter,mem_range] at hj
    rw [two_mul]
    refine lay _ _ _ 1 j (p*(R*p^E)) ((p:ℤ)*(S*(p:ℤ)^E)) _ _ le_rfl
      (by ring) (by push_cast; ring) (by ring) hj.2
      (not_dvd_add h5 (dvd_mul_right _ _) hj.2) (by omega) ?_ ?_
    · exact ((D.int S).mul0' (D.ppow (p:=p) (E+1))).congr (by push_cast;ring)
    · exact ((D.nat R).mul0' (D.ppow (p:=p) (E+1))).congr (by push_cast;ring)
  exact D.sum _ _ fun j hj => pair_term h5 E R S j (Nat.le_of_lt_succ (mem_range.mp hj))

end A333473P

open OMA.S_oeis_a333473 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333473.main := by
  have h (r : ℕ) (s : ℤ) (p n k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hk : 0 < k) :
      (p:ℤ)^(2*k) ∣ ars r s (n*p^k) - ars r s (n*p^(k-1)) := by
    have := Fact.mk hp
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [ars,LtsLagrange.coeff_Fpow,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow]
    rw [show s*(n*(p:ℤ)^(e+1))=p*(s*n*(p:ℤ)^e) by ring,
      show r*(n*p^(e+1))=p*(r*n*p^e) by ring]
    simpa only [mul_assoc] using A333473P.core h5 e (r*n) (s*n)
  refine ⟨?_,fun r s p n k _ hp h5 _ hk => h r s p n k hp h5 hk⟩
  intro p n k hp h5 hn hk
  have ha (m : ℕ) : a m = ars 1 1 m := by simp [a,ars,Fpow]
  rw [ha,ha]
  exact h 1 1 p n k hp h5 hk
