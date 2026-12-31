import OMAStatements.S_oeis_a333564

/-! The symmetrized summand contains a factor 3. We expand both
binomial ratios at the same prime-power scale so their error has a
factor cancelling the whole denominator. This treats all odd primes
uniformly, including 3.

This retains the binomial-triangle identities of the original A333564
proof, parts of the A333565 argument from merged OMA PR31508 (Claude
Code / claude-opus-5-5), and base lemmas adapted there from
proofs/oeis-a119259.lean and proofs/oeis-a375180.R1.H4.lean. -/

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

lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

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

omit hp in
lemma sum_U_blocks {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) (t : ℕ) :
    ∑ i ∈ U p (t * q), f i = ∑ h ∈ Finset.range t, ∑ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_one_mul,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p ∣ t * q + x ↔ p ∣ x := Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)
    simp only [h1]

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

omit hp in
lemma choose_mul_eq (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n : ℚ) * (-1) ^ k * Gp n (k + 1) := by
  induction k with
  | zero => simp [Gp]
  | succ k ih =>
    have h1 : (n.choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 1 + 1) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      rcases le_or_gt (k + 1) n with h | h
      · have h2 := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n (k + 1))
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1 + 1), Nat.choose_eq_zero_of_lt h]
        simp
    have hG : Gp n (k + 1 + 1) = Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1)) := by
      unfold Gp
      rw [Finset.prod_range_succ]
      push_cast
      ring
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (n : ℚ) * (-1) ^ (k + 1) * (Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1))) =
        ((n : ℚ) * (-1) ^ k * Gp n (k + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) := by
      field_simp
      ring
    have h4 : ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      field_simp
    push_cast
    rw [hG, h3, ← ih, h4, ← h1]

omit hp in
lemma choose_mul_eq' (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℚ) * (k : ℚ) = -((n : ℚ) * (-1) ^ k * Gp n k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := choose_mul_eq n k'
  push_cast
  rw [h, pow_succ]
  ring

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

lemma choose_ratio (hp2 : p ≠ 2) (n j : ℕ) :
    ((p * n).choose (p * j) : ℚ) = (n.choose j : ℚ) * R p ((p * n : ℕ) : ℚ) (p * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [R, U]
  have hp0 : 0 < p := hp.out.pos
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 := choose_mul_eq' (p * n) (p * j) (by nlinarith)
  have h2 := choose_mul_eq' n j hj
  have h3 := Gp_split hp0 ((p * n : ℕ) : ℚ) j
  have h4 : ((p * n : ℕ) : ℚ) / (p : ℚ) = (n : ℚ) := by
    push_cast
    field_simp
  have h5 : (-1 : ℚ) ^ (p * j) = (-1) ^ j := by
    rw [pow_mul, hodd.neg_one_pow]
  rw [h3, h4, h5] at h1
  have hpj : ((p * j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p * j := Nat.mul_pos hp0 hj
    positivity
  have hj0 : (j : ℚ) ≠ 0 := by positivity
  have hpq : (p : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpj
  rw [h1]
  push_cast
  have h6 : (n : ℚ) * (-1) ^ j * Gp n j = -((n.choose j : ℚ) * (j : ℚ)) := by rw [h2]; ring
  linear_combination (-(p : ℚ) * R p ((p : ℚ) * (n : ℚ)) (p * j)) * h6

/-! ### The quadratic term in the product over units -/

lemma D.pow0 {x : ℚ} (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) :=
  (hx.pow n).le (Nat.zero_le _)

lemma D.two : D p 0 (2 : ℚ) := by simpa using D.nat (p := p) 2

lemma D.three : D p 0 (3 : ℚ) := by simpa using D.nat (p := p) 3

lemma prod_expand2 {ι : Type*} [DecidableEq ι] (hp2 : ¬ p ∣ 2) (s : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p 0 x) (ha : ∀ i ∈ s, D p 0 (a i)) :
    ∃ W : ℚ, D p 0 W ∧ ∏ i ∈ s, (1 - x * a i) =
      1 - x * (∑ i ∈ s, a i) + x ^ 2 * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) +
        x ^ 3 * W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, D.zero 0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨W, hW, hprod⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hab := ha b (Finset.mem_insert_self b s)
    have hS1 : D p 0 (∑ i ∈ s, a i) :=
      D.sum s a fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS2 : D p 0 (∑ i ∈ s, a i ^ 2) :=
      D.sum s _ fun i hi => (ha i (Finset.mem_insert_of_mem hi)).pow0 2
    have h2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
    have hE : D p 0 (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) := by
      rw [div_eq_mul_inv]
      exact ((hS1.pow0 2).sub hS2).mul0 h2
    refine ⟨W - a b * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) - x * a b * W, ?_, ?_⟩
    · exact (hW.sub (hab.mul0 hE)).sub ((hx.mul0 hab).mul0 hW)
    · rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, hprod]
      ring

omit hp in
lemma sum_U_double {q : ℕ} (hp' : p.Prime) (hp2 : ¬ p ∣ 2) (hpq : p ∣ q)
    (hq : Nat.Coprime q 2) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f (2 * u % q) = ∑ u ∈ U p q, f u := by
  have hinj : Set.InjOn (fun u => 2 * u % q) (U p q : Set ℕ) := by
    intro u hu v hv h
    have hu' := mem_U.mp (Finset.mem_coe.mp hu)
    have hv' := mem_U.mp (Finset.mem_coe.mp hv)
    have h1 : 2 * u ≡ 2 * v [MOD q] := h
    have h2 : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime hq h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hu'.1 hv'.1
  have himg : (U p q).image (fun u => 2 * u % q) = U p q := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := mem_U.mp hu
      have hq0 : 0 < q := by omega
      refine mem_U.mpr ⟨Nat.mod_lt _ hq0, ?_⟩
      intro hd
      have h3 : p ∣ 2 * u := (Nat.dvd_mod_iff hpq).mp hd
      rcases (Nat.Prime.dvd_mul hp').mp h3 with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ u ∈ U p q, f (2 * u % q)
      = ∑ w ∈ (U p q).image (fun u => 2 * u % q), f w := by
        rw [Finset.sum_image hinj]
    _ = ∑ u ∈ U p q, f u := by rw [himg]

lemma D_inv_pow_congr {s x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p s ((x : ℚ) - (y : ℚ))) (j : ℕ) :
    D p s (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) := by
  have hx0 : (x : ℚ) ≠ 0 := by
    intro h0
    apply hx
    have h1 : x = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hy0 : (y : ℚ) ≠ 0 := by
    intro h0
    apply hy
    have h1 : y = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hxx : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hx0
  have hyy : (y : ℚ) * (y : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have h1 : D p s ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) := by
    have h2 : (x : ℚ)⁻¹ - (y : ℚ)⁻¹ = -(((x : ℚ) - (y : ℚ)) * ((x : ℚ)⁻¹ * (y : ℚ)⁻¹)) := by
      linear_combination (y : ℚ)⁻¹ * hxx - (x : ℚ)⁻¹ * hyy
    rw [h2]
    exact (h.mul0 (((D.inv hx).mul (D.inv hy)).le (by omega))).neg
  induction j with
  | zero => simpa using D.zero (p := p) s
  | succ j ih =>
    have h3 : ((x : ℚ)⁻¹) ^ (j + 1) - ((y : ℚ)⁻¹) ^ (j + 1) =
        (x : ℚ)⁻¹ * (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) +
          ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) * ((y : ℚ)⁻¹) ^ j := by ring
    rw [h3]
    exact ((D.inv hx).mul0' ih).add (h1.mul0 ((D.inv hy).pow0 j))

/-! ### power sums over the units below `p^s` -/

/-- `sg p q j = ∑_{0<u<q, p ∤ u} u^(-j)` -/
def sg (p q j : ℕ) : ℚ := ∑ u ∈ U p q, ((u : ℚ)⁻¹) ^ j

lemma sg_scale (hp2 : ¬ p ∣ 2) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    D p s (((2 : ℚ) ^ j - 1) * sg p (p ^ s) j) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hq2 : Nat.Coprime (p ^ s) 2 :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp2)
  have h1 : sg p (p ^ s) j = ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j := by
    unfold sg
    exact (sum_U_double hp.out hp2 hpq hq2 (fun w => ((w : ℚ)⁻¹) ^ j)).symm
  have h2 : D p s (∑ u ∈ U p (p ^ s),
      ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j - (((2 * u : ℕ) : ℚ)⁻¹) ^ j)) := by
    apply D.sum
    intro u hu
    have hu' := mem_U.mp hu
    have h2u : ¬ p ∣ 2 * u := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    have hmod : ¬ p ∣ 2 * u % p ^ s := fun hd => h2u ((Nat.dvd_mod_iff hpq).mp hd)
    apply D_inv_pow_congr hmod h2u
    have h5 : ((2 * u % p ^ s : ℕ) : ℚ) - ((2 * u : ℕ) : ℚ) =
        -((p : ℚ) ^ s * ((2 * u / p ^ s : ℕ) : ℚ)) := by
      have h6 := Nat.div_add_mod (2 * u) (p ^ s)
      have h7 : ((p ^ s * (2 * u / p ^ s) + 2 * u % p ^ s : ℕ) : ℚ) = ((2 * u : ℕ) : ℚ) := by
        rw [h6]
      push_cast at h7 ⊢
      linarith
    rw [h5]
    exact ((D.ppow s).mul0 (D.nat _)).neg
  rw [Finset.sum_sub_distrib, ← h1] at h2
  have h3 : ∑ u ∈ U p (p ^ s), (((2 * u : ℕ) : ℚ)⁻¹) ^ j = ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j := by
    unfold sg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast
    rw [mul_inv, mul_pow]
  rw [h3] at h2
  have h4 : ((2 : ℚ) ^ j - 1) * sg p (p ^ s) j =
      (2 : ℚ) ^ j * (sg p (p ^ s) j - ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j) := by
    have h5 : (2 : ℚ) ^ j * ((2 : ℚ)⁻¹) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (sg p (p ^ s) j) * h5
  rw [h4]
  exact (D.two.pow0 j).mul0' h2

omit hp in
lemma D.congr {e : ℕ} {x y : ℚ} (h : D p e x) (hxy : x = y) : D p e y := hxy ▸ h

lemma sg_D0 (q j : ℕ) : D p 0 (sg p q j) :=
  D.sum _ _ fun _ hu => (D.inv (mem_U.mp hu).2).pow0 j


/-- Reduce the length of a reciprocal-square sum by splitting into blocks. -/
lemma blocks_sq {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p s (sg p (t*p^s) 2 - t*sg p (p^s) 2) := by
  have hd : p ∣ p^s := dvd_pow_self p (by omega)
  unfold sg
  rw [sum_U_blocks hd, show (t:ℚ) * _ = ∑ _ ∈ range t, ∑ u ∈ U p (p^s), ((u:ℚ)⁻¹)^2
    by simp, ← sum_sub_distrib]
  apply D.sum
  intro i _
  rw [← sum_sub_distrib]
  apply D.sum
  intro u hu
  have a := (mem_U.mp hu).2
  have b := dvd_mul_of_dvd_right hd i
  exact D_inv_pow_congr (mt (Nat.dvd_add_right b).mp a) a
    (((D.nat i).mul0' (D.ppow s)).congr (by push_cast; ring)) 2

noncomputable def corr (p s : ℕ) := ((p:ℚ)^s)^2 * sg p (p^s) 2 / 2

lemma corr_bounds (h3 : 3 ≤ p) {s : ℕ} (hs : 1 ≤ s) :
    D p (2*s) (corr p s) ∧ D p (3*s) (3*corr p s) := by
  have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
  have d : D p 0 (2:ℚ)⁻¹ := by simpa using D.inv nd
  have w := (D.ppow (p:=p) s).pow 2
  constructor
  · exact (((w.mul0 (sg_D0 _ _)).mul0 d).le (by omega)).congr (by unfold corr; ring)
  · exact (((w.mul (sg_scale nd hs 2)).mul0 d).le (by omega)).congr (by unfold corr; ring)

/-- Evaluate the quadratic product expansion first at its length L,
where the ratio is exactly one. This gives its linear coefficient
without cancelling any p-factor from a congruence. -/
lemma Rexp (h3 : 3 ≤ p) {s : ℕ} (hs : 1 ≤ s) (A t : ℕ) :
    D p (3*s) (R p (A*(p:ℚ)^s) (t*p^s) - 1 -
      corr p s * ((A:ℚ)*t^2 - A^2*(t:ℚ))) := by
  have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
  have di : D p 0 (2:ℚ)⁻¹ := by simpa using D.inv nd
  let L := t*p^s
  let B := sg p L 1
  let C := (B^2 - sg p L 2)/2
  have c0 : D p 0 C := by
    unfold C
    rw [div_eq_mul_inv]
    exact (((sg_D0 L 1).pow0 2).sub (sg_D0 L 2)).mul0 di
  have E (x : ℚ) (hx : D p s x) :
      ∃ w, D p 0 w ∧ R p x L = 1 - x*B + x^2*C + x^3*w := by
    obtain ⟨w,h,e⟩ := prod_expand2 nd (U p L) (fun i => (i:ℚ)⁻¹) x
      (hx.le (Nat.zero_le _)) (fun _ hi => D.inv (mem_U.mp hi).2)
    exact ⟨w,h,by simpa only [R, div_eq_mul_inv, B, C, sg, pow_one] using e⟩
  have l : D p s (L:ℚ) := by simpa [L] using (D.nat t).mul0' (D.ppow (p:=p) s)
  obtain ⟨w,hw,ew⟩ := E L l
  have hL : R p L L = 1 := by
    have hd : p ∣ L := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : s ≠ 0)) t
    obtain ⟨u,eu⟩ := hd
    rw [eu]
    simpa only [Nat.choose_self,Nat.cast_one,one_mul] using
      (choose_ratio (p:=p) (by omega) u u).symm
  have eq : B = L*C + (L:ℚ)^2*w := by
    by_cases h : L = 0
    · simp [B,sg,U,h]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℚ) |>.mpr h)
    linear_combination ew-hL
  have b : D p s B := eq.symm ▸ (l.mul0 c0).add (((l.pow 2).mul0 hw).le (by omega))
  have c : D p s (C + t*sg p (p^s) 2/2) :=
    ((((b.pow 2).le (by omega : s ≤ s*2)).sub (blocks_sq hs t)).mul0 di).congr
      (by unfold C L; ring)
  have x := (D.nat A).mul0' (D.ppow (p:=p) s)
  obtain ⟨v,hv,h⟩ := E _ x
  change D p _ (R p _ L - _ - _)
  rw [h,eq]
  have d := ((((x.pow 2).sub (by simpa [two_mul,mul_two] using x.mul l)).mul c).le
    (by omega : 3*s ≤ s*2+s))
  exact ((d.sub (((x.mul (l.pow 2)).mul0 hw).le (by omega))).add
    (((x.pow 3).mul0 hv).le (by omega))).congr (by unfold corr L; push_cast; ring)

end LtsJacobsthal

namespace A333564P
open Finset LtsJacobsthal


/-- `H d j = C(d+j-1, j)` (coefficients of `(1-X)^(-d)`). -/
def H (d j : ℕ) : ℕ := (d + j - 1).choose j

/-- `G m k = [X^k] (1+X)^m (1-X)^(-(m-k))`. -/
def G (m k : ℕ) : ℕ := ∑ x ∈ antidiagonal k, m.choose x.1 * H (m - k) x.2

private lemma H_zero (d : ℕ) : H d 0 = 1 := by simp [H]

private lemma H_step (d j : ℕ) : H (d + 1) (j + 1) = H d (j + 1) + H (d + 1) j := by
  unfold H
  rw [show d + 1 + (j + 1) - 1 = (d + j) + 1 by omega, show d + (j + 1) - 1 = d + j by omega,
    show d + 1 + j - 1 = d + j by omega, Nat.choose_succ_succ']
  ring

private lemma H_zero_succ (j : ℕ) : H 0 (j + 1) = 0 := by
  unfold H
  rw [show 0 + (j + 1) - 1 = j by omega]
  exact Nat.choose_succ_self j

private lemma G_diag (m : ℕ) : G m m = 1 := by
  cases m with
  | zero => simp [G, H]
  | succ m =>
    unfold G
    rw [Nat.sub_self, Finset.Nat.sum_antidiagonal_succ']
    simp [H_zero_succ, H_zero]

private lemma G_rec (m k : ℕ) (hk : k < m) : G (m + 1) (k + 1) = 2 * G m k + G m (k + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
  have h1 : m + 1 - (k + 1) = d + 1 := by omega
  have h2 : m - (k + 1) = d := by omega
  unfold G
  rw [h1, h2, hd]
  have hA : ∑ x ∈ antidiagonal (k + 1), (m + 1).choose x.1 * H (d + 1) x.2
      = ∑ x ∈ antidiagonal k, m.choose x.1 * H (d + 1) x.2
        + ∑ x ∈ antidiagonal (k + 1), m.choose x.1 * H (d + 1) x.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib, Nat.choose_zero_right]
    ring
  have hB : ∑ x ∈ antidiagonal (k + 1), m.choose x.1 * H (d + 1) x.2
      = ∑ x ∈ antidiagonal k, m.choose x.1 * H (d + 1) x.2
        + ∑ x ∈ antidiagonal (k + 1), m.choose x.1 * H d x.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [H_step, H_zero, mul_add, Finset.sum_add_distrib]
    ring
  rw [hA, hB]
  ring

/-! ### The binomial triangle -/

/-- `W m k = ∑_{j ≤ k} (-1)^(k-j) 2^j C(m,j)` -/
def W (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => -W m k + 2 ^ (k + 1) * ((m.choose (k + 1) : ℕ) : ℤ)

private lemma W_zero (m : ℕ) : W m 0 = 1 := rfl

lemma W_succ (m k : ℕ) :
    W m (k + 1) = -W m k + 2 ^ (k + 1) * ((m.choose (k + 1) : ℕ) : ℤ) := rfl

private lemma W_rec (m : ℕ) : ∀ k : ℕ, W (m + 1) (k + 1) = 2 * W m k + W m (k + 1)
  | 0 => by
    rw [W_succ, W_succ, W_zero, W_zero, Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    ring
  | k + 1 => by
    rw [W_succ (m + 1) (k + 1), W_rec m k, W_succ m (k + 1), W_succ m k,
      Nat.choose_succ_succ' m (k + 1)]
    push_cast
    ring

lemma W_diag : ∀ m : ℕ, W m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [W_rec m m, W_succ m m, W_diag m, Nat.choose_succ_self]
    push_cast
    ring

private lemma G_eq_W : ∀ m k : ℕ, k ≤ m → (G m k : ℤ) = W m k
  | m, 0, _ => by
    have : G m 0 = 1 := by simp [G, H]
    rw [this, W_zero]
    simp
  | 0, k + 1, h => by omega
  | m + 1, k + 1, h => by
    by_cases hkm : k + 1 = m + 1
    · have : k = m := by omega
      subst this
      rw [G_diag, W_diag]
      simp
    · rw [G_rec m k (by omega), W_rec m k]
      push_cast
      rw [G_eq_W m k (by omega), G_eq_W m (k + 1) (by omega)]

/-- `q(n) = A119259(n)` as the sum used in the A119259 proof -/
def qa (n : ℕ) : ℤ := ((∑ x ∈ antidiagonal n, (2 * n).choose x.1 * H n x.2 : ℕ) : ℤ)

private lemma a_eq (n : ℕ) :
    qa n = ((∑ x ∈ antidiagonal n, (2 * n).choose x.1 * H n x.2 : ℕ) : ℤ) := rfl

lemma qa_eq_W (n : ℕ) : qa n = W (2 * n) n := by
  rw [← G_eq_W (2 * n) n (by omega)]
  unfold qa G
  rw [show 2 * n - n = n by omega]

private lemma H_mul (n j : ℕ) (hn : 1 ≤ n) : H n j * (n + j) = (n + j).choose j * n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold H
  rw [show n' + 1 + j - 1 = n' + j by omega]
  have s1 := Nat.add_one_mul_choose_eq (n' + j) j
  have s2 := Nat.choose_succ_right_eq (n' + j + 1) j
  rw [show n' + j + 1 - j = n' + 1 by omega] at s2
  rw [show n' + 1 + j = n' + j + 1 by ring]
  linarith

private lemma choose_prod (i j : ℕ) :
    (2 * (i + j)).choose i * (i + j + j).choose j =
      (2 * (i + j)).choose (i + j) * (i + j).choose i := by
  have c1 := Nat.choose_mul (n := 2 * (i + j)) (k := i + j + j) (s := i + j) (by omega)
  rw [show 2 * (i + j) - (i + j) = i + j by omega, show i + j + j - (i + j) = j by omega] at c1
  have c2 : (2 * (i + j)).choose (i + j + j) = (2 * (i + j)).choose i :=
    Nat.choose_symm_of_eq_add (by omega)
  have c3 : (i + j + j).choose (i + j) = (i + j + j).choose j :=
    Nat.choose_symm_of_eq_add (by omega)
  have c4 : (i + j).choose j = (i + j).choose i := Nat.choose_symm_of_eq_add (by omega)
  rw [c2, c3, c4] at c1
  exact c1

private lemma term (i j : ℕ) (h : 1 ≤ i + j) :
    (((2 * (i + j)).choose i * H (i + j) j : ℕ) : ℚ) =
      ((2 * (i + j)).choose (i + j) : ℚ) * ((i + j).choose i : ℚ) * ((i + j : ℕ) : ℚ)
        / (((i + j : ℕ) : ℚ) + j) := by
  have hn : (2 * (i + j)).choose i * H (i + j) j * (i + j + j) =
      (2 * (i + j)).choose (i + j) * (i + j).choose i * (i + j) := by
    rw [mul_assoc, H_mul (i + j) j h, ← mul_assoc, choose_prod]
  have h1 : (1 : ℚ) ≤ ((i + j : ℕ) : ℚ) := by exact_mod_cast h
  have h2 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  have hpos : (((i + j : ℕ) : ℚ) + j) ≠ 0 := by
    have : (0 : ℚ) < ((i + j : ℕ) : ℚ) + j := by linarith
    exact this.ne'
  rw [eq_div_iff hpos]
  exact_mod_cast hn

/-- the symmetrized summand -/
def Bq (n i j : ℕ) : ℚ :=
  3 * ((2 * n).choose n : ℚ) * (n.choose i : ℚ) * (n : ℚ) ^ 2 / (((n : ℚ) + i) * ((n : ℚ) + j))

private lemma pair (i j : ℕ) (h : 1 ≤ i + j) :
    (((2 * (i + j)).choose i * H (i + j) j : ℕ) : ℚ) +
      (((2 * (i + j)).choose j * H (i + j) i : ℕ) : ℚ) = Bq (i + j) i j := by
  have t2 := term j i (by omega)
  rw [show j + i = i + j by ring] at t2
  have c : (i + j).choose j = (i + j).choose i := Nat.choose_symm_of_eq_add (by omega)
  rw [term i j h, t2, c]
  unfold Bq
  have h1 : (1 : ℚ) ≤ (i : ℚ) + j := by exact_mod_cast h
  have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
  have hj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  have d1 : (i : ℚ) + j + j ≠ 0 := by linarith
  have d2 : (i : ℚ) + j + i ≠ 0 := by linarith
  push_cast
  field_simp
  ring

private lemma two_a (n : ℕ) (hn : 1 ≤ n) :
    2 * (qa n : ℚ) = ∑ x ∈ antidiagonal n, Bq n x.1 x.2 := by
  have h1 : (qa n : ℚ) = ∑ x ∈ antidiagonal n, ((((2 * n).choose x.1 * H n x.2 : ℕ)) : ℚ) := by
    rw [a_eq, Int.cast_natCast, Nat.cast_sum]
  have h2 : ∑ x ∈ antidiagonal n, ((((2 * n).choose x.1 * H n x.2 : ℕ)) : ℚ)
      = ∑ x ∈ antidiagonal n, ((((2 * n).choose x.2 * H n x.1 : ℕ)) : ℚ) := by
    have := Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun x : ℕ × ℕ => ((((2 * n).choose x.1 * H n x.2 : ℕ)) : ℚ))
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    exact this.symm
  have h3 : 2 * (qa n : ℚ) = ∑ x ∈ antidiagonal n, ((((2 * n).choose x.1 * H n x.2 : ℕ)) : ℚ)
      + ∑ x ∈ antidiagonal n, ((((2 * n).choose x.2 * H n x.1 : ℕ)) : ℚ) := by
    rw [← h2, ← h1]; ring
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hpos : 1 ≤ x.1 + x.2 := by omega
  rw [← hx']
  exact pair x.1 x.2 hpos

private lemma Bq_D0 {p : ℕ} [Fact p.Prime] (i j : ℕ) (h : 1 ≤ i + j) : D p 0 (Bq (i + j) i j) := by
  rw [← pair i j h]
  exact (D.nat _).add (D.nat _)

private lemma split_sum (p M : ℕ) (hp : 0 < p) (F : ℕ × ℕ → ℚ) :
    ∑ x ∈ antidiagonal (p * M), F x =
      ∑ y ∈ antidiagonal M, F (p * y.1, p * y.2) +
      ∑ x ∈ (antidiagonal (p * M)).filter (fun x => ¬ p ∣ x.1), F x := by
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal (p * M)) (fun x => p ∣ x.1)]
  congr 1
  symm
  apply Finset.sum_nbij' (fun y => (p * y.1, p * y.2)) (fun x => (x.1 / p, x.2 / p))
  · intro y hy
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_filter] at hy ⊢
    exact ⟨by rw [← hy]; ring, dvd_mul_right _ _⟩
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_filter] at hx ⊢
    obtain ⟨hs, ⟨c, hc⟩⟩ := hx
    have hx2 : p ∣ x.2 := by
      have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_right ⟨c, hc⟩).mp this
    obtain ⟨d, hd⟩ := hx2
    rw [hc, hd, Nat.mul_div_cancel_left c hp, Nat.mul_div_cancel_left d hp]
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [mul_add, ← hc, ← hd, hs]
  · intro y _
    simp only [Nat.mul_div_cancel_left _ hp]
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, mem_filter] at hx
    obtain ⟨hs, h1⟩ := hx
    have h2 : p ∣ x.2 := by
      have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_right h1).mp this
    ext
    · exact Nat.mul_div_cancel' h1
    · exact Nat.mul_div_cancel' h2
  · intro y _
    rfl

private lemma bq_key {p : ℕ} [Fact p.Prime] (N i j g i0 j0 m s : ℕ) (hg : 1 ≤ g)
    (hi : i = g * i0) (hj : j = g * j0) (hN : N = g * (m * p ^ s)) (hij : i + j = N)
    (hi0 : ¬ p ∣ i0) (hu1 : ¬ p ∣ m * p ^ s + i0) (hu2 : ¬ p ∣ m * p ^ s + j0) :
    Bq N i j = (p : ℚ) ^ (3 * s) * (3 * ((2 * N).choose N : ℚ) *
      ((N - 1).choose (i - 1) : ℚ) * (m : ℚ) ^ 3 * ((i0 : ℕ) : ℚ)⁻¹ *
      (((m * p ^ s + i0 : ℕ)) : ℚ)⁻¹ * (((m * p ^ s + j0 : ℕ)) : ℚ)⁻¹) := by
  have hi0pos : 1 ≤ i0 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · exact absurd (h ▸ dvd_zero p) hi0
    · exact h
  have hipos : 1 ≤ i := by rw [hi]; exact Nat.mul_pos hg hi0pos
  have hNpos : 1 ≤ N := by omega
  have hC : (N.choose i : ℚ) * i = N * ((N - 1).choose (i - 1) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (i - 1)
    rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hipos] at h
    exact_mod_cast h.symm
  have hiq : (i : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ i := by exact_mod_cast hipos
    linarith
  have hCq : (N.choose i : ℚ) = N * ((N - 1).choose (i - 1) : ℚ) / i := by
    rw [eq_div_iff hiq]; exact hC
  unfold Bq
  rw [hCq]
  subst hi hj hN
  have hg0 : (g : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  have hi0' : (i0 : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ i0 := by exact_mod_cast hi0pos
    linarith
  have hU1 : (m : ℚ) * (p : ℚ) ^ s + i0 ≠ 0 := by
    have : m * p ^ s + i0 ≠ 0 := fun h => hu1 (h ▸ dvd_zero p)
    exact_mod_cast this
  have hU2 : (m : ℚ) * (p : ℚ) ^ s + j0 ≠ 0 := by
    have : m * p ^ s + j0 ≠ 0 := fun h => hu2 (h ▸ dvd_zero p)
    exact_mod_cast this
  have hD1 : (g : ℚ) * ((m : ℚ) * (p : ℚ) ^ s) + g * i0 ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hg0 hU1
  have hD2 : (g : ℚ) * ((m : ℚ) * (p : ℚ) ^ s) + g * j0 ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hg0 hU2
  push_cast
  field_simp
  ring

private lemma bq_D {p : ℕ} [Fact p.Prime] (N i j g i0 j0 m s : ℕ) (hg : 1 ≤ g)
    (hi : i = g * i0) (hj : j = g * j0) (hN : N = g * (m * p ^ s)) (hij : i + j = N)
    (hi0 : ¬ p ∣ i0) (hu1 : ¬ p ∣ m * p ^ s + i0) (hu2 : ¬ p ∣ m * p ^ s + j0) :
    D p (3 * s) (Bq N i j) := by
  have key := bq_key N i j g i0 j0 m s hg hi hj hN hij hi0 hu1 hu2
  rw [key]
  have h0 : D p 0 (3 * ((2 * N).choose N : ℚ) *
      ((N - 1).choose (i - 1) : ℚ) * (m : ℚ) ^ 3 * ((i0 : ℕ) : ℚ)⁻¹ *
      (((m * p ^ s + i0 : ℕ)) : ℚ)⁻¹ * (((m * p ^ s + j0 : ℕ)) : ℚ)⁻¹) :=
    (((((D.three.mul0 (D.nat _)).mul0 (D.nat _)).mul0 ((D.nat m).pow0 3)).mul0
      (D.inv hi0)).mul0 (D.inv hu1)).mul0 (D.inv hu2)
  exact (D.ppow (3 * s)).mul0 h0


/-- At the same scale for both binomials the two quadratic errors
combine into a factor (a+u)(a+v), exactly the denominator of Bq. -/
private lemma ratios {p s : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hs : 1 ≤ s)
    (a u v : ℕ) (ha : u+v = a) :
    D p (3*s) (R p ((2*a:ℕ)*(p:ℚ)^s) (a*p^s) * R p (a*(p:ℚ)^s) (u*p^s) - 1
      + corr p s * a * ((a:ℚ)+u)*(a+v)) := by
  have c := (corr_bounds hp hs).1
  have d (x y : ℕ) : D p (2*s) (R p (x*(p:ℚ)^s) (y*p^s) - 1) := by
    have h := ((D.nat x).mul0 ((D.nat (p:=p) y).pow0 2)).sub
      (((D.nat x).pow0 2).mul0 (D.nat y))
    exact (((Rexp hp hs x y).le (by omega : 2*s ≤ 3*s)).add (c.mul0 h)).congr (by ring)
  have e := ((d (2*a) a).mul (d a u)).le (by omega : 3*s ≤ 2*s+2*s)
  exact (((Rexp hp hs (2*a) a).add (Rexp hp hs a u)).add e).congr (by
    subst a; push_cast; ring)

private lemma div_term {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (e m M i j : ℕ) (hm : 1 ≤ m)
    (hM : M = m*p^e) (hij : i+j = M) :
    D p (3*(e+1)) (Bq (p*M) (p*i) (p*j) - Bq M i j) := by
  have hp0 : 0 < p := by omega
  have hpos : 0 < M := by rw [hM]; positivity
  have scale : Bq (p*M) (p*i) (p*j) =
      Bq M i j * R p ((p*(2*M):ℕ):ℚ) (p*M) * R p ((p*M:ℕ):ℚ) (p*i) := by
    unfold Bq
    rw [show 2*(p*M) = p*(2*M) by ring, choose_ratio (p:=p) (by omega),
      choose_ratio (p:=p) (by omega)]
    push_cast
    rw [← mul_add, ← mul_add]
    field_simp
  obtain ⟨b,c,u,rfl,hi,hu⟩ : ∃ b c u, e = b+c ∧ i = p^b*u ∧ (c = 0 ∨ ¬ p ∣ u) := by
    by_cases h : p^e ∣ i
    · obtain ⟨u,rfl⟩ := h
      exact ⟨e,0,u,rfl,rfl,Or.inl rfl⟩
    obtain ⟨b,u,hu,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show i ≠ 0 by rintro rfl; simp at h) p (by omega)
    have hb : b < e := by
      by_contra! w
      exact h (hi ▸ dvd_mul_of_dvd_left (pow_dvd_pow p w) u)
    exact ⟨b,e-b,u,by omega,hi,Or.inr hu⟩
  let a := m*p^c
  have h : M = p^b*a := by rw [hM]; unfold a; ring
  obtain ⟨v,hj⟩ : p^b ∣ j :=
    (Nat.dvd_add_right ⟨u,hi⟩).mp (by rw [hij,h]; exact dvd_mul_right _ _)
  have ha : u+v = a := Nat.eq_of_mul_eq_mul_left (pow_pos hp0 b) (by rw [mul_add,←hi,←hj,hij,h])
  have d : D p (3*c) (Bq M i j) := by
    by_cases z : c = 0
    · rw [z, mul_zero, ← hij]; exact Bq_D0 i j (by omega)
    have hd : p ∣ a := dvd_mul_of_dvd_right (dvd_pow_self p z) _
    have nu := hu.resolve_left z
    have nv : ¬p ∣ v := fun x => nu ((Nat.dvd_add_left x).mp (by rwa [ha]))
    exact bq_D M i j (p^b) u v m c (pow_pos hp0 b) hi hj h hij nu
      (mt (Nat.dvd_add_right hd).mp nu) (mt (Nat.dvd_add_right hd).mp nv)
  have r := ratios hp (by omega : 1 ≤ b+1) a u v ha
  rw [← show p*M = a*p^(b+1) by rw [h]; ring,
    ← show p*i = u*p^(b+1) by rw [hi]; ring] at r
  rw [show ((2*a:ℕ):ℚ)*p^(b+1) = ((p*(2*M):ℕ):ℚ) by rw [h]; push_cast; ring,
    show (a:ℚ)*p^(b+1) = ((p*M:ℕ):ℚ) by rw [h]; push_cast; ring] at r
  have n : D p c (a:ℚ) := by simpa [a] using (D.nat m).mul0' (D.ppow (p:=p) c)
  have t := (corr_bounds hp (by omega : 1 ≤ b+1)).2
  have w := (((t.mul (n.pow 3)).mul0 (D.nat ((2*M).choose M))).mul0 (D.nat (M.choose i)))
  rw [scale]
  refine ((d.mul r).sub (w.le (by omega))).le (by omega) |>.congr ?_
  have za : 0 < a := by unfold a; positivity
  have eq : Bq M i j * ((a:ℚ)+u)*(a+v) =
      3*((2*M).choose M : ℚ)*(M.choose i : ℚ)*(a:ℚ)^2 := by
    unfold Bq
    rw [h,hi,hj]
    push_cast
    rw [← mul_add, ← mul_add]
    field_simp
  linear_combination corr p (b+1)*a*eq

lemma one_step {p : ℕ} [Fact p.Prime] (h3 : 3 ≤ p) (e m : ℕ) (hm : 1 ≤ m) :
    (p : ℤ) ^ (3 * (e + 1)) ∣ qa (p * (m * p ^ e)) - qa (m * p ^ e) := by
  have hp0 : 0 < p := by omega
  have hMpos : 1 ≤ m * p ^ e := Nat.mul_pos hm (pow_pos hp0 e)
  have hNpos : 1 ≤ p * (m * p ^ e) := Nat.mul_pos hp0 hMpos
  have hU : D p (3 * (e + 1)) (∑ x ∈ (antidiagonal (p * (m * p ^ e))).filter
      (fun x => ¬ p ∣ x.1), Bq (p * (m * p ^ e)) x.1 x.2) := by
    apply D.sum
    intro x hx
    rw [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨hs, hx1⟩ := hx
    have hpN : p ∣ m * p ^ (e + 1) := ⟨m * p ^ e, by ring⟩
    have hx2 : ¬ p ∣ x.2 := by
      intro h
      apply hx1
      have : p ∣ x.1 + x.2 := by rw [hs]; exact dvd_mul_right p _
      exact (Nat.dvd_add_left h).mp this
    exact bq_D (p * (m * p ^ e)) x.1 x.2 1 x.1 x.2 m (e + 1) le_rfl (by ring) (by ring)
      (by ring) hs hx1 (fun h => hx1 ((Nat.dvd_add_right hpN).mp h))
      (fun h => hx2 ((Nat.dvd_add_right hpN).mp h))
  have hP : D p (3 * (e + 1)) (∑ y ∈ antidiagonal (m * p ^ e),
      (Bq (p * (m * p ^ e)) (p * y.1) (p * y.2) - Bq (m * p ^ e) y.1 y.2)) := by
    apply D.sum
    intro y hy
    exact div_term h3 e m (m * p ^ e) y.1 y.2 hm rfl (Finset.HasAntidiagonal.mem_antidiagonal.mp hy)
  have h2 : D p (3 * (e + 1)) (2 * ((qa (p * (m * p ^ e)) : ℚ) - qa (m * p ^ e))) := by
    rw [mul_sub, two_a _ hNpos, two_a _ hMpos,
      split_sum p (m * p ^ e) hp0 (fun x => Bq (p * (m * p ^ e)) x.1 x.2)]
    refine (hP.add hU).congr ?_
    rw [Finset.sum_sub_distrib]
    ring
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h3 : D p (3 * (e + 1)) (((qa (p * (m * p ^ e)) - qa (m * p ^ e) : ℤ) : ℚ)) :=
    D.ucancel hp2 (h2.congr (by push_cast; ring))
  exact D.dvd h3

end A333564P

namespace A333564Identity
open Finset

def negSum (n m : ℕ) : ℤ :=
  ∑ k ∈ range (m+1), (-1 : ℤ)^k*((n+k).choose k : ℤ)

def V (M : ℕ) : ℕ → ℤ
  | 0 => 1
  | k+1 => 2*V M k+(-1 : ℤ)^(k+1)*(M.choose (k+1) : ℤ)

lemma V_succ (M k : ℕ) :
    V M (k+1)=2*V M k+(-1 : ℤ)^(k+1)*(M.choose (k+1) : ℤ) := rfl

lemma V_rec (M : ℕ) : ∀ k : ℕ, V (M+1) (k+1)=V M (k+1)-V M k
  | 0 => by simp [V, Nat.choose_one_right]; ring
  | k+1 => by
    rw [V_succ (M+1) (k+1), V_rec M k, V_succ M (k+1), V_succ M k,
      Nat.choose_succ_succ']
    push_cast
    rw [pow_succ]
    ring

lemma V_diag : ∀ M : ℕ, V M M=1
  | 0 => rfl
  | M+1 => by
    rw [V_rec M M, V_succ M M, V_diag M, Nat.choose_succ_self]
    simp

lemma negSum_zero (n : ℕ) : negSum n 0=1 := by simp [negSum]

lemma negSum_step (n m : ℕ) :
    negSum n (m+1)=negSum n m+(-1 : ℤ)^(m+1)*((n+m+1).choose (m+1) : ℤ) := by
  rw [negSum, sum_range_succ]
  rfl

lemma negSum_rec (n m : ℕ) :
    negSum (n+1) (m+1)=negSum n (m+1)-negSum (n+1) m := by
  unfold negSum
  rw [sum_range_succ' (fun k => (-1 : ℤ)^k*((n+1+k).choose k : ℤ)) (m+1),
    sum_range_succ' (fun k => (-1 : ℤ)^k*((n+k).choose k : ℤ)) (m+1)]
  have hc (k : ℕ) : ((n+1+(k+1)).choose (k+1) : ℤ)=
      ((n+1+k).choose k : ℤ)+((n+(k+1)).choose (k+1) : ℤ) := by
    rw [show n+1+(k+1)=(n+k+1)+1 by omega, Nat.choose_succ_succ]
    push_cast
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  simp only [pow_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  simp_rw [hc, mul_add]
  rw [sum_add_distrib]
  have hn : (∑ k ∈ range (m+1), (-1 : ℤ)^(k+1)*((n+1+k).choose k : ℤ)) =
      -(∑ k ∈ range (m+1), (-1 : ℤ)^k*((n+1+k).choose k : ℤ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  rw [hn]
  ring

lemma negSum_zero_left_twice (m : ℕ) : 2*negSum 0 m=1+(-1 : ℤ)^m := by
  induction m with
  | zero => simp [negSum_zero]
  | succ m ih =>
    rw [negSum_step]
    simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
    linear_combination ih

lemma negSum_eq_V : ∀ n m : ℕ, negSum n m=V (n+m+1) m := by
  intro n
  induction n with
  | zero =>
    intro m
    have hF := negSum_zero_left_twice m
    have hV := V_diag (m+1)
    rw [V_succ, Nat.choose_self, Nat.cast_one, mul_one, pow_succ] at hV
    simp only [Nat.zero_add]
    omega
  | succ n ih =>
    intro m
    induction m with
    | zero => simp [negSum_zero, V]
    | succ m ihm =>
      rw [negSum_rec, ih, ihm]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (V_rec (n+m+2) m).symm

lemma complementary_triangles (M k : ℕ) (hk : k < M) :
    2^(M-k)*V M k+(-1 : ℤ)^(k+1)*A333564P.W M (M-k-1)=1 := by
  induction k with
  | zero =>
    have hw := A333564P.W_succ M (M-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), A333564P.W_diag,
      Nat.choose_self, Nat.cast_one, mul_one] at hw
    simp only [Nat.sub_zero, V, mul_one, zero_add, pow_one]
    linear_combination -hw
  | succ k ih =>
    have hprev := ih (by omega)
    have hw := A333564P.W_succ M (M-(k+1)-1)
    rw [show M-(k+1)-1+1=M-k-1 by omega] at hw
    have hc : M.choose (M-k-1)=M.choose (k+1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hc, show M-k-1=M-(k+1) by omega] at hw
    have hp : (2 : ℤ)^(M-k)=2*2^(M-(k+1)) := by
      rw [show M-k=(M-(k+1))+1 by omega, pow_succ]
      ring
    rw [hp] at hprev
    rw [V_succ, pow_succ (-1 : ℤ) (k+1)]
    linear_combination hprev-(-1 : ℤ)^(k+1)*hw

/-- The exact diagonal identity connecting the two original OEIS formulas. -/
theorem W_diagonal_identity (n : ℕ) (hn : 0 < n) :
    A333564P.W (2*n) n =
      2*(2^n*∑ k ∈ range n, (-1 : ℤ)^(n-1+k)*((n+k).choose k : ℤ))+(-1 : ℤ)^n := by
  have hc := complementary_triangles (2*n) (n-1) (by omega)
  rw [show 2*n-(n-1)=n+1 by omega, Nat.add_sub_cancel,
    Nat.sub_add_cancel (by omega : 1 ≤ n)] at hc
  have hf := negSum_eq_V n (n-1)
  rw [show n+(n-1)+1=2*n by omega] at hf
  have hsum : (∑ k ∈ range n, (-1 : ℤ)^(n-1+k)*((n+k).choose k : ℤ)) =
      (-1 : ℤ)^(n-1)*negSum n (n-1) := by
    rw [negSum, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  rw [hsum, hf]
  have hs : (-1 : ℤ)^(n-1) = -(-1)^n := by
    have hh : (-1 : ℤ)^n=(-1)^(n-1)*(-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hh]
    ring
  rw [hs]
  have hsq : (-1 : ℤ)^n*(-1)^n=1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_succ] at hc
  linear_combination (-1 : ℤ)^n*hc-A333564P.W (2*n) n*hsq

lemma cancel_two {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a : ℤ}
    (h : (p : ℤ)^e ∣ 2*a) : (p : ℤ)^e ∣ a := by
  have hcop : (p^e).Coprime 2 :=
    (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega : 2 < p) hp).pow_left e
  apply Int.dvd_of_dvd_mul_right_of_gcd_one h
  rw [← Nat.cast_pow]
  exact_mod_cast hcop

end A333564Identity

open A333564P A333564Identity OMA.S_oeis_a333564

theorem OMA.solution : type_of% @OMA.S_oeis_a333564.main := by
  rintro p hp h3 n (_|s) hn hs
  · omega
  have := Fact.mk hp
  have h := one_step h3 s n hn
  have e (m : ℕ) (hm : 0 < m) : qa m = 2 * a m + (-1:ℤ)^m := by
    rw [qa_eq_W, W_diagonal_identity m hm]; rfl
  rw [e _ (by positivity), e _ (by positivity), pow_mul (-1:ℤ) p,
    (hp.odd_of_ne_two (by omega)).neg_one_pow, add_sub_add_right_eq_sub,
    ← mul_sub, show p*(n*p^s) = n*p^(s+1) by ring] at h
  rw [Nat.add_sub_cancel]
  exact cancel_two hp h3 h
