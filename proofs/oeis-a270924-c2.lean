import OMAStatements.S_oeis_a270924_c2
import Mathlib

/-!
Proof of oeis-a270924-c2: a(n p^k) ≡ a(n p^(k-1)) (mod p^(2k)) for every prime p ≥ 3.

Write θ = X d/dX, N = p L with L = p^s n (so k = s + 1), and let b be the logarithmic derivative of F,
θF = b F. Here b(m) = 2 Sum of d^2 over the divisors d of m with m/d odd (`th_series`).

1. (`bb_cond`) If p^e | j then b(pj) ≡ b(j) (mod p^(2(e+1))): a divisor of pj with odd cofactor that does
   not divide j is a multiple of p^(e+1).
2. Let G be the series with θG = b(X) - b(X^p) (`gam`, `th_gam`). By 1 its coefficients have denominators
   prime to p, and that of X^(pj) is a multiple of p^(e+1) if p^e | j (`gam_mem`, `gam_mul`).
3. (`pow_expand`) F^N = F(X^p)^L exp(N G): both sides solve θV = N b V with V(0) = 1. The exponential is cut
   off after N terms, which changes nothing up to degree N.
4. (`general`) In [X^N] F(X^p)^L Sum_i (N^i / i!) G^i the term i = 0 is [X^L] F^L, that is a(L). The terms
   i ≥ 2 are 0 modulo p^(2k), since N^i / i! is (`fact_bound`, Legendre's formula, p ≥ 3). The term i = 1 is
   N times the sum over i' + j = L of [X^i'] F^L times [X^(pj)] G. If p^s | j the last factor has the missing
   p^k. If not, let p^e be the exact power in j, e < s; it is the exact power in i' too, and
   i' [X^i'] F^L = L [X^i'] (b F^L) gives [X^i'] F^L the factor p^(s-e), the last one having p^(e+1).

Statement 4 is proved for every integer power series F with constant term 1 whose b satisfies 1.
Multiple of p^s is meant in the ring `S p` of rationals with denominator prime to p.
-/
open PowerSeries Finset

namespace A270924c2

/-- Rationals with denominator prime to p. -/
def S (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ z : ℤ, (d : ℚ) * q = z}
  mul_mem' := by
    rintro a b ⟨d, hd, z, hz⟩ ⟨e, he, w, hw⟩
    refine ⟨d * e, fun h => ?_, z * w, ?_⟩
    · rcases (Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd h with h | h
      · exact hd h
      · exact he h
    · push_cast; rw [← hz, ← hw]; ring
  one_mem' := ⟨1, fun h => (Nat.prime_iff_prime_int.1 hp.out).not_isUnit (isUnit_of_dvd_one h), 1, by simp⟩
  add_mem' := by
    rintro a b ⟨d, hd, z, hz⟩ ⟨e, he, w, hw⟩
    refine ⟨d * e, fun h => ?_, z * e + w * d, ?_⟩
    · rcases (Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd h with h | h
      · exact hd h
      · exact he h
    · push_cast; rw [← hz, ← hw]; ring
  zero_mem' := ⟨1, fun h => (Nat.prime_iff_prime_int.1 hp.out).not_isUnit (isUnit_of_dvd_one h), 0, by simp⟩
  neg_mem' := by
    rintro a ⟨d, hd, z, hz⟩
    exact ⟨d, hd, -z, by push_cast; rw [← hz]; ring⟩

variable {p : ℕ} [hp : Fact p.Prime]

lemma S_div (z d : ℤ) (hd : ¬ (p : ℤ) ∣ d) : (z : ℚ) / d ∈ S p := by
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h; apply hd; rw [show d = 0 by exact_mod_cast h]; exact dvd_zero _
  exact ⟨d, hd, z, by field_simp⟩

/-- Multiples of p^s in S. -/
def Dv (p : ℕ) [Fact p.Prime] (s : ℕ) (q : ℚ) : Prop := ∃ x ∈ S p, q = (p : ℚ) ^ s * x

lemma Dv.add {s : ℕ} {a b : ℚ} (ha : Dv p s a) (hb : Dv p s b) : Dv p s (a + b) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x + y, add_mem hx hy, by ring⟩

lemma Dv.zero (s : ℕ) : Dv p s 0 := ⟨0, zero_mem _, by simp⟩

lemma Dv.sum {ι : Type} (T : Finset ι) (f : ι → ℚ) (s : ℕ) (h : ∀ i ∈ T, Dv p s (f i)) :
    Dv p s (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Dv.zero s
  | insert a T ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma Dv.mul {s t : ℕ} {a b : ℚ} (ha : Dv p s a) (hb : Dv p t b) : Dv p (s + t) (a * b) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x * y, mul_mem hx hy, by ring⟩

lemma Dv.mono {s t : ℕ} {a : ℚ} (h : t ≤ s) (ha : Dv p s a) : Dv p t a := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(p : ℚ) ^ u * x, mul_mem (pow_mem (natCast_mem _ p) _) hx, by ring⟩

lemma Dv.of_mem {a : ℚ} (h : a ∈ S p) : Dv p 0 a := ⟨a, h, by simp⟩

lemma Dv.int {s : ℕ} {z : ℤ} (h : Dv p s (z : ℚ)) : ((p : ℤ) ^ s) ∣ z := by
  obtain ⟨x, ⟨d, hd, w, hw⟩, hx⟩ := h
  have h1 : d * z = (p : ℤ) ^ s * w := by
    have : (d : ℚ) * z = (p : ℚ) ^ s * w := by rw [hx, ← hw]; ring
    exact_mod_cast this
  have hc : IsCoprime ((p : ℤ) ^ s) d :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp.out)).2 hd)
  exact hc.dvd_of_dvd_mul_left ⟨w, h1⟩

/-- N^i / i! is a multiple of p^(2r) for i ≥ 2 when p^r | N, p ≥ 3, r ≥ 1. -/
lemma fact_bound (hp3 : 3 ≤ p) (r n i : ℕ) (hr : 1 ≤ r) (hi : 2 ≤ i) :
    Dv p (2 * r) (((p ^ r * n : ℕ) : ℚ) ^ i / (i.factorial : ℚ)) := by
  obtain ⟨v, u, hu, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd i.factorial_ne_zero p hp.out.ne_one
  have h1 : v ≤ i - 2 := by
    have h2 := sub_one_mul_padicValNat_factorial (p := p) i
    have h3 : padicValNat p i.factorial = v := by
      rw [hv, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) (by rintro rfl; simp at hu),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hu, add_zero]
    have h4 : 0 < (p.digits i).sum := by
      by_contra h
      have h5 := Nat.modEq_digits_sum
      have h6 : p.digits i ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
      have h7 := Nat.getLast_digit_ne_zero p (m := i) (by omega)
      have h8 := List.single_le_sum (l := p.digits i) (by intro x _; exact Nat.zero_le x) _
        (List.getLast_mem h6)
      omega
    rw [h3] at h2
    have h5 : 2 * v ≤ (p - 1) * v := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : 2 * r + v ≤ r * i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have : 1 * j ≤ r * j := Nat.mul_le_mul_right _ hr
    have e : r * (2 + j) = 2 * r + r * j := by ring
    omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
  refine ⟨((p ^ w * n ^ i : ℕ) : ℤ) / ((u : ℤ) : ℚ), S_div _ _ (by exact_mod_cast hu), ?_⟩
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h; apply hu; rw [show u = 0 by exact_mod_cast h]; exact dvd_zero _
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hv]; push_cast
  rw [mul_pow, ← pow_mul, hw]
  field_simp
  ring

/-- x d/dx -/
noncomputable def th (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * PowerSeries.derivative ℚ f

lemma coeff_th (f : ℚ⟦X⟧) (m : ℕ) : coeff m (th f) = m * coeff m f := by
  unfold th
  cases m with
  | zero => simp
  | succ m => rw [mul_comm, coeff_succ_mul_X, coeff_derivative]; push_cast; ring

lemma th_mul (f g : ℚ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  unfold th; simp only [Derivation.leibniz, smul_eq_mul]; ring

lemma th_add (f g : ℚ⟦X⟧) : th (f + g) = th f + th g := by
  unfold th; rw [map_add]; ring

lemma th_sub (f g : ℚ⟦X⟧) : th (f - g) = th f - th g := by
  unfold th; rw [map_sub]; ring

lemma th_pow (f : ℚ⟦X⟧) (n : ℕ) : th (f ^ (n + 1)) = (n + 1 : ℕ) * f ^ n * th f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, th_mul, ih]; push_cast; ring

lemma th_pow_log (f b : ℚ⟦X⟧) (h : th f = b * f) (n : ℕ) : th (f ^ n) = n * b * f ^ n := by
  cases n with
  | zero => ext m; simp [coeff_th, coeff_one]
  | succ n => rw [th_pow, h]; ring

lemma th_expand (q : ℕ) (hq : q ≠ 0) (f : ℚ⟦X⟧) :
    th (expand q hq f) = q * expand q hq (th f) := by
  ext m
  rw [coeff_th, show (q : ℚ⟦X⟧) = C (q : ℚ) by simp, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq), coeff_th]; push_cast; ring
  · simp

/-- Partial sums of exp(N G). -/
noncomputable def Ex (N : ℕ) (G : ℚ⟦X⟧) (K : ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ range (K + 1), C ((N : ℚ) ^ i / (i.factorial : ℚ)) * G ^ i

lemma th_C_mul (c : ℚ) (f : ℚ⟦X⟧) : th (C c * f) = C c * th f := by
  ext m; rw [coeff_th, coeff_C_mul, coeff_C_mul, coeff_th]; ring

lemma th_Ex (N : ℕ) (G : ℚ⟦X⟧) (K : ℕ) :
    th (Ex N G K) = N * th G * (Ex N G K - C ((N : ℚ) ^ K / (K.factorial : ℚ)) * G ^ K) := by
  induction K with
  | zero => ext m; simp [Ex, coeff_th, coeff_one]
  | succ K ih =>
    have e : Ex N G (K + 1) = Ex N G K
        + C ((N : ℚ) ^ (K + 1) / ((K + 1).factorial : ℚ)) * G ^ (K + 1) := by
      unfold Ex; rw [sum_range_succ]
    have h1 : (N : ℚ⟦X⟧) * C ((N : ℚ) ^ K / (K.factorial : ℚ))
        = C ((N : ℚ) ^ (K + 1) / ((K + 1).factorial : ℚ)) * ((K + 1 : ℕ) : ℚ⟦X⟧) := by
      rw [show (N : ℚ⟦X⟧) = C (N : ℚ) by simp, show ((K + 1 : ℕ) : ℚ⟦X⟧) = C ((K + 1 : ℕ) : ℚ) by simp,
        ← map_mul, ← map_mul]
      congr 1
      have : (K.factorial : ℚ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e, th_add, ih, th_C_mul, th_pow]
    linear_combination (-(G ^ K * th G)) * h1

/-- If the constant term vanishes and x f' = N b f up to degree K with b 0 = 0, then f = 0 up to K. -/
lemma ode_zero (d b : ℚ⟦X⟧) (K : ℕ) (hb : coeff 0 b = 0) (hd : coeff 0 d = 0)
    (h : ∀ m ≤ K, coeff m (th d) = coeff m (b * d)) : ∀ m ≤ K, coeff m d = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact hd
    · have h1 := h m hm
      rw [coeff_th, coeff_mul, sum_eq_zero] at h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd (by exact_mod_cast h2 : m = 0) (by omega)
        · exact h2
      · rintro ⟨i, j⟩ hij
        rw [HasAntidiagonal.mem_antidiagonal] at hij
        simp only at hij ⊢
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [hb, zero_mul]
        · rw [ih j (by omega) (by omega), mul_zero]

lemma coeff_pow_low (G : ℚ⟦X⟧) (hG : coeff 0 G = 0) (K m : ℕ) (hm : m < K) (H : ℚ⟦X⟧) :
    coeff m (H * G ^ K) = 0 := by
  have h1 : X ∣ G := X_dvd_iff.2 (by simpa using hG)
  have h2 : (X : ℚ⟦X⟧) ^ K ∣ H * G ^ K := (pow_dvd_pow_of_dvd h1 K).mul_left H
  exact X_pow_dvd_iff.1 h2 m hm

/-- F^(pL) = F(x^p)^L exp(p L G), up to degree K. -/
lemma pow_expand (F b G : ℚ⟦X⟧) (q L K : ℕ) (hq : q ≠ 0) (hF0 : coeff 0 F = 1) (hb0 : coeff 0 b = 0)
    (hF : th F = b * F) (hG0 : coeff 0 G = 0) (hG : th G = b - expand q hq b) (m : ℕ)
    (hm : m ≤ K) :
    coeff m (F ^ (q * L)) = coeff m (expand q hq F ^ L * Ex (q * L) G K) := by
  have hE : th (expand q hq F ^ L) = ((q * L : ℕ) : ℚ⟦X⟧) * expand q hq b * expand q hq F ^ L := by
    rw [th_pow_log _ (q * expand q hq b) (by rw [th_expand, hF, map_mul]; ring)]
    push_cast; ring
  have c0 : ∀ N' : ℕ, constantCoeff (Ex N' G K) = 1 := by
    intro N'
    unfold Ex
    have hG1 : constantCoeff G = 0 := by simpa using hG0
    rw [map_sum, sum_range_succ', sum_eq_zero]
    · simp
    · intro i _; simp [hG1]
  have hF1 : constantCoeff F = 1 := by simpa using hF0
  have hEF1 : constantCoeff (expand q hq F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_expand]; simp [hF1]
  have key := ode_zero (F ^ (q * L) - expand q hq F ^ L * Ex (q * L) G K)
    (((q * L : ℕ) : ℚ⟦X⟧) * b) K (by
      rw [show (((q * L : ℕ) : ℚ⟦X⟧)) = C ((q * L : ℕ) : ℚ) by simp, coeff_C_mul, hb0, mul_zero])
    (by
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, map_pow, c0, hF1, hEF1]
      simp) (by
      intro j hj
      have e : th (F ^ (q * L) - expand q hq F ^ L * Ex (q * L) G K)
          = ((q * L : ℕ) : ℚ⟦X⟧) * b * (F ^ (q * L) - expand q hq F ^ L * Ex (q * L) G K)
            + (((q * L : ℕ) : ℚ⟦X⟧) * expand q hq F ^ L
              * C (((q * L : ℕ) : ℚ) ^ K / (K.factorial : ℚ)) * th G) * G ^ K := by
        rw [th_sub, th_mul, th_pow_log _ b hF, hE, th_Ex, hG]
        ring
      rw [e, map_add]
      have h2 : coeff j ((((q * L : ℕ) : ℚ⟦X⟧) * expand q hq F ^ L
              * C (((q * L : ℕ) : ℚ) ^ K / (K.factorial : ℚ)) * th G) * G ^ K) = 0 := by
        have hX : X ∣ G := X_dvd_iff.2 (by simpa using hG0)
        have hT : X ∣ th G := by unfold th; exact dvd_mul_right _ _
        have h3 : (X : ℚ⟦X⟧) ^ (K + 1) ∣ (((q * L : ℕ) : ℚ⟦X⟧) * expand q hq F ^ L
              * C (((q * L : ℕ) : ℚ) ^ K / (K.factorial : ℚ)) * th G) * G ^ K := by
          rw [pow_succ']
          exact mul_dvd_mul (hT.mul_left _) (pow_dvd_pow_of_dvd hX K)
        exact X_pow_dvd_iff.1 h3 j (by omega)
      rw [h2, add_zero]) m hm
  rw [map_sub] at key
  linarith

end A270924c2

namespace A270924c2
variable {p : ℕ} [hp : Fact p.Prime]

/-- Coefficients in S. -/
def CS (p : ℕ) [Fact p.Prime] (f : ℚ⟦X⟧) : Prop := ∀ m, coeff m f ∈ S p

lemma CS.mul {f g : ℚ⟦X⟧} (hf : CS p f) (hg : CS p g) : CS p (f * g) := by
  intro m; rw [coeff_mul]; exact sum_mem (fun x _ => mul_mem (hf _) (hg _))

lemma CS.one : CS p (1 : ℚ⟦X⟧) := by
  intro m; rw [coeff_one]; split_ifs
  · exact one_mem _
  · exact zero_mem _

lemma CS.pow {f : ℚ⟦X⟧} (hf : CS p f) (n : ℕ) : CS p (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact CS.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma CS.map (f : ℤ⟦X⟧) : CS p (PowerSeries.map (Int.castRingHom ℚ) f) := by
  intro m; rw [coeff_map]; exact intCast_mem _ _

lemma CS.expand {f : ℚ⟦X⟧} (hf : CS p f) (q : ℕ) (hq : q ≠ 0) : CS p (expand q hq f) := by
  intro m; rw [coeff_expand]; split_ifs
  · exact hf _
  · exact zero_mem _

/-- The coefficients of G = log F - (1/p) log F(x^p), from the logarithmic derivative b. -/
def gam (p : ℕ) (b : ℕ → ℤ) (m : ℕ) : ℚ := ((b m - if p ∣ m then b (m / p) else 0 : ℤ) : ℚ) / ((m : ℤ) : ℚ)

/-- Hypothesis on b: second order congruences. -/
def Cond (p : ℕ) (b : ℕ → ℤ) : Prop :=
  b 0 = 0 ∧ ∀ e j, 1 ≤ j → p ^ e ∣ j → ((p : ℤ) ^ (2 * (e + 1))) ∣ b (p * j) - b j

omit hp in
lemma gam_zero (b : ℕ → ℤ) : gam p b 0 = 0 := by simp [gam]

lemma gam_mul (b : ℕ → ℤ) (hb : Cond p b) (e j : ℕ) (hj : 1 ≤ j) (he : p ^ e ∣ j) :
    Dv p (e + 1) (gam p b (p * j)) := by
  obtain ⟨v, u, hu, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j) (by omega) p hp.out.ne_one
  have hev : e ≤ v := by
    by_contra hcon
    have h1 : p ^ (v + 1) ∣ p ^ v * u := by
      rw [← hv]; exact (pow_dvd_pow p (by omega)).trans he
    rw [pow_succ] at h1
    exact hu (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos v) h1)
  obtain ⟨z, hz⟩ := hb.2 v j hj ⟨u, hv⟩
  refine Dv.mono (s := v + 1) (by omega) ⟨((z : ℤ) : ℚ) / ((u : ℤ) : ℚ), S_div _ _ (by exact_mod_cast hu), ?_⟩
  unfold gam
  rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos, hz, hv]
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h; apply hu; rw [show u = 0 by exact_mod_cast h]; exact dvd_zero _
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  field_simp
  ring

lemma gam_mem (b : ℕ → ℤ) (hb : Cond p b) (m : ℕ) : gam p b m ∈ S p := by
  by_cases h : p ∣ m
  · obtain ⟨j, rfl⟩ := h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Nat.mul_zero, gam_zero]; exact zero_mem _
    · obtain ⟨x, hx, hx2⟩ := gam_mul b hb 0 j hj (by simp)
      rw [hx2]; exact mul_mem (pow_mem (natCast_mem _ p) _) hx
  · exact S_div _ _ (by exact_mod_cast h)

lemma th_gam (b : ℕ → ℤ) :
    th (PowerSeries.mk (gam p b)) = PowerSeries.mk (fun m => (b m : ℚ))
      - expand p hp.out.ne_zero (PowerSeries.mk (fun m => (b m : ℚ))) := by
  ext m
  rw [coeff_th, map_sub, coeff_expand, coeff_mk, coeff_mk, coeff_mk]
  unfold gam
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    rw [mul_div_cancel₀ _ this]

/-- The general theorem: second order congruences of the logarithmic derivative pass to [x^n] F^n. -/
theorem general (hp3 : 3 ≤ p) (FZ : ℤ⟦X⟧) (b : ℕ → ℤ) (hF0 : coeff 0 FZ = 1) (hb : Cond p b)
    (hF : th (PowerSeries.map (Int.castRingHom ℚ) FZ)
      = PowerSeries.mk (fun m => (b m : ℚ)) * PowerSeries.map (Int.castRingHom ℚ) FZ)
    (s n : ℕ) :
    ((p : ℤ) ^ (2 * (s + 1))) ∣ coeff (p * (p ^ s * n)) (FZ ^ (p * (p ^ s * n)))
      - coeff (p ^ s * n) (FZ ^ (p ^ s * n)) := by
  have hq := hp.out.ne_zero
  set L := p ^ s * n with hL
  apply Dv.int
  set F := PowerSeries.map (Int.castRingHom ℚ) FZ with hFdef
  set G := PowerSeries.mk (gam p b) with hG
  have hcast : ∀ N m, ((coeff m (FZ ^ N) : ℤ) : ℚ) = coeff m (F ^ N) := by
    intro N m; rw [hFdef, ← map_pow, coeff_map]; rfl
  have hCF : CS p F := CS.map FZ
  have hCG : CS p G := fun m => by rw [hG, coeff_mk]; exact gam_mem b hb m
  have h1 := pow_expand F (PowerSeries.mk (fun m => (b m : ℚ))) G p L (p * L) hq
    (by rw [hFdef, coeff_map, hF0]; simp) (by rw [coeff_mk, hb.1]; simp) hF
    (by rw [hG, coeff_mk, gam_zero]) (th_gam b) (p * L) le_rfl
  push_cast
  rw [hcast, hcast, h1, ← map_pow]
  have h2 : coeff (p * L) (expand p hq (F ^ L) * Ex (p * L) G (p * L))
      = ∑ i ∈ range (p * L + 1), ((p * L : ℕ) : ℚ) ^ i / (i.factorial : ℚ)
          * coeff (p * L) (expand p hq (F ^ L) * G ^ i) := by
    unfold Ex
    rw [mul_sum, map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← coeff_C_mul]; congr 1; ring
  rw [h2]
  have h0 : ((p * L : ℕ) : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ)
      * coeff (p * L) (expand p hq (F ^ L) * G ^ 0) = coeff L (F ^ L) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
    rw [coeff_expand, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos]
  rw [sum_range_succ', h0, add_sub_cancel_right]
  refine Dv.sum _ _ _ (fun i _ => ?_)
  have hNe : p * L = p ^ (s + 1) * n := by rw [hL]; ring
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- the linear term
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [coeff_mul, mul_sum]
    refine Dv.sum _ _ _ (fun x hx => ?_)
    obtain ⟨u, v⟩ := x
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    simp only at hx ⊢
    rw [coeff_expand]
    split_ifs with hu
    swap
    · rw [zero_mul, mul_zero]; exact Dv.zero _
    obtain ⟨i', rfl⟩ := hu
    have hv : p ∣ v := (Nat.dvd_add_right (dvd_mul_right p i')).1 (hx ▸ dvd_mul_right p L)
    obtain ⟨j, rfl⟩ := hv
    have hij : i' + j = L := by
      apply Nat.eq_of_mul_eq_mul_left hp.out.pos; rw [Nat.mul_add]; exact hx
    rw [Nat.mul_div_cancel_left _ hp.out.pos, hG, coeff_mk]
    have hN : Dv p (s + 1) ((p * L : ℕ) : ℚ) := by
      rw [hNe]; exact ⟨(n : ℚ), natCast_mem _ n, by push_cast; ring⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Nat.mul_zero, gam_zero, mul_zero, mul_zero]; exact Dv.zero _
    by_cases hs : p ^ s ∣ j
    · have := hN.mul ((Dv.of_mem (hCF.pow L i')).mul (gam_mul b hb s j hj hs))
      exact this.mono (by omega)
    · obtain ⟨e, j0, hj0, hje⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j) (by omega) p hp.out.ne_one
      have hes : e < s := by
        by_contra hcon
        exact hs (hje ▸ (pow_dvd_pow p (by omega : s ≤ e)).mul_right _)
      obtain ⟨t, rfl⟩ : ∃ t, s = e + 1 + t := ⟨s - e - 1, by omega⟩
      have hi0 : p ^ e ∣ i' := by
        have h3 : p ^ e ∣ L := by rw [hL]; exact (pow_dvd_pow p (by omega)).mul_right _
        rw [← hij] at h3
        exact (Nat.dvd_add_left (hje ▸ dvd_mul_right _ _)).1 h3
      obtain ⟨i0, hi0⟩ := hi0
      have hi0p : ¬ p ∣ i0 := by
        intro h4
        apply hj0
        have h5 : p ^ e * (i0 + j0) = p ^ e * (p * (p ^ t * n)) := by
          rw [Nat.mul_add, ← hi0, ← hje, hij, hL]; ring
        have h6 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos e) h5
        exact (Nat.dvd_add_right h4).1 (h6 ▸ dvd_mul_right _ _)
      have hw : Dv p (t + 1) (coeff i' (F ^ L)) := by
        have h7 := congrArg (coeff i') (th_pow_log F _ hF L)
        rw [coeff_th, mul_assoc, show (L : ℚ⟦X⟧) = C (L : ℚ) by simp, coeff_C_mul] at h7
        have h8 : CS p (PowerSeries.mk (fun m => (b m : ℚ)) * F ^ L) :=
          CS.mul (fun m => by rw [coeff_mk]; exact intCast_mem _ _) (hCF.pow L)
        have hi0q : (i0 : ℚ) ≠ 0 := by
          intro h; apply hi0p; rw [show i0 = 0 by exact_mod_cast h]; exact dvd_zero _
        have hpe : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
        refine ⟨((n : ℤ) : ℚ) / ((i0 : ℤ) : ℚ)
          * coeff i' (PowerSeries.mk (fun m => (b m : ℚ)) * F ^ L),
          mul_mem (S_div _ _ (by exact_mod_cast hi0p)) (h8 i'), ?_⟩
        generalize coeff i' (PowerSeries.mk (fun m => (b m : ℚ)) * F ^ L) = y at *
        generalize coeff i' (F ^ L) = w at *
        rw [hi0, hL] at h7
        push_cast at h7 ⊢
        have h9 : (i0 : ℚ) * w = (p : ℚ) ^ (t + 1) * n * y := by
          apply mul_left_cancel₀ hpe
          linear_combination h7
        field_simp
        linear_combination h9
      have := hN.mul (hw.mul (gam_mul b hb e j hj (hje ▸ dvd_mul_right _ _)))
      exact this.mono (by omega)
  · have h3 := fact_bound (p := p) hp3 (s + 1) n (i + 1) (by omega) (by omega)
    rw [← hNe] at h3
    exact (h3.mul (Dv.of_mem (((hCF.pow L).expand p hq).mul (hCG.pow (i + 1)) (p * L)))).mono
      (by omega)

end A270924c2

namespace OMA.S_oeis_a270924_c2
open PowerSeries BigOperators

/-- From ℕ[[X]] to ℚ[[X]]. -/
noncomputable def ca : ℕ⟦X⟧ →+* ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ)

lemma coeff_ca (f : ℕ⟦X⟧) (m : ℕ) : coeff m (ca f) = ((coeff m f : ℕ) : ℚ) := by
  unfold ca; rw [coeff_map]; rfl

lemma inv_mul (k : ℕ) (hk : 1 ≤ k) : ca (invOneSubPow k) * (1 - X ^ k) = 1 := by
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_ca, coeff_ca, coeff_one]
  unfold invOneSubPow
  rw [coeff_mk, coeff_mk]
  by_cases h : k ≤ m
  · rw [if_pos h, if_neg (by omega : m ≠ 0)]
    have : k ∣ m - k ↔ k ∣ m := by
      constructor
      · intro h'; have := dvd_add h' (dvd_refl k); rwa [Nat.sub_add_cancel h] at this
      · intro h'; exact Nat.dvd_sub h' (dvd_refl k)
    simp only [this]; ring
  · rw [if_neg h]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg (fun hd => h (Nat.le_of_dvd (by omega) hd)), if_neg h0]; simp

lemma th_X_pow (k : ℕ) : A270924c2.th ((X : ℚ⟦X⟧) ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  cases k with
  | zero => ext m; simp [A270924c2.coeff_th, coeff_one]
  | succ k =>
    rw [A270924c2.th_pow]
    have : A270924c2.th (X : ℚ⟦X⟧) = X := by unfold A270924c2.th; simp
    rw [this]; ring

lemma th_one : A270924c2.th (1 : ℚ⟦X⟧) = 0 := by ext m; simp [A270924c2.coeff_th, coeff_one]

/-- Logarithmic derivative of the k-th factor. -/
noncomputable def be (k : ℕ) : ℚ⟦X⟧ := 2 * (k : ℚ⟦X⟧) ^ 2 * (X ^ k * ca (invOneSubPow (2 * k)))

lemma th_factor (k : ℕ) (hk : 1 ≤ k) :
    A270924c2.th (ca (prodFactor k)) = be k * ca (prodFactor k) := by
  have hI := inv_mul k hk
  have hJ := inv_mul (2 * k) (by omega)
  set I := ca (invOneSubPow k)
  set J := ca (invOneSubPow (2 * k))
  have hJI : J * (1 + X ^ k) = I := by
    have e : (X : ℚ⟦X⟧) ^ (2 * k) = X ^ k * X ^ k := by rw [two_mul, pow_add]
    rw [e] at hJ
    linear_combination I * hJ - J * (1 + X ^ k) * hI
  have hP : ca (prodFactor k) = ((1 + X ^ k) * I) ^ k := by
    unfold prodFactor; rw [map_pow, map_mul, map_add, map_one]
    congr 3
    unfold ca; rw [map_pow, PowerSeries.map_X]
  have tI : A270924c2.th I = (k : ℚ⟦X⟧) * X ^ k * I ^ 2 := by
    have h1 := congrArg A270924c2.th hI
    rw [A270924c2.th_mul, A270924c2.th_sub, th_one, th_X_pow] at h1
    linear_combination I * h1 - A270924c2.th I * hI
  have tP : A270924c2.th ((1 + X ^ k) * I)
      = (2 * (k : ℚ⟦X⟧) * (X ^ k * J)) * ((1 + X ^ k) * I) := by
    rw [A270924c2.th_mul, A270924c2.th_add, th_one, th_X_pow, tI]
    linear_combination (-(k : ℚ⟦X⟧) * X ^ k * I) * hI - 2 * (k : ℚ⟦X⟧) * X ^ k * I * hJI
  rw [hP, A270924c2.th_pow_log _ _ tP]
  unfold be; ring

lemma th_trunc (N : ℕ) : A270924c2.th (ca (prodTrunc N))
    = (∑ k ∈ Finset.Icc 1 N, be k) * ca (prodTrunc N) := by
  unfold prodTrunc
  rw [map_prod]
  induction N with
  | zero => simp [th_one]
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      A270924c2.th_mul, ih, th_factor _ (by omega)]
    ring

/-- The integers b(m) = 2 ∑ k^2 over divisors k of m with m/k odd. -/
def bb (m : ℕ) : ℤ := 2 * ∑ k ∈ m.divisors.filter (fun k => ¬ 2 ∣ m / k), (k : ℤ) ^ 2

lemma coeff_be (k m : ℕ) (hk : 1 ≤ k) :
    coeff m (be k) = if k ∣ m ∧ ¬ 2 ∣ m / k then 2 * (k : ℚ) ^ 2 else 0 := by
  have e : be k = C (2 * (k : ℚ) ^ 2) * (ca (invOneSubPow (2 * k)) * X ^ k) := by
    unfold be
    rw [map_mul, map_pow, show C (k : ℚ) = (k : ℚ⟦X⟧) by simp, show C (2 : ℚ) = (2 : ℚ⟦X⟧) from map_ofNat _ 2]
    ring
  rw [e, coeff_C_mul, coeff_mul_X_pow', coeff_ca]
  unfold invOneSubPow
  rw [coeff_mk]
  by_cases h : k ∣ m ∧ ¬ 2 ∣ m / k
  · rw [if_pos h]
    obtain ⟨⟨c, rfl⟩, h2⟩ := h
    rw [Nat.mul_div_cancel_left _ (by omega)] at h2
    have hc : 1 ≤ c := by omega
    obtain ⟨d, hd⟩ : ∃ d, c = 2 * d + 1 := ⟨c / 2, by omega⟩
    rw [if_pos (Nat.le_mul_of_pos_right _ hc), if_pos ⟨d, by rw [hd, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]; ring⟩]
    simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h
      obtain ⟨d, hd⟩ := h2
      have hm : m = k * (2 * d + 1) := by
        have : m = 2 * k * d + k := by omega
        rw [this]; ring
      rw [hm]
      refine ⟨dvd_mul_right _ _, ?_⟩
      rw [Nat.mul_div_cancel_left _ (by omega)]; omega
    · simp
    · simp

lemma coeff_sum_be (N m : ℕ) (hm : m ≤ N) :
    coeff m (∑ k ∈ Finset.Icc 1 N, be k) = (bb m : ℚ) := by
  rw [map_sum, Finset.sum_congr rfl (fun k hk => coeff_be k m (Finset.mem_Icc.1 hk).1),
    ← Finset.sum_filter]
  unfold bb
  push_cast
  rw [Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hm0, (Nat.le_of_dvd hm0 h1).trans hm⟩, h1, h2⟩

lemma bb_cond (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) : A270924c2.Cond p bb := by
  refine ⟨by simp [bb], fun e j hj he => ?_⟩
  have hodd : ¬ 2 ∣ p := by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 h; omega
  have hsub : j.divisors.filter (fun k => ¬ 2 ∣ j / k)
      ⊆ (p * j).divisors.filter (fun k => ¬ 2 ∣ p * j / k) := by
    intro k hk
    simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
    obtain ⟨⟨h1, _⟩, h2⟩ := hk
    refine ⟨⟨h1.mul_left p, Nat.mul_ne_zero hp.out.ne_zero (by omega)⟩, ?_⟩
    rw [Nat.mul_div_assoc _ h1]
    intro h; exact (Nat.prime_two.dvd_mul.1 h).elim hodd h2
  unfold bb
  rw [← mul_sub, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Dvd.dvd.mul_left (Finset.dvd_sum (fun k hk => ?_)) 2
  simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors, not_and, not_not] at hk
  obtain ⟨⟨⟨⟨c, hc⟩, _⟩, h2⟩, h3⟩ := hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.zero_mul] at hc
      exact absurd hc (Nat.mul_ne_zero hp.out.ne_zero (by omega))
    · exact h
  rw [hc, Nat.mul_div_cancel_left _ hk0] at h2
  have hpc : ¬ p ∣ c := by
    rintro ⟨d, rfl⟩
    have hj2 : j = k * d := by
      apply Nat.eq_of_mul_eq_mul_left hp.out.pos; rw [hc]; ring
    have h4 := h3 ⟨⟨d, hj2⟩, by omega⟩
    rw [hj2, Nat.mul_div_cancel_left _ hk0] at h4
    exact h2 (h4.mul_left p)
  have h5 : p ^ (e + 1) ∣ k * c := by
    rw [← hc, pow_succ']; exact Nat.mul_dvd_mul_left p he
  have h6 : p ^ (e + 1) ∣ k :=
    (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpc)).dvd_of_dvd_mul_right h5
  rw [mul_comm 2 (e + 1), pow_mul]
  exact pow_dvd_pow_of_dvd (by exact_mod_cast h6) 2

lemma factor_one (k : ℕ) (hk : 1 ≤ k) : ∃ g : ℕ⟦X⟧, prodFactor k = 1 + X ^ k * g := by
  have h1 : ∃ g : ℕ⟦X⟧, invOneSubPow k = 1 + X ^ k * g := by
    refine ⟨invOneSubPow k, ?_⟩
    ext m
    rw [map_add, mul_comm, coeff_mul_X_pow', coeff_one]
    unfold invOneSubPow
    rw [coeff_mk, coeff_mk]
    by_cases h : k ≤ m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [if_pos h, if_neg (by omega : k + d ≠ 0), Nat.add_sub_cancel_left, zero_add]
      simp only [Nat.dvd_add_right (dvd_refl k)]
    · rw [if_neg h]
      by_cases h0 : m = 0
      · subst h0; simp
      · rw [if_neg (fun hd => h (Nat.le_of_dvd (by omega) hd)), if_neg h0, zero_add]
  obtain ⟨g, hg⟩ := h1
  have h2 : ∀ n : ℕ, ∃ q : ℕ⟦X⟧, ((1 + X ^ k) * invOneSubPow k) ^ n = 1 + X ^ k * q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      rw [pow_succ, hq, hg]
      exact ⟨g + 1 + X ^ k * g + q * ((1 + X ^ k) * (1 + X ^ k * g)), by ring⟩
  exact h2 k

lemma trunc_stable (N m : ℕ) (h : m ≤ N) : coeff m (prodTrunc N) = coeff m (prodTrunc m) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    obtain ⟨g, hg⟩ := factor_one (N + 1) (by omega)
    have : prodTrunc (N + 1) = prodTrunc N + (prodTrunc N * g) * X ^ (N + 1) := by
      conv_lhs => unfold prodTrunc
      rw [Finset.prod_Icc_succ_top (by omega), hg]
      unfold prodTrunc; ring
    rw [this, map_add, coeff_mul_X_pow', if_neg (by omega), add_zero, ih]

lemma th_series : A270924c2.th (ca prodSeries)
    = PowerSeries.mk (fun m => (bb m : ℚ)) * ca prodSeries := by
  have hs : ∀ N m, m ≤ N → coeff m (ca prodSeries) = coeff m (ca (prodTrunc N)) := by
    intro N m hm
    rw [coeff_ca, coeff_ca, trunc_stable N m hm]; unfold prodSeries; rw [coeff_mk]
  ext m
  rw [A270924c2.coeff_th, hs m m le_rfl, ← A270924c2.coeff_th, th_trunc, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  obtain ⟨u, v⟩ := x
  have hx' : u + v = m := by simpa using hx
  simp only
  rw [coeff_sum_be m u (by omega), coeff_mk, hs m v (by omega)]

end OMA.S_oeis_a270924_c2

open OMA.S_oeis_a270924_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270924_c2.main := by
  intro p n k hp hp3 _ hk
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.map (Nat.castRingHom ℤ) prodSeries)
      = ca prodSeries := by
    ext m; rw [coeff_ca, coeff_map, coeff_map]; simp
  have h := A270924c2.general (p := p) hp3 (PowerSeries.map (Nat.castRingHom ℤ) prodSeries) bb
    (by rw [coeff_map]; unfold prodSeries; rw [coeff_mk]; simp [prodTrunc])
    (bb_cond p hp3) (by rw [hmap]; exact th_series) s n
  have hc : ∀ N, coeff N ((PowerSeries.map (Nat.castRingHom ℤ) prodSeries) ^ N) = (a270924 N : ℤ) := by
    intro N; rw [← map_pow, coeff_map]; rfl
  rw [hc, hc] at h
  rw [Nat.add_sub_cancel, show n * p ^ (s + 1) = p * (p ^ s * n) by ring, mul_comm n (p ^ s)]
  exact (Int.modEq_iff_dvd.2 h).symm
