import OMAStatements.S_arxiv_2407_15222_c2

/-!
Conjecture 1.3 of S. Das, arXiv:2407.15222, fails for general congruence subgroups.

Take `n = 2`, `r = 1` and `F = (θ₁ θ₂ θ₃)⁸`, a product of three even theta constants of genus two, of
weight 12. `Sp₄(ℤ)` permutes the eighth powers of the theta constants through its action on quadratic
forms over `𝔽₂⁴`, so `F` is modular for the stabiliser of the three forms, which contains `Γ(8)`.
A theta constant vanishes at a one-dimensional boundary component `u ∈ 𝔽₂⁴` exactly when its form takes the
value 1 there. The Fourier-Jacobi coefficients only see the components `u` orthogonal to a fixed
vector, and at each of these one of the three forms is 1, so every Fourier-Jacobi coefficient is
cuspidal. All three forms vanish at another component, where a Fourier coefficient of `F` at a singular
index is nonzero, so `F` is not a cusp form.

This refutes the conjecture as stated, for a general congruence subgroup and the expansion at infinity
only. It says nothing about `Γ₀ⁿ(N)`, where the paper proves a case, or about assuming that the
Fourier-Jacobi coefficients are cuspidal in the expansions at all cusps.
-/

section PartA

open Complex Real

namespace TH

noncomputable def ex (a1 a2 b1 b2 : ℤ) (t1 z t2 : ℂ) (n : ℤ × ℤ) : ℂ :=
  cexp (π * I * ((n.1 + a1/2)^2 * t1 + 2 * (n.1 + a1/2) * (n.2 + a2/2) * z + (n.2 + a2/2)^2 * t2
    + b1 * n.1 + b2 * n.2))

noncomputable def th (a1 a2 b1 b2 : ℤ) (t1 z t2 : ℂ) : ℂ := ∑' n, ex a1 a2 b1 b2 t1 z t2 n

def Dom (t1 z t2 : ℂ) : Prop := 0 < t1.im ∧ z.im ^ 2 < t1.im * t2.im

lemma dom_bound {t1 z t2 : ℂ} (h : Dom t1 z t2) : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ,
    c * (x^2 + y^2) ≤ x^2 * t1.im + 2 * x * y * z.im + y^2 * t2.im := by
  obtain ⟨h1, h2⟩ := h
  have h3 : 0 < t2.im := by
    by_contra h; push Not at h; nlinarith [sq_nonneg z.im]
  set A := t1.im; set B := t2.im; set Y := z.im
  have hs : 0 < A + B := by positivity
  set c := (A * B - Y^2) / (A + B) with hc
  have hc0 : 0 < c := div_pos (by linarith) hs
  have e : c * (A + B) = A * B - Y^2 := by rw [hc]; field_simp
  have hA : 0 < A - c := by
    have : c * (A+B) < A * (A+B) := by nlinarith [sq_nonneg Y]
    linarith [lt_of_mul_lt_mul_right this hs.le]
  refine ⟨c, hc0, fun x y => ?_⟩
  have : 0 ≤ (A - c) * (x^2 * A + 2 * x * y * Y + y^2 * B - c * (x^2 + y^2)) := by
    have : (A - c) * (x^2 * A + 2 * x * y * Y + y^2 * B - c * (x^2 + y^2))
      = ((A-c) * x + Y * y)^2 + c^2 * y^2 := by linear_combination (-y^2) * e
    rw [this]; positivity
  linarith [nonneg_of_mul_nonneg_right this hA]

lemma sum1 {c : ℝ} (hc : 0 < c) (a : ℤ) :
    Summable fun n : ℤ => Real.exp (-π * c * ((n:ℝ) + a/2)^2) := by
  have := ((summable_jacobiTheta₂_term_iff (I * c * a / 2) (I * c)).2 (by simp [hc])).norm
  refine (this.mul_left (Real.exp (-π * c * a^2/4))).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  have e1 : (I * c * a / 2 : ℂ).im = c * a / 2 := by
    have : (I * c * a / 2 : ℂ) = ((c * a / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; simp
  rw [e1]; simp; ring

lemma sum2 {c : ℝ} (hc : 0 < c) (a b : ℤ) :
    Summable fun n : ℤ × ℤ => Real.exp (-π * c * (((n.1:ℝ) + a/2)^2 + ((n.2:ℝ) + b/2)^2)) := by
  refine ((sum1 hc a).mul_of_nonneg (sum1 hc b) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).congr fun n => ?_
  rw [← Real.exp_add]; congr 1; ring

lemma norm_ex (a1 a2 b1 b2 : ℤ) (t1 z t2 : ℂ) (n : ℤ × ℤ) : ‖ex a1 a2 b1 b2 t1 z t2 n‖ =
    Real.exp (-π * (((n.1:ℝ) + a1/2)^2 * t1.im + 2 * ((n.1:ℝ) + a1/2) * ((n.2:ℝ) + a2/2) * z.im
      + ((n.2:ℝ) + a2/2)^2 * t2.im)) := by
  rw [ex, Complex.norm_exp]; congr 1
  have : (π * I * ((n.1 + a1/2)^2 * t1 + 2 * (n.1 + a1/2) * (n.2 + a2/2) * z + (n.2 + a2/2)^2 * t2
    + b1 * n.1 + b2 * n.2) : ℂ) = (π:ℝ) * (I * ((((n.1:ℝ) + a1/2)^2 : ℝ) * t1
      + ((2 * ((n.1:ℝ) + a1/2) * ((n.2:ℝ) + a2/2) : ℝ) : ℂ) * z + ((((n.2:ℝ) + a2/2)^2 : ℝ) : ℂ) * t2
    + ((b1 * n.1 + b2 * n.2 : ℝ) : ℂ))) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im]
  ring

lemma summable_ex {t1 z t2 : ℂ} (h : Dom t1 z t2) (a1 a2 b1 b2 : ℤ) :
    Summable (ex a1 a2 b1 b2 t1 z t2) := by
  obtain ⟨c, hc, H⟩ := dom_bound h
  refine Summable.of_norm_bounded (sum2 hc a1 a2) fun n => ?_
  rw [norm_ex]
  apply Real.exp_le_exp.2
  have := H ((n.1:ℝ) + a1/2) ((n.2:ℝ) + a2/2)
  nlinarith [Real.pi_pos]

lemma exp_even (m : ℤ) : cexp (π * I * (2 * m)) = 1 := by
  rw [show (π * I * (2 * m) : ℂ) = m * (2 * π * I) by ring]; exact Complex.exp_int_mul_two_pi_mul_I m

lemma th_T (a1 a2 b1 b2 s1 s s2 : ℤ) (t1 z t2 : ℂ) :
    (th a1 a2 b1 b2 (t1 + s1) (z + s) (t2 + s2))^8 =
    (th a1 a2 (b1 + s1*(1+a1) + s*a2) (b2 + s2*(1+a2) + s*a1) t1 z t2)^8 := by
  have key : th a1 a2 b1 b2 (t1 + s1) (z + s) (t2 + s2) =
      cexp (π * I * (a1^2*s1/4 + a1*a2*s/2 + a2^2*s2/4)) *
      th a1 a2 (b1 + s1*(1+a1) + s*a2) (b2 + s2*(1+a2) + s*a1) t1 z t2 := by
    rw [th, th, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    obtain ⟨u, hu⟩ := Int.even_mul_pred_self n.1
    obtain ⟨v, hv⟩ := Int.even_mul_pred_self n.2
    have hu' : (n.1 * (n.1 - 1) : ℂ) = u + u := by exact_mod_cast hu
    have hv' : (n.2 * (n.2 - 1) : ℂ) = v + v := by exact_mod_cast hv
    rw [ex, ex, ← Complex.exp_add, ← mul_one (cexp (_ + _)),
      ← exp_even (u * s1 + v * s2 + n.1 * n.2 * s), ← Complex.exp_add]
    congr 1; push_cast
    linear_combination (π * I * s1) * hu' + (π * I * s2) * hv'
  rw [key, mul_pow, ← Complex.exp_nat_mul]
  have := exp_even (a1^2*s1 + 2*a1*a2*s + a2^2*s2)
  rw [show ((8:ℕ) * (π * I * (a1^2*s1/4 + a1*a2*s/2 + a2^2*s2/4)) : ℂ)
    = π * I * (2 * ((a1^2*s1 + 2*a1*a2*s + a2^2*s2 : ℤ) : ℂ)) by push_cast; ring, this, one_mul]

def uEquiv (p q r s e : ℤ) (h : p * s - q * r = e) (he : e * e = 1) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (p * n.1 + r * n.2, q * n.1 + s * n.2)
  invFun n := (e * (s * n.1 - r * n.2), e * (-q * n.1 + p * n.2))
  left_inv n := by
    ext <;> simp only
    · linear_combination n.1 * e * h + n.1 * he
    · linear_combination n.2 * e * h + n.2 * he
  right_inv n := by
    ext <;> simp only
    · linear_combination n.1 * e * h + n.1 * he
    · linear_combination n.2 * e * h + n.2 * he

lemma th_U (p q r s e : ℤ) (h : p * s - q * r = e) (he : e * e = 1) (a1 a2 b1 b2 : ℤ) (t1 z t2 : ℂ) :
    th a1 a2 b1 b2 (p^2*t1 + 2*p*q*z + q^2*t2) (p*r*t1 + (p*s+q*r)*z + q*s*t2)
      (r^2*t1 + 2*r*s*z + s^2*t2) =
    th (p*a1 + r*a2) (q*a1 + s*a2) (e*(s*b1 - q*b2)) (e*(-r*b1 + p*b2)) t1 z t2 := by
  rw [th, th, ← (uEquiv p q r s e h he).tsum_eq
    (ex (p*a1 + r*a2) (q*a1 + s*a2) (e*(s*b1 - q*b2)) (e*(-r*b1 + p*b2)) t1 z t2)]
  refine tsum_congr fun n => ?_
  have h' : (p * s - q * r : ℂ) = e := by exact_mod_cast h
  have he' : (e * e : ℂ) = 1 := by exact_mod_cast he
  rw [ex, ex]; congr 1
  simp only [uEquiv, Equiv.coe_fn_mk]; push_cast
  linear_combination (-(π * I * (b1 * n.1 + b2 * n.2))) * (e * h' + he')

lemma sqrt8 (x : ℂ) : (x ^ (1/2 : ℂ))^8 = x^4 := by
  have : (x ^ (1/2 : ℂ))^2 = x := by
    have := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
    simpa using this
  calc _ = ((x ^ (1/2 : ℂ))^2)^4 := by ring
    _ = _ := by rw [this]

lemma th_J {t1 z t2 : ℂ} (h : Dom t1 z t2) (h' : Dom (-1/t1) (z/t1) (t2 - z^2/t1))
    (a1 a2 b1 b2 : ℤ) :
    (th a1 a2 b1 b2 (-1/t1) (z/t1) (t2 - z^2/t1))^8 = t1^4 * (th b1 a2 (-a1) b2 t1 z t2)^8 := by
  have ht : t1 ≠ 0 := by rintro rfl; simp [Dom] at h
  have hI : (-I * t1) ^ (1/2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [ht]
  have key : th a1 a2 b1 b2 (-1/t1) (z/t1) (t2 - z^2/t1) =
      ((-I * t1) ^ (1/2 : ℂ) * cexp (-(π * I * (a1 * b1 / 2)))) * th b1 a2 (-a1) b2 t1 z t2 := by
    rw [th, th, ← tsum_mul_left, ← (Equiv.prodComm ℤ ℤ).tsum_eq,
      ← (Equiv.prodComm ℤ ℤ).tsum_eq (fun n => _ * ex b1 a2 (-a1) b2 t1 z t2 n)]
    rw [Summable.tsum_prod, Summable.tsum_prod]
    rotate_left
    · exact (Equiv.prodComm ℤ ℤ).summable_iff.2 ((summable_ex h _ _ _ _).mul_left _)
    · exact (Equiv.prodComm ℤ ℤ).summable_iff.2 (summable_ex h' _ _ _ _)
    refine tsum_congr fun m => ?_
    set w : ℂ := m + a2/2 with hw
    have fe := jacobiTheta₂_functional_equation (-(a1/2 - w * z) + b1 * t1 / 2) t1
    have e1 : ∀ n : ℤ, ex a1 a2 b1 b2 (-1/t1) (z/t1) (t2 - z^2/t1) (Equiv.prodComm ℤ ℤ (m, n)) =
        cexp (π * I * (w^2 * t2 + b2 * m - (a1/2 - w*z)^2 / t1)) *
        jacobiTheta₂_term n ((-(a1/2 - w * z) + b1 * t1 / 2)/t1) (-1/t1) := by
      intro n
      rw [ex, jacobiTheta₂_term, ← Complex.exp_add]; congr 1
      simp only [Equiv.prodComm_apply, Prod.swap, ← hw]
      field_simp; ring
    have e2 : ∀ n : ℤ, ((-I * t1) ^ (1/2 : ℂ) * cexp (-(π * I * (a1 * b1 / 2)))) *
        ex b1 a2 (-a1) b2 t1 z t2 (Equiv.prodComm ℤ ℤ (m, n)) =
        ((-I * t1) ^ (1/2 : ℂ) * cexp (π * I * (w^2 * t2 + b2 * m - (a1/2 - w*z) * b1 + b1^2*t1/4))) *
        jacobiTheta₂_term n (-(a1/2 - w * z) + b1 * t1 / 2) t1 := by
      intro n
      rw [ex, jacobiTheta₂_term, mul_assoc, ← Complex.exp_add, mul_assoc (_ ^ _), ← Complex.exp_add]; congr 2
      simp only [Equiv.prodComm_apply, Prod.swap, ← hw]
      push_cast; ring
    simp_rw [e1, e2, tsum_mul_left]
    change _ * jacobiTheta₂ _ _ = _ * jacobiTheta₂ _ _
    rw [fe]
    have : cexp (π * I * (w^2 * t2 + b2 * m - (a1/2 - w*z)^2 / t1)) =
      cexp (π * I * (w^2 * t2 + b2 * m - (a1/2 - w*z) * b1 + b1^2*t1/4)) *
      cexp (-π * I * (-(a1/2 - w * z) + b1 * t1 / 2)^2 / t1) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    rw [this]; field_simp
  rw [key, mul_pow, mul_pow, sqrt8, ← Complex.exp_nat_mul]
  have := exp_even (-(a1*b1))
  have e : ((8:ℕ) * (-(π * I * (a1 * b1 / 2))) : ℂ) = π * I * (2 * ((-(a1*b1) : ℤ) : ℂ)) + π * I * (2 * ((-(a1*b1) : ℤ) : ℂ)) := by
    push_cast; ring
  rw [e, Complex.exp_add, this]
  have : (-I * t1)^4 = t1^4 := by rw [mul_pow, neg_pow, Complex.I_pow_four]; norm_num
  rw [this]; ring

lemma th_congr (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ) (h1 : a1 ≡ a1' [ZMOD 2]) (h2 : a2 ≡ a2' [ZMOD 2])
    (h3 : b1 ≡ b1' [ZMOD 2]) (h4 : b2 ≡ b2' [ZMOD 2]) (t1 z t2 : ℂ) :
    (th a1 a2 b1 b2 t1 z t2)^8 = (th a1' a2' b1' b2' t1 z t2)^8 := by
  obtain ⟨u1, hu1⟩ := h1.dvd
  obtain ⟨u2, hu2⟩ := h2.dvd
  obtain ⟨v1, hv1⟩ := h3.dvd
  obtain ⟨v2, hv2⟩ := h4.dvd
  have e1 : a1' = a1 + 2 * u1 := by linarith
  have e2 : a2' = a2 + 2 * u2 := by linarith
  have e3 : b1' = b1 + 2 * v1 := by linarith
  have e4 : b2' = b2 + 2 * v2 := by linarith
  subst e1 e2 e3 e4
  have key : th a1 a2 b1 b2 t1 z t2 = cexp (π * I * (b1 * u1 + b2 * u2)) *
      th (a1 + 2*u1) (a2 + 2*u2) (b1 + 2*v1) (b2 + 2*v2) t1 z t2 := by
    rw [th, th, ← tsum_mul_left, ← ((Equiv.addRight u1).prodCongr (Equiv.addRight u2)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [ex, ex, ← Complex.exp_add, ← mul_one (cexp (_ * _)),
      ← exp_even (v1 * n.1 + v2 * n.2), ← Complex.exp_add]
    congr 1
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]; push_cast; ring
  rw [key, mul_pow, ← Complex.exp_nat_mul,
    show ((8:ℕ) * (π * I * (b1 * u1 + b2 * u2)) : ℂ) = π * I * (2 * ((4 * (b1*u1 + b2*u2) : ℤ) : ℂ)) by
      push_cast; ring, exp_even, one_mul]

end TH

end PartA

section PartB

open Matrix TH OMA.S_arxiv_2407_15222_c2

namespace TH

abbrev G := Genus 1 1
abbrev p1 : G := Sum.inl 0
abbrev p2 : G := Sum.inr 0

section mk
variable {R : Type*}

def mk2 (a b c d : R) : Matrix G G R :=
  fun i j => Sum.elim (fun _ => Sum.elim (fun _ => a) (fun _ => b) j) (fun _ => Sum.elim (fun _ => c) (fun _ => d) j) i

@[simp] lemma mk2_11 (a b c d : R) : mk2 a b c d p1 p1 = a := rfl
@[simp] lemma mk2_12 (a b c d : R) : mk2 a b c d p1 p2 = b := rfl
@[simp] lemma mk2_21 (a b c d : R) : mk2 a b c d p2 p1 = c := rfl
@[simp] lemma mk2_22 (a b c d : R) : mk2 a b c d p2 p2 = d := rfl

lemma forall_G {p : G → Prop} : (∀ i, p i) ↔ p p1 ∧ p p2 := by
  constructor
  · intro h; exact ⟨h _, h _⟩
  · rintro ⟨h1, h2⟩ (i | i)
    · rw [Subsingleton.elim i 0]; exact h1
    · rw [Subsingleton.elim i 0]; exact h2

lemma ext2 {M N : Matrix G G R} : M = N ↔
    (M p1 p1 = N p1 p1 ∧ M p1 p2 = N p1 p2) ∧ (M p2 p1 = N p2 p1 ∧ M p2 p2 = N p2 p2) := by
  rw [← Matrix.ext_iff, forall_G, forall_G, forall_G]

lemma eta2 (M : Matrix G G R) : M = mk2 (M p1 p1) (M p1 p2) (M p2 p1) (M p2 p2) := by
  rw [ext2]; simp

lemma mk2_inj {a b c d a' b' c' d' : R} : mk2 a b c d = mk2 a' b' c' d' ↔ (a = a' ∧ b = b') ∧ (c = c' ∧ d = d') := by
  rw [ext2]; simp

lemma sum_G [AddCommMonoid R] (f : G → R) : ∑ i, f i = f p1 + f p2 := by
  simp [Fintype.sum_sum_type]

lemma mk2_mul [NonUnitalNonAssocSemiring R] (a b c d a' b' c' d' : R) :
    mk2 a b c d * mk2 a' b' c' d' = mk2 (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  rw [ext2]; simp [Matrix.mul_apply, sum_G]

lemma mk2_add [Add R] (a b c d a' b' c' d' : R) :
    mk2 a b c d + mk2 a' b' c' d' = mk2 (a+a') (b+b') (c+c') (d+d') := by
  rw [ext2]; simp

lemma mk2_sub [Sub R] (a b c d a' b' c' d' : R) :
    mk2 a b c d - mk2 a' b' c' d' = mk2 (a-a') (b-b') (c-c') (d-d') := by
  rw [ext2]; simp

lemma mk2_one [Zero R] [One R] : (1 : Matrix G G R) = mk2 1 0 0 1 := by
  rw [ext2]; simp

lemma mk2_zero [Zero R] : (0 : Matrix G G R) = mk2 0 0 0 0 := by
  rw [ext2]; simp

lemma mk2_T (a b c d : R) : (mk2 a b c d)ᵀ = mk2 a c b d := by
  rw [ext2]; simp

lemma mk2_map {S : Type*} (f : R → S) (a b c d : R) : (mk2 a b c d).map f = mk2 (f a) (f b) (f c) (f d) := by
  rw [ext2]; simp

lemma det2 [CommRing R] (M : Matrix G G R) : M.det = M p1 p1 * M p2 p2 - M p1 p2 * M p2 p1 := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2), Matrix.det_fin_two]; rfl

lemma trace2 [AddCommMonoid R] (M : Matrix G G R) : M.trace = M p1 p1 + M p2 p2 := by
  simp [Matrix.trace, sum_G]

lemma quad2 [CommRing R] (M : Matrix G G R) (x : G → R) : x ⬝ᵥ (M *ᵥ x) =
    (x p1)^2 * M p1 p1 + x p1 * x p2 * (M p1 p2 + M p2 p1) + (x p2)^2 * M p2 p2 := by
  simp [dotProduct, mulVec, sum_G]; ring

lemma ne2 [Zero R] {x : G → R} : x ≠ 0 ↔ x p1 ≠ 0 ∨ x p2 ≠ 0 := by
  rw [Ne, funext_iff, forall_G]; simp only [Pi.zero_apply]; tauto

lemma pd2 [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] (M : Matrix G G R) :
    M.PosDef ↔ M p2 p1 = M p1 p2 ∧ ∀ x y : R, x ≠ 0 ∨ y ≠ 0 →
      0 < x^2 * M p1 p1 + x * y * (M p1 p2 + M p2 p1) + y^2 * M p2 p2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, ext2]; simp; tauto
  · constructor
    · intro h x y hxy
      have := h (x := Sum.elim (fun _ => x) (fun _ => y)) (ne2.2 (by simpa using hxy))
      rw [star_trivial, quad2] at this; simpa using this
    · intro h x hx
      rw [star_trivial, quad2]; exact h _ _ (ne2.1 hx)

lemma psd2 [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] (M : Matrix G G R) :
    M.PosSemidef ↔ M p2 p1 = M p1 p2 ∧ ∀ x y : R,
      0 ≤ x^2 * M p1 p1 + x * y * (M p1 p2 + M p2 p1) + y^2 * M p2 p2 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, ext2]; simp; tauto
  · constructor
    · intro h x y
      have := h (Sum.elim (fun _ => x) (fun _ => y))
      rw [star_trivial, quad2] at this; simpa using this
    · intro h x
      rw [star_trivial, quad2]; exact h _ _

end mk

lemma S_iff (Z : Square G ℂ) : Z ∈ siegelSet ↔ ∃ t1 z t2, Dom t1 z t2 ∧ Z = mk2 t1 z z t2 := by
  have e : Z ∈ siegelSet ↔ Z p2 p1 = Z p1 p2 ∧ Dom (Z p1 p1) (Z p1 p2) (Z p2 p2) := by
    rw [siegelSet, Set.mem_setOf_eq, pd2, Matrix.IsSymm, ext2]
    simp only [transpose_apply, map_apply, true_and, and_true]
    constructor
    · rintro ⟨⟨h, -⟩, -, H⟩
      refine ⟨h, ?_, ?_⟩
      · simpa using H 1 0 (by simp)
      · have h1 : 0 < (Z p1 p1).im := by simpa using H 1 0 (by simp)
        have := H (-(Z p1 p2).im) (Z p1 p1).im (Or.inr h1.ne')
        rw [h] at this
        by_contra hc; push Not at hc
        nlinarith
    · rintro ⟨h, hd⟩
      refine ⟨⟨h, h.symm⟩, by rw [h], fun x y hxy => ?_⟩
      obtain ⟨c, hc, H⟩ := dom_bound hd
      have := H x y
      have h2 : 0 < x^2 + y^2 := by
        rcases hxy with h | h
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
        · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
      rw [h]; nlinarith [mul_pos hc h2]
  rw [e]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨_, _, _, hd, by rw [ext2]; simp [h]⟩
  · rintro ⟨t1, z, t2, hd, rfl⟩; exact ⟨rfl, hd⟩

structure Ch where
  a1 : ℤ
  a2 : ℤ
  b1 : ℤ
  b2 : ℤ

noncomputable def Th (m : Ch) (Z : Square G ℂ) : ℂ :=
  (th m.a1 m.a2 m.b1 m.b2 (Z p1 p1) ((Z p1 p2 + Z p2 p1)/2) (Z p2 p2))^8

lemma Th_mk (m : Ch) (t1 z t2 : ℂ) : Th m (mk2 t1 z z t2) = (th m.a1 m.a2 m.b1 m.b2 t1 z t2)^8 := by
  simp [Th]

abbrev V := G ⊕ G → ℤ

def qf (m : Ch) (w : V) : ℤ :=
  w (.inl p1) * w (.inr p1) + w (.inl p2) * w (.inr p2) + m.a1 * w (.inl p1) + m.a2 * w (.inl p2)
    + m.b1 * w (.inr p1) + m.b2 * w (.inr p2)

def Rel (m : Ch) (γ : SpMatrix G ℤ) (m' : Ch) : Prop := ∀ w, qf m' w ≡ qf m (γ *ᵥ w) [ZMOD 2]

abbrev toQ (γ : SpMatrix G ℤ) : SpMatrix G ℚ := γ.map Int.cast

def Good (g : SpMatrix G ℚ) : Prop := ∀ Z ∈ siegelSet, (denominator g Z).det ≠ 0 ∧ mobius g Z ∈ siegelSet

def Law (γ : SpMatrix G ℤ) (m m' : Ch) : Prop := ∀ Z ∈ siegelSet,
  Th m (mobius (toQ γ) Z) = (denominator (toQ γ) Z).det ^ 4 * Th m' Z

def PP (γ : SpMatrix G ℤ) : Prop := Good (toQ γ) ∧ ∀ m, ∃ m', Rel m γ m' ∧ Law γ m m'

lemma toB (g h : SpMatrix G ℚ) : (g * h).toBlocks₂₁ = g.toBlocks₂₁ * h.toBlocks₁₁ + g.toBlocks₂₂ * h.toBlocks₂₁
    ∧ (g * h).toBlocks₂₂ = g.toBlocks₂₁ * h.toBlocks₁₂ + g.toBlocks₂₂ * h.toBlocks₂₂
    ∧ (g * h).toBlocks₁₁ = g.toBlocks₁₁ * h.toBlocks₁₁ + g.toBlocks₁₂ * h.toBlocks₂₁
    ∧ (g * h).toBlocks₁₂ = g.toBlocks₁₁ * h.toBlocks₁₂ + g.toBlocks₁₂ * h.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks h]
  conv in (_ ∧ _ ∧ _) => rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks h]
  simp [fromBlocks_multiply]

lemma castmul (A B : Square G ℚ) : (A * B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast * B.map Rat.cast :=
  Matrix.map_mul (f := Rat.castHom ℂ)
lemma castadd (A B : Square G ℚ) : (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := by
  ext; simp

lemma den_mul (g h : SpMatrix G ℚ) (Z : Square G ℂ) (hd : (denominator h Z).det ≠ 0) :
    denominator (g * h) Z = denominator g (mobius h Z) * denominator h Z := by
  obtain ⟨h1, h2, h3, h4⟩ := toB g h
  have hu : IsUnit (denominator h Z).det := isUnit_iff_ne_zero.2 hd
  conv_rhs => rw [denominator, Matrix.add_mul, Matrix.mul_assoc, mobius, Matrix.mul_assoc _ (_⁻¹), Matrix.nonsing_inv_mul _ hu]
  rw [denominator, h1, h2, denominator]
  simp only [castmul, castadd]; noncomm_ring

lemma mob_mul (g h : SpMatrix G ℚ) (Z : Square G ℂ) (hd : (denominator h Z).det ≠ 0)
    (hd' : (denominator g (mobius h Z)).det ≠ 0) :
    mobius (g * h) Z = mobius g (mobius h Z) := by
  obtain ⟨h1, h2, h3, h4⟩ := toB g h
  have hu : IsUnit (denominator h Z).det := isUnit_iff_ne_zero.2 hd
  have : ((g * h).toBlocks₁₁.map Rat.cast * Z + (g * h).toBlocks₁₂.map Rat.cast : Square G ℂ) =
      (g.toBlocks₁₁.map Rat.cast * mobius h Z + g.toBlocks₁₂.map Rat.cast) * denominator h Z := by
    conv_rhs => rw [Matrix.add_mul, Matrix.mul_assoc, mobius, Matrix.mul_assoc _ (_⁻¹), Matrix.nonsing_inv_mul _ hu]
    rw [h3, h4, denominator]
    simp only [castmul, castadd]; noncomm_ring
  conv_lhs => rw [mobius, this, den_mul g h Z hd, Matrix.mul_inv_rev, Matrix.mul_assoc,
    ← Matrix.mul_assoc (denominator h Z), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  conv_rhs => rw [mobius]

lemma Good.mul {g h : SpMatrix G ℚ} (hg : Good g) (hh : Good h) : Good (g * h) := by
  intro Z hZ
  obtain ⟨a1, a2⟩ := hh Z hZ
  obtain ⟨b1, b2⟩ := hg _ a2
  rw [den_mul g h Z a1, mob_mul g h Z a1 b1, det_mul]
  exact ⟨mul_ne_zero b1 a1, b2⟩

lemma toQ_mul (γ δ : SpMatrix G ℤ) : toQ (γ * δ) = toQ γ * toQ δ := Matrix.map_mul (f := Int.castRingHom ℚ)

lemma PP.mul {γ δ : SpMatrix G ℤ} (hg : PP γ) (hh : PP δ) : PP (γ * δ) := by
  refine ⟨by rw [toQ_mul]; exact hg.1.mul hh.1, fun m => ?_⟩
  obtain ⟨m1, r1, l1⟩ := hg.2 m
  obtain ⟨m2, r2, l2⟩ := hh.2 m1
  refine ⟨m2, fun w => ?_, fun Z hZ => ?_⟩
  · rw [← mulVec_mulVec]; exact (r2 w).trans (r1 _)
  · obtain ⟨a1, a2⟩ := hh.1 Z hZ
    obtain ⟨b1, b2⟩ := hg.1 _ a2
    rw [toQ_mul, den_mul _ _ Z a1, mob_mul _ _ Z a1 b1, l1 _ a2, l2 Z hZ, det_mul]; ring

end TH

end PartB

section PartC

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex
open scoped MatrixGroups

namespace TH

def gT (s1 s s2 : ℤ) : SpMatrix G ℤ := fromBlocks 1 (mk2 s1 s s s2) 0 1
def gU (p q r s e : ℤ) : SpMatrix G ℤ := fromBlocks (mk2 p q r s) 0 0 (mk2 (e*s) (-e*r) (-e*q) (e*p))
def e1 (a b c d : ℤ) : SpMatrix G ℤ :=
  fromBlocks (mk2 a 0 0 1) (mk2 b 0 0 0) (mk2 c 0 0 0) (mk2 d 0 0 1)
def e2 (a b c d : ℤ) : SpMatrix G ℤ :=
  fromBlocks (mk2 1 0 0 a) (mk2 0 0 0 b) (mk2 0 0 0 c) (mk2 1 0 0 d)

lemma blk {R : Type*} (A B C D : Matrix G G R) (i j : G) :
    fromBlocks A B C D (.inl i) (.inl j) = A i j ∧ fromBlocks A B C D (.inl i) (.inr j) = B i j ∧
    fromBlocks A B C D (.inr i) (.inl j) = C i j ∧ fromBlocks A B C D (.inr i) (.inr j) = D i j :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma act (A B C D : Matrix G G ℤ) (w : V) (i : G) :
    (fromBlocks A B C D *ᵥ w) (.inl i) = A i p1 * w (.inl p1) + A i p2 * w (.inl p2)
      + (B i p1 * w (.inr p1) + B i p2 * w (.inr p2)) ∧
    (fromBlocks A B C D *ᵥ w) (.inr i) = C i p1 * w (.inl p1) + C i p2 * w (.inl p2)
      + (D i p1 * w (.inr p1) + D i p2 * w (.inr p2)) := by
  constructor <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

lemma toQ_blk (A B C D : Matrix G G ℤ) : toQ (fromBlocks A B C D) =
    fromBlocks (A.map Int.cast) (B.map Int.cast) (C.map Int.cast) (D.map Int.cast) := fromBlocks_map _ _ _ _ _

lemma cc (n : ℤ) : (((n : ℚ)) : ℂ) = n := by push_cast; rfl

lemma mod2 {a b k : ℤ} (h : b - a = 2 * k) : a ≡ b [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]; exact ⟨k, h⟩

lemma PP_T (s1 s s2 : ℤ) : PP (gT s1 s s2) := by
  have hd : ∀ Z, denominator (toQ (gT s1 s s2)) Z = 1 := by
    intro Z
    simp only [denominator, gT, toQ_blk, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [ext2]; simp [mk2_one, mk2_zero, mk2_map, Matrix.mul_apply]
  have hm : ∀ t1 z t2, mobius (toQ (gT s1 s s2)) (mk2 t1 z z t2) = mk2 (t1+s1) (z+s) (z+s) (t2+s2) := by
    intro t1 z t2
    rw [mobius, hd, inv_one, Matrix.mul_one]
    simp only [gT, toQ_blk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
    simp [mk2_one, mk2_map, mk2_mul, mk2_add]
  refine ⟨fun Z hZ => ?_, fun m => ⟨⟨m.a1, m.a2, m.b1 + s1*(1+m.a1) + s*m.a2, m.b2 + s2*(1+m.a2) + s*m.a1⟩, fun w => ?_, fun Z hZ => ?_⟩⟩
  · obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
    rw [hd, hm]; refine ⟨by simp, (S_iff _).2 ⟨_, _, _, ?_, rfl⟩⟩
    simpa [Dom] using h
  · obtain ⟨u, hu⟩ := Int.even_mul_pred_self (w (.inr p1))
    obtain ⟨v, hv⟩ := Int.even_mul_pred_self (w (.inr p2))
    refine mod2 (k := s1 * u + s2 * v + s * w (.inr p1) * w (.inr p2)) ?_
    simp only [qf, gT, act, mk2_one, mk2_zero, mk2_11, mk2_12, mk2_21, mk2_22]
    linear_combination s1 * hu + s2 * hv
  · obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
    rw [hd, hm, Th_mk, Th_mk, th_T]; simp

lemma PP_U (p q r s e : ℤ) (h : p * s - q * r = e) (he : e * e = 1) : PP (gU p q r s e) := by
  have h' : (p * s - q * r : ℂ) = e := by exact_mod_cast h
  have he' : (e * e : ℂ) = 1 := by exact_mod_cast he
  have hd : ∀ Z, denominator (toQ (gU p q r s e)) Z = mk2 (e*s : ℂ) (-e*r) (-e*q) (e*p) := by
    intro Z
    simp only [denominator, gU, toQ_blk, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [ext2]; simp [mk2_map]
  have hdet : ∀ Z, (denominator (toQ (gU p q r s e)) Z).det = e := by
    intro Z; rw [hd, det2]; simp only [mk2_11, mk2_12, mk2_21, mk2_22]
    linear_combination (e * e : ℂ) * h' + e * he'
  have hm : ∀ t1 z t2, mobius (toQ (gU p q r s e)) (mk2 t1 z z t2) = mk2 (p^2*t1 + 2*p*q*z + q^2*t2)
      (p*r*t1 + (p*s+q*r)*z + q*s*t2) (p*r*t1 + (p*s+q*r)*z + q*s*t2) (r^2*t1 + 2*r*s*z + s^2*t2) := by
    intro t1 z t2
    have hu : IsUnit (denominator (toQ (gU p q r s e)) (mk2 t1 z z t2)).det := by
      rw [hdet, isUnit_iff_ne_zero]; intro h0; rw [h0] at he'; simp at he'
    have : ((toQ (gU p q r s e)).toBlocks₁₁.map Rat.cast * mk2 t1 z z t2 + (toQ (gU p q r s e)).toBlocks₁₂.map Rat.cast : Square G ℂ)
        = mk2 (p^2*t1 + 2*p*q*z + q^2*t2)
      (p*r*t1 + (p*s+q*r)*z + q*s*t2) (p*r*t1 + (p*s+q*r)*z + q*s*t2) (r^2*t1 + 2*r*s*z + s^2*t2) *
        denominator (toQ (gU p q r s e)) (mk2 t1 z z t2) := by
      rw [hd]
      simp only [gU, toQ_blk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, mk2_map, mk2_mul, mk2_zero, mk2_add, mk2_inj, cc, Int.cast_zero, Rat.cast_zero, add_zero]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination (-(p*t1+q*z)*e) * h' - (p*t1+q*z) * he'
      · linear_combination (-(p*z+q*t2)*e) * h' - (p*z+q*t2) * he'
      · linear_combination (-(r*t1+s*z)*e) * h' - (r*t1+s*z) * he'
      · linear_combination (-(r*z+s*t2)*e) * h' - (r*z+s*t2) * he'
    rw [mobius, this, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  refine ⟨fun Z hZ => ?_, fun m => ⟨⟨p*m.a1 + r*m.a2, q*m.a1 + s*m.a2, e*(s*m.b1 - q*m.b2), e*(-r*m.b1 + p*m.b2)⟩, fun w => ?_, fun Z hZ => ?_⟩⟩
  · obtain ⟨t1, z, t2, hD, rfl⟩ := (S_iff Z).1 hZ
    rw [hdet, hm]; refine ⟨by intro h0; rw [h0] at he'; simp at he', (S_iff _).2 ⟨_, _, _, ?_, rfl⟩⟩
    obtain ⟨c, hc, H⟩ := dom_bound hD
    have i1 : (p^2*t1 + 2*p*q*z + q^2*t2 : ℂ).im = p^2*t1.im + 2*p*q*z.im + q^2*t2.im := by
      rw [show (p^2*t1 + 2*p*q*z + q^2*t2 : ℂ) = ((p^2 : ℝ) : ℂ)*t1 + ((2*p*q : ℝ) : ℂ)*z + ((q^2 : ℝ) : ℂ)*t2 by push_cast; ring]
      simp only [add_im, im_ofReal_mul]
    have i2 : (r^2*t1 + 2*r*s*z + s^2*t2 : ℂ).im = r^2*t1.im + 2*r*s*z.im + s^2*t2.im := by
      rw [show (r^2*t1 + 2*r*s*z + s^2*t2 : ℂ) = ((r^2 : ℝ) : ℂ)*t1 + ((2*r*s : ℝ) : ℂ)*z + ((s^2 : ℝ) : ℂ)*t2 by push_cast; ring]
      simp only [add_im, im_ofReal_mul]
    have i3 : (p*r*t1 + (p*s+q*r)*z + q*s*t2 : ℂ).im = p*r*t1.im + (p*s+q*r)*z.im + q*s*t2.im := by
      rw [show (p*r*t1 + (p*s+q*r)*z + q*s*t2 : ℂ) = ((p*r : ℝ) : ℂ)*t1 + ((p*s+q*r : ℝ) : ℂ)*z + ((q*s : ℝ) : ℂ)*t2 by push_cast; ring]
      simp only [add_im, im_ofReal_mul]
    have hr : (p * s - q * r : ℝ) = e := by exact_mod_cast h
    have her : (e * e : ℝ) = 1 := by exact_mod_cast he
    refine ⟨?_, ?_⟩
    · rw [i1]
      have hpq : (0:ℝ) < p^2 + q^2 := by
        by_contra hn
        have h1 : (p:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ), sq_nonneg (q:ℝ)]
        have h2 : (q:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ), sq_nonneg (q:ℝ)]
        rw [h1, h2] at hr; rw [← hr] at her; simp at her
      have := H p q; nlinarith [mul_pos hc hpq]
    · rw [i1, i2, i3]
      have := hD.2
      have e0 : (p^2*t1.im + 2*p*q*z.im + q^2*t2.im) * (r^2*t1.im + 2*r*s*z.im + s^2*t2.im) -
        (p*r*t1.im + (p*s+q*r)*z.im + q*s*t2.im)^2 = t1.im*t2.im - z.im^2 := by
        have : (p * s - q * r : ℝ)^2 = 1 := by rw [hr, sq, her]
        linear_combination (t1.im*t2.im - z.im^2) * this
      linarith
  · refine mod2 (k := 0) ?_
    simp only [qf, gU, act, mk2_zero, mk2_11, mk2_12, mk2_21, mk2_22]
    linear_combination (w (.inl p1) * w (.inr p1) + w (.inl p2) * w (.inr p2)) * (e * h + he)
  · obtain ⟨t1, z, t2, hD, rfl⟩ := (S_iff Z).1 hZ
    rw [hdet, hm, Th_mk, Th_mk, th_U p q r s e h he]
    have : (e:ℂ)^4 = 1 := by linear_combination (e*e+1 : ℂ) * he'
    rw [this, one_mul]

lemma PP_J : PP (e1 0 (-1) 1 0) := by
  have hd : ∀ t1 z t2, denominator (toQ (e1 0 (-1) 1 0)) (mk2 t1 z z t2) = mk2 t1 z 0 1 := by
    intro t1 z t2
    simp only [denominator, e1, toQ_blk, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    simp [mk2_map, mk2_mul, mk2_add]
  have hdet : ∀ t1 z t2, (denominator (toQ (e1 0 (-1) 1 0)) (mk2 t1 z z t2)).det = t1 := by
    intro t1 z t2; rw [hd, det2]; simp
  have h0 : ∀ {t1 z t2}, Dom t1 z t2 → t1 ≠ 0 := by rintro t1 z t2 h rfl; simp [Dom] at h
  have hm : ∀ t1 z t2, t1 ≠ 0 → mobius (toQ (e1 0 (-1) 1 0)) (mk2 t1 z z t2) =
      mk2 (-1/t1) (z/t1) (z/t1) (t2 - z^2/t1) := by
    intro t1 z t2 ht
    have hu : IsUnit (denominator (toQ (e1 0 (-1) 1 0)) (mk2 t1 z z t2)).det := by
      rw [hdet, isUnit_iff_ne_zero]; exact ht
    have : ((toQ (e1 0 (-1) 1 0)).toBlocks₁₁.map Rat.cast * mk2 t1 z z t2 + (toQ (e1 0 (-1) 1 0)).toBlocks₁₂.map Rat.cast : Square G ℂ)
        = mk2 (-1/t1) (z/t1) (z/t1) (t2 - z^2/t1) * denominator (toQ (e1 0 (-1) 1 0)) (mk2 t1 z z t2) := by
      rw [hd]
      simp only [e1, toQ_blk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, mk2_map, mk2_mul, mk2_add, mk2_inj, cc]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring
    rw [mobius, this, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hD' : ∀ {t1 z t2}, Dom t1 z t2 → Dom (-1/t1) (z/t1) (t2 - z^2/t1) := by
    intro t1 z t2 h
    have hn : 0 < normSq t1 := normSq_pos.2 (h0 h)
    have hn' : normSq t1 = t1.re^2 + t1.im^2 := by rw [normSq_apply]; ring
    have i1 : (-1/t1).im = t1.im / normSq t1 := by simp [div_im]; ring
    have i2 : (z/t1).im = (z.im * t1.re - z.re * t1.im) / normSq t1 := by rw [div_im]; ring
    have i3 : (z^2/t1).im = (2*z.re*z.im * t1.re - (z.re^2 - z.im^2) * t1.im) / normSq t1 := by
      rw [div_im, sq, mul_im, mul_re]; ring
    refine ⟨by rw [i1]; exact div_pos h.1 hn, ?_⟩
    rw [i1, i2, sub_im, i3, div_pow, div_lt_iff₀ (by positivity)]
    have : t1.im / normSq t1 * (t2.im - (2*z.re*z.im * t1.re - (z.re^2 - z.im^2) * t1.im) / normSq t1) * normSq t1 ^ 2
      = t1.im * (t2.im * normSq t1 - (2*z.re*z.im * t1.re - (z.re^2 - z.im^2) * t1.im)) := by
      field_simp
    rw [this, hn']; rw [hn'] at hn
    nlinarith [mul_pos hn (sub_pos.2 h.2)]
  refine ⟨fun Z hZ => ?_, fun m => ⟨⟨m.b1, m.a2, -m.a1, m.b2⟩, fun w => ?_, fun Z hZ => ?_⟩⟩
  · obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
    rw [hdet, hm _ _ _ (h0 h)]
    exact ⟨h0 h, (S_iff _).2 ⟨_, _, _, hD' h, rfl⟩⟩
  · refine mod2 (k := - (w (.inl p1) * w (.inr p1))) ?_
    simp only [qf, e1, act, mk2_11, mk2_12, mk2_21, mk2_22]; ring
  · obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
    rw [hdet, hm _ _ _ (h0 h), Th_mk, Th_mk, th_J h (hD' h)]

end TH

end PartC

section PartD

open Matrix TH OMA.S_arxiv_2407_15222_c2
open scoped MatrixGroups

namespace TH

def HH (γ δ : SpMatrix G ℤ) : Prop := PP γ ∧ PP δ ∧ γ * δ = 1 ∧ δ * γ = 1 ∧
  γ ∈ symplecticGroup G ℤ ∧ δ ∈ symplecticGroup G ℤ

lemma HH.symm {γ δ} (h : HH γ δ) : HH δ γ := ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
lemma HH.mul {γ δ γ' δ'} (h : HH γ δ) (h' : HH γ' δ') : HH (γ * γ') (δ' * δ) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  refine ⟨a1.mul b1, b2.mul a2, ?_, ?_, mul_mem a5 b5, mul_mem b6 a6⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc γ', b3, Matrix.one_mul, a3]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc δ, a4, Matrix.one_mul, b4]

lemma sp_iff {R : Type*} [CommRing R] (a b c d a' b' c' d' x y z w x' y' z' w' : R) :
    fromBlocks (mk2 a b c d) (mk2 a' b' c' d') (mk2 x y z w) (mk2 x' y' z' w') ∈ symplecticGroup G R ↔
    (a*y + c*w = x*b + z*d) ∧ (a'*y' + c'*w' = x'*b' + z'*d') ∧
    (a*x'+c*z' - (x*a'+z*c') = 1 ∧ a*y'+c*w' - (x*b'+z*d') = 0) ∧
    (b*x'+d*z' - (y*a'+w*c') = 0 ∧ b*y'+d*w' - (y*b'+w*d') = 1) := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  simp only [mk2_T, mk2_mul, mk2_sub, mk2_one, mk2_inj]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, -⟩, ⟨⟨-, h2⟩, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨by ring, h1⟩, by linear_combination -h1, by ring⟩, ⟨⟨by ring, h2⟩, by linear_combination -h2, by ring⟩, h3⟩

lemma one_blk {R : Type*} [CommRing R] : (1 : SpMatrix G R) = fromBlocks (mk2 1 0 0 1) (mk2 0 0 0 0) (mk2 0 0 0 0) (mk2 1 0 0 1) := by
  rw [← mk2_one, ← mk2_zero, fromBlocks_one]

lemma HH_T (s1 s s2 : ℤ) : HH (gT s1 s s2) (gT (-s1) (-s) (-s2)) := by
  refine ⟨PP_T _ _ _, PP_T _ _ _, ?_, ?_, ?_, ?_⟩
  · simp [gT, mk2_one, mk2_zero, one_blk, fromBlocks_multiply, mk2_mul, mk2_add]
  · simp [gT, mk2_one, mk2_zero, one_blk, fromBlocks_multiply, mk2_mul, mk2_add]
  · rw [gT, mk2_one, mk2_zero, sp_iff]; simp
  · rw [gT, mk2_one, mk2_zero, sp_iff]; simp

lemma HH_U (p q r s e : ℤ) (h : p * s - q * r = e) (he : e * e = 1) :
    HH (gU p q r s e) (gU (e*s) (-e*q) (-e*r) (e*p) e) := by
  have h2 : (e*s) * (e*p) - (-e*q)*(-e*r) = e := by linear_combination e*e*h + e*he
  refine ⟨PP_U _ _ _ _ _ h he, PP_U _ _ _ _ _ h2 he, ?_, ?_, ?_, ?_⟩
  · simp only [gU, mk2_zero, one_blk, fromBlocks_multiply, mk2_mul, mk2_add, fromBlocks_inj, mk2_inj]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp, by simp, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> first | ring1 | linear_combination (exp := 1) e * h + he | linear_combination (exp := 1) e^3 * h + (e*e+1) * he
  · simp only [gU, mk2_zero, one_blk, fromBlocks_multiply, mk2_mul, mk2_add, fromBlocks_inj, mk2_inj]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp, by simp, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> first | ring1 | linear_combination (exp := 1) e * h + he | linear_combination (exp := 1) e^3 * h + (e*e+1) * he
  · rw [gU, mk2_zero, sp_iff]
    refine ⟨by ring, by ring, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | ring1 | linear_combination (exp := 1) e * h + he
  · rw [gU, mk2_zero, sp_iff]
    refine ⟨by ring, by ring, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | ring1 | linear_combination (exp := 1) e^3 * h + (e*e+1) * he

lemma e1_mul (a b c d a' b' c' d' : ℤ) : e1 a b c d * e1 a' b' c' d' = e1 (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  simp [e1, fromBlocks_multiply, mk2_mul, mk2_add]

lemma HH_J : HH (e1 0 (-1) 1 0) (e1 0 1 (-1) 0) := by
  have : e1 0 1 (-1) 0 = e1 0 (-1) 1 0 * (e1 0 (-1) 1 0 * e1 0 (-1) 1 0) := by simp [e1_mul]
  refine ⟨PP_J, by rw [this]; exact PP_J.mul (PP_J.mul PP_J), ?_, ?_, ?_, ?_⟩
  · rw [e1_mul, one_blk, e1]; simp
  · rw [e1_mul, one_blk, e1]; simp
  · rw [e1, sp_iff]; simp
  · rw [e1, sp_iff]; simp

def E1 (M : SL(2, ℤ)) : SpMatrix G ℤ := e1 (M 0 0) (M 0 1) (M 1 0) (M 1 1)
def E2 (M : SL(2, ℤ)) : SpMatrix G ℤ := e2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)

lemma E1_mul (M N : SL(2, ℤ)) : E1 (M * N) = E1 M * E1 N := by
  simp [E1, e1_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma E1_one : E1 1 = 1 := by
  rw [one_blk]; simp [E1, e1]

lemma HH_E1 (M : SL(2, ℤ)) : HH (E1 M) (E1 M⁻¹) := by
  have hM : M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hM using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have := HH_J
      convert this using 1 <;> simp [E1, ModularGroup.coe_S, SpecialLinearGroup.coe_inv, adjugate_fin_two_of]
    · have := HH_T 1 0 0
      convert this using 1 <;> simp [E1, e1, gT, ModularGroup.coe_T, SpecialLinearGroup.coe_inv, adjugate_fin_two_of, mk2_one, mk2_zero]
  | one =>
    rw [inv_one, E1_one]
    have := (HH_T 1 0 0).mul (HH_T 1 0 0).symm
    rwa [(HH_T 1 0 0).2.2.1] at this
  | mul x y _ _ hx hy => rw [_root_.mul_inv_rev, E1_mul, E1_mul]; exact hx.mul hy
  | inv x _ hx => rw [inv_inv]; exact hx.symm

lemma HH_E2 (M : SL(2, ℤ)) : HH (E2 M) (E2 M⁻¹) := by
  have h1 := HH_U 0 1 (-1) 0 1 (by norm_num) (by norm_num)
  have := (h1.mul (HH_E1 M)).mul h1.symm
  convert this using 1 <;> simp [E1, E2, e1, e2, gU, mk2_zero, fromBlocks_multiply, mk2_mul, mk2_add]

lemma red (x y : ℚ) : ∃ M : SL(2, ℤ), (M 1 0 : ℚ) * x + M 1 1 * y = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨1, by simp [h.1, h.2]⟩
  set X : ℤ := x.num * y.den with hX
  set Y : ℤ := y.num * x.den with hY
  have hx0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have ex : (X : ℚ) = x * (x.den * y.den) := by
    rw [hX]; push_cast; nth_rewrite 2 [← Rat.num_div_den x]; field_simp
  have ey : (Y : ℚ) = y * (x.den * y.den) := by
    rw [hY]; push_cast; nth_rewrite 2 [← Rat.num_div_den y]; field_simp
  have hg : 0 < Int.gcd X Y := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]; rintro ⟨h1, h2⟩
    apply h
    rw [h1] at ex; rw [h2] at ey
    constructor
    · have := ex.symm; simpa [hx0, hy0] using this
    · have := ey.symm; simpa [hx0, hy0] using this
  obtain ⟨g, X', Y', hg0, hc, h1, h2⟩ := Int.exists_gcd_one' hg
  have hc' : IsCoprime (-Y') X' := (Int.isCoprime_iff_gcd_eq_one.2 hc).symm.neg_left
  obtain ⟨M, hM1, hM2⟩ := hc'.exists_SL2_row 1
  refine ⟨M, ?_⟩
  rw [hM1, hM2]
  have h1' : (X : ℚ) = X' * g := by exact_mod_cast h1
  have h2' : (Y : ℚ) = Y' * g := by exact_mod_cast h2
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have : ((-Y' : ℤ) * x + X' * y : ℚ) * (g * (x.den * y.den)) = 0 := by
    push_cast
    linear_combination (-(Y' * g)) * ex.symm + X' * g * ey.symm + (-(Y' * g)) * h1' + X' * g * h2'
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (by positivity)

lemma eta4 {R : Type*} (g : SpMatrix G R) : ∃ a b c d a' b' c' d' x y z w x' y' z' w' : R,
    g = fromBlocks (mk2 a b c d) (mk2 a' b' c' d') (mk2 x y z w) (mk2 x' y' z' w') :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by
    conv_lhs => rw [← fromBlocks_toBlocks g, eta2 g.toBlocks₁₁, eta2 g.toBlocks₁₂, eta2 g.toBlocks₂₁, eta2 g.toBlocks₂₂]⟩

lemma mem_toQ {γ : SpMatrix G ℤ} (h : γ ∈ symplecticGroup G ℤ) : toQ γ ∈ symplecticGroup G ℚ := by
  obtain ⟨a, b, c, d, a', b', c', d', x, y, z, w, x', y', z', w', rfl⟩ := eta4 γ
  rw [sp_iff] at h
  rw [toQ_blk, mk2_map, mk2_map, mk2_map, mk2_map, sp_iff]
  exact_mod_cast h

lemma decomp (g : SpMatrix G ℚ) (hg : g ∈ symplecticGroup G ℚ) :
    ∃ γ δ, HH γ δ ∧ (toQ γ * g).toBlocks₂₁ = 0 := by
  obtain ⟨a, b, c, d, a', b', c', d', x, y, z, w, x', y', z', w', rfl⟩ := eta4 g
  obtain ⟨M1, h1⟩ := red a x
  obtain ⟨M2, h2⟩ := red c z
  obtain ⟨M3, h3⟩ := red (M1 0 0 * a + M1 0 1 * x) (M2 0 0 * c + M2 0 1 * z)
  have hdet := M3.det_coe
  rw [Matrix.det_fin_two] at hdet
  have H1 := ((HH_U _ _ _ _ 1 hdet (by norm_num)).mul (HH_E2 M2)).mul (HH_E1 M1)
  set γ1 := gU (M3 0 0) (M3 0 1) (M3 1 0) (M3 1 1) 1 * E2 M2 * E1 M1 with hγ1
  obtain ⟨δ1, H1⟩ : ∃ δ1, HH γ1 δ1 := ⟨_, H1⟩
  set A := mk2 a b c d; set B := mk2 a' b' c' d'; set C := mk2 x y z w; set D := mk2 x' y' z' w'
  have hs : toQ γ1 * fromBlocks A B C D ∈ symplecticGroup G ℚ := mul_mem (mem_toQ H1.2.2.2.2.1) hg
  obtain ⟨α, β, c1, d1, a2, b2, c2, d2, x1, y1, z1, w1, x2, y2, z2, w2, he⟩ := eta4 (toQ γ1 * fromBlocks A B C D)
  have key : c1 = 0 ∧ x1 = 0 ∧ z1 = 0 := by
    rw [hγ1, toQ_mul, toQ_mul, gU, E2, E1, e1, e2, toQ_blk, toQ_blk, toQ_blk] at he
    simp only [A, B, C, D, mk2_zero, mk2_map, fromBlocks_multiply, mk2_mul, mk2_add, fromBlocks_inj, mk2_inj] at he
    push_cast at he
    obtain ⟨⟨-, hc, -⟩, -, ⟨⟨hx, -⟩, hz, -⟩, -⟩ := he
    refine ⟨?_, ?_, ?_⟩
    · rw [← hc]; linear_combination h3
    · rw [← hx]; linear_combination (M3 1 1 : ℚ) * h1 - (M3 1 0 : ℚ) * h2
    · rw [← hz]; linear_combination (-(M3 0 1) : ℚ) * h1 + (M3 0 0 : ℚ) * h2
  obtain ⟨rfl, rfl, rfl⟩ := key
  rw [he, sp_iff] at hs
  obtain ⟨s1, -, ⟨s3, -⟩, -⟩ := hs
  have hα : α ≠ 0 := by rintro rfl; simp at s3
  have hy1 : y1 = 0 := by simpa [hα] using s1
  subst hy1
  obtain ⟨M4, h4⟩ := red d1 w1
  refine ⟨_, _, (HH_E2 M4).mul H1, ?_⟩
  rw [toQ_mul, Matrix.mul_assoc, he, E2, e2, toQ_blk, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
  simp only [mk2_zero, mk2_map, mk2_mul, mk2_add, mk2_inj]
  push_cast
  refine ⟨⟨by ring, by ring⟩, by ring, by linear_combination h4⟩

lemma toQ_inj {γ δ : SpMatrix G ℤ} (h : toQ γ = toQ δ) : γ = δ := by
  ext i j; have := congrFun (congrFun h i) j; simpa using this

lemma PP_all {γ : SpMatrix G ℤ} (hγ : γ ∈ symplecticGroup G ℤ) : PP γ := by
  obtain ⟨α, β, H, h0⟩ := decomp (toQ γ) (mem_toQ hγ)
  have e : γ = β * (α * γ) := by rw [← Matrix.mul_assoc, H.2.2.2.1, Matrix.one_mul]
  rw [e]; refine H.2.1.mul ?_
  have hs : α * γ ∈ symplecticGroup G ℤ := mul_mem H.2.2.2.2.1 hγ
  rw [← toQ_mul] at h0
  obtain ⟨a, b, c, d, a', b', c', d', x, y, z, w, x', y', z', w', he⟩ := eta4 (α * γ)
  rw [he] at h0 hs ⊢
  rw [toQ_blk, toBlocks_fromBlocks₂₁, mk2_map, mk2_zero, mk2_inj] at h0
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h0
  simp only [Int.cast_eq_zero] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rw [sp_iff] at hs
  obtain ⟨-, s2, ⟨s3, s4⟩, s5, s6⟩ := hs
  set e := a * d - b * c with hedef
  have hee : e * (x' * w' - y' * z') = 1 := by
    rw [hedef]; linear_combination (b*y'+d*w') * s3 + s6 - (b*x'+d*z') * s4
  have he2 : e * e = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hee with h | h <;> rw [h] <;> norm_num
  have hx : x' = e * d := by linear_combination (-(x' * he2)) + e*(d * s3 - c * s5) + e * x' * hedef
  have hz : z' = -e * b := by linear_combination (-(z' * he2)) + e*(a * s5 - b * s3) + e * z' * hedef
  have hy : y' = -e * c := by linear_combination (-(y' * he2)) + e*(d * s4 - c * s6) + e * y' * hedef
  have hw : w' = e * a := by linear_combination (-(w' * he2)) + e*(a * s6 - b * s4) + e * w' * hedef
  have := (PP_T (a'*a+b'*b) (a'*c+b'*d) (c'*c+d'*d)).mul (PP_U a b c d e hedef.symm he2)
  convert this using 1
  have hsym : c'*a+d'*b = a'*c+b'*d := by
    rw [hx, hy, hz, hw] at s2
    linear_combination e * s2 - (c'*a+d'*b - (a'*c+b'*d)) * he2
  rw [gT, gU, mk2_one, mk2_zero, fromBlocks_multiply]
  simp only [mk2_mul, mk2_add, fromBlocks_inj, mk2_inj, ← hx, ← hy, ← hz, ← hw]
  refine ⟨by simp, ⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp, by simp⟩
  · linear_combination (-a') * s3 - b' * s5
  · linear_combination (-a') * s4 - b' * s6
  · linear_combination (-c') * s3 - d' * s5 + x' * hsym
  · linear_combination (-c') * s4 - d' * s6 + y' * hsym

end TH

end PartD

section PartF

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex

namespace TH

def qd (T : Square G ℚ) (x y : ℚ) : ℚ := x^2 * T p1 p1 + x * y * (T p1 p2 + T p2 p1) + y^2 * T p2 p2

lemma hsc {α : Type*} {f g : α → ℂ} {a : ℂ} (e : ∀ i, f i = g i) : HasSum f a ↔ HasSum g a := by
  rw [funext e]

lemma mul_hs {ι κ : Type} (u : ι → ℂ) (v : κ → ℂ) {a b : ℂ} (h1 : HasSum u a) (h2 : HasSum v b) :
    HasSum (fun x : ι × κ => u x.1 * v x.2) (a * b) :=
  HasSum.mul h1 h2 (summable_mul_of_summable_norm h1.summable.norm h2.summable.norm)

structure Fam (f : Square G ℂ → ℂ) where
  ι : Type
  T : ι → Square G ℚ
  c : ι → ℂ
  hs : ∀ Z ∈ siegelSet, HasSum (fun i => c i * exponential (T i) Z) (f Z)
  int : ∀ i, HalfIntegral ((8:ℚ) • T i)

lemma Fam.psd {f} (F : Fam f) (i : F.ι) : (F.T i).PosSemidef := by
  have := (F.int i).1
  rw [psd2] at this ⊢
  obtain ⟨h1, h2⟩ := this
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  refine ⟨by linarith, fun x y => ?_⟩
  have := h2 x y
  nlinarith

lemma Fam.qnn {f} (F : Fam f) (i : F.ι) (x y : ℚ) : 0 ≤ qd (F.T i) x y := ((psd2 _).1 (F.psd i)).2 x y

lemma exp_add' (T T' : Square G ℚ) (Z : Square G ℂ) :
    exponential (T + T') Z = exponential T Z * exponential T' Z := by
  rw [exponential, exponential, exponential, ← Complex.exp_add, castadd, Matrix.add_mul, trace_add]
  congr 1; ring

lemma HalfIntegral.add' {T T' : Square G ℚ} (h : HalfIntegral T) (h' : HalfIntegral T') : HalfIntegral (T + T') := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · rw [psd2] at *
    refine ⟨by simp [a1.1, b1.1], fun x y => ?_⟩
    have := a1.2 x y; have := b1.2 x y
    simp only [Matrix.add_apply]; linarith
  · obtain ⟨x, hx⟩ := a2 a; obtain ⟨y, hy⟩ := b2 a
    exact ⟨x + y, by simp [hx, hy]⟩
  · obtain ⟨x, hx⟩ := a3 a b; obtain ⟨y, hy⟩ := b3 a b
    exact ⟨x + y, by simp [mul_add, hx, hy]⟩

def Fam.mul {f g} (F : Fam f) (K : Fam g) : Fam (fun Z => f Z * g Z) where
  ι := F.ι × K.ι
  T i := F.T i.1 + K.T i.2
  c i := F.c i.1 * K.c i.2
  hs Z hZ := by
    have h := mul_hs _ _ (F.hs Z hZ) (K.hs Z hZ)
    have e : ∀ x : F.ι × K.ι, F.c x.1 * exponential (F.T x.1) Z * (K.c x.2 * exponential (K.T x.2) Z) =
        F.c x.1 * K.c x.2 * exponential (F.T x.1 + K.T x.2) Z := by
      intro x; rw [exp_add']; ring
    exact (hsc e).1 h
  int i := by rw [smul_add]; exact TH.HalfIntegral.add' (F.int _) (K.int _)

def Pos {f} (F : Fam f) (x y : ℚ) : Prop := ∀ i, 0 < qd (F.T i) x y

lemma qd_add (T T' : Square G ℚ) (x y : ℚ) : qd (T + T') x y = qd T x y + qd T' x y := by
  simp [qd]; ring

lemma Pos.left {f g} {F : Fam f} (K : Fam g) {x y} (h : Pos F x y) : Pos (F.mul K) x y := by
  intro i; have := h i.1; have := K.qnn i.2 x y
  change 0 < qd (F.T i.1 + K.T i.2) x y
  rw [qd_add]; linarith
lemma Pos.right {f g} (F : Fam f) {K : Fam g} {x y} (h : Pos K x y) : Pos (F.mul K) x y := by
  intro i; have := h i.2; have := F.qnn i.1 x y
  change 0 < qd (F.T i.1 + K.T i.2) x y
  rw [qd_add]; linarith

def Lead {f} (F : Fam f) (t : ℚ) : Prop :=
  (∀ i, F.T i p1 p1 = 0 → t ≤ F.T i p2 p2 ∧ (F.T i p2 p2 = t → F.c i = 1)) ∧ ∃ i, F.T i = mk2 0 0 0 t

lemma Lead.mul {f g} {F : Fam f} {K : Fam g} {s t} (h : Lead F s) (h' : Lead K t) : Lead (F.mul K) (s + t) := by
  constructor
  · rintro ⟨i, j⟩ hi
    change F.T i p1 p1 + K.T j p1 p1 = 0 at hi
    change s + t ≤ F.T i p2 p2 + K.T j p2 p2 ∧ (F.T i p2 p2 + K.T j p2 p2 = s + t → F.c i * K.c j = 1)
    have e1 : 0 ≤ F.T i p1 p1 := by simpa [qd] using F.qnn i 1 0
    have e2 : 0 ≤ K.T j p1 p1 := by simpa [qd] using K.qnn j 1 0
    obtain ⟨a1, a2⟩ := h.1 i (by linarith)
    obtain ⟨b1, b2⟩ := h'.1 j (by linarith)
    refine ⟨by linarith, fun h => ?_⟩
    rw [a2 (by linarith), b2 (by linarith), one_mul]
  · obtain ⟨i, hi⟩ := h.2
    obtain ⟨j, hj⟩ := h'.2
    refine ⟨(i, j), ?_⟩
    change F.T i + K.T j = _
    rw [hi, hj, mk2_add]; simp

lemma exponential_eq (T : Square G ℚ) (Z : Square G ℂ) : exponential T Z =
    cexp (2 * Real.pi * I * (T p1 p1 * Z p1 p1 + T p1 p2 * Z p2 p1 + (T p2 p1 * Z p1 p2 + T p2 p2 * Z p2 p2))) := by
  rw [exponential, trace2]; simp [Matrix.mul_apply]

noncomputable def fth (m : Ch) (Z : Square G ℂ) : ℂ :=
  th m.a1 m.a2 m.b1 m.b2 (Z p1 p1) ((Z p1 p2 + Z p2 p1)/2) (Z p2 p2)

noncomputable def Fth (m : Ch) : Fam (fth m) where
  ι := ℤ × ℤ
  T n := mk2 ((n.1 + m.a1/2)^2/2) ((n.1 + m.a1/2)*(n.2 + m.a2/2)/2) ((n.1 + m.a1/2)*(n.2 + m.a2/2)/2) ((n.2 + m.a2/2)^2/2)
  c n := cexp (Real.pi * I * (m.b1 * n.1 + m.b2 * n.2))
  hs Z hZ := by
    obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
    have := (summable_ex h m.a1 m.a2 m.b1 m.b2).hasSum
    simp only [fth, mk2_11, mk2_12, mk2_21, mk2_22, add_self_div_two]
    refine (hsc ?_).1 this
    intro n
    rw [exponential_eq, ex, ← Complex.exp_add]; congr 1
    simp only [mk2_11, mk2_12, mk2_21, mk2_22]; push_cast; ring
  int n := by
    refine ⟨?_, ?_, ?_⟩
    · rw [psd2]; refine ⟨by simp, fun x y => ?_⟩
      simp only [Matrix.smul_apply, smul_eq_mul, mk2_11, mk2_12, mk2_21, mk2_22]
      nlinarith [sq_nonneg (x * (n.1 + m.a1/2) + y * (n.2 + m.a2/2))]
    · rw [forall_G]
      exact ⟨⟨(2*n.1+m.a1)^2, by simp; ring⟩, ⟨(2*n.2+m.a2)^2, by simp; ring⟩⟩
    · rw [forall_G, forall_G, forall_G]
      refine ⟨⟨⟨2*(2*n.1+m.a1)^2, ?_⟩, ⟨2*(2*n.1+m.a1)*(2*n.2+m.a2), ?_⟩⟩, ⟨2*(2*n.1+m.a1)*(2*n.2+m.a2), ?_⟩, ⟨2*(2*n.2+m.a2)^2, ?_⟩⟩ <;>
      · simp; ring

lemma Pos_th (m : Ch) (x y k : ℤ) (h : m.a1 * x + m.a2 * y = 2 * k + 1) : Pos (Fth m) x y := by
  intro n
  have e : qd ((Fth m).T n) x y = ((2 * (x * n.1 + y * n.2 + k) + 1 : ℤ) : ℚ)^2 / 8 := by
    have h' : (m.a1 * x + m.a2 * y : ℚ) = 2 * k + 1 := by exact_mod_cast h
    have : (2 * (x * n.1 + y * n.2 + k) + 1 : ℚ) = 2 * (x * (n.1 + m.a1/2) + y * (n.2 + m.a2/2)) := by linear_combination -h'
    push_cast; rw [this]; simp [qd, Fth]; ring
  rw [e]
  have : (2 * (x * n.1 + y * n.2 + k) + 1 : ℤ) ≠ 0 := by omega
  have : ((2 * (x * n.1 + y * n.2 + k) + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast this
  positivity

lemma Lead_th0 (b1 b2 : ℤ) : Lead (Fth ⟨0, 0, b1, b2⟩) 0 := by
  refine ⟨fun n h => ?_, (0, 0), by simp [Fth]⟩
  simp only [Fth, mk2_11, mk2_22] at h ⊢
  have h1 : n.1 = 0 := by simpa using h
  refine ⟨by positivity, fun h' => ?_⟩
  have h2 : n.2 = 0 := by simpa using h'
  simp [h1, h2]

lemma Lead_th1 (b1 : ℤ) : Lead (Fth ⟨0, 1, b1, 0⟩) (1/8) := by
  refine ⟨fun n h => ?_, (0, 0), by simp [Fth]; norm_num⟩
  simp only [Fth, mk2_11, mk2_22] at h ⊢
  have h1 : n.1 = 0 := by simpa using h
  refine ⟨?_, fun h' => by simp [h1]⟩
  have : (0:ℚ) ≤ n.2 * (n.2 + 1) := by
    have : 0 ≤ n.2 * (n.2 + 1) := by rcases le_or_gt 0 n.2 with h | h <;> nlinarith
    exact_mod_cast this
  push_cast; nlinarith

def Fam.congr {f g} (F : Fam f) (h : ∀ Z ∈ siegelSet, g Z = f Z) : Fam g where
  ι := F.ι
  T := F.T
  c := F.c
  hs Z hZ := by rw [h Z hZ]; exact F.hs Z hZ
  int := F.int

def Fam.p8 {f} (F : Fam f) : Fam (fun Z => (f Z)^8) :=
  (((F.mul F).mul (F.mul F)).mul ((F.mul F).mul (F.mul F))).congr (fun Z _ => by ring)

lemma Pos.p8 {f} {F : Fam f} {x y} (h : Pos F x y) : Pos F.p8 x y :=
  (((h.left F).left (F.mul F)).left _)
lemma Lead.p8 {f} {F : Fam f} {t} (h : Lead F t) : Lead F.p8 (8*t) := by
  have := ((h.mul h).mul (h.mul h)).mul ((h.mul h).mul (h.mul h))
  rw [show 8*t = t+t+(t+t)+(t+t+(t+t)) by ring]; exact this

lemma collect {ι : Type} (T : ι → Square G ℚ) (c : ι → ℂ) (g : Square G ℂ → ℂ)
    (hs : ∀ Z ∈ siegelSet, HasSum (fun i => c i * exponential (T i) Z) (g Z)) :
    ∃ a : Square G ℚ → ℂ, (∀ Z ∈ siegelSet, HasSum (fun S => a S * exponential S Z) (g Z)) ∧
      (∀ S, a S ≠ 0 → ∃ i, T i = S) ∧
      (∀ S, (∃ i, T i = S) → (∀ i, T i = S → c i = 1) → a S ≠ 0) := by
  refine ⟨fun S => ∑' i : {i // T i = S}, c i, fun Z hZ => ?_, fun S h => ?_, fun S ⟨i0, h0⟩ h1 => ?_⟩
  · have h := (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv T)).2 (hs Z hZ)
    refine h.sigma (fun S => ?_)
    have h2 : Summable fun i : {i // T i = S} => c i * exponential S Z := by
      refine (h.summable.sigma_factor S).congr fun i => ?_
      simp [Equiv.sigmaFiberEquiv, i.2]
    have h3 := h2.hasSum
    rw [tsum_mul_right] at h3
    refine (hsc ?_).1 h3
    intro i; simp [Equiv.sigmaFiberEquiv, i.2]
  · by_contra hn; push Not at hn
    have : IsEmpty {i // T i = S} := ⟨fun i => hn i.1 i.2⟩
    exact h tsum_empty
  · have hZ : (mk2 I 0 0 I) ∈ siegelSet := (S_iff _).2 ⟨I, 0, I, by simp [Dom], rfl⟩
    have h2 : Summable fun i : {i // T i = S} => exponential S (mk2 I 0 0 I) := by
      refine ((hs _ hZ).summable.subtype {i | T i = S}).congr fun i => ?_
      have := h1 i.1 i.2
      have h3 := i.2
      simp only [Function.comp]
      rw [this, one_mul]; congr 1
    have hf : Finite {i // T i = S} := by
      by_contra h
      have := not_finite_iff_infinite.1 h
      exact Complex.exp_ne_zero _ ((summable_const_iff _).1 h2)
    have := Fintype.ofFinite {i // T i = S}
    have : ∑' i : {i // T i = S}, c i = Fintype.card {i // T i = S} := by
      rw [tsum_congr (fun i : {i // T i = S} => h1 i.1 i.2), tsum_fintype]; simp
    simp only []
    rw [this]
    have : Nonempty {i // T i = S} := ⟨⟨i0, h0⟩⟩
    exact_mod_cast Fintype.card_ne_zero

end TH

end PartF

section PartM

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex
open scoped MatrixGroups

namespace TH

lemma rel_unique {m m' m'' : Ch} {γ : SpMatrix G ℤ} (h : Rel m γ m') (h' : Rel m γ m'') (Z : Square G ℂ) :
    Th m' Z = Th m'' Z := by
  have H : ∀ w, qf m' w ≡ qf m'' w [ZMOD 2] := fun w => (h w).trans (h' w).symm
  have e : ∀ (m : Ch) (x1 x2 y1 y2 : ℤ), qf m (Sum.elim (Sum.elim (fun _ => x1) (fun _ => x2)) (Sum.elim (fun _ => y1) (fun _ => y2)))
    = x1*y1+x2*y2+m.a1*x1+m.a2*x2+m.b1*y1+m.b2*y2 := fun m x1 x2 y1 y2 => rfl
  have h1 := H (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 0)))
  have h2 := H (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 0)))
  have h3 := H (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 1) (fun _ => 0)))
  have h4 := H (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 1)))
  rw [e, e] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact th_congr _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _

lemma law_rel {m m'' : Ch} {γ : SpMatrix G ℤ} (h : PP γ) (h' : Rel m γ m'') : Law γ m m'' := by
  obtain ⟨m', r, l⟩ := h.2 m
  intro Z hZ
  rw [l Z hZ, rel_unique r h']

lemma dom_act {t1 z t2 : ℂ} (hD : Dom t1 z t2) (p q r s s1 s0 s2 : ℚ) (h : p * s - q * r ≠ 0) :
    Dom (p^2*t1 + 2*p*q*z + q^2*t2 + s1) (p*r*t1 + (p*s+q*r)*z + q*s*t2 + s0) (r^2*t1 + 2*r*s*z + s^2*t2 + s2) := by
  obtain ⟨c, hc, H⟩ := dom_bound hD
  have i1 : (p^2*t1 + 2*p*q*z + q^2*t2 + s1 : ℂ).im = p^2*t1.im + 2*p*q*z.im + q^2*t2.im := by
    rw [show (p^2*t1 + 2*p*q*z + q^2*t2 + s1 : ℂ) = ((p^2 : ℝ) : ℂ)*t1 + ((2*p*q : ℝ) : ℂ)*z + ((q^2 : ℝ) : ℂ)*t2 + ((s1:ℝ):ℂ) by push_cast; ring]
    simp only [add_im, im_ofReal_mul, ofReal_im, add_zero]
  have i2 : (r^2*t1 + 2*r*s*z + s^2*t2 + s2 : ℂ).im = r^2*t1.im + 2*r*s*z.im + s^2*t2.im := by
    rw [show (r^2*t1 + 2*r*s*z + s^2*t2 + s2 : ℂ) = ((r^2 : ℝ) : ℂ)*t1 + ((2*r*s : ℝ) : ℂ)*z + ((s^2 : ℝ) : ℂ)*t2 + ((s2:ℝ):ℂ) by push_cast; ring]
    simp only [add_im, im_ofReal_mul, ofReal_im, add_zero]
  have i3 : (p*r*t1 + (p*s+q*r)*z + q*s*t2 + s0 : ℂ).im = p*r*t1.im + (p*s+q*r)*z.im + q*s*t2.im := by
    rw [show (p*r*t1 + (p*s+q*r)*z + q*s*t2 + s0 : ℂ) = ((p*r : ℝ) : ℂ)*t1 + ((p*s+q*r : ℝ) : ℂ)*z + ((q*s : ℝ) : ℂ)*t2 + ((s0:ℝ):ℂ) by push_cast; ring]
    simp only [add_im, im_ofReal_mul, ofReal_im, add_zero]
  have hr : (p * s - q * r : ℝ) ≠ 0 := by exact_mod_cast h
  refine ⟨?_, ?_⟩
  · rw [i1]
    have hpq : (0:ℝ) < p^2 + q^2 := by
      by_contra hn
      have h1 : (p:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ), sq_nonneg (q:ℝ)]
      have h2 : (q:ℝ) = 0 := by nlinarith [sq_nonneg (p:ℝ), sq_nonneg (q:ℝ)]
      rw [h1, h2] at hr; simp at hr
    have := H p q; nlinarith [mul_pos hc hpq]
  · rw [i1, i2, i3]
    have h1 := mul_pos (pow_pos (abs_pos.2 hr) 2) (sub_pos.2 hD.2)
    rw [sq_abs] at h1
    nlinarith

/-- the family of the product -/
noncomputable def FF (n1 n2 n3 : Ch) : Fam (fun Z => Th n1 Z * Th n2 Z * Th n3 Z) :=
  ((Fth n1).p8.mul (Fth n2).p8).mul (Fth n3).p8

lemma upper {A B D : Matrix G G ℚ} (hp : fromBlocks A B 0 D ∈ symplecticGroup G ℚ) :
    (A * Dᵀ = 1) ∧ (D * Aᵀ = 1) ∧ (Aᵀ * D = 1) ∧ (B * Aᵀ)ᵀ = B * Aᵀ ∧ A.det ≠ 0 := by
  rw [SymplecticGroup.fromBlocks_mem_iff] at hp
  obtain ⟨-, h2, h3⟩ := hp
  have h3 : Aᵀ * D = 1 := by simpa using h3
  have h4 : D * Aᵀ = 1 := mul_eq_one_comm.1 h3
  have h5 : A * Dᵀ = 1 := by
    have := congrArg transpose h4; simpa [transpose_mul] using this
  refine ⟨h5, h4, h3, ?_, ?_⟩
  · have e : B * Aᵀ = A * (Dᵀ * B) * Aᵀ := by rw [← Matrix.mul_assoc, h5, Matrix.one_mul]
    rw [transpose_mul, transpose_transpose]
    calc A * Bᵀ = A * (Bᵀ * D) * Aᵀ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h4, Matrix.mul_one]
      _ = _ := by rw [h2, e]
  · intro h0
    have := congrArg det h5
    rw [det_mul, h0] at this; simp at this

lemma upper_den (A B D : Matrix G G ℚ) (Z : Square G ℂ) : denominator (fromBlocks A B 0 D) Z = D.map Rat.cast := by
  rw [denominator, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have : (0 : Matrix G G ℚ).map (Rat.cast : ℚ → ℂ) = 0 := by ext; simp
  rw [this, Matrix.zero_mul, zero_add]

lemma cast_one' : (1 : Matrix G G ℚ).map (Rat.cast : ℚ → ℂ) = 1 := by
  rw [ext2]; simp

lemma upper_mob {A B D : Matrix G G ℚ} (hp : fromBlocks A B 0 D ∈ symplecticGroup G ℚ) (Z : Square G ℂ) :
    (D.map (Rat.cast : ℚ → ℂ)).det ≠ 0 ∧
    mobius (fromBlocks A B 0 D) Z = A.map Rat.cast * Z * (Aᵀ).map Rat.cast + (B * Aᵀ).map Rat.cast := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := upper hp
  have e := congrArg (fun M : Matrix G G ℚ => M.map (Rat.cast : ℚ → ℂ)) h2
  simp only [castmul, cast_one'] at e
  have hd : (D.map (Rat.cast : ℚ → ℂ)).det ≠ 0 := by
    intro h0; have := congrArg det e; rw [det_mul, h0] at this; simp at this
  refine ⟨hd, ?_⟩
  have : (D.map (Rat.cast : ℚ → ℂ))⁻¹ = (Aᵀ).map Rat.cast := inv_eq_right_inv e
  rw [mobius, upper_den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.add_mul, castmul]

lemma upper_good {A B D : Matrix G G ℚ} (hp : fromBlocks A B 0 D ∈ symplecticGroup G ℚ) :
    Good (fromBlocks A B 0 D) := by
  intro Z hZ
  obtain ⟨h1, h2, h3, h4, h5⟩ := upper hp
  obtain ⟨hd, hm⟩ := upper_mob hp Z
  rw [upper_den]; refine ⟨hd, ?_⟩
  rw [hm]
  obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
  rw [det2] at h5
  have hs : (B * Aᵀ) p2 p1 = (B * Aᵀ) p1 p2 := congrFun (congrFun h4 p1) p2
  refine (S_iff _).2 ⟨_, _, _, dom_act h _ _ _ _ ((B * Aᵀ) p1 p1) ((B * Aᵀ) p1 p2) ((B * Aᵀ) p2 p2) h5, ?_⟩
  rw [eta2 (A.map _), eta2 ((Aᵀ).map _), eta2 ((B * Aᵀ).map _), mk2_mul, mk2_mul, mk2_add, mk2_inj]
  simp only [map_apply, transpose_apply, hs]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

lemma HI_tr {T : Square G ℚ} (h : HalfIntegral T) (N : Square G ℤ) :
    HalfIntegral ((2:ℚ) • ((N.map (Int.cast : ℤ → ℚ))ᵀ * T * N.map (Int.cast : ℤ → ℚ))) := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨u11, h11⟩ := a3 p1 p1
  obtain ⟨u12, h12⟩ := a3 p1 p2
  obtain ⟨u21, h21⟩ := a3 p2 p1
  obtain ⟨u22, h22⟩ := a3 p2 p2
  have key : ∀ a b, ∃ x : ℤ, ((2:ℚ) • ((N.map (Int.cast : ℤ → ℚ))ᵀ * T * N.map (Int.cast : ℤ → ℚ))) a b = x := by
    intro a b
    refine ⟨N p1 a * u11 * N p1 b + N p2 a * u21 * N p1 b + N p1 a * u12 * N p2 b + N p2 a * u22 * N p2 b, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_G, transpose_apply, map_apply]
    push_cast; rw [← h11, ← h12, ← h21, ← h22]; ring
  refine ⟨?_, fun a => key a a, fun a b => ?_⟩
  · have := a1.conjTranspose_mul_mul_same (N.map (Int.cast : ℤ → ℚ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [psd2] at this ⊢
    simp only [Matrix.smul_apply, smul_eq_mul]
    refine ⟨by rw [this.1], fun x y => ?_⟩
    have := this.2 x y; nlinarith
  · obtain ⟨x, hx⟩ := key a b; exact ⟨2 * x, by rw [hx]; push_cast; ring⟩

lemma common_den (A : Square G ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ N : Square G ℤ, (d:ℚ) • A = N.map (Int.cast : ℤ → ℚ) := by
  have e : ∀ q : ℚ, (q.den : ℚ) * q = q.num := fun q => by rw [mul_comm]; exact Rat.mul_den_eq_num q
  refine ⟨(A p1 p1).den * (A p1 p2).den * (A p2 p1).den * (A p2 p2).den, by
    have := (A p1 p1).den_pos; have := (A p1 p2).den_pos; have := (A p2 p1).den_pos; have := (A p2 p2).den_pos; positivity,
    mk2 ((A p1 p1).num * (A p1 p2).den * (A p2 p1).den * (A p2 p2).den) ((A p1 p1).den * (A p1 p2).num * (A p2 p1).den * (A p2 p2).den)
      ((A p1 p1).den * (A p1 p2).den * (A p2 p1).num * (A p2 p2).den) ((A p1 p1).den * (A p1 p2).den * (A p2 p1).den * (A p2 p2).num), ?_⟩
  rw [ext2]
  simp only [Matrix.smul_apply, smul_eq_mul, map_apply, mk2_11, mk2_12, mk2_21, mk2_22]
  push_cast
  rw [← e, ← e, ← e, ← e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

lemma exp_upper (T A S : Square G ℚ) (Z : Square G ℂ) :
    exponential T (A.map Rat.cast * Z * (Aᵀ).map Rat.cast + S.map Rat.cast) =
    exponential T (S.map Rat.cast) * exponential (Aᵀ * T * A) Z := by
  rw [exponential, exponential, exponential, ← Complex.exp_add]; congr 1
  have : (T.map Rat.cast * (A.map Rat.cast * Z * (Aᵀ).map Rat.cast + S.map Rat.cast) : Square G ℂ).trace =
     ((Aᵀ * T * A).map Rat.cast * Z : Square G ℂ).trace + (T.map Rat.cast * S.map Rat.cast : Square G ℂ).trace := by
    rw [Matrix.mul_add, trace_add, castmul, castmul]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [this]; ring

def m1 : Ch := ⟨1, 1, 0, 0⟩
def m2 : Ch := ⟨0, 1, 1, 0⟩
def m3 : Ch := ⟨0, 0, 0, 0⟩

noncomputable def F0 (Z : Square G ℂ) : ℂ := Th m1 Z * Th m2 Z * Th m3 Z

lemma master (j : SpMatrix G ℚ → Square G ℂ → ℂ) {γ : SpMatrix G ℤ} (hγ : PP γ) {A B D : Matrix G G ℚ}
    (hp : fromBlocks A B 0 D ∈ symplecticGroup G ℚ) {n1 n2 n3 : Ch}
    (l1 : Rel m1 γ n1) (l2 : Rel m2 γ n2) (l3 : Rel m3 γ n3) :
    ∃ a : Square G ℚ → ℂ, (∃ w : ℕ, 0 < w ∧ (A = 1 → w = 8) ∧ (∀ T, a T ≠ 0 → HalfIntegral ((w:ℚ) • T)) ∧
      ∀ Z ∈ siegelSet, HasSum (fun T => a T * exponential T Z)
        ((factor 24 j (toQ γ * fromBlocks A B 0 D) Z)⁻¹ * F0 (mobius (toQ γ * fromBlocks A B 0 D) Z))) ∧
      (∀ T, a T ≠ 0 → ∃ i, T = Aᵀ * (FF n1 n2 n3).T i * A) ∧
      (A = 1 → B = 0 → ∀ t, Lead (FF n1 n2 n3) t → a (mk2 0 0 0 t) ≠ 0) := by
  have hsum : ∀ Z ∈ siegelSet, HasSum (fun i => (((D.map (Rat.cast : ℚ → ℂ)).det ^ 12)⁻¹ * (FF n1 n2 n3).c i *
      exponential ((FF n1 n2 n3).T i) ((B * Aᵀ).map Rat.cast)) * exponential (Aᵀ * (FF n1 n2 n3).T i * A) Z)
      ((factor 24 j (toQ γ * fromBlocks A B 0 D) Z)⁻¹ * F0 (mobius (toQ γ * fromBlocks A B 0 D) Z)) := by
    intro Z hZ
    obtain ⟨hd, hm⟩ := upper_mob hp Z
    obtain ⟨g1, g2⟩ := upper_good hp Z hZ
    obtain ⟨g3, g4⟩ := hγ.1 _ g2
    have h1 := ((FF n1 n2 n3).hs _ g2).mul_left ((D.map (Rat.cast : ℚ → ℂ)).det ^ 12)⁻¹
    have hv : (factor 24 j (toQ γ * fromBlocks A B 0 D) Z)⁻¹ * F0 (mobius (toQ γ * fromBlocks A B 0 D) Z) =
        ((D.map (Rat.cast : ℚ → ℂ)).det ^ 12)⁻¹ * (Th n1 (mobius (fromBlocks A B 0 D) Z) * Th n2 (mobius (fromBlocks A B 0 D) Z) * Th n3 (mobius (fromBlocks A B 0 D) Z)) := by
      rw [F0, factor, mob_mul _ _ Z g1 g3, den_mul _ _ Z g1, law_rel hγ l1 _ g2, law_rel hγ l2 _ g2, law_rel hγ l3 _ g2,
        det_mul, upper_den]
      norm_num
      field_simp
    rw [hv]
    refine (hsc fun i => ?_).1 h1
    conv_lhs => rw [hm, exp_upper]
    ring
  obtain ⟨a, h1, h2, h3⟩ := collect _ _ _ hsum
  refine ⟨a, ?_, fun T hT => ?_, fun hA hB t ht => ?_⟩
  · by_cases hA : A = 1
    · refine ⟨8, by norm_num, fun _ => rfl, fun T hT => ?_, h1⟩
      obtain ⟨i, rfl⟩ := h2 T hT
      rw [hA]; simpa using (FF n1 n2 n3).int i
    · obtain ⟨d, hd, N, hN⟩ := common_den A
      refine ⟨16 * d^2, by positivity, fun h => absurd h hA, fun T hT => ?_, h1⟩
      obtain ⟨i, rfl⟩ := h2 T hT
      have := HI_tr ((FF n1 n2 n3).int i) N
      rw [← hN] at this
      convert this using 1
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
  · obtain ⟨i, hi⟩ := h2 T hT; exact ⟨i, hi.symm⟩
  · have hD : D = 1 := by have := (upper hp).2.2.1; rw [hA] at this; simpa using this
    subst hA hB hD
    refine h3 _ ?_ fun i hi => ?_
    · obtain ⟨i, hi⟩ := ht.2; exact ⟨i, by simpa using hi⟩
    · have hi' : (FF n1 n2 n3).T i = mk2 0 0 0 t := by simpa using hi
      have := (ht.1 i (by rw [hi']; rfl)).2 (by rw [hi']; rfl)
      rw [this, cast_one']
      have e : exponential ((FF n1 n2 n3).T i) (((0 : Matrix G G ℚ) * (1 : Matrix G G ℚ)ᵀ).map Rat.cast) = 1 := by
        rw [exponential_eq]; simp
      rw [e]; simp

end TH

end PartM

section PartN

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex
open scoped MatrixGroups

namespace TH

abbrev vv (x1 x2 y1 y2 : ℤ) : V := Sum.elim (Sum.elim (fun _ => x1) (fun _ => x2)) (Sum.elim (fun _ => y1) (fun _ => y2))

lemma parity : ∀ p r X Y : ZMod 2, (p ≠ 0 ∨ r ≠ 0) → (X ≠ 0 ∨ Y ≠ 0) →
    (p*X*(r*X) + p*X + Y = 1 ∨ p*X*(r*X) + Y + r*X = 1 ∨ p*X*(r*X) = 1) := by decide

lemma odd_of {z : ℤ} (h : (z : ZMod 2) = 1) : ∃ k, z = 2 * k + 1 := by
  have : (z : ZMod 2) = ((1:ℤ) : ZMod 2) := by simpa using h
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨-k, by push_cast at hk; linarith⟩

lemma cusp (M : SL(2, ℤ)) {n1 n2 n3 : Ch} (l1 : Rel m1 (E1 M) n1) (l2 : Rel m2 (E1 M) n2) (l3 : Rel m3 (E1 M) n3)
    (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) (i) : 0 < qd ((FF n1 n2 n3).T i) x y := by
  -- reduce to coprime integers
  obtain ⟨k, X, Y, hk, hx, hy, hc⟩ : ∃ (k : ℚ) (X Y : ℤ), k ≠ 0 ∧ x = k * X ∧ y = k * Y ∧ IsCoprime X Y := by
    obtain ⟨N, hN⟩ := red x y
    have hd := N.det_coe
    rw [Matrix.det_fin_two] at hd
    have hd' : (N 0 0 * N 1 1 - N 0 1 * N 1 0 : ℚ) = 1 := by exact_mod_cast hd
    refine ⟨N 0 0 * x + N 0 1 * y, N 1 1, -N 1 0, ?_, ?_, ?_, ⟨N 0 0, N 0 1, by linear_combination hd⟩⟩
    · intro h0
      have e1 : x = 0 := by linear_combination (N 1 1 : ℚ) * h0 - (N 0 1 : ℚ) * hN - x * hd'
      have e2 : y = 0 := by linear_combination (-(N 1 0) : ℚ) * h0 + (N 0 0 : ℚ) * hN - y * hd'
      tauto
    · linear_combination (-(N 0 1) : ℚ) * hN - x * hd'
    · push_cast; linear_combination (N 0 0 : ℚ) * hN - y * hd'
  have hq : ∀ T, qd T x y = k^2 * qd T X Y := by intro T; rw [hx, hy]; simp only [qd]; ring
  rw [hq]
  refine mul_pos (by positivity) ?_
  have hXY : (X : ZMod 2) ≠ 0 ∨ (Y : ZMod 2) ≠ 0 := by
    by_contra hn; push Not at hn
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (Int.cast : ℤ → ZMod 2) huv
    push_cast at this; rw [hn.1, hn.2] at this; simp at this
  have hd := M.det_coe
  rw [Matrix.det_fin_two] at hd
  have hpr : (M 0 0 : ZMod 2) ≠ 0 ∨ (M 1 0 : ZMod 2) ≠ 0 := by
    by_contra hn; push Not at hn
    have := congrArg (Int.cast : ℤ → ZMod 2) hd
    push_cast at this; rw [hn.1, hn.2] at this; simp at this
  have hact : ∀ m n : Ch, Rel m (E1 M) n → ((n.a1 * X + n.a2 * Y : ℤ) : ZMod 2) =
      M 0 0 * X * (M 1 0 * X) + m.a1 * (M 0 0 * X) + m.a2 * Y + m.b1 * (M 1 0 * X) := by
    intro m n hr
    have := (ZMod.intCast_eq_intCast_iff _ _ 2).2 (hr (vv X Y 0 0))
    simp only [qf, E1, e1, act, mk2_11, mk2_12, mk2_21, mk2_22, vv, Sum.elim_inl, Sum.elim_inr] at this
    push_cast at this ⊢
    linear_combination this
  have h1 := hact _ _ l1
  have h2 := hact _ _ l2
  have h3 := hact _ _ l3
  simp only [m1, m2, m3] at h1 h2 h3
  push_cast at h1 h2 h3
  rcases parity _ _ _ _ hpr hXY with h | h | h
  · obtain ⟨k, hk⟩ := odd_of (z := n1.a1 * X + n1.a2 * Y) (by push_cast; rw [h1]; linear_combination h)
    exact (((Pos_th _ _ _ _ hk).p8.left _).left _) i
  · obtain ⟨k, hk⟩ := odd_of (z := n2.a1 * X + n2.a2 * Y) (by push_cast; rw [h2]; linear_combination h)
    exact ((Pos.right _ (Pos_th _ _ _ _ hk).p8).left _) i
  · obtain ⟨k, hk⟩ := odd_of (z := n3.a1 * X + n3.a2 * Y) (by push_cast; rw [h3]; linear_combination h)
    exact (Pos.right _ (Pos_th _ _ _ _ hk).p8) i

def d0 : SpMatrix G ℤ := fromBlocks (mk2 0 1 0 0) (mk2 0 0 (-1) 0) (mk2 0 0 1 0) (mk2 0 1 0 0)

lemma d0_mem : d0 ∈ symplecticGroup G ℤ := by
  rw [d0, sp_iff]; simp

lemma d0_rel : Rel m1 d0 ⟨0, 1, 1, 0⟩ ∧ Rel m2 d0 ⟨0, 0, 1, 1⟩ ∧ Rel m3 d0 ⟨0, 0, 0, 0⟩ := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
  · refine mod2 (k := -(w (.inl p1) * w (.inr p1)) - w (.inr p1)) ?_
    simp only [qf, d0, m1, act, mk2_11, mk2_12, mk2_21, mk2_22]; ring
  · refine mod2 (k := -(w (.inl p1) * w (.inr p1)) - w (.inr p1)) ?_
    simp only [qf, d0, m2, act, mk2_11, mk2_12, mk2_21, mk2_22]; ring
  · refine mod2 (k := -(w (.inl p1) * w (.inr p1))) ?_
    simp only [qf, d0, m3, act, mk2_11, mk2_12, mk2_21, mk2_22]; ring

lemma lead0 : Lead (FF ⟨0, 1, 1, 0⟩ ⟨0, 0, 1, 1⟩ ⟨0, 0, 0, 0⟩) 1 := by
  have := ((Lead_th1 1).p8.mul (Lead_th0 1 1).p8).mul (Lead_th0 0 0).p8
  norm_num at this; exact this

lemma id_mem : (fromBlocks 1 0 0 1 : SpMatrix G ℚ) ∈ symplecticGroup G ℚ := by
  rw [fromBlocks_one]; exact one_mem _

def Exp (j : SpMatrix G ℚ → Square G ℂ → ℂ) (g : SpMatrix G ℚ) (a : Square G ℚ → ℂ) : Prop :=
  ∃ w : ℕ, 0 < w ∧ (g = 1 → w = 8) ∧ (∀ T, a T ≠ 0 → HalfIntegral ((w:ℚ) • T)) ∧
      ∀ Z ∈ siegelSet, HasSum (fun T => a T * exponential T Z) ((factor 24 j g Z)⁻¹ * F0 (mobius g Z))

lemma emb (g : SpMatrix (Fin 1) ℚ) (hg : g ∈ symplecticGroup (Fin 1) ℚ) :
    ∃ (M : SL(2, ℤ)) (A B D : Matrix G G ℚ), fromBlocks A B 0 D ∈ symplecticGroup G ℚ ∧
      embedded (r := 1) g = toQ (E1 M) * fromBlocks A B 0 D ∧ (embedded (r := 1) g = 1 → A = 1) := by
  set a := g (.inl 0) (.inl 0) with ha
  set b := g (.inl 0) (.inr 0) with hb
  set c := g (.inr 0) (.inl 0) with hc
  set d := g (.inr 0) (.inr 0) with hd
  have hdet : a * d - c * b = 1 := by
    rw [← fromBlocks_toBlocks g, SymplecticGroup.fromBlocks_mem_iff] at hg
    have := congrFun (congrFun hg.2.2 0) 0
    simpa [Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] using this
  have he : embedded (r := 1) g = fromBlocks (mk2 a 0 0 1) (mk2 b 0 0 0) (mk2 c 0 0 0) (mk2 d 0 0 1) := by
    rw [embedded, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ext2] <;> simp [ha, hb, hc, hd, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  have hs : embedded (r := 1) g ∈ symplecticGroup G ℚ := by
    rw [he, sp_iff]; refine ⟨by ring, by ring, ⟨by linear_combination hdet, by ring⟩, by ring, by ring⟩
  by_cases h1 : embedded (r := 1) g = 1
  · refine ⟨1, 1, 0, 1, id_mem, ?_, fun _ => rfl⟩
    rw [h1, E1_one, fromBlocks_one, Matrix.mul_one]; ext i j; simp [Matrix.one_apply]
  obtain ⟨M, hM⟩ := red a c
  have H := HH_E1 M
  have hu : toQ (E1 M) * embedded (r := 1) g = fromBlocks (mk2 (M 0 0 * a + M 0 1 * c) 0 0 1)
      (mk2 (M 0 0 * b + M 0 1 * d) 0 0 0) 0 (mk2 (M 1 0 * b + M 1 1 * d) 0 0 1) := by
    rw [he, E1, e1, toQ_blk, fromBlocks_multiply, mk2_zero]
    simp only [mk2_map, mk2_mul, mk2_add, fromBlocks_inj, mk2_inj]
    push_cast; simp [hM]
  refine ⟨M⁻¹, mk2 (M 0 0 * a + M 0 1 * c) 0 0 1, mk2 (M 0 0 * b + M 0 1 * d) 0 0 0,
    mk2 (M 1 0 * b + M 1 1 * d) 0 0 1, ?_, ?_, fun h => absurd h h1⟩
  · rw [← hu]; exact mul_mem (mem_toQ H.2.2.2.2.1) hs
  · rw [← hu, ← Matrix.mul_assoc, ← toQ_mul, H.2.2.2.1]
    have : toQ (1 : SpMatrix G ℤ) = 1 := by ext i j; simp [Matrix.one_apply]
    rw [this, Matrix.one_mul]

lemma toQ_one : toQ (1 : SpMatrix G ℤ) = 1 := by ext i j; simp [Matrix.one_apply]

lemma exists_a (j : SpMatrix G ℚ → Square G ℂ → ℂ) (g : SpMatrix G ℚ) (hg : g ∈ symplecticGroup G ℚ) :
    ∃ a, Exp j g a ∧ ((∃ g1 ∈ symplecticGroup (Fin 1) ℚ, embedded (r := 1) g1 = g) → ∀ T, a T ≠ 0 → T.PosDef) ∧
      (g = toQ d0 → a (mk2 0 0 0 1) ≠ 0) := by
  by_cases h1 : ∃ g1 ∈ symplecticGroup (Fin 1) ℚ, embedded (r := 1) g1 = g
  · obtain ⟨g1, hg1, rfl⟩ := h1
    obtain ⟨M, A, B, D, hp, he, h1⟩ := emb g1 hg1
    have hP := (HH_E1 M).1
    obtain ⟨n1, l1, -⟩ := hP.2 m1
    obtain ⟨n2, l2, -⟩ := hP.2 m2
    obtain ⟨n3, l3, -⟩ := hP.2 m3
    obtain ⟨a, ⟨w, hw, w1, w2, w3⟩, a2, -⟩ := master j hP hp l1 l2 l3
    rw [← he] at w3
    refine ⟨a, ⟨w, hw, fun h => w1 (h1 h), w2, w3⟩, fun _ T hT => ?_, fun h => ?_⟩
    · obtain ⟨i, rfl⟩ := a2 T hT
      have hA := (upper hp).2.2.2.2
      rw [det2] at hA
      rw [pd2]
      have hs := ((psd2 _).1 ((FF n1 n2 n3).psd i)).1
      constructor
      · simp only [Matrix.mul_apply, sum_G, transpose_apply, hs]; ring
      · intro x y hxy
        have := cusp M l1 l2 l3 (A p1 p1 * x + A p1 p2 * y) (A p2 p1 * x + A p2 p2 * y) (by
          by_contra hn; push Not at hn
          have e1 : (A p1 p1 * A p2 p2 - A p1 p2 * A p2 p1) * x = 0 := by linear_combination A p2 p2 * hn.1 - A p1 p2 * hn.2
          have e2 : (A p1 p1 * A p2 p2 - A p1 p2 * A p2 p1) * y = 0 := by linear_combination A p1 p1 * hn.2 - A p2 p1 * hn.1
          have := (mul_eq_zero.1 e1).resolve_left hA
          have := (mul_eq_zero.1 e2).resolve_left hA
          tauto) i
        refine lt_of_lt_of_eq this ?_
        simp only [Matrix.mul_apply, sum_G, transpose_apply, qd]; ring
    · exfalso
      have := congrFun (congrFun h (.inl p2)) (.inl p2)
      rw [embedded, d0, toQ_blk, fromBlocks_apply₁₁, fromBlocks_apply₁₁, fromBlocks_apply₂₂, map_apply, mk2_22] at this
      simp at this
  · by_cases h2 : g = toQ d0
    · obtain ⟨l1, l2, l3⟩ := d0_rel
      obtain ⟨a, ⟨w, hw, w1, w2, w3⟩, -, a3⟩ := master j (PP_all d0_mem) id_mem l1 l2 l3
      rw [fromBlocks_one, Matrix.mul_one, ← h2] at w3
      exact ⟨a, ⟨w, hw, fun _ => w1 rfl, w2, w3⟩, fun h => absurd h h1, fun _ => a3 rfl rfl 1 lead0⟩
    · obtain ⟨γ, δ, H, h0⟩ := decomp g hg
      have hP := H.2.1
      obtain ⟨n1, l1, -⟩ := hP.2 m1
      obtain ⟨n2, l2, -⟩ := hP.2 m2
      obtain ⟨n3, l3, -⟩ := hP.2 m3
      have hp : toQ γ * g ∈ symplecticGroup G ℚ := mul_mem (mem_toQ H.2.2.2.2.1) hg
      have e : toQ γ * g = fromBlocks (toQ γ * g).toBlocks₁₁ (toQ γ * g).toBlocks₁₂ 0 (toQ γ * g).toBlocks₂₂ := by
        conv_lhs => rw [← fromBlocks_toBlocks (toQ γ * g), h0]
      rw [e] at hp
      obtain ⟨a, ⟨w, hw, w1, w2, w3⟩, -, -⟩ := master j hP hp l1 l2 l3
      rw [← e, ← Matrix.mul_assoc, ← toQ_mul, H.2.2.2.1, toQ_one, Matrix.one_mul] at w3
      refine ⟨a, ⟨w, hw, fun h => absurd ⟨1, one_mem _, ?_⟩ h1, w2, w3⟩, fun h => absurd h h1, fun h => absurd h h2⟩
      rw [h, embedded, one_blk, fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ext2] <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

def Gam : Subgroup (symplecticGroup G ℤ) where
  carrier := {γ | Rel m1 (γ : SpMatrix G ℤ) m1 ∧ Rel m2 (γ : SpMatrix G ℤ) m2 ∧ Rel m3 (γ : SpMatrix G ℤ) m3}
  mul_mem' := by
    rintro x y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩ <;> rw [Submonoid.coe_mul, ← mulVec_mulVec]
    · exact (b1 w).trans (a1 _)
    · exact (b2 w).trans (a2 _)
    · exact (b3 w).trans (a3 _)
  one_mem' := by
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩ <;> rw [Submonoid.coe_one, one_mulVec]
  inv_mem' := by
    rintro x ⟨a1, a2, a3⟩
    have e : ∀ w : V, (x : SpMatrix G ℤ) *ᵥ (((x⁻¹ : symplecticGroup G ℤ) : SpMatrix G ℤ) *ᵥ w) = w := by
      intro w; rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
    · have := a1 (((x⁻¹ : symplecticGroup G ℤ) : SpMatrix G ℤ) *ᵥ w); rw [e] at this; exact this.symm
    · have := a2 (((x⁻¹ : symplecticGroup G ℤ) : SpMatrix G ℤ) *ᵥ w); rw [e] at this; exact this.symm
    · have := a3 (((x⁻¹ : symplecticGroup G ℤ) : SpMatrix G ℤ) *ᵥ w); rw [e] at this; exact this.symm

lemma Gam_level : integralSymplectic 8 Gam := by
  intro g hg
  have h : ∀ (w : V) i, ((g : SpMatrix G ℤ) *ᵥ w) i ≡ w i [ZMOD 2] := by
    intro w i
    have : ((g : SpMatrix G ℤ) *ᵥ w) i - w i = ∑ k, ((g : SpMatrix G ℤ) - 1) i k * w k := by
      have : (((g : SpMatrix G ℤ) - 1) *ᵥ w) i = ((g : SpMatrix G ℤ) *ᵥ w) i - w i := by
        rw [sub_mulVec, one_mulVec]; rfl
      rw [← this]; rfl
    refine (Int.modEq_iff_dvd.2 ?_).symm
    rw [this]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ((by norm_num : (2:ℤ) ∣ (8:ℕ)).trans (hg i k)) _
  have H : ∀ m, Rel m (g : SpMatrix G ℤ) m := by
    intro m w
    simp only [qf]
    refine Int.ModEq.symm ?_
    gcongr <;> exact h w _
  exact ⟨H _, H _, H _⟩

lemma F0_law (j : SpMatrix G ℚ → Square G ℂ → ℂ) (g : Gam) (Z : Square G ℂ) (hZ : Z ∈ siegelSet) :
    F0 (mobius (toQ ((g : symplecticGroup G ℤ) : SpMatrix G ℤ)) Z) =
      factor 24 j (toQ ((g : symplecticGroup G ℤ) : SpMatrix G ℤ)) Z * F0 Z := by
  obtain ⟨a1, a2, a3⟩ := g.2
  have hP := PP_all g.1.2
  rw [F0, law_rel hP a1 _ hZ, law_rel hP a2 _ hZ, law_rel hP a3 _ hZ, factor, F0]
  norm_num; ring

end TH

end PartN

section PartAn

open TH OMA.S_arxiv_2407_15222_c2 Complex

namespace TH

lemma an_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : ι → E →L[ℂ] ℂ) (c : ι → ℂ)
    (r : ℝ) (hr : 0 < r) (h : Summable fun i => ‖c i‖ * Real.exp (r * ‖l i‖)) :
    AnalyticAt ℂ (fun w => ∑' i, c i * cexp (l i w)) 0 := by
  let P : ι → (n : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ := fun i n =>
    (c i * ((n.factorial : ℂ)⁻¹)) • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap (fun _ => l i)
  have hP : ∀ i n, ‖P i n‖ * r^n ≤ ‖c i‖ * ((r * ‖l i‖)^n / n.factorial) := by
    intro i n
    have h1 : ‖P i n‖ ≤ ‖c i‖ * (n.factorial:ℝ)⁻¹ * ‖l i‖^n := by
      rw [show P i n = _ from rfl, norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp
    calc _ ≤ ‖c i‖ * (n.factorial:ℝ)⁻¹ * ‖l i‖^n * r^n := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hE : ∀ i n, ‖c i‖ * ((r * ‖l i‖)^n / n.factorial) ≤ ‖c i‖ * Real.exp (r * ‖l i‖) := by
    intro i n
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := Real.sum_le_exp_of_nonneg (x := r * ‖l i‖) (by positivity) (n+1)
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun k => (r * ‖l i‖)^k / (k.factorial:ℝ)) (fun k _ => by positivity) (Finset.self_mem_range_succ n)
  have hPs : ∀ n, Summable fun i => ‖P i n‖ := by
    intro n
    have : Summable fun i => ‖P i n‖ * r^n :=
      Summable.of_nonneg_of_le (fun i => by positivity) (fun i => (hP i n).trans (hE i n)) h
    exact (summable_mul_right_iff (pow_pos hr n).ne').1 this
  let p : FormalMultilinearSeries ℂ E ℂ := fun n => ∑' i, P i n
  have hball : HasFPowerSeriesOnBall (fun w => ∑' i, c i * cexp (l i w)) p 0 (ENNReal.ofReal r) := by
    refine ⟨?_, by simpa using hr, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound p (∑' i, ‖c i‖ * Real.exp (r * ‖l i‖)) (r := r.toNNReal) ?_
      · intro n
        rw [Real.coe_toNNReal _ hr.le]
        have : ‖p n‖ ≤ ∑' i, ‖P i n‖ := norm_tsum_le_tsum_norm (hPs n)
        calc ‖p n‖ * r^n ≤ (∑' i, ‖P i n‖) * r^n := by gcongr
          _ = ∑' i, ‖P i n‖ * r^n := tsum_mul_right.symm
          _ ≤ _ := Summable.tsum_le_tsum (fun i => (hP i n).trans (hE i n)) ((hPs n).mul_right _) h
    · intro y hy
      have hy' : ‖y‖ < r := by simpa [ENNReal.ofReal_lt_ofReal_iff hr, edist_zero_right, ← ofReal_norm] using hy
      rw [zero_add]
      have hval : ∀ i n, P i n (fun _ => y) = c i * ((l i y)^n / n.factorial) := by
        intro i n; simp [P]; ring
      have hsum : Summable fun x : ι × ℕ => c x.1 * ((l x.1 y)^x.2 / x.2.factorial) := by
        have hb : ∀ i n, ‖c i * ((l i y)^n / n.factorial)‖ ≤ ‖c i‖ * ((r * ‖l i‖)^n / n.factorial) := by
          intro i n
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have : ‖l i y‖ ≤ r * ‖l i‖ := ((l i).le_opNorm y).trans (by nlinarith [norm_nonneg (l i)])
          gcongr
        refine Summable.of_norm_bounded (g := fun x : ι × ℕ => ‖c x.1‖ * ((r * ‖l x.1‖)^x.2 / x.2.factorial)) ?_ (fun x => hb _ _)
        rw [summable_prod_of_nonneg (fun x => by positivity)]
        have e : ∀ i, HasSum (fun n : ℕ => ‖c i‖ * ((r * ‖l i‖)^n / (n.factorial:ℝ))) (‖c i‖ * Real.exp (r * ‖l i‖)) := by
          intro i; rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (r * ‖l i‖)).mul_left _
        exact ⟨fun i => (e i).summable, h.congr fun i => (e i).tsum_eq.symm⟩
      have e : ∀ i, HasSum (fun n : ℕ => c i * ((l i y)^n / (n.factorial:ℂ))) (c i * cexp (l i y)) := by
        intro i; rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp (l i y)).mul_left _
      have h1 := hsum.hasSum
      have h2 := h1.prod_fiberwise e
      rw [h2.tsum_eq]
      have h3 := (Equiv.hasSum_iff (Equiv.prodComm ℕ ι)).2 h1
      refine h3.prod_fiberwise (fun n => ?_)
      have h4 : (p n) (fun _ => y) = ∑' i, P i n (fun _ => y) :=
        ContinuousMultilinearMap.tsum_eval (hPs n).of_norm _
      rw [h4, tsum_congr fun i => hval i n]
      exact (h3.summable.prod_factor n).hasSum
  exact hball.analyticAt

end TH

end PartAn

section PartK

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex
open scoped Matrix.Norms.Elementwise

namespace TH

/-- analyticity -/
lemma dom_margin {t1 z t2 : ℂ} (h : Dom t1 z t2) (a1 a2 b1 b2 : ℤ) : ∃ r : ℝ, 0 < r ∧
    Summable fun n : ℤ × ℤ => ‖ex a1 a2 b1 b2 t1 z t2 n‖ *
      Real.exp (r * (4 * Real.pi * (((n.1:ℝ) + a1/2)^2 + ((n.2:ℝ) + a2/2)^2))) := by
  obtain ⟨c, hc, H⟩ := dom_bound h
  refine ⟨c/8, by positivity, Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (sum2 (half_pos hc) a1 a2)⟩
  rw [norm_ex, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := H ((n.1:ℝ) + a1/2) ((n.2:ℝ) + a2/2)
  nlinarith [Real.pi_pos]

abbrev Dl (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

noncomputable def ell (x y : ℝ) : Dl (Square G ℂ) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun W => Real.pi * I * (x^2 * W p1 p1 + x * y * (W p1 p2 + W p2 p1) + y^2 * W p2 p2)
    map_add' := fun U W => by simp; ring
    map_smul' := fun k W => by simp; ring }

lemma ell_apply (x y : ℝ) (W : Square G ℂ) : ell x y W =
    Real.pi * I * (x^2 * W p1 p1 + x * y * (W p1 p2 + W p2 p1) + y^2 * W p2 p2) := rfl

lemma ell_norm (x y : ℝ) : ‖ell x y‖ ≤ 4 * Real.pi * (x^2 + y^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  rw [ell_apply, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  have h : ∀ i j, ‖W i j‖ ≤ ‖W‖ := fun i j => Matrix.norm_entry_le_entrywise_sup_norm W
  have h1 : ‖(x^2 * W p1 p1 + x * y * (W p1 p2 + W p2 p1) + y^2 * W p2 p2 : ℂ)‖ ≤
      x^2 * ‖W‖ + |x| * |y| * (‖W‖ + ‖W‖) + y^2 * ‖W‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; gcongr; exact h _ _
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr; exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; gcongr; exact h _ _
  have h2 : |x| * |y| ≤ (x^2 + y^2)/2 := by
    have := sq_nonneg (|x| - |y|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
  have h3 : x^2 * ‖W‖ + |x| * |y| * (‖W‖ + ‖W‖) + y^2 * ‖W‖ ≤ 4 * (x^2 + y^2) * ‖W‖ := by
    have := mul_le_mul_of_nonneg_right h2 (norm_nonneg W)
    nlinarith [norm_nonneg W, mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (norm_nonneg W)]
  calc _ ≤ Real.pi * (4 * (x^2 + y^2) * ‖W‖) := by
        exact mul_le_mul_of_nonneg_left (h1.trans h3) Real.pi_pos.le
    _ = _ := by ring

lemma fth_an (m : Ch) : AnalyticOnNhd ℂ (fth m) siegelSet := by
  intro Z hZ
  obtain ⟨t1, z, t2, h, rfl⟩ := (S_iff Z).1 hZ
  obtain ⟨r, hr, hs⟩ := dom_margin h m.a1 m.a2 m.b1 m.b2
  have key := an_sum (fun n : ℤ × ℤ => ell ((n.1:ℝ) + m.a1/2) ((n.2:ℝ) + m.a2/2))
    (ex m.a1 m.a2 m.b1 m.b2 t1 z t2) r hr
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => by
      have := ell_norm ((n.1:ℝ) + m.a1/2) ((n.2:ℝ) + m.a2/2)
      gcongr) hs)
  have h2 : AnalyticAt ℂ (fun W : Square G ℂ => W - mk2 t1 z z t2) (mk2 t1 z z t2) := by fun_prop
  have h3 := AnalyticAt.fun_comp (g := fun w => ∑' i : ℤ × ℤ, ex m.a1 m.a2 m.b1 m.b2 t1 z t2 i *
    cexp (ell ((i.1:ℝ) + m.a1/2) ((i.2:ℝ) + m.a2/2) w)) (by rw [sub_self]; exact key) h2
  refine h3.congr (Filter.Eventually.of_forall fun W => ?_)
  simp only [fth, th]
  refine tsum_congr fun n => ?_
  rw [ex, ex, ← Complex.exp_add]; congr 1
  rw [ell_apply]; simp only [Matrix.sub_apply, mk2_11, mk2_12, mk2_21, mk2_22]; push_cast; ring

lemma fth_pow (m : Ch) (Z : Square G ℂ) : Th m Z = fth m Z ^ 8 := rfl

lemma Th_an (m : Ch) : AnalyticOnNhd ℂ (Th m) siegelSet := fun Z hZ => (fth_an m Z hZ).pow 8

end TH

end PartK

open Matrix TH OMA.S_arxiv_2407_15222_c2 Complex
open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222_c2.main) := by
  intro H
  let j : SpMatrix G ℚ → Square G ℂ → ℂ := fun _ _ => 1
  choose! a ha using exists_a j
  have hm : IsModularForm 8 24 Gam j F0 a := by
    refine ⟨fun h => absurd h (by norm_num), ?_, ?_, ?_⟩
    · intro Z hZ
      exact ((Th_an m1 Z hZ).mul (Th_an m2 Z hZ)).mul (Th_an m3 Z hZ)
    · intro g Z hZ; exact F0_law j g Z hZ
    · intro g hg; exact (ha g hg).1
  have hc := H 1 1 8 24 one_pos one_pos (by norm_num) (by norm_num) Gam Gam_level j F0 a hm
    ⟨∅, fun M _ _ g hg T _ hT => (ha _ (by
      obtain ⟨M, A, B, D, hp, he, -⟩ := emb g hg
      rw [he]; exact mul_mem (mem_toQ (HH_E1 M).2.2.2.2.1) hp)).2.1 ⟨g, hg, rfl⟩ T hT⟩
  have h1 := hc (toQ d0) (mem_toQ d0_mem) _ ((ha _ (mem_toQ d0_mem)).2.2 rfl)
  have := ((pd2 _).1 h1).2 1 0 (by simp)
  simp at this
