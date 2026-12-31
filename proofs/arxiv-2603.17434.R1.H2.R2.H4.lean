import OMAReductions.R_arxiv_2603_17434_R1_H2_R2
import Mathlib

-- Credit: @Qwert-ly

namespace LucasExclusion
open Polynomial.Chebyshev

/- Let u = h + √(h²-1) with x = 2h, c = u². If S_d(x²-2) = z², then
   (X, Y) = (c^(d+1), u^d z) solves X² - (c²-1)Y² = 1 in ℤ[u].
   Descent makes it a Chebyshev-Pell power (T_n(c), U_{n-1}(c)). Applying both
   real embeddings gives T_n(a) T_n(b) = 1 with ab = 1, and that product is the
   first coefficient A n of T_n(1+√-D). Parity rules out n ≥ 2. -/

private noncomputable def A (D : ℤ) (n : ℕ) := ((T (ℤ√(-D)) n).eval ⟨1,1⟩).re
private noncomputable def B (D : ℤ) (n : ℕ) := ((T (ℤ√(-D)) n).eval ⟨1,1⟩).im

private theorem law (D : ℤ) {m n d : ℕ} (h : m = d+n) :
    A D (m+n) + A D d = 2*A D m*A D n - 2*D*B D m*B D n ∧
    B D (m+n) + B D d = 2*A D m*B D n + 2*B D m*A D n := by
  have k := congrArg (Polynomial.eval (⟨1,1⟩ : ℤ√(-D))) (T_mul_T _ m n)
  have e (j : ℕ) : (T (ℤ√(-D)) j).eval ⟨1,1⟩ = ⟨A D j, B D j⟩ := rfl
  rw [show (m:ℤ) - n = d by omega, ← Nat.cast_add, two_mul] at k
  simp only [Polynomial.eval_mul, Polynomial.eval_add, add_mul, e, Zsqrtd.ext_iff,
    Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul] at k
  exact ⟨by linear_combination -k.1, by linear_combination -k.2⟩

private theorem dbl (D : ℤ) (n : ℕ) :
    A D (2*n) = 2*(A D n)^2 - 2*D*(B D n)^2 - 1 ∧ B D (2*n) = 4 * A D n * B D n := by
  have h := law D (show n = 0+n by omega)
  have a0 : A D 0 = 1 ∧ B D 0 = 0 := by simp [A, B]
  rw [a0.1, a0.2, ← two_mul] at h
  exact ⟨by linear_combination h.1, by linear_combination h.2⟩

private theorem adj (D : ℤ) (m n : ℕ) (h : m = n+1 ∨ n = m+1) :
    A D (m+n) = 2*A D m*A D n - 2*D*B D m*B D n - 1 := by
  have a1 : A D 1 = 1 := by simp [A]
  rcases h with h | h
  · linear_combination (law D (show m = 1+n by omega)).1 - a1
  · rw [add_comm]
    linear_combination (law D (show n = 1+m by omega)).1 - a1

-- Basic congruences from the linear recurrence.
private theorem basic (D : ℤ) (n : ℕ) :
    2*D ∣ A D n - 1 ∧ B D n % 2 = (n : ℤ) % 2 ∧
    (n % 2 = 1 → 4*D ∣ A D n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, B]
  | one => simp [A, B]
  | more n h k =>
    have hh := law D (show n+1 = n+1 from rfl)
    have a1 : A D 1 = 1 ∧ B D 1 = 1 := by simp [A, B]
    rw [a1.1, a1.2] at hh
    have hA : A D (n+2) = 2*A D (n+1) - 2*D*B D (n+1) - A D n := by linear_combination hh.1
    have hB : B D (n+2) = 2*B D (n+1) + 2*A D (n+1) - B D n := by linear_combination hh.2
    obtain ⟨u, hu⟩ := h.1
    obtain ⟨v, hv⟩ := k.1
    rw [hA, hB]
    refine ⟨⟨2*v - B D (n+1) - u, ?_⟩, by have := h.2.1; omega, ?_⟩
    · linear_combination 2*hv - hu
    · intro hn
      obtain ⟨w, hw⟩ := h.2.2 (by omega)
      obtain ⟨z, hz⟩ : (2 : ℤ) ∣ B D (n+1) := by have := k.2.1; omega
      refine ⟨v - z - w, ?_⟩
      rw [hz]
      linear_combination 2*hv - hw

-- For n = 2*r*m with m odd and r a power of two, keep the exact
-- power of two in A(n)-1 and in A(2n±1)-1 after removing D.
-- The neighboring odd indices are needed for the next doubling.
private def Sharp (D : ℤ) (n : ℕ) (r : ℤ) : Prop :=
  (∃ k : ℤ, Odd k ∧ A D n = 1 + 2*D*r^2*k) ∧
  (∃ l : ℤ, B D n = 4*r^2*l) ∧
  ∀ j : ℕ, (j = 2*n+1 ∨ 2*n = j+1) →
    ∃ k : ℤ, Odd k ∧ A D j = 1 + 4*D*r*k

private theorem sharp_start (D : ℤ) (m : ℕ) (hm : m%2 = 1) :
    Sharp D (2*m) 1 := by
  obtain ⟨u, hu⟩ := (basic D m).2.2 hm
  have hb := (basic D m).2.1
  have ho : Odd (B D m) := Int.odd_iff.mpr (by omega)
  have ha : A D m = 1 + 4*D*u := by omega
  let k := 8*u + 16*D*u^2 - (B D m)^2
  have hk : Odd k := by
    have := Int.odd_iff.mp (ho.pow (n := 2))
    apply Int.odd_iff.mpr
    dsimp [k]
    rw [mul_assoc (16 : ℤ)]
    omega
  have he : A D (2*m) = 1 + 2*D*1^2*k := by
    rw [(dbl D m).1, ha]
    dsimp [k]
    ring
  refine ⟨⟨k, hk, he⟩, ⟨A D m * B D m, by rw [(dbl D m).2]; ring⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*m = i+1 ∨ i = 2*m+1) ∧ j = 2*m+i :=
    ⟨j-2*m, by omega, by omega⟩
  obtain ⟨v, hv⟩ := (basic D i).2.2 (by omega)
  have hav : A D i = 1 + 4*D*v := by omega
  refine ⟨k + 2*(v + 2*D*k*v - A D m * B D m * B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    omega
  · rw [hji, adj D _ _ hi, he, hav, (dbl D m).2]
    ring

private theorem sharp_step {D r : ℤ} (hD : Even D)
    {n : ℕ} (h : Sharp D n r) : Sharp D (2*n) (2*r) := by
  obtain ⟨⟨k, hk, ha⟩, ⟨l, hb⟩, hn⟩ := h
  let t := k + D*r^2*k^2 - 4*r^2*l^2
  have ht : Odd t := by
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp hD
    have := Int.odd_iff.mp hk
    apply Int.odd_iff.mpr
    dsimp [t]
    rw [hu, mul_assoc (2 : ℤ), mul_assoc (2 : ℤ), mul_assoc (4 : ℤ)]
    omega
  have he : A D (2*n) = 1 + 2*D*(2*r)^2*t := by
    rw [(dbl D n).1, ha, hb]
    dsimp [t]
    ring
  have hf : B D (2*n) = 4*(2*r)^2*(A D n*l) := by
    rw [(dbl D n).2, hb]
    ring
  refine ⟨⟨t, ht, he⟩, ⟨_, hf⟩, ?_⟩
  intro j hj
  obtain ⟨i, hi, hji⟩ : ∃ i : ℕ, (2*n = i+1 ∨ i = 2*n+1) ∧ j = 2*n+i :=
    ⟨j-2*n, by omega, by omega⟩
  obtain ⟨v, hv, hav⟩ := hn i (by omega)
  refine ⟨v + 2*(r*t + 4*D*r^2*t*v - 2*r*A D n*l*B D i), ?_, ?_⟩
  · have := Int.odd_iff.mp hv
    apply Int.odd_iff.mpr
    omega
  · rw [hji, adj D _ _ hi, he, hav, hf]
    ring

private theorem sharp_even {D : ℤ} (hD : Even D)
    (m : ℕ) (hm : 0 < m) : ∃ r : ℤ, 0 < r ∧ Sharp D (2*m) r := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp he
      obtain ⟨r, hr, hs⟩ := ih u (by omega) (by omega)
      rw [hu]
      exact ⟨2*r, by omega, sharp_step hD hs⟩
    · exact ⟨1, by decide, sharp_start D m (Nat.odd_iff.mp ho)⟩

private theorem norm_ne {D : ℤ} (hD : Even D) (hd : 0 < D)
    (n : ℕ) (hn : 2 ≤ n) : A D n ≠ 1 := by
  intro h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp he
    obtain ⟨r, hr, ⟨k, hk, ha⟩, _⟩ := sharp_even hD m (by omega)
    have hz : 2*D*r^2*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega
  · have := Nat.odd_iff.mp ho
    obtain ⟨m, hm, hj⟩ : ∃ m : ℕ, 0 < m ∧ (n = 2*(2*m)+1 ∨ 2*(2*m) = n+1) :=
      ⟨(n+1)/4, by omega, by omega⟩
    obtain ⟨r, hr, _, _, hs⟩ := sharp_even hD m hm
    obtain ⟨k, hk, ha⟩ := hs n hj
    have hz : 4*D*r*k = 0 := by omega
    have h0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    have := Int.odd_iff.mp hk
    omega

-- A n is the product of T_n in the two real embeddings, by the cosine formulas.
private theorem q_eval {a b : ℝ} {D : ℤ} (hab : a*b = 1)
    (hD : (D : ℝ) = -(a^2-1)*(b^2-1)) (n : ℕ) :
    (A D n : ℝ) = (T ℝ n).eval a * (T ℝ n).eval b := by
  obtain ⟨α, hα⟩ := Complex.cos_surjective a
  obtain ⟨β, hβ⟩ := Complex.cos_surjective b
  have key (s : ℂ) (hs : s*s = (-D : ℤ)) : (T ℂ n).eval (1+s) = A D n + B D n * s := by
    have h := Polynomial.eval_map_apply (f := Zsqrtd.lift ⟨s, hs⟩) (p := T _ n) ⟨1,1⟩
    simpa [A, B, map_T, Zsqrtd.lift_apply_apply] using h
  have hs : (Complex.sin α * Complex.sin β) * (Complex.sin α * Complex.sin β) = (-D : ℤ) := by
    have h : (D : ℂ) = -(a^2-1)*(b^2-1) := by exact_mod_cast hD
    rw [mul_mul_mul_comm, ← sq, ← sq, Complex.sin_sq, Complex.sin_sq, hα, hβ]
    push_cast
    rw [h]
    ring
  have h1 := key _ hs
  have h2 := key (-(Complex.sin α * Complex.sin β)) (by rwa [neg_mul_neg])
  have e : (a:ℂ)*b = 1 := by exact_mod_cast hab
  rw [show 1 + Complex.sin α * Complex.sin β = Complex.cos (α-β) by rw [Complex.cos_sub, hα, hβ, e],
    T_complex_cos, mul_sub, Complex.cos_sub] at h1
  rw [show 1 + -(Complex.sin α * Complex.sin β) = Complex.cos (α+β) by
    rw [Complex.cos_add, hα, hβ, e, sub_eq_add_neg], T_complex_cos, mul_add, Complex.cos_add] at h2
  rw [← Complex.ofReal_inj]
  push_cast
  rw [← hα, ← hβ, T_complex_cos, T_complex_cos]
  linear_combination -(h1+h2)/2

private theorem reduce_step {a X Y : ℝ} (ha : 2 ≤ a) (hx : 0 < X)
    (hy : 1 ≤ Y) (he : X^2 - (a^2-1)*Y^2 = 1) :
    0 < a*X - (a^2-1)*Y ∧ 0 ≤ a*Y-X ∧ a*X - (a^2-1)*Y ≤ X-1 := by
  have hd : 0 < a^2-1 := by nlinarith
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < Y := by linarith
  have h1 : X ≤ a*Y := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [show 1 ≤ Y^2 by nlinarith]
  have h2 : 0 < a*X - (a^2-1)*Y := by
    have hh : (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y) = X^2 + (a^2-1) := by
      linear_combination (a^2-1)*he
    exact pos_of_mul_pos_left (by rw [hh]; positivity : 0 < (a*X - (a^2-1)*Y)*(a*X + (a^2-1)*Y))
      (by positivity : 0 ≤ a*X + (a^2-1)*Y)
  refine ⟨h2, sub_nonneg.mpr h1, ?_⟩
  have h3 : 1 ≤ (a+1)*Y-X := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ a-1)]

private theorem descent {e : ℤ} (f g : ℤ√e →+* ℝ) {r : ℝ} (hr : 3/2 ≤ r)
    (hf : ∀ z, f z = z.re + z.im*r) (hg : ∀ z, g z = z.re - z.im*r) {c : ℤ√e}
    (ha : 2 ≤ f c) (hb : (g c)^2 ≤ 1/2) (N : ℕ) (z w : ℤ√e) (hx : 0 < f z) (hy : 0 ≤ f w)
    (he : z^2 - (c^2-1)*w^2 = 1) (hN : f z < N) :
    ∃ n : ℕ, (T _ n).eval c = z ∧ (U _ ((n:ℤ)-1)).eval c = w := by
  induction N generalizing z w with
  | zero => simp at hN; linarith
  | succ N ih =>
    have hF := congrArg f he
    simp at hF
    rcases lt_or_ge (f w) 1 with h | h
    · have hG := congrArg g he
      simp at hG
      have small (v : ℤ√e) (h1 : -3 < f v - g v) (h2 : f v - g v < 3) : v.im = 0 := by
        rw [hf, hg] at h1 h2
        have : |(v.im : ℝ)| * (2*r) < 3 := by
          rw [← abs_of_pos (by linarith : 0 < 2*r), ← abs_mul, abs_lt]
          constructor <;> linarith
        by_contra h
        have : (1:ℝ) ≤ |(v.im : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith
      have hy' : (g w)^2 ≤ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (g w)), sq_nonneg (g z)]
      have wi := small w (by nlinarith) (by nlinarith)
      have w0 : w.re = 0 := by
        rw [hf, wi] at h hy
        simp at h hy
        norm_cast at h hy
        omega
      obtain rfl : w = 0 := Zsqrtd.ext w0 wi
      simp at hF hG
      have x1 : f z = 1 := hF.resolve_right (by linarith)
      have zi : z.im = 0 := by rcases hG with h | h <;> exact small z (by linarith) (by linarith)
      obtain rfl : z = 1 := Zsqrtd.ext (by rw [hf, zi] at x1; simpa using x1) zi
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := reduce_step ha hx h hF
      obtain ⟨n, hn, hn'⟩ := ih (c*z - (c^2-1)*w) (c*w - z) (by simpa using h1) (by simpa using h2)
        (by linear_combination he) (by simp; push_cast at hN; linarith)
      have k1 := congrArg (Polynomial.eval c) (T_eq_X_mul_T_sub_pol_U (ℤ√e) (n-1))
      have k2 := congrArg (Polynomial.eval c) (U_eq_X_mul_U_add_T (ℤ√e) (n-1))
      rw [show (n:ℤ)-1+2 = n+1 by ring, sub_add_cancel] at k1
      rw [sub_add_cancel] at k2
      simp [hn, hn'] at k1 k2
      refine ⟨n+1, ?_, ?_⟩
      · rw [Nat.cast_add_one, k1]
        ring
      · rw [Nat.cast_add_one, add_sub_cancel_right, k2]
        ring

-- Multiplying the Chebyshev recurrence by the appropriate power removes
-- the inverse root from its coefficient.
private theorem lucas {R : Type*} [CommRing R] {a t : R} (ht : t*a = a^2+1) (d : ℕ) :
    (a^(d+1))^2 - (a^2-1) * a^d * (S R d).eval t = 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, S_one, Polynomial.eval_X, pow_one]
    linear_combination -(a^2-1)*ht
  | more d h k =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, S_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, pow_succ] at h k ⊢
    linear_combination (a^2+1)*k - a^2*h -
      (a^2-1)*a^d*a*(S R (d+1)).eval t * ht

private theorem finish {x : ℤ} (hx : 3 ≤ x) (he : Even x) (d : ℕ) (hd : 4 ≤ d)
    (z : ℤ) (hz : (S ℤ (d : ℤ)).eval (x^2-2) = z*z) : False := by
  obtain ⟨h, rfl⟩ := he
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
  let e := h^2-1
  have he : (e : ℝ) = (h : ℝ)^2-1 := by simp [e]
  let r := Real.sqrt e
  have hr : r*r = e := Real.mul_self_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 3/2 ≤ r := by nlinarith
  have hrh : r < h := by nlinarith
  let f : ℤ√e →+* ℝ := Zsqrtd.lift ⟨r, hr⟩
  let g : ℤ√e →+* ℝ := Zsqrtd.lift ⟨-r, (neg_mul_neg r r).trans hr⟩
  have hg (v : ℤ√e) : g v = v.re - v.im*r := by simp [g, sub_eq_add_neg]
  let u : ℤ√e := ⟨h, 1⟩
  let v : ℤ√e := ⟨h, -1⟩
  have huv : u*v = 1 := by
    ext <;> simp [u, v, e] <;> ring
  have hsum : ((h+h : ℤ) : ℤ√e) = u+v := by
    ext <;> simp [u, v]
  have fu : f u = h+r := by simp [f, u]
  have gu : g u = h-r := by simp [hg, u]
  let c := u^2
  have hab : f c * g c = 1 := by
    simp only [c, map_pow, fu, gu, ← mul_pow]
    rw [show (h+r : ℝ)*(h-r) = 1 by linear_combination -hr - he, one_pow]
  have ha : 2 ≤ f c := by
    simp only [c, map_pow, fu]
    nlinarith
  have hb : (g c)^2 ≤ 1/2 := by
    have : g c ≤ 1/2 := by nlinarith
    have : 0 ≤ g c := by
      simp only [c, map_pow]
      positivity
    nlinarith
  let D := ((h+h)^2-2)^2-4
  have hD : (D : ℝ) = -((f c)^2-1)*((g c)^2-1) := by
    have : f c + g c = (h+h : ℝ)^2-2 := by
      simp only [c, map_pow, fu, gu]
      linear_combination 2*hr + 2*he
    dsimp [D]
    push_cast
    rw [← this]
    linear_combination (f c * g c+3)*hab
  have heD : Even D := ⟨8*h^4 - 8*h^2, by ring⟩
  have hdD : 0 < D := by
    have : 2 ≤ h := by omega
    have : 14 ≤ (h+h)^2-2 := by nlinarith
    dsimp [D]
    nlinarith
  have hS := Polynomial.eval_map_apply (f := Int.castRingHom (ℤ√e)) (p := S ℤ d) ((h+h)^2-2)
  rw [map_S, hz] at hS
  simp only [eq_intCast, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, hsum] at hS
  have E : (c^(d+1))^2 - (c^2-1)*(u^d * (|z| : ℤ))^2 = 1 := by
    rw [mul_pow, pow_right_comm u d, ← Int.cast_pow, sq_abs, sq z, Int.cast_mul, ← hS, ← mul_assoc]
    have ht : ((u+v)^2-2) * u^2 = (u^2)^2+1 := by
      linear_combination (2*u^2 + u*v + 1) * huv
    exact lucas ht d
  obtain ⟨N, hN⟩ := exists_nat_gt (f (c^(d+1)))
  obtain ⟨n, hn, -⟩ := descent f g hr1 (fun _ => rfl) hg ha hb N _ _
    (by rw [map_pow]; exact pow_pos (by linarith) _)
    (by rw [map_mul, map_pow, map_intCast, fu]; positivity) E hN
  have key (φ : ℤ√e →+* ℝ) : (T ℝ n).eval (φ c) = (φ c)^(d+1) := by
    rw [← map_T φ, Polynomial.eval_map_apply, hn, map_pow]
  have hnorm : A D n = 1 := by
    have h1 := q_eval hab hD n
    rw [key f, key g, ← mul_pow, hab, one_pow] at h1
    exact_mod_cast h1
  have hbig : f c < (f c)^(d+1) := by
    simpa using pow_lt_pow_right₀ (by linarith : 1 < f c) (by omega : 1 < d+1)
  refine norm_ne heD hdD n ?_ hnorm
  by_contra! h
  have := key f
  interval_cases n <;> simp at this <;> linarith

end LucasExclusion

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R2.H4 := by
  intro x d hx he hd h
  obtain ⟨z, hz⟩ := h
  exact LucasExclusion.finish (by omega : (3 : ℤ) ≤ x) he d hd z hz
