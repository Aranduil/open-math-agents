import OMAReductions.R_mo_243741_R1

-- Step mo-243741.R1.H1: hypothesis H1 of reduction mo-243741.R1
-- Credit: @para1lel
-- Proves H1 by deriving False for every nonpointed rank-4 simple integral
-- fusion ring of Frobenius type (following the determinant-vanishing method
-- of Dong-Palcoux-Plessis, arXiv:2610.22000, formalized elementarily via
-- explicit integer polynomial identities for the 4x4 adjugate).

namespace OMA.P_mo_243741_R1_H1

open Finset OMA.S_mo_243741 OMA.R_mo_243741_R1

private lemma pos_pair {a b c u p r : ℕ} (ha : 1 < a)
    (h : a * a = 1 + u * a + p * b + r * c) : 0 < p ∨ 0 < r := by
  by_contra! hc
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
  rcases lt_or_ge u a with h' | h' <;> nlinarith

private lemma det_vanish {a b c u p q r s n : ℕ}
    (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (hqa : q < a) (hsa : s < a)
    (hE1 : a * a = 1 + u * a + p * b + r * c)
    (hE2 : a * b = p * a + q * b + n * c)
    (hE3 : a * c = r * a + n * b + s * c)
    (hdvd : a ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2) :
    n ^ 2 = q * s := by
  have hpr := pos_pair ha hE1
  have ha0 : 0 < a := by omega
  zify at *
  let c1 : ℤ := (a - q) * (a - s) - n ^ 2
  let c2 : ℤ := (a - s) * p + n * r
  let c3 : ℤ := n * p + (a - q) * r
  -- cofactor of the unit entry of a - N_x
  let B : ℤ := (a - u) * c1 - p * c2 - r * c3
  have hc1b : c1 * b = a * c2 := by
    dsimp only [c1, c2]; linear_combination (a - s) * hE2 + n * hE3
  have hc1c : c1 * c = a * c3 := by
    dsimp only [c1, c3]; linear_combination n * hE2 + (a - q) * hE3
  have hc1 : 0 < c1 := by
    rcases eq_or_ne (n : ℤ) 0 with h | h
    · dsimp only [c1]; rw [h]; nlinarith only [hqa, hsa]
    · have hn : (0 : ℤ) < n := by omega
      refine pos_of_mul_pos_left (b := (b : ℤ) * c) ?_ (by positivity)
      rw [show c1 * (b * c) = p * r * a ^ 2 + p * n * a * b + r * n * a * c by
        linear_combination c * hc1b + a * p * hE3]
      rcases hpr with h | h <;> positivity
  have hdet : a * B - c1 = 0 := by
    dsimp only [B]; linear_combination c1 * hE1 + p * hc1b + r * hc1c
  have hB : 0 < B := pos_of_mul_pos_right (show (0 : ℤ) < a * B by linarith) (by positivity)
  have hBb : B * b = c2 := by
    apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega)
    linear_combination b * hdet + hc1b
  have hBc : B * c = c3 := by
    apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega)
    linear_combination c * hdet + hc1c
  -- Jacobi identities for the diagonal adjugate entries
  let K2 : ℤ := (a - u) * (a - s) - r ^ 2
  let K3 : ℤ := (a - u) * (a - q) - p ^ 2
  have h2 : a * K2 - a + s = b ^ 2 * B := by
    apply mul_left_cancel₀ hB.ne'
    linear_combination (norm := (dsimp only [B, c1, c2, c3, K2]; ring)) K2 * hdet - (c2 + B * b) * hBb
  have h3 : a * K3 - a + q = c ^ 2 * B := by
    apply mul_left_cancel₀ hB.ne'
    linear_combination (norm := (dsimp only [B, c1, c2, c3, K3]; ring)) K3 * hdet - (c3 + B * c) * hBc
  have hQ : (a : ℤ) ∣ B - a + q + s := by
    rw [show B - a + q + s = B * (1 + a ^ 2 + b ^ 2 + c ^ 2) - a * (c1 + K2 + K3 - 1) by
      linear_combination h2 + h3 - (a : ℤ) * hdet]
    exact dvd_sub (hdvd.mul_left _) (dvd_mul_right _ _)
  have hsq : (a : ℤ) ^ 2 ∣ n ^ 2 - q * s := by
    rw [show (n : ℤ) ^ 2 - q * s = -(a * (B - a + q + s)) by
      linear_combination (norm := (dsimp only [c1]; ring)) hdet, sq]
    exact (mul_dvd_mul_left _ hQ).neg_right
  have hq0 := Int.natCast_nonneg q
  have hs0 := Int.natCast_nonneg s
  refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hsq (abs_lt.mpr ⟨?_, ?_⟩))
  · nlinarith only [mul_lt_mul'' hqa hsa hq0 hs0, sq_nonneg (n : ℤ)]
  · have : 0 < ((a : ℤ) - q) * (a - s) - n ^ 2 := hc1
    nlinarith only [this, hqa, hsa, hq0, hs0]

private lemma coprime_of_quad {p q u v : ℕ}
    (h : p * v + q * u + 1 = p ^ 2 + q ^ 2) : Nat.Coprime p q :=
  Nat.coprime_of_dvd' fun _ _ hp hq =>
    (Nat.dvd_add_right (dvd_add (hp.mul_right v) (hq.mul_right u))).mp
      (h ▸ dvd_add (dvd_pow hp two_ne_zero) (dvd_pow hq two_ne_zero))

private lemma no_solution {a b c u v w p q r s t m n : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (b1 : q < a) (b2 : s < a) (b3 : p < b) (b4 : m < b) (b5 : r < c) (b6 : t < c)
    (e1 : a * a = 1 + u * a + p * b + r * c)
    (e2 : b * b = 1 + q * a + v * b + t * c)
    (e3 : c * c = 1 + s * a + m * b + w * c)
    (e4 : a * b = p * a + q * b + n * c)
    (e5 : a * c = r * a + n * b + s * c)
    (e6 : b * c = n * a + t * b + m * c)
    (da : a ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2)
    (db : b ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2)
    (dc : c ∣ 1 + a ^ 2 + b ^ 2 + c ^ 2)
    (a1 : 1 + u * q + p * v + r * t = p * p + q * q + n * n)
    (a2 : 1 + q * s + v * m + t * w = n * n + t * t + m * m)
    (a3 : 1 + u * s + p * m + r * w = r * r + n * n + s * s)
    (a4 : p * n + q * t + n * m = q * r + v * n + t * s)
    (a6 : u * n + p * t + r * m = p * r + q * n + n * s) : False := by
  have e2' : b * b = 1 + v * b + q * a + t * c := by linarith only [e2]
  have e3' : c * c = 1 + w * c + s * a + m * b := by linarith only [e3]
  have hqs : n ^ 2 = q * s := det_vanish ha (by omega) (by omega) b1 b2 e1 e4 e5 da
  have hpm : n ^ 2 = p * m := det_vanish hb (by omega) (by omega) b3 b4 e2'
    (by linarith only [e4]) (by linarith only [e6]) (by convert db using 1; ring)
  have hrt : n ^ 2 = r * t := det_vanish hc (by omega) (by omega) b5 b6 e3'
    (by linarith only [e5]) (by linarith only [e6]) (by convert dc using 1; ring)
  have hpr := pos_pair ha e1
  have hqt := pos_pair hb e2'
  have hsm := pos_pair hc e3'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hqs hpm hrt
    rcases hqs with rfl | rfl <;> rcases hpm with rfl | rfl <;> rcases hrt with rfl | rfl <;>
      simp at hpr hqt hsm a4 <;> omega
  · have h1 : p * v + q * u + 1 = p ^ 2 + q ^ 2 := by linarith only [a1, hrt]
    have h2 : m * v + t * w + 1 = m ^ 2 + t ^ 2 := by linarith only [a2, hqs]
    have h3 : r * w + s * u + 1 = r ^ 2 + s ^ 2 := by linarith only [a3, hpm]
    have hcpq := coprime_of_quad h1
    have hqm : q ∣ m := hcpq.symm.dvd_of_dvd_mul_left ⟨s, by linarith only [hpm, hqs]⟩
    have hmr : m ∣ r := (coprime_of_quad h2).dvd_of_dvd_mul_right ⟨p, by linarith only [hrt, hpm]⟩
    have hrq : r ∣ q := (coprime_of_quad h3).dvd_of_dvd_mul_right ⟨t, by linarith only [hqs, hrt]⟩
    have hm : m = q := Nat.dvd_antisymm (hmr.trans hrq) hqm
    have hr : r = q := Nat.dvd_antisymm hrq (hqm.trans hmr)
    subst m r
    have hq : 0 < q := pos_of_mul_pos_left (hqs ▸ pow_pos hn 2 : 0 < q * s) (Nat.zero_le _)
    have hs : s = p := Nat.eq_of_mul_eq_mul_left hq (by linarith only [hqs, hpm])
    have ht : t = p := Nat.eq_of_mul_eq_mul_left hq (by linarith only [hrt, hpm])
    subst s t
    have hpq : p * q = n ^ 2 := by linarith only [hpm]
    have hdn : n ∣ p ^ 2 + q ^ 2 :=
      (Nat.dvd_add_left (dvd_mul_left n v)).mp ⟨p + q + n, by linarith only [a4, hpq]⟩
    have cop : ∀ x y : ℕ, x.Coprime y → x.Coprime (x ^ 2 + y ^ 2) := fun x y h => by
      rw [sq x]; exact (Nat.coprime_mul_left_add_right ..).mpr (h.pow_right 2)
    have hpq1 : p * q = 1 := (((cop p q hcpq).mul_left (add_comm (q ^ 2) _ ▸ cop q p hcpq.symm)).pow_right
      2).eq_one_of_dvd (hpq ▸ pow_dvd_pow_of_dvd hdn 2)
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hpq1
    obtain rfl : n = 1 := by nlinarith only [hpq]
    simp at h1 a4 a6
    omega

end OMA.P_mo_243741_R1_H1

theorem OMA.solution : OMA.R_mo_243741_R1.H1 := by
  open Finset OMA.S_mo_243741 OMA.R_mo_243741_R1 OMA.P_mo_243741_R1_H1 in
  intro N e dual d F D S T large triple
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, -⟩ := triple
  have nxy := ne_of_apply_ne d hxy
  have nxz := ne_of_apply_ne d hxz
  have nyz := ne_of_apply_ne d hyz
  have h_univ : ({e, x, y, z} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by simp [hx.symm, hy.symm, hz.symm, nxy, nxz, nyz])
  have cover (i : Fin 4) : i = e ∨ i = x ∨ i = y ∨ i = z := by simpa [← h_univ] using mem_univ i
  have hsum (f : Fin 4 → ℕ) : ∑ i, f i = f e + f x + f y + f z := by
    simp [← h_univ, hx.symm, hy.symm, hz.symm, nxy, nxz, nyz, add_assoc]
  have hde : d e = 1 := unit_dim F D
  have hdual (i) : dual i = i := by
    refine (?_ : Function.Injective d) (dual_dim F D i)
    intro i j h
    have := large x hx
    have := large y hy
    have := large z hz
    rcases cover i with rfl | rfl | rfl | rfl <;> rcases cover j with rfl | rfl | rfl | rfl <;>
      first | rfl | omega
  have s23 (i j k) : N i j k = N i k j := by simpa [hdual] using (F.reciprocity i j k).1
  have s13 (i j k) : N i j k = N k j i := by simpa [hdual] using (F.reciprocity i j k).2
  have s12 (i j k) : N i j k = N j i k := by rw [s13, s23, s13]
  have E (i j) := (D.2 i j).trans (hsum _)
  have A (i j k l) := (hsum _).symm.trans ((F.assoc i j k l).trans (hsum _))
  have dvd (i) : d i ∣ 1 + d x ^ 2 + d y ^ 2 + d z ^ 2 := by simpa [FPdim, hsum, hde] using T i
  have e1 := E x x
  have e2 := E y y
  have e3 := E z z
  have e4 := E x y
  have e5 := E x z
  have e6 := E y z
  have a1 := A x x y y
  have a2 := A y y z z
  have a3 := A x x z z
  have a4 := A x y y z
  have a6 := A x x y z
  have b1 := fixed_lt F D S hx hy
  have b2 := fixed_lt F D S hx hz
  have b3 := fixed_lt F D S hy hx
  have b4 := fixed_lt F D S hy hz
  have b5 := fixed_lt F D S hz hx
  have b6 := fixed_lt F D S hz hy
  simp [s12, s23, F.unit_left, hde, nxy, nxz, nyz] at e1 e2 e3 e4 e5 e6 a1 a2 a3 a4 a6 b1 b2 b3 b4 b5 b6
  exact (no_solution (large x hx) (large y hy) (large z hz) b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6
    (dvd x) (dvd y) (dvd z) a1 a2 a3 a4 a6).elim
