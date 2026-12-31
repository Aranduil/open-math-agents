import OMAReductions.R_oeis_a088072_R1

-- The Euclidean-domain construction follows the norm-and-rounding method in
-- Mathlib.NumberTheory.Zsqrtd.GaussianInt, by Chris Hughes, Apache-2.0.

namespace OMA.H2Support

abbrev Quad := Zsqrtd (-2)

instance quadEuclideanDomain : EuclideanDomain Quad :=
  let Q (x y : Quad) : Quad :=
    ⟨(x * star y).re.bdiv y.norm.natAbs, (x * star y).im.bdiv y.norm.natAbs⟩
  have N (x : Quad) : (x.norm.natAbs : ℤ) = x.norm :=
    Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by norm_num) x)
  have P (x : Quad) (hx : x ≠ 0) : 0 < x.norm.natAbs :=
    Int.natAbs_pos.mpr (mt (Zsqrtd.norm_eq_zero_iff (by norm_num) x).mp hx)
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := Q
    remainder := fun x y => x - y * Q x y
    quotient_zero := fun x => by simp [Q]; rfl
    quotient_mul_add_remainder_eq := fun x y => add_sub_cancel _ _
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : Quad => x.norm.natAbs).wf
    remainder_lt := fun x y hy => by
      have h : (x - y * Q x y) * star y =
          ⟨(x * star y).re.bmod y.norm.natAbs, (x * star y).im.bmod y.norm.natAbs⟩ := by
        rw [sub_mul, mul_right_comm, ← Zsqrtd.norm_eq_mul_conj, ← N y]
        ext <;> simp [Q, Int.bmod_eq_self_sub_mul_bdiv]
      have h' := (congrArg Zsqrtd.norm h).trans (Zsqrtd.norm_def _)
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h'
      dsimp only at h'
      have B (a : ℤ) : (2 * a.bmod y.norm.natAbs) ^ 2 ≤ y.norm ^ 2 := by
        have := Int.le_bmod (x := a) (P y hy)
        have := Int.bmod_lt (x := a) (P y hy)
        have := N y
        exact sq_le_sq' (by omega) (by omega)
      have := N y
      have := P y hy
      have : (x - y * Q x y).norm < y.norm := by
        nlinarith [B (x * star y).re, B (x * star y).im, (by omega : 0 < y.norm)]
      have := N (x - y * Q x y)
      omega
    mul_left_not_lt := fun x y hy => by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      exact (Nat.le_mul_of_pos_right _ (P y hy)).not_gt }

theorem lift (a b z : Quad) (h : z ^ 4 = 1 + 4 * (a + 2 * b)) (t : ℕ) :
    ∃ w, z ^ (4 * 2 ^ t) = 1 + 4 * 2 ^ t * (a + 2 * w) := by
  induction t with
  | zero => exact ⟨b, by simpa using h⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 2 ^ t * (a + 2 * w) ^ 2, ?_⟩
    rw [pow_succ, ← mul_assoc, pow_mul, hw]
    ring

theorem exponent_three (z : Quad) (hu : z.re = 1 ∨ z.re = -1) (hv : z.im = 1 ∨ z.im = -1)
    (e : ℕ) (he : Odd e) (h1 : e ≠ 1) (h : (z ^ e).im = 1) : e = 3 := by
  by_contra h3
  have := Nat.odd_iff.mp he
  obtain ⟨t, k, ⟨i, rfl⟩, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show e / 4 ≠ 0 by omega)
  rw [show e = e % 4 + (2 * i + 1) * (4 * 2 ^ t) by linarith [Nat.mod_add_div e 4],
    pow_add, pow_mul] at h
  set a : Quad := ⟨-2, -(z.re * z.im)⟩ with ha
  have h4 : z ^ 4 = 1 + 4 * a := by
    obtain ⟨u, v⟩ := z
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl
  obtain ⟨g, hg⟩ := sq_dvd_add_pow_sub_sub (4 * a) 1 (2 * i + 1)
  have h5 : (z ^ (2 * i + 1)) ^ 4 = 1 + 4 * (a + 2 * (i * a + 2 * a ^ 2 * g)) := by
    rw [← pow_mul, mul_comm, pow_mul, h4, add_comm]
    simp at hg
    linear_combination hg
  obtain ⟨w, hw⟩ := lift _ _ _ h5 t
  rw [hw, show (4 * 2 ^ t : Quad) = (4 * 2 ^ t : ℤ) by norm_num] at h
  have key (q : ℤ) (s b : Quad) : (s * (1 + q * b)).im = s.im + q * (s * b).im := by
    simp [Zsqrtd.im_mul]
    ring
  rw [key] at h
  have H : (z ^ (e % 4)).im = z.im ∧ (z ^ (e % 4) * (a + 2 * w)).im % 2 = 1 := by
    obtain ⟨u, v⟩ := z
    obtain hr | hr : e % 4 = 1 ∨ e % 4 = 3 := by omega
    all_goals
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [hr, ha, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  have h0 : 2 ^ t * (z ^ (e % 4) * (a + 2 * w)).im = 0 := by
    rw [mul_assoc, H.1] at h
    omega
  have := (mul_eq_zero.mp h0).resolve_left (by positivity)
  omega

theorem coeff (u v : ℤ) (k : ℕ) : ∃ c d : ℤ,
    (⟨u, v⟩ : Quad) ^ (2 * k + 1) =
      ⟨u * ((2 * k + 1) * (-2 * v ^ 2) ^ k + u ^ 2 * c),
        v * ((-2 * v ^ 2) ^ k + u ^ 2 * d)⟩ := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨(2 * k + 1) * (-2 * v ^ 2) ^ k + c * (u ^ 2 - 2 * v ^ 2) - 4 * v ^ 2 * d,
      (4 * k + 3) * (-2 * v ^ 2) ^ k + 2 * u ^ 2 * c + d * (u ^ 2 - 2 * v ^ 2), ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, pow_succ, pow_succ, h]
    ext <;> simp [pow_succ] <;> ring

end OMA.H2Support

open OMA.H2Support in
theorem OMA.solution : OMA.R_oeis_a088072_R1.H2 := by
  apply (Set.finite_singleton 26).subset
  rintro n ⟨a, b, e, ha, hb, hpa, hpb, he, he2, hn1, hn2⟩
  have : 0 < a ^ 2 := by positivity
  have hxy : a ^ 2 + 2 = b ^ e := by omega
  have hxo : Odd a := by
    by_contra h
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨m, rfl⟩ : Even b := (Nat.even_pow.mp
      (show Even (b ^ e) by rw [← hxy]; simp [parity_simps])).1
    have := (show 4 ∣ (m + m) ^ 2 from ⟨m ^ 2, by ring⟩).trans (pow_dvd_pow _ he2.le)
    rw [← hxy] at this
    ring_nf at this
    omega
  have heo : Odd e := he.odd_of_ne_two (by omega)
  have hc : IsCoprime (⟨a, 1⟩ : Quad) ⟨a, -1⟩ := by
    obtain ⟨k, rfl⟩ := hxo
    exact ⟨⟨-(2 * k + 1), -(k * k + k)⟩, ⟨0, k * k + k + 1⟩, by ext <;> simp <;> ring⟩
  obtain ⟨z, u, hz⟩ := exists_associated_pow_of_mul_eq_pow' hc
    (show _ = (b : Quad) ^ e by rw [← Nat.cast_pow, ← hxy]; ext <;> simp [sq])
  have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  rw [Zsqrtd.norm_def] at h1
  have h0 : (u : Quad).im = 0 := by nlinarith [sq_nonneg (u : Quad).re]
  have h2 : (u : Quad) ^ 2 = 1 := by ext <;> simp [sq, h0] at h1 ⊢ <;> linarith
  replace hz : (z * u) ^ e = ⟨a, 1⟩ := by
    obtain ⟨k, hk⟩ := heo
    rw [← hz, mul_pow, hk, pow_succ (u : Quad), pow_mul, h2, one_pow, one_mul]
  generalize z * (u : Quad) = z at hz
  obtain ⟨k, hk⟩ := heo
  obtain ⟨c, d, h⟩ := coeff z.re z.im k
  rw [← hk, hz, Zsqrtd.ext_iff] at h
  have hv := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_, h.2⟩)
  have hv2 : z.im ^ 2 = 1 := sq_eq_one_iff.mpr hv
  have hre : (a : ℤ) = z.re * (e * (-2) ^ k + z.re ^ 2 * c) := by simpa [hk, hv2] using h.1
  have hprod := congrArg Int.natAbs hre
  rw [Int.natAbs_natCast, Int.natAbs_mul] at hprod
  have hnorm : z.norm ^ e = (a : ℤ) * a + 2 := by
    rw [← show (z ^ e).norm = z.norm ^ e from map_pow Zsqrtd.normMonoidHom z e, hz]
    simp [Zsqrtd.norm_def]
  have hn : z.norm = z.re ^ 2 + 2 := by
    rw [Zsqrtd.norm_def]
    linear_combination 2 * hv2
  have hu : z.re.natAbs = 1 := by
    by_contra hu
    obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff a).mp hpa
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ (hpm ▸ hprod.symm))
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ (hpm ▸ hprod.symm))
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hu hi
    have hpu : (p : ℤ) ∣ z.re := Int.natCast_dvd.mpr (hi ▸ dvd_pow_self p hi0)
    have hpo : Odd p := hxo.of_dvd_nat (hpm ▸ dvd_pow_self p hm.ne')
    have hj2 : j < 2 := by
      by_contra hj2
      have hC : ((p ^ 2 : ℕ) : ℤ) ∣ e * (-2) ^ k + z.re ^ 2 * c :=
        Int.natCast_dvd.mpr (hj ▸ pow_dvd_pow p (by omega))
      rw [Nat.cast_pow, dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpu 2) c),
        ← Int.natAbs_dvd_natAbs] at hC
      simp [Int.natAbs_mul, Int.natAbs_pow] at hC
      exact hp.not_isUnit (he.prime.squarefree p
        (sq p ▸ ((Nat.coprime_two_right.mpr hpo).pow 2 k).dvd_of_dvd_mul_right hC))
    have hle : a ≤ z.re.natAbs ^ 2 := by
      rw [sq]
      refine hprod.le.trans (Nat.mul_le_mul_left _ ?_)
      rw [hi, hj]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hle' : (a : ℤ) ≤ z.re ^ 2 := by
      rw [← Int.natAbs_sq]
      exact_mod_cast hle
    have := (pow_le_pow_left₀ (by positivity) (show (a : ℤ) + 2 ≤ z.norm by omega) 3).trans
      (pow_le_pow_right₀ (by nlinarith) he2)
    nlinarith
  have hu' : z.re = 1 ∨ z.re = -1 := Int.natAbs_eq_iff.mp hu
  have he3 := exponent_three z hu' hv e ⟨k, hk⟩ (by omega) (by rw [hz])
  have hn3 : z.norm = 3 := by
    rw [hn, sq_eq_one_iff.mpr hu']
    rfl
  rw [hn3, he3] at hnorm
  have ha5 : a = 5 := by nlinarith
  rw [ha5] at hn1
  exact (show n = 26 by omega)
