import OMAReductions.R_oeis_a305237_R1
import Mathlib

namespace A305237H4

open Zsqrtd

def α : ℤ√(-2) := ⟨1, 1⟩

theorem desc (n : ℕ) : ∀ z : ℤ√(-2), z.norm = 3 ^ n → ¬ 3 ∣ z →
    ∃ u, (u = α ∨ u = star α) ∧ (z = u ^ n ∨ z = -u ^ n) := by
  induction n with
  | zero =>
    intro z h _
    rw [norm_def] at h
    have hb : z.im = 0 := by
      by_contra hb
      nlinarith [sq_pos_of_ne_zero hb, sq_nonneg z.re]
    refine ⟨α, .inl rfl, ?_⟩
    simpa [Zsqrtd.ext_iff, hb, ← mul_self_eq_one_iff] using h
  | succ n ih =>
    intro z h hn
    have h3 : (3 : ℤ) ∣ (z.re - z.im) * (z.re + z.im) :=
      ⟨3 ^ n - z.im ^ 2, by rw [norm_def, pow_succ'] at h; linear_combination h⟩
    obtain ⟨u, hu, w, rfl⟩ : ∃ u, (u = α ∨ u = star α) ∧ u ∣ z := by
      rcases Int.prime_three.dvd_or_dvd h3 with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨α, .inl rfl, ⟨c + z.im, -c⟩, by ext <;> simp [α] <;> omega⟩
      · exact ⟨star α, .inr rfl, ⟨c - z.im, c⟩, by ext <;> simp [α] <;> omega⟩
    rw [norm_mul, show u.norm = 3 by rcases hu with rfl | rfl <;> rfl, pow_succ'] at h
    obtain ⟨v, hv, hw⟩ := ih w (by omega) (mt (dvd_mul_of_dvd_right · u) hn)
    obtain rfl | h9 : v = u ∨ u * v = 3 := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    · exact ⟨_, hu, by rcases hw with rfl | rfl <;> simp [pow_succ']⟩
    obtain _ | m := n
    · exact ⟨u, hu, by rcases hw with rfl | rfl <;> simp⟩
    refine absurd ?_ hn
    rcases hw with rfl | rfl <;> simp [pow_succ', ← mul_assoc, h9]

theorem tail (m r : ℕ) (hr : r = 1 ∨ r = 3) (h : (α ^ (4 * m + r)).im = 1) : m = 0 := by
  by_contra hm
  obtain ⟨f, _, ⟨t, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have key : ∀ f : ℕ, (2 : ℤ√(-2)) ^ (f + 3) ∣
      ((α ^ 4) ^ (2 * t + 1)) ^ 2 ^ f - (1 + 2 ^ (f + 2) * sqrtd) := by
    intro f
    induction f with
    | zero =>
      have h1 : (8 : ℤ√(-2)) ∣ (α ^ 4) ^ 2 - 1 := ⟨⟨2, 7⟩, rfl⟩
      have h2 : (8 : ℤ√(-2)) ∣ α ^ 4 - (1 + 4 * sqrtd) := ⟨⟨-1, -1⟩, rfl⟩
      convert dvd_add ((h1.trans (sub_one_dvd_pow_sub_one _ t)).mul_left (α ^ 4)) h2 using 1 <;> ring
    | succ f ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v + 2 ^ f * (sqrtd + 2 * v) ^ 2, ?_⟩
      rw [pow_succ 2 f, pow_mul, sub_eq_iff_eq_add.1 hv]
      ring
  have c : ∀ n, (2 : ℤ√(-2)) ^ n = ((2 ^ n : ℤ) : ℤ√(-2)) := by simp
  have hw : (α ^ r).im = 1 ∧ ¬ 2 ∣ (α ^ r).re := by rcases hr with rfl | rfl <;> decide
  have := ((intCast_dvd (2 ^ (f + 3)) _).1 (c (f + 3) ▸ (key f).mul_left (α ^ r))).2
  rw [add_comm, pow_add, mul_comm (2 ^ f), pow_mul, pow_mul] at h
  rw [mul_sub, mul_add, mul_one, mul_left_comm, c, im_sub, im_add, im_smul, h, hw.1,
    pow_succ _ (f + 2)] at this
  simp at this
  exact hw.2 ((mul_dvd_mul_iff_left (by positivity)).1 this)

end A305237H4

theorem OMA.solution : OMA.R_oeis_a305237_R1.H4 := by
  intro x j h
  have hQ : (A305237H4.α ^ j).im = 1 ∨ (A305237H4.α ^ j).im = -1 := by
    obtain ⟨u, rfl | rfl, e | e⟩ := A305237H4.desc j ⟨x, 1⟩
      (by simp [Zsqrtd.norm_def, ← sq]; exact_mod_cast h)
      (fun d => (by decide : ¬(3 : ℤ) ∣ 1) ((Zsqrtd.intCast_dvd 3 _).1 d).2)
    all_goals
      have := congrArg Zsqrtd.im e
      simp [← star_pow] at this
      omega
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have := ((Zsqrtd.intCast_dvd 2 _).1 ((show ((2 : ℤ) : ℤ√(-2)) ∣ A305237H4.α ^ 2 - 1 from
      ⟨⟨-1, 1⟩, rfl⟩).trans (sub_one_dvd_pow_sub_one _ k))).2
    rw [← pow_mul, Zsqrtd.im_sub, Zsqrtd.im_one] at this
    omega
  · have := ((Zsqrtd.intCast_dvd 3 _).1 ((show ((3 : ℤ) : ℤ√(-2)) ∣
      A305237H4.α * (A305237H4.α ^ 2 - 1) from ⟨⟨-2, 0⟩, rfl⟩).trans
      (mul_dvd_mul_left _ (sub_one_dvd_pow_sub_one _ k)))).2
    rw [mul_sub_one, ← pow_mul, ← pow_succ', Zsqrtd.im_sub,
      show A305237H4.α.im = 1 from rfl] at this
    have := A305237H4.tail (k / 2) (2 * (k % 2) + 1) (by omega)
      (by rw [show 4 * (k / 2) + (2 * (k % 2) + 1) = 2 * k + 1 by omega]; omega)
    omega
