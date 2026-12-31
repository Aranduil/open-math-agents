import OMAReductions.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1_H3_R1

namespace OMA

open Function
open OMA.S_opg_strange_series (f)

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def stride (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 3

private theorem T_add_even (n u : ℕ) : T (n + 2 * u) = T n + stride n * u := by
  have hp : (n + 2 * u) % 2 = n % 2 := by omega
  by_cases h : n % 2 = 0
  · simp only [T, stride, hp, h, if_true, one_mul]
    exact Nat.add_mul_div_left n u (by decide)
  · simp only [T, stride, hp, h, if_false]
    rw [show 3 * (n + 2 * u) + 1 = (3 * n + 1) + 2 * (3 * u) by ring]
    exact Nat.add_mul_div_left (3 * n + 1) (3 * u) (by decide)

private theorem ordinary_step (n : ℕ) (hn : 1 < n) : f^[1 + n % 2] n = T n := by
  by_cases h : n % 2 = 0
  · simp [f, T, hn.ne', h]
  · have ho : n % 2 = 1 := by omega
    have hf : f n = 3 * n + 1 := by simp [f, hn.ne', ho]
    have hne : 3 * n + 1 ≠ 1 := by omega
    have he : (3 * n + 1) % 2 ≠ 1 := by omega
    rw [ho, show 1 + 1 = 2 by decide, iterate_succ_apply, iterate_one, hf]
    rw [f, if_neg hne, if_neg he, T, if_neg h]

private def safe : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => decide (1 < n) && safe k (T n)

/-- The prefix is affine in the lift index. A single ordinary time works for the whole class. -/
private theorem affine_prefix (k n : ℕ) (hs : safe k n = true) :
    ∃ p b : ℕ, ∀ q : ℕ,
      T^[k] (n + 2 ^ k * q) = T^[k] n + b * q ∧
      f^[p] (n + 2 ^ k * q) = T^[k] n + b * q := by
  induction k generalizing n with
  | zero => exact ⟨0, 1, fun q ↦ by simp⟩
  | succ k ih =>
      obtain ⟨hn, hs⟩ := show 1 < n ∧ safe k (T n) = true by
        simpa only [safe, Bool.and_eq_true, decide_eq_true_eq] using hs
      obtain ⟨p, b, hb⟩ := ih (T n) hs
      refine ⟨p + (1 + n % 2), b * stride n, fun q ↦ ?_⟩
      have hshift : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ']; ac_rfl
      have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * (stride n * q) := by
        rw [hshift, T_add_even]
        ac_rfl
      have hpar : (n + 2 ^ (k + 1) * q) % 2 = n % 2 := by rw [hshift]; omega
      have hf := ordinary_step (n + 2 ^ (k + 1) * q) (by omega)
      rw [hpar, hT] at hf
      constructor
      · rw [iterate_succ_apply, hT, (hb _).1, ← mul_assoc, ← iterate_succ_apply]
      · rw [iterate_add_apply, hf, (hb _).2, ← mul_assoc, ← iterate_succ_apply]

private def excluded : List ℕ :=
  [25599, 52223, 58367, 91135, 104447, 107519, 156671, 209919, 222207]

private def check (i : ℕ) : Bool :=
  let r := 1024 * i + 1023
  let a := T^[18] r
  let b := T^[18] (r + 262144) - a
  decide (7167 ≤ r ∧ r ∉ excluded → safe 18 r = true ∧ a < b ∧
    (2 * r + 1) * b ≤ 524288 * a ∧ 524288 * a < (2 * r + 3) * b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 256).all check := by decide +kernel

private theorem recover (r a b q : ℕ) (hab : a < b)
    (hl : (2 * r + 1) * b ≤ 524288 * a) (hu : 524288 * a < (2 * r + 3) * b) :
    (524288 * (a + b * q) + b) / (2 * b) = r + 262144 * q + 1 := by
  have hb : 0 < b := Nat.zero_lt_of_lt hab
  apply Nat.div_eq_of_lt_le <;> first | positivity | nlinarith only [hl, hu]

end OMA

open OMA.S_opg_strange_series (f)

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro r q hrlo hrhi hmod hnot
  let i := r / 1024
  have hi : i < 256 := by dsimp [i]; omega
  have hrepr : 1024 * i + 1023 = r := by dsimp [i]; omega
  have hv := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [check, decide_eq_true_eq, hrepr] at hv
  obtain ⟨hs, hab, hl, hu⟩ := hv ⟨hrlo, hnot⟩
  let a := T^[18] r
  let b := T^[18] (r + 262144) - a
  change a < b ∧ (∃ p, f^[p] (r + 262144 * q) = a + b * q) ∧
    (524288 * (a + b * q) + b) / (2 * b) = r + 262144 * q + 1
  obtain ⟨p, c, hp⟩ := affine_prefix 18 r hs
  have h1 := (hp 1).1
  change T^[18] (r + 262144) = a + c * 1 at h1
  have hb : b = c := by
    change T^[18] (r + 262144) - a = c
    rw [h1, mul_one, Nat.add_sub_cancel_left]
  refine ⟨hab, ⟨p, ?_⟩, recover r a b q hab hl hu⟩
  rw [hb]
  exact (hp q).2

