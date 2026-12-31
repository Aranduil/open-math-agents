import OMAReductions.R_oeis_a264789_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
For each start in (2000, 4000], look for a witness with sufficiently many even states.
A scaled integer approximates the floor in an odd step. The checker requires both
square inequalities at every such transition, so no precision assumption is needed.
-/

namespace OrbitPrefix

open OMA.S_oeis_a264789

private def guess (x : ℕ) := x * 17320508075688772935 / 10000000000000000000

private def next (x : ℕ) := if x % 2 = 0 then x / 2 else guess x + 1

private def valid (x : ℕ) : Bool :=
  x % 2 == 0 || (guess x * guess x ≤ 3 * x ^ 2 && 3 * x ^ 2 < (guess x + 1) * (guess x + 1))

private theorem step {x : ℕ} (h : valid x = true) : next x = T x := by
  unfold next T
  simp only [Nat.even_iff]
  split
  · rfl
  next hx =>
    simp only [valid, Bool.or_eq_true, beq_iff_eq, hx, false_or,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : Real.sqrt 3 * x = Real.sqrt ((↑(3 * x ^ 2 : ℕ) : ℝ)) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [hr, Nat.floor_add_one (by positivity), Real.nat_floor_real_sqrt_eq_nat_sqrt,
      Nat.eq_sqrt.mpr h]

private theorem parity (x : ℕ) :
    (if Even x then (1 : ℕ) else 0) = (if x % 2 = 0 then 1 else 0) := by
  simp only [Nat.even_iff]

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, x, j, c =>
    let a := c + if x % 2 = 0 then 1 else 0
    (39 * (j+1) ≤ 88 * a) || (valid x && walk f (next x) (j+1) a)

private theorem sound (n f j : ℕ)
    (h : walk f (T^[j] n) j (Nat.count (fun i => Even (T^[i] n)) j) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ 39 * k ≤ 88 * Nat.count (fun i => Even (T^[i] n)) k := by
  induction f generalizing j with
  | zero => simp [walk] at h
  | succ f ih =>
    simp only [walk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨hv, ht⟩
    · refine ⟨j+1, Nat.succ_pos _, ?_⟩
      rwa [Nat.count_succ, parity]
    · apply ih (j+1)
      rw [Nat.count_succ, parity, Function.iterate_succ_apply', ← step hv]
      exact ht

private theorem cover : ∀ i : Fin 2000, walk 146 (2001 + i.val) 0 0 = true := by
  decide +kernel

theorem witness (n : ℕ) (lo : 2000 < n) (hi : n ≤ 4000) :
    ∃ k : ℕ, 1 ≤ k ∧
      39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card := by
  let i : Fin 2000 := ⟨n - 2001, by omega⟩
  have he : 2001 + i.val = n := by dsimp [i]; omega
  have hc := cover i
  rw [he] at hc
  obtain ⟨k, hk, h⟩ := sound n 146 0 (by simpa using hc)
  exact ⟨k, hk, by rwa [← Nat.count_eq_card_filter_range]⟩

end OrbitPrefix

theorem OMA.solution : OMA.R_oeis_a264789_R1_H1_R1_H2_R1.H1 := by
  exact OrbitPrefix.witness
