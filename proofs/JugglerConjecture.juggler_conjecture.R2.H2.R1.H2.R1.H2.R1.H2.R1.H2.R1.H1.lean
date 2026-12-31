import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred

private def jump (n : ℕ) : ℕ :=
  if n % 2 = 0 then n.sqrt else (n ^ 3).sqrt

private def lands : ℕ → ℕ → Bool
  | 0, n => n == 1
  | t+1, n => n == 1 || lands t (jump n)

private theorem arrives (t n : ℕ) (h : lands t n = true) : ∃ i, jump^[i] n = 1 := by
  induction t generalizing n with
  | zero => exact ⟨0, beq_iff_eq.mp h⟩
  | succ t ih =>
    rw [lands, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with e|e
    · exact ⟨0, e⟩
    obtain ⟨i, hi⟩ := ih _ e
    exact ⟨i+1, hi⟩

private theorem fixed_start (n k : ℕ) (hk : 0 < k) (h : jump^[k] n = n)
    (t : ℕ) (ht : jump^[t] n = 1) : n = 1 := by
  have stable : ∀ i, jump^[i] 1 = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      decide +kernel
  have rep : ∀ i, jump^[k*i] n = n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have ge : t ≤ k*t := Nat.le_mul_of_pos_left t hk
  have eq := rep t
  rw [← Nat.sub_add_cancel ge, Function.iterate_add_apply, ht, stable] at eq
  exact eq.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem runs :
    (List.range' 601 300 2).all (lands 80) = true := by decide +kernel

private theorem interval (n k : ℕ) (lo : 600 < n) (hi : n ≤ 1200) (ho : Odd n)
    (hk : 3 ≤ k) : jump^[k] n ≠ n := by
  have mem : n ∈ List.range' 601 300 2 := by
    obtain ⟨a, ha⟩ := ho
    exact List.mem_range'.mpr ⟨a-300, by omega, by omega⟩
  obtain ⟨t,ht⟩ := arrives 80 n (List.all_eq_true.mp runs n mem)
  intro h
  have := fixed_start n k (by omega) h t ht
  omega

open JugglerConjecture

private theorem as_integer_step : jugglerStep = jump := by
  funext n
  unfold jugglerStep jump
  simp only [Nat.even_iff]
  split
  · rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · have e : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
    have hn : 0 ≤ (n : ℝ) := by positivity
    rw [e, Real.rpow_natCast_mul hn, ← Real.sqrt_eq_rpow,
      ← Nat.cast_pow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k lo hi _ ho hk _
  rw [as_integer_step]
  exact interval n k lo hi ho hk
