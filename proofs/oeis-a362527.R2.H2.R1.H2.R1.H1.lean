import OMAReductions.R_oeis_a362527_R2_H2_R1_H2_R1

/-!
Step oeis-a362527.R2.H2.R1.H2.R1.H1. Credit: @jakerich1 (with Claude Code).

The hypotheses are contradictory: they ask for a gap above 2048 after `nth Nat.Prime k` with
`k ≤ 600`, but every gap there is far smaller. Counting primes gives `Nat.nth Nat.Prime 601 = 4423`,
so `nth Nat.Prime (k + 1) ≤ 4423`. If `nth Nat.Prime k < 337` the next prime is at most 337; if it is
below 2381 the next prime is at most 2381; otherwise it lies in `[2381, 4423]`. In every case the gap
is at most 2044.

The trial-division test and the prime-count steps are copied from the merged proof of
oeis-a236569.R1.H1 (credit @mkahugu), found through the LTS Wiki; `le_nth_of_lt_nth_succ` is used
as in the merged proof of Erdos218.erdos_218.variants.infinite_equal_prime_gap.R1.H1.
-/

namespace OMA.A362527Gap

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d7436954f05912eb729cff8b6f6fd46b17e71d8/proofs/oeis-a236569.R1.H1.lean (via LTS Wiki)
-- Credit: @mkahugu
/-- Trial division: `td n fuel d` is `true` when no `k` with `d ≤ k < d + fuel` and `k * k ≤ n` divides `n`. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

/-- Primality by trial division up to the square root. -/
def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_sound (n : ℕ) : ∀ fuel d, td n fuel d = true →
    ∀ k, d ≤ k → k * k ≤ n → k < d + fuel → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ h3; omega
  | succ f ih =>
    intro d h k hk hkk hkf
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (le_trans (Nat.mul_le_mul hk hk) hkk) (by omega)
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 k hlt hkk (by omega)

theorem isPr_sound {n : ℕ} (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hkk : n.minFac * n.minFac ≤ n := by nlinarith [hsq]
  exact td_sound n n 2 ht n.minFac hm hkk (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound, fun hp => by simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]⟩

/-- `cnt a l` counts the `j < l` with `isPr (a + j)`. -/
def cnt (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt a l + if isPr (a + l) then 1 else 0

theorem cnt_eq (a : ℕ) : ∀ l, cnt a l = Nat.count (fun j => Nat.Prime (a + j)) l
  | 0 => by simp [cnt]
  | l + 1 => by
    rw [Nat.count_succ, cnt, cnt_eq a l]
    by_cases h : (a + l).Prime <;> simp [h, isPr_iff]

/-- Extends a prime count over the range `[a, a + l)`. -/
theorem step {a c l d x e : ℕ} (h : Nat.count Nat.Prime a = c) (h2 : cnt a l = d) (hx : a + l = x)
    (he : c + d = e) : Nat.count Nat.Prime x = e := by
  rw [← hx, ← he, Nat.count_add, h, ← h2, cnt_eq]

-- Prime counts at checkpoints of at most 2000 (values computed independently: 303, 550, 601).
theorem c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
theorem c1 : Nat.count Nat.Prime 2000 = 303 := step (l := 2000) (d := 303) c0 (by decide +kernel) rfl rfl
theorem c2 : Nat.count Nat.Prime 4000 = 550 := step (l := 2000) (d := 247) c1 (by decide +kernel) rfl rfl
theorem c3 : Nat.count Nat.Prime 4423 = 601 := step (l := 423) (d := 51) c2 (by decide +kernel) rfl rfl

theorem nth_601 : Nat.nth Nat.Prime 601 = 4423 := by
  rw [← c3]; exact Nat.nth_count (isPr_sound (by decide +kernel))

end OMA.A362527Gap

open OMA.A362527Gap in
theorem OMA.solution : OMA.R_oeis_a362527_R2_H2_R1_H2_R1.H1 := by
  intro k s _ hk hgap hbig _ _
  exfalso
  have hinf := Nat.infinite_setOf_prime
  have hle : Nat.nth Nat.Prime (k + 1) ≤ 4423 := by
    rw [← nth_601]; exact (Nat.nth_le_nth hinf).2 (by omega)
  have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono hinf (Nat.lt_succ_self k)
  have key : ∀ q, q.Prime → Nat.nth Nat.Prime k < q → Nat.nth Nat.Prime (k + 1) ≤ q := by
    intro q hq h
    by_contra! h'
    exact absurd (Nat.le_nth_of_lt_nth_succ h' hq) (by omega)
  rcases lt_or_ge (Nat.nth Nat.Prime k) 337 with h1 | h1
  · have := key 337 (isPr_sound (by decide +kernel)) h1; omega
  rcases lt_or_ge (Nat.nth Nat.Prime k) 2381 with h2 | h2
  · have := key 2381 (isPr_sound (by decide +kernel)) h2; omega
  · omega
