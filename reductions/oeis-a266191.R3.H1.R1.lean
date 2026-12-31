import OMAReductions.R_oeis_a266191_R3

/-!
# A266191. Decoupling R3.H1 into timely shifted-copy arrival and quadratic odd-product growth

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3.H1` (merged PR #400585).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R3.H1` asks, for every odd `u`, for some fixed `r` and unboundedly many distinct shift
indices `n ≥ u` with a stage `m` satisfying both `(a (m + 4)).divMaxPow 2 = (2^(n+1) + 1) * u`
and `u * (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ 2^(r+1) * (2^(n+1))^2`.

We decouple this completely into two simpler, independent hypotheses:
- `H1` (timely shifted-copy ray arrival): for every odd `u`, some `C` puts a dyadic multiple
  `2^j * ((2^(n+1) + 1) * u)` inside `terms (C * 2^(n+1))` for arbitrarily large `n` — with
  no mention of `a (m + 2)`, `a (m + 3)`, `divMaxPow`, `z`, or `r`.
- `H2` (asymptotic quadratic odd-product envelope at odd winners): eventually, whenever an
  odd value `a (m + 4)` is chosen, `(a (m + 2) * a (m + 3)).divMaxPow 2 ≤ D * (m + 2)^2` —
  completely independent of `u`, `n`, and shifted copies.

By greedy downward closure (`drop_twos`), any ray arrival `2^j * v ∈ terms (C * 2^(n+1))`
pulls the odd core `v = (2^(n+1) + 1) * u` itself into `terms (C * 2^(n+1))`, yielding an
actual odd winner `a (m + 4) = v` with `m < C * 2^(n+1)`. Since `terms M₀` is finite,
taking `n` large forces `M₀ ≤ m`, whence `H2` gives `z u m ≤ 2^(r+1) * (2^(n+1))^2` for a
single `r` depending only on `u`, `C`, and `D`. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R3
open Classical

/-- Timely shifted-copy ray arrival: every odd `u` has a constant `C` such that
arbitrarily large shifts `n` place some dyadic multiple `2^j * ((2^(n+1) + 1) * u)`
inside `terms (C * 2^(n+1))`. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ B : ℕ, ∃ n j : ℕ,
    B ≤ n ∧ 2 ^ j * ((2 ^ (n + 1) + 1) * u) ∈ terms (C * 2 ^ (n + 1))

/-- Asymptotic quadratic odd-product envelope at odd winners: eventually, whenever
`a (m + 4)` is odd, the preceding adjacent odd-part product is `O((m + 2)^2)`. -/
def H2 : Prop :=
  ∃ M₀ D : ℕ, ∀ m : ℕ, M₀ ≤ m → Odd (a (m + 4)) →
    (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ D * (m + 2) ^ 2

section Helpers

private lemma half_mem (n x : ℕ) (hx : 0 < x) (h : 2 * x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at h
    rcases h with hpre | heq
    · exact (stable (Nat.le_succ n)).subset (ih hpre)
    · have hnext : a (n + 4) = 2 * x := by rw [a_next]; exact heq.symm
      by_contra hnot
      have hnot_prev : x ∉ terms n := fun hm => hnot ((stable (Nat.le_succ n)).subset hm)
      have hspec := choice_spec n
      have hfib2 : IsFibbinary (2 * x * (a (n + 2) * a (n + 3))) := by
        rw [← hnext, show a (n + 4) * (a (n + 2) * a (n + 3)) = a (n + 4) * a (n + 3) * a (n + 2) by ring]
        exact hspec.2.2
      have hfib1 : IsFibbinary (x * (a (n + 2) * a (n + 3))) := by
        rw [show 2 * x * (a (n + 2) * a (n + 3)) = 2 * (x * (a (n + 2) * a (n + 3))) by ring] at hfib2
        exact (fib_double _).mp hfib2
      have hw := winner hx hnot_prev hfib1
      omega

private lemma drop_twos (n x j : ℕ) (hx : 0 < x) (h : 2 ^ j * x ∈ terms n) : x ∈ terms n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    apply half_mem n (2 ^ j * x) (by positivity)
    rwa [show 2 * (2 ^ j * x) = 2 ^ (j + 1) * x by rw [pow_succ']; ring]

private lemma odd_divMaxPow_self {v : ℕ} (hv : Odd v) : v.divMaxPow 2 = v := by
  have h2 : ¬ 2 ∣ v := by obtain ⟨k, rfl⟩ := hv; omega
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 v
  have hval : padicValNat 2 v = 0 := padicValNat.eq_zero_of_not_dvd h2
  rw [hval, pow_zero, one_mul] at hspec
  exact hspec

private lemma mem_terms_stage_of_gt_three {N v : ℕ} (hv : 3 < v) (hmem : v ∈ terms N) :
    ∃ m < N, a (m + 4) = v := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen : i < N + 3 := by rwa [len] at hi
  have hai : a (i + 1) = v := (at_index hi).trans hget
  have hi3 : 3 ≤ i := by
    by_contra! hlt
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [one] at hai; omega
    · rw [two] at hai; omega
    · rw [three] at hai; omega
  refine ⟨i - 3, by omega, ?_⟩
  rwa [show i - 3 + 4 = i + 1 by omega]

private lemma stage_ge_of_gt_sum {M₀ m : ℕ} (hgt : (terms M₀).sum < a (m + 4)) : M₀ ≤ m := by
  by_contra! hlt
  have hmem : a (m + 4) ∈ terms M₀ := by
    have h := mem_index (n := M₀) (i := m + 3) (by omega)
    simpa only [show m + 3 + 1 = m + 4 by omega] using h
  exact hgt.not_ge (List.le_sum_of_mem hmem)

private lemma exists_good_shift {u C M₀ D : ℕ} (hu : Odd u)
    (hC : ∀ B : ℕ, ∃ n j : ℕ, B ≤ n ∧ 2 ^ j * ((2 ^ (n + 1) + 1) * u) ∈ terms (C * 2 ^ (n + 1)))
    (hD : ∀ m : ℕ, M₀ ≤ m → Odd (a (m + 4)) →
      (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ D * (m + 2) ^ 2) :
    let r := Nat.log 2 (u * D * (C + 2) ^ 2 + 1) + 1
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ u ≤ n ∧ ∃ m : ℕ,
      (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
      u * (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2 := by
  intro r B
  let T := (terms M₀).sum
  obtain ⟨n, j, hn, hmem⟩ := hC (max (max B u) (T + 2))
  have hnB : B ≤ n := le_trans (le_trans (le_max_left B u) (le_max_left _ _)) hn
  have hnu : u ≤ n := le_trans (le_trans (le_max_right B u) (le_max_left _ _)) hn
  have hnT : T + 2 ≤ n := le_trans (le_max_right _ _) hn
  let v := (2 ^ (n + 1) + 1) * u
  have hv_odd : Odd v := by
    have he : Even (2 ^ (n + 1)) := even_two.pow_of_ne_zero (by omega)
    exact (he.add_odd (by decide : Odd 1)).mul hu
  have hv_pos : 0 < v := hv_odd.pos
  have hv_gt3 : 3 < v := by
    have hpow : 4 ≤ 2 ^ (n + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using this
    have hu1 : 1 ≤ u := hu.pos
    have : 5 ≤ v := le_trans (by omega) (Nat.le_mul_of_pos_right (2 ^ (n + 1) + 1) hu1)
    omega
  have hv_mem : v ∈ terms (C * 2 ^ (n + 1)) := drop_twos (C * 2 ^ (n + 1)) v j hv_pos hmem
  obtain ⟨m, hm_lt, hm_eq⟩ := mem_terms_stage_of_gt_three hv_gt3 hv_mem
  have hm_ge : M₀ ≤ m := by
    apply stage_ge_of_gt_sum
    rw [hm_eq]
    have hpow : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have hu1 : 1 ≤ u := hu.pos
    have hle : 2 ^ (n + 1) + 1 ≤ v := Nat.le_mul_of_pos_right _ hu1
    omega
  have hodd_a : Odd (a (m + 4)) := by rw [hm_eq]; exact hv_odd
  have hP := hD m hm_ge hodd_a
  have hdiv : (a (m + 4)).divMaxPow 2 = v := by rw [hm_eq]; exact odd_divMaxPow_self hv_odd
  have hm2 : m + 2 ≤ (C + 2) * 2 ^ (n + 1) := by
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    nlinarith
  have hcoef : u * D * (C + 2) ^ 2 ≤ 2 ^ (r + 1) := by
    have hlt : u * D * (C + 2) ^ 2 + 1 < 2 ^ r := Nat.lt_pow_succ_log_self (by decide) _
    have hmono : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hz : u * (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2 := by
    calc u * (a (m + 2) * a (m + 3)).divMaxPow 2
        ≤ u * (D * (m + 2) ^ 2) := Nat.mul_le_mul_left u hP
      _ ≤ u * (D * ((C + 2) * 2 ^ (n + 1)) ^ 2) :=
          Nat.mul_le_mul_left u (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hm2 2))
      _ = (u * D * (C + 2) ^ 2) * (2 ^ (n + 1)) ^ 2 := by ring
      _ ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2 := Nat.mul_le_mul_right _ hcoef
  exact ⟨n, hnB, hnu, m, hdiv, hz⟩

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R3.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R3.H1 := by
  rintro h₁ ⟨M₀, D, hD⟩ u hu
  obtain ⟨C, hC⟩ := h₁ u hu
  let r := Nat.log 2 (u * D * (C + 2) ^ 2 + 1) + 1
  refine ⟨r, fun K => ?_⟩
  let good : ℕ → ℕ → Prop := fun n m =>
    (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
    u * (a (m + 2) * a (m + 3)).divMaxPow 2 ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
  have hstep := exists_good_shift hu hC hD
  have hcount : ∀ t : ℕ, ∃ N : ℕ,
      t ≤ ((Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, good n m)).card := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hnN, hnu, m, hdiv, hz⟩ := hstep N
      let N' := max (n + 1) (max (m + 1) N)
      have hNle : N ≤ N' := le_trans (le_max_right _ _) (le_max_right _ _)
      have hn_lt : n < N' := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
      have hm_lt : m < N' := lt_of_lt_of_le (Nat.lt_succ_self m)
        (le_trans (le_max_left _ _) (le_max_right _ _))
      let S := (Finset.range N).filter (fun k => u ≤ k ∧ ∃ j < N, good k j)
      let S' := (Finset.range N').filter (fun k => u ≤ k ∧ ∃ j < N', good k j)
      have hsub : insert n S ⊆ S' := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hnu, m, hm_lt, hdiv, hz⟩
        · obtain ⟨hk_rng, hku, j, hjN, hjg⟩ := Finset.mem_filter.mp hkS
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk_rng) hNle),
             hku, j, lt_of_lt_of_le hjN hNle, hjg⟩
      have hnotmem : n ∉ S := by
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem] at hcard
      dsimp only [S, S'] at hcard
      exact ⟨N', by omega⟩
  obtain ⟨N, hN⟩ := hcount (K + 1)
  dsimp only [good] at hN
  exact ⟨N, by dsimp only; omega⟩

end OMA.R_oeis_a266191_R3_H1_R1
