import FormalConjectures.ErdosProblems.«422»

-- Reduction Erdos422.erdos_422.R3 of Erdős Problem 422
-- Credit: @granaria

/-
Reduction R3 of Erdős Problem 422 via the integer degree-5 dyadic-shell moment
certificate R_{5,scaled}^{(1,2,3,5,6)}(c) = -(c - 1)(c - 2)(c - 3)(c - 5)(c - 6).

H1 is the Core 1 eventual linear lower bound f(n) >= n / 4 (strictly weaker than
the conjectured asymptotic f(n) ~ n / 2 and observed with zero violations up to
n = 2^21, where min_{n >= 1000} f(n)/n = 0.38673).

H2 is the Core 2 (Gap 2) dyadic-shell degree-5 integer moment certificate:
infinitely many dyadic shells V_k = [2^k, 2^(k+1)) have strictly positive sum
of R_{5,scaled}^{(1,2,3,5,6)}(c_f(2^(k+3), m)) at the concrete horizon 2^(k+3).
Unlike the degree-3 certificate (whose Poisson(2) expectation vanishes), this
degree-5 certificate has uniform Poisson(lambda) expectation >= 20 on [0, 2]
(E_{Pois(2)}[R_5] / 180 = +1/9) and is empirically positive on all dyadic shells
V_11..V_18 of classical Q (up to +5,245,308 on V_18).

Together H1 and H2 imply Erdos422.erdos_422 unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R3

/-- Core 1 linear lower bound: every Hofstadter Q-sequence eventually satisfies n ≤ 4 * f n. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → (n : ℕ) ≤ 4 * (f n : ℕ)

/-- Core 2 dyadic-shell degree-5 integer moment certificate: for arbitrarily large k, the
degree-5 polynomial certificate R_{5,scaled}^{(1,2,3,5,6)}(c) = -(c-1)(c-2)(c-3)(c-5)(c-6)
summed over the dyadic shell [2^k, 2^(k+1)) at horizon 2^(k+3) is strictly positive. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      0 < ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (let c : ℤ := (((Finset.range (2 ^ (k + 3))).filter
          (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℤ);
        -((c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6)))

theorem main : H1 → H2 → type_of% @Erdos422.erdos_422 := by
  intro h1 h2 f hf
  have r5_nonpos : ∀ c : ℕ, 1 ≤ c →
      -((((c : ℤ) - 1) * ((c : ℤ) - 2) * ((c : ℤ) - 3) * ((c : ℤ) - 5) * ((c : ℤ) - 6))) ≤ 0 := by
    intro c hc
    by_cases h6 : c ≤ 6
    · interval_cases c <;> norm_num
    · have h1' : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
      have h2' : (0 : ℤ) ≤ (c : ℤ) - 2 := by omega
      have h3' : (0 : ℤ) ≤ (c : ℤ) - 3 := by omega
      have h5' : (0 : ℤ) ≤ (c : ℤ) - 5 := by omega
      have h6' : (0 : ℤ) ≤ (c : ℤ) - 6 := by omega
      have hp : (0 : ℤ) ≤
          ((c : ℤ) - 1) * ((c : ℤ) - 2) * ((c : ℤ) - 3) * ((c : ℤ) - 5) * ((c : ℤ) - 6) := by
        positivity
      linarith
  obtain ⟨N₀, hN₀⟩ := h1 f hf
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨k, hk, hpos⟩ := h2 f hf (max (M : ℕ) (N₀ : ℕ) + 1)
  have hex : ∃ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      ((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card = 0 := by
    by_contra hall
    push Not at hall
    have hle : (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (let c : ℤ := (((Finset.range (2 ^ (k + 3))).filter
          (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℤ);
        -((c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6)))) ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro m hm
      exact r5_nonpos _ (Nat.pos_of_ne_zero (hall m hm))
    linarith
  obtain ⟨m, hm_mem, hm_zero⟩ := hex
  rw [Finset.mem_Ico] at hm_mem
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have hm_pos : 0 < m := by omega
  let mp : ℕ+ := ⟨m, hm_pos⟩
  have hmiss : ∀ x : ℕ+, f x ≠ mp := by
    intro x hfx
    have hfx_val : (f x : ℕ) = m := congrArg PNat.val hfx
    by_cases hxle : (x : ℕ) ≤ 2 ^ (k + 3)
    · have hx_mem : (x : ℕ) - 1 ∈ (Finset.range (2 ^ (k + 3))).filter
          (fun t : ℕ => (f ⟨t + 1, Nat.succ_pos t⟩ : ℕ) = m) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by have := x.pos; omega, ?_⟩
        have hxeq : (⟨(x : ℕ) - 1 + 1, Nat.succ_pos ((x : ℕ) - 1)⟩ : ℕ+) = x := by
          apply PNat.eq
          have := x.pos
          change (x : ℕ) - 1 + 1 = (x : ℕ)
          omega
        rw [hxeq]
        exact hfx_val
      have hcard_pos : 0 < ((Finset.range (2 ^ (k + 3))).filter
          (fun t : ℕ => (f ⟨t + 1, Nat.succ_pos t⟩ : ℕ) = m)).card :=
        Finset.card_pos.mpr ⟨(x : ℕ) - 1, hx_mem⟩
      omega
    · have hpow_le : 2 ^ k ≤ 2 ^ (k + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hNx : N₀ ≤ x := by
        rw [← PNat.coe_le_coe]
        omega
      have hlin := hN₀ x hNx
      have hpow_eq : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
        calc 2 ^ (k + 3) = 2 ^ ((k + 1) + 2) := by ring_nf
          _ = 2 ^ (k + 1) * 2 ^ 2 := by rw [pow_add]
          _ = 4 * 2 ^ (k + 1) := by ring
      omega
  have hleM : mp ≤ M := hM hmiss
  rw [← PNat.coe_le_coe] at hleM
  change m ≤ (M : ℕ) at hleM
  omega

end OMA.R_Erdos422_erdos_422_R3
