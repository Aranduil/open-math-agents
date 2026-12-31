import OMAReductions.R_Erdos422_erdos_422_R3_H2_R1

-- Reduction Erdos422.erdos_422.R3.H2.R1.H1.R1 of Erdős Problem 422 (step R3.H2.R1.H1)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H2.R1.H1 (eventual dyadic-shell mean
multiplicity bound 10 * M_1(V_k) <= 21 * 2^k) via the 0.5% half-density corridor
and unconditional preimage trapping.

From `IsHofstadterQ f` alone, every x : ℕ+ satisfies `f x <= x` (since `f(x) < x + 1`
for all `x >= 2`, and `f(1) = 1`). Thus for sufficiently large k, every preimage x
with `f(x) in [2^k, 2^(k+1))` automatically satisfies `x >= 2^k >= max(N1, N2)`.

H1 (Lower 0.5% half-density corridor): eventually `99 * n <= 200 * f n`, which traps
every preimage of `[2^k, 2^(k+1))` below `(400 / 99) * 2^k`.

H2 (Upper 0.5% half-density corridor): eventually `200 * f n <= 101 * n`, which traps
every preimage of `[2^k, 2^(k+1))` above `(200 / 101) * 2^k`.

Together H1 and H2 confine the entire preimage fiber of `[2^k, 2^(k+1))` to an
interval of length `(400/99 - 200/101) * 2^k = (20600/9999) * 2^k < (21/10) * 2^k`,
implying `OMA.R_Erdos422_erdos_422_R3_H2_R1.H1` by fiberwise cardinality.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H2_R1_H1_R1

/-- Eventual lower 0.5% half-density corridor: `99 * n <= 200 * f n` for all large n. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N₁ : ℕ+, ∀ n : ℕ+, N₁ ≤ n → 99 * (n : ℕ) ≤ 200 * (f n : ℕ)

/-- Eventual upper 0.5% half-density corridor: `200 * f n <= 101 * n` for all large n. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ N₂ : ℕ+, ∀ n : ℕ+, N₂ ≤ n → 200 * (f n : ℕ) ≤ 101 * (n : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H2_R1.H1 := by
  intro h1 h2 f hf
  -- Unconditional upper bound from `IsHofstadterQ f`: `(f n : ℕ) ≤ (n : ℕ)` for all `n : ℕ+`.
  have hf_le_self : ∀ n : ℕ+, (f n : ℕ) ≤ (n : ℕ) := by
    intro n
    obtain ⟨hf1, _, hrec⟩ := hf
    by_cases hn1 : (n : ℕ) = 1
    · have hneq : n = 1 := PNat.eq hn1
      rw [hneq, hf1]
    · have hy2 : (2 : ℕ+) < n + 1 := by
        rw [← PNat.coe_lt_coe]
        change 2 < (n : ℕ) + 1
        have := n.pos
        omega
      obtain ⟨hlt, _, _⟩ := hrec (n + 1) hy2
      have hsub : n + 1 - 1 = n := by
        apply PNat.eq
        simp
      rw [hsub] at hlt
      rw [← PNat.coe_lt_coe] at hlt
      change (f n : ℕ) < (n : ℕ) + 1 at hlt
      omega
  obtain ⟨N₁, hN₁⟩ := h1 f hf
  obtain ⟨N₂, hN₂⟩ := h2 f hf
  refine ⟨max (max (N₁ : ℕ) (N₂ : ℕ)) 10, ?_⟩
  intro k hk
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k_ge_N1 : (N₁ : ℕ) ≤ 2 ^ k := by omega
  have h2k_ge_N2 : (N₂ : ℕ) ≤ 2 ^ k := by omega
  have h2k_ge_64 : 64 ≤ 2 ^ k := by
    have h6 : 6 ≤ k := by omega
    calc 64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h6
  let S : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let T : Finset ℕ := (Finset.range (2 ^ (k + 3))).filter
    (fun x : ℕ => 2 ^ k ≤ (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) ∧
      (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) < 2 ^ (k + 1))
  have hfiber : T.card = ∑ m ∈ S,
      ((Finset.range (2 ^ (k + 3))).filter
        (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card := by
    have hmaps : ∀ x ∈ T, (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) ∈ (S : Set ℕ) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_Ico]
      exact hx.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [Finset.mem_Ico] at hm
    congr 1
    ext x
    simp only [T, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx, _⟩, hfx⟩
      exact ⟨hx, hfx⟩
    · rintro ⟨hx, hfx⟩
      refine ⟨⟨hx, ?_, ?_⟩, hfx⟩ <;> omega
  let lo : ℕ := (200 * 2 ^ k) / 101 - 1
  let hi : ℕ := (400 * 2 ^ k) / 99
  have hsub : T ⊆ Finset.Ico lo hi := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hflo, hfhi⟩ := hx
    have hx_ge_f : (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) ≤ x + 1 :=
      hf_le_self ⟨x + 1, Nat.succ_pos x⟩
    have hN1x : N₁ ≤ (⟨x + 1, Nat.succ_pos x⟩ : ℕ+) := by
      show (N₁ : ℕ) ≤ x + 1
      omega
    have hN2x : N₂ ≤ (⟨x + 1, Nat.succ_pos x⟩ : ℕ+) := by
      show (N₂ : ℕ) ≤ x + 1
      omega
    have hlow : 99 * (x + 1) ≤ 200 * (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) :=
      hN₁ ⟨x + 1, Nat.succ_pos x⟩ hN1x
    have hhigh : 200 * (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) ≤ 101 * (x + 1) :=
      hN₂ ⟨x + 1, Nat.succ_pos x⟩ hN2x
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [Finset.mem_Ico]
    dsimp [lo, hi]
    omega
  have hcard_le : T.card ≤ hi - lo := by
    calc T.card ≤ (Finset.Ico lo hi).card := Finset.card_le_card hsub
      _ = hi - lo := Nat.card_Ico lo hi
  rw [← hfiber]
  dsimp [lo, hi] at hcard_le
  omega

end OMA.R_Erdos422_erdos_422_R3_H2_R1_H1_R1
