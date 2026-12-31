import OMAReductions.R_Erdos422_erdos_422_R1

-- Reduction Erdos422.erdos_422.R1.H2.R2 of step Erdos422.erdos_422.R1.H2
-- Credit: @granaria

/-
Reduction R2 of Erdos422.erdos_422.R1.H2 via the exact pure-ℕ arrival vs. collision-excess
conservation law on dyadic shells V_k = [2^k, 2^(k+1)) at horizon 2^(k+3):

  #{m ∈ V_k : c_g(2^(k+3), m) = 0} + #{x ∈ [1, 2^(k+3)] : g x ∈ V_k}
    = |V_k| + ∑_{m ∈ V_k} (c_g(2^(k+3), m) - 1).

H1 is the eventual 1%-wide half-density corridor 0.495 n ≤ g(n) ≤ 0.505 n
(99 * n ≤ 200 * g n ∧ 200 * g n ≤ 101 * n), a direct consequence of Pinn's conjecture
g(n) / n → 1/2. It forces both shell closure after 2^(k+3) and the sharp arrival ceiling
T(V_k) < 2.07 * 2^k for all k ≥ 8 (since 400/99 - 200/101 ≈ 2.0602).

H2 is the complementary dyadic collision-excess lower bound ∑_{m ∈ V_k} (c_g(2^(k+3), m) - 1) ≥ 1.07 * 2^k
for arbitrarily large k (empirically ≈ 1.137 * 2^k on all 11/11 shells V_8..V_18 of classical Q).

Both hypotheses are non-vacuous, independent, and strictly weaker than Erdos422.erdos_422.R1.H2
(g(n) = ⌈n/2⌉ satisfies H1 without omitting any integer; g(n) = ⌈n/3⌉ satisfies H2 without
omitting any integer). Together H1 and H2 force missed values in arbitrarily high dyadic shells.
-/

namespace OMA.R_Erdos422_erdos_422_R1_H2_R2

/-- Half-density 1% corridor: every pure-ℕ Hofstadter Q-sequence eventually satisfies
99 * n ≤ 200 * g n ∧ 200 * g n ≤ 101 * n. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 99 * n ≤ 200 * g n ∧ 200 * g n ≤ 101 * n

/-- Dyadic collision-excess overdispersion: for arbitrarily large k, the truncated collision
excess ∑_{m ∈ [2^k, 2^(k+1))} (c_g(2^(k+3), m) - 1) at horizon 2^(k+3) is at least 1.07 * 2^k. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      107 * 2 ^ k ≤ 100 * ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card - 1)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R1.H2 := by
  intro h1 h2 g hg0 hg1 hg2 hgpos hgrec N
  have hgle : ∀ n : ℕ, g n ≤ n := by
    intro n
    match n with
    | 0 => simp [hg0]
    | 1 => simp [hg1]
    | n + 2 =>
      have h := (hgrec (n + 3) (by omega)).1
      have heq : n + 3 - 1 = n + 2 := by omega
      rw [heq] at h
      omega
  obtain ⟨N₀, hN₀⟩ := h1 g hg0 hg1 hg2 hgpos hgrec
  obtain ⟨k, hk, hE⟩ := h2 g hg0 hg1 hg2 hgpos hgrec (max (max N N₀) 8 + 1)
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k_ge : 256 ≤ 2 ^ k := by
    have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    exact hpow
  let S : Finset ℕ := (Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => 2 ^ k ≤ g x ∧ g x < 2 ^ (k + 1))
  have hT_eq : S.card = ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => g x = m)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.Ico (2 ^ k) (2 ^ (k + 1)))]
    · refine Finset.sum_congr rfl ?_
      intro m hm
      congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
      constructor
      · rintro ⟨⟨hx, hrange⟩, hgx⟩
        exact ⟨hx, hgx⟩
      · rintro ⟨hx, hgx⟩
        exact ⟨⟨hx, by rw [hgx]; exact hm⟩, hgx⟩
    · intro x hx
      have hx' : x ∈ S := hx
      rw [Finset.mem_filter] at hx'
      rw [Finset.mem_coe, Finset.mem_Ico]
      exact hx'.2
  have hS_sub : S ⊆ Finset.Icc ((200 * 2 ^ k) / 101) ((400 * 2 ^ k) / 99) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    have hx_ge_N0 : N₀ ≤ x := by
      have := hgle x
      omega
    have hcor := hN₀ x hx_ge_N0
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hS_le : S.card ≤ (400 * 2 ^ k) / 99 + 1 - (200 * 2 ^ k) / 101 := by
    have hc := Finset.card_le_card hS_sub
    rw [Nat.card_Icc] at hc
    exact hc
  have h100T : 100 * S.card < 207 * 2 ^ k := by
    omega
  have hex : ∃ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
      ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => g x = m)).card = 0 := by
    by_contra hall
    push Not at hall
    have hsum : S.card =
        2 ^ k + ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => g x = m)).card - 1) := by
      rw [hT_eq]
      have hterm : ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => g x = m)).card =
          ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            (1 + (((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x => g x = m)).card - 1)) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hne := hall m hm
        omega
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      have hdiff : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [hdiff]
    omega
  obtain ⟨m, hm_mem, hm_zero⟩ := hex
  rw [Finset.mem_Ico] at hm_mem
  refine ⟨m, by omega, ?_⟩
  intro x hx1 hgx
  by_cases hxle : x ≤ 2 ^ (k + 3)
  · have hx_mem : x ∈ (Finset.Icc 1 (2 ^ (k + 3))).filter (fun t => g t = m) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hx1, hxle⟩, hgx⟩
    have hcard_pos : 0 < ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun t => g t = m)).card :=
      Finset.card_pos.mpr ⟨x, hx_mem⟩
    omega
  · have hpow3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hNx : N₀ ≤ x := by omega
    have hcor := hN₀ x hNx
    omega

end OMA.R_Erdos422_erdos_422_R1_H2_R2
