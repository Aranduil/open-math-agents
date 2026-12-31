import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1

/-
# Unconditional Exact-Maximal-Size NAND Circuit Padding (`padCircuit`) for `ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H1`

Reduces `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1.H1` (Impagliazzo–Wigderson worst-case
exponential NAND circuit lower bound for `E`) by proving **TWO UNCONDITIONAL CIRCUIT THEOREMS**
inside `main`:
1. **Maximal-Threshold Existence (`exists_max_gate_count`):** whenever `1 ≤ c` and `s ^ c < 2 ^ k`,
   there exists `s_max ≥ s` hitting the exact upper threshold `s_max ^ c < 2 ^ k ≤ (s_max + 1) ^ c`.
2. **Exact-Size NAND Circuit Padding (`padCircuit`):** for every well-formed `k`-input NAND circuit
   `(s, g)` and every `s' ≥ s`, inserting `Δ := s' - s` dummy `(0, 0)` gates at wires `k + 1 .. k + Δ`
   and shifting every original gate index `t > k` and wire reference `> k` by `+Δ` yields a
   well-formed `k`-input NAND circuit `(s', g')` whose unique valuation `v'` on EVERY input
   `z : Fin k → Bool` satisfies `v' (k + s') = v (k + s)` identically!

Hence defeating ALL circuits of size `s^c < 2^k` reduces unconditionally to defeating ONLY
exact-maximal-size circuits (`s^c < 2^k ∧ 2^k ≤ (s + 1)^c`). Pairs this with a clean `Option Bool`
delimited encoding (`H1`) and the standard encoding-translation closure (`H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H1_R1

open Turing

/- #### Part 1: Maximal Gate Count & Exact-Size NAND Circuit Padding -/

private lemma exists_max_gate_count {k c s : ℕ} (hc : 1 ≤ c) (hs : s ^ c < 2 ^ k) :
    ∃ s_max : ℕ, s ≤ s_max ∧ s_max ^ c < 2 ^ k ∧ 2 ^ k ≤ (s_max + 1) ^ c := by
  have hbound : 2 ^ k ≤ (2 ^ k) ^ c := by
    calc 2 ^ k = (2 ^ k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ k) ^ c := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hc
  have hle : s ≤ 2 ^ k := by
    by_contra hgt
    have h1 : 2 ^ k ≤ s := by omega
    have h2 : (2 ^ k) ^ c ≤ s ^ c := Nat.pow_le_pow_left h1 c
    omega
  -- Descend on `2 ^ k - s`
  suffices ∀ d s0 : ℕ, 2 ^ k - s0 ≤ d → s0 ^ c < 2 ^ k →
      ∃ s_max : ℕ, s0 ≤ s_max ∧ s_max ^ c < 2 ^ k ∧ 2 ^ k ≤ (s_max + 1) ^ c by
    exact this (2 ^ k - s) s le_rfl hs
  intro d
  induction d with
  | zero =>
    intro s0 hd hlt
    have hs0_ge : 2 ^ k ≤ s0 := by omega
    have h2 : (2 ^ k) ^ c ≤ s0 ^ c := Nat.pow_le_pow_left hs0_ge c
    omega
  | succ d ih =>
    intro s0 hd hlt
    by_cases hnext : (s0 + 1) ^ c < 2 ^ k
    · obtain ⟨sm, hsm_le, hsm_lt, hsm_ge⟩ := ih (s0 + 1) (by omega) hnext
      exact ⟨sm, by omega, hsm_lt, hsm_ge⟩
    · exact ⟨s0, le_rfl, hlt, by omega⟩

private def shiftWire (k Δ w : ℕ) : ℕ :=
  if w ≤ k then w else w + Δ

private def padCircuit (k Δ : ℕ) (g : ℕ → ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  if t ≤ k + Δ then (0, 0)
  else (shiftWire k Δ (g (t - Δ)).1, shiftWire k Δ (g (t - Δ)).2)

private lemma padCircuit_wf {k s Δ : ℕ} {g : ℕ → ℕ × ℕ}
    (hg : ∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) :
    ∀ t, k < t → t ≤ k + (s + Δ) → (padCircuit k Δ g t).1 < t ∧ (padCircuit k Δ g t).2 < t := by
  intro t hkt hts
  unfold padCircuit
  split_ifs with hle
  · exact ⟨by omega, by omega⟩
  · have hsub1 : k < t - Δ := by omega
    have hsub2 : t - Δ ≤ k + s := by omega
    have hlt := hg (t - Δ) hsub1 hsub2
    constructor <;> dsimp only [shiftWire] <;> split_ifs <;> omega

private lemma padCircuit_eval {k s Δ : ℕ} (hs : 1 ≤ s) {g : ℕ → ℕ × ℕ}
    (z : Fin k → Bool) (v : ℕ → Bool)
    (hv0 : v 0 = true) (hvz : ∀ i : Fin k, v (i.val + 1) = z i)
    (hvg : ∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) :
    let v' : ℕ → Bool := fun t =>
      if t ≤ k then v t
      else if t ≤ k + Δ then false
      else v (t - Δ)
    v' 0 = true ∧ (∀ i : Fin k, v' (i.val + 1) = z i) ∧
    (∀ t, k < t → t ≤ k + (s + Δ) →
      v' t = !(v' (padCircuit k Δ g t).1 && v' (padCircuit k Δ g t).2)) ∧
    v' (k + (s + Δ)) = v (k + s) := by
  intro v'
  have hv'0 : v' 0 = true := by dsimp only [v']; rw [if_pos (Nat.zero_le k), hv0]
  have hv'z : ∀ i : Fin k, v' (i.val + 1) = z i := by
    intro i; dsimp only [v']; rw [if_pos (Nat.succ_le_of_lt i.isLt), hvz i]
  have hv'_shift : ∀ w, v' (shiftWire k Δ w) = v w := by
    intro w
    dsimp only [v', shiftWire]
    by_cases hw : w ≤ k
    · simp [hw]
    · have h1 : ¬ w + Δ ≤ k := by omega
      have h2 : ¬ w + Δ ≤ k + Δ := by omega
      simp [hw, h1, h2]
  have hv'g : ∀ t, k < t → t ≤ k + (s + Δ) →
      v' t = !(v' (padCircuit k Δ g t).1 && v' (padCircuit k Δ g t).2) := by
    intro t hkt hts
    unfold padCircuit
    split_ifs with hle
    · dsimp only [v']
      rw [if_neg (by omega), if_pos hle, if_pos (Nat.zero_le k), hv0]
      rfl
    · have hsub1 : k < t - Δ := by omega
      have hsub2 : t - Δ ≤ k + s := by omega
      dsimp only [v']
      rw [if_neg (by omega), if_neg hle]
      change v (t - Δ) = !(v' (shiftWire k Δ (g (t - Δ)).1) && v' (shiftWire k Δ (g (t - Δ)).2))
      rw [hv'_shift, hv'_shift]
      exact hvg (t - Δ) hsub1 hsub2
  have hv'_out : v' (k + (s + Δ)) = v (k + s) := by
    dsimp only [v']
    rw [if_neg (by omega), if_neg (by omega), show k + (s + Δ) - Δ = k + s by omega]
  exact ⟨hv'0, hv'z, hv'g, hv'_out⟩

private def dblNandCircuit (k : ℕ) (t : ℕ) : ℕ × ℕ :=
  if t = k + 1 then (k, k) else (k + 1, k + 1)

private lemma dblNandCircuit_wf (k : ℕ) :
    ∀ t, k < t → t ≤ k + 2 → (dblNandCircuit k t).1 < t ∧ (dblNandCircuit k t).2 < t := by
  intro t h1 h2
  unfold dblNandCircuit
  split_ifs <;> omega

private lemma dblNandCircuit_eval (k : ℕ) (z : Fin k → Bool) (v : ℕ → Bool)
    (hv0 : v 0 = true) (hvz : ∀ i : Fin k, v (i.val + 1) = z i) :
    let v2 : ℕ → Bool := fun t =>
      if t ≤ k then v t
      else if t = k + 1 then !(v k)
      else v k
    v2 0 = true ∧ (∀ i : Fin k, v2 (i.val + 1) = z i) ∧
    (∀ t, k < t → t ≤ k + 2 →
      v2 t = !(v2 (dblNandCircuit k t).1 && v2 (dblNandCircuit k t).2)) ∧
    v2 (k + 2) = v k := by
  intro v2
  refine ⟨by dsimp only [v2]; rw [if_pos (Nat.zero_le k), hv0],
    fun i => by dsimp only [v2]; rw [if_pos (Nat.succ_le_of_lt i.isLt), hvz i], ?_,
    by dsimp only [v2]; rw [if_neg (by omega), if_neg (by omega)]⟩
  intro t h1 h2
  unfold dblNandCircuit
  by_cases ht1 : t = k + 1
  · subst ht1
    dsimp only [v2]
    rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_pos le_rfl]
    cases v k <;> rfl
  · have ht2 : t = k + 2 := by omega
    subst ht2
    dsimp only [v2]
    rw [if_neg ht1, if_neg (by omega), if_neg ht1, if_neg (by omega), if_pos rfl]
    cases v k <;> rfl

private lemma exists_run_circuit (k s : ℕ) (g : ℕ → ℕ × ℕ)
    (hg : ∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) (z : Fin k → Bool) :
    ∃ v : ℕ → Bool, v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
      ∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2) := by
  induction s with
  | zero =>
    refine ⟨fun t => if t = 0 then true else if ht : t - 1 < k then z ⟨t - 1, ht⟩ else false,
      by simp, fun i => by simp, fun t h1 h2 => by omega⟩
  | succ s ih =>
    obtain ⟨v, hv0, hvz, hvg⟩ := ih fun t h1 h2 => hg t h1 (by omega)
    have hlt := hg (k + (s + 1)) (by omega) le_rfl
    refine ⟨Function.update v (k + (s + 1))
      (!(v (g (k + (s + 1))).1 && v (g (k + (s + 1))).2)), ?_, fun i => ?_, fun t h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by omega), hv0]
    · rw [Function.update_of_ne (by have := i.isLt; omega), hvz]
    · rcases Nat.lt_or_ge t (k + (s + 1)) with h | h
      · have hlt' := hg t h1 h2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hvg t h1 (by omega)]
      · obtain rfl : t = k + (s + 1) := by omega
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]

private lemma run_unique_circuit (k s : ℕ) (g : ℕ → ℕ × ℕ)
    (hg : ∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) (z : Fin k → Bool)
    (v w : ℕ → Bool) (hv0 : v 0 = true) (hvz : ∀ i : Fin k, v (i.val + 1) = z i)
    (hvg : ∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2))
    (hw0 : w 0 = true) (hwz : ∀ i : Fin k, w (i.val + 1) = z i)
    (hwg : ∀ t, k < t → t ≤ k + s → w t = !(w (g t).1 && w (g t).2)) :
    ∀ t, t ≤ k + s → v t = w t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [hv0, hw0]
    · rcases Nat.lt_or_ge k t with hkt | hkt
      · have hlt := hg t hkt ht
        rw [hvg t hkt ht, hwg t hkt ht, ih _ hlt.1 (by omega), ih _ hlt.2 (by omega)]
      · have h1 := hvz ⟨t - 1, by omega⟩
        have h2 := hwz ⟨t - 1, by omega⟩
        simp only [Nat.sub_add_cancel hpos] at h1 h2
        rw [h1, h2]

/-- Some function `F` in `E` (computable in polytime under the `Option Bool`-delimited pair
encoding) with `1 ≤ c` and `1 ≤ k₀` errs against every exact-maximal-size well-formed NAND circuit
(`s ^ c < 2 ^ k ≤ (s + 1) ^ c`). -/
def H1 : Prop :=
  let enc : List Bool × List Bool → List (Option Bool) :=
    fun p => p.1.map some ++ [none] ++ p.2.map some
  ∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), 1 ≤ c ∧ 1 ≤ k₀ ∧
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) F) ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ), s ^ c < 2 ^ k → 2 ^ k ≤ (s + 1) ^ c →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      ∃ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) ∧
        v (k + s) ≠ F (List.replicate (2 ^ k) false, List.ofFn z)

/-- Machine-model encoding bridge: every Boolean function on pairs of bitstrings computable in
polynomial time under the `Option Bool`-delimited encoding satisfies `ComplexityTheory.IsPolyTime`. -/
def H2 : Prop :=
  let enc : List Bool × List Bool → List (Option Bool) :=
    fun p => p.1.map some ++ [none] ++ p.2.map some
  ∀ F : (List Bool × List Bool) → Bool,
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) F) →
    ComplexityTheory.IsPolyTime F

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1.H1 := fun h1 h2 => by
  obtain ⟨F, c, k₀, hc, hk0, hFenc, hhard⟩ := h1
  refine ⟨F, c, max k₀ (c + 1), h2 F hFenc, ?_⟩
  intro k hk s g hs hwf
  have hk_ge_k0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk_gt_c : c < k := by have := le_trans (le_max_right _ _) hk; omega
  have h2lt : 2 ^ c < 2 ^ k := Nat.pow_lt_pow_right (by decide) hk_gt_c
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · obtain ⟨s_max, hs2_le, hsm_lt, hsm_ge⟩ := exists_max_gate_count hc h2lt
    let Δ := s_max - 2
    have hs_eq : 2 + Δ = s_max := by omega
    have hpad_wf : ∀ t, k < t → t ≤ k + s_max →
        (padCircuit k Δ (dblNandCircuit k) t).1 < t ∧
        (padCircuit k Δ (dblNandCircuit k) t).2 < t := by
      rw [← hs_eq]
      exact padCircuit_wf (dblNandCircuit_wf k)
    obtain ⟨z, w, hw0, hwz, hwg, hneq⟩ := hhard k hk_ge_k0 s_max (padCircuit k Δ (dblNandCircuit k))
      hsm_lt hsm_ge hpad_wf
    obtain ⟨v, hv0, hvz, hvg⟩ := exists_run_circuit k 0 g hwf z
    let v2 : ℕ → Bool := fun t => if t ≤ k then v t else if t = k + 1 then !(v k) else v k
    have h2 := dblNandCircuit_eval k z v hv0 hvz
    let v' : ℕ → Bool := fun t => if t ≤ k then v2 t else if t ≤ k + Δ then false else v2 (t - Δ)
    have hp := padCircuit_eval (k := k) (s := 2) (Δ := Δ) (by decide) (g := dblNandCircuit k)
      z v2 h2.1 h2.2.1 h2.2.2.1
    have huniq := run_unique_circuit k s_max (padCircuit k Δ (dblNandCircuit k)) hpad_wf z w v'
      hw0 hwz hwg hp.1 hp.2.1 (by simpa only [hs_eq] using hp.2.2.1) (k + s_max) le_rfl
    have hout : w (k + s_max) = v (k + 0) := by
      rw [huniq, ← hs_eq, Nat.add_zero]
      exact hp.2.2.2.trans h2.2.2.2
    rw [hout] at hneq
    exact ⟨z, v, hv0, hvz, hvg, hneq⟩
  · obtain ⟨s_max, hs_le, hsm_lt, hsm_ge⟩ := exists_max_gate_count hc hs
    let Δ := s_max - s
    have hs_eq : s + Δ = s_max := by omega
    have hpad_wf : ∀ t, k < t → t ≤ k + s_max →
        (padCircuit k Δ g t).1 < t ∧ (padCircuit k Δ g t).2 < t := by
      rw [← hs_eq]
      exact padCircuit_wf hwf
    obtain ⟨z, w, hw0, hwz, hwg, hneq⟩ := hhard k hk_ge_k0 s_max (padCircuit k Δ g)
      hsm_lt hsm_ge hpad_wf
    obtain ⟨v, hv0, hvz, hvg⟩ := exists_run_circuit k s g hwf z
    let v' : ℕ → Bool := fun t => if t ≤ k then v t else if t ≤ k + Δ then false else v (t - Δ)
    have hp := padCircuit_eval (k := k) (s := s) (Δ := Δ) hs_pos (g := g) z v hv0 hvz hvg
    have huniq := run_unique_circuit k s_max (padCircuit k Δ g) hpad_wf z w v'
      hw0 hwz hwg hp.1 hp.2.1 (by simpa only [hs_eq] using hp.2.2.1) (k + s_max) le_rfl
    have hout : w (k + s_max) = v (k + s) := by
      rw [huniq, ← hs_eq]
      exact hp.2.2.2
    rw [hout] at hneq
    exact ⟨z, v, hv0, hvz, hvg, hneq⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H1_R1
