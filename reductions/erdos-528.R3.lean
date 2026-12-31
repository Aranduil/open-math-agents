import OMAStatements.S_erdos_528

/-!
# Exact 1D Self-Avoiding Walk Classification (`f n 1 = 2`, `C 1 = 1`) and `k ≥ 2` Split for Erdős Problem 528

Unconditionally proves the complete 1-dimensional case `k = 1`:
1. For every `n ≥ 1`, there are exactly two `n`-step self-avoiding walks in `ℤ¹` starting at `0`,
   namely `i ↦ i` and `i ↦ -i` (since step reversal immediately collides with the previous vertex),
   giving `f n 1 = 2`.
2. Hence `(f n 1 : ℝ) ^ (1 / (n : ℝ)) = 2 ^ (1 / (n : ℝ)) → 1`, establishing existence of the
   limit at `k = 1`, the exact value `C 1 = 1`, and the trivial bounds `1 ≤ C 1 ≤ 2 * 1 - 1`.

Splits the remaining `k ≥ 2` content of Erdős Problem 528 cleanly into:
- `H1`: Hammersley–Morton limit existence, trivial bounds `k ≤ C k ≤ 2 * k - 1` for all `k ≥ 2`,
  and the 2D connective-constant enclosure `2.62 ≤ C 2 ≤ 2.696`;
- `H2`: Kesten's high-dimensional asymptotic `C k - (2 * k - 1 - 1 / (2 * k)) = O(1 / k^2)`.
-/

namespace OMA.R_erdos_528_R3

open Filter Asymptotics OMA.S_erdos_528
open scoped Topology

private def walkPos (n : ℕ) : Fin (n + 1) → (Fin 1 → ℤ) :=
  fun i _ => (i : ℤ)

private def walkNeg (n : ℕ) : Fin (n + 1) → (Fin 1 → ℤ) :=
  fun i _ => -(i : ℤ)

private lemma isSAW_walkPos (n : ℕ) : IsSelfAvoidingWalk n 1 (walkPos n) := by
  refine ⟨by funext j; simp [walkPos], fun i => ?_, ?_⟩
  · simp only [Fin.sum_univ_one, walkPos, Fin.val_succ, Fin.val_castSucc]
    rw [show (((i : ℕ) + 1 : ℕ) : ℤ) - (i : ℤ) = 1 by push_cast; ring]
    norm_num
  · intro i j hij
    have h0 : (i : ℤ) = (j : ℤ) := congrFun hij 0
    exact Fin.ext (by omega)

private lemma isSAW_walkNeg (n : ℕ) : IsSelfAvoidingWalk n 1 (walkNeg n) := by
  refine ⟨by funext j; simp [walkNeg], fun i => ?_, ?_⟩
  · simp only [Fin.sum_univ_one, walkNeg, Fin.val_succ, Fin.val_castSucc]
    rw [show -(((i : ℕ) + 1 : ℕ) : ℤ) - -(i : ℤ) = -1 by push_cast; ring]
    norm_num
  · intro i j hij
    have h0 : -(i : ℤ) = -(j : ℤ) := congrFun hij 0
    exact Fin.ext (by omega)

private lemma saw_dim1_eq (n : ℕ) (hn : 1 ≤ n) (w : Fin (n + 1) → (Fin 1 → ℤ))
    (hw : IsSelfAvoidingWalk n 1 w) : w = walkPos n ∨ w = walkNeg n := by
  obtain ⟨hw0, hstep, hinj⟩ := hw
  have hstep1 : ∀ i : Fin n, w i.succ 0 - w i.castSucc 0 = 1 ∨ w i.succ 0 - w i.castSucc 0 = -1 := by
    intro i
    have h := hstep i
    simp only [Fin.sum_univ_one] at h
    exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h
  have h0 : w 0 0 = 0 := congrFun hw0 0
  have h1 : w ⟨1, by omega⟩ 0 = 1 ∨ w ⟨1, by omega⟩ 0 = -1 := by
    have hs := hstep1 ⟨0, hn⟩
    have h0' : (⟨0, hn⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
    rw [h0', h0] at hs
    simpa using hs
  rcases h1 with hpos | hneg
  · left
    have hall : ∀ k (hk : k ≤ n), w ⟨k, by omega⟩ 0 = (k : ℤ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 => exact h0
        | 1 => exact hpos
        | r + 2 =>
          have hr1 : w ⟨r + 1, by omega⟩ 0 = ((r + 1 : ℕ) : ℤ) := ih (r + 1) (by omega) (by omega)
          have hr0 : w ⟨r, by omega⟩ 0 = (r : ℤ) := ih r (by omega) (by omega)
          have hs := hstep1 ⟨r + 1, by omega⟩
          rcases hs with hup | hdn
          · change w ⟨r + 2, by omega⟩ 0 - w ⟨r + 1, by omega⟩ 0 = 1 at hup
            push_cast at hr1 ⊢
            omega
          · change w ⟨r + 2, by omega⟩ 0 - w ⟨r + 1, by omega⟩ 0 = -1 at hdn
            have hcol : w ⟨r + 2, by omega⟩ = w ⟨r, by omega⟩ := by
              funext j
              have hj : j = 0 := Subsingleton.elim j 0
              subst hj
              push_cast at hr1
              omega
            have heq := congrArg Fin.val (hinj hcol)
            simp at heq
    funext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hall i.val (by omega)
  · right
    have hall : ∀ k (hk : k ≤ n), w ⟨k, by omega⟩ 0 = -(k : ℤ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 => exact h0
        | 1 => exact hneg
        | r + 2 =>
          have hr1 : w ⟨r + 1, by omega⟩ 0 = -((r + 1 : ℕ) : ℤ) := ih (r + 1) (by omega) (by omega)
          have hr0 : w ⟨r, by omega⟩ 0 = -(r : ℤ) := ih r (by omega) (by omega)
          have hs := hstep1 ⟨r + 1, by omega⟩
          rcases hs with hup | hdn
          · change w ⟨r + 2, by omega⟩ 0 - w ⟨r + 1, by omega⟩ 0 = 1 at hup
            have hcol : w ⟨r + 2, by omega⟩ = w ⟨r, by omega⟩ := by
              funext j
              have hj : j = 0 := Subsingleton.elim j 0
              subst hj
              push_cast at hr1
              omega
            have heq := congrArg Fin.val (hinj hcol)
            simp at heq
          · change w ⟨r + 2, by omega⟩ 0 - w ⟨r + 1, by omega⟩ 0 = -1 at hdn
            push_cast at hr1 ⊢
            omega
    funext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hall i.val (by omega)

private lemma f_dim1 (n : ℕ) (hn : 1 ≤ n) : f n 1 = 2 := by
  unfold f
  have hset : {w : Fin (n + 1) → (Fin 1 → ℤ) | IsSelfAvoidingWalk n 1 w} =
      {walkPos n, walkNeg n} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact saw_dim1_eq n hn w
    · rintro (rfl | rfl)
      · exact isSAW_walkPos n
      · exact isSAW_walkNeg n
  have hne : walkPos n ≠ walkNeg n := by
    intro h
    have h1 := congrFun (congrFun h ⟨1, by omega⟩) 0
    simp [walkPos, walkNeg] at h1
  rw [hset, Set.ncard_pair hne]

private lemma tendsto_dim1 :
    Tendsto (fun n : ℕ => (f n 1 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ((2 : ℝ) ^ (0 : ℝ))) := by
    have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    exact (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hinv
  rw [Real.rpow_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [f_dim1 n hn]
  norm_num

private lemma C_one_eq : C 1 = 1 :=
  tendsto_dim1.limUnder_eq

/-- Higher-dimensional (`k ≥ 2`) limit existence, trivial bounds `k ≤ C k ≤ 2 * k - 1`,
and the 2D connective-constant enclosure `2.62 ≤ C 2 ≤ 2.696`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k →
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k))) ∧
  (∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ C k ∧ C k ≤ 2 * k - 1) ∧
  (2.62 ≤ C 2 ∧ C 2 ≤ 2.696)

/-- Kesten's high-dimensional asymptotic expansion `C k = 2k - 1 - 1/(2k) + O(1/k²)`. -/
def H2 : Prop :=
  (fun k : ℕ => C k - (2 * k - 1 - 1 / (2 * k))) =O[atTop]
    (fun k : ℕ => 1 / (k : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_528.main := by
  rintro ⟨hlim, htriv, h2d⟩ hkesten
  refine ⟨?_, ?_, hkesten, h2d⟩
  · intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [C_one_eq]
      exact tendsto_dim1
    · exact hlim k (by omega)
  · intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [C_one_eq]
      norm_num
    · exact htriv k (by omega)

end OMA.R_erdos_528_R3
