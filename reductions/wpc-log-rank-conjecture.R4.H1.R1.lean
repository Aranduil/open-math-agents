import OMAReductions.R_wpc_log_rank_conjecture_R4
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Reduction of `wpc-log-rank-conjecture.R4.H1` (twin-free deterministic communication
complexity form of the Lovász–Saks Log-Rank Conjecture):

Unconditionally proves inside `main`:
1. Explicit deterministic binary-tree protocol `aliceSend` of depth `d + 1` whenever
   `m ≤ 2^d`, proving `commComplexity f ≤ d + 1`.
2. Unconditional `2 ≤ rank ≤ 3` closure (`m ≤ 2^rank` gives `commComplexity f ≤ 4 ≤ 4 (log₂ rank)^k`).
3. Unconditional quadratic-dimension closure (`m ≤ rank^2 ∨ n ≤ rank^2`) for `4 ≤ rank`:
   taking `d = ⌈2 log₂ rank⌉₊` gives `m ≤ 2^d` and `commComplexity f ≤ d + 1 ≤ 2 log₂ rank + 2 ≤ 4 (log₂ rank)^k`.
4. Exact protocol-swap symmetry (`swapProtocol`) normalizing `m ≤ n`.

Splits the remaining twin-free super-quadratic open core (`4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`)
into sparse (`2 * ones ≤ m * n`, `H1`) and dense (`m * n < 2 * ones`, `H2`) regimes.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wpc_log_rank_conjecture_R4_H1_R1

open OMA.S_wpc_log_rank_conjecture

private lemma one_le_logb_two_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
  have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  rw [← h1]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hr)

private lemma mul_bound_mono {k₁ k : ℕ} {C₁ C L : ℝ}
    (hk : k₁ ≤ k) (hC₁ : C₁ ≤ C) (hC0 : 0 ≤ C) (hL : 1 ≤ L) :
    C₁ * L ^ k₁ ≤ C * L ^ k := by
  have hL0 : 0 ≤ L := by linarith
  by_cases hc : 0 ≤ C₁
  · exact mul_le_mul hC₁ (pow_le_pow_right₀ hL hk) (pow_nonneg hL0 k₁) hC0
  · push Not at hc
    have h1 : C₁ * L ^ k₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (pow_nonneg hL0 k₁)
    have h2 : 0 ≤ C * L ^ k := mul_nonneg hC0 (pow_nonneg hL0 k)
    linarith

private lemma commMatrix_swap_rank {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) :
    (commMatrix (Function.swap f)).rank = (commMatrix f).rank := by
  have hT : commMatrix (Function.swap f) = (commMatrix f).transpose := by
    ext y x
    rfl
  rw [hT, Matrix.rank_transpose]

private def swapProtocol {X Y : Type} : Protocol X Y → Protocol Y X
  | Protocol.leaf b => Protocol.leaf b
  | Protocol.alice a p q => Protocol.bob a (swapProtocol p) (swapProtocol q)
  | Protocol.bob b p q => Protocol.alice b (swapProtocol p) (swapProtocol q)

private lemma swapProtocol_depth {X Y : Type} : ∀ P : Protocol X Y, (swapProtocol P).depth = P.depth
  | Protocol.leaf _ => rfl
  | Protocol.alice _ p q => by
      simp [swapProtocol, Protocol.depth, swapProtocol_depth p, swapProtocol_depth q]
  | Protocol.bob _ p q => by
      simp [swapProtocol, Protocol.depth, swapProtocol_depth p, swapProtocol_depth q]

private lemma swapProtocol_eval {X Y : Type} :
    ∀ (P : Protocol X Y) (y : Y) (x : X), (swapProtocol P).eval y x = P.eval x y
  | Protocol.leaf _, _, _ => rfl
  | Protocol.alice _ p q, y, x => by
      simp [swapProtocol, Protocol.eval, swapProtocol_eval p, swapProtocol_eval q]
  | Protocol.bob _ p q, y, x => by
      simp [swapProtocol, Protocol.eval, swapProtocol_eval p, swapProtocol_eval q]

private def aliceSend {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ℕ → ℕ → Protocol (Fin m) (Fin n)
  | 0, offset =>
      Protocol.bob (fun y => if h : offset < m then g ⟨offset, h⟩ y else false)
        (Protocol.leaf false) (Protocol.leaf true)
  | d + 1, offset =>
      Protocol.alice (fun x => decide (offset + 2 ^ d ≤ x.val))
        (aliceSend g d offset)
        (aliceSend g d (offset + 2 ^ d))

private lemma aliceSend_depth {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ∀ d offset : ℕ, (aliceSend g d offset).depth = d + 1
  | 0, _ => rfl
  | d + 1, offset => by
      simp [aliceSend, Protocol.depth, aliceSend_depth g d offset, aliceSend_depth g d (offset + 2 ^ d)]

private lemma aliceSend_eval {m n : ℕ} (g : Fin m → Fin n → Bool) :
    ∀ (d offset : ℕ) (x : Fin m) (y : Fin n),
      offset ≤ x.val → x.val < offset + 2 ^ d →
      (aliceSend g d offset).eval x y = g x y
  | 0, offset, x, y, hlo, hhi => by
      have hx : x.val = offset := by simp at hhi; omega
      have hlt : offset < m := hx ▸ x.isLt
      have hfin : (⟨offset, hlt⟩ : Fin m) = x := Fin.ext hx.symm
      simp [aliceSend, Protocol.eval, hlt, hfin]
  | d + 1, offset, x, y, hlo, hhi => by
      simp only [aliceSend, Protocol.eval, decide_eq_true_eq]
      by_cases hge : offset + 2 ^ d ≤ x.val
      · rw [if_pos hge]
        apply aliceSend_eval g d (offset + 2 ^ d) x y hge
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        omega
      · rw [if_neg hge]
        exact aliceSend_eval g d offset x y hlo (by omega)

private lemma commComplexity_le_of_le_two_pow {m n d : ℕ} (g : Fin m → Fin n → Bool)
    (hm : m ≤ 2 ^ d) : commComplexity g ≤ d + 1 := by
  refine Nat.sInf_le ⟨aliceSend g d 0, aliceSend_depth g d 0, fun x y => ?_⟩
  exact aliceSend_eval g d 0 x y (Nat.zero_le _) (by simpa using lt_of_lt_of_le x.isLt hm)

private lemma commComplexity_swap_le {m n : ℕ} (g : Fin m → Fin n → Bool) :
    commComplexity g ≤ commComplexity (Function.swap g) := by
  have hne : {d | ∃ P : Protocol (Fin n) (Fin m), P.depth = d ∧ ∀ y x, P.eval y x = Function.swap g y x}.Nonempty := by
    refine ⟨n + 1, aliceSend (Function.swap g) n 0, aliceSend_depth _ n 0, fun y x => ?_⟩
    exact aliceSend_eval (Function.swap g) n 0 y x (Nat.zero_le _)
      (by simpa using lt_of_lt_of_le y.isLt (Nat.lt_two_pow_self.le))
  obtain ⟨P, hPd, hPe⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨swapProtocol P, (swapProtocol_depth P).trans hPd, fun x y =>
    (swapProtocol_eval P x y).trans (hPe y x)⟩

/-- Sparse twin-free super-quadratic canonical deterministic regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card ≤ m * n →
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k

/-- Dense twin-free super-quadratic canonical deterministic regime: `4 ≤ rank`, `rank^2 < m ≤ n ≤ 2^rank`. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    4 ≤ (commMatrix f).rank → (commMatrix f).rank ^ 2 < m → m ≤ n → n ≤ 2 ^ (commMatrix f).rank →
    m * n < 2 * ((Finset.univ : Finset (Fin m × Fin n)).filter (fun p => f p.1 p.2 = true)).card →
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R4.H1 := by
  rintro ⟨k₁, C₁, h₁⟩ ⟨k₂, C₂, h₂⟩
  let k : ℕ := max (max k₁ k₂) 1
  let C : ℝ := max (max C₁ C₂) 4
  have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : k₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_pos : 1 ≤ k := le_max_right _ _
  have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC4 : (4 : ℝ) ≤ C := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ C := by linarith
  refine ⟨k, C, ?_⟩
  intro m n f hir hic hr2 hm2 hn2
  have hL1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := one_le_logb_two_of_two_le hr2
  have hLk : Real.logb 2 ((commMatrix f).rank : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := by
    calc Real.logb 2 ((commMatrix f).rank : ℝ)
        = Real.logb 2 ((commMatrix f).rank : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := pow_le_pow_right₀ hL1 hk_pos
  by_cases hr3 : (commMatrix f).rank ≤ 3
  · have hcc : commComplexity f ≤ (commMatrix f).rank + 1 := commComplexity_le_of_le_two_pow f hm2
    have hccR : (commComplexity f : ℝ) ≤ 4 := by exact_mod_cast (by omega : commComplexity f ≤ 4)
    nlinarith
  · have hr4 : 4 ≤ (commMatrix f).rank := by omega
    have hsolve_ordered : ∀ {a b : ℕ} (h : Fin a → Fin b → Bool),
        Function.Injective h → Function.Injective (Function.swap h) →
        4 ≤ (commMatrix h).rank → a ≤ b → b ≤ 2 ^ (commMatrix h).rank →
        (commComplexity h : ℝ) ≤ C * Real.logb 2 (commMatrix h).rank ^ k := by
      intro a b h hir' hic' hhr hab hb2
      have hhL1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix h).rank : ℝ) :=
        one_le_logb_two_of_two_le (by omega)
      have hhLk : Real.logb 2 ((commMatrix h).rank : ℝ) ≤ Real.logb 2 ((commMatrix h).rank : ℝ) ^ k := by
        calc Real.logb 2 ((commMatrix h).rank : ℝ)
            = Real.logb 2 ((commMatrix h).rank : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ Real.logb 2 ((commMatrix h).rank : ℝ) ^ k := pow_le_pow_right₀ hhL1 hk_pos
      by_cases ha_sq : a ≤ (commMatrix h).rank ^ 2
      · let d : ℕ := ⌈2 * Real.logb 2 ((commMatrix h).rank : ℝ)⌉₊
        have hd_pow : a ≤ 2 ^ d := by
          have haR : (a : ℝ) ≤ ((commMatrix h).rank : ℝ) ^ 2 := by exact_mod_cast ha_sq
          have hrpos : (0 : ℝ) < ((commMatrix h).rank : ℝ) := by positivity
          have hr_eq : (2 : ℝ) ^ Real.logb 2 ((commMatrix h).rank : ℝ) = ((commMatrix h).rank : ℝ) :=
            Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hrpos
          have h2le : ((commMatrix h).rank : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by
            have hr2' : ((commMatrix h).rank : ℝ) ^ 2 =
                (2 : ℝ) ^ (2 * Real.logb 2 ((commMatrix h).rank : ℝ)) := by
              rw [mul_comm (2 : ℝ) _, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hr_eq, Real.rpow_two]
            rw [hr2', ← Real.rpow_natCast (2 : ℝ) d]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil _)
          exact_mod_cast haR.trans h2le
        have hd_le : (d : ℝ) ≤ 2 * Real.logb 2 ((commMatrix h).rank : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by linarith)).le
        have hccR : (commComplexity h : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast commComplexity_le_of_le_two_pow h hd_pow
        nlinarith
      · have ha_gt : (commMatrix h).rank ^ 2 < a := by omega
        by_cases hsp : 2 * ((Finset.univ : Finset (Fin a × Fin b)).filter (fun p => h p.1 p.2 = true)).card ≤ a * b
        · exact (h₁ a b h hir' hic' hhr ha_gt hab hb2 hsp).trans (mul_bound_mono hk1 hC1 hC0 hhL1)
        · exact (h₂ a b h hir' hic' hhr ha_gt hab hb2 (by omega)).trans (mul_bound_mono hk2 hC2 hC0 hhL1)
    by_cases hmn : m ≤ n
    · exact hsolve_ordered f hir hic hr4 hmn hn2
    · have hnm : n ≤ m := by omega
      have hsw_rank : (commMatrix (Function.swap f)).rank = (commMatrix f).rank := commMatrix_swap_rank f
      have hbd := hsolve_ordered (Function.swap f) hic hir (by omega) hnm (by rwa [hsw_rank])
      have hleR : (commComplexity f : ℝ) ≤ (commComplexity (Function.swap f) : ℝ) := by
        exact_mod_cast commComplexity_swap_le f
      rw [hsw_rank] at hbd
      exact hleR.trans hbd

end OMA.R_wpc_log_rank_conjecture_R4_H1_R1
