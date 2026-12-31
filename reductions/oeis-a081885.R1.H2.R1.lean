import OMAReductions.R_oeis_a081885_R1
import Mathlib

/-!
# A trimmed counting criterion for post-drop waiting times
Credit: @Zihanbubu. Source: https://oeis.org/A081885.
Starting from the phase split of @vick33, remove one largest residual
from the counting problem. It need only be sublinear, whereas the
remaining order statistics are tested at complete dyadic blocks.
The layer estimate is proved here. The two orbit estimates remain open.
-/

namespace OMA.R_oeis_a081885_R1_H2_R1
open OMA.S_oeis_a081885
open Finset Filter

def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ) (A B : ℕ), (∀ n ∈ s, f n ≤ B) →
    (∀ j : ℕ, j*(j+1)*((s.filter fun n => j < f n).card - 1) ≤ A) →
    ∀ k : ℕ, k * (∑ n ∈ s, (f n - k)) ≤ A + k*(B-k)

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℕ, ∀ r j : ℕ,
    let N := (2^m)^r
    j*(j+1)*(((Icc 1 N).filter fun n => j < b n m - min (b n m) (sInf {t : ℕ |
       (step^[t] ((n:ℚ)+1/(2:ℚ)^m)).den < 2^m})).card - 1) ≤ C*N

def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∀ n ∈ Icc 1 N, ((b n m - min (b n m) (sInf {t : ℕ |
       (step^[t] ((n:ℚ)+1/(2:ℚ)^m)).den < 2^m}) : ℕ) : ℝ) ≤ δ * N

theorem layers : H1 := by
  intro s f A B hb counts
  suffices ∀ d k : ℕ, B ≤ k+d →
      k * (∑ n ∈ s, (f n - k)) ≤ A + k*(B-k) from
    fun k => this B k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [sum_eq_zero (fun n hn => Nat.sub_eq_zero_of_le ((hb n hn).trans (by omega)))]
    simp
  | succ d ih =>
    intro k hk
    by_cases hB : B ≤ k
    · rw [sum_eq_zero (fun n hn => Nat.sub_eq_zero_of_le ((hb n hn).trans hB))]
      simp
    let c := (s.filter fun n => k < f n).card
    have split : (∑ n ∈ s, (f n - k)) =
        c + ∑ n ∈ s, (f n - (k+1)) := by
      dsimp [c]
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro n _
      split <;> omega
    have stepCost : k*(k+1)*c ≤ A+k*(k+1) := calc
      _ ≤ k*(k+1)*(c-1+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right (counts k) _
    rw [split]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    have recBound := Nat.mul_le_mul_left k (ih (k+1) (by omega))
    rw [show B-k = B-(k+1)+1 by omega]
    nlinarith only [stepCost,recBound]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a081885_R1.H2 := by
  intro layer count largest m hm ε hε
  let f := fun n : ℕ => b n m - min (b n m) (sInf {t : ℕ |
       (step^[t] ((n:ℚ)+1/(2:ℚ)^m)).den < 2^m})
  let D : ℕ := 2^m
  have hD : 1 < D := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨C,hC⟩ := count m hm
  obtain ⟨k,hk⟩ := exists_nat_gt (((C*D:ℕ):ℝ)/(ε/2))
  have hk0 : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hbudget := (div_lt_iff₀ (half_pos hε)).mp hk
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop 1, largest m hm (ε/2) (half_pos hε)] with N hN hmax
  let s := Icc 1 N
  let r := Nat.log D N + 1
  have hlow : N ≤ D^r := (Nat.lt_pow_succ_log_self hD N).le
  have hhigh : D^r ≤ D*N := by
    dsimp [r]
    rw [pow_succ', Nat.mul_comm D N, Nat.mul_comm D]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self D (by omega))
  have card : ∀ j : ℕ, j*(j+1)*((s.filter fun n => j < f n).card - 1) ≤ C*D*N := by
    intro j
    have sub : (s.filter fun n => j < f n) ⊆
        ((Icc 1 (D^r)).filter fun n => j < f n) := by
      intro n hn
      obtain ⟨hi,hf⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hlow⟩,hf⟩
    refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_card sub) 1)) ?_
    rw [Nat.mul_assoc C]
    exact le_trans (hC r j) (Nat.mul_le_mul_left _ hhigh)
  let B := s.sup f
  have hb : ∀ n ∈ s, f n ≤ B := fun n hn => Finset.le_sup (f:=f) hn
  have bound := (layer s f (C*D*N) B hb card k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.sub_le B k)) _)
  have hr : (k:ℝ) * (∑ n ∈ s, ((f n - k : ℕ):ℝ)) ≤
      ((C*D:ℕ):ℝ) * N + k*(B:ℝ) := by exact_mod_cast bound
  have hmax' : (B:ℝ) ≤ ε/2 * N := by
    obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_sup s
      ⟨1,mem_Icc.mpr ⟨le_rfl,hN⟩⟩ f
    exact (show (B:ℝ) = (f n:ℝ) by rw [show B = f n from he]).le.trans (hmax n hn)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hk0
  exact hr.trans (by nlinarith only [mul_le_mul_of_nonneg_right hbudget.le hn.le,
    mul_le_mul_of_nonneg_left hmax' hk0.le])

end OMA.R_oeis_a081885_R1_H2_R1
