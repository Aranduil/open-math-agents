import OMAReductions.R_oeis_a339930_R1
import Mathlib

/-!
# Square-window oscillations and quantitative escape
Credit: @Zihanbubu. Source: https://oeis.org/A339930.
Inspired by the OEIS comment on shorter windows. We use a uniform estimate
on whole windows, not the empirical mean. The table lemmas through recurrence
are from @perturbedmuffin's parent R1 file. The escape implication is proved.
The window estimate remains open.
-/

namespace OMA.R_oeis_a339930_R1_H2_R1
open OMA.S_oeis_a339930

private theorem table_length (k : ℕ) : (table k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 3) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 3) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 3) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 3 ≤ n) :
    a (n + 1) = a (max 1 (n - 2 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 3 + 1 - 1 - (k + 3) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 3 - 2 - (a (k + 3)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 3 - 2 - (a (k + 3)) ^ 2 - 1 =
      max 1 (k + 3 - 2 - (a (k + 3)) ^ 2) - 1 := by omega
  rw [hidx]

private lemma lagAux (s x y : ℝ) (hs : 1 ≤ s) (hy : 2 ≤ y) (hsy : s ≤ y)
    (h : s*x ≤ (s+1)*y) (hx : 0 ≤ x) :
    3*s*(3+x^2) ≤ (s+20)*(y^3-(y-1)^3) := by
  have hsq : s*x^2 ≤ (s+3)*y^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
    have hi := pow_le_pow_left₀ (show 0 ≤ s*x by positivity) h 2
    nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg y)]
  nlinarith only [hsq,hsy,mul_le_mul_of_nonneg_right hsy (show 0 ≤ y by linarith),hy,
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y by linarith)]

/-- An affine bound on the previous height forces explicit escape from each level. -/
def H1 : Prop :=
  ∀ C : ℕ, (∀ n : ℕ, 4 ≤ n → a (n-1) ≤ 2*a n + C) →
    ∀ n : ℕ, n ≤ 3 + a n * ((2*a n + C)^2 + 3)

/-- A local width test with both endpoints of the square window included. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ i j : ℕ, k^2 ≤ i → i ≤ (k+1)^2 →
    k^2 ≤ j → j ≤ (k+1)^2 → (a i - a j)^2 ≤ B * (a j + 1)

theorem escape : H1 := by
  intro C h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · let p := max 1 (n - 3 - (a (n-1))^2)
      have hp : p < n := by unfold p; omega
      have hr : a n = a p + 1 := by
        have h' := recurrence (n := n-1) (by omega)
        rw [show n-1+1 = n by omega, show n-1-2 = n-3 by omega] at h'
        exact h'
      have hi := ih p hp
      have hb : (2*a p + C)^2 ≤ (2*a n + C)^2 := by gcongr; omega
      have hl : n ≤ p + 3 + (a (n-1))^2 := by unfold p; omega
      have hg := Nat.pow_le_pow_left (h n hn) 2
      have hm := Nat.mul_le_mul_left (a p) (Nat.add_le_add_right hb 3)
      have he : a n * ((2*a n + C)^2 + 3) =
          a p * ((2*a n + C)^2 + 3) + ((2*a n + C)^2 + 3) := by
        rw [← Nat.succ_mul, show (a p).succ = a n from hr.symm]
      omega
    · omega

theorem main : H1 → H2 → OMA.R_oeis_a339930_R1.H2 := by
  intro esc hw
  obtain ⟨B,hB⟩ := hw
  have gap (n : ℕ) (hn : 4 ≤ n) : (a (n-1)-a n)^2 ≤ B * (a n + 1) := by
    let k := Nat.sqrt (n-1)
    have h₀ : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
    have h₁ : k^2 ≤ n-1 := Nat.sqrt_le' _
    have h₂ : n-1 < (k+1)^2 := Nat.lt_succ_sqrt' _
    exact hB k h₀ _ _ h₁ (by omega) (by omega) (by omega)
  have linear (n : ℕ) (hn : 4 ≤ n) : a (n-1) ≤ 2*a n + (B+1) := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show a n + B + 1 ≤ a (n-1)-a n by omega) 2
    nlinarith [gap n hn]
  have exit := esc (B+1) linear
  intro ε hε
  obtain ⟨s,hs⟩ := exists_nat_gt ((20:ℝ)/ε)
  have hεs := (div_lt_iff₀ hε).mp hs
  have hs0 : 0 < s := by exact_mod_cast (show (0:ℝ) < s from lt_trans (by positivity) hs)
  let L := 2*s^2*B+s+2
  refine ⟨4 + L * ((2*L+(B+1))^2+3), ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have hy : L < a n := by
    by_contra! hl
    have hh : n ≤ 3 + L*((2*L+(B+1))^2+3) := (exit n).trans (by gcongr)
    omega
  have hsY : s ≤ a n := by unfold L at hy; omega
  have h2 : 2 ≤ a n := by unfold L at hy; omega
  have bound : (s * (a (n-1)-a n))^2 ≤ (a n)^2 := by
    rw [mul_pow]
    calc
      _ ≤ s^2 * (B * (a n + 1)) := Nat.mul_le_mul_left _ (gap n hn4)
      _ ≤ s^2 * (B * (2*a n)) := by gcongr; omega
      _ = (2*s^2*B)*a n := by ring
      _ ≤ a n ^ 2 := by rw [sq (a n)]; gcongr; unfold L at hy; omega
  have sm : s * (a (n-1)-a n) ≤ a n := by nlinarith
  rw [Nat.mul_sub] at sm
  have cmp : s*a (n-1) ≤ (s+1)*a n := by rw [Nat.succ_mul]; omega
  have aux := lagAux s (a (n-1)) (a n) (by exact_mod_cast hs0)
    (by exact_mod_cast h2) (by exact_mod_cast hsY) (by exact_mod_cast cmp) (by positivity)
  let p := max 1 (n - 3 - (a (n-1))^2)
  have hl : (n:ℝ) ≤ p + 3 + (a (n-1):ℝ)^2 := by
    exact_mod_cast (show n ≤ p + 3 + (a (n-1))^2 by unfold p; omega)
  have hD : 0 ≤ (a n:ℝ)^3-((a n:ℝ)-1)^3 := by nlinarith [sq_nonneg (2*(a n:ℝ)-1)]
  dsimp only
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by positivity)
  nlinarith only [aux,mul_le_mul_of_nonneg_right hεs.le hD,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

end OMA.R_oeis_a339930_R1_H2_R1
