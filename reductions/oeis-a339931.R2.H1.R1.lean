import OMAReductions.R_oeis_a339931_R2
import Mathlib

/-!
# A cubic bound with one level discounted per relative jump
Credit: @Zihanbubu. Source: https://oeis.org/A339931.
Large jumps need not be assigned a cost proportional to their size.
On following a back edge, the height always drops by one. Discount
one level per large upward jump in the prefix. All remaining increases
in the cube of the discounted height can be charged to elapsed time.
The sparsity of jumps is open. Compare the first-visit approach in
https://github.com/lefttosolve2/open-math-agents/pull/269031.
-/

namespace OMA.R_oeis_a339931_R2_H1_R1
open OMA.S_oeis_a339931
open Finset Filter

-- Table identities from the parent reduction. Its helpers are private.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398311
-- Credit: @xterLeVrai
-- Credit: @RoaringRagnar
-- Credit: @Antamansid
-- Credit: @Interne52105110
private lemma table_len (n : ℕ) : (table n).length = n+4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+4) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+4) := by
  unfold a
  rw [entry j (j+4) (j+4-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+4-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 4 ≤ n) : a (n+1) = a (n - 3 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 4+j-3-a (4+j)^2-1
  have hi : i < j+4 := by dsimp [i]; omega
  have hp : 4 + j - 3 - a (4 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (4+j+1) (4+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (4+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 4+j+1-1-(j+4)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+4=4+j by omega]

private theorem a_zero : a 0 = 0 := by decide
private theorem a_one : a 1 = 0 := by decide
private theorem a_two : a 2 = 0 := by decide
private theorem a_three : a 3 = 0 := by decide
private theorem a_four : a 4 = 0 := by decide

private lemma cube_step (x y z c : ℝ) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (h : x ≤ y+1) (hz : x ≤ c*z) :
    x^3 ≤ y^3 + c^2 * (3*z^2) := by
  have prod : x^2 ≤ (c*z)^2 := pow_le_pow_left₀ hx hz _
  by_cases hxy : x ≤ y
  · exact (pow_le_pow_left₀ hx hxy 3).trans (le_add_of_nonneg_right (by positivity))
  have u : 0 ≤ x-y := by linarith
  have v : x-y ≤ 1 := by linarith
  calc
    x^3 = y^3 + (x-y)*(x^2+x*y+y^2) := by ring
    _ ≤ y^3 + 1*(x^2+x*y+y^2) := by gcongr
    _ ≤ y^3 + c^2 * (3*z^2) := by
      nlinarith only [prod,mul_nonneg u hx,mul_nonneg u hy]

def H1 : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∀ n : ℕ,
    let J := ((range (n+1)).filter fun i => c*(a (i-1):ℝ) < a i).card
    ((a n - J : ℕ) : ℝ)^3 ≤ c^2 * (3*n)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (((range (n+1)).filter fun i => (1+δ)*(a (i-1):ℝ) < a i).card : ℝ)
      ≤ δ * (3*(n:ℝ)) ^ ((1:ℝ)/3)

theorem discounted : H1 := by
  intro c hc
  let P := fun i : ℕ => c*(a (i-1):ℝ) < a i
  let J := fun i : ℕ => ((range (i+1)).filter P).card
  let b := fun i : ℕ => a i - J i
  have small (i : ℕ) (h : i ≤ 4) : a i = 0 := by
    interval_cases i <;> decide
  intro n
  change (b n : ℝ)^3 ≤ c^2 * (3*n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : a n ≤ 1
    · by_cases hn : n=0
      · subst n
        simp [b,a_zero]
      have t : (b n:ℝ) ≤ 1 := by exact_mod_cast (show b n ≤ 1 by dsimp [b]; omega)
      have s : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (1:ℝ) ≤ c^2 := one_le_pow₀ hc
      exact (pow_le_pow_left₀ (by positivity) t 3).trans
        (by nlinarith only [s,mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ n by positivity)])
    have hn : 4 < n := by by_contra! hz; exact h (by rw [small n hz]; decide)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let p := t - 3 - a t ^ 2 - 1 + 1
    have hp : p ≤ t := by dsimp [p]; omega
    have link : a (t+1) = a p + 1 := back _ (by omega)
    have plen : p + (a t)^2 ≤ t+1 := by
      have ng : p ≠ 1 := by intro e; rw [e,a_one] at link; exact h (le_of_eq link)
      dsimp [p] at ng ⊢
      omega
    have jm : J p ≤ J t :=
      card_le_card (filter_subset_filter P (range_mono (by omega)))
    have js : J (t+1) = J t + if P (t+1) then 1 else 0 := by
      simp only [J,card_filter,sum_range_succ]
    have prev := ih p (by omega)
    have cost : (p:ℝ)+(a t:ℝ)^2 ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast plen
    by_cases bad : P (t+1)
    · rw [if_pos bad] at js
      have hb : (b (t+1):ℝ) ≤ b p := by
        exact_mod_cast (show b (t+1) ≤ b p by dsimp [b]; omega)
      exact (pow_le_pow_left₀ (by positivity) hb 3).trans (prev.trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [cost,sq_nonneg (a t:ℝ)]) (sq_nonneg _)))
    · rw [if_neg bad] at js
      have hb : (b (t+1):ℝ) ≤ (b p:ℝ)+1 := by
        exact_mod_cast (show b (t+1) ≤ b p + 1 by dsimp [b]; omega)
      have ht : (b (t+1):ℝ) ≤ c * (a t:ℝ) := by
        exact (show (b (t+1):ℝ) ≤ a (t+1) by exact_mod_cast Nat.sub_le _ _).trans
          (le_of_not_gt bad)
      refine (cube_step _ _ _ _ (by positivity) (by positivity) hb ht).trans ?_
      nlinarith only [prev,mul_le_mul_of_nonneg_left cost (sq_nonneg c)]

theorem main : H1 → H2 → OMA.R_oeis_a339931_R2.H1 := by
  intro discount sparse e he _
  let d := e/2
  have hd : 0 < d := half_pos he
  let c := 1+d
  have hc : 1 ≤ c := by dsimp [c]; linarith
  filter_upwards [sparse d hd] with n few
  let g := (3*(n:ℝ)) ^ ((1:ℝ)/3)
  have hg : 0 ≤ g := by unfold g; positivity
  have g3 : g^3 = 3*n := by
    simpa [g,one_div] using Real.rpow_inv_natCast_pow (x:=3*(n:ℝ)) (by positivity)
      (n:=3) (by decide)
  let J := ((range (n+1)).filter fun i => c*(a (i-1):ℝ) < a i).card
  have low : (J:ℝ) ≤ d*g := few
  have control : ∀ i ∈ range (n+1), a i ≤ ⌊(1+e)*g⌋₊ := by
    intro i hi
    have h : i ≤ n := by simpa using hi
    let I := ((range (i+1)).filter fun t => c*(a (t-1):ℝ) < a t).card
    have sub : I ≤ J := card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have loss : (I:ℝ) ≤ d*g := (Nat.cast_le.mpr sub).trans low
    have cu : ((a i-I : ℕ):ℝ)^3 ≤ (c*g)^3 := by
      rw [mul_pow,g3]
      refine (discount c hc i).trans ?_
      have le : c^2 ≤ c^3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg c) hc
      gcongr
    have height : ((a i-I : ℕ):ℝ) ≤ c*g := by
      by_contra! hn
      exact (not_lt_of_ge cu) (pow_lt_pow_left₀ hn (mul_nonneg (by linarith) hg) (by decide))
    apply Nat.le_floor
    have whole : (a i:ℝ) ≤ ((a i-I : ℕ):ℝ) + I := by
      exact_mod_cast (show a i ≤ a i-I + I by omega)
    calc
      _ ≤ c*g + d*g := whole.trans (add_le_add height loss)
      _ = (1+e)*g := by unfold c d; ring
  have empty : ((range (n+1)).filter fun i => ⌊(1+e)*g⌋₊ < a i) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => not_lt_of_ge (control i hi)
  change (((range (n+1)).filter fun i => ⌊(1+e)*g⌋₊ < a i).card:ℝ) ≤ e*g
  rw [empty,card_empty,Nat.cast_zero]
  exact mul_nonneg he.le hg

end OMA.R_oeis_a339931_R2_H1_R1
