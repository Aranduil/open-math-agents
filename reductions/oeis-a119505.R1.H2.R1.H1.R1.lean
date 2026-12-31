import OMAReductions.R_oeis_a119505_R1_H2_R1
import Mathlib

/-!
# A binary information bound for the Pi digit substitution
Credit: @Zihanbubu. Source: https://oeis.org/A119505.
The collision pairs are noted in oeis-a119505.R1 (statement by @max-otc).
A single bit resolves each ambiguous output. Hence a period p after
N places allows at most (N+p) * 2^k different input words of length k.
The growth condition below is open. No assumption on frequencies is used.
-/

namespace OMA.R_oeis_a119505_R1_H2_R1_H1_R1
open OMA.S_oeis_a119505
open Finset

def H1 : Prop :=
  ∀ i j : ℕ, a i = a j →
    decide ((D i)=1 ∨ (D i)=4 ∨ (D i)=9) = decide ((D j)=1 ∨ (D j)=4 ∨ (D j)=9) → D i = D j

def H2 : Prop :=
  ∀ C : ℕ, ∃ k L : ℕ, C*2^k <
    ((range L).image fun n => fun j : Fin k => D (n+j.val)).card

set_option maxHeartbeats 1600000 in
theorem decoder : H1 := by
  have digit (i t : ℕ) (hl : (t:ℝ) ≤ 3.14159265358979323846 * 10 ^ (i-1))
      (hu : 3.14159265358979323847 * 10 ^ (i-1) ≤ (t:ℝ)+1) : D i = t % 10 := by
    unfold D
    rw [(Nat.floor_eq_iff (by positivity : 0 ≤ Real.pi * 10 ^ (i-1))).mpr
      (show (t:ℝ) ≤ Real.pi * 10 ^ (i-1) ∧ Real.pi * 10 ^ (i-1) < (t:ℝ)+1 from
        ⟨hl.trans (mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (by positivity)),
         lt_of_lt_of_le (mul_lt_mul_of_pos_right Real.pi_lt_d20 (by positivity)) hu⟩)]
  have h1 : D 1 = 3 := digit 1 3 (by norm_num) (by norm_num)
  have h2 : D 2 = 1 := digit 2 31 (by norm_num) (by norm_num)
  have h3 : D 3 = 4 := digit 3 314 (by norm_num) (by norm_num)
  have h4 : D 4 = 1 := digit 4 3141 (by norm_num) (by norm_num)
  have h5 : D 5 = 5 := digit 5 31415 (by norm_num) (by norm_num)
  have h6 : D 6 = 9 := digit 6 314159 (by norm_num) (by norm_num)
  have h7 : D 7 = 2 := digit 7 3141592 (by norm_num) (by norm_num)
  have h8 : D 8 = 6 := digit 8 31415926 (by norm_num) (by norm_num)
  have h9 : D 9 = 5 := digit 9 314159265 (by norm_num) (by norm_num)
  have h10 : D 10 = 3 := digit 10 3141592653 (by norm_num) (by norm_num)
  have code : ∀ d : Fin 10, D (if (d:ℕ)=0 then 10 else d.val) =
      ![3,3,1,4,1,5,9,2,6,5] d := by
    intro d
    fin_cases d <;> norm_num [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have inj : Function.Injective (fun d : Fin 10 =>
      (![3,3,1,4,1,5,9,2,6,5] d, decide (d.val=1 ∨ d.val=4 ∨ d.val=9))) := by
    intro d e
    fin_cases d <;> fin_cases e <;> decide
  intro i j ha he
  let di : Fin 10 := ⟨D i,Nat.mod_lt _ (by decide)⟩
  let dj : Fin 10 := ⟨D j,Nat.mod_lt _ (by decide)⟩
  have hh : di = dj := inj (Prod.ext ((code di).symm.trans (ha.trans (code dj))) he)
  exact congrArg Fin.val hh

theorem main : H1 → H2 → OMA.R_oeis_a119505_R1_H2_R1.H1 := by
  intro decode growth
  rintro ⟨N,p,_,hp,period⟩
  have rep (n : ℕ) : ∃ u : Fin (N+p), ∀ j : ℕ, a (n+j) = a (u.val+j) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < N+p
      · exact ⟨⟨n,small⟩,fun _ => rfl⟩
      obtain ⟨u,hu⟩ := ih (n-p) (by omega)
      refine ⟨u,fun j => ?_⟩
      rw [show n+j = n-p+j+p by omega, period _ (by omega)]
      exact hu j
  obtain ⟨k,L,big⟩ := growth (N+p)
  let word := fun n : ℕ => fun j : Fin k => D (n+j.val)
  let W := (range L).image word
  have get : ∀ w ∈ W, ∃ n, word n = w := by
    intro w hw
    obtain ⟨n,_,hn⟩ := mem_image.mp hw
    exact ⟨n,hn⟩
  choose! start hs using get
  choose u hu using rep
  let tag := fun x : ℕ => decide (x=1 ∨ x=4 ∨ x=9)
  let enc := fun w : Fin k → ℕ => (u (start w),fun j => tag (w j))
  have bound : W.card ≤ (univ : Finset (Fin (N+p) × (Fin k → Bool))).card := by
    apply Finset.card_le_card_of_injOn enc (fun _ _ => mem_univ _)
    intro x hx y hy eq
    have ee : (u (start x)).val = (u (start y)).val :=
      congrArg (fun q => q.1.val) eq
    funext j
    have ex : D (start x + j.val) = x j := congrFun (hs x hx) j
    have ey : D (start y + j.val) = y j := congrFun (hs y hy) j
    have et : tag (x j) = tag (y j) := congrArg (fun q => q.2 j) eq
    rw [← ex,← ey] at et ⊢
    exact decode _ _ (by rw [hu (start x),hu (start y),ee]) et
  exact (not_lt_of_ge (show W.card ≤ (N+p)*2^k by simpa using bound)) big

end OMA.R_oeis_a119505_R1_H2_R1_H1_R1
