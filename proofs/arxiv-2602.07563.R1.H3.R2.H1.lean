import OMAReductions.R_arxiv_2602_07563_R1_H3_R2
import Mathlib

/-!
For the transpose of the triangular matching recursion, reverse a path
and send (i,j) to (k-j,k-i). This exchanges horizontal and vertical
steps. At height h = i-j use the weight h! z^h to compensate for
their different coefficients. We match the two weighted recursions
locally and sum over the triangle, so only the endpoints survive.
-/

namespace MatchingSwap
noncomputable section
open Finset

abbrev Table := ℕ → ℕ → ℂ
def Raw (k m n : ℕ) (z : ℂ) (L : Table) : Prop :=
  L 0 0 = 1 ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
    (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
      ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
        if j = 0 then 0
        else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
          ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k →
    ((n - k + i : ℕ) : ℂ) * L i i =
      z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))

variable {k m n : ℕ} {z : ℂ} {L T : Table}

def fill (k m n : ℕ) (z : ℂ) (i j : ℕ) : ℂ :=
  if i = 0 then 1
  else if i = j then
    (z * fill k m n z i (i-1) + ((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) (i-1)) /
      ((n-k+i : ℕ) : ℂ)
  else
    (((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) j +
      if j = 0 then 0 else
        ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * fill k m n z i (j-1) +
        ((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) * fill k m n z (i-1) (j-1)) /
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z)
termination_by i+j

lemma fill_ok (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hz : ‖z‖ < (m : ℝ) * n / k) : Raw k m n z (fill k m n z) := by
  refine ⟨?_, fun i _ hi j hj => ?_, fun i _ _ => ?_⟩
  · rw [fill, if_pos rfl]
  · rw [fill, if_neg (by omega), if_neg (by omega)]
    exact mul_div_cancel₀ _ (OMA.R_arxiv_2602_07563_R1.rec_denom_ne_zero hk hm hn hi hj hz)
  · rw [fill, if_neg (by omega), if_pos rfl]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))

def wt (z : ℂ) (h : ℕ) : ℂ := h.factorial * z^h

lemma wt_succ (z : ℂ) (h : ℕ) :
    wt z (h+1) = (h+1 : ℕ) * z * wt z h := by
  simp [wt, Nat.factorial_succ, pow_succ]
  ring

def tri (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ range (k+1)).filter fun p => p.2 ≤ p.1

lemma mem_tri {p : ℕ × ℕ} : p ∈ tri k ↔ p.2 ≤ p.1 ∧ p.1 ≤ k := by
  simp [tri]
  omega

def mass (k m n : ℕ) (z : ℂ) (L T : Table) (p : ℕ × ℕ) : ℂ :=
  let i := p.1
  let j := p.2
  (1 - (i-j : ℕ) * z / ((m-j : ℕ) * (n-k+i : ℕ))) *
    L i j * T (k-j) (k-i) * wt z (i-j)

def up (k m : ℕ) (z : ℂ) (L T : Table) (p : ℕ × ℕ) : ℂ :=
  L (p.1-1) p.2 * T (k-p.2) (k-p.1) * wt z (p.1-p.2) / (m-p.2 : ℕ)

def across (k n : ℕ) (z : ℂ) (L T : Table) (p : ℕ × ℕ) : ℂ :=
  L p.1 (p.2-1) * T (k-p.2) (k-p.1) * wt z (p.1-p.2+1) / (n-k+p.1 : ℕ)

def diag (k : ℕ) (z : ℂ) (L T : Table) (p : ℕ × ℕ) : ℂ :=
  L (p.1-1) (p.2-1) * T (k-p.2) (k-p.1) * wt z (p.1-p.2)

lemma balance (hm : k ≤ m) (hL : Raw k m n z L) (T : Table)
    (p : ℕ × ℕ) (hp : p ∈ tri k) :
    mass k m n z L T p =
    (if p = (0,0) then T k k else 0) +
    (if p.2 < p.1 then up k m z L T p else 0) +
    (if 0 < p.2 then across k n z L T p else 0) +
    (if 0 < p.2 then diag k z L T p else 0) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hj : j ≤ i, hi : i ≤ k⟩ := mem_tri.1 hp
  by_cases h : i = 0
  · have : j = 0 := by omega
    subst i j
    simp [mass, wt, hL.1]
  have hn' : ((n-k+i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [mass, up, across, diag, Prod.mk.injEq, h, false_and, if_false, zero_add]
  rcases hj.eq_or_lt with eq | hj'
  · subst j
    simp only [lt_self_iff_false, if_false, zero_add, Nat.sub_self, Nat.cast_zero,
      zero_mul, zero_div, sub_zero, one_mul, if_pos (show 0 < i by omega)]
    rw [wt_succ, Nat.zero_add, Nat.cast_one]
    field_simp
    linear_combination (T (k-i) (k-i) * wt z 0) * hL.2.2 i (by omega) hi
  · have hm' : ((m-j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hz0 := hL.2.1 i (by omega) hi j hj'
    simp only [if_pos hj', Nat.pos_iff_ne_zero, ite_not]
    split_ifs at hz0 ⊢ <;> simp only [wt_succ, add_zero] at hz0 ⊢ <;> field_simp <;>
      linear_combination (T (k-j) (k-i) * wt z (i-j)) * hz0

def left (k : ℕ) := (tri k).filter fun p => p.2 < p.1
def lower (k : ℕ) := (tri k).filter fun p => 0 < p.2

lemma total (hm : k ≤ m) (hL : Raw k m n z L) (T : Table) :
    ∑ p ∈ tri k, mass k m n z L T p =
      T k k + (∑ p ∈ left k, up k m z L T p) +
      (∑ p ∈ lower k, across k n z L T p) + ∑ p ∈ lower k, diag k z L T p := by
  have zero : (0,0) ∈ tri k := mem_tri.2 (by simp)
  rw [sum_congr rfl (balance hm hL T)]
  simp only [sum_add_distrib, left, lower, sum_filter, sum_ite_eq', if_pos zero]

lemma flip_mass (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (L T : Table) :
    ∑ p ∈ tri k, mass k m n z L T p = ∑ p ∈ tri k, mass k n m z T L p := by
  apply sum_nbij' (fun p => (k-p.2,k-p.1)) (fun p => (k-p.2,k-p.1))
  iterate 4
    simp only [mem_tri, Prod.ext_iff]
    intros
    omega
  rintro ⟨i,j⟩ hp
  simp only [mem_tri] at hp
  simp only [mass]
  rw [show k - (k-i) = i by omega, show k - (k-j) = j by omega,
      show n - (k-i) = n-k+i by omega, show m-k+(k-j) = m-j by omega,
      show k-j-(k-i) = i-j by omega]
  ring

lemma flip_step (k m : ℕ) (hm : k ≤ m) (z : ℂ) (L T : Table) :
    ∑ p ∈ left k, up k m z L T p = ∑ p ∈ lower k, across k m z T L p := by
  apply sum_nbij' (fun p => (k-p.2,k+1-p.1)) (fun p => (k+1-p.2,k-p.1))
  iterate 4
    simp only [left, lower, mem_filter, mem_tri, Prod.ext_iff]
    intros
    omega
  rintro ⟨i,j⟩ hp
  simp only [left, mem_filter, mem_tri] at hp
  simp only [up, across]
  rw [show k+1-i-1 = k-i by omega, show k-(k+1-i) = i-1 by omega,
      show k-(k-j) = j by omega, show k-j-(k+1-i)+1 = i-j by omega,
      show m-k+(k-j) = m-j by omega]
  ring

lemma flip_diag (k : ℕ) (z : ℂ) (L T : Table) :
    ∑ p ∈ lower k, diag k z L T p = ∑ p ∈ lower k, diag k z T L p := by
  apply sum_nbij' (fun p => (k+1-p.2,k+1-p.1)) (fun p => (k+1-p.2,k+1-p.1))
  iterate 4
    simp only [lower, mem_filter, mem_tri, Prod.ext_iff]
    intros
    omega
  rintro ⟨i,j⟩ hp
  simp only [lower, mem_filter, mem_tri] at hp
  simp only [diag]
  rw [show k+1-j-1 = k-j by omega, show k+1-i-1 = k-i by omega,
      show k-(k+1-i) = i-1 by omega, show k-(k+1-j) = j-1 by omega,
      show k+1-j-(k+1-i) = i-j by omega]
  ring

end
end MatchingSwap

open MatchingSwap in
theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2.H1 := by
  intro k m n hk hm hn z hz _ L hL
  have hT := fill_ok (z := z) (by omega : 0 < k) hn hm (by rwa [mul_comm (n:ℝ)])
  have H := flip_mass hm hn z L (fill k n m z)
  rw [total hm hL, total hn hT, flip_step k m hm, flip_step k n hn, flip_diag] at H
  exact ⟨_, hT, by linear_combination -H⟩
