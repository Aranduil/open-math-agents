import OMAReductions.R_oeis_a062964_R1_H2_R1

-- Reduction oeis-a062964.R1.H2.R1.H2.R1 of step oeis-a062964.R1.H2.R1.H2
-- Credit: @Liu-tb

/-!
Separate a uniform quantitative estimate from a local crossing question.
H1 concerns the distance to every integer boundary at a fixed later index.
H2 examines only strict record highs of the rational fractional parts.
The conclusion supplies an explicit witness at 47 * max n 42 + 1.
-/
namespace OMA.R_oeis_a062964_R1_H2_R1_H2_R1
open OMA.S_oeis_a062964

/-- At a specified later position all scaled integer boundaries are separated. -/
def H1 : Prop :=
  ∀ n : ℕ, 42 ≤ n → ∀ p : ℤ,
    2 < |16 * x (47*n+1) - (p:ℚ) * 16^(46*n+1)|

/-- At each strict record the next correction stays below the next integer. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ j : ℕ, 1 ≤ j → j < n → Int.fract (16*x j) < Int.fract (16*x n)) →
    x (n+1) < (⌊16*x n⌋:ℚ) + 1

lemma drops (n : ℕ) :
    x (n+1+1) - 16*x (n+1) < x (n+1) - 16*x n := by
  rw [x.eq_2 (n+1),add_sub_cancel_left,x.eq_2 n,add_sub_cancel_left]
  push_cast
  ring_nf
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma correction_le {j n : ℕ} (h : j ≤ n) :
    x (n+1) - 16*x n ≤ x (j+1) - 16*x j := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (drops m).le.trans ih

lemma no_cross (h : H2) (n : ℕ) (hn : 1 ≤ n) :
    x (n+1) < (⌊16*x n⌋:ℚ)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! hb
    apply hb.not_gt
    apply h n hn
    intro j hj hlt
    have hg := ih j hlt hj
    have hc := correction_le hlt.le
    unfold Int.fract
    linarith only [hb,hg,hc]

lemma upper (h : H2) {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    16*x k < ((⌊16*x n⌋:ℚ)+1) * 16^(k-n) := by
  have he : (⌊16*x k⌋:ℚ)+1 ≤ ((⌊16*x n⌋:ℚ)+1) * 16^(k-n) := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hp : 16*x (j+1) < ((16*(⌊16*x j⌋+1):ℤ):ℚ) := by
        push_cast
        linarith only [no_cross h j (hn.trans hj)]
      have ht : (⌊16*x (j+1)⌋:ℚ)+1 ≤ 16*((⌊16*x j⌋:ℚ)+1) := by
        exact_mod_cast Int.add_one_le_of_lt (Int.floor_lt.mpr hp)
      rw [show j+1-n=j-n+1 by omega,pow_succ,← mul_assoc]
      linarith only [ht,ih]
  exact (Int.lt_floor_add_one _).trans_le he

lemma witness (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 ≤ n) :
    16 * (15 * x (47 * max n 42 + 1) + 1) <
      15 * ((⌊16 * x n⌋ : ℚ) + 1) * 16 ^ (47 * max n 42 + 1 - n) := by
  let m := max n 42
  let p : ℤ := (⌊16*x n⌋+1)*16^(m-n)
  have hm : 42 ≤ m := le_max_right _ _
  have hnm : n ≤ m := le_max_left _ _
  have he : (p:ℚ)*16^(46*m+1) =
      ((⌊16*x n⌋:ℚ)+1)*16^(47*m+1-n) := by
    unfold p
    push_cast
    rw [mul_assoc,← pow_add,show m-n+(46*m+1)=47*m+1-n by omega]
  have hs := h₁ m hm p
  have ht := upper h₂ hn (show n ≤ 47*m+1 by omega)
  rw [he,abs_of_neg (sub_neg.mpr ht)] at hs
  change 16 * (15 * x (47*m+1) + 1) < 15 * ((⌊16*x n⌋:ℚ)+1)*16^(47*m+1-n)
  linarith only [hs]

theorem main : H1 → H2 → OMA.R_oeis_a062964_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn
  exact ⟨47 * max n 42 + 1, by omega, witness h₁ h₂ n hn⟩

end OMA.R_oeis_a062964_R1_H2_R1_H2_R1
