import OMAReductions.R_arxiv_2611_24563_R3

-- Reduction arxiv-2611.24563.R3.H1.R1 of step arxiv-2611.24563.R3.H1
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402745
-- Credit: @Qwert-ly for the positive recurrence and support lemmas.

/-!
# A quantitative comparison through height one

Let B_p and C_p be the adjacent sums in the Newton direction at heights
zero and one. The next layer at height zero is (n+r) B_p + C_{p-1}.
It suffices to interlace these two families at a single earlier layer.
The first inequality pays for the increase of the factor n+r, and the
second moves one unit from height to pair index. This avoids any sign
condition on the mixed minors of height zero alone, even at lower orders.

The transfer gives a strictly positive margin. Only the pivot entries
B_p(r-1) and C_p(r-1) have to be positive. In particular, at n=2p+1
the entire B_{p+1} row can vanish.
-/

namespace OMA.R_arxiv_2611_24563_R3_H1_R1
open OMA.R_arxiv_2611_24563_R3

/-- Height comparison after the adjacent sum, with the linear weight. -/
def H1 : Prop :=
  ∀ G : ℕ → ℕ → ℤ → ℤ → ℤ,
    (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) →
    (∀ n a p r, G (n+1) a p r =
      ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
        (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1))) →
    ∀ (n p : ℕ) (r : ℤ), 1 ≤ p → 2*p+1 ≤ n → 1 ≤ r → (p : ℤ)+r+1 ≤ n →
      let S := fun (a : ℕ) (q t : ℤ) => G n a q t + G n a q (t-1)
      ((n : ℤ)+r) * S 1 p r * S 0 p (r-1) ≤
        ((n : ℤ)+r-1) * S 1 p (r-1) * S 0 p r

/-- Compare a pair with a single open endpoint in the adjacent sums. -/
def H2 : Prop :=
  ∀ G : ℕ → ℕ → ℤ → ℤ → ℤ,
    (∀ a p r, G 0 a p r = if a = 0 ∧ p = 0 ∧ r = 0 then 1 else 0) →
    (∀ n a p r, G (n+1) a p r =
      ((n : ℤ)+a+r) * (a * G n (a-1) p r + G n a p r + G n a p (r-1)) +
        (G n (a+1) (p-1) r + G n (a+1) (p-1) (r-1))) →
    ∀ (n p : ℕ) (r : ℤ), 2*p+1 ≤ n → 1 ≤ r → (p : ℤ)+r+1 ≤ n →
      let S := fun (a : ℕ) (q t : ℤ) => G n a q t + G n a q (t-1)
      S 0 ((p : ℤ)+1) r * S 1 p (r-1) ≤ S 0 ((p : ℤ)+1) (r-1) * S 1 p r

/-- The two adjacent comparisons give an explicit surplus in the new minor. -/
lemma weighted_transfer (m b u c v l w d z : ℤ)
    (hm : 1 < m) (hb : 0 < b) (hu : 0 < u) (hc : 0 < c) (hv : 0 ≤ v)
    (hl : 0 ≤ l) (hd : 0 ≤ d)
    (h₁ : m*v*b ≤ (m-1)*c*u) (h₂ : z*c ≤ d*v) (h₃ : u*l ≤ b*w) :
    let X := (m-1)*b+l
    let Y := (m-1)*d+c
    let D := Y*(m*u+w)-X*(m*z+v)
    (m-1)*Y*u+X*v ≤ (m-1)*D ∧ 0 < D := by
  have hm' : 0 < m-1 := by omega
  have h₄ : m*z*b ≤ (m-1)*d*u := by
    apply le_of_mul_le_mul_right _ hc
    linear_combination d * h₁ + m*b * h₂
  have hx : 0 < (m-1)*b+l := by positivity
  have hy : 0 < (m-1)*d+c := by positivity
  dsimp only
  have slack :
      (m-1)*((m-1)*d+c)*u+((m-1)*b+l)*v ≤
      (m-1)*(((m-1)*d+c)*(m*u+w)-((m-1)*b+l)*(m*z+v)) := by
    apply le_of_mul_le_mul_right _ hb
    linear_combination ((m-1)*b+l)*h₁ + (m-1)*((m-1)*d+c)*h₃ +
      (m-1)*((m-1)*b+l)*h₄
  refine ⟨slack, pos_of_mul_pos_right ?_ hm'.le⟩
  exact lt_of_lt_of_le (by positivity) slack

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R3.H1 := by
  intro h₁ h₂ G g0 gs k p r hk hp hpo hr hpr
  cases k with
  | zero => omega
  | succ n =>
    let S := fun (a : ℕ) (q t : ℤ) => G n a q t + G n a q (t-1)
    have nn (a : ℕ) (q t : ℤ) : 0 ≤ S a q t :=
      add_nonneg (gamma_nonneg g0 gs ..) (gamma_nonneg g0 gs ..)
    have sp (a : ℕ) (t : ℤ) (ha : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ r) :
        0 < S a p t :=
      add_pos_of_pos_of_nonneg (gamma_positive g0 gs _ _ _ _ (by omega))
        (gamma_nonneg g0 gs ..)
    have left : S 0 p r * S 1 ((p:ℤ)-1) (r-1) ≤ S 0 p (r-1) * S 1 ((p:ℤ)-1) r := by
      have h := h₂ G g0 gs n (p-1) r (by omega) hr (by omega)
      change S 0 ((↑(p-1 : ℕ) : ℤ)+1) r * S 1 ↑(p-1 : ℕ) (r-1) ≤
        S 0 ((↑(p-1 : ℕ) : ℤ)+1) (r-1) * S 1 ↑(p-1 : ℕ) r at h
      rwa [show (↑(p-1 : ℕ) : ℤ) = p-1 by omega, sub_add_cancel] at h
    have result := (weighted_transfer ((n:ℤ)+r) (S 0 p (r-1)) (S 0 p r)
      (S 1 p (r-1)) (S 1 p r) (S 1 ((p:ℤ)-1) (r-1)) (S 1 ((p:ℤ)-1) r)
      (S 0 ((p:ℤ)+1) (r-1)) (S 0 ((p:ℤ)+1) r) (by omega)
      (sp _ _ (by omega) (by omega) (by omega)) (sp _ _ (by omega) (by omega) le_rfl)
      (sp _ _ le_rfl (by omega) (by omega)) (nn ..) (nn ..) (nn ..)
      (h₁ G g0 gs n p r hpo (by omega) hr (by omega))
      (h₂ G g0 gs n p r (by omega) hr (by omega)) left).2
    have row (q t : ℤ) : G (n+1) 0 q t = ((n:ℤ)+t)*S 0 q t + S 1 (q-1) t := by
      rw [gs]
      simp only [S, Nat.cast_zero, add_zero, zero_mul, zero_add]
    simp only [row, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← add_sub_assoc]
    exact (sub_pos.mp result).le

end OMA.R_arxiv_2611_24563_R3_H1_R1
