import OMAReductions.R_oeis_a324250_R1_H2_R1_H2_R1

def T : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),(1,1,2),(1,2,5),(1,5,13),(1,13,34),(1,34,89),(1,89,233),(2,5,29),(2,29,169),(5,13,194),(5,29,433)]

lemma step : ∀ t ∈ T, ∀ s ∈ [(t.2.1, t.2.2, 3*(t.2.1*t.2.2) - t.1), (t.1, t.2.2, 3*(t.1*t.2.2) - t.2.1)],
    s.2.2 ≤ 600 → s ∈ T := by
  decide

open OMA.S_oeis_a324250 in
lemma cl {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 600)
    (h : F c a b = -c^2) : (a,b,c) ∈ T := by
  unfold F at h
  obtain rfl | hlt := hbc.eq_or_lt
  · obtain rfl : a = 1 := by nlinarith
    simp at h
    obtain rfl : b = 1 := by nlinarith
    decide
  · lift 3*((a:ℤ)*b) - c to ℕ using by nlinarith with z hz
    have h0 : 0 < z := by nlinarith
    have h1 : z ≤ b := by nlinarith
    have h3 : F b z a = -b^2 := by
      simp [F, hz]; linear_combination h
    obtain rfl : c = 3*(a*b) - z := by omega
    rcases le_total z a with h4 | h4
    · exact step _ (cl h0 h4 hab (by omega) h3) _ (.head _) hc
    · exact step _ (cl ha h4 h1 (by omega) (by unfold F at *; linarith)) _ (.tail _ (.head _)) hc
termination_by c

theorem OMA.solution : OMA.R_oeis_a324250_R1_H2_R1_H2_R1.H1 := by
  intro m hm hc _ _ _ p q ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
  have key : ∀ t ∈ T, 300 < t.2.2 → (t.1, t.2.1) = (5, 29) := by decide
  exact (key _ (cl h1 h2.le h3.le hc h4) hm).trans (key _ (cl k1 k2.le k3.le hc k4) hm).symm
