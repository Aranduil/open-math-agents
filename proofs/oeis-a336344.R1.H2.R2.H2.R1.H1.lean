import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1
-- Credit: @Rhunvan. The continued-fraction terminal and prepend lemmas are from the first reduction by @chuyeow.
open OMA.S_oeis_a336344 OMA.R_oeis_a336344_R1

def v (a : ℕ) : List ℕ → ℕ × ℕ
  | [] => (a + 2, 1)
  | q :: s => ((q + 1) * (v a s).1 + (v a s).2, (v a s).1)

lemma l (a s) : let z := v a s; 0 < z.2 ∧ z.2 < z.1 ∧ z.1.gcd z.2 = 1 ∧ cfLen z.1 z.2 = s.length + 1 := by
  induction s
  · exact terminal (a+2) (by simp)
  · exact prepend _ (Nat.succ_pos _) ‹_›

abbrev u (t n : ℕ) := [1,16*t+n,0,0,0]

abbrev G (n k : ℕ) := n.gcd k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma w {n} (b x y) (e : (v 0 x).1 = n := by simp [u,v]; omega) (h : v b y = ((v 0 x).1 ^ 2, (v 0 x).2 ^ 2) := by simp [u,v]; constructor <;> ring) (j : y.length + 1 = 2 * (x.length + 1) := by rfl) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ G n k := by
  exact ⟨(v 0 x).2, by grind [l]⟩

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1 := by
  rintro n h ⟨_, i, j⟩
  by_cases k : n < 512
  · have : ∀ n < 512, 71 ≤ n → ∃ k ≤ n, 1 ≤ k ∧ G n k := by decide +kernel
    grind
  let t := n / 256 - 2
  simp at i
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at j
  · exact w 4 (u t 32) [3, 4 * t + 7, 1, 0, 8, 0, t, 3, 0, 1, 0]
  · exact w 9 (u t 37) [3, 4 * t + 8, 0, 0, 1, 5, t + 1, 2, 0, 0, 0]
  · exact w 1 (u t 38) [3, 4 * t + 8, 0, 4, 1, 1, t + 1, 10, 0, 0, 0]
  · exact w 0 (u t 39) [3, 4 * t + 9, 9, 0, 0, 0, t, 0, 7, 0, 4]
  · exact w 2 (u t 43) [3, 4 * t + 10, 9, 0, 0, 0, t + 1, 5, 0, 1, 0]
  · exact w 0 (u t 44) [3, 4 * t + 10, 1, 0, 8, 0, t, 0, 23, 0, 0]
  · exact w 40 [0, 0, 16 * t + 34, 1, 0] [2, 0, 4 * t + 7, 5, 1, 0, 0, t, 0, 0, 0]
  · exact w 126 [1, 16 * t + 42, 1, 0] [3, 4 * t + 9, 0, 2, 0, 0, 1, 0, t + 1]
