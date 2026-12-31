import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m n : ℕ, 600 < m → m ≤ 1200 → 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 1 → (n + 3) % 3 ≠ 0 →     (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →     3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠       4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

private def fiveProduct (k : ℕ) : ℕ :=
  (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5)

private theorem distinctProducts :
    ∀ i : Fin 50, ∀ j : Fin 300,
      3 * fiveProduct (603 + 12 * i.val) ≠ 4 * fiveProduct (2 + 4 * j.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hm₀ hm₁ hn₀ hn₁ hn₄ _ hm₄ hm₃
  -- mは12で割ると3余り、nは4で割ると2余る。
  let i : Fin 50 := ⟨(m - 603) / 12, by omega⟩
  let j : Fin 300 := ⟨n / 4, by omega⟩
  have hm : m = 603 + 12 * i.val := by dsimp [i]; omega
  have hn : n = 2 + 4 * j.val := by dsimp [j]; omega
  change 3 * fiveProduct m ≠ 4 * fiveProduct n
  rw [hm, hn]
  exact distinctProducts i j
