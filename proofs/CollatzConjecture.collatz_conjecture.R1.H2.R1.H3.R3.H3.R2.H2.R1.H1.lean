import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (n k o e : ℕ), n % 2 = 0 → 100000 ≤ n →     n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →     971 ≤ o → 1539 ≤ e → 2510 ≤ k → o + e = k →     3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →     collatzStep^[k] n = n →     let S := (range k).image (fun i => collatzStep^[i] n)     let O := (S.filter (fun x => x % 2 = 1)).card     let E := (S.filter (fun x => ¬ x % 2 = 1)).card     971 ≤ O → 3^O < 2^E →     (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) →     ∃ i : ℕ, collatzStep^[i] n < n

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1.H1 := by
  intro n k o e hn _ hm
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

