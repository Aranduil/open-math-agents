import OMAReductions.R_oeis_a070931_R1_H1_R2_H1_R1_H2_R1

-- Step oeis-a070931.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a070931.R1.H1.R2.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ u z : ℕ, 300 < u → u ≤ 600 → 5 ≤ u → Even u →     (∀ p : ℕ, p.Prime → p ∣ u^3+1 →       (p = 2 ∨ p % 4 = 1) ∧ (p ∣ u+1 ∨ p % 12 = 1)) →     z^2 ≠ u^5 + u^3 + 1

def OMA_ok (u : ℕ) : Bool :=
  (List.range 24).any (fun q => decide (2 ≤ q) &&
    (List.range q).all (fun r => r^2 % q != (u^5+u^3+1) % q))

theorem OMA_all : (List.range' 302 150 2).all OMA_ok = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a070931_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro u z h1 h2 _ hev _ hz
  have hmem : u ∈ List.range' 302 150 2 := by
    rw [List.mem_range']
    obtain ⟨k, rfl⟩ := hev
    exact ⟨k - 151, by omega, by omega⟩
  have hok := List.all_eq_true.mp OMA_all u hmem
  unfold OMA_ok at hok
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at hq
  obtain ⟨hq2, hr⟩ := hq
  apply hr (z % q) (Nat.mod_lt _ (by omega))
  rw [← Nat.pow_mod, hz]

