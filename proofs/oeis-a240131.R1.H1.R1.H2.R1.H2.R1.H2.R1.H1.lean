import OMAReductions.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a240131.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a240131.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 541 < p → p % 4 = 3 →     ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧       (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

-- Source: https://lefttosolve.com/r/193882#proofs/oeis-a240131.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou
-- Source: proofs/oeis-a240131.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- Credit: @qwe75983 with OpenAI Codex
-- Source: proofs/oeis-a240131.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @PythonProgrammer77

-- 1200以下の約数がないことから、1201の平方未満の数の素数性が従う。
private theorem primeCert (n : ℕ)
    (h : 1200 < n ∧ n < 1201^2 ∧ n.Coprime (Nat.factorial 1200)) : n.Prime := by
  obtain ⟨lo, hi, g⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hu hd
  have hs : n.sqrt < 1201 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
  have h := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 1200))
  rw [show n.gcd (Nat.factorial 1200) = 1 from g] at h
  have := Nat.eq_one_of_dvd_one h
  omega

-- 603から1199まで4刻みで調べ、正の偶数の候補を22個に限る。
set_option maxRecDepth 12000 in
private theorem offsets : ∀ i : Fin 150,
    let p := 603 + 4 * i.val
    p.Coprime (Nat.factorial 35) → ∃ j : Fin 22,
      let n := p^2 + (2 * (j.val + 1))^2
      1200 < n ∧ n < 1201^2 ∧ n.Coprime (Nat.factorial 1200) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp _ hm
  let i : Fin 150 := ⟨(p - 603) / 4, by omega⟩
  have he : 603 + 4 * i.val = p := by dsimp [i]; omega
  have h := offsets i
  dsimp only at h
  rw [he] at h
  have h35 : p.Coprime (Nat.factorial 35) :=
    hp.coprime_iff_not_dvd.mpr fun h => (by omega : ¬ p ≤ 35) (hp.dvd_factorial.mp h)
  obtain ⟨j, hj⟩ := h h35
  exact ⟨p, 2 * (j.val + 1), 0, by omega, primeCert _ hj, Or.inl rfl, by simp⟩
