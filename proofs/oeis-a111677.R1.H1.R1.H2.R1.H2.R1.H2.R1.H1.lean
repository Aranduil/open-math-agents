import OMAReductions.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a111677.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a111677.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m : ℕ, 606 < m → m ≤ 1212 → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →     let q := 10 ^ (Nat.digits 10 m).length     ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧       p₁ < p₂ ∧ p₂ < m * q

-- Source: https://lefttosolve.com/r/193882#proofs/oeis-a240131.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou
-- Source: proofs/oeis-a240131.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- Credit: @qwe75983 with OpenAI Codex
-- Source: proofs/oeis-a240131.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @PythonProgrammer77

-- 350以下の素因数がないことから351の平方未満で素数性を判定する。
private theorem primeCert (n : ℕ)
    (h : 350 < n ∧ n < 351^2 ∧ n.Coprime (Nat.factorial 350)) : n.Prime := by
  obtain ⟨lo, hi, g⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hu hd
  have hs : n.sqrt < 351 := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact hi)
  have h := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 350))
  rw [show n.gcd (Nat.factorial 350) = 1 from g] at h
  have := Nat.eq_one_of_dvd_one h
  omega

-- 第1の素数にm自身を使い、第2の素数はmの左に1から12までの数を付けて探す。
set_option maxRecDepth 12000 in
private theorem prefixes : ∀ i : Fin 606,
    let m := 607 + i.val
    (m % 10 = 1 ∨ m % 10 = 9) → m.Coprime (Nat.factorial 35) →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ j : Fin 12,
      let n := (j.val + 1) * q + m
      (350 < n ∧ n < 351^2 ∧ n.Coprime (Nat.factorial 350)) ∧
      m % q = m ∧ n % q = m ∧ m < n ∧ n < m * q := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a111677_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm hp
  let i : Fin 606 := ⟨m - 607, by omega⟩
  have he : 607 + i.val = m := by dsimp [i]; omega
  have h := prefixes i
  dsimp only at h
  rw [he] at h
  have h35 : m.Coprime (Nat.factorial 35) :=
    hp.coprime_iff_not_dvd.mpr fun h => (by omega : ¬ m ≤ 35) (hp.dvd_factorial.mp h)
  obtain ⟨j, hj, hrest⟩ := h hm h35
  exact ⟨m, _, hp, primeCert _ hj, hrest⟩
