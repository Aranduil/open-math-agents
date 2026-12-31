import OMAReductions.R_oeis_a392283_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
For every divisor d of m, membership in A392283 forces φ(d) to divide m + 3.
Testing the first three prime factors with multiplicities leaves eight odd
numbers in this interval. Each has a divisor among 25, 27, 45 and 49 whose
totient rules it out. See also the repeated-factor observation by
SantaDemolisher in the A392283 desk notes.
-/

namespace TotientPlusThree

private theorem testPrime {m d : ℕ} (h : m.totient ∣ m + 3) (hd : d ∣ m) :
    d = 1 ∨ d.minFac - 1 ∣ m + 3 := by
  by_cases e : d = 1
  · exact Or.inl e
  right
  rw [← Nat.totient_prime (Nat.minFac_prime e)]
  exact (Nat.totient_dvd_of_dvd ((Nat.minFac_dvd d).trans hd)).trans h

private theorem check (j : Fin 7) : ∀ i : Fin 22,
    let m := 311 + 2 * (22 * j.val + i.val)
    let b := m / m.minFac
    let c := b / b.minFac
    (m = 1 ∨ m.minFac - 1 ∣ m + 3) →
    (b = 1 ∨ b.minFac - 1 ∣ m + 3) →
    (c = 1 ∨ c.minFac - 1 ∣ m + 3) →
    (25 ∣ m → 20 ∣ m + 3) → (27 ∣ m → 18 ∣ m + 3) →
    (45 ∣ m → 24 ∣ m + 3) → (49 ∣ m → 42 ∣ m + 3) → False := by
  fin_cases j <;> decide +kernel

private theorem exclude (m : ℕ) (lo : 309 < m) (hi : m ≤ 618) (ho : Odd m) :
    ¬ m.totient ∣ m + 3 := by
  intro h
  let t := (m - 311) / 2
  let j : Fin 7 := ⟨t / 22, by unfold t; omega⟩
  let i : Fin 22 := ⟨t % 22, by omega⟩
  have e : 311 + 2 * (22 * j.val + i.val) = m := by
    obtain ⟨r, hr⟩ := ho
    dsimp [i, j, t]
    omega
  have bad := check j i
  dsimp only at bad
  rw [e] at bad
  have div (n : ℕ) : n / n.minFac ∣ n := ⟨_, (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩
  have sub (d v : ℕ) (hd : d.totient = v) (hm : d ∣ m) : v ∣ m + 3 := by
    rw [← hd]
    exact (Nat.totient_dvd_of_dvd hm).trans h
  exact bad (testPrime h (dvd_refl m)) (testPrime h (div m))
    (testPrime h ((div _).trans (div m)))
    (sub 25 20 (by decide +kernel)) (sub 27 18 (by decide +kernel))
    (sub 45 24 (by decide +kernel)) (sub 49 42 (by decide +kernel))

end TotientPlusThree

theorem OMA.solution : OMA.R_oeis_a392283_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ ho _ h
  exact (TotientPlusThree.exclude m lo hi ho h).elim
