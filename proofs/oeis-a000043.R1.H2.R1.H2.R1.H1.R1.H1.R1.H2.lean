import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Chokyotager

private def sqProd (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      let b := a * a % m
      sqProd b m k (acc * b % m)

private lemma sqProd_eq (a m : ℕ) : ∀ k acc,
    sqProd a m (k + 1) acc = acc * a ^ (2 ^ (k + 2) - 2) % m := by
  intro k
  induction k generalizing a with
  | zero =>
    intro acc
    simp [sqProd, Nat.mul_mod, pow_two]
  | succ k ih =>
    intro acc
    unfold sqProd
    rw [ih]
    have hpow : 2 ^ (k + 1 + 2) - 2 = 2 + 2 * (2 ^ (k + 2) - 2) := by
      have h1 : 2 ≤ 2 ^ (k + 2) := Nat.le_self_pow (by omega) 2
      have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by rw [pow_succ']
      omega
    have hexp : a ^ (2 ^ (k + 1 + 2) - 2) = (a * a) * (a * a) ^ (2 ^ (k + 2) - 2) := by
      rw [hpow, show 2 + 2 * (2 ^ (k + 2) - 2) = 2 + (2 * (2 ^ (k + 2) - 2)) from rfl]
      rw [Nat.pow_add, Nat.pow_mul, pow_two]
    rw [hexp, ← Nat.mul_assoc]
    simp [Nat.mul_mod, Nat.pow_mod]

private lemma fermat_eq_sqProd (a p : ℕ) (hp : 1 < p) :
    a ^ (2 ^ p - 2) % (2 ^ p - 1) = sqProd a (2 ^ p - 1) (p - 1) 1 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  subst hk
  have h := sqProd_eq a (2 ^ (k + 2) - 1) k 1
  rw [Nat.one_mul] at h
  exact h.symm

private lemma not_fermat_all :
    ∀ p ∈ ([151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283] : List ℕ),
      sqProd ((p - 1) / 2) (2 ^ p - 1) (p - 1) 1 ≠ 1 := by
  decide +kernel

private lemma mem_primes_150_300 (p : ℕ) (hlo : 150 < p) (hhi : p ≤ 300)
    (hp : p.Prime) (hm4 : p % 4 = 3) :
    p ∈ ([151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283] : List ℕ) := by
  have hd : ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), ¬ d ∣ p := by
    intro d hd hdiv
    have hdp : d.Prime := by
      have : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), x.Prime := by decide
      exact this d hd
    have heq := (Nat.prime_dvd_prime_iff_eq hdp hp).mp hdiv
    have hdle : d ≤ 13 := by
      have : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), x ≤ 13 := by decide
      exact this d hd
    omega
  have hcheck : ∀ q ∈ (List.range 38).map (fun k => 151 + 4 * k),
      (∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), ¬ d ∣ q) →
      q ∈ ([151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283] : List ℕ) := by
    decide +kernel
  have hpm : p ∈ (List.range 38).map (fun k => 151 + 4 * k) :=
    List.mem_map.mpr ⟨(p - 151) / 4, List.mem_range.mpr (by omega), by omega⟩
  exact hcheck p hpm hd

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p hlo hhi hp _ hm4 _ hferm _
  exfalso
  have hmem := mem_primes_150_300 p hlo hhi hp hm4
  have hne := not_fermat_all p hmem
  have hmod : ((p - 1) / 2) ^ (2 ^ p - 2) % (2 ^ p - 1) = 1 % (2 ^ p - 1) := hferm
  have h1 : 1 % (2 ^ p - 1) = 1 := Nat.mod_eq_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega)
  rw [fermat_eq_sqProd _ p (by omega), h1] at hmod
  exact hne hmod
