import OMAStatements.S_oeis_a217696

open OMA.S_oeis_a217696

theorem OMA.solution : type_of% @OMA.S_oeis_a217696.main := fun n hn => by
  classical
  have inf : (Set.ofPred primeThreeModFour).Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)
  have ex : ∀ p, primeThreeModFour p → ∃ k, qualifies p k := fun p ⟨hpP, hpM⟩ => by
    let sm := (Finset.range p).filter primeThreeModFour
    let L := ∏ r ∈ sm, r
    have ms (r : ℕ) : r ∈ sm ↔ r < p ∧ primeThreeModFour r := by simp [sm]
    have hLpos : 0 < L := Finset.prod_pos fun r hr => ((ms r).mp hr).2.1.pos
    have hpL : p.Coprime L := Nat.coprime_prod_right_iff.mpr fun r hr => by
      obtain ⟨h1, h2, _⟩ := (ms r).mp hr
      exact hpP.coprime_iff_not_dvd.mpr fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd h2.pos hd)) h1
    have hLodd : Odd L := Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr fun r hr =>
      Nat.coprime_two_left.mpr ⟨r / 2, by have := ((ms r).mp hr).2.2; omega⟩)
    let res : ℤ := 2 * (L : ℤ) - p
    have hrm : res ≡ 3 [ZMOD 4] := by obtain ⟨u, hu⟩ := hLodd; unfold Int.ModEq res; omega
    have hcL : IsCoprime res (L : ℤ) := by
      obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (L : ℤ) := by simpa using hpL
      exact ⟨-x, y + 2 * x, by dsimp [res]; linear_combination hxy⟩
    have hc4 : IsCoprime res (4 : ℤ) := by
      have : res % 4 = 3 := by simpa [Int.ModEq] using hrm
      exact ⟨-1, (res + 1) / 4, by omega⟩
    obtain ⟨q, hqGt, hqP, hqC⟩ := Nat.forall_exists_prime_gt_and_zmodEq (2 * p) (q := 4 * L) (by omega)
      (by push_cast; exact hc4.mul_right hcL)
    have hqM : q % 4 = 3 := by
      have hd : (4 : ℤ) ∣ ↑(4 * L) := ⟨(L : ℤ), by push_cast; ring⟩
      exact_mod_cast (hqC.of_dvd hd).trans hrm
    let k := (p + q - 2) / 4
    have hSum : p + q = 4 * k + 2 := by dsimp [k]; omega
    refine ⟨k, by dsimp [k]; omega, ⟨hpP, hpM⟩, ⟨q, hqP, hSum⟩, fun r hrLt hr ⟨t, htP, htSum⟩ => ?_⟩
    have hrL : r ∣ L := Finset.dvd_prod_of_mem _ ((ms r).mpr ⟨hrLt, hr⟩)
    have hrD : (r : ℤ) ∣ (q : ℤ) - res := Int.modEq_iff_dvd.mp (hqC.of_dvd (by exact_mod_cast dvd_mul_of_dvd_right hrL 4)).symm
    have hrSum : r ∣ p + q := by
      have h : (r : ℤ) ∣ (p : ℤ) + q := (show (p : ℤ) + q = ((q : ℤ) - res) + 2 * L by dsimp [res]; ring) ▸
        hrD.add (dvd_mul_of_dvd_right (by exact_mod_cast hrL) 2)
      exact_mod_cast h
    rw [hSum, ← htSum] at hrSum
    have := (Nat.prime_dvd_prime_iff_eq hr.1 htP).mp ((Nat.dvd_add_iff_right (dvd_refl r)).mpr hrSum)
    omega
  have hk : 1 ≤ n ∧ ∃ k, qualifies (prime n) k := ⟨hn, ex _ (Nat.nth_mem_of_infinite inf (n - 1))⟩
  exact ⟨Nat.find hk.2, by rw [a, dif_pos hk]⟩
