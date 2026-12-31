import OMAStatements.S_mo_379135_c2

open OMA.S_mo_379135_c2

private theorem rep_add (B a b : ℕ) :
    repunit B (a + b) = repunit B a + B ^ a * repunit B b := by
  unfold repunit
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_add]

private theorem rep_mul (B a b : ℕ) :
    repunit B (a * b) = repunit B a * repunit (B ^ a) b := by
  induction b with
  | zero => simp [repunit]
  | succ b ih =>
    rw [Nat.mul_succ, rep_add, ih, pow_mul]
    simp only [repunit, Finset.sum_range_succ, Nat.mul_add]
    ring

private theorem rep_gt (B N : ℕ) (hB : 2 ≤ B) (hN : 2 ≤ N) :
    N < repunit B N := by
  unfold repunit
  have hpow (i : ℕ) : 1 ≤ B ^ i := Nat.one_le_pow i B (by omega)
  have hstrict : (∑ i ∈ Finset.range N, (1 : ℕ)) < ∑ i ∈ Finset.range N, B ^ i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact hpow i
    · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using (show 1 < B by omega)⟩
  simpa using hstrict

private theorem rep_prime (B N : ℕ) (hB : 2 ≤ B) (hN : 3 ≤ N)
    (hp : Nat.Prime (repunit B N)) : Nat.Prime N := by
  by_contra hn
  obtain ⟨a, hda, ha, hal⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ N) hn
  obtain ⟨b, hb⟩ := hda
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all <;> omega
  have hab : 2 ≤ B ^ a := by
    calc
      2 ≤ B := hB
      _ = B ^ 1 := by simp
      _ ≤ B ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hb, rep_mul] at hp
  have h₁ := rep_gt B a hB ha
  have h₂ := rep_gt (B ^ a) b hab hb2
  exact (Nat.not_prime_mul (by omega) (by omega)) hp

private theorem rep_mod (B N : ℕ) (hB : 2 ≤ B) (hN : 3 ≤ N)
    (hp : Nat.Prime (repunit B N)) (hq : Nat.Prime N) :
    N ∣ repunit B N - 1 := by
  letI : Fact (Nat.Prime N) := ⟨hq⟩
  have hcast : (repunit B N : ZMod N) = 1 := by
    have hb : (B : ZMod N) ≠ 1 := by
      intro he
      have hz : (repunit B N : ZMod N) = 0 := by
        simp [repunit, he]
      have hd : N ∣ repunit B N := (ZMod.natCast_eq_zero_iff _ _).mp hz
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · have := rep_gt B N hB (by omega)
        omega
    have hgeom : ((B : ZMod N) - 1) * (repunit B N : ZMod N) =
        (B : ZMod N) ^ N - 1 := by
      simp only [repunit, Nat.cast_sum, Nat.cast_pow]
      rw [mul_comm, geom_sum_mul]
    rw [ZMod.pow_card] at hgeom
    exact mul_left_cancel₀ (sub_ne_zero.mpr hb) (by simpa using hgeom)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hpos := rep_gt B N hB (by omega)
  rw [Nat.cast_sub (by omega), hcast, Nat.cast_one, sub_self]

private theorem jacobi_reverse (n N : ℕ) (hN : 3 ≤ N) (hn : N < n)
    (hd : N ∣ n - 1) : jacobiSym (n : ℤ) N = 1 := by
  have hm : 1 ≡ n [MOD N] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
  rw [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < N by omega)] at hm
  have hz : (n : ℤ) % (N : ℤ) = 1 := by exact_mod_cast hm.symm
  rw [jacobiSym.mod_left (n : ℤ) N, hz, jacobiSym.one_left]

private theorem jacobi_flip (n N : ℕ) (hn : n % 4 = 3) :
    jacobiSym (-(N : ℤ)) n = -jacobiSym (N : ℤ) n := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four hn, neg_one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_379135_c2.main := by
  have first : ∀ B N : ℕ, 2 ≤ B → 3 ≤ N → Nat.Prime (repunit B N) →
      Nat.Prime N ∧ N ∣ repunit B N - 1 := by
    intro B N hB hN hp
    have hq := rep_prime B N hB hN hp
    exact ⟨hq, rep_mod B N hB hN hp hq⟩
  have second : ∀ B N : ℕ, 2 ≤ B → 3 ≤ N → N % 4 = 1 →
      Nat.Prime (repunit B N) → repunit B N % 4 = 3 →
      jacobiSym (N : ℤ) (repunit B N) = 1 ∧
      jacobiSym (-(N : ℤ)) (repunit B N) = -1 ∧
      IsSquare (N : ZMod (repunit B N)) ∧ ¬ IsSquare (-(N : ZMod (repunit B N))) := by
    intro B N hB hN hmod hp hn
    letI : Fact (Nat.Prime (repunit B N)) := ⟨hp⟩
    have hr := jacobi_reverse _ N hN (rep_gt B N hB (by omega)) (first B N hB hN hp).2
    have ho : Odd (repunit B N) := Nat.odd_iff.mpr (by omega)
    have hj := (jacobiSym.quadratic_reciprocity_one_mod_four hmod ho).trans hr
    have hk := jacobi_flip _ N hn
    rw [hj] at hk
    exact ⟨hj, hk, by simpa using ZMod.isSquare_of_jacobiSym_eq_one hj,
      by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hk⟩
  have third : ∀ B N : ℕ, 2 ≤ B → 3 ≤ N → N % 4 = 3 →
      Nat.Prime (repunit B N) → repunit B N % 4 = 3 →
      jacobiSym (-(N : ℤ)) (repunit B N) = 1 ∧
      jacobiSym (N : ℤ) (repunit B N) = -1 ∧
      IsSquare (-(N : ZMod (repunit B N))) ∧ ¬ IsSquare (N : ZMod (repunit B N)) := by
    intro B N hB hN hmod hp hn
    letI : Fact (Nat.Prime (repunit B N)) := ⟨hp⟩
    have hr := jacobi_reverse _ N hN (rep_gt B N hB (by omega)) (first B N hB hN hp).2
    have hj := jacobiSym.quadratic_reciprocity_three_mod_four hmod hn
    rw [hr] at hj
    have hk := jacobi_flip _ N hn
    rw [hj, neg_neg] at hk
    exact ⟨hk, hj, by simpa using ZMod.isSquare_of_jacobiSym_eq_one hk,
      by simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj⟩
  refine ⟨first, second, third, ?_⟩
  intro B N hB hN hn h hp
  rcases h with ⟨hmod, hj⟩ | ⟨hmod, hj⟩
  · have hk := (second B N hB hN hmod hp hn).2.1
    omega
  · have hk := (third B N hB hN hmod hp hn).2.1
    omega
