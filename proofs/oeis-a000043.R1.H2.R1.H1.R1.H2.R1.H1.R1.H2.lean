import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a000043.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a000043.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → 31 < p → (¬ ∃ a : ℕ, p = 2 ^ a + 1) → Nat.Coprime (p - 1) (2 ^ p - 1) → (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → (2 ^ p - 1).Prime

/-- `b ^ (2 ^ k - 1) % m` を構造的再帰で計算する -/
private def powTwoSubOneMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 =>
    let r := powTwoSubOneMod b m k
    (r * r * b) % m

private theorem powTwoSubOneMod_eq (b m : ℕ) :
    ∀ k : ℕ, powTwoSubOneMod b m k = b ^ (2 ^ k - 1) % m
  | 0 => by
    simp [powTwoSubOneMod]
  | k + 1 => by
    dsimp only [powTwoSubOneMod]
    rw [powTwoSubOneMod_eq b m k]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [hexp, pow_add, pow_add, pow_one]
    calc
      (b ^ (2 ^ k - 1) % m * (b ^ (2 ^ k - 1) % m) * b) % m
          = ((b ^ (2 ^ k - 1) % m * (b ^ (2 ^ k - 1) % m)) % m * (b % m)) % m :=
            Nat.mul_mod _ _ _
      _ = ((b ^ (2 ^ k - 1) * b ^ (2 ^ k - 1)) % m * (b % m)) % m := by
            rw [← Nat.mul_mod (b ^ (2 ^ k - 1)) (b ^ (2 ^ k - 1)) m]
      _ = (b ^ (2 ^ k - 1) * b ^ (2 ^ k - 1) * b) % m :=
            (Nat.mul_mod _ _ _).symm

/-- `b ^ (2 ^ p - 2) % m` を計算する(`1 ≤ p`) -/
private def powTwoSubTwoMod (b m p : ℕ) : ℕ :=
  let r := powTwoSubOneMod b m (p - 1)
  (r * r) % m

private theorem powTwoSubTwoMod_eq (b m p : ℕ) (hp : 1 ≤ p) :
    powTwoSubTwoMod b m p = b ^ (2 ^ p - 2) % m := by
  dsimp only [powTwoSubTwoMod]
  rw [powTwoSubOneMod_eq b m (p - 1)]
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hexp : 2 ^ p - 2 = (2 ^ (p - 1) - 1) + (2 ^ (p - 1) - 1) := by
    have hpow : 2 ^ p = 2 ^ (p - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hp]
      rw [pow_succ]
    omega
  rw [hexp, pow_add, ← Nat.mul_mod]

/-- 17以下の素因子を持つかどうかを判定する -/
private def hasSmallFactor (n : ℕ) : Bool :=
  (n % 2 == 0) || (n % 3 == 0) || (n % 5 == 0) || (n % 7 == 0) ||
  (n % 11 == 0) || (n % 13 == 0) || (n % 17 == 0)

private theorem hasSmallFactor_false_of_prime {p : ℕ} (hp : p.Prime) (hgt : 150 < p) :
    hasSmallFactor p = false := by
  have hdvd : ∀ d : ℕ, 1 < d → d < p → (p % d == 0) = false := by
    intro d hd1 hdp
    rw [beq_eq_false_iff_ne]
    intro hzero
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hzero) with h1 | hself <;> omega
  simp only [hasSmallFactor,
    hdvd 2 (by omega) (by omega), hdvd 3 (by omega) (by omega),
    hdvd 5 (by omega) (by omega), hdvd 7 (by omega) (by omega),
    hdvd 11 (by omega) (by omega), hdvd 13 (by omega) (by omega),
    hdvd 17 (by omega) (by omega), Bool.false_or]

/-- `p` が小素因子を持つ、257である、または合同式の反例であることを検証する -/
private def checkOne (p : ℕ) : Bool :=
  if hasSmallFactor p then true
  else if p == 257 then true
  else powTwoSubTwoMod (p - 1) (2 ^ p - 1) p != 1

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => if checkOne lo then checkRange (lo + 1) n else false

private theorem checkRange_spec :
    ∀ n lo p : ℕ, checkRange lo n = true → lo ≤ p → p < lo + n → checkOne p = true
  | 0, _, _, _, hlo, hhi => by omega
  | n + 1, lo, p, hchk, hlo, hhi => by
    simp only [checkRange] at hchk
    split at hchk
    · rename_i hlo_ok
      by_cases hp : p = lo
      · subst hp; exact hlo_ok
      · exact checkRange_spec n (lo + 1) p hchk (by omega) (by omega)
    · cases hchk

private theorem checkRange_151_150 : checkRange 151 150 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p h150 h300 hp _ hnotFermat _ hcong
  exfalso
  have hchk := checkRange_spec 150 151 p checkRange_151_150 (by omega) (by omega)
  have hsf := hasSmallFactor_false_of_prime hp h150
  have hne257 : (p == 257) = false := by
    rw [beq_eq_false_iff_ne]
    intro hp257
    subst hp257
    exact hnotFermat ⟨8, by norm_num⟩
  rw [checkOne, hsf, hne257] at hchk
  simp only [Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq] at hchk
  apply hchk
  rw [powTwoSubTwoMod_eq (p - 1) (2 ^ p - 1) p (by omega)]
  change (p - 1) ^ (2 ^ p - 2) % (2 ^ p - 1) = 1 % (2 ^ p - 1) at hcong
  rw [hcong]
  exact Nat.mod_eq_of_lt (by
    have h4 : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega)
