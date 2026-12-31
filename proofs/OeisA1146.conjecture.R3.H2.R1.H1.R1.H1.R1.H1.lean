import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H1_R1

namespace OMA_OeisA1146_H1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, a, b, m, acc =>
    if b = 0 then acc % m
    else if b % 2 = 1 then powModAux fuel ((a * a) % m) (b / 2) m ((acc * a) % m)
    else powModAux fuel ((a * a) % m) (b / 2) m acc

private lemma powModAux_eq (fuel a b m acc : ℕ) (hb : b < 2 ^ fuel) :
    powModAux fuel a b m acc = (acc * a ^ b) % m := by
  induction fuel generalizing a b acc with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    split_ifs with h0 h1
    · subst h0; simp
    · have hdiv : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hdiv]
      have hdecomp : b = 2 * (b / 2) + 1 := by omega
      conv_rhs => rw [hdecomp, pow_succ, pow_mul, pow_two]
      have hmod : ((acc * a) % m * ((a * a) % m) ^ (b / 2)) % m =
                  (acc * a * (a * a) ^ (b / 2)) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [hmod]
      congr 1; ring
    · have hdiv : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih _ _ _ hdiv]
      have hdecomp : b = 2 * (b / 2) := by omega
      conv_rhs => rw [hdecomp, pow_mul, pow_two]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private def checkK (k : ℕ) : Bool :=
  powModAux 9 2 k (k ^ 4 - 1) 1 != 1 || k == 16

private lemma checkAllK : (List.range 149).all (fun d => checkK (2 + d)) = true := by decide

end OMA_OeisA1146_H1

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro k q hhi hlo hdvd _ _ hncop
  have hk4 : 2 ≤ k ^ 4 := by
    have : 2 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hlo 4
    omega
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmod : 2 ^ k % (k ^ 4 - 1) = 1 := by
    rcases hdvd with ⟨c, hc⟩
    have h2k : 2 ^ k = (k ^ 4 - 1) * c + 1 := by omega
    rw [h2k, Nat.mul_add_mod, Nat.mod_eq_of_lt]
    have : 2 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hlo 4
    omega
  have hpm : OMA_OeisA1146_H1.powModAux 9 2 k (k ^ 4 - 1) 1 = 1 := by
    rw [OMA_OeisA1146_H1.powModAux_eq 9 2 k (k ^ 4 - 1) 1 (by omega), one_mul]
    exact hmod
  have hall := OMA_OeisA1146_H1.checkAllK
  rw [List.all_eq_true] at hall
  have hk := hall (k - 2) (List.mem_range.mpr (by omega))
  have hadd : 2 + (k - 2) = k := by omega
  rw [hadd] at hk
  unfold OMA_OeisA1146_H1.checkK at hk
  simp only [hpm, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hk
  subst hk
  exfalso
  apply hncop
  have hord : ordCompl[2] 16 = 1 := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16]
    change 2 ^ 4 / 2 ^ ((2 ^ 4).factorization 2) = 1
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, Nat.div_self (by positivity)]
  rw [hord]
  exact Nat.coprime_one_left _
