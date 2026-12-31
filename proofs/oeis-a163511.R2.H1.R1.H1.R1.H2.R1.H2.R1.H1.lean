import OMAReductions.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Among the odd inputs 601 through 1199, the five residue classes modulo 31
leave 49 candidates. The fifth-power test modulo 151 excludes 39, and
the test modulo 311 excludes the remaining ten. Both residue tests are
verified on every residue of the corresponding modulus.
-/

namespace OMA.A163511Band

open OMA.S_oeis_a163511 (a step)

-- Read at most k binary digits by structural recursion.
private def readBits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 2 :: readBits k (n / 2)

private theorem readBits_eq (k n : ℕ) (h : n < 2 ^ k) :
    readBits k n = Nat.digits 2 n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    simp [readBits]
  | succ k ih =>
    by_cases hn : n = 0
    · subst n
      simp [readBits]
    have hd : n / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    rw [readBits, if_neg hn, Nat.digits_def' (by decide : 1 < 2)
      (Nat.pos_of_ne_zero hn), ih _ hd]

private def value (u : ℕ) : ℕ :=
  let s := ((readBits 52 (u ^ 5)).dropLast).foldl step (2, 1)
  s.2 * s.1

private theorem value_eq {u : ℕ} (hu : 0 < u) (hi : u ≤ 1200) :
    value u = a (u ^ 5) := by
  have h : u ^ 5 < 2 ^ 52 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hi 5) (by decide)
  unfold value a
  rw [if_neg (pow_ne_zero 5 hu.ne'), readBits_eq 52 _ h]

private abbrev test (m x : ℕ) : Prop :=
  let r := (x % m) ^ ((m - 1) / 5) % m
  r = 0 ∨ r = 1

private theorem test_power (m : ℕ) (hm : 0 < m)
    (hc : ∀ i : Fin m, test m (i.val ^ 5)) (y : ℕ) : test m (y ^ 5) := by
  have h : y ^ 5 % m = (y % m) ^ 5 % m := Nat.pow_mod ..
  unfold test
  rw [h]
  exact hc ⟨y % m, Nat.mod_lt y hm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem both (y : ℕ) : test 151 (y ^ 5) ∧ test 311 (y ^ 5) :=
  ⟨test_power 151 (by decide) (by decide +kernel) y,
   test_power 311 (by decide) (by decide +kernel) y⟩

private abbrev allowed (u : ℕ) : Prop :=
  u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkedBand : ∀ i : Fin 300,
    let u := 601 + 2 * i.val
    allowed u → ¬ (test 151 (value u) ∧ test 311 (value u)) := by
  decide +kernel

end OMA.A163511Band

open OMA.A163511Band in
theorem OMA.solution : OMA.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u y hlo hhi _ ho hr _ _ _ heq
  obtain ⟨j, hj⟩ := ho
  let i : Fin 300 := ⟨j - 300, by omega⟩
  have hi : 601 + 2 * i.val = u := by dsimp [i]; omega
  have h : allowed u → ¬ (test 151 (value u) ∧ test 311 (value u)) := by
    rw [← hi]
    exact checkedBand i
  have bad := h hr
  rw [value_eq (by omega : 0 < u) hhi, heq] at bad
  exact bad (both y)
