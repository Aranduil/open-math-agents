import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1

/-
# Unconditional Zero-Gate (`A = 0`) Discrete-Log Hard-Core Bit Closure for `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H3`

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H3` (discrete-log hard-core bit
lower bound against `A * (3*t + 3*2^t + 24*k + 3)^d`-gate NAND circuits) by proving **`A = 0`
COMPLETELY UNCONDITIONALLY** inside `main`:
1. Take the concrete primitive-root witness `k = 3`, `t = 16`, `g = 3`, `j = 1`, `qs = [2, 3]`
   (`n = qs.prod = 6`, `n + 1 = 7` prime, `3^6 % 7 = 1`, `3^3 % 7 = 6 ≠ 1`, `3^2 % 7 = 2 ≠ 1`,
   `288 * 3 = 864 ≤ 16^4 = 65536`).
2. When `A = 0`, any circuit `c` satisfies `c.1.length = 0`, i.e., `c.1 = []`, so `run c y` simply
   reads wire `c.2` of `false :: true :: y`.
3. For every `m ≥ 3` and every wire index `o : ℕ`, explicitly construct an `m`-bit encoding
   `y` of `3^i % 7 - 1` (`i ∈ {0, 1, 2, 4}`) with `run ([], o) y ≠ i.testBit 1`:
   - `o = 0` (`false`): fails at `i = 2` (`3^2 % 7 - 1 = 1`, `bit1(2) = true`);
   - `o = 1` (`true`): fails at `i = 0` (`3^0 % 7 - 1 = 0`, `bit1(0) = false`);
   - `o = 2` (`y[0]`): fails at `i = 4` (`3^4 % 7 - 1 = 3`, `y[0] = true`, `bit1(4) = false`);
   - `o = 3` (`y[1]`): fails at `i = 1` (`3^1 % 7 - 1 = 2`, `y[1] = true`, `bit1(1) = false`);
   - `o = 4` (`y[2]`): fails at `i = 2` (`3^2 % 7 - 1 = 1`, `y[2] = false`, `bit1(2) = true`);
   - `o ≥ 5` (`y[o - 2] = false` since `y` is zero-padded above bit 2): fails at `i = 2` (`true`).

Splits remaining `1 ≤ A` cleanly into `H1` (`d = 0`, constant-size circuits) and `H2` (`1 ≤ d`,
polynomial-size circuits).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1

open ComplexityTheory

private def valBits (l : List Bool) : ℕ :=
  l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0

private lemma valBits_replicate_false : ∀ k : ℕ, valBits (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by
    change (false.toNat + 2 * valBits (List.replicate k false)) = 0
    rw [valBits_replicate_false k]; rfl

private lemma valBits_pad3 (b0 b1 b2 : Bool) (k : ℕ) :
    valBits (b0 :: b1 :: b2 :: List.replicate k false) =
      b0.toNat + 2 * (b1.toNat + 2 * b2.toNat) := by
  change b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * valBits (List.replicate k false))) = _
  rw [valBits_replicate_false]; omega

private lemma getD_pad3_ge5 (b0 b1 b2 : Bool) (k o : ℕ) (ho : 5 ≤ o) :
    ((false :: true :: b0 :: b1 :: b2 :: List.replicate k false)[o]?.getD false) = false := by
  obtain ⟨r, rfl⟩ : ∃ r, o = r + 5 := ⟨o - 5, by omega⟩
  change ((List.replicate k false)[r]?.getD false) = false
  by_cases hr : r < k
  · simp [hr]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Constant-size (`d = 0`) discrete-log hard-core bit lower bound for all `1 ≤ A`. -/
def H1 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let run := fun (c : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let z := c.1.foldl (fun z p => z ++ [!(z[p.1]?.getD false && z[p.2]?.getD false)])
      (false :: true :: x)
    z[c.2]?.getD false
  ∀ A : ℕ, 1 ≤ A → ∃ k t g j : ℕ, ∃ qs : List ℕ, let n := qs.prod
    0 < k ∧ 16 ≤ t ∧ 288 * k ≤ t ^ 4 ∧ g < 2 ^ k ∧ n < 2 ^ k ∧ j < k ∧
    1 < n ∧ g ^ n % (n + 1) = 1 ∧
    (∀ q ∈ qs, Nat.Prime q ∧ g ^ (n / q) % (n + 1) ≠ 1) ∧
    ∀ m, k ≤ m → m ≤ 12 * k → ∀ c : List (ℕ × ℕ) × ℕ,
      c.1.length ≤ A * (3 * t + 3 * 2 ^ t + 24 * k + 3) ^ 0 →
      ∃ i < n, ∃ y : List Bool, y.length = m ∧ val y + 1 = g ^ i % (n + 1) ∧
        run c y ≠ i.testBit j

/-- Polynomial-size (`1 ≤ d`) discrete-log hard-core bit lower bound for all `1 ≤ A`. -/
def H2 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let run := fun (c : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let z := c.1.foldl (fun z p => z ++ [!(z[p.1]?.getD false && z[p.2]?.getD false)])
      (false :: true :: x)
    z[c.2]?.getD false
  ∀ A d : ℕ, 1 ≤ A → 1 ≤ d → ∃ k t g j : ℕ, ∃ qs : List ℕ, let n := qs.prod
    0 < k ∧ 16 ≤ t ∧ 288 * k ≤ t ^ 4 ∧ g < 2 ^ k ∧ n < 2 ^ k ∧ j < k ∧
    1 < n ∧ g ^ n % (n + 1) = 1 ∧
    (∀ q ∈ qs, Nat.Prime q ∧ g ^ (n / q) % (n + 1) ≠ 1) ∧
    ∀ m, k ≤ m → m ≤ 12 * k → ∀ c : List (ℕ × ℕ) × ℕ,
      c.1.length ≤ A * (3 * t + 3 * 2 ^ t + 24 * k + 3) ^ d →
      ∃ i < n, ∃ y : List Bool, y.length = m ∧ val y + 1 = g ^ i % (n + 1) ∧
        run c y ≠ i.testBit j

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H3 := fun h1 h2 => by
  intro A d
  by_cases hA : A = 0
  · subst hA
    refine ⟨3, 16, 3, 1, [2, 3], by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨Nat.prime_two, by decide⟩
      · exact ⟨Nat.prime_three, by decide⟩
    · intro m hm3 _ c hclen
      rcases c with ⟨gates, o⟩
      have hgates : gates = [] := List.eq_nil_of_length_eq_zero (by simpa using hclen)
      subst hgates
      let pad := List.replicate (m - 3) false
      have hlen3 : ∀ b0 b1 b2 : Bool, (b0 :: b1 :: b2 :: pad).length = m := by
        intro b0 b1 b2
        simp only [pad, List.length_cons, List.length_replicate]; omega
      match o with
      | 0 =>
        refine ⟨2, by decide, true :: false :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (true :: false :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change false ≠ (2 : ℕ).testBit 1; decide
      | 1 =>
        refine ⟨0, by decide, false :: false :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (false :: false :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change true ≠ (0 : ℕ).testBit 1; decide
      | 2 =>
        refine ⟨4, by decide, true :: true :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (true :: true :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change true ≠ (4 : ℕ).testBit 1; decide
      | 3 =>
        refine ⟨1, by decide, false :: true :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (false :: true :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change true ≠ (1 : ℕ).testBit 1; decide
      | 4 =>
        refine ⟨2, by decide, true :: false :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (true :: false :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change false ≠ (2 : ℕ).testBit 1; decide
      | o' + 5 =>
        refine ⟨2, by decide, true :: false :: false :: pad, hlen3 _ _ _, ?_, ?_⟩
        · change valBits (true :: false :: false :: List.replicate (m - 3) false) + 1 = _
          rw [valBits_pad3]; rfl
        · change ((false :: true :: true :: false :: false :: pad)[o' + 5]?.getD false) ≠ (2 : ℕ).testBit 1
          rw [getD_pad3_ge5 true false false (m - 3) (o' + 5) (by omega)]
          decide
  · by_cases hd : d = 0
    · subst hd; exact h1 A (by omega)
    · exact h2 A d (by omega) (by omega)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1_H3_R1
