import OMAReductions.R_oeis_a187714_R1

-- Reduction oeis-a187714.R1.H1.R2 of step oeis-a187714.R1.H1
-- Credit: @GTXFerrari
-- Adapted from my earlier fifteen-prime grid proof for oeis-a187714.R1.H2.R2.
-- The residue restriction, combined tables, witness and supplementary bound differ.

namespace OMA.R_oeis_a187714_R1_H1_R2
open OMA.S_oeis_a187714 Finset

/-!
# The fixed cover in the 9 modulo 12 class and supplementary divisors

Separate the fixed cover in the sequence definition from the much stronger
minimality conjecture in its comments. The periods fall into three groups
dividing 24, 36 and 60. Over one residue modulo 24 the remaining exponents
form a 3 by 5 grid. The second group covers rows, the third covers columns.
If the grid is covered then every row or every column is covered.

The full-row fibers occupy at most one class modulo six. The same holds for
the full-column fibers. Thus the first five primes must leave holes in at
most two classes modulo six. These constraints concern the entire exponent
range, without checking multipliers one by one.

Each active prime p contributes wₚ · m modulo M, where M is twelve times
the product of the fifteen primes. The coefficient wₚ is 1 modulo p
and 0 modulo all other factors, including 12. The analogous coefficient
for 12 handles the condition m ≡ 9 mod 12. The sum of the coefficients
is checked to be 1 modulo M. All table comparisons use kernel reduction.

Theorem `least_fixed` settles the minimum for this particular cover,
including the positive witness. Every smaller admissible m leaves a whole
progression of positive exponents untouched. On such a progression we
bound the number of terms hit by any supplementary prime in a finite block,
then minimize an arbitrary finite supplement to obtain private witnesses.
The two hypotheses at the end concern
other finite covers and the case of unbounded least prime factors.
-/

/-- Shift to one period. An unused prime is encoded by the period itself. -/
lemma phase (m p d : ℕ) (hp : 1 < p) (hd : 0 < d)
    (hpow : 2 ^ d % p = 1)
    (ht : ∀ i : Fin d, 2 ^ i.val % p = 1 → i.val = 0) :
    ∃ r : ℕ, r ≤ d ∧ (∀ k : ℕ, m * 2 ^ k % p = 1 ↔ k % d = r) := by
  have cyc (k : ℕ) : 2 ^ k ≡ 2 ^ (k % d) [MOD p] := by
    have h : 2 ^ d ≡ 1 [MOD p] := hpow.trans (Nat.mod_eq_of_lt hp).symm
    calc
      2 ^ k = 2 ^ (d * (k / d) + k % d) := by rw [Nat.div_add_mod]
      _ = (2 ^ d) ^ (k / d) * 2 ^ (k % d) := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (k / d) * 2 ^ (k % d) [MOD p] := (h.pow _).mul_right _
      _ = 2 ^ (k % d) := by simp
  have red (k : ℕ) : m * 2 ^ k % p = m * 2 ^ (k % d) % p := (cyc k).mul_left m
  by_cases h : ∃ j : ℕ, j < d ∧ m * 2 ^ j % p = 1
  · obtain ⟨j, hj, hit⟩ := h
    refine ⟨j, hj.le, fun k => ?_⟩
    rw [red]
    refine ⟨fun hk => ?_, fun eq => by rw [eq, hit]⟩
    let u := k % d
    let v := u + d - j
    have huv : j + v = u + d := by unfold v; omega
    have hc : m * 2 ^ j ≡ 1 [MOD p] := hit.trans (Nat.mod_eq_of_lt hp).symm
    have hq : m * 2 ^ u ≡ 1 [MOD p] := hk.trans (Nat.mod_eq_of_lt hp).symm
    have hv : 2 ^ (v % d) ≡ 1 [MOD p] := by
      calc
        2 ^ (v % d) ≡ 2 ^ v [MOD p] := (cyc v).symm
        _ = 1 * 2 ^ v := (one_mul _).symm
        _ ≡ m * 2 ^ j * 2 ^ v [MOD p] := hc.symm.mul_right _
        _ = m * 2 ^ u * 2 ^ d := by rw [mul_assoc, ← pow_add, huv, pow_add, mul_assoc]
        _ ≡ 1 * 1 [MOD p] := hq.mul (hpow.trans (Nat.mod_eq_of_lt hp).symm : 2 ^ d ≡ 1 [MOD p])
        _ = 1 := by simp
    have hz : v % d = 0 := ht ⟨_, Nat.mod_lt v hd⟩
      ((show 2 ^ (v % d) % p = 1 % p from hv).trans (Nat.mod_eq_of_lt hp))
    have hu : u < d := Nat.mod_lt _ hd
    have hvd : d ∣ v := Nat.dvd_of_mod_eq_zero hz
    have vpos : 0 < v := by unfold v; omega
    have hle := Nat.le_of_dvd vpos hvd
    have hm : v - d = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_sub hvd (dvd_refl d))
      omega
    change u = j
    omega
  · refine ⟨d, le_rfl, fun k => ?_⟩
    rw [red]
    exact iff_of_false (fun hk => h ⟨_, Nat.mod_lt k hd, hk⟩) (Nat.mod_lt k hd).ne

/-- Each selected class hits at most one of the 3 lifts. -/
lemma rows_unique (r73 r19 r37 r109 : ℕ) (x y : ℕ)
    (hx : ∀ i : ℕ, i < 3 →
      (x + 24 * i) % 9 = r73 ∨
      (x + 24 * i) % 18 = r19 ∨
      (x + 24 * i) % 36 = r37 ∨
      (x + 24 * i) % 36 = r109)
    (hy : ∀ i : ℕ, i < 3 →
      (y + 24 * i) % 9 = r73 ∨
      (y + 24 * i) % 18 = r19 ∨
      (y + 24 * i) % 36 = r37 ∨
      (y + 24 * i) % 36 = r109) : x % 6 = y % 6 := by
  let hits (z d r : ℕ) := ((range 3).filter fun i => (z + 24 * i) % d = r).card
  have many (z : ℕ) (hz : ∀ i : ℕ, i < 3 →
      (z + 24 * i) % 9 = r73 ∨
      (z + 24 * i) % 18 = r19 ∨
      (z + 24 * i) % 36 = r37 ∨
      (z + 24 * i) % 36 = r109) :
      3 ≤ hits z 9 r73 + hits z 18 r19 + hits z 36 r37 + hits z 36 r109 := by
    have h : (∑ _i ∈ range 3, (1 : ℕ)) ≤
        ∑ i ∈ range 3, ((if (z + 24 * i) % 9 = r73 then 1 else 0) +
      (if (z + 24 * i) % 18 = r19 then 1 else 0) +
      (if (z + 24 * i) % 36 = r37 then 1 else 0) +
      (if (z + 24 * i) % 36 = r109 then 1 else 0)) := by
      apply sum_le_sum
      intro i hi
      rcases hz i (mem_range.mp hi) with h | h | h | h <;>
        rw [if_pos h] <;> omega
    simpa only [sum_const, card_range, smul_eq_mul, mul_one, sum_add_distrib, sum_boole,
      Nat.cast_id, hits] using h
  have hx' := many x hx
  have hy' := many y hy
  have at73 (z : ℕ) : hits z 9 r73 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux73 := at73 x
  have uy73 := at73 y
  have at19 (z : ℕ) : hits z 18 r19 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux19 := at19 x
  have uy19 := at19 y
  have at37 (z : ℕ) : hits z 36 r37 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux37 := at37 x
  have uy37 := at37 y
  have at109 (z : ℕ) : hits z 36 r109 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux109 := at109 x
  have uy109 := at109 y
  have disjoint_hits (d r u : ℕ) (hd : u ∣ d) (hc : u ∣ 24)
      (h : x % u ≠ y % u) : hits x d r = 0 ∨ hits y d r = 0 := by
    by_contra! hne
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.1)
    obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.2)
    have hxv := (mem_filter.mp ha).2
    have hyv := (mem_filter.mp hb).2
    have eq := congrArg (fun w => w % u) (hxv.trans hyv.symm)
    simp only [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hc _),
      add_zero, Nat.mod_mod] at eq
    exact h eq
  have eq2 : x % 2 = y % 2 := by
    by_contra h
    have w19 := disjoint_hits 18 r19 2 (by decide) (by decide) h
    have w37 := disjoint_hits 36 r37 2 (by decide) (by decide) h
    have w109 := disjoint_hits 36 r109 2 (by decide) (by decide) h
    omega
  have eq3 : x % 3 = y % 3 := by
    by_contra h
    have w73 := disjoint_hits 9 r73 3 (by decide) (by decide) h
    have w19 := disjoint_hits 18 r19 3 (by decide) (by decide) h
    have w37 := disjoint_hits 36 r37 3 (by decide) (by decide) h
    have w109 := disjoint_hits 36 r109 3 (by decide) (by decide) h
    omega
  omega

/-- Each selected class hits at most one of the 5 lifts. -/
lemma cols_unique (r31 r11 r151 r331 r41 r61 : ℕ) (x y : ℕ)
    (hx : ∀ i : ℕ, i < 5 →
      (x + 24 * i) % 5 = r31 ∨
      (x + 24 * i) % 10 = r11 ∨
      (x + 24 * i) % 15 = r151 ∨
      (x + 24 * i) % 30 = r331 ∨
      (x + 24 * i) % 20 = r41 ∨
      (x + 24 * i) % 60 = r61)
    (hy : ∀ i : ℕ, i < 5 →
      (y + 24 * i) % 5 = r31 ∨
      (y + 24 * i) % 10 = r11 ∨
      (y + 24 * i) % 15 = r151 ∨
      (y + 24 * i) % 30 = r331 ∨
      (y + 24 * i) % 20 = r41 ∨
      (y + 24 * i) % 60 = r61) : x % 6 = y % 6 := by
  let hits (z d r : ℕ) := ((range 5).filter fun i => (z + 24 * i) % d = r).card
  have many (z : ℕ) (hz : ∀ i : ℕ, i < 5 →
      (z + 24 * i) % 5 = r31 ∨
      (z + 24 * i) % 10 = r11 ∨
      (z + 24 * i) % 15 = r151 ∨
      (z + 24 * i) % 30 = r331 ∨
      (z + 24 * i) % 20 = r41 ∨
      (z + 24 * i) % 60 = r61) :
      5 ≤ hits z 5 r31 + hits z 10 r11 + hits z 15 r151 + hits z 30 r331 + hits z 20 r41 + hits z 60 r61 := by
    have h : (∑ _i ∈ range 5, (1 : ℕ)) ≤
        ∑ i ∈ range 5, ((if (z + 24 * i) % 5 = r31 then 1 else 0) +
      (if (z + 24 * i) % 10 = r11 then 1 else 0) +
      (if (z + 24 * i) % 15 = r151 then 1 else 0) +
      (if (z + 24 * i) % 30 = r331 then 1 else 0) +
      (if (z + 24 * i) % 20 = r41 then 1 else 0) +
      (if (z + 24 * i) % 60 = r61 then 1 else 0)) := by
      apply sum_le_sum
      intro i hi
      rcases hz i (mem_range.mp hi) with h | h | h | h | h | h <;>
        rw [if_pos h] <;> omega
    simpa only [sum_const, card_range, smul_eq_mul, mul_one, sum_add_distrib, sum_boole,
      Nat.cast_id, hits] using h
  have hx' := many x hx
  have hy' := many y hy
  have at31 (z : ℕ) : hits z 5 r31 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux31 := at31 x
  have uy31 := at31 y
  have at11 (z : ℕ) : hits z 10 r11 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux11 := at11 x
  have uy11 := at11 y
  have at151 (z : ℕ) : hits z 15 r151 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux151 := at151 x
  have uy151 := at151 y
  have at331 (z : ℕ) : hits z 30 r331 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux331 := at331 x
  have uy331 := at331 y
  have at41 (z : ℕ) : hits z 20 r41 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux41 := at41 x
  have uy41 := at41 y
  have at61 (z : ℕ) : hits z 60 r61 ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_range] at ha hb
    omega
  have ux61 := at61 x
  have uy61 := at61 y
  have disjoint_hits (d r u : ℕ) (hd : u ∣ d) (hc : u ∣ 24)
      (h : x % u ≠ y % u) : hits x d r = 0 ∨ hits y d r = 0 := by
    by_contra! hne
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.1)
    obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hne.2)
    have hxv := (mem_filter.mp ha).2
    have hyv := (mem_filter.mp hb).2
    have eq := congrArg (fun w => w % u) (hxv.trans hyv.symm)
    simp only [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hc _),
      add_zero, Nat.mod_mod] at eq
    exact h eq
  have eq2 : x % 2 = y % 2 := by
    by_contra h
    have w11 := disjoint_hits 10 r11 2 (by decide) (by decide) h
    have w331 := disjoint_hits 30 r331 2 (by decide) (by decide) h
    have w41 := disjoint_hits 20 r41 2 (by decide) (by decide) h
    have w61 := disjoint_hits 60 r61 2 (by decide) (by decide) h
    omega
  have eq3 : x % 3 = y % 3 := by
    by_contra h
    have w151 := disjoint_hits 15 r151 3 (by decide) (by decide) h
    have w331 := disjoint_hits 30 r331 3 (by decide) (by decide) h
    have w61 := disjoint_hits 60 r61 3 (by decide) (by decide) h
    omega
  omega

/-- An uncovered position of the first group must be completed by a
full row family or a full column family. Each family has a unique class. -/
lemma locate (r7 r5 r17 r13 r241 r73 r19 r37 r109 r31 r11 r151 r331 r41 r61 : ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ((k) % 3 = r7 ∨ (k) % 4 = r5 ∨ (k) % 8 = r17 ∨ (k) % 12 = r13 ∨ (k) % 24 = r241) ∨
      ((k) % 9 = r73 ∨ (k) % 18 = r19 ∨ (k) % 36 = r37 ∨ (k) % 36 = r109) ∨
      ((k) % 5 = r31 ∨ (k) % 10 = r11 ∨ (k) % 15 = r151 ∨ (k) % 30 = r331 ∨ (k) % 20 = r41 ∨ (k) % 60 = r61)) :
    ∃ u v : ℕ, u < 6 ∧ v < 6 ∧
      ∀ x : ℕ, ¬ ((x) % 3 = r7 ∨ (x) % 4 = r5 ∨ (x) % 8 = r17 ∨ (x) % 12 = r13 ∨ (x) % 24 = r241) →
        (x % 6 = u ∧ ∀ i : ℕ, i < 3 → (x + 24 * i) % 9 = r73 ∨ (x + 24 * i) % 18 = r19 ∨ (x + 24 * i) % 36 = r37 ∨ (x + 24 * i) % 36 = r109) ∨
        (x % 6 = v ∧ ∀ i : ℕ, i < 5 → (x + 24 * i) % 5 = r31 ∨ (x + 24 * i) % 10 = r11 ∨ (x + 24 * i) % 15 = r151 ∨ (x + 24 * i) % 30 = r331 ∨ (x + 24 * i) % 20 = r41 ∨ (x + 24 * i) % 60 = r61) := by
  let R (x : ℕ) := ∀ i : ℕ, i < 3 → (x + 24 * i) % 9 = r73 ∨ (x + 24 * i) % 18 = r19 ∨ (x + 24 * i) % 36 = r37 ∨ (x + 24 * i) % 36 = r109
  let S (x : ℕ) := ∀ i : ℕ, i < 5 → (x + 24 * i) % 5 = r31 ∨ (x + 24 * i) % 10 = r11 ∨ (x + 24 * i) % 15 = r151 ∨ (x + 24 * i) % 30 = r331 ∨ (x + 24 * i) % 20 = r41 ∨ (x + 24 * i) % 60 = r61
  have pick (P : ℕ → Prop) (hu : ∀ x y, P x → P y → x % 6 = y % 6) :
      ∃ u < 6, ∀ x, P x → x % 6 = u := by
    by_cases hn : ∃ x, P x
    · obtain ⟨x, hx⟩ := hn
      exact ⟨_, Nat.mod_lt x (by decide : 0 < 6), fun y hy => hu y x hy hx⟩
    · exact ⟨0, by decide, fun x hx => (hn ⟨x, hx⟩).elim⟩
  obtain ⟨u, hu, hr⟩ := pick R (rows_unique r73 r19 r37 r109)
  obtain ⟨v, hv, hs⟩ := pick S (cols_unique r31 r11 r151 r331 r41 r61)
  refine ⟨u, v, hu, hv, fun x hx => ?_⟩
  by_cases hR : R x
  · exact Or.inl ⟨hr x hR, hR⟩
  by_cases hS : S x
  · exact Or.inr ⟨hs x hS, hS⟩
  unfold R at hR
  unfold S at hS
  simp only [not_forall] at hR hS
  obtain ⟨i, _, hi⟩ := hR
  obtain ⟨j, _, hj⟩ := hS
  let k := x + 24 * (10 * i + 6 * j + 15)
  have ka : k ≡ x [MOD 24] := by
    rw [show k = 24 * (10 * i + 6 * j + 15) + x by unfold k; ring]
    exact Nat.ModEq.modulus_mul_add
  have kb : k ≡ x + 24 * i [MOD 36] := by
    rw [show k = 36 * (6 * i + 4 * j + 10) + (x + 24 * i) by unfold k; ring]
    exact Nat.ModEq.modulus_mul_add
  have kc : k ≡ x + 24 * j [MOD 60] := by
    rw [show k = 60 * (4 * i + 2 * j + 6) + (x + 24 * j) by unfold k; ring]
    exact Nat.ModEq.modulus_mul_add
  rcases h k (by unfold k; omega) with hA | hB | hC
  · exfalso
    apply hx
    rwa [show k % 3 = x % 3 from ka.of_dvd (by decide : 3 ∣ 24),
      show k % 4 = x % 4 from ka.of_dvd (by decide : 4 ∣ 24),
      show k % 8 = x % 8 from ka.of_dvd (by decide : 8 ∣ 24),
      show k % 12 = x % 12 from ka.of_dvd (by decide : 12 ∣ 24),
      show k % 24 = x % 24 from ka.of_dvd (by decide : 24 ∣ 24)] at hA
  · exfalso
    apply hi
    rwa [show k % 9 = (x + 24 * i) % 9 from kb.of_dvd (by decide : 9 ∣ 36),
      show k % 18 = (x + 24 * i) % 18 from kb.of_dvd (by decide : 18 ∣ 36),
      show k % 36 = (x + 24 * i) % 36 from kb.of_dvd (by decide : 36 ∣ 36)] at hB
  · exfalso
    apply hj
    rwa [show k % 5 = (x + 24 * j) % 5 from kc.of_dvd (by decide : 5 ∣ 60),
      show k % 10 = (x + 24 * j) % 10 from kc.of_dvd (by decide : 10 ∣ 60),
      show k % 15 = (x + 24 * j) % 15 from kc.of_dvd (by decide : 15 ∣ 60),
      show k % 30 = (x + 24 * j) % 30 from kc.of_dvd (by decide : 30 ∣ 60),
      show k % 20 = (x + 24 * j) % 20 from kc.of_dvd (by decide : 20 ∣ 60),
      show k % 60 = (x + 24 * j) % 60 from kc.of_dvd (by decide : 60 ∣ 60)] at hC

/-- An active column simultaneously supplies a bit mask and one summand
in a congruence modulo twelve times the product of all fifteen primes. -/
lemma column (m p d w n t r s a : ℕ)
    (hd : 0 < d) (hp : 1 < p) (hpow : 2 ^ d % p = 1)
    (hw : 5333794774085483583297420 ∣ w * p)
    (ht : 0 < t)
    (he : ∀ i j : ℕ, (r + s*i) % d = (r + s*j) % d ↔ i % t = j % t)
    (bits : ∀ j : Fin t, ∀ i : Fin n,
      (((2 ^ n - 1) / (2 ^ t - 1) * 2 ^ j.val : ℕ).testBit i.val = true ↔ i.val % t = j.val))
    (ha : ∀ k : ℕ, m * 2 ^ k % p = 1 ↔ k % d = a) :
    let opts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) :=
      fun (n t r s d w : ℕ) => (0, 0) ::
      (List.range t).map (fun j =>
        ((2 ^ n - 1) / (2 ^ t - 1) * 2 ^ j,
          w * 2 ^ (d - (r + s*j) % d) % 5333794774085483583297420))
    ∃ z ∈ opts n t r s d w,
      (∀ i < n, z.1.testBit i = true ↔ (r + s*i) % d = a) ∧
      (z.1 ≠ 0 → w * m ≡ z.2 [MOD 5333794774085483583297420]) := by
  dsimp only
  by_cases active : ∃ j : ℕ, (r + s*j) % d = a
  · obtain ⟨l, hl⟩ := active
    let j := l % t
    have hj : j < t := Nat.mod_lt _ ht
    have hj' : (r + s*j) % d = a :=
      ((he j l).mpr (Nat.mod_eq_of_lt hj)).trans hl
    let k := r + s*j
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ?_, ?_⟩
    · intro i hi
      exact (bits ⟨j, hj⟩ ⟨i, hi⟩).trans ((he i l).symm.trans (by rw [hl]))
    · intro _
      have h2 : 2 ^ d ≡ 1 [MOD p] := hpow.trans (Nat.mod_eq_of_lt hp).symm
      have hm : m * 2 ^ k ≡ 1 [MOD p] := ((ha k).mpr hj').trans (Nat.mod_eq_of_lt hp).symm
      have hk : k + (d - k % d) = d * (k / d + 1) := by
        have hdiv := Nat.div_add_mod k d
        have := Nat.mod_lt k hd
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hx : m ≡ 2 ^ (d - k % d) [MOD p] := by
        calc
          m = m * 1 ^ (k / d + 1) := by simp
          _ ≡ m * (2 ^ d) ^ (k / d + 1) [MOD p] := (h2.symm.pow _).mul_left m
          _ = m * 2 ^ k * 2 ^ (d - k % d) := by rw [← pow_mul, ← hk, pow_add, mul_assoc]
          _ ≡ 1 * 2 ^ (d - k % d) [MOD p] := hm.mul_right _
          _ = _ := one_mul _
      exact ((hx.mul_left' w).of_dvd hw).trans (Nat.mod_mod _ _).symm
  · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
    · intro i _
      exact iff_of_false (by simp) (fun h => active ⟨i, h⟩)
    · exact fun h => (h rfl).elim

/-- The low six bits of the union of four shifts record which residue
classes have a hole. Removing two low bits suffices exactly when there
are at most two such classes. -/
lemma projection (D u v : ℕ) (hu : u < 6) (hv : v < 6)
    (h : ∀ k : ℕ, k < 24 → D.testBit k = true → k % 6 = u ∨ k % 6 = v) :
    let P := (D ||| (D >>> 6) ||| (D >>> 12) ||| (D >>> 18)) % 64
    let Q := P &&& (P - 1)
    Q &&& (Q - 1) = 0 := by
  intro P Q
  have small : ∀ p : Fin 64, ∀ a b : Fin 6,
      (∀ i : Fin 6, p.val.testBit i.val = true → i.val = a.val ∨ i.val = b.val) →
      let q := p.val &&& (p.val - 1)
      q &&& (q - 1) = 0 := by decide +kernel
  refine small ⟨P, Nat.mod_lt _ (by decide : 0 < 64)⟩ ⟨u, hu⟩ ⟨v, hv⟩ ?_
  rintro ⟨i, hi⟩
  change P.testBit i = true → i = u ∨ i = v
  dsimp only [P]
  rw [show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
  simp only [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Bool.or_eq_true]
  rintro (((e | e) | e) | e)
  · simpa only [Nat.mod_eq_of_lt hi] using h i (by omega) e
  · have := h (6+i) (by omega) e
    omega
  · have := h (12+i) (by omega) e
    omega
  · have := h (18+i) (by omega) e
    omega

/-- The last two columns can fill at most two positions. The first four
each strike the same place in both halves, so they must strike four
different places and the fifth column must add a new one. -/
lemma last_two (a b c d e f : ℕ)
    (ha : a ∈ ([0,33,66,132,264,528] : List ℕ))
    (hb : b ∈ ([0,33,66,132,264,528] : List ℕ))
    (hc : c ∈ ([0,33,66,132,264,528] : List ℕ))
    (hd : d ∈ ([0,33,66,132,264,528] : List ℕ))
    (he : e ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ))
    (hf : f ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ))
    (hall : (a ||| b ||| c ||| d ||| e ||| f) % 1024 = 1023) :
    let top := a ||| b ||| c ||| d
    (top % 32) ∈ ([15,23,27,29,30] : List ℕ) ∧ (top ||| e) ≠ top := by
  intro top
  have tab : ∀ a ∈ ([0,33,66,132,264,528] : List ℕ),
      ∀ b ∈ ([0,33,66,132,264,528] : List ℕ),
      ∀ c ∈ ([0,33,66,132,264,528] : List ℕ),
      ∀ d ∈ ([0,33,66,132,264,528] : List ℕ),
      let t := a ||| b ||| c ||| d
      t = 33 * (t % 32) ∧ t % 32 < 31 := by decide +kernel
  have final : ∀ i : Fin 31, ∀ e ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ),
      ∀ f ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ),
      let t := 33 * i.val
      (t ||| e ||| f) % 1024 = 1023 →
      t % 32 ∈ ([15,23,27,29,30] : List ℕ) ∧ (t ||| e) ≠ t := by decide +kernel
  obtain ⟨ht, hbnd⟩ := tab a ha b hb c hc d hd
  have h := final ⟨top % 32, hbnd⟩ e he f hf
  change (33 * (top % 32) ||| e ||| f) % 1024 = 1023 →
    (33 * (top % 32)) % 32 ∈ ([15,23,27,29,30] : List ℕ) ∧
    (33 * (top % 32) ||| e) ≠ 33 * (top % 32) at h
  change top = 33 * (top % 32) at ht
  rw [← ht] at h
  exact h hall

/-- A block whose translated endpoints remain in a single period is
checked at its endpoints. Blocks straddling the wrap are checked pointwise. -/
lemma block_bound (s c : ℕ) (L : List (ℕ × ℕ × List ℕ))
    (hc : L.any (fun t => decide (t.1 ≤ c ∧ c ≤ t.2.1) && t.2.2.contains c) = true)
    (h : (L.all fun t =>
      let v := (s + t.1) % 5333794774085483583297420
      decide (104173338506128098489 ≤ v ∧ v + (t.2.1 - t.1) < 5333794774085483583297420) ||
        t.2.2.all (fun z => decide (104173338506128098489 ≤ (s + z) % 5333794774085483583297420))) = true) :
    104173338506128098489 ≤ (s + c) % 5333794774085483583297420 := by
  obtain ⟨⟨l,u,xs⟩, ht, hx⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
  have hv := List.all_eq_true.mp h _ ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with h | h
  · rw [show s + c = (s + l) + (c - l) by omega,
        ← Nat.mod_add_mod, Nat.mod_eq_of_lt (show
          (s+l) % 5333794774085483583297420 + (c-l) < 5333794774085483583297420 by omega)]
    omega
  · exact of_decide_eq_true (List.all_eq_true.mp h _ hx.2)

/-- In fact the surviving holes are exactly two *whole* classes. -/
lemma whole_classes (D u v : ℕ) (hu : u < 6) (hv : v < 6)
    (hD : D ∈ ([1331525, 4527185, 2663050, 9054370, 5326100, 10652200] : List ℕ))
    (h : ∀ k : ℕ, k < 24 → D.testBit k = true → k % 6 = u ∨ k % 6 = v) :
    u ≠ v ∧ D = 266305 * (2 ^ u + 2 ^ v) ∧
      ∀ k : ℕ, k < 24 → (k % 6 = u ∨ k % 6 = v) → D.testBit k = true := by
  have hs : ∀ d ∈ ([1331525, 4527185, 2663050, 9054370, 5326100, 10652200] : List ℕ), ∀ a b : Fin 6,
      (∀ i : Fin 24, d.testBit i.val = true → i.val % 6 = a.val ∨ i.val % 6 = b.val) →
        a.val ≠ b.val ∧ d = 266305 * (2 ^ a.val + 2 ^ b.val) ∧
          ∀ i : Fin 24, (i.val % 6 = a.val ∨ i.val % 6 = b.val) → d.testBit i.val = true := by
    decide +kernel
  obtain ⟨huv, he, hback⟩ := hs D hD ⟨u, hu⟩ ⟨v, hv⟩ (fun i => h _ i.isLt)
  exact ⟨huv, he, fun k hk => hback ⟨k, hk⟩⟩

lemma all_bits (b n : ℕ) (h : ∀ i < n, b.testBit i = true) :
    b % 2 ^ n = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · simp [h i hi]
  · simp [hi]

-- Check all admissible masks and the combined residue bound by kernel
-- reduction. The three tables list contributions for the short, middle
-- and long periods. Entries in the last table are sorted into blocks of
-- fifteen, with inclusive endpoints for the interval check above.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma table_certificate :
    ∃ ca cb : ℕ → List ℕ, ∃ cc : ℕ → List (ℕ × ℕ × List ℕ),
    let opts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) :=
      fun (n t r s d w : ℕ) => (0, 0) ::
      (List.range t).map (fun j =>
        ((2 ^ n - 1) / (2 ^ t - 1) * 2 ^ j,
          w * 2 ^ (d - (r + s*j) % d) % 5333794774085483583297420))
    (((opts 24 3 0 1 3 1523941364024423880942120).all fun z7 =>
      (opts 24 4 0 1 4 4267035819268386866637936).all fun z5 =>
      (opts 24 8 0 1 8 941257901309202985287780).all fun z17 =>
      (opts 24 12 0 1 12 410291905698883352561340).all fun z13 =>
      (opts 24 24 0 1 24 3386185064045970905578860).all fun z241 =>
      let D := ((z7.1 ||| z5.1 ||| z17.1 ||| z13.1 ||| z241.1) ^^^ 16777215) % 16777216
      let P := (D ||| (D >>> 6) ||| (D >>> 12) ||| (D >>> 18)) % 64
      let Q := P &&& (P - 1)
      if Q &&& (Q - 1) = 0 then
        decide (z7.1 ≠ 0 ∧ z5.1 ≠ 0 ∧ z17.1 ≠ 0 ∧ z13.1 ≠ 0 ∧ z241.1 ≠ 0 ∧
          D ∈ ([1331525, 4527185, 2663050, 9054370, 5326100, 10652200] : List ℕ) ∧
          (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) % 5333794774085483583297420 ∈ ca D)
      else true) = true) ∧
    (∀ j : Fin 6,
    ((opts 6 3 j.val 6 9 2484233182450773175782360).all fun z73 =>
      (opts 6 3 j.val 6 18 842178122224023723678540).all fun z19 =>
      (opts 6 6 j.val 6 36 288313231031647761259320).all fun z37 =>
      (opts 6 6 j.val 6 36 5284860877075525018313040).all fun z109 =>
      if (z73.1 ||| z19.1 ||| z37.1 ||| z109.1) % 64 = 63 then
        decide (z73.1 ≠ 0 ∧ z19.1 ≠ 0 ∧ z37.1 ≠ 0 ∧ z109.1 ≠ 0 ∧
          (z73.2 + z19.2 + z37.2 + z109.2) % 5333794774085483583297420 ∈ cb j.val)
      else true) = true) ∧
    (∀ j : Fin 6,
    ((opts 10 5 j.val 6 5 172057895938241405912820).all fun z31 =>
      (opts 10 5 j.val 6 10 4364013906069941113606980).all fun z11 =>
      (opts 10 5 j.val 6 15 1624864633165114204183320).all fun z151 =>
      (opts 10 5 j.val 6 30 4431400492064978807875500).all fun z331 =>
      let top := z31.1 ||| z11.1 ||| z151.1 ||| z331.1
      if (top % 32) ∈ ([15, 23, 27, 29, 30] : List ℕ) then
      (opts 10 10 j.val 6 20 4423146885826986386149080).all fun z41 =>
      if (top ||| z41.1) ≠ top then
      (opts 10 10 j.val 6 60 2448299240563828530038160).all fun z61 =>
      if (z31.1 ||| z11.1 ||| z151.1 ||| z331.1 ||| z41.1 ||| z61.1) % 1024 = 1023 then
        let v := (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2) % 5333794774085483583297420
        decide (z31.1 ≠ 0 ∧ z11.1 ≠ 0 ∧ z151.1 ≠ 0 ∧ z331.1 ≠ 0 ∧ z41.1 ≠ 0 ∧ z61.1 ≠ 0) &&
          (cc j.val).any (fun t => decide (t.1 ≤ v ∧ v ≤ t.2.1) && t.2.2.contains v)
      else true
      else true
      else true) = true) ∧
    (∀ i j : Fin 6,
    ((ca (266305 * (2 ^ i.val + 2 ^ j.val))).all fun a =>
      (cb i.val).all fun b =>
      (cc j.val).all fun t =>
        let s := 4000346080564112687473065 + a + b
        let v := (s + t.1) % 5333794774085483583297420
        decide (104173338506128098489 ≤ v ∧ v + (t.2.1 - t.1) < 5333794774085483583297420) ||
          t.2.2.all (fun c => decide (104173338506128098489 ≤ (s + c) % 5333794774085483583297420))) = true) := by
  let ca : ℕ → List ℕ := (fun j : ℕ =>
    if j = 1331525 then
      [21342217822155381476028, 57093794667286296014568, 167573177231847710353272, 1365901940617944414465792,
       2077007814180705193051968, 3654002858706322944932352, 4503007671528874393881468, 4917425529513526356187872]
    else if j = 4527185 then
      [85368871288621525904112, 129812988386294074565748, 228375178669145184058272, 670292708927390841413088,
       2010646363859046825633612, 2974236482637337188910452, 3668317795797654674859228, 3948421886654324613134568]
    else if j = 2663050 then
      [28546897333643148007284, 83786588615923855176636, 682950970308972207232896, 1038503907090352596525984,
       1827001429353161472466176, 2458712764756763178093936, 2677568495953819482386724, 4918401222807178988589444]
    else if j = 9054370 then
      [42684435644310762952056, 114187589334572592029136, 335146354463695420706544, 1974210943327162306567284,
       2731803881235888828931584, 3672220568972265204465516, 4154015628361410386103936, 4501056284941569129078324]
    else if j = 5326100 then
      [341475485154486103616448, 519251953545176298262992, 913500714676580736233088, 1229356382378381589046968,
       2681170835709563365652352, 2708790681350703719237028, 4005681635019651532842072, 5126097998446331285943432]
    else if j = 10652200 then
      [170737742577243051808224, 259625976772588149131496, 456750357338290368116544, 614678191189190794523484,
       1340585417854781682826176, 2002840817509825766421036, 2563048999223165642971716, 4021292727718093651267224]
    else [])
  let cb : ℕ → List ℕ := (fun j : ℕ =>
    if j = 0 then
      [831965880423196423244340, 1329240077064937516058580, 2569997896622146802071260, 2957075234212719878398140,
       3134295293654191438071300, 3244492152705359454558660, 4096686090790810812575280, 4466022161252887833638040,
       4771180346874023465062680, 4963296357894628926452280, 5064443320873747278287820, 5241663380315218837960980]
    else if j = 1 then
      [2048343045395405406287640, 2233011080626443916819020, 2385590173437011732531340, 2481648178947314463226140,
       3082880327254340003270880, 3331517425575210549678000, 3951896335353815192684340, 4145435004149101730847780,
       4234045033869837510684360, 4289143463395421518928040, 5199119047479615430792620, 5287729077200351210629200]
    else if j = 2 then
      [1024171522697702703143820, 1541440163627170001635440, 1665758712787605274839000, 2117022516934918755342180,
       2144571731697710759464020, 2643864538600175605314600, 3783402927355963750058220, 3859692473761247657914380,
       3907721476516399023261780, 4642845554719649387990880, 4739614889117292657072600, 5266456910782549507045020]
    else if j = 3 then
      [770720081813585000817720, 832879356393802637419500, 1321932269300087802657300, 2321422777359824693995440,
       2369807444558646328536300, 3178983148391593143220620, 3725408645510201169319800, 3739183252891597171380720,
       4558598850720723666677820, 4596743623923365620605900, 4620758125300941303279600, 5300125842434016545171220]
    else if j = 4 then
      [385360040906792500408860, 1160711388679912346997720, 1862704322755100584659900, 1869591626445798585690360,
       2310379062650470651639800, 3083337065239643110358460, 3327863521692785692977360, 3851801109322064955916860,
       4256388961238538363259020, 4946196812403103624987620, 4965269199004424601951660, 5316960308259750064234320]
    else if j = 5 then
      [580355694339956173498860, 934795813222899292845180, 1155189531325235325819900, 1663931760846392846488680,
       2658480154129875032117160, 2859577407496138041853140, 3598249548420292083978660, 4208565919662563346827940,
       4592797941703774269607140, 4795091867662010973278220, 5139995793244293604142520, 5149531986544954092624540]
    else [])
  let cc : ℕ → List (ℕ × ℕ × List ℕ) := (fun j : ℕ =>
    if j = 0 then [
     (11956672267309027723920, 335036395328958559563600, [11956672267309027723920, 37956908396628849455100, 49451031149042493816300, 56842244770302345375840, 107150204711413478880720, 140994014847958396269600, 148791200464495015872900, 166622329502270515839420, 183906870359058956715060, 189080313482487148929480, 249403229537966561382780, 266646799905825345895980, 288395445680125482928320, 322958482963371638428500, 335036395328958559563600]),
     (358343455284469887878100, 587550159664128287952780, [358343455284469887878100, 388699488973990324919880, 408984438123001912959060, 430648470506678565430380, 444402700671259001757540, 448171613764847361878580, 470413231789938727672200, 478200122417115443092020, 493936657700575323283140, 509899059850166606425260, 514302776522849213455920, 530952513800543407421940, 535899295979486428156440, 564243099708616959638280, 587550159664128287952780]),
     (598540057177040586344100, 912609052949448161394360, [598540057177040586344100, 630771185897761311432120, 641147968956889070864460, 664036416355948191011820, 665117650134852340367760, 729803184490681370454840, 763201696983858232065420, 765227025107777774330880, 791448344112743452464420, 814103741527502546527680, 820900870546229217129840, 840755640197574602510100, 885527695408441600351200, 892528242000010271057220, 912609052949448161394360]),
     (917339053489639816651980, 1205019331132379834760780, [917339053489639816651980, 947191493223191016489780, 963706828422506545458900, 970000240732212442940460, 970376640128425307499540, 975038227052010801716400, 981229971680675341907100, 983008665024127685012160, 985611272344789961537940, 1012913096243313003385920, 1019983534618458063249960, 1064010871716371387450460, 1072721781872242437024180, 1102450154808806063169000, 1205019331132379834760780]),
     (1217477844652301459949540, 1491249688270581349956300, [1217477844652301459949540, 1245821648381431991431380, 1264441572887060836970520, 1273408926555513048428400, 1296715986511024376742900, 1298285383023605754359400, 1312683966729454974962580, 1349275460650172661502260, 1396152856826456519492520, 1433550514708210364891880, 1449443986326969294463620, 1461649216005364124160240, 1464969247466897280976140, 1480249851139018996518300, 1491249688270581349956300]),
     (1516067022939955665040680, 1948513051343905639074300, [1516067022939955665040680, 1523818327444979065068660, 1568006353918226827790640, 1598802041864138491008720, 1606599227480675110612020, 1633502713097134432458360, 1656330563158246098019260, 1744841527839775646042580, 1749970822033640069949540, 1752476272754057035392480, 1772798972533158195995460, 1915051997359711278497520, 1915491651616102504673820, 1923561379288637515332360, 1948513051343905639074300]),
     (1978192238721876575219640, 2348770185960086736469440, [1978192238721876575219640, 1999014289155488630041380, 2014009410522813243742020, 2027555482043838484914540, 2042353214251943775223860, 2082106779856277310012240, 2088559809923444706576000, 2089903965472813929615540, 2119258083500215886450040, 2146258983485815691640420, 2169808506870391567416600, 2248466142666221894477880, 2287647991876727150367060, 2294786298174229902227640, 2348770185960086736469440]),
     (2397012579802480874461500, 2800826337183671014059660, [2397012579802480874461500, 2397452234058872100637800, 2429242137384246365126400, 2448110355275539258526040, 2455924201271580157520220, 2499100432902106165668900, 2606446988189326380674940, 2626658938438530500712480, 2634466974373726429594020, 2642264159990263049197320, 2648541056446228708046100, 2699531134072795615188960, 2758534063415960963378700, 2770499117677062228524340, 2800826337183671014059660]),
     (2853864182842656993538620, 3245455220550523270606680, [2853864182842656993538620, 2871038664890083030199220, 2982901525423306362084300, 2990698711039842981687600, 3005494504100099493097980, 3032792478858338848573740, 3062520851794902474718560, 3083342902228514529540300, 3083520678428205066416820, 3091317864044741686020120, 3164865993538719604243200, 3178343821870922773996200, 3202072930592415594684060, 3237658034933986651003380, 3245455220550523270606680]),
     (3258248363268500411797260, 3624369098029142507226000, [3258248363268500411797260, 3335824765285426589502600, 3374663279716529278634520, 3408272891921276931917820, 3432362453278900263698940, 3437472964128660654533700, 3472659293482612577651580, 3509119118926545741533280, 3530358467044983562716000, 3541588197993446461682640, 3558872738850234902558280, 3564609045382378054506900, 3574615478105453346201000, 3587540289300215010049560, 3624369098029142507226000]),
     (3637903665299350104053760, 4004852259402864648143820, [3637903665299350104053760, 3689822176183853777956980, 3696906594642515452243500, 3730704016388371893577980, 3732869669519254607545020, 3748474774824723265238280, 3757268242726844066408460, 3777667744623131270598960, 3783859747145821514687880, 3912526904312459113087680, 3927023474233978398216300, 3935833964267970441402180, 3981142553671868527051200, 3984722647796349383280720, 4004852259402864648143820]),
     (4013066451525479914762560, 4155319476352032997264620, [4013066451525479914762560, 4015705590955114682551380, 4037045614719739042730400, 4061479313443994861115060, 4062551432965235633208240, 4078086989094523523904240, 4086560168758558664660760, 4090689305374274108491440, 4091158500821965797260400, 4098486490990810728094740, 4104769052981857316298060, 4108789736838583917065400, 4115598392881884989949960, 4126975672622902465782780, 4155319476352032997264620]),
     (4158989615908646232730380, 4584502556341416243362100, [4158989615908646232730380, 4188842055642197432568180, 4216688789471017217794800, 4222880534099681757985500, 4240812046603852424506620, 4280297267655871332075660, 4333895076948632114987340, 4344100717227812479247400, 4390339021101160763104560, 4407378915126238122156540, 4414753106865887794974420, 4525912820526769498914360, 4533502748189317646632980, 4580466476424077023653960, 4584502556341416243362100]),
     (4594105452985274144880780, 4905321302709095700857880, [4594105452985274144880780, 4648656750797712969978480, 4663055334503562190581660, 4667958587399334109531740, 4714922315634093486552720, 4721900413558025412596700, 4722232278372376003552680, 4756010087158703658372360, 4765468889863985481147060, 4769876933925843691240380, 4777674119542380310843680, 4819391487964663313170740, 4839824943530188096190160, 4889358900559504417715760, 4905321302709095700857880]),
     (4919695531258528155162300, 5175487113894991696759320, [4919695531258528155162300, 4942972222409402773633860, 4975418145946293531595200, 4991621384452646486027940, 4993962300035969680776720, 5008468581588310378301580, 5024932699985113153525560, 5047162268065138405930200, 5059458659214877285444440, 5069031647909846496264840, 5076828833526383115868140, 5093125332443617799491980, 5124936690524816015792760, 5161767228182299141674540, 5175487113894991696759320]),
     (5186870586971672546897040, 5330034314059829430425460, [5186870586971672546897040, 5201016945315162089560260, 5215415529021011310163440, 5219842801140882991298040, 5223169004415628080851400, 5230966190032164700454700, 5243759332750141841645280, 5247980673549921466581240, 5259634701985149906807660, 5262379257255770687184420, 5294217142258892761903080, 5317333875547520891872080, 5322237128443292810822160, 5328711552327715251969360, 5330034314059829430425460])] else
    if j = 1 then [
     (5978336133654513861960, 364901592245340685227420, [5978336133654513861960, 28421122385151172687920, 53575102355706739440360, 70497007423979198134800, 94540156741243574464740, 144197722840062741464160, 167518197664479279781800, 194349744486995162459940, 235206615894969363836100, 257151388261424606727960, 267949647989743214078220, 282121549854308479819140, 315385592948880655716060, 332558825067426170183880, 364901592245340685227420]),
     (382613512553888887165440, 716775257354105182445940, [382613512553888887165440, 407051870763751273263840, 410450435273114608564920, 442763847704220800175600, 456304526474724080697180, 487519113526005400858200, 491504332512063842506080, 506456548121656501692960, 509991767309229031624980, 551225077404403031584500, 632220786443530418485260, 636704463277756524214200, 649142691511802877179700, 698076428413228259746260, 716775257354105182445940]),
     (730824608002682062080120, 1147393149087114951113820, [730824608002682062080120, 758033511469977832520340, 784003176959113413895320, 799401020932069245504360, 816751356548567216229180, 876238136377028517696240, 957525998679855639248760, 961780689644318757666180, 989096119360938287609820, 1041053389928138655006120, 1044279904961722353288000, 1059629041750107943225020, 1084904253435195783708300, 1124233071333110947238940, 1147393149087114951113820]),
     (1174385092980043368234720, 1687331639858264639317260, [1174385092980043368234720, 1198726117029436050318900, 1214621068692123182563200, 1224055177637769629263020, 1313329469219265250356240, 1321132079995131524598660, 1349765567036397807594480, 1495349355519921490843800, 1531260425897451237359280, 1545658932022370843010060, 1582432996769359802121600, 1589171910935461386998100, 1622727610275261635303340, 1667912382642713294751300, 1687331639858264639317260]),
     (1754559559463272870766640, 2006533225762739957381280, [1754559559463272870766640, 1765179233522491781358000, 1770794098996723230841320, 1779436369425117451279140, 1787307739052726673100500, 1793770144650107505024780, 1812184549014571253613000, 1818951832649675052026880, 1874237387412361632619140, 1888833872311565635299480, 1891929873572910757343940, 1956263452156229556543840, 1990571276835934263525600, 1992361323898174691640360, 2006533225762739957381280]),
     (2018522807359869521365200, 2357461157817046743276360, [2018522807359869521365200, 2031275716482617816604120, 2039043494547261761952120, 2043280084379279332330380, 2045344652687137054245720, 2045579250410982898630200, 2054394868419291958532700, 2057799196440942494974980, 2108344394735508608897400, 2172050358613906239623700, 2195169510550580381552280, 2262956410263384749457180, 2290233238212038511826980, 2324328375398856484989240, 2357461157817046743276360]),
     (2361116139186188001776340, 2593435293485836273448520, [2361116139186188001776340, 2378005043579351829186180, 2388837059771190155421840, 2419912471765094048095080, 2444679450279752208857880, 2452660651354547850428940, 2487709072973146765797600, 2496981150017984840388360, 2512466349992556576762780, 2523581134032569202965100, 2529729329607438642722220, 2534515823954923248132420, 2562468345262408007896380, 2587743556947495848379660, 2593435293485836273448520]),
     (2607707764510505655081720, 2791599001811725072340100, [2607707764510505655081720, 2609921400570441495649020, 2611584502207814040425700, 2621879666375070920822640, 2623990336774960733290620, 2647108571129446380951540, 2658666937773760445936040, 2661118564221646405411080, 2664355776163857625984680, 2685875841241056216376260, 2691622902617263038556860, 2741292987274989299585160, 2750208551793877049568420, 2758850822222271270006240, 2791599001811725072340100]),
     (2800220786995654464596700, 2998915595220715887154620, [2800220786995654464596700, 2828376628524427610862960, 2846069114684976735587760, 2871389606104242748128240, 2882221622296081074363900, 2889098737378371292527480, 2890983193925165472588000, 2905997448251299513194720, 2913865715893029453290280, 2921846916967825094861340, 2932373643943013495359680, 2960672466874805935625100, 2966167415631262084820760, 2987471371521186327080940, 2998915595220715887154620]),
     (3048498235534670907681420, 3275636309368892521623480, [3048498235534670907681420, 3062621559099113517880920, 3087275207141529092903760, 3113161508042746927177320, 3125566913787561699974700, 3140493133654337299893600, 3148750801253995064378160, 3151897507408848013118940, 3152085707106954445398480, 3157512372883079462602260, 3159703023215136772417680, 3198902822900927485373940, 3203258277978863010160800, 3269407052608931709029100, 3275636309368892521623480]),
     (3289808211233457787364400, 3624643212850793043985620, [3289808211233457787364400, 3315255380298253980020160, 3323239370407469279130000, 3341535117367828122399840, 3391619380206226438880520, 3399382010776190432136780, 3407022312612251289907860, 3412522231178032466626860, 3428806550765231324183040, 3470197000783079346954720, 3495062668621864840658340, 3539318150962629614670000, 3541882798059561826623480, 3553296873309320889646440, 3624643212850793043985620]),
     (3641153912714694611185860, 4046164418750722273338060, [3641153912714694611185860, 3666404531620486106669400, 3673902092304148413519720, 3680675128064661034105980, 3688073994168713679260640, 3711849369779148756456480, 3740026878785649637468920, 3810721382981105366832240, 3865403676943982228879460, 3894859487678531870408820, 3916447603493794874483160, 3970120881137404981986180, 3984130874229605006445720, 3991167915265856145671760, 4046164418750722273338060]),
     (4052146945881272905910880, 4385633869107072118915560, [4052146945881272905910880, 4067310555634577298678540, 4093829478464070288418020, 4102416719487783306748320, 4158348149754394972690860, 4169644639092791538197700, 4183293626471911215935580, 4208568838156999056418860, 4208657726256844324857120, 4267933852338949588990740, 4285726404509735117150400, 4296021568676991997547340, 4371033833003380257607620, 4383078613682191923498180, 4385633869107072118915560]),
     (4403227033784048080474500, 4730385223354193024540100, [4403227033784048080474500, 4449201909733930818902160, 4511808475134668680627200, 4515350684363999517770460, 4532249395236927738437700, 4533332221802369095421220, 4545531508406163824852940, 4630409124159730990756860, 4634814369176727012349800, 4669323516744174115720620, 4674750182520299132924400, 4697637043764739222206240, 4716140632538147155696080, 4719281913533670449797740, 4730385223354193024540100]),
     (4744557125218758290281020, 5027847593821754497947060, [4744557125218758290281020, 4746392194997064908013900, 4761318414863840507932800, 4778337654092582670641460, 4787303410344668003902020, 4807046020870677457686540, 4833844925517057849142380, 4870586844605860852726980, 4874273940475685689135920, 4933648761137400614965200, 4959148665213449913329760, 4963950113535378864089100, 4998425054294522886939540, 5000876680742408846414580, 5027847593821754497947060]),
     (5049631831974734532222240, 5331914544072656506861440, [5049631831974734532222240, 5051835854005663637268900, 5076593131025073448234080, 5126745152672005869229860, 5138383498247443178465640, 5162708079269065034662680, 5171131677836896980799500, 5205311803805933349582780, 5213460053264550691394700, 5247781001133891362485980, 5267405859700322836428840, 5282380482058824141876060, 5296714738035316745052540, 5298087015670627135240920, 5331914544072656506861440])] else
    if j = 2 then [
     (2989168066827256930980, 253228274060828250846480, [2989168066827256930980, 14210561192575586343960, 26787551177853369720180, 35248503711989599067400, 72098861420031370732080, 83759098832239639890900, 128575694130712303363980, 166279412533713085091940, 191306756276944443582720, 203525935381875636631920, 205225217636557304282460, 221381923852110400087800, 243759556763002700429100, 245752166256031921253040, 253228274060828250846480]),
     (318352231638878262107100, 791216498384679901060800, [318352231638878262107100, 365412304001341031040060, 392001588479556706947660, 399700510466034622752180, 438119068188514258848120, 478762999339927819624380, 520526694964069327503060, 522139952480861176644000, 587192546490021684117360, 607310534346061591281600, 656664734609632625178120, 674882783518198903797240, 747674677759960745421900, 765630212948725618679640, 791216498384679901060800]),
     (877279779731636435383320, 1022789625205491449315100, [877279779731636435383320, 882589616761245890679000, 885397049498361615420660, 906092274507285626806500, 909475916324837526013440, 944416936155782817649740, 978131726078114778271920, 995285638417967131762800, 996180661949087345820180, 1003266612881369978690640, 1009261403679934760682600, 1015637858241308908302060, 1019521747273630880976060, 1022672326343568527122860, 1022789625205491449315100]),
     (1054172197367754304448700, 1332177888081928812992340, [1054172197367754304448700, 1097584755275290190776140, 1162164187699428242494620, 1178730578908523371638180, 1194418529885595077710920, 1209956235882547024047540, 1222339725139876104428940, 1243854536486573382898800, 1248490575008992420194180, 1296717646742918136724260, 1303853882255252827540860, 1310939833187535460411320, 1329333468886880222968020, 1330559282110823202705540, 1332177888081928812992340]),
     (1370646493637494649792580, 1570246566827168649946800, [1370646493637494649792580, 1379425411111135635003120, 1414188314262213805431480, 1423034557342488367793880, 1435694803052121374064120, 1444549368689185646263740, 1445491596962582736294000, 1452998724125649756597360, 1456932857946514726645140, 1466186821971506747679840, 1483083707815631042410380, 1531310779549556758940460, 1543637603570764546451880, 1556580754021373463588660, 1570246566827168649946800]),
     (1574375400626997532189080, 1776648436654660444823220, [1574375400626997532189080, 1576042853553477222699240, 1579851511607568386208840, 1601629138989431505080400, 1637818154684446260811740, 1644904105616728893682200, 1657627690149126990010080, 1661619685203734639565000, 1670767558683914061199920, 1695809690103113219440260, 1714403275382615662091520, 1735098500391539673477360, 1769659075481314807335000, 1770941399029780913311740, 1776648436654660444823220]),
     (1833202265810243053334700, 2224600954866965409451080, [1833202265810243053334700, 1836951046152074206759860, 1844036997084356839630320, 1855924684889574378228240, 1870013439392824818734460, 1905360691490552683416120, 1958223801746897437241580, 1992065437114802503222860, 1995583957632928072835880, 2026073472940636452955440, 2051208359743891653374160, 2104328863128422162428560, 2142863202254867558575200, 2192816934553536059457780, 2224600954866965409451080]),
     (2255904237567334340313600, 2649043507835313567620460, [2255904237567334340313600, 2317407184588363506174900, 2337375091260149566462200, 2348818521882369611103120, 2358070316269073577848040, 2380659207431920253966400, 2437136970237842844567960, 2466824380568700307482600, 2479574332606724956664880, 2524815915987367266111120, 2538296565512536724117040, 2569191749123721589232820, 2581354039634532517331340, 2633702929850161418214420, 2649043507835313567620460]),
     (2665957272036328253430720, 3025285015719794382871680, [2665957272036328253430720, 2714167465413363578881080, 2764072259286239372878680, 2784500694990226473566760, 2800872211037613398687820, 2807958161969896031558280, 2824590183517182119506740, 2849348183165412134262420, 2895049650280103831997300, 2921893270697356307461200, 2942509925744943307440960, 2983007780264507000891340, 2991468732798643230238560, 3015935601249355921521840, 3025285015719794382871680]),
     (3045914142777730707908880, 3500853578364098439024360, [3045914142777730707908880, 3075273065317025399763300, 3147787731864901170481800, 3161445446723210935453620, 3196711907917795763261220, 3209349513760339683502860, 3229013922709297265268180, 3240593961586299267205620, 3266260445557459816808160, 3278924975861626606280220, 3327463427040307553948040, 3439726853053927213153740, 3461483342510472485147760, 3478261192180372609300380, 3500853578364098439024360]),
     (3510563206971874111307340, 3893227712720015716863180, [3510563206971874111307340, 3556615571755300517288280, 3560551256569105128198960, 3563782459367795544161100, 3604016080748922607958280, 3612862323829197170320680, 3688537429232381457813900, 3694094821252387770915060, 3695796985263213039136200, 3752922566349694911460560, 3798375592174434166377300, 3812014006148761047562200, 3847455456635835792536880, 3855899908832417706241800, 3893227712720015716863180]),
     (3923130562039020080030100, 4067007780540569023947060, [3923130562039020080030100, 3928687954059026393131260, 3931762051846461113009820, 3934155299020203415714920, 3948131559673945795596900, 3960769165516489715838540, 3971858087327962539473220, 3972689638146648811861560, 3978892555430222158294020, 3990451672607464982124480, 4009835307663269899836840, 4012708838351373310927140, 4042001662939680316432920, 4062696887948604327818760, 4067007780540569023947060]),
     (4108008198190782328830660, 4414428721353674211977880, [4108008198190782328830660, 4127820845526654339079380, 4147233620480144759461260, 4160633072803334955189180, 4166355184653099735226020, 4191146504810077245489420, 4229680843936522641636060, 4242846140747165798208180, 4245653573484281522949840, 4266348798493205534335680, 4301600913347207646163260, 4366588392430837007717100, 4370408543348867436602640, 4373158502631758024962140, 4414428721353674211977880]),
     (4479218993468138313641520, 4814908171381237790422380, [4479218993468138313641520, 4487474343400089097241640, 4507234951075072308701700, 4599599225514732906088440, 4614327130882007726853120, 4651957827611444282641800, 4689979596418102928317740, 4700552664860030440987980, 4713812126274776935857720, 4746071461919939277994140, 4751719706589137560747560, 4758544200278697399616500, 4771181806121241319858140, 4800864313212216586144080, 4814908171381237790422380]),
     (4852414303544431920452520, 5060549092215075793599720, [4852414303544431920452520, 4858436693883837753397800, 4868510903934765831885960, 4924572729224741550533940, 4933022084661205660867560, 4933563497943926339359320, 4939663141245823704075180, 4982101949122607287027140, 5001559145414828849509020, 5026538343809577016547580, 5032089998719838303918760, 5039175949652120936789220, 5040093484541274245655660, 5056066214089033126969440, 5060549092215075793599720]),
     (5070420397478080520491980, 5315254756060400164174980, [5070420397478080520491980, 5083819849801270716219900, 5102190809345672218012200, 5148872443810431223693260, 5166109914190003235118480, 5167335727413946214856000, 5180821183953619040622240, 5192815314045573610283160, 5230269963378744726263640, 5252463225961190282048460, 5269553288945708466440100, 5273627413675017137346060, 5290787887609687472891700, 5308087628072153862586740, 5315254756060400164174980])] else
    if j = 3 then [
     (7105280596287793171980, 382815106474362809339820, [7105280596287793171980, 17624251855994799533700, 36049430710015685366040, 95653378138472221791360, 101762967690937818315960, 110690961926055200043900, 122876083128015960626520, 126614137030414125423240, 219059534094257129424060, 261069976240430588322000, 293596273245010842058680, 303655267173030795640800, 328332367304816312589060, 337441391759099451898620, 382815106474362809339820]),
     (395608249192339950530400, 717847401526060687032060, [395608249192339950530400, 438639889865818217691660, 441294808380622945339500, 454737958162418763006720, 489065863039057389135960, 497642819208983565881400, 501633306440684989345320, 504630701839967380341300, 597209264942797538855460, 621927268243286691449400, 655469916593767730205660, 689712705555567817501560, 707094157131106902715740, 711517278671244183896940, 717847401526060687032060]),
     (722745798481291368147000, 867549250195769836738680, [722745798481291368147000, 726499362062824878298680, 733093410985753373839920, 771818801785382273225940, 785123283413584324973400, 787187700313498766094540, 788021426776738611349620, 789925755803784193104420, 800814569494715752540200, 822452052808364446841100, 828813845074563495005040, 830809842601867319782500, 835383779341957030599960, 857201637691307831045760, 867549250195769836738680]),
     (884829537740657403667500, 1190329603715960126983200, [884829537740657403667500, 922018498542178419815160, 927962342444787189114120, 952680345745276341708060, 997791978816464036417940, 1013036736470318226477720, 1025604179871945826687080, 1052164431564211081214280, 1071431601127433779287600, 1112300477433482704725540, 1127952118783667170156800, 1168687545630074783231100, 1174409260941184805551560, 1179035158134536788924020, 1190329603715960126983200]),
     (1218568485118921422283980, 1512642507859897191435840, [1218568485118921422283980, 1233412190284350153741300, 1239787166303362478332440, 1262407957993683633055560, 1269148282756268362058520, 1332978636018164126715360, 1357083732706681789440540, 1382036129643119686439340, 1392250347495113236783380, 1403979080984948015779140, 1460946635348678153730600, 1471254962872471653720480, 1495734366399321615119280, 1507967800624677960760920, 1512642507859897191435840]),
     (1522957071388865353954440, 1927949954416208853120900, [1522957071388865353954440, 1573893865932450585240900, 1633130222778729908404080, 1663731713520153776974020, 1730741671255236242573880, 1750426789182049219512180, 1778307785877650258644140, 1780275628284552564099480, 1802008040374461303979140, 1806431161914598585160340, 1847898492631606519568100, 1876461283174847455730280, 1906007003074380523781100, 1923727728317917896268440, 1927949954416208853120900]),
     (1967077649510101707857460, 2325978913805722141320900, [1967077649510101707857460, 1986344819073324405930780, 1995225836303732491062240, 2004917653831634949918420, 2021000831469840158216460, 2031348443974302163909380, 2122826786742140761474920, 2133174399246602767167840, 2185204271674433718301320, 2207214360676837105988940, 2239609496734069156820760, 2243737171700044548620820, 2299799612757366453044220, 2307163565441003863426560, 2325978913805722141320900]),
     (2356906063137388467928860, 2590410591976809520311120, [2356906063137388467928860, 2375859853294568780373780, 2400432156606108293072040, 2426207151772215960226260, 2429218346941918876698900, 2434255451967382915942980, 2466511042330602830433780, 2466781748971963169679660, 2516044999359919151959380, 2528033107044516563484720, 2530274546107537896799860, 2551095404672836109006100, 2583054957095001617559240, 2583667863706973107428000, 2590410591976809520311120]),
     (2596407657022786805141580, 2927160734524776455400240, [2596407657022786805141580, 2615134981689372363131820, 2668391971076155420114200, 2680291162631668476508800, 2708776936458861611594160, 2731185234108097943330700, 2750037093309598334194680, 2769509995861020443789940, 2788777165424243141863260, 2826073502862180922702260, 2849603539043412307168740, 2862898181282520145122540, 2866747642275759103024800, 2906278886712705701460900, 2927160734524776455400240]),
     (3040734725922722164359660, 3278067249612679843863180, [3040734725922722164359660, 3109595911791922599359040, 3119943524296384605051960, 3139105855120633200473580, 3164987718017285464558800, 3174716316163396245799740, 3176658260679557232136740, 3178233550214526055210140, 3178292199645487516306260, 3193983485726618943873060, 3215689764680386887036780, 3247979480892455912896020, 3256262676497003477467800, 3271875504984015303672480, 3278067249612679843863180]),
     (3291142674547238001745800, 3552368086557632248304580, [3291142674547238001745800, 3315256210414200860010840, 3318824328170368205419140, 3331564121486181903132720, 3332177028098153393001480, 3332986331083706198144880, 3352220633861489116545000, 3389172071387334614780580, 3395363816015999154971280, 3408439240950557312853900, 3432552776817520171118940, 3445187764053428523443040, 3485806464384964922054580, 3514802232094298401368840, 3552368086557632248304580]),
     (3555221605370072014060320, 4091571478625447858779920, [3555221605370072014060320, 3583498519947863318316060, 3585372910118778895028640, 3601904106739154201015940, 3646009287916190510269500, 3662930105600143043260140, 3763305854319509821377600, 3825600979336923544736160, 3951493261604602586265120, 3957574406860008050314380, 3983748851967822500755920, 3991419140960398575458940, 4067333492561548490992620, 4079192478801332851402080, 4091571478625447858779920]),
     (4114422212182793707647360, 4513944797668935677106240, [4114422212182793707647360, 4158401277174995292094380, 4204533919701254491530360, 4247620110404347259375520, 4265253341001639673279320, 4271572143922911633400140, 4281404348397390424282800, 4287194367835891425251520, 4306359874973555094788820, 4386760813569705398225580, 4406027983132928096298900, 4422178990528678847302380, 4448788616726639563729260, 4511166101658932520555660, 4513944797668935677106240]),
     (4566085183129958874837360, 4747213923444409269243300, [4566085183129958874837360, 4613511243402749650080300, 4628462668062251831663760, 4631241364072254988214340, 4632778412965972348153620, 4640963166879714689447160, 4647281969800986649567980, 4652826430706723061385320, 4656343664757852870795720, 4673251806218428447112280, 4700401277313026303622240, 4720901486138132956064040, 4730807809806068961188400, 4740514197282814171379340, 4747213923444409269243300]),
     (4750074979369291659261720, 5129183751655112566915680, [4750074979369291659261720, 4762470639447780414393420, 4781737809011003112466740, 4788320457416324690752800, 4817697843716345614730340, 4850191583258160295507260, 4853476638358620804129780, 4920514862580277945999560, 5011887185251793255807580, 5017173719472757012142700, 5039933118002711430645780, 5046169487182090491456960, 5052488290103362451577780, 5074351472733360686859900, 5129183751655112566915680]),
     (5136728957665653643686300, 5324524765072941873736200, [5136728957665653643686300, 5157948361604045435162280, 5167676959750156216403220, 5180166558947530299922500, 5186485361868802260043320, 5186944129313378914476540, 5202107585781782051894700, 5208807311943377149758660, 5241333608947957403495340, 5293129000023336932672940, 5301674031515596024868760, 5303711093880250360321740, 5312291330847585528094560, 5320941201078818722942080, 5324524765072941873736200])] else
    if j = 4 then [
     (18024715355007842683020, 344856352777783908750780, [18024715355007842683020, 47826689069236110895680, 50881483845468909157980, 61438041564007980313260, 63307068515207062711620, 130534988120215294161000, 146798136622505421029340, 151827633586515397820400, 197804124596169975265200, 227368979081209381503360, 244532931519528694567980, 248821409604491782940700, 250816653220342494672660, 310963634121643345724700, 344856352777783908750780]),
     (361372899240645684073500, 535715800563716889643800, [361372899240645684073500, 363249681031412439149340, 366546705492876686919960, 392561641706792162486700, 400407284747357876270100, 414406922537281747502520, 417691889670978515299980, 428600818845653915522880, 433774625097884918369340, 461009249271089209907580, 463981171222393594557060, 506518368235159113238860, 512802089935972913343540, 526082215782105540607140, 535715800563716889643800]),
     (563976059391833585078400, 865370835627618121286940, [563976059391833585078400, 587204630470592402775780, 595164801857980063491600, 619893583151681239166220, 631203978996841816527780, 634574141378134181029260, 666489318009082063357680, 730473317674339076865300, 735627481436235826860240, 747867183199660807559640, 753983900312338980380460, 756321253929948595717920, 761478535694432676977220, 816565111389364954202040, 865370835627618121286940]),
     (890137814142276282049740, 1334195985538077710057100, [890137814142276282049740, 938230641587423727865140, 961863864158958948134220, 997612918151866245531120, 1061413393371070380737460, 1066587199623301383583920, 1092602135837216859150660, 1119804748367034578410380, 1153581782720501931713280, 1200216078303054146536020, 1264016553522258281742360, 1291527478547500808779620, 1291833931853486553714000, 1295205295988404760155560, 1334195985538077710057100]),
     (1340145581315834238254400, 1666493165541853099072440, [1340145581315834238254400, 1354388468229430805797080, 1375018546654799167097340, 1433373821137879551512400, 1463580367262388227700120, 1554797955895961299679520, 1559971762148192302525980, 1582493859008642732279400, 1628131338248501738733900, 1635937752492007651836240, 1645571337273619000872900, 1657628105207100430005420, 1665782060743090951566360, 1666088514049076696500740, 1666493165541853099072440]),
     (1676110316930744558272500, 2123810055202173629687760, [1676110316930744558272500, 1697681908007999577485640, 1722593882026714261721520, 1757401116047149200684420, 1777610802685036007030160, 1792686455059389447514320, 1881652927159754910688800, 1912800489668461772368080, 1975746630802301293132560, 1991874425983911250377960, 2039596239400666425701040, 2045785739312723929389960, 2057211106091396853823680, 2102266959850627245765180, 2123810055202173629687760]),
     (2132626670500819836639660, 2394160228708162345376400, [2132626670500819836639660, 2140702174198695212141400, 2143597183917945712625760, 2256972398834467838553120, 2283042591564979437418680, 2314231334031125915831880, 2320481583439857344723580, 2326413215353361530692660, 2328171832378926435397860, 2336625903109214223556140, 2350200638656513151811120, 2360450743069066478032020, 2365403904903034480594200, 2375037489684645829630860, 2394160228708162345376400]),
     (2460257431290138972999780, 2835618082922291517598020, [2460257431290138972999780, 2523084743591045245728480, 2564591875827556283457840, 2578974180802022717581140, 2593242680934401130021660, 2650837015757798012434380, 2656145665423792764047280, 2660470600539409361471040, 2662262382536470936868100, 2670450027340885688234700, 2675709512970739191415560, 2722242868005769391670660, 2776427154089870356360740, 2831063570695149947943240, 2835618082922291517598020]),
     (2858304940279923196318620, 3082302308343675451539960, [2858304940279923196318620, 2886217331975650900494540, 2887544791233053264318460, 2919212737962725481819360, 2965502019514140561076440, 2994632345339625656751540, 3020444465608295243006580, 3022656026378363883597180, 3025821087805772135164740, 3052806787935432928261680, 3060491237199491174695980, 3060908100431111097323520, 3061860264944633888200920, 3078123413446924015069260, 3082302308343675451539960]),
     (3109312155913070493482460, 3542110781633766401404800, [3109312155913070493482460, 3143237559915379962502740, 3165793376450973809857680, 3223047625759483144011480, 3251241159857779183264260, 3256414966110010186110720, 3276181629602202502790700, 3283603482184916868519360, 3345439253396082686368980, 3357915451864301634868380, 3363022560790298410040400, 3368886927535215799538280, 3453844320008967084269160, 3498763243802818680135720, 3542110781633766401404800]),
     (3556051279981566920970780, 3829886843945602862309160, [3556051279981566920970780, 3567901407229972443638280, 3570112968000041084228880, 3590846633358545051432760, 3619900888579932053539260, 3630872364250846218209160, 3650436211797792645577440, 3660069796579403994614100, 3669356213958559266607920, 3677397802777661870756940, 3682571609029892873603400, 3770504567381160344643180, 3788765972892764065959120, 3816797193421425018170820, 3829886843945602862309160]),
     (3845350418611436025613140, 4061285969754863362580340, [3845350418611436025613140, 3854827313690026181835600, 3880000962928849771761840, 3881506560513701229998160, 3884025113026433249620200, 3900152908208043206865600, 3900288261528723376488540, 3924919886722701367628400, 3932034660096510740048640, 3942445089379159846151760, 3965101215554135194219500, 3974464877887427973214620, 4032490004096790763314060, 4051652384973252013543680, 4061285969754863362580340]),
     (4079934138473832252999840, 4326309551127925894358280, [4079934138473832252999840, 4091699156564447945233080, 4098346477684001864209980, 4120036830399094642379160, 4187264750004102873828540, 4236450314603058391885500, 4254255545124439914548580, 4255226517382520407717080, 4256014162150004819253780, 4256043486865485549801840, 4263889129906051263585240, 4274742269382935235167100, 4290887127488969748096720, 4305931011849081713580300, 4326309551127925894358280]),
     (4361483422736409099039000, 4820077324529519339043120, [4361483422736409099039000, 4371117007518020448075660, 4383173775451501877208180, 4409800619235224252676000, 4443081430321557915801000, 4458646647016673450806740, 4467849440412318892156680, 4489902031000837046783460, 4498362439842813313278780, 4645684590472745816805900, 4662606957522941079378180, 4700564133323516037145020, 4746098025630239437695900, 4802683459004197608348780, 4820077324529519339043120]),
     (4860277793827594490761500, 5091993178671821939402340, [4860277793827594490761500, 4869911378609205839798160, 4877986882307081215299900, 4891291695406061573513340, 4922480437872208051926540, 4973653008744116616688860, 4982518069078869285755880, 4983286593525727965725520, 4990538371943235116432700, 5037154485684148877338380, 5040504348764946426270360, 5048132706766631998845420, 5057766291548243347882080, 5075746308900914599013880, 5091993178671821939402340]),
     (5093635706222052193713600, 5318752933982866971809580, [5093635706222052193713600, 5172840979668638419552500, 5175484246779120297720060, 5186863946044097506971600, 5193141532094423017437600, 5204073123409422135078660, 5235261865875568613491860, 5250735866917819899850320, 5256980666516506941609960, 5260369451699431248886980, 5267951179933632817596060, 5271301043014430366528040, 5287564191516720493396380, 5313461887054410257985180, 5318752933982866971809580])] else
    if j = 5 then [
     (23913344534618055447840, 378160626964974297858960, [23913344534618055447840, 65267494060107647080500, 75913816793257698910200, 98902062298084987632600, 113684489540604690751680, 183273352746438343459980, 207203461268640873751260, 214300409422826957761440, 267857900281858444821900, 281988029695916792539200, 297582400928990031745800, 333244659004541031678840, 367813740718117913430120, 373933591599830403779820, 378160626964974297858960]),
     (408282555694682477101020, 832891030371545475783180, [408282555694682477101020, 498806459075933122765560, 533293599811650691791960, 576790891360250965856640, 632008276761129140871180, 645916965926743276857000, 647602647994202380077780, 670072790657917119127200, 677194234114715402898540, 716686910568939775756200, 731790183631194113850060, 777398977947980649839760, 791246929504321366139700, 817968876246003825918120, 832891030371545475783180]),
     (833246582770926549536220, 1071798591958972856312880, [833246582770926549536220, 848840954003999788742820, 861296941013357130860760, 888805401342518003515080, 896343227529694723757160, 940826463579877455344400, 956400244834230886184040, 987873315401150646566280, 995937212991955625188980, 1019798119700333212850520, 1022892869656361964694980, 1028605553045698426911840, 1061905027601086814843880, 1070351087099347606070700, 1071798591958972856312880]),
     (1128486199417233919276560, 1526403393967716464130840, [1128486199417233919276560, 1141521295782489718709340, 1157115667015562957915940, 1175100319328256575905560, 1182701952451517240297100, 1197080114354081172688200, 1261542371795522622864240, 1282295937913778141728920, 1328072832711896382023640, 1330235300269704680735520, 1337854756485369595707780, 1415531785347574973971620, 1459606368981362740909680, 1482751009757070280538220, 1526403393967716464130840]),
     (1530454050215555548661760, 1795423316679272525716380, [1530454050215555548661760, 1530930132472316944100460, 1541151154171837725769980, 1582896688225486904928840, 1611523812879741572005740, 1628207483055005093055360, 1641801741092458434259680, 1681511280395149205020200, 1684443463767607899769140, 1726922160004483542134580, 1749381621901409340067860, 1771055390816883200702400, 1783950703614986221819140, 1785056484000020542114440, 1795423316679272525716380]),
     (1815436182125423109104580, 2025826192486626006771840, [1815436182125423109104580, 1825218105898896322788720, 1834678106979279633303960, 1841285804514946436801700, 1894382986446382032979560, 1914943421972801431154580, 1927413656845013090917800, 1940000481464424885880920, 1940753280256850614999080, 1942012556513216624810100, 1950076454104021603432800, 1962459943361350683814200, 1966017330048255370024320, 1971222544689579923075880, 2025826192486626006771840]),
     (2039967069236916126499920, 2491259034539434642877940, [2039967069236916126499920, 2045849578282223972616540, 2060018415199547321189580, 2127613258691260203858540, 2128021743432742774900920, 2131944564953025631792620, 2145443563744484874048360, 2163154775563962947179140, 2180741711368204549519500, 2204900309617612126338000, 2221540715160778957900500, 2233924720206159446078340, 2410038662264759669521560, 2434955689304602919899080, 2491259034539434642877940]),
     (2491643296762863982862760, 2740296455353994502163380, [2491643296762863982862760, 2520252174382473213135180, 2528883145774121673941040, 2537873154450457299506940, 2546817853111026096856800, 2593431973022048753485800, 2596570766047211508718800, 2625367933458909949925160, 2628490333258253470804980, 2635650521507215183264020, 2675909744720245712990220, 2692338128965476246227700, 2697616407824745781805340, 2698550921300345323004520, 2740296455353994502163380]),
     (2789163852802506138932700, 2923298432010728248320480, [2789163852802506138932700, 2791308091844987683119060, 2792305713652913038985040, 2822379204103563464511060, 2839325563431633746024100, 2847583836663064633685460, 2848522227558448011223380, 2863178207896137872892060, 2867101029416420729783760, 2875743331878231049298700, 2883784699591684250833380, 2897402011678286396602500, 2898887972653938588927240, 2920156571160321348268140, 2923298432010728248320480]),
     (2929938494933794561952280, 3226799761226259080853900, [2929938494933794561952280, 2960499702278037993036600, 2976844178618582411231820, 2982499376541162699912600, 2984184457731808882163340, 3032134045879911330081360, 3043889337198911281838940, 3047636654889958130137320, 3099582804856550852292180, 3111966294113879932673580, 3136012707836453655581280, 3147829319122221265715820, 3197604083728276982017440, 3213198454961350221224040, 3226799761226259080853900]),
     (3267005426194268864916720, 3830103994719422556995040, [3267005426194268864916720, 3312661126316492196038520, 3333995379811780646677260, 3354406660370141375197380, 3446883268116837942911700, 3480963056166992661015660, 3489683055679551292085160, 3495711439646292006651420, 3499941644067280139899080, 3504952545508114070784960, 3545597945066316391990920, 3718030866968055414531300, 3733210722293151709968540, 3827138178762670464010500, 3830103994719422556995040]),
     (3830983303232205009347640, 4110006053030567241895980, [3830983303232205009347640, 3835210338597348903426780, 3847122758577275030664720, 3854416131885064706464140, 3897026102687811278148600, 3956384477443753150439280, 3963518727509942356659540, 3992315894921640797865900, 3998028578310977260082760, 4002122400713184635766060, 4028018821045626487484040, 4055110964087676969829080, 4084706428503887550447720, 4096049857182703389808020, 4110006053030567241895980]),
     (4110669782659268423807940, 4476847831332707818418340, [4110669782659268423807940, 4164213559712554620024480, 4177119619846889413152000, 4178225400231923733447300, 4179807930945627859231080, 4197143005642487378996700, 4205959093766203799183340, 4221553464999277038389940, 4238516167000431772900080, 4292517966971631383280840, 4304988201843843043044060, 4339617013740783134833200, 4345855112974892609082900, 4444923027033525252134100, 4476847831332707818418340]),
     (4496932285332443788955760, 4794904468117744201275600, [4496932285332443788955760, 4505596288431572727027180, 4552149670733321963970300, 4575295983753454300734120, 4589572596348459804455280, 4617041517807103479892980, 4649447994819809388758460, 4654129825986455778256020, 4683142389091137173305740, 4697540371920173472938880, 4716070625884742723753700, 4760529762044793228562980, 4785122544344270987591460, 4794025159604961748923000, 4794904468117744201275600]),
     (4804268521734209409232260, 5112543234745772578405380, [4804268521734209409232260, 4819862892967282648438860, 4852455890801752015686540, 4858484274768492730252800, 4896220710551078517052080, 4911848402543160315040440, 4916078606964148448288100, 4989739682279114700051660, 4998200865804212331337800, 5017179453704499810221220, 5039946399857861510496660, 5068239116544840595823100, 5097036283956539037029460, 5105890828196282399298660, 5112543234745772578405380]),
     (5128137605978845817611980, 5326273854034175277553500, [5128137605978845817611980, 5153723891414800099993140, 5162166573014359349865060, 5185474629884816230317900, 5190963740426057791071420, 5212893976378652761349880, 5253317876877061001424960, 5254639510432301940508740, 5268933948747452859188040, 5284528319980526098394640, 5297082112892457416092200, 5300872977009558200446740, 5310679482801102038346900, 5323628330569946920641300, 5326273854034175277553500])] else
    [])
  refine ⟨ca, cb, cc, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The fixed-list minimum in the class 9 modulo 12. -/
lemma fixed_minimum (m : ℕ) (hm : m % 12 = 9)
    (h : ∀ k : ℕ, 1 ≤ k →
      (m * 2 ^ k % 7 = 1 ∨ m * 2 ^ k % 5 = 1 ∨ m * 2 ^ k % 17 = 1 ∨ m * 2 ^ k % 13 = 1 ∨ m * 2 ^ k % 241 = 1) ∨
      (m * 2 ^ k % 73 = 1 ∨ m * 2 ^ k % 19 = 1 ∨ m * 2 ^ k % 37 = 1 ∨ m * 2 ^ k % 109 = 1) ∨
      (m * 2 ^ k % 31 = 1 ∨ m * 2 ^ k % 11 = 1 ∨ m * 2 ^ k % 151 = 1 ∨ m * 2 ^ k % 331 = 1 ∨ m * 2 ^ k % 41 = 1 ∨ m * 2 ^ k % 61 = 1)) : 104173338506128098489 ≤ m := by
  obtain ⟨ca, cb, cc, qa, qb, qc, bound⟩ := table_certificate
  obtain ⟨r7, _, h7⟩ := phase m 7 3 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r5, _, h5⟩ := phase m 5 4 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r17, _, h17⟩ := phase m 17 8 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r13, _, h13⟩ := phase m 13 12 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r241, _, h241⟩ := phase m 241 24 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r73, _, h73⟩ := phase m 73 9 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r19, _, h19⟩ := phase m 19 18 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r37, _, h37⟩ := phase m 37 36 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r109, _, h109⟩ := phase m 109 36 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r31, _, h31⟩ := phase m 31 5 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r11, _, h11⟩ := phase m 11 10 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r151, _, h151⟩ := phase m 151 15 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r331, _, h331⟩ := phase m 331 30 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r41, _, h41⟩ := phase m 41 20 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨r61, _, h61⟩ := phase m 61 60 (by decide) (by decide) (by decide) (by decide +kernel)
  have hh : ∀ k : ℕ, 1 ≤ k →
      (k % 3 = r7 ∨ k % 4 = r5 ∨ k % 8 = r17 ∨ k % 12 = r13 ∨ k % 24 = r241) ∨
      (k % 9 = r73 ∨ k % 18 = r19 ∨ k % 36 = r37 ∨ k % 36 = r109) ∨
      (k % 5 = r31 ∨ k % 10 = r11 ∨ k % 15 = r151 ∨ k % 30 = r331 ∨ k % 20 = r41 ∨ k % 60 = r61) := by
    intro k hk
    simpa only [h7, h5, h17, h13, h241, h73, h19, h37, h109, h31, h11, h151, h331, h41, h61] using h k hk
  obtain ⟨u, v, hu, hv, locate'⟩ := locate r7 r5 r17 r13 r241 r73 r19 r37 r109 r31 r11 r151 r331 r41 r61 hh
  obtain ⟨z7, mem7, bits7, wt7⟩ := column m 7 3 1523941364024423880942120 24 3 0 1 r7
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h7
  obtain ⟨z5, mem5, bits5, wt5⟩ := column m 5 4 4267035819268386866637936 24 4 0 1 r5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h5
  obtain ⟨z17, mem17, bits17, wt17⟩ := column m 17 8 941257901309202985287780 24 8 0 1 r17
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h17
  obtain ⟨z13, mem13, bits13, wt13⟩ := column m 13 12 410291905698883352561340 24 12 0 1 r13
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h13
  obtain ⟨z241, mem241, bits241, wt241⟩ := column m 241 24 3386185064045970905578860 24 24 0 1 r241
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h241
  simp only [one_mul, zero_add] at bits7 bits5 bits17 bits13 bits241
  let D := ((z7.1 ||| z5.1 ||| z17.1 ||| z13.1 ||| z241.1) ^^^ 16777215) % 16777216
  have holes (k : ℕ) (hk : k < 24) :
      D.testBit k = true ↔ ¬ ((k) % 3 = r7 ∨ (k) % 4 = r5 ∨ (k) % 8 = r17 ∨ (k) % 12 = r13 ∨ (k) % 24 = r241) := by
    unfold D
    rw [show 16777216 = (2 : ℕ) ^ 24 by decide, Nat.testBit_mod_two_pow,
      Nat.testBit_xor, show 16777215 = (2 : ℕ) ^ 24 - 1 by decide, Nat.testBit_two_pow_sub_one]
    have flip {t : Bool} {P : Prop} (he : t = true ↔ P) : t = false ↔ ¬ P := by
      rw [← he]
      cases t <;> simp
    simp [hk, Nat.testBit_or, and_assoc, flip (bits7 k hk), flip (bits5 k hk),
      flip (bits17 k hk), flip (bits13 k hk), flip (bits241 k hk)]
  have incl (k : ℕ) (hk : k < 24) (hD : D.testBit k = true) : k % 6 = u ∨ k % 6 = v :=
    (locate' k ((holes k hk).mp hD)).imp And.left And.left
  simp only [List.all_eq_true] at qa
  have aok := qa z7 mem7 z5 mem5 z17 mem17 z13 mem13 z241 mem241
  rw [if_pos (projection D u v hu hv incl)] at aok
  obtain ⟨nz7, nz5, nz17, nz13, nz241, mask, inA⟩ := of_decide_eq_true aok
  obtain ⟨huv, dEq, rev⟩ := whole_classes D u v hu hv mask incl
  have missing (k : ℕ) (hk : k % 6 = u ∨ k % 6 = v) : ¬ ((k) % 3 = r7 ∨ (k) % 4 = r5 ∨ (k) % 8 = r17 ∨ (k) % 12 = r13 ∨ (k) % 24 = r241) := by
    have hbit := rev (k % 24) (Nat.mod_lt _ (by decide))
      (by rw [Nat.mod_mod_of_dvd k (by decide : 6 ∣ 24)]; exact hk)
    have hn := (holes _ (Nat.mod_lt _ (by decide))).mp hbit
    simpa only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 24), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 24), Nat.mod_mod_of_dvd k (by decide : 8 ∣ 24), Nat.mod_mod_of_dvd k (by decide : 12 ∣ 24), Nat.mod_mod_of_dvd k (by decide : 24 ∣ 24)] using hn
  obtain ⟨z73, mem73, bits73, wt73⟩ := column m 73 9 2484233182450773175782360 6 3 u 6 r73
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h73
  obtain ⟨z19, mem19, bits19, wt19⟩ := column m 19 18 842178122224023723678540 6 3 u 6 r19
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h19
  obtain ⟨z37, mem37, bits37, wt37⟩ := column m 37 36 288313231031647761259320 6 6 u 6 r37
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h37
  obtain ⟨z109, mem109, bits109, wt109⟩ := column m 109 36 5284860877075525018313040 6 6 u 6 r109
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h109
  have mid : (z73.1 ||| z19.1 ||| z37.1 ||| z109.1) % 64 = 63 := by
    apply all_bits _ 6
    intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true, bits73 i hi, bits19 i hi, bits37 i hi, bits109 i hi]
    have eq : (u + 6 * i) % 6 = u := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    rcases locate' _ (missing _ (Or.inl eq)) with a | b
    · simpa only [Nat.mul_zero, Nat.add_zero, or_assoc] using a.2 0 (by decide)
    · exact (huv (eq.symm.trans b.1)).elim
  have bok := qb ⟨u, hu⟩
  simp only [List.all_eq_true] at bok
  have bres := bok z73 mem73 z19 mem19 z37 mem37 z109 mem109
  rw [if_pos mid] at bres
  obtain ⟨nz73, nz19, nz37, nz109, inB⟩ := of_decide_eq_true bres
  obtain ⟨z31, mem31, bits31, wt31⟩ := column m 31 5 172057895938241405912820 10 5 v 6 r31
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h31
  obtain ⟨z11, mem11, bits11, wt11⟩ := column m 11 10 4364013906069941113606980 10 5 v 6 r11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h11
  obtain ⟨z151, mem151, bits151, wt151⟩ := column m 151 15 1624864633165114204183320 10 5 v 6 r151
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h151
  obtain ⟨z331, mem331, bits331, wt331⟩ := column m 331 30 4431400492064978807875500 10 5 v 6 r331
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h331
  obtain ⟨z41, mem41, bits41, wt41⟩ := column m 41 20 4423146885826986386149080 10 10 v 6 r41
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h41
  obtain ⟨z61, mem61, bits61, wt61⟩ := column m 61 60 2448299240563828530038160 10 10 v 6 r61
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h61
  have wide : (z31.1 ||| z11.1 ||| z151.1 ||| z331.1 ||| z41.1 ||| z61.1) % 1024 = 1023 := by
    apply all_bits _ 10
    intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true, bits31 i hi, bits11 i hi, bits151 i hi, bits331 i hi, bits41 i hi, bits61 i hi]
    have eq : (v + 6 * i) % 6 = v := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    rcases locate' _ (missing _ (Or.inr eq)) with a | b
    · exact (huv (a.1.symm.trans eq)).elim
    · simpa only [Nat.mul_zero, Nat.add_zero, or_assoc] using b.2 0 (by decide)
  have mask31 : z31.1 ∈ ([0,33,66,132,264,528] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem31
    rcases mem31 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  have mask11 : z11.1 ∈ ([0,33,66,132,264,528] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem11
    rcases mem11 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  have mask151 : z151.1 ∈ ([0,33,66,132,264,528] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem151
    rcases mem151 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  have mask331 : z331.1 ∈ ([0,33,66,132,264,528] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem331
    rcases mem331 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  have mask41 : z41.1 ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem41
    rcases mem41 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  have mask61 : z61.1 ∈ ([0,1,2,4,8,16,32,64,128,256,512] : List ℕ) := by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at mem61
    rcases mem61 with rfl | ⟨i, hi, rfl⟩
    · simp
    · dsimp only
      interval_cases i <;> decide
  obtain ⟨ok4, ok5⟩ := last_two _ _ _ _ _ _ mask31 mask11 mask151 mask331 mask41 mask61 wide
  have cok := qc ⟨v, hv⟩
  simp only [List.all_eq_true] at cok
  have cres := cok z31 mem31 z11 mem11 z151 mem151 z331 mem331
  rw [if_pos ok4] at cres
  have cs := List.all_eq_true.mp cres _ mem41
  rw [if_pos ok5] at cs
  have ct := List.all_eq_true.mp cs _ mem61
  rw [if_pos wide] at ct
  obtain ⟨nz, inC⟩ := Bool.and_eq_true_iff.mp ct
  obtain ⟨nz31, nz11, nz151, nz331, nz41, nz61⟩ := of_decide_eq_true nz
  change (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) % 5333794774085483583297420 ∈ ca D at inA
  rw [dEq] at inA
  have hbd := bound ⟨u, hu⟩ ⟨v, hv⟩
  have b0 := List.all_eq_true.mp hbd _ inA
  have b1 := List.all_eq_true.mp b0 _ inB
  have hlo := block_bound _ _ _ inC b1
  have coeff : 1 ≡ 444482897840456965274785 + (1523941364024423880942120 + 4267035819268386866637936 + 941257901309202985287780 + 410291905698883352561340 + 3386185064045970905578860) +
      (2484233182450773175782360 + 842178122224023723678540 + 288313231031647761259320 + 5284860877075525018313040) +
      (172057895938241405912820 + 4364013906069941113606980 + 1624864633165114204183320 + 4431400492064978807875500 + 4423146885826986386149080 + 2448299240563828530038160) [MOD 5333794774085483583297420] := by decide
  have twelve : 444482897840456965274785 * m ≡ 4000346080564112687473065 [MOD 5333794774085483583297420] := by
    have h12 : m ≡ 9 [MOD 12] := hm.trans (by decide : 9 = 9 % 12)
    exact ((h12.mul_left' 444482897840456965274785).of_dvd (by decide : 5333794774085483583297420 ∣ 444482897840456965274785 * 12)).trans
      (by decide : 444482897840456965274785 * 9 ≡ 4000346080564112687473065 [MOD 5333794774085483583297420])
  have total : m ≡ 4000346080564112687473065 + (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) +
      (z73.2 + z19.2 + z37.2 + z109.2) +
      (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2) [MOD 5333794774085483583297420] := by
    rw [← one_mul m]
    refine (coeff.mul_right m).trans ?_
    simp only [add_mul]
    exact (((twelve.add (((((wt7 nz7).add (wt5 nz5)).add (wt17 nz17)).add (wt13 nz13)).add (wt241 nz241))).add ((((wt73 nz73).add (wt19 nz19)).add (wt37 nz37)).add (wt109 nz109))).add ((((((wt31 nz31).add (wt11 nz11)).add (wt151 nz151)).add (wt331 nz331)).add (wt41 nz41)).add (wt61 nz61)))
  have rem (n : ℕ) : n % 5333794774085483583297420 ≡ n [MOD 5333794774085483583297420] := Nat.mod_mod _ _
  have congr := (((Nat.ModEq.refl (n := 5333794774085483583297420) 4000346080564112687473065).add
    (rem (z7.2 + z5.2 + z17.2 + z13.2 + z241.2))).add
    (rem (z73.2 + z19.2 + z37.2 + z109.2))).add
    (rem (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2))
  exact (hlo.trans (show _ ≤ m % 5333794774085483583297420 from le_of_eq (congr.trans total.symm))).trans
    (Nat.mod_le m _)

/-- Membership and minimality for the fixed list in the OEIS definition.
The multiplier condition means 3 divides m and m is 1 modulo 4.
For these primes the modular equality means divisibility of m * 2^k - 1. -/
theorem least_fixed :
    IsLeast {m : ℕ | m % 12 = 9 ∧ ∀ k : ℕ, 1 ≤ k →
      (m * 2 ^ k % 7 = 1 ∨ m * 2 ^ k % 5 = 1 ∨ m * 2 ^ k % 17 = 1 ∨ m * 2 ^ k % 13 = 1 ∨ m * 2 ^ k % 241 = 1) ∨
      (m * 2 ^ k % 73 = 1 ∨ m * 2 ^ k % 19 = 1 ∨ m * 2 ^ k % 37 = 1 ∨ m * 2 ^ k % 109 = 1) ∨
      (m * 2 ^ k % 31 = 1 ∨ m * 2 ^ k % 11 = 1 ∨ m * 2 ^ k % 151 = 1 ∨ m * 2 ^ k % 331 = 1 ∨ m * 2 ^ k % 41 = 1 ∨ m * 2 ^ k % 61 = 1)} 104173338506128098489 := by
  refine ⟨⟨by decide, ?_⟩, fun m hm => fixed_minimum m hm.1 hm.2⟩
  intro k _
  have tab : ∀ j : Fin 360,
      (104173338506128098489 * 2 ^ j.val % 7 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 5 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 17 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 13 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 241 = 1) ∨
      (104173338506128098489 * 2 ^ j.val % 73 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 19 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 37 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 109 = 1) ∨
      (104173338506128098489 * 2 ^ j.val % 31 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 11 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 151 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 331 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 41 = 1 ∨ 104173338506128098489 * 2 ^ j.val % 61 = 1) := by decide +kernel
  have cycle (p : ℕ) (hp : 1 < p) (he : 2 ^ 360 % p = 1) :
      104173338506128098489 * 2 ^ k % p = 104173338506128098489 * 2 ^ (k % 360) % p := by
    have hu : 2 ^ 360 ≡ 1 [MOD p] := he.trans (Nat.mod_eq_of_lt hp).symm
    have h : 2 ^ k ≡ 2 ^ (k % 360) [MOD p] := by
      calc
        2 ^ k = 2 ^ (360 * (k / 360) + k % 360) := by rw [Nat.div_add_mod]
        _ = (2 ^ 360) ^ (k / 360) * 2 ^ (k % 360) := by rw [pow_add, pow_mul]
        _ ≡ 1 ^ (k / 360) * 2 ^ (k % 360) [MOD p] := (hu.pow _).mul_right _
        _ = 2 ^ (k % 360) := by simp
    exact h.mul_left _
  rw [cycle 7 (by decide) (by decide +kernel),
      cycle 5 (by decide) (by decide +kernel),
      cycle 17 (by decide) (by decide +kernel),
      cycle 13 (by decide) (by decide +kernel),
      cycle 241 (by decide) (by decide +kernel),
      cycle 73 (by decide) (by decide +kernel),
      cycle 19 (by decide) (by decide +kernel),
      cycle 37 (by decide) (by decide +kernel),
      cycle 109 (by decide) (by decide +kernel),
      cycle 31 (by decide) (by decide +kernel),
      cycle 11 (by decide) (by decide +kernel),
      cycle 151 (by decide) (by decide +kernel),
      cycle 331 (by decide) (by decide +kernel),
      cycle 41 (by decide) (by decide +kernel),
      cycle 61 (by decide) (by decide +kernel)]
  exact tab ⟨_, Nat.mod_lt k (by decide)⟩

/-- None of the listed primes even divides a term in this progression. -/
lemma missing_class (m : ℕ) (hm : m < 7148695169714208807)
    (h3 : 3 ∣ m) (h4 : m % 4 = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ t : ℕ, ∀ p ∈ ({7, 5, 17, 13, 241, 73, 19, 37, 109, 31, 11, 151, 331, 41, 61} : Finset ℕ),
        ¬ p ∣ m * 2 ^ (r + 360 * t) - 1 := by
  let base : Finset ℕ := {7, 5, 17, 13, 241, 73, 19, 37, 109, 31, 11, 151, 331, 41, 61}
  have hole : ∃ r : ℕ, 1 ≤ r ∧ ∀ p ∈ base, m * 2 ^ r % p ≠ 1 := by
    by_contra! h
    have hl : 104173338506128098489 ≤ m := by
      apply least_fixed.2
      refine ⟨by omega, fun k hk => ?_⟩
      simpa only [base, exists_mem_insert, mem_singleton, exists_eq_left, or_assoc]
        using h k hk
    omega
  obtain ⟨r, hr, h⟩ := hole
  have tab : ∀ p ∈ base, 1 < p ∧ 2 ^ 360 % p = 1 := by
    simp only [base, forall_mem_insert, mem_singleton, forall_eq]
    decide +kernel
  refine ⟨r, hr, fun t p hp hd => h p hp ?_⟩
  have hu : 2 ^ 360 ≡ 1 [MOD p] := (tab p hp).2.trans (Nat.mod_eq_of_lt (tab p hp).1).symm
  have hc : m * 2 ^ (r + 360 * t) ≡ m * 2 ^ r [MOD p] := by
    rw [pow_add, pow_mul, ← mul_assoc]
    simpa only [one_pow, mul_one] using (hu.pow t).mul_left (m * 2 ^ r)
  have hm0 : 0 < m := by omega
  have hs : 1 ≤ m * 2 ^ (r + 360 * t) := Nat.mul_pos hm0 (by positivity)
  have ht : 1 ≡ m * 2 ^ (r + 360 * t) [MOD p] := (Nat.modEq_iff_dvd' hs).2 hd
  exact Eq.trans (ht.trans hc).symm (Nat.mod_eq_of_lt (tab p hp).1)

/-- An interval of length d contains at most one hit if no shorter return is possible.
Partition the initial L exponents into L/d such intervals. -/
lemma hits_per_block {m p r d L : ℕ} (hm : 0 < m) (hp : 1 < p)
    (hd : 0 < d) (hdL : d ∣ L)
    (hshort : ∀ j : ℕ, 0 < j → j < d → 2 ^ (360 * j) % p ≠ 1) :
    ((range L).filter fun t => p ∣ m * 2 ^ (r + 360 * t) - 1).card ≤ L / d := by
  let I := (range L).filter fun t => p ∣ m * 2 ^ (r + 360 * t) - 1
  have hit {i : ℕ} (hi : i ∈ I) : m * 2 ^ (r + 360 * i) % p = 1 := by
    have hx : 1 ≤ m * 2 ^ (r + 360 * i) := Nat.mul_pos hm (by positivity)
    exact Eq.trans ((Nat.modEq_iff_dvd' hx).2 (mem_filter.mp hi).2).symm (Nat.mod_eq_of_lt hp)
  have far {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hlt : i < j) : d ≤ j - i := by
    by_contra! h
    apply hshort (j - i) (by omega) h
    have hj' := hit hj
    rw [show r + 360 * j = r + 360 * i + 360 * (j - i) by omega,
        pow_add, ← mul_assoc, Nat.mul_mod, hit hi, one_mul, Nat.mod_mod] at hj'
    exact hj'
  rw [← card_range (L / d)]
  apply card_le_card_of_injOn (fun t => t / d)
  · intro i hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hdL]
    exact mem_range.mp (mem_filter.mp hi).1
  · intro i hi j hj he
    change i / d = j / d at he
    have ai := Nat.div_add_mod i d
    rw [he] at ai
    have aj := Nat.div_add_mod j d
    have mi := Nat.mod_lt i hd
    have mj := Nat.mod_lt j hd
    rcases lt_trichotomy i j with h | h | h
    · have := far hi hj h
      omega
    · exact h
    · have := far hj hi h
      omega

/-- Only count primes that actually meet the block. A prime with no return
before d p contributes at most L / d p of its L places. -/
lemma supplement_cost {m r : ℕ} {S : Finset ℕ} (hm : 0 < m)
    (hS : ∀ p ∈ S, p.Prime)
    (cover : ∀ i : ℕ, ∃ p ∈ S, p ∣ m * 2 ^ (r + 360 * i) - 1)
    (L : ℕ) (d : ℕ → ℕ)
    (periods : ∀ p ∈ S, 0 < d p ∧ d p ∣ L ∧
      ∀ j : ℕ, 0 < j → j < d p → 2 ^ (360 * j) % p ≠ 1) :
    L ≤ ∑ p ∈ S.filter (fun p => ∃ i ∈ range L, p ∣ m * 2 ^ (r + 360 * i) - 1), L / d p := by
  let A := S.filter (fun p => ∃ i ∈ range L, p ∣ m * 2 ^ (r + 360 * i) - 1)
  let I (p : ℕ) := (range L).filter (fun i => p ∣ m * 2 ^ (r + 360 * i) - 1)
  have h : range L ⊆ A.biUnion I := by
    intro i hi
    obtain ⟨p, hp, hd⟩ := cover i
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, i, hi, hd⟩, mem_filter.mpr ⟨hi, hd⟩⟩
  calc
    L = (range L).card := (card_range _).symm
    _ ≤ (A.biUnion I).card := card_le_card h
    _ ≤ ∑ p ∈ A, (I p).card := card_biUnion_le
    _ ≤ ∑ p ∈ A, L / d p := by
      refine sum_le_sum fun p hp => ?_
      have hs := (mem_filter.mp hp).1
      obtain ⟨hd, hdL, hshort⟩ := periods p hs
      exact hits_per_block hm (hS p hs).one_lt hd hdL hshort

/-- Minimize a finite cover. Each surviving member has a private witness. -/
lemma private_witnesses {U : Finset ℕ} {P : ℕ → Prop} {hit : ℕ → ℕ → Prop}
    (cover : ∀ k, P k → ∃ p ∈ U, hit p k) :
    ∃ S ⊆ U, (∀ k, P k → ∃ p ∈ S, hit p k) ∧
      ∀ p ∈ S, ∃ k, P k ∧ hit p k ∧ ∀ q ∈ S, hit q k → q = p := by
  classical
  let C (S : Finset ℕ) := ∀ k, P k → ∃ p ∈ S, hit p k
  let F := U.powerset.filter C
  have hU : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), cover⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image F Finset.card ⟨U, hU⟩
  obtain ⟨hsu, hcov⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hsu
  refine ⟨S, hsub, hcov, fun p hp => ?_⟩
  have he : ¬ C (S.erase p) := by
    intro h
    apply (card_erase_lt_of_mem hp).not_ge
    exact hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub), h⟩)
  unfold C at he
  push Not at he
  obtain ⟨k, hk, hn⟩ := he
  have huniq (q) (hq : q ∈ S) (hh : hit q k) : q = p := by
    by_contra hne
    exact hn q (mem_erase.mpr ⟨hne, hq⟩) hh
  obtain ⟨q, hq, hh⟩ := hcov k hk
  exact ⟨k, hk, huniq q hq hh ▸ hh, huniq⟩

/-- Finite case. It suffices to defeat irredundant supplements to the fixed
list. They must pay the indicated cost in every block of a missing class. -/
def H1 : Prop :=
  ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 1 →
    let base : Finset ℕ := {7, 5, 17, 13, 241, 73, 19, 37, 109, 31, 11, 151, 331, 41, 61}
    let hit (p k : ℕ) := p < m * 2 ^ k - 1 ∧ p ∣ m * 2 ^ k - 1
    let gap (k : ℕ) := 1 ≤ k ∧ ∀ p ∈ base, ¬ hit p k
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∉ base) →
      (∀ p ∈ S, ∃ k, gap k ∧ hit p k ∧ ∀ q ∈ S, hit q k → q = p) →
      (∃ r : ℕ, 1 ≤ r ∧ (∀ t : ℕ, ∀ p ∈ base, ¬ p ∣ m * 2 ^ (r + 360 * t) - 1) ∧
        ∀ (L : ℕ) (d : ℕ → ℕ), (∀ p ∈ S, 0 < d p ∧ d p ∣ L ∧
          ∀ j : ℕ, 0 < j → j < d p → 2 ^ (360 * j) % p ≠ 1) →
        L ≤ ∑ p ∈ S.filter (fun p => ∃ i ∈ range L, p ∣ m * 2 ^ (r + 360 * i) - 1), L / d p) →
      ∃ k, gap k ∧ ∀ p ∈ S, ¬ hit p k

/-- No finite bound on the least prime divisors. -/
def H2 : Prop :=
  ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 1 →
    (∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < (m * 2 ^ k - 1).minFac) →
    ∃ k : ℕ, 1 ≤ k ∧ (m * 2 ^ k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1.H1 := by
  intro hfinite hescape m hm h3 h4 hR
  by_cases hu : ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < (m * 2 ^ k - 1).minFac
  · obtain ⟨k, hk, hp⟩ := hescape m hm h3 h4 hu
    exact (hR.2 k hk).2 hp
  push Not at hu
  obtain ⟨B, hb⟩ := hu
  let base : Finset ℕ := {7, 5, 17, 13, 241, 73, 19, 37, 109, 31, 11, 151, 331, 41, 61}
  let hit (p k : ℕ) := p < m * 2 ^ k - 1 ∧ p ∣ m * 2 ^ k - 1
  let gap (k : ℕ) := 1 ≤ k ∧ ∀ p ∈ base, ¬ hit p k
  let U := (range (B + 1)).filter (fun p => p.Prime ∧ p ∉ base)
  have cover : ∀ k, gap k → ∃ p ∈ U, hit p k := by
    rintro k ⟨hk, hg⟩
    obtain ⟨ht, hn⟩ := hR.2 k hk
    let a := m * 2 ^ k - 1
    have hp : a.minFac.Prime := Nat.minFac_prime ht.ne'
    have hd := Nat.minFac_dvd a
    have hne : a.minFac ≠ a := fun h => hn (h ▸ hp : a.Prime)
    have hh : hit a.minFac k :=
      ⟨lt_of_le_of_ne (Nat.minFac_le (Nat.lt_trans Nat.one_pos ht)) hne, hd⟩
    exact ⟨a.minFac, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb k hk)),
      hp, fun h => hg _ h hh⟩, hh⟩
  obtain ⟨S, hs, hc, hpriv⟩ := private_witnesses cover
  have hS (p) (hp : p ∈ S) : p.Prime ∧ p ∉ base := (mem_filter.mp (hs hp)).2
  obtain ⟨r, hr, hmiss⟩ := missing_class m hm h3 h4
  have hprog (i : ℕ) : ∃ p ∈ S, p ∣ m * 2 ^ (r + 360 * i) - 1 := by
    obtain ⟨p, hp, hhit⟩ := hc (r + 360 * i) ⟨by omega, fun q hq h => hmiss i q hq h.2⟩
    exact ⟨p, hp, hhit.2⟩
  obtain ⟨k, hk, hn⟩ := hfinite m hm h3 h4 S hS hpriv
    ⟨r, hr, hmiss, supplement_cost (by omega) (fun p hp => (hS p hp).1) hprog⟩
  obtain ⟨p, hp, hh⟩ := hc k hk
  exact hn p hp hh

end OMA.R_oeis_a187714_R1_H1_R2
