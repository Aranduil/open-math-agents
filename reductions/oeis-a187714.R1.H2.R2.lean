import OMAReductions.R_oeis_a187714_R1

-- Reduction oeis-a187714.R1.H2.R2 of step oeis-a187714.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a187714_R1_H2_R2
open OMA.S_oeis_a187714 Finset

/-!
# The fifteen-prime cover in A187714

Separate the fixed cover in the sequence definition from the much stronger
minimality conjecture in its comments. The periods fall into three groups
dividing 24, 36 and 60. Over one residue modulo 24 the remaining exponents
form a 3 by 5 grid. The second group covers rows, the third covers columns.
If the grid is covered then every row or every column is covered.

The full-row fibers occupy at most one class modulo six. The same holds for
the full-column fibers. Thus the first five primes must leave holes in at
most two classes modulo six. These constraints concern the entire exponent
range, without checking multipliers one by one.

Each active prime p contributes wₚ · m modulo M, where M is six times
the product of the fifteen primes. The coefficient wₚ is 1 modulo p
and 0 modulo all other factors, including 6. The analogous coefficient
for 6 handles the condition m ≡ 3 mod 6. The sum of the coefficients
is checked to be 1 modulo M. All table comparisons use kernel reduction.

Theorem `least_fixed` settles the minimum for this particular cover,
including the positive witness. The two hypotheses at the end concern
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
in a congruence modulo six times the product of all fifteen primes. -/
lemma column (m p d w n t r s a : ℕ)
    (hd : 0 < d) (hp : 1 < p) (hpow : 2 ^ d % p = 1)
    (hw : 2666897387042741791648710 ∣ w * p)
    (ht : 0 < t)
    (he : ∀ i j : ℕ, (r + s*i) % d = (r + s*j) % d ↔ i % t = j % t)
    (bits : ∀ j : Fin t, ∀ i : Fin n,
      (((2 ^ n - 1) / (2 ^ t - 1) * 2 ^ j.val : ℕ).testBit i.val = true ↔ i.val % t = j.val))
    (ha : ∀ k : ℕ, m * 2 ^ k % p = 1 ↔ k % d = a) :
    let opts : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) :=
      fun (n t r s d w : ℕ) => (0, 0) ::
      (List.range t).map (fun j =>
        ((2 ^ n - 1) / (2 ^ t - 1) * 2 ^ j,
          w * 2 ^ (d - (r + s*j) % d) % 2666897387042741791648710))
    ∃ z ∈ opts n t r s d w,
      (∀ i < n, z.1.testBit i = true ↔ (r + s*i) % d = a) ∧
      (z.1 ≠ 0 → w * m ≡ z.2 [MOD 2666897387042741791648710]) := by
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
      let v := (s + t.1) % 2666897387042741791648710
      decide (7148695169714208807 ≤ v ∧ v + (t.2.1 - t.1) < 2666897387042741791648710) ||
        t.2.2.all (fun z => decide (7148695169714208807 ≤ (s + z) % 2666897387042741791648710))) = true) :
    7148695169714208807 ≤ (s + c) % 2666897387042741791648710 := by
  obtain ⟨⟨l,u,xs⟩, ht, hx⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
  have hv := List.all_eq_true.mp h _ ht
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
  rcases hv with h | h
  · rw [show s + c = (s + l) + (c - l) by omega,
        ← Nat.mod_add_mod, Nat.mod_eq_of_lt (show
          (s+l) % 2666897387042741791648710 + (c-l) < 2666897387042741791648710 by omega)]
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
          w * 2 ^ (d - (r + s*j) % d) % 2666897387042741791648710))
    (((opts 24 3 0 1 3 1523941364024423880942120).all fun z7 =>
      (opts 24 4 0 1 4 1600138432225645074989226).all fun z5 =>
      (opts 24 8 0 1 8 941257901309202985287780).all fun z17 =>
      (opts 24 12 0 1 12 410291905698883352561340).all fun z13 =>
      (opts 24 24 0 1 24 719287677003229113930150).all fun z241 =>
      let D := ((z7.1 ||| z5.1 ||| z17.1 ||| z13.1 ||| z241.1) ^^^ 16777215) % 16777216
      let P := (D ||| (D >>> 6) ||| (D >>> 12) ||| (D >>> 18)) % 64
      let Q := P &&& (P - 1)
      if Q &&& (Q - 1) = 0 then
        decide (z7.1 ≠ 0 ∧ z5.1 ≠ 0 ∧ z17.1 ≠ 0 ∧ z13.1 ≠ 0 ∧ z241.1 ≠ 0 ∧
          D ∈ ([1331525, 4527185, 2663050, 9054370, 5326100, 10652200] : List ℕ) ∧
          (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) % 2666897387042741791648710 ∈ ca D)
      else true) = true) ∧
    (∀ j : Fin 6,
    ((opts 6 3 j.val 6 9 2484233182450773175782360).all fun z73 =>
      (opts 6 3 j.val 6 18 842178122224023723678540).all fun z19 =>
      (opts 6 6 j.val 6 36 288313231031647761259320).all fun z37 =>
      (opts 6 6 j.val 6 36 2617963490032783226664330).all fun z109 =>
      if (z73.1 ||| z19.1 ||| z37.1 ||| z109.1) % 64 = 63 then
        decide (z73.1 ≠ 0 ∧ z19.1 ≠ 0 ∧ z37.1 ≠ 0 ∧ z109.1 ≠ 0 ∧
          (z73.2 + z19.2 + z37.2 + z109.2) % 2666897387042741791648710 ∈ cb j.val)
      else true) = true) ∧
    (∀ j : Fin 6,
    ((opts 10 5 j.val 6 5 172057895938241405912820).all fun z31 =>
      (opts 10 5 j.val 6 10 1697116519027199321958270).all fun z11 =>
      (opts 10 5 j.val 6 15 1624864633165114204183320).all fun z151 =>
      (opts 10 5 j.val 6 30 1764503105022237016226790).all fun z331 =>
      let top := z31.1 ||| z11.1 ||| z151.1 ||| z331.1
      if (top % 32) ∈ ([15, 23, 27, 29, 30] : List ℕ) then
      (opts 10 10 j.val 6 20 1756249498784244594500370).all fun z41 =>
      if (top ||| z41.1) ≠ top then
      (opts 10 10 j.val 6 60 2448299240563828530038160).all fun z61 =>
      if (z31.1 ||| z11.1 ||| z151.1 ||| z331.1 ||| z41.1 ||| z61.1) % 1024 = 1023 then
        let v := (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2) % 2666897387042741791648710
        decide (z31.1 ≠ 0 ∧ z11.1 ≠ 0 ∧ z151.1 ≠ 0 ∧ z331.1 ≠ 0 ∧ z41.1 ≠ 0 ∧ z61.1 ≠ 0) &&
          (cc j.val).any (fun t => decide (t.1 ≤ v ∧ v ≤ t.2.1) && t.2.2.contains v)
      else true
      else true
      else true) = true) ∧
    (∀ i j : Fin 6,
    ((ca (266305 * (2 ^ i.val + 2 ^ j.val))).all fun a =>
      (cb i.val).all fun b =>
      (cc j.val).all fun t =>
        let s := 1333448693521370895824355 + a + b
        let v := (s + t.1) % 2666897387042741791648710
        decide (7148695169714208807 ≤ v ∧ v + (t.2.1 - t.1) < 2666897387042741791648710) ||
          t.2.2.all (fun c => decide (7148695169714208807 ≤ (s + c) % 2666897387042741791648710))) = true) := by
  let ca : ℕ → List ℕ := (fun j : ℕ =>
    if j = 1331525 then
      [21342217822155381476028, 57093794667286296014568, 167573177231847710353272, 987105471663581153283642,
       1365901940617944414465792, 1836110284486132602232758, 2077007814180705193051968, 2250528142470784564539162]
    else if j = 4527185 then
      [85368871288621525904112, 129812988386294074565748, 228375178669145184058272, 307339095594595397261742,
       670292708927390841413088, 1001420408754912883210518, 1281524499611582821485858, 2010646363859046825633612]
    else if j = 2663050 then
      [10671108911077690738014, 28546897333643148007284, 83786588615923855176636, 682950970308972207232896,
       1038503907090352596525984, 1827001429353161472466176, 2251503835764437196940734, 2458712764756763178093936]
    else if j = 9054370 then
      [42684435644310762952056, 64906494193147037282874, 114187589334572592029136, 335146354463695420706544,
       1005323181929523412816806, 1487118241318668594455226, 1834158897898827337429614, 1974210943327162306567284]
    else if j = 5326100 then
      [14273448666821574003642, 41893294307961927588318, 341475485154486103616448, 519251953545176298262992,
       913500714676580736233088, 1229356382378381589046968, 1338784247976909741193362, 2459200611403589494294722]
    else if j = 10652200 then
      [170737742577243051808224, 259625976772588149131496, 456750357338290368116544, 614678191189190794523484,
       1340585417854781682826176, 1354395340675351859618514, 2002840817509825766421036, 2563048999223165642971716]
    else [])
  let cb : ℕ → List ℕ := (fun j : ℕ =>
    if j = 0 then
      [290177847169978086749430, 467397906611449646422590, 577594765662617662909950, 831965880423196423244340,
       1329240077064937516058580, 1429788703748069020926570, 1799124774210146041989330, 2104282959831281673413970,
       2296398970851887134803570, 2397545933831005486639110, 2569997896622146802071260, 2574765993272477046312270]
    else if j = 1 then
      [415982940211598211622170, 664620038532468758029290, 1284998948311073401035630, 1478537617106359939199070,
       1567147646827095719035650, 1622246076352679727279330, 2048343045395405406287640, 2233011080626443916819020,
       2385590173437011732531340, 2481648178947314463226140, 2532221660436873639143910, 2620831690157609418980490]
    else if j = 2 then
      [1024171522697702703143820, 1116505540313221958409510, 1192795086718505866265670, 1240824089473657231613070,
       1541440163627170001635440, 1665758712787605274839000, 1975948167676907596342170, 2072717502074550865423890,
       2117022516934918755342180, 2144571731697710759464020, 2599559523739807715396310, 2643864538600175605314600]
    else if j = 3 then
      [512085761348851351571910, 770720081813585000817720, 832879356393802637419500, 1058511258467459377671090,
       1072285865848855379732010, 1321932269300087802657300, 1891701463677981875029110, 1929846236880623828957190,
       1953860738258199511630890, 2321422777359824693995440, 2369807444558646328536300, 2633228455391274753522510]
    else if j = 4 then
      [385360040906792500408860, 416439678196901318709750, 660966134650043901328650, 1160711388679912346997720,
       1184903722279323164268150, 1589491574195796571610310, 1862704322755100584659900, 1869591626445798585690360,
       2279299425360361833338910, 2298371811961682810302950, 2310379062650470651639800, 2650062921217008272585610]
    else if j = 5 then
      [192680020453396250204430, 580355694339956173498860, 931352161377550292329950, 934795813222899292845180,
       1155189531325235325819900, 1541668532619821555179230, 1663931760846392846488680, 1925900554661032477958430,
       2128194480619269181629510, 2473098406201551812493810, 2482634599502212300975830, 2658480154129875032117160]
    else [])
  let cc : ℕ → List (ℕ × ℕ × List ℕ) := (fun j : ℕ =>
    if j = 0 then [
     (11956672267309027723920, 189080313482487148929480, [11956672267309027723920, 32633747030053823540250, 37956908396628849455100, 49451031149042493816300, 56842244770302345375840, 91636676373219171729990, 103601730634320436875630, 107150204711413478880720, 133928950140929222410950, 140994014847958396269600, 148791200464495015872900, 166622329502270515839420, 183906870359058956715060, 186966795799915201889910, 189080313482487148929480]),
     (204141277847341238550510, 416445515185772737891590, [204141277847341238550510, 249403229537966561382780, 266646799905825345895980, 288395445680125482928320, 316004138380564570435590, 322958482963371638428500, 323801323997101190038890, 335036395328958559563600, 338597117057357701449270, 358343455284469887878100, 365895091815597056925030, 388699488973990324919880, 395623464752160683069850, 408984438123001912959060, 416445515185772737891590]),
     (416623291385463274768110, 535899295979486428156440, [416623291385463274768110, 424420477001999894371410, 430648470506678565430380, 444402700671259001757540, 448171613764847361878580, 470413231789938727672200, 478200122417115443092020, 493936657700575323283140, 497968606495977812594490, 509899059850166606425260, 511446434828180982347490, 514302776522849213455920, 530952513800543407421940, 535175543549673803035350, 535899295979486428156440]),
     (564243099708616959638280, 763201696983858232065420, [564243099708616959638280, 570760647891244859354670, 578557833507781478957970, 587550159664128287952780, 591350976225758620148550, 598540057177040586344100, 630771185897761311432120, 641147968956889070864460, 664036416355948191011820, 665117650134852340367760, 668927378242684797853890, 707765892673787486985810, 729803184490681370454840, 741375504878535140269110, 763201696983858232065420]),
     (765227025107777774330880, 897711658339636262858190, [765227025107777774330880, 765465066236158472050230, 770575577085918862884990, 791448344112743452464420, 805761906439870786002870, 814103741527502546527680, 820900870546229217129840, 840755640197574602510100, 842221731883803949884570, 863461080002241771067290, 874690810950704670033930, 885527695408441600351200, 891975351807493110909570, 892528242000010271057220, 897711658339636262858190]),
     (907718091062711554552290, 1012913096243313003385920, [907718091062711554552290, 912609052949448161394360, 917339053489639816651980, 920642902257473218400850, 947191493223191016489780, 957471710986400715577290, 963706828422506545458900, 970000240732212442940460, 970376640128425307499540, 971006278256608312405050, 975038227052010801716400, 981229971680675341907100, 983008665024127685012160, 985611272344789961537940, 1012913096243313003385920]),
     (1019983534618458063249960, 1245629517269717321438970, [1019983534618458063249960, 1022924789141111986308270, 1030009207599773660594790, 1063806629345630101929270, 1064010871716371387450460, 1065972282476512815896310, 1072721781872242437024180, 1081577387781981473589570, 1090370855684102274759750, 1102450154808806063169000, 1110770357580389478950250, 1116962360103079723039170, 1205019331132379834760780, 1217477844652301459949540, 1245629517269717321438970]),
     (1245821648381431991431380, 1370148227676997251081690, [1245821648381431991431380, 1260126087191236606567590, 1264441572887060836970520, 1268936577225228649753470, 1273408926555513048428400, 1296715986511024376742900, 1298285383023605754359400, 1312683966729454974962580, 1314245166629126735402490, 1317825260753607591632010, 1337954872360122856495110, 1346169064482738123113850, 1348808203912372890902670, 1349275460650172661502260, 1370148227676997251081690]),
     (1394581926401253069466350, 1461649216005364124160240, [1394581926401253069466350, 1395654045922493841559530, 1396152856826456519492520, 1411189602051781732255530, 1419662781715816873012050, 1423791918331532316842730, 1424261113779224005611690, 1431589103948068936446030, 1433550514708210364891880, 1437871665939115524649350, 1441892349795842125416690, 1448701005839143198301250, 1449443986326969294463620, 1460078285580160674134070, 1461649216005364124160240]),
     (1464969247466897280976140, 1613399880613129540426950, [1464969247466897280976140, 1480249851139018996518300, 1488422089309291205615910, 1491249688270581349956300, 1492092228865904441081670, 1516067022939955665040680, 1521944668599455640919470, 1523818327444979065068660, 1549791402428275426146090, 1555983147056939966336790, 1568006353918226827790640, 1573914659561110632857910, 1598802041864138491008720, 1606599227480675110612020, 1613399880613129540426950]),
     (1633502713097134432458360, 1915051997359711278497520, [1633502713097134432458360, 1656330563158246098019260, 1666997689905890323338630, 1677203330185070687598690, 1723441634058418971455850, 1740481528083496330507830, 1744841527839775646042580, 1747855719823146003325710, 1749970822033640069949540, 1752476272754057035392480, 1772798972533158195995460, 1859015433484027707265650, 1866605361146575854984270, 1913569089381335232005250, 1915051997359711278497520]),
     (1915491651616102504673820, 2055003026515283620947990, [1915491651616102504673820, 1917605169298674451713390, 1923561379288637515332360, 1927208065942532353232070, 1948513051343905639074300, 1978192238721876575219640, 1981759363754971178329770, 1996157947460820398932950, 1999014289155488630041380, 2001061200356592317883030, 2014009410522813243742020, 2027555482043838484914540, 2042353214251943775223860, 2048024928591351694904010, 2055003026515283620947990]),
     (2055334891329634211903970, 2238423915666353909209170, [2055334891329634211903970, 2082106779856277310012240, 2088559809923444706576000, 2089112700115961866723650, 2089903965472813929615540, 2098571502821243689498350, 2102979546883101899591670, 2110776732499638519194970, 2119258083500215886450040, 2146258983485815691640420, 2152494100921921521522030, 2169808506870391567416600, 2172927556487446304541450, 2222461513516762626067050, 2238423915666353909209170]),
     (2248466142666221894477880, 2397452234058872100637800, [2248466142666221894477880, 2252798144215786363513590, 2276074835366660981985150, 2287647991876727150367060, 2294786298174229902227640, 2308520758903551739946490, 2324723997409904694379230, 2327064912993227889128010, 2341571194545568586652870, 2348770185960086736469440, 2358035312942371361876850, 2380264881022396614281490, 2392561272172135493795730, 2397012579802480874461500, 2397452234058872100637800]),
     (2402134260867104704616130, 2556271617372886289202690, [2402134260867104704616130, 2409931446483641324219430, 2426227945400876007843270, 2429242137384246365126400, 2448110355275539258526040, 2455924201271580157520220, 2458039303482074224144050, 2494869841139557350025830, 2499100432902106165668900, 2508589726852249905110610, 2519973199928930755248330, 2534119558272420297911550, 2548518141978269518514730, 2552945414098141199649330, 2556271617372886289202690]),
     (2564068802989422908805990, 2663136927017087638776750, [2564068802989422908805990, 2576861945707400049996570, 2581083286507179674932530, 2592737314942408115158950, 2595481870213028895535710, 2606446988189326380674940, 2626658938438530500712480, 2627319755216150970254370, 2634466974373726429594020, 2642264159990263049197320, 2648541056446228708046100, 2650436488504779100223370, 2655339741400551019173450, 2661814165284973460320650, 2663136927017087638776750])] else
    if j = 1 then [
     (5978336133654513861960, 167518197664479279781800, [5978336133654513861960, 18978454198314424727550, 24725515574521246908150, 28421122385151172687920, 53575102355706739440360, 70497007423979198134800, 74395600232247507936450, 83311164751135257919710, 91953435179529478357530, 94540156741243574464740, 124701614768983280691390, 133323399952912672947990, 144197722840062741464160, 161479241481685819214250, 167518197664479279781800]),
     (179171727642234943939050, 293775079832064143976390, [179171727642234943939050, 194349744486995162459940, 204492219061500956479530, 215324235253339282715190, 222201350335629500878770, 224085806882423680939290, 235206615894969363836100, 239100061208557721546010, 246968328850287661641570, 254949529925083303212630, 257151388261424606727960, 265476256900271703710970, 267949647989743214078220, 282121549854308479819140, 293775079832064143976390]),
     (299270028588520293172050, 456304526474724080697180, [299270028588520293172050, 315385592948880655716060, 320573984478444535432230, 332018208177974095505910, 332558825067426170183880, 364901592245340685227420, 381600848491929116032710, 382613512553888887165440, 395724172056371726232210, 407051870763751273263840, 410450435273114608564920, 420377820098787301255050, 442763847704220800175600, 446264121000005135528610, 456304526474724080697180]),
     (458669526744819908325990, 602509665566189917380390, [458669526744819908325990, 473595746611595508244890, 481853414211253272729450, 485000120366106221470230, 485188320064212653749770, 487519113526005400858200, 490614985840337670953550, 491504332512063842506080, 492805636172394980768970, 506456548121656501692960, 509991767309229031624980, 532005435858185693725230, 536360890936121218512090, 551225077404403031584500, 602509665566189917380390]),
     (608738922326150729974770, 745624844135290674978150, [608738922326150729974770, 622910824190715995715690, 632220786443530418485260, 636704463277756524214200, 648357993255512188371450, 649142691511802877179700, 656341983364727487481290, 674637730325086330751130, 698076428413228259746260, 716775257354105182445940, 724721993163484647231810, 730824608002682062080120, 732484623733448640488070, 740124925569509498259150, 745624844135290674978150]),
     (758033511469977832520340, 974256525671952819537150, [758033511469977832520340, 761909163722489532534330, 784003176959113413895320, 799401020932069245504360, 803299613740337555306010, 816751356548567216229180, 828165281579123049009630, 872420763919887823021290, 874985411016820034974770, 876238136377028517696240, 886399486266579097997730, 957525998679855639248760, 957745825808051252336910, 961780689644318757666180, 974256525671952819537150]),
     (989096119360938287609820, 1174385092980043368234720, [989096119360938287609820, 999507144577744315020690, 1007004705261406621871010, 1013777741021919242457270, 1021176607125971887611930, 1041053389928138655006120, 1044279904961722353288000, 1044951982736406964807770, 1059629041750107943225020, 1073129491742907845820210, 1084904253435195783708300, 1124233071333110947238940, 1143823995938363575183530, 1147393149087114951113820, 1174385092980043368234720]),
     (1198506289901240437230750, 1400413168591835507029830, [1198506289901240437230750, 1198726117029436050318900, 1214621068692123182563200, 1224055177637769629263020, 1227962100635790078760110, 1249550216451053082834450, 1303223494094663190337470, 1313329469219265250356240, 1317233487186863214797010, 1321132079995131524598660, 1324270528223114354023050, 1349765567036397807594480, 1379267031707980481689350, 1385249558838531114262170, 1400413168591835507029830]),
     (1426932091421328496769310, 1622727610275261635303340, [1426932091421328496769310, 1435519332445041515099610, 1491450762711653181042150, 1495349355519921490843800, 1502747252050049746548990, 1516396239429169424286870, 1531260425897451237359280, 1541671451114257264770150, 1541760339214102533208410, 1545658932022370843010060, 1582432996769359802121600, 1589171910935461386998100, 1601036465296207797342030, 1618829017466993325501690, 1622727610275261635303340]),
     (1629124181634250205898630, 1812184549014571253613000, [1629124181634250205898630, 1667912382642713294751300, 1687331639858264639317260, 1704136445960638465958910, 1716181226639450131849470, 1718736482064330327266850, 1736329646741306288825790, 1754559559463272870766640, 1765179233522491781358000, 1770794098996723230841320, 1779436369425117451279140, 1782304522691189027253450, 1787307739052726673100500, 1793770144650107505024780, 1812184549014571253613000]),
     (1818951832649675052026880, 2002426129701432324071910, [1818951832649675052026880, 1844911088091926888978490, 1848453297321257726121750, 1865352008194185946788990, 1866434834759627303772510, 1874237387412361632619140, 1878634121363422033204230, 1888833872311565635299480, 1891929873572910757343940, 1956263452156229556543840, 1963511737116989199108150, 1967916982133985220701090, 1990571276835934263525600, 1992361323898174691640360, 2002426129701432324071910]),
     (2006533225762739957381280, 2077659738176016498632310, [2006533225762739957381280, 2007852795477557341275690, 2018522807359869521365200, 2030739656721997430557530, 2031275716482617816604120, 2039043494547261761952120, 2043280084379279332330380, 2045344652687137054245720, 2045579250410982898630200, 2049243245495405364047370, 2052384526490928658149030, 2054394868419291958532700, 2057799196440942494974980, 2063487836311451232891390, 2077659738176016498632310]),
     (2079494807954323116365190, 2292251278170708121681050, [2079494807954323116365190, 2094421027821098716284090, 2108344394735508608897400, 2111440267049840878992750, 2120406023301926212253310, 2140148633827935666037830, 2166947538474316057493670, 2172050358613906239623700, 2195169510550580381552280, 2203689457563119061078270, 2207376553432943897487210, 2262956410263384749457180, 2266751374094658823316490, 2290233238212038511826980, 2292251278170708121681050]),
     (2297052726492637072440390, 2452660651354547850428940, [2297052726492637072440390, 2324328375398856484989240, 2331527667251781095290830, 2333979293699667054765870, 2357461157817046743276360, 2360950206779012706298350, 2361116139186188001776340, 2378005043579351829186180, 2382734444931992740573530, 2384938466962921845620190, 2388837059771190155421840, 2409695743982331656585370, 2419912471765094048095080, 2444679450279752208857880, 2452660651354547850428940]),
     (2459847765629264077581150, 2587743556947495848379660, [2459847765629264077581150, 2471486111204701386816930, 2487709072973146765797600, 2495810692226323243013970, 2496981150017984840388360, 2504234290794155189150790, 2512466349992556576762780, 2523581134032569202965100, 2529729329607438642722220, 2534515823954923248132420, 2538414416763191557934070, 2546562666221808899745990, 2562468345262408007896380, 2580883614091149570837270, 2587743556947495848379660]),
     (2593435293485836273448520, 2665017157029914715212730, [2593435293485836273448520, 2600508472657581044780130, 2607707764510505655081720, 2609921400570441495649020, 2611584502207814040425700, 2615483095016082350227350, 2621879666375070920822640, 2623990336774960733290620, 2629817350992574953403830, 2631189628627885343592210, 2647108571129446380951540, 2658666937773760445936040, 2661118564221646405411080, 2664355776163857625984680, 2665017157029914715212730])] else
    if j = 2 then [
     (2989168066827256930980, 182450796122670342613710, [2989168066827256930980, 14210561192575586343960, 26787551177853369720180, 35248503711989599067400, 47270078370621787232370, 72098861420031370732080, 83759098832239639890900, 97174872243497581229970, 117603307947484681918050, 128575694130712303363980, 133974823994871607039110, 141060774927154239909570, 157692796474440327858030, 166279412533713085091940, 182450796122670342613710]),
     (191306756276944443582720, 358387628677052591222970, [191306756276944443582720, 203525935381875636631920, 205225217636557304282460, 221381923852110400087800, 228152263237362040348590, 243759556763002700429100, 245752166256031921253040, 253228274060828250846480, 254995883654614515812490, 275612538702201515792250, 316110393221765209242630, 318352231638878262107100, 324571345755901438589850, 349038214206614129873130, 358387628677052591222970]),
     (365412304001341031040060, 573696574543557475556910, [365412304001341031040060, 379016755734988916260170, 392001588479556706947660, 399700510466034622752180, 408375678274283608114590, 438119068188514258848120, 478762999339927819624380, 480890344822159378833090, 494548059680469143804910, 520526694964069327503060, 522139952480861176644000, 529814520875053971612510, 542452126717597891854150, 562116535666555473619470, 573696574543557475556910]),
     (587192546490021684117360, 843665819929132319658630, [587192546490021684117360, 599363058514718025159450, 607310534346061591281600, 612027588818884814631510, 656664734609632625178120, 660566039997565762299330, 674882783518198903797240, 747674677759960745421900, 765630212948725618679640, 772829466011185421505030, 791216498384679901060800, 794585955467730693499050, 811363805137630817651670, 833956191321356647375650, 843665819929132319658630]),
     (877279779731636435383320, 1003266612881369978690640, [877279779731636435383320, 882589616761245890679000, 885397049498361615420660, 889718184712558725639570, 893653869526363336550250, 896885072325053752512390, 906092274507285626806500, 909475916324837526013440, 937118693706180816309570, 944416936155782817649740, 945964936786455378671970, 978131726078114778271920, 995285638417967131762800, 996180661949087345820180, 1003266612881369978690640]),
     (1009261403679934760682600, 1178730578908523371638180, [1009261403679934760682600, 1015637858241308908302060, 1019521747273630880976060, 1021640042189639666165190, 1022672326343568527122860, 1022789625205491449315100, 1027197434209645979266350, 1028899598220471247487490, 1054172197367754304448700, 1086025179306953119811850, 1097584755275290190776140, 1131478205131692374728590, 1145116619106019255913490, 1162164187699428242494620, 1178730578908523371638180]),
     (1180558069593094000888170, 1296717646742918136724260, [1180558069593094000888170, 1189002521789675914593090, 1194418529885595077710920, 1209956235882547024047540, 1222339725139876104428940, 1226330325677273925214470, 1243854536486573382898800, 1248490575008992420194180, 1256233174996278288381390, 1261790567016284601482550, 1264864664803719321361110, 1267257911977461624066210, 1281234172631204003948190, 1293871778473747924189830, 1296717646742918136724260]),
     (1303853882255252827540860, 1395799500905862536170050, [1303853882255252827540860, 1304960700285220747824510, 1305792251103907020212850, 1310939833187535460411320, 1311995168387480366645310, 1323554285564723190475770, 1329333468886880222968020, 1330559282110823202705540, 1332177888081928812992340, 1342937920620528108188130, 1345811451308631519278430, 1370646493637494649792580, 1375104275896938524784210, 1379425411111135635003120, 1395799500905862536170050]),
     (1400110393497827232298350, 1499457797610357943577310, [1400110393497827232298350, 1414188314262213805431480, 1423034557342488367793880, 1435694803052121374064120, 1441110811148040537181950, 1444549368689185646263740, 1445491596962582736294000, 1452998724125649756597360, 1456932857946514726645140, 1460923458483912547430670, 1466186821971506747679840, 1480336233437402967812550, 1483083707815631042410380, 1493735685760593163540470, 1499457797610357943577310]),
     (1524249117767335453840710, 1637818154684446260811740, [1524249117767335453840710, 1531310779549556758940460, 1543637603570764546451880, 1556580754021373463588660, 1562783456893780849987350, 1570246566827168649946800, 1574375400626997532189080, 1575948753704424006559470, 1576042853553477222699240, 1578756186441539731301130, 1579851511607568386208840, 1599451411450463742686970, 1601629138989431505080400, 1634703526304465854514550, 1637818154684446260811740]),
     (1644904105616728893682200, 1812321606425396521992810, [1644904105616728893682200, 1657627690149126990010080, 1661619685203734639565000, 1670767558683914061199920, 1695809690103113219440260, 1699691005388095216068390, 1703511156306125644953930, 1706261115589016233313430, 1714403275382615662091520, 1735098500391539673477360, 1747531334310932420329170, 1769659075481314807335000, 1770941399029780913311740, 1776648436654660444823220, 1812321606425396521992810]),
     (1820576956357347305592930, 2023082209375361136669030, [1820576956357347305592930, 1833202265810243053334700, 1836951046152074206759860, 1840337564032330517052990, 1844036997084356839630320, 1855924684889574378228240, 1870013439392824818734460, 1905360691490552683416120, 1932701838471991114439730, 1947429743839265935204410, 1958223801746897437241580, 1985060440568702490993090, 1992065437114802503222860, 1995583957632928072835880, 2023082209375361136669030]),
     (2026073472940636452955440, 2192816934553536059457780, [2026073472940636452955440, 2033655277817288649339270, 2046914739232035144209010, 2051208359743891653374160, 2079174074877197486345430, 2084822319546395769098850, 2091646813235955607967790, 2104284419078499528209430, 2104328863128422162428560, 2133966926169474794495370, 2142863202254867558575200, 2148010784338495998773670, 2185516916501690128803810, 2191539306841095961749090, 2192816934553536059457780]),
     (2201613516892024040237250, 2365192611677096512270050, [2201613516892024040237250, 2224600954866965409451080, 2255904237567334340313600, 2257675342181999758885230, 2266124697618463869218850, 2266666110901184547710610, 2272765754203081912426470, 2315204562079865495378430, 2317407184588363506174900, 2334661758372087057860310, 2337375091260149566462200, 2348818521882369611103120, 2358070316269073577848040, 2359640956766835224898870, 2365192611677096512270050]),
     (2372278562609379145140510, 2513923796910877248973530, [2372278562609379145140510, 2373196097498532454006950, 2380659207431920253966400, 2389168827046291335320730, 2393651705172334001951010, 2403523010435338728843270, 2416922462758528924571190, 2435293422302930426363490, 2437136970237842844567960, 2466824380568700307482600, 2479574332606724956664880, 2481975056767689432044550, 2499212527147261443469770, 2500438340371204423207290, 2513923796910877248973530]),
     (2524815915987367266111120, 2665957272036328253430720, [2524815915987367266111120, 2525917927002831818634450, 2538296565512536724117040, 2563372576336002934614930, 2569191749123721589232820, 2581354039634532517331340, 2585565838918448490399750, 2602655901902966674791390, 2606730026632275345697350, 2623890500566945681242990, 2633702929850161418214420, 2641190241029412070938030, 2648357369017658372526270, 2649043507835313567620460, 2665957272036328253430720])] else
    if j = 3 then [
     (1494584033413628465490, 126614137030414125423240, [1494584033413628465490, 7105280596287793171980, 13393775588926684860090, 17624251855994799533700, 36049430710015685366040, 41879549416119819945450, 64287847065356151681990, 83139706266856542545970, 95653378138472221791360, 101762967690937818315960, 102612608818278652141230, 110690961926055200043900, 121879778381501350214550, 122876083128015960626520, 126614137030414125423240]),
     (159176115819439131053550, 395608249192339950530400, [159176115819439131053550, 182706152000670515520030, 196000794239778353473830, 199850255233017311376090, 219059534094257129424060, 239381499669963909812190, 260263347482034663751530, 261069976240430588322000, 293596273245010842058680, 303655267173030795640800, 328332367304816312589060, 337441391759099451898620, 373837338879980372710950, 382815106474362809339820, 395608249192339950530400]),
     (438639889865818217691660, 511394812602745724657550, [438639889865818217691660, 441294808380622945339500, 442698524749180807710330, 453046137253642813403250, 454737958162418763006720, 472208468077891408824870, 489065863039057389135960, 497642819208983565881400, 498090330974543672910090, 501633306440684989345320, 504630701839967380341300, 507818929120654454151030, 509760873636815440488030, 511336163171784263561430, 511394812602745724657550]),
     (527086098683877152224350, 666088944040964406496170, [527086098683877152224350, 548792377637645095388070, 581082093849714121247310, 589365289454261685819090, 597209264942797538855460, 604978117941273512023770, 611169862569938052214470, 621927268243286691449400, 624245287504496210097090, 648358823371459068362130, 651926941127626413770430, 655469916593767730205660, 664666734443440111484010, 665279641055411601352770, 666088944040964406496170]),
     (685323246818747324896290, 785123283413584324973400, [685323246818747324896290, 689712705555567817501560, 707094157131106902715740, 711517278671244183896940, 717847401526060687032060, 722274684344592823131870, 722745798481291368147000, 726499362062824878298680, 728466428973257363322570, 733093410985753373839920, 741541853907815521205190, 765655389774778379470230, 771818801785382273225940, 778290377010686731794330, 785123283413584324973400]),
     (787187700313498766094540, 888324218327330222411610, [787187700313498766094540, 788021426776738611349620, 789925755803784193104420, 800814569494715752540200, 818909077342223130405870, 822452052808364446841100, 828813845074563495005040, 830809842601867319782500, 835383779341957030599960, 847904845051556609720130, 857201637691307831045760, 867549250195769836738680, 884829537740657403667500, 885470699514890456655870, 888324218327330222411610]),
     (916601132905121526667350, 1112300477433482704725540, [916601132905121526667350, 918475523076037103379930, 922018498542178419815160, 927962342444787189114120, 935006719696412409367230, 952680345745276341708060, 979111900873448718620790, 996032718557401251611430, 997791978816464036417940, 1013036736470318226477720, 1025604179871945826687080, 1052164431564211081214280, 1071431601127433779287600, 1096408467276768029728890, 1112300477433482704725540]),
     (1127952118783667170156800, 1324521753917656783810230, [1127952118783667170156800, 1158703592294181753087450, 1168687545630074783231100, 1174409260941184805551560, 1179035158134536788924020, 1190329603715960126983200, 1218568485118921422283980, 1233412190284350153741300, 1239787166303362478332440, 1262407957993683633055560, 1269148282756268362058520, 1284595874561860794616410, 1290677019817266258665670, 1316851464925080709107210, 1324521753917656783810230]),
     (1332978636018164126715360, 1512642507859897191435840, [1332978636018164126715360, 1357083732706681789440540, 1382036129643119686439340, 1392250347495113236783380, 1400436105518806699343910, 1403979080984948015779140, 1412295091758591059753370, 1424674091582706067131210, 1447524825140051915998650, 1460946635348678153730600, 1471254962872471653720480, 1491503890132253500445670, 1495734366399321615119280, 1507967800624677960760920, 1512642507859897191435840]),
     (1522957071388865353954440, 1750426789182049219512180, [1522957071388865353954440, 1537636532658512699881650, 1573893865932450585240900, 1580722723361605467726810, 1598355953958897881630610, 1604674756880169841751430, 1614506961354648632634090, 1620296980793149633602810, 1633130222778729908404080, 1639462487930813303140110, 1663731713520153776974020, 1719863426526963606576870, 1730741671255236242573880, 1739130596090186304650190, 1750426789182049219512180]),
     (1755281603485937055653670, 1946613856360007858431590, [1755281603485937055653670, 1778307785877650258644140, 1780275628284552564099480, 1781891229683897772080550, 1802008040374461303979140, 1806431161914598585160340, 1844268714616190728906950, 1847047410626193885457530, 1847898492631606519568100, 1876461283174847455730280, 1899187796087217083188650, 1906007003074380523781100, 1923727728317917896268440, 1927949954416208853120900, 1946613856360007858431590]),
     (1961565281019510040015050, 2033503890270284511973530, [1961565281019510040015050, 1964343977029513196565630, 1965881025923230556504910, 1967077649510101707857460, 1974065779836972897798450, 1980384582758244857919270, 1985929043663981269736610, 1986344819073324405930780, 1989446277715111079147010, 1995225836303732491062240, 2004917653831634949918420, 2006354419175686655463570, 2021000831469840158216460, 2031348443974302163909380, 2033503890270284511973530]),
     (2054004099095391164415330, 2207214360676837105988940, [2054004099095391164415330, 2063910422763327169539690, 2073616810240072379730630, 2080316536401667477594590, 2083177592326549867613010, 2095573252405038622744710, 2114840421968261320818030, 2121423070373582899104090, 2122826786742140761474920, 2133174399246602767167840, 2150800456673603823081630, 2183294196215418503858550, 2185204271674433718301320, 2186579251315879012481070, 2207214360676837105988940]),
     (2239609496734069156820760, 2407454085690618895211190, [2239609496734069156820760, 2243737171700044548620820, 2253617475537536154350850, 2299799612757366453044220, 2307163565441003863426560, 2325978913805722141320900, 2344989798209051464158870, 2350276332430015220493990, 2356906063137388467928860, 2373035730959969638997070, 2375859853294568780373780, 2379272100139348699808250, 2385590903060620659929070, 2400432156606108293072040, 2407454085690618895211190]),
     (2426207151772215960226260, 2530274546107537896799860, [2426207151772215960226260, 2429218346941918876698900, 2434255451967382915942980, 2462286364612370775266970, 2466511042330602830433780, 2466781748971963169679660, 2469831570622911852037590, 2491050974561303643513570, 2500779572707414424754510, 2513269171904788508273790, 2516044999359919151959380, 2519587974826060468394610, 2520046742270637122827830, 2528033107044516563484720, 2530274546107537896799860]),
     (2535210198739040260245990, 2657627378030200082087490, [2535210198739040260245990, 2541909924900635358109950, 2551095404672836109006100, 2574436221905215611846630, 2583054957095001617559240, 2583667863706973107428000, 2590410591976809520311120, 2596407657022786805141580, 2615134981689372363131820, 2626231612980595141024230, 2634776644472854233220050, 2636813706837508568673030, 2645393943804843736445850, 2654043814036076931293370, 2657627378030200082087490])] else
    if j = 4 then [
     (3552640298143896585990, 191407553237181404669910, [3552640298143896585990, 8812125927997399766850, 18024715355007842683020, 47826689069236110895680, 50881483845468909157980, 55345480963027600021950, 61438041564007980313260, 63307068515207062711620, 109529767047128564712030, 130534988120215294161000, 146798136622505421029340, 151827633586515397820400, 164166183652408156294530, 168720695879549725949310, 191407553237181404669910]),
     (197804124596169975265200, 358923700763030343516030, [197804124596169975265200, 219319944932909108845830, 220647404190311472669750, 227368979081209381503360, 244532931519528694567980, 248821409604491782940700, 250816653220342494672660, 252315350919983690170650, 298604632471398769427730, 310963634121643345724700, 327734958296883865102830, 344856352777783908750780, 353547078565553451357870, 355758639335622091948470, 358923700763030343516030]),
     (361372899240645684073500, 433774625097884918369340, [361372899240645684073500, 363249681031412439149340, 366546705492876686919960, 385909400892691136612970, 392561641706792162486700, 393593850156749383047270, 394010713388369305674810, 394962877901892096552210, 400407284747357876270100, 411226026404182223420550, 414406922537281747502520, 415404921300933659891250, 417691889670978515299980, 428600818845653915522880, 433774625097884918369340]),
     (442414768870328701833750, 595164801857980063491600, [442414768870328701833750, 461009249271089209907580, 463981171222393594557060, 476340172872638170854030, 498895989408232018208970, 506518368235159113238860, 512802089935972913343540, 526082215782105540607140, 535715800563716889643800, 556150238716741352362770, 563976059391833585078400, 584343772815037391615550, 587204630470592402775780, 589517579067268394462010, 595164801857980063491600]),
     (609284242559460711141990, 756321253929948595717920, [609284242559460711141990, 616706095142175076870650, 619893583151681239166220, 631203978996841816527780, 634574141378134181029260, 666489318009082063357680, 678541866353340894720270, 691018064821559843219670, 696125173747556618391690, 701989540492474007889570, 730473317674339076865300, 735627481436235826860240, 747867183199660807559640, 753983900312338980380460, 756321253929948595717920]),
     (761478535694432676977220, 963974977208104426560450, [761478535694432676977220, 786946932966225292620450, 816565111389364954202040, 831865856760076888487010, 865370835627618121286940, 875213394591024609756090, 889153892938825129322070, 890137814142276282049740, 901004020187230651989570, 903215580957299292580170, 923949246315803259784050, 938230641587423727865140, 953003501537190261890550, 961863864158958948134220, 963974977208104426560450]),
     (983538824755050853928730, 1162989456902861070660450, [983538824755050853928730, 993172409536662202965390, 997612918151866245531120, 1002458826915817474959210, 1010500415734920079108230, 1015674221987151081954690, 1061413393371070380737460, 1066587199623301383583920, 1092602135837216859150660, 1103607180338418552994470, 1119804748367034578410380, 1121868585850022274310410, 1149899806378683226522110, 1153581782720501931713280, 1162989456902861070660450]),
     (1178453031568694233964430, 1295205295988404760155560, [1178453031568694233964430, 1187929926647284390186890, 1200216078303054146536020, 1213103575886107980113130, 1214609173470959438349450, 1217127725983691457971490, 1233255521165301415216890, 1233390874485981584839830, 1258022499679959575979690, 1264016553522258281742360, 1265137273053768948399930, 1275547702336418054503050, 1291527478547500808779620, 1291833931853486553714000, 1295205295988404760155560]),
     (1298203828511393402570790, 1463580367262388227700120, [1298203828511393402570790, 1307567490844686181565910, 1334195985538077710057100, 1340145581315834238254400, 1354388468229430805797080, 1365592617054048971665350, 1375018546654799167097340, 1384754997930510221894970, 1394388582712121570931630, 1413036751431090461351130, 1424801769521706153584370, 1431449090641260072561270, 1433373821137879551512400, 1453139443356352850730450, 1463580367262388227700120]),
     (1520367362961361082179830, 1639033624806339921931590, [1520367362961361082179830, 1554797955895961299679520, 1559971762148192302525980, 1569552927560316600236790, 1582493859008642732279400, 1587358158081698122899870, 1588329130339778616068370, 1589116775107263027605070, 1589146099822743758153130, 1596991742863309471936530, 1607844882340193443518390, 1623989740446227956448010, 1628131338248501738733900, 1635937752492007651836240, 1639033624806339921931590]),
     (1645571337273619000872900, 1776184043278816124152290, [1645571337273619000872900, 1657628105207100430005420, 1659412164085184102709570, 1665782060743090951566360, 1666088514049076696500740, 1666493165541853099072440, 1676110316930744558272500, 1694586035693667307390290, 1697681908007999577485640, 1704219620475278656426950, 1716276388408760085559470, 1722593882026714261721520, 1742903232192482461027290, 1757401116047149200684420, 1776184043278816124152290]),
     (1777610802685036007030160, 2045785739312723929389960, [1777610802685036007030160, 1791749259973931659158030, 1792686455059389447514320, 1800952053369577100507970, 1823004643958095255134750, 1831465052800071521630070, 1881652927159754910688800, 1912800489668461772368080, 1975746630802301293132560, 1978787203430004025157190, 1991874425983911250377960, 1995709570480199287729470, 2033666746280774245496310, 2039596239400666425701040, 2045785739312723929389960]),
     (2057211106091396853823680, 2256972398834467838553120, [2057211106091396853823680, 2079200638587497646047190, 2102266959850627245765180, 2123810055202173629687760, 2132626670500819836639660, 2135786071961455816700070, 2140702174198695212141400, 2143597183917945712625760, 2153179937486777547394410, 2193380406784852699112790, 2203013991566464048149450, 2211089495264339423651190, 2224394308363319781864630, 2255583050829466260277830, 2256972398834467838553120]),
     (2283042591564979437418680, 2373606961722204634621650, [2283042591564979437418680, 2306755621701374825040150, 2314231334031125915831880, 2315620682036127494107170, 2316389206482986174076810, 2320481583439857344723580, 2323640984900493324783990, 2326413215353361530692660, 2328171832378926435397860, 2336625903109214223556140, 2350200638656513151811120, 2360450743069066478032020, 2365403904903034480594200, 2370257098641407085689670, 2373606961722204634621650]),
     (2375037489684645829630860, 2564591875827556283457840, [2375037489684645829630860, 2381235319723890207196710, 2390868904505501556233370, 2394160228708162345376400, 2408848921858172807365170, 2425095791629080147753630, 2426738319179310402064890, 2460257431290138972999780, 2505943592625896627903790, 2508586859736378506071350, 2519966559001355715322890, 2523084743591045245728480, 2526244145051681225788890, 2537175736366680343429950, 2564591875827556283457840]),
     (2568364478832826821843150, 2662262382536470936868100, [2568364478832826821843150, 2578974180802022717581140, 2583838479875078108201610, 2590083279473765149961250, 2593242680934401130021660, 2593472064656689457238270, 2601053792890891025947350, 2604403655971688574879330, 2620666804473978701747670, 2646564500011668466336470, 2650837015757798012434380, 2651855546940125180160870, 2656145665423792764047280, 2660470600539409361471040, 2662262382536470936868100])] else
    if j = 5 then [
     (9012357677503921341510, 172428176388891954375390, [9012357677503921341510, 23913344534618055447840, 25440741922734454578990, 30719020782003990156630, 31653534257603531355810, 65267494060107647080500, 73399068311252710514670, 75913816793257698910200, 98902062298084987632600, 113684489540604690751680, 122266465759764347283990, 124410704802245891470350, 125408326610171247336330, 155481817060821672862350, 172428176388891954375390]),
     (180686449620322842036750, 267857900281858444821900, [180686449620322842036750, 181624840515706219574670, 183273352746438343459980, 196280820853396081243350, 200203642373678938135050, 207203461268640873751260, 208845944835489257649990, 214300409422826957761440, 216887312548942459184670, 230504624635544604953790, 231990585611196797278530, 253259184117579556619430, 256401044967986456671770, 263041107891052770303570, 267857900281858444821900]),
     (281988029695916792539200, 432685417813809060643470, [281988029695916792539200, 293602315235296201387890, 297582400928990031745800, 309946791575840619583110, 315601989498420908263890, 317287070689067090514630, 333244659004541031678840, 365236658837169538432650, 367813740718117913430120, 373933591599830403779820, 376991950156169490190230, 378160626964974297858960, 380739267847216338488610, 408282555694682477101020, 432685417813809060643470]),
     (445068907071138141024870, 667097992769038855028550, [445068907071138141024870, 469115320793711863932570, 480931932079479474067110, 498806459075933122765560, 530706696685535190368730, 533293599811650691791960, 546301067918608429575330, 559902374183517289205190, 576790891360250965856640, 600108039151527073268010, 632008276761129140871180, 645763739273750404389810, 645916965926743276857000, 647602647994202380077780, 667097992769038855028550]),
     (670072790657917119127200, 833246582770926549536220, [670072790657917119127200, 677194234114715402898540, 687509273327399583548670, 716686910568939775756200, 731790183631194113850060, 777398977947980649839760, 779985881074096151262990, 791246929504321366139700, 814065669124250869366950, 817968876246003825918120, 822785668636809500436450, 828814052603550215002710, 832891030371545475783180, 833044257024538348250370, 833246582770926549536220]),
     (838055158465372279136250, 1061905027601086814843880, [838055158465372279136250, 848840954003999788742820, 861296941013357130860760, 878700558023574600342210, 888805401342518003515080, 896343227529694723757160, 940826463579877455344400, 956400244834230886184040, 987873315401150646566280, 995937212991955625188980, 1019798119700333212850520, 1022892869656361964694980, 1028605553045698426911840, 1051133479925313622882590, 1061905027601086814843880]),
     (1066313335250409918319830, 1197080114354081172688200, [1066313335250409918319830, 1070351087099347606070700, 1071798591958972856312880, 1128486199417233919276560, 1141521295782489718709340, 1157115667015562957915940, 1160240791719928672361790, 1163206607676680765346330, 1164085916189463217698930, 1168312951554607111778070, 1175100319328256575905560, 1180225371534533239016010, 1182701952451517240297100, 1187518744842322914815430, 1197080114354081172688200]),
     (1230128715645069486499890, 1417809041461145758799010, [1230128715645069486499890, 1261542371795522622864240, 1282295937913778141728920, 1289487090401011358790570, 1296621340467200565010830, 1325418507878899006217190, 1328072832711896382023640, 1330235300269704680735520, 1331131191268235468434050, 1335225013670442844117350, 1337854756485369595707780, 1361121434002884695835330, 1388213577044935178180370, 1415531785347574973971620, 1417809041461145758799010]),
     (1429152470139961598159310, 1541151154171837725769980, [1429152470139961598159310, 1443108665987825450247270, 1443772395616526632159230, 1459606368981362740909680, 1482751009757070280538220, 1497316172669812828375770, 1510222232804147621503290, 1511328013189181941798590, 1512910543902886067582370, 1526403393967716464130840, 1530245618599745587347990, 1530454050215555548661760, 1530930132472316944100460, 1539061706723462007534630, 1541151154171837725769980]),
     (1554656077956535246741230, 1771055390816883200702400, [1554656077956535246741230, 1571618779957689981251370, 1582896688225486904928840, 1611523812879741572005740, 1625620579928889591632130, 1628207483055005093055360, 1638090814801101251395350, 1641801741092458434259680, 1672719626698041343184490, 1678957725932150817434190, 1681511280395149205020200, 1684443463767607899769140, 1726922160004483542134580, 1749381621901409340067860, 1771055390816883200702400]),
     (1778025639990783460485390, 1914943421972801431154580, [1778025639990783460485390, 1783950703614986221819140, 1785056484000020542114440, 1795423316679272525716380, 1809950444289966026769630, 1815436182125423109104580, 1825218105898896322788720, 1830034898289701997307050, 1834678106979279633303960, 1838698901388830935378470, 1841285804514946436801700, 1885252283690580172321590, 1894382986446382032979560, 1908398596710712509085410, 1914943421972801431154580]),
     (1922675209305718012806570, 2030642984877431681290170, [1922675209305718012806570, 1927413656845013090917800, 1940000481464424885880920, 1940753280256850614999080, 1942012556513216624810100, 1950076454104021603432800, 1950144130764361688244270, 1962459943361350683814200, 1966017330048255370024320, 1971222544689579923075880, 1982550607777067597109750, 1987232438943713986607310, 2016245002048395381657030, 2025826192486626006771840, 2030642984877431681290170]),
     (2039967069236916126499920, 2163154775563962947179140, [2039967069236916126499920, 2045849578282223972616540, 2049173238842000932104990, 2060018415199547321189580, 2093632375002051436914270, 2118225157301529195942750, 2127127772562219957274290, 2127613258691260203858540, 2128007081075002409626890, 2128021743432742774900920, 2131944564953025631792620, 2137371134691467617583550, 2145443563744484874048360, 2152965505924540856790150, 2163154775563962947179140]),
     (2180741711368204549519500, 2410038662264759669521560, [2180741711368204549519500, 2185558503759010224037830, 2191586887725750938604090, 2204900309617612126338000, 2221540715160778957900500, 2229323323508336725403370, 2233924720206159446078340, 2244951015500418523391730, 2249181219921406656639390, 2322842295236372908402950, 2331303478761470539689090, 2350282066661758018572510, 2373049012815119718847950, 2401341729502098804174390, 2410038662264759669521560]),
     (2430138896913797245380750, 2545996589335910969701170, [2430138896913797245380750, 2434955689304602919899080, 2438993441153540607649950, 2445645847703030786756670, 2461240218936104025963270, 2486826504372058308344430, 2491259034539434642877940, 2491643296762863982862760, 2495269185971617558216350, 2518577242842074438669190, 2520252174382473213135180, 2524066353383315999422710, 2528883145774121673941040, 2537873154450457299506940, 2545996589335910969701170]),
     (2546817853111026096856800, 2659376466991433485904790, [2546817853111026096856800, 2586420489834319209776250, 2587742123389560148860030, 2593431973022048753485800, 2596570766047211508718800, 2602036561704711067539330, 2617630932937784306745930, 2625367933458909949925160, 2628490333258253470804980, 2630184725849715624443490, 2633975589966816408798030, 2635650521507215183264020, 2643782095758360246698190, 2656730943527205128992590, 2659376466991433485904790])] else
    [])
  refine ⟨ca, cb, cc, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The fixed-list minimum for all odd multiples of three. -/
lemma fixed_minimum (m : ℕ) (hm : m % 6 = 3)
    (h : ∀ k : ℕ, 1 ≤ k →
      (m * 2 ^ k % 7 = 1 ∨ m * 2 ^ k % 5 = 1 ∨ m * 2 ^ k % 17 = 1 ∨ m * 2 ^ k % 13 = 1 ∨ m * 2 ^ k % 241 = 1) ∨
      (m * 2 ^ k % 73 = 1 ∨ m * 2 ^ k % 19 = 1 ∨ m * 2 ^ k % 37 = 1 ∨ m * 2 ^ k % 109 = 1) ∨
      (m * 2 ^ k % 31 = 1 ∨ m * 2 ^ k % 11 = 1 ∨ m * 2 ^ k % 151 = 1 ∨ m * 2 ^ k % 331 = 1 ∨ m * 2 ^ k % 41 = 1 ∨ m * 2 ^ k % 61 = 1)) : 7148695169714208807 ≤ m := by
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
  obtain ⟨z5, mem5, bits5, wt5⟩ := column m 5 4 1600138432225645074989226 24 4 0 1 r5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h5
  obtain ⟨z17, mem17, bits17, wt17⟩ := column m 17 8 941257901309202985287780 24 8 0 1 r17
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h17
  obtain ⟨z13, mem13, bits13, wt13⟩ := column m 13 12 410291905698883352561340 24 12 0 1 r13
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h13
  obtain ⟨z241, mem241, bits241, wt241⟩ := column m 241 24 719287677003229113930150 24 24 0 1 r241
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
  obtain ⟨z109, mem109, bits109, wt109⟩ := column m 109 36 2617963490032783226664330 6 6 u 6 r109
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
  obtain ⟨z11, mem11, bits11, wt11⟩ := column m 11 10 1697116519027199321958270 10 5 v 6 r11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h11
  obtain ⟨z151, mem151, bits151, wt151⟩ := column m 151 15 1624864633165114204183320 10 5 v 6 r151
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h151
  obtain ⟨z331, mem331, bits331, wt331⟩ := column m 331 30 1764503105022237016226790 10 5 v 6 r331
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i j; omega) (by decide +kernel) h331
  obtain ⟨z41, mem41, bits41, wt41⟩ := column m 41 20 1756249498784244594500370 10 10 v 6 r41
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
  change (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) % 2666897387042741791648710 ∈ ca D at inA
  rw [dEq] at inA
  have hbd := bound ⟨u, hu⟩ ⟨v, hv⟩
  have b0 := List.all_eq_true.mp hbd _ inA
  have b1 := List.all_eq_true.mp b0 _ inB
  have hlo := block_bound _ _ _ inC b1
  have coeff : 1 ≡ 444482897840456965274785 + (1523941364024423880942120 + 1600138432225645074989226 + 941257901309202985287780 + 410291905698883352561340 + 719287677003229113930150) +
      (2484233182450773175782360 + 842178122224023723678540 + 288313231031647761259320 + 2617963490032783226664330) +
      (172057895938241405912820 + 1697116519027199321958270 + 1624864633165114204183320 + 1764503105022237016226790 + 1756249498784244594500370 + 2448299240563828530038160) [MOD 2666897387042741791648710] := by decide
  have six : 444482897840456965274785 * m ≡ 1333448693521370895824355 [MOD 2666897387042741791648710] := by
    have h6 : m ≡ 3 [MOD 6] := hm.trans (by decide : 3 = 3 % 6)
    exact ((h6.mul_left' 444482897840456965274785).of_dvd (by decide : 2666897387042741791648710 ∣ 444482897840456965274785 * 6)).trans
      (by decide : 444482897840456965274785 * 3 ≡ 1333448693521370895824355 [MOD 2666897387042741791648710])
  have total : m ≡ 1333448693521370895824355 + (z7.2 + z5.2 + z17.2 + z13.2 + z241.2) +
      (z73.2 + z19.2 + z37.2 + z109.2) +
      (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2) [MOD 2666897387042741791648710] := by
    rw [← one_mul m]
    refine (coeff.mul_right m).trans ?_
    simp only [add_mul]
    exact (((six.add (((((wt7 nz7).add (wt5 nz5)).add (wt17 nz17)).add (wt13 nz13)).add (wt241 nz241))).add ((((wt73 nz73).add (wt19 nz19)).add (wt37 nz37)).add (wt109 nz109))).add ((((((wt31 nz31).add (wt11 nz11)).add (wt151 nz151)).add (wt331 nz331)).add (wt41 nz41)).add (wt61 nz61)))
  have rem (n : ℕ) : n % 2666897387042741791648710 ≡ n [MOD 2666897387042741791648710] := Nat.mod_mod _ _
  have congr := (((Nat.ModEq.refl (n := 2666897387042741791648710) 1333448693521370895824355).add
    (rem (z7.2 + z5.2 + z17.2 + z13.2 + z241.2))).add
    (rem (z73.2 + z19.2 + z37.2 + z109.2))).add
    (rem (z31.2 + z11.2 + z151.2 + z331.2 + z41.2 + z61.2))
  exact (hlo.trans (show _ ≤ m % 2666897387042741791648710 from le_of_eq (congr.trans total.symm))).trans
    (Nat.mod_le m _)

/-- Membership and minimality for the fixed list in the OEIS definition.
The multiplier condition is equivalent to being odd and divisible by three.
For these primes the modular equality means divisibility of m * 2^k - 1. -/
theorem least_fixed :
    IsLeast {m : ℕ | m % 6 = 3 ∧ ∀ k : ℕ, 1 ≤ k →
      (m * 2 ^ k % 7 = 1 ∨ m * 2 ^ k % 5 = 1 ∨ m * 2 ^ k % 17 = 1 ∨ m * 2 ^ k % 13 = 1 ∨ m * 2 ^ k % 241 = 1) ∨
      (m * 2 ^ k % 73 = 1 ∨ m * 2 ^ k % 19 = 1 ∨ m * 2 ^ k % 37 = 1 ∨ m * 2 ^ k % 109 = 1) ∨
      (m * 2 ^ k % 31 = 1 ∨ m * 2 ^ k % 11 = 1 ∨ m * 2 ^ k % 151 = 1 ∨ m * 2 ^ k % 331 = 1 ∨ m * 2 ^ k % 41 = 1 ∨ m * 2 ^ k % 61 = 1)} 7148695169714208807 := by
  refine ⟨⟨by decide, ?_⟩, fun m hm => fixed_minimum m hm.1 hm.2⟩
  intro k _
  have tab : ∀ j : Fin 360,
      (7148695169714208807 * 2 ^ j.val % 7 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 5 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 17 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 13 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 241 = 1) ∨
      (7148695169714208807 * 2 ^ j.val % 73 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 19 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 37 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 109 = 1) ∨
      (7148695169714208807 * 2 ^ j.val % 31 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 11 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 151 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 331 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 41 = 1 ∨ 7148695169714208807 * 2 ^ j.val % 61 = 1) := by decide +kernel
  have cycle (p : ℕ) (hp : 1 < p) (he : 2 ^ 360 % p = 1) :
      7148695169714208807 * 2 ^ k % p = 7148695169714208807 * 2 ^ (k % 360) % p := by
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

/-- The remaining finite-cover question. If bounded proper prime divisors
cover a candidate below the cutoff, can the OEIS list cover it? -/
def H1 : Prop :=
  ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 →
    (∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ p ≤ B ∧
      p < m * 2 ^ k - 1 ∧ p ∣ m * 2 ^ k - 1) →
    ∀ k : ℕ, 1 ≤ k →
      (m * 2 ^ k % 7 = 1 ∨ m * 2 ^ k % 5 = 1 ∨ m * 2 ^ k % 17 = 1 ∨ m * 2 ^ k % 13 = 1 ∨ m * 2 ^ k % 241 = 1) ∨
      (m * 2 ^ k % 73 = 1 ∨ m * 2 ^ k % 19 = 1 ∨ m * 2 ^ k % 37 = 1 ∨ m * 2 ^ k % 109 = 1) ∨
      (m * 2 ^ k % 31 = 1 ∨ m * 2 ^ k % 11 = 1 ∨ m * 2 ^ k % 151 = 1 ∨ m * 2 ^ k % 331 = 1 ∨ m * 2 ^ k % 41 = 1 ∨ m * 2 ^ k % 61 = 1)

/-- The complementary question about multipliers whose least divisors
escape every bound. It requires a prime value only in that case. -/
def H2 : Prop :=
  ∀ m : ℕ, m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 →
    (∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < (m * 2 ^ k - 1).minFac) →
    ∃ k : ℕ, 1 ≤ k ∧ (m * 2 ^ k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1.H2 := by
  intro hcover hescape m hm h3 h4 hR
  by_cases hu : ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < (m * 2 ^ k - 1).minFac
  · obtain ⟨k, hk, hp⟩ := hescape m hm h3 h4 hu
    exact (hR.2 k hk).2 hp
  push Not at hu
  obtain ⟨B, hb⟩ := hu
  apply hm.not_ge
  apply least_fixed.2
  refine ⟨by omega, ?_⟩
  apply hcover m hm h3 h4
  refine ⟨B, fun k hk => ?_⟩
  obtain ⟨ht, hn⟩ := hR.2 k hk
  let a := m * 2 ^ k - 1
  have hp : a.minFac.Prime := Nat.minFac_prime ht.ne'
  have hd := Nat.minFac_dvd a
  refine ⟨a.minFac, hp, hb k hk, ?_, hd⟩
  have hne : a.minFac ≠ a := fun h => hn (h ▸ hp : a.Prime)
  exact lt_of_le_of_ne (Nat.le_of_dvd (by exact Nat.lt_trans Nat.one_pos ht) hd) hne

end OMA.R_oeis_a187714_R1_H2_R2
