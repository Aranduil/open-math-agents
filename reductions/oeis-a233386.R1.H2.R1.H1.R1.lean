import OMAReductions.R_oeis_a233386_R1_H2_R1
-- Credit: @sunidhiashtekar
-- The construction imports @i-qedaudit’s merged binary-parts and exponent-balancing lemmas.
/-!
The original reduction excludes multiples of an interval up to 2^(k/3).
The two four-part choices below allow independent adjustments of the exponent
of 2 without changing the sum. With weights 1, 2, 4, 8, 16 and repeated 32,
the adjustment covers all residues modulo k while consuming only about k/8
summands. The remaining summands represent the balance in binary. This
handles an interval reaching 2^(k - 4*(k/32+6)) for every k >= 128.
-/

namespace OMA.R_oeis_a233386_R1_H2_R1_H1_R1

open OMA.R_oeis_a233386_R1_H2_R1 (binary_parts totient_of_binary balanced_exponent index_parts)

/-- Both four-term choices have the same sum and positive unequal entries.
Choosing the second increases the exponent of 2 in the totient product by `w`. -/
private theorem choice_block (w flag : ℕ) (hw : 0 < w) (hf : flag ≤ 1) :
    ∃ l : List ℕ, l.length = 4 ∧ l.sum = 4 + 2 ^ (w + 3) ∧
      (∀ v ∈ l, 0 < v) ∧ (∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧
      (l.map Nat.totient).prod = 2 ^ (2 * w + 2 + flag * w) := by
  have hp : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have h4 : (2 : ℕ) ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
  have h8 : (2 : ℕ) ^ (w + 3) = 8 * 2 ^ w := by rw [pow_add]; ring
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_add]; ring
  have h2p : 2 ≤ (2 : ℕ) ^ w := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ w))
  have ht2 : (2 : ℕ).totient = 1 := by decide
  have ht4 : (4 : ℕ).totient = 2 := by decide
  have hphi : (2 ^ (w + 2) : ℕ).totient = 2 ^ (w + 1) := by
    rw [show w + 2 = (w + 1) + 1 by omega]
    simp [Nat.totient_prime_pow_succ Nat.prime_two]
  have hphi' : (2 ^ (w + 1) : ℕ).totient = 2 ^ w := by
    simp [Nat.totient_prime_pow_succ Nat.prime_two]
  have hs : flag = 0 ∨ flag = 1 := by omega
  rcases hs with rfl | rfl
  · refine ⟨[2, 2, 2 ^ (w + 2), 2 ^ (w + 2)], rfl, ?_, ?_,
      ⟨2, by simp, 2 ^ (w + 2), by simp, by omega⟩, ?_⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl | rfl) <;> omega
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ht2, hphi,
        one_mul, mul_one, ← pow_add, zero_mul, add_zero]
      congr 1
      omega
  · refine ⟨[4, 2 ^ (w + 1), 2 ^ (w + 1), 2 ^ (w + 2)], rfl, ?_, ?_,
      ⟨4, by simp, 2 ^ (w + 2), by simp, by omega⟩, ?_⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro v (rfl | rfl | rfl | rfl) <;> omega
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ht4, hphi, hphi',
        mul_one, one_mul]
      calc
        (2 : ℕ) * (2 ^ w * (2 ^ w * 2 ^ (w + 1))) = 2 ^ (1 + (w + (w + (w + 1)))) := by
          simp only [pow_add, pow_one]
        _ = _ := by congr 1; omega

private theorem binary_choices (b cap : ℕ) (hb : 2 ^ b ≤ cap) :
    ∃ total base : ℕ, total ≤ b * (4 + 2 ^ (cap + 3)) ∧
      ∀ d < 2 ^ b, ∃ l : List ℕ, l.length = 4 * b ∧ l.sum = total ∧
        (∀ v ∈ l, 0 < v) ∧ (l.map Nat.totient).prod = 2 ^ (base + d) := by
  induction b with
  | zero =>
      refine ⟨0, 0, by simp, ?_⟩
      intro d hd
      have : d = 0 := by simpa using hd
      subst d
      exact ⟨[], by decide, by decide, by simp, by decide⟩
  | succ b ih =>
      have hwb : 0 < (2 : ℕ) ^ b := Nat.two_pow_pos b
      have hwcap : 2 ^ b ≤ cap := by rw [pow_succ] at hb; omega
      obtain ⟨s, e, hs, hrows⟩ := ih hwcap
      let w : ℕ := 2 ^ b
      refine ⟨s + (4 + 2 ^ (w + 3)), e + (2 * w + 2), ?_, ?_⟩
      · have harg : w + 3 ≤ cap + 3 := by dsimp [w]; omega
        have hcost : 4 + 2 ^ (w + 3) ≤ 4 + 2 ^ (cap + 3) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) harg) _
        calc
          _ ≤ b * (4 + 2 ^ (cap + 3)) + (4 + 2 ^ (cap + 3)) := Nat.add_le_add hs hcost
          _ = _ := by rw [Nat.succ_mul]
      · intro d hd
        have hdw : d < 2 * w := by rw [pow_succ] at hd; dsimp [w]; omega
        let flag : ℕ := if d < w then 0 else 1
        have hf : flag ≤ 1 := by dsimp [flag]; split <;> omega
        have hsplit : d - flag * w < w ∧ d - flag * w + flag * w = d := by
          dsimp [flag]
          split <;> simp only [zero_mul, one_mul] <;> omega
        obtain ⟨left, hll, hls, hlp, hlphi⟩ := hrows (d - flag * w) hsplit.1
        obtain ⟨right, hrl, hrs, hrp, _, hrphi⟩ := choice_block w flag hwb hf
        refine ⟨left ++ right, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, hll, hrl]; omega
        · simp only [List.sum_append, hls, hrs]
        · intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact hlp a h
          · exact hrp a h
        · simp only [List.map_append, List.prod_append, hlphi, hrphi, ← pow_add]
          congr 1
          omega

private theorem repeated_choice (w m q : ℕ) (hw : 0 < w) (hq : q ≤ m) :
    ∃ l : List ℕ, l.length = 4 * m ∧ l.sum = m * (4 + 2 ^ (w + 3)) ∧
      (∀ v ∈ l, 0 < v) ∧ (0 < m → ∃ a ∈ l, ∃ b ∈ l, a ≠ b) ∧
      (l.map Nat.totient).prod = 2 ^ (m * (2 * w + 2) + q * w) := by
  induction m generalizing q with
  | zero =>
      have : q = 0 := by omega
      subst q
      exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
      let flag : ℕ := if q = 0 then 0 else 1
      have hf : flag ≤ 1 := by dsimp [flag]; split <;> omega
      have hsplit : q - flag ≤ m ∧ q - flag + flag = q := by dsimp [flag]; split <;> omega
      obtain ⟨left, hll, hls, hlp, _, hlphi⟩ := ih (q - flag) hsplit.1
      obtain ⟨right, hrl, hrs, hrp, ⟨a, ha, b, hb, hab⟩, hrphi⟩ := choice_block w flag hw hf
      refine ⟨left ++ right, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hll, hrl]; omega
      · simp only [List.sum_append, hls, hrs, Nat.succ_mul]
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hlp v h
        · exact hrp v h
      · intro _
        exact ⟨a, List.mem_append_right _ ha, b, List.mem_append_right _ hb, hab⟩
      · simp only [List.map_append, List.prod_append, hlphi, hrphi, ← pow_add, Nat.succ_mul]
        congr 1
        have hmul : (q - flag) * w + flag * w = q * w := by rw [← Nat.add_mul, hsplit.2]
        omega

/-- A range where the remaining summands can pay for a complete set of exponent adjustments. -/
theorem adjustable_range (k n b m : ℕ) (hm : 0 < m) (hslots : 4 * (b + m) < k)
    (hresidues : k ≤ (m + 1) * 2 ^ b)
    (hlower : k + (b + m) * (4 + 2 ^ (2 ^ b + 3)) ≤ n)
    (hupper : n < 2 ^ (k - 4 * (b + m))) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, Nat.totient (x i) = t ^ k := by
  let w : ℕ := 2 ^ b
  let cost : ℕ := 4 + 2 ^ (w + 3)
  let slots := k - 4 * (b + m)
  obtain ⟨sum, base, hsum, hrows⟩ := binary_choices b w (by rfl)
  have hsum' : sum ≤ b * cost := hsum
  have hpaid : slots ≤ n - (sum + m * cost) := by
    have htotal : sum + m * cost ≤ (b + m) * cost := by
      rw [Nat.add_mul]
      omega
    change k + (b + m) * cost ≤ n at hlower
    dsimp only [slots]
    omega
  obtain ⟨tail, htl, hts, htp⟩ := binary_parts slots (n - (sum + m * cost)) hpaid
    (lt_of_le_of_lt (Nat.sub_le ..) hupper)
  obtain ⟨htpos, texp, htphi⟩ := totient_of_binary htp
  let exp := base + m * (2 * w + 2) + texp
  obtain ⟨d, root, hdk, hzero⟩ := balanced_exponent exp k (by omega)
  have hw : 0 < w := Nat.two_pow_pos b
  have hquot : d / w ≤ m := by
    have hdl : d < (m + 1) * w := hdk.trans_le hresidues
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr hdl)
  obtain ⟨a, hal, has, hap, haphi⟩ := hrows (d % w) (Nat.mod_lt _ hw)
  obtain ⟨z, hzl, hzs, hzp, hne, hzphi⟩ := repeated_choice w m (d / w) hw hquot
  obtain ⟨i, hi, j, hj, hij⟩ := hne hm
  let l := (a ++ z) ++ tail
  have hp : sum + m * cost ≤ n := by
    change k + (b + m) * cost ≤ n at hlower
    rw [Nat.add_mul] at hlower
    omega
  apply index_parts (t := (2 : ℕ) ^ root) l (a := i) (b := j)
  · simp only [l, List.length_append, hal, hzl, htl, slots, ← Nat.mul_add]
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hslots.le
  · simp only [l, List.sum_append, has, hzs, hts]
    change sum + m * cost + (n - (sum + m * cost)) = n
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hp
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hap v h
      · exact hzp v h
    · exact htpos v h
  · exact List.mem_append_left _ (List.mem_append_right _ hi)
  · exact List.mem_append_left _ (List.mem_append_right _ hj)
  · exact hij
  · simp only [l, List.map_append, List.prod_append, haphi, hzphi, htphi, ← pow_add,
      ← pow_mul]
    congr 1
    have hd := Nat.mod_add_div d w
    change base + m * (2 * w + 2) + texp + d = k * root at hzero
    have hd' : d % w + d / w * w = d := by rw [Nat.mul_comm (d / w) w]; exact hd
    calc
      base + d % w + (m * (2 * w + 2) + d / w * w) + texp =
          base + m * (2 * w + 2) + texp + (d % w + d / w * w) := by ac_rfl
      _ = k * root := by rw [hd', hzero]
      _ = root * k := Nat.mul_comm _ _


/-- The bounded arities, where the exponential construction is not used. -/
def H1 : Prop :=
  ∀ k p m : ℕ, 3 ≤ k → k < 128 → p.Prime → 0 < m → m + 1 < p + k →
    (m ≤ k ∨ (2 * k ≤ m ∧ m < 3 * k)) → 100 * k < p * m →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p * m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k

/-- The larger arities outside the interval of adjustable-block witnesses. -/
def H2 : Prop :=
  ∀ k p m : ℕ, 128 ≤ k → p.Prime → 0 < m → m + 1 < p + k →
    (m ≤ k ∨ (2 * k ≤ m ∧ m < 3 * k)) → 100 * k < p * m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p * m → 6 * k < q → 2 ^ (k / 3) < q) →
    (p * m < k + (k / 32 + 6) * 34359738372 ∨
      2 ^ (k - 4 * (k / 32 + 6)) ≤ p * m) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p * m ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t ^ k

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1_H2_R1.H1 := by
  intro low high k p m hk hp hm hgap hshort hsum hdiv
  by_cases hs : k < 128
  · exact low k p m hk hs hp hm hgap hshort hsum
  by_cases inside : k + (k / 32 + 6) * 34359738372 ≤ p * m ∧
      p * m < 2 ^ (k - 4 * (k / 32 + 6))
  · have hdiv32 := Nat.mod_add_div k 32
    have hmod32 := Nat.mod_lt k (by decide : 0 < (32 : ℕ))
    refine adjustable_range k (p * m) 5 (k / 32 + 1) (by omega) (by omega) ?_ ?_ ?_
    · norm_num; omega
    · simpa only [show 2 ^ (2 ^ 5 + 3) = (34359738368 : ℕ) by decide,
        show (4 : ℕ) + 34359738368 = 34359738372 by decide,
        show 5 + (k / 32 + 1) = k / 32 + 6 by omega] using inside.1
    · simpa only [show 5 + (k / 32 + 1) = k / 32 + 6 by omega] using inside.2
  · exact high k p m (by omega) hp hm hgap hshort hsum hdiv (by omega)

end OMA.R_oeis_a233386_R1_H2_R1_H1_R1
