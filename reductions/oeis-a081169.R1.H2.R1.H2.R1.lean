import OMAReductions.R_oeis_a081169_R1_H2_R1

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad42d60d99af1fa9c549e772568544487e9acb27/reductions/oeis-a081169.R1.H2.R1.lean (affine descent by residue)

namespace OMA.R_oeis_a081169_R1_H2_R1_H2_R1

open OMA.S_oeis_a081169

/-- Combine the odd step with the following halving. -/
private def accelerated (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * (n / 2) + 1

private def slope (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 3

private theorem accelerated_shift (q r : ℕ) :
    accelerated (2 * q + r) = slope r * q + accelerated r := by
  have hmod : (2 * q + r) % 2 = r % 2 := by omega
  have hdiv : (2 * q + r) / 2 = q + r / 2 := by omega
  simp only [accelerated, slope, hmod, hdiv]
  split <;> omega

private theorem accelerated_iterate (n : ℕ) : ∃ k : ℕ, (tmap^[k]) n = accelerated n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [tmap, accelerated, h]
  · have even : (3 * n - 1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    change tmap (tmap n) = accelerated n
    simp only [tmap, accelerated, h, if_false, even, if_true]
    omega

private theorem orbit_lift (d n : ℕ) : ∃ k : ℕ, (tmap^[k]) n = (accelerated^[d]) n := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := accelerated_iterate ((accelerated^[d]) n)
    exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl, Function.iterate_succ_apply']⟩

/-- The multiplier and constant term after the prescribed number of halvings. -/
private def affine : ℕ → ℕ → ℕ × ℕ
  | 0, r => (1, r)
  | d + 1, r =>
      let next := affine d (accelerated r)
      (next.1 * slope r, next.2)

private theorem affine_iterate (d q r : ℕ) :
    (accelerated^[d]) (2^d * q + r) = (affine d r).1 * q + (affine d r).2 := by
  induction d generalizing q r with
  | zero => simp [affine]
  | succ d ih =>
    have hin : (2 : ℕ)^(d+1) * q + r = 2 * (2^d * q) + r := by
      rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, hin, accelerated_shift]
    rw [show slope r * (2^d * q) = 2^d * (slope r * q) by ring, ih]
    simp only [affine, mul_assoc]

private def descends (d n : ℕ) : Bool :=
  let r := n % 2^d
  let c := affine d r
  decide (c.1 ≤ 2^d ∧ c.2 < r)

private theorem descent_sound {d n : ℕ} (h : descends d n = true) :
    ∃ k : ℕ, (tmap^[k]) n < n := by
  let r := n % 2^d
  let q := n / 2^d
  obtain ⟨ha, hb⟩ : (affine d r).1 ≤ 2^d ∧ (affine d r).2 < r := of_decide_eq_true h
  have hq : 2^d * q + r = n := Nat.div_add_mod n (2^d)
  have hc := affine_iterate d q r
  rw [hq] at hc
  obtain ⟨k, hk⟩ := orbit_lift d n
  refine ⟨k, ?_⟩
  rw [hk, hc, ← hq]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q ha) hb

private def oldResidues : List ℕ :=
  [49, 89, 101, 345, 561, 601, 817, 1073, 1113, 1121, 1125, 1377, 1585,
   1625, 1633, 1857, 1893, 2097, 2145, 2149, 2393, 2405, 2649, 2661,
   2865, 2917, 3121, 3161, 3169, 3173, 3633, 3673, 3685, 3941, 4145,
   4197, 4697, 4709, 5169, 5217, 5221, 5721, 5953, 5989, 6193, 6209,
   6245, 6465, 6489, 6745, 6757, 6961, 6977, 7001, 7217, 7257, 7269,
   7473, 7513, 7729, 7769, 7985, 8001]

/-- These depths supply additional strict descent certificates. -/
private def newCovered (n : ℕ) : Bool :=
  [15, 16, 18, 20, 21].any (fun d => descends d n)

private theorem covered_sound {n : ℕ} (h : newCovered n = true) :
    ∃ k : ℕ, (tmap^[k]) n < n := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  exact descent_sound hd

/-- The certified coverage is periodic with period `2^21`. -/
private theorem covered_periodic (n : ℕ) : newCovered (n % 2^21) = newCovered n := by
  have hmod (d : ℕ) (hd : d ≤ 21) : (n % 2^21) % 2^d = n % 2^d :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd)
  simp only [newCovered, List.any_cons, List.any_nil, Bool.or_false, descends,
    hmod 15 (by decide), hmod 16 (by decide), hmod 18 (by decide),
    hmod 20 (by decide), hmod 21 (by decide)]

private def Survives (n : ℕ) : Prop :=
  n % 8192 ∉ oldResidues ∧ newCovered (n % 2^21) = false

/-- Further descent in the surviving lifts of the classes 49, 89, and 101 modulo 256. -/
def H1 : Prop := ∀ n : ℕ, n ∉ loopEntries → 2 ≤ n →
  (n % 256 = 49 ∨ n % 256 = 89 ∨ n % 256 = 101) → Survives n →
  ∃ k : ℕ, (tmap^[k]) n < n

/-- Further descent in the surviving lifts of the classes 65 and 97 modulo 256. -/
def H2 : Prop := ∀ n : ℕ, n ∉ loopEntries → 2 ≤ n →
  (n % 256 = 65 ∨ n % 256 = 97) → Survives n →
  ∃ k : ℕ, (tmap^[k]) n < n

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1_H2_R1.H2 := by
  intro h1 h2 n hloop hn hc hold
  by_cases hit : newCovered n = true
  · exact covered_sound hit
  have hv : Survives n := ⟨hold, by rw [covered_periodic]; exact (Bool.not_eq_true _).mp hit⟩
  rcases hc with h | h | h | h | h
  · exact h1 n hloop hn (Or.inl h) hv
  · exact h2 n hloop hn (Or.inl h) hv
  · exact h1 n hloop hn (Or.inr (Or.inl h)) hv
  · exact h2 n hloop hn (Or.inr h) hv
  · exact h1 n hloop hn (Or.inr (Or.inr h)) hv

end OMA.R_oeis_a081169_R1_H2_R1_H2_R1
