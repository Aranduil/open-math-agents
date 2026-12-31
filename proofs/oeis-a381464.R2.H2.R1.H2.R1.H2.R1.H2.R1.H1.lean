import OMAReductions.R_oeis_a381464_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a381464.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER

/-!
Source: https://github.com/lefttosolve2/open-math-agents/blob/008f2bf81c9da1e4e07df36359b8cbb9ad99baf7/proofs/oeis-a381464.R2.H2.R1.H2.R1.H2.R1.H1.lean
The earlier 301–600 proof by @yi908478-oss uses the two predecessor
indices. Here we bound free shifts by excluding four consecutive products
and use a cube ratio between the predecessors. Both checks concern
hypothetical integers only. We never enumerate the states of the sequence.
-/

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R2

namespace A381Forced

-- A forced value above a free position is a product k * a k.
-- If k is free, the inductive bound on its shift gives the first list.
-- Otherwise the product is k * (p*k), where 2 ≤ p < k.
private def products : List ℕ :=
  (List.range 33).flatMap fun j =>
    let k := j + 2
    ((List.range 4).map fun t => k * (k + (t+1))) ++
      ((List.range 9).map fun t => k * ((t+2)*k))

private theorem gap4 :
    ∀ x ∈ products, x+1 ∉ products ∨ x+2 ∉ products ∨ x+3 ∉ products := by
  have h : products.all (fun x => decide
      (x+1 ∉ products ∨ x+2 ∉ products ∨ x+3 ∉ products)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem free_gap {i : ℕ} (hi : 2 ≤ i) (hu : i < 1200) (hf : st (i-2) i = 0) :
    a i ≤ i + 4 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨u, _, _, he, hmin⟩ := choice_free_spec hf
    rw [choice_eq_a hi] at he
    by_contra h
    have blocked (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 4) : i+t ∈ products := by
      obtain ⟨j, hj, hj', haj, _⟩ := pre_history hi (by omega) (hmin t ht (by omega))
      obtain ⟨k, hk, hkj, hak, hv⟩ :=
        forced_value hj (distant_target_forced hj hj' (by omega) hf haj)
      have prod : k*j = i+t := hv.symm.trans haj
      have hk' : k < 35 := by
        by_contra! hn
        have := Nat.mul_le_mul hn (show 35 ≤ j by omega)
        omega
      apply List.mem_flatMap.mpr
      refine ⟨k-2, List.mem_range.mpr (by omega), ?_⟩
      dsimp only
      rw [Nat.sub_add_cancel hk, List.mem_append]
      by_cases hfree : st (k-2) k = 0
      · have hsmall := ih k (by omega) hk (by omega) hfree
        left
        apply List.mem_map.mpr
        refine ⟨j-k-1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k + (j-k-1+1) = j by omega, prod]
      · obtain ⟨p, hp, hpk, _, hpj⟩ := forced_value hk hfree
        have eq : p*k = j := hpj.symm.trans hak
        have hp' : p < 11 := by
          by_contra! hn
          have h1 := Nat.mul_le_mul hn (show 11 ≤ k by omega)
          have h2 := Nat.mul_le_mul (show 11 ≤ k by omega) (show 121 ≤ j by omega)
          omega
        right
        apply List.mem_map.mpr
        refine ⟨p-2, List.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp, eq, prod]
    rcases gap4 _ (blocked 1 (by decide) (by decide)) with h2 | h3 | h4
    · exact h2 (blocked 2 (by decide) (by decide))
    · exact h3 (blocked 3 (by decide) (by decide))
    · exact h4 (blocked 4 (by decide) (by decide))

/-- If q = h*j with h < j and v*T² = q*R², both tests must fail. -/
private def separates (T R j v : ℕ) : Bool :=
  decide (¬ j * R^2 ∣ v * T^2 ∨ j*j*R^2 ≤ v*T^2)

/-- For i=m*T³ and j=m*R³, test both possible forms of a i. -/
private def screen (T R m : ℕ) : Bool :=
  let i := m * T^3
  let j := m * R^3
  ([1, 2, 3, 4] : List ℕ).all (fun u => separates T R j (i+u)) &&
    (List.range (1200 / i + 1)).all (fun s => decide (s < 3) || separates T R j (s*i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem certificate :
    (List.range 11).all (fun T => decide (T < 2) ||
      (List.range T).all (fun R =>
        (List.range (1200 / T^3 + 1)).all (fun m => screen T R m))) = true := by
  decide +kernel

/-- This test only uses the two shape constraints on the predecessor values. -/
theorem separation {i j T R m v q : ℕ}
    (hT : 2 ≤ T) (hR : R < T) (hm : 0 < m)
    (hi : i = m*T^3) (hj : j = m*R^3) (iv : i < v) (vu : v ≤ 1200)
    (shape : v ≤ i + 4 ∨ ∃ s : ℕ, 3 ≤ s ∧ v = s*i)
    (hq : j ∣ q) (hu : q < j*j) (rp : 0 < R) :
    v*T^2 ≠ q*R^2 := by
  have ht₃ : T^3 ≤ i := hi ▸ Nat.le_mul_of_pos_left _ hm
  have top : T < 11 := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    omega
  have ht : 0 < T^3 := by positivity
  have ir : 0 < i := by omega
  have ml : m ≤ 1200 / T^3 :=
    (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have a₁ := List.all_eq_true.mp certificate T (List.mem_range.mpr top)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hT, false_or] at a₁
  have a₂ := List.all_eq_true.mp a₁ R (List.mem_range.mpr hR)
  have a₃ : screen T R m = true :=
    List.all_eq_true.mp a₂ m (List.mem_range.mpr (by omega))
  simp only [screen, ← hi, ← hj, Bool.and_eq_true] at a₃
  have ok : separates T R j v = true := by
    rcases shape with low | ⟨s, hs, e⟩
    · have hs : v-i ∈ ([1, 2, 3, 4] : List ℕ) := by simp; omega
      have h := List.all_eq_true.mp a₃.1 (v-i) hs
      simpa only [Nat.add_sub_of_le iv.le] using h
    · have sl : s ≤ 1200 / i := (Nat.le_div_iff_mul_le ir).mpr (by omega)
      have h := List.all_eq_true.mp a₃.2 s (List.mem_range.mpr (by omega))
      simpa only [← e, Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hs, false_or] using h
  intro eq
  have dvd : j*R^2 ∣ q*R^2 := mul_dvd_mul_right hq _
  have lt := Nat.mul_lt_mul_of_pos_right hu (pow_pos rp 2)
  simp only [separates, decide_eq_true_eq, eq] at ok
  exact ok.elim (fun h => h dvd) (not_le.mpr lt)

/-- A pair of forced positions in the stated order cannot have the
prescribed square ratio. No condition on the next two terms is needed. -/
theorem no_collision {v q r t d : ℕ} (vu : v ≤ 1200) (hq : 2 ≤ q) (qr : q < r)
    (rt : r < t) (hv : 2 ≤ v) (aq : a q = r) (av : a v = t) (hd : 0 < d)
    (qeq : q = d*(t/r.gcd t)^2) (fv : st (v-2) v ≠ 0) (fq : st (q-2) q ≠ 0) :
    v ≠ d*(r/r.gcd t)^2 := by
  intro veq
  obtain ⟨i, hi, iv, ai, vi⟩ := forced_value hv fv
  obtain ⟨j, hj, _, aj, qj⟩ := forced_value hq fq
  have tiv := av.symm.trans vi
  have rjq := aq.symm.trans qj
  let g := r.gcd t
  let R := r/g
  let T := t/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t (by omega)
  have rg : R*g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have tg : T*g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have rp : 0 < R := Nat.div_gcd_pos_of_pos_left t (by omega : 0 < r)
  have hR : R < T := by
    by_contra! h
    have hh := Nat.mul_le_mul_right g h
    omega
  have hT : 2 ≤ T := by omega
  change q = d*T^2 at qeq
  change v = d*R^2 at veq
  -- Since t = i*v and r = j*q, cancelling the common factors
  -- turns the square ratio of v and q into a cube ratio of i and j.
  have cross : t*R = r*T := by
    apply Nat.mul_right_cancel hg
    rw [mul_assoc, rg, mul_assoc r, tg, mul_comm]
  have ratio : i*R^3 = j*T^3 := by
    apply Nat.mul_right_cancel hd
    rw [tiv, rjq, veq, qeq] at cross
    calc
      i*R^3*d = i*(d*R^2)*R := by ring
      _ = j*(d*T^2)*T := cross
      _ = j*T^3*d := by ring
  have cop : Nat.Coprime (T^3) (R^3) := (Nat.coprime_div_gcd_div_gcd hg).symm.pow 3 3
  obtain ⟨m, mi⟩ : T^3 ∣ i := cop.dvd_of_dvd_mul_right (by rw [ratio]; exact dvd_mul_left _ _)
  rw [mul_comm] at mi
  have hm : 0 < m := by
    by_contra! zero
    have mz : m = 0 := by omega
    simp [mz] at mi
    omega
  have mj : j = m*R^3 := by
    apply Nat.mul_right_cancel (show 0 < T^3 by positivity)
    rw [← ratio, mi]
    ring
  have iq : v + 3 ≤ q := by
    have le : R^2 + 3 ≤ T^2 := by nlinarith
    rw [veq, qeq]
    have h := Nat.mul_le_mul_left d le
    rw [mul_add] at h
    omega
  have ji : j < i := by
    by_contra! h
    have hle := Nat.mul_le_mul h (show v ≤ q by omega)
    omega
  have jf : st (j-2) j ≠ 0 := by
    intro f
    have b := free_gap hj (by omega) f
    omega
  obtain ⟨h, _, hjh, _, jh⟩ := forced_value hj jf
  have eqj : q = h*j := aj.symm.trans jh
  have shape : v ≤ i+4 ∨ ∃ s : ℕ, 3 ≤ s ∧ v = s*i := by
    by_cases fi : st (i-2) i = 0
    · left
      have := free_gap hi (by omega) fi
      omega
    obtain ⟨s, hs, si, asi, vs⟩ := forced_value hi fi
    right
    refine ⟨s, ?_, ai.symm.trans vs⟩
    by_contra! low
    have fs : st (s-2) s = 0 := by
      by_contra hn
      obtain ⟨l, hl, ls, _⟩ := forced_value hs hn
      omega
    have e := free_gap hs (by omega) fs
    have eight := Nat.pow_le_pow_left hT 3
    have le : T^3 ≤ i := mi ▸ Nat.le_mul_of_pos_left _ hm
    omega
  have hdiv : j ∣ q := by rw [eqj]; exact dvd_mul_left _ _
  have hlt : q < j*j := by rw [eqj]; exact Nat.mul_lt_mul_of_pos_right hjh (by omega)
  apply separation hT hR hm mi mj iv vu shape hdiv hlt rp
  rw [veq, qeq]
  ring

end A381Forced

theorem OMA.solution : OMA.R_oeis_a381464_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v q r t d _ vu hq qr rt hv _ aq _ av _ _ hd qeq _ fv fq
  exact A381Forced.no_collision vu hq qr rt hv aq av hd qeq fv fq
