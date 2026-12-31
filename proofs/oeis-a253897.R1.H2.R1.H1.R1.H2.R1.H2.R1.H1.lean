import OMAReductions.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER with OpenAI Codex
/-!
First returns for A253897 from every permutation of 1, ..., N with 651 ≤ N ≤ 1250.

The least positive return time is at most 50. Equality occurs exactly for
N = 917 and N = 1235. We check all 600 starting lengths in the kernel.
The sum, product and mask suffice to continue the orbit in any order.
The proof of the bound needs neither primality nor a congruence condition.

The carry trick for locating the first free bit follows the idea used in
oeis-a131394.R2.H1.R1.H2.R1.H1 and oeis-a291712.R1.H1.R1.H2.R1.H1.
https://github.com/lefttosolve2/open-math-agents/blob/aced0206af40f2c686e20b8ea88e49ca262e9f75/proofs/oeis-a291712.R1.H1.R1.H2.R1.H1.lean#L321-L331
-/

namespace ReturnTime

open OMA.R_oeis_a253897_R1 OMA.S_oeis_a253897

private def low (j : ℕ) : ℕ := (1 <<< j) - 1

-- If b = 2^j, then b^11 = (1 + D)^j ≡ 1 + jD mod D² for D = 2047.
-- This suggests j for j < D. A separate mask test certifies each suggestion.
private def pick (u : ℕ) : ℕ :=
  let b := (u + 1) &&& (u ^^^ (u + 1))
  ((b ^ 11) % (2047 * 2047)) / 2047

-- Temporarily mark rejected candidates. Zero signals failure throughout.
private def seek (s p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    let j := pick u
    if (u &&& low (j+1)) == low j then
      if (p * j) % (s + j) == 0 then j
      else seek s p fuel (u ||| (1 <<< j))
    else 0

-- Only the accepted candidate is marked permanently.
private def first : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, n, s, p, u =>
    let j := seek s p 17 u
    if j == 0 then 0 else
      let v := u ||| (1 <<< j)
      if v == low (n+2) then 1 else
        let d := first fuel (n+1) (s+j) (p*j) v
        if d == 0 then 0 else d + 1

private def fact (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i z => z * (i+1)) n

private def timeToReturn (n : ℕ) : ℕ :=
  first 50 n (n*(n+1)/2) (fact n) (low (n+1))

private def test (n : ℕ) : Bool :=
  let d := timeToReturn n
  (0 < d) && (d ≤ 50) && ((d == 50) == ((n == 917) || (n == 1235)))

private def check (a k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && test (a + i)) k

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem certified : check 651 600 = true := by decide +kernel

private theorem low_bit (j i : ℕ) : (low j).testBit i = decide (i < j) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

private theorem mark_bit (u j i : ℕ) :
    (u ||| (1 <<< j)).testBit i = (u.testBit i || decide (j = i)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem available {u j : ℕ} (e : u &&& low (j+1) = low j) :
    u.testBit j = false ∧ ∀ i, u.testBit i = false → j ≤ i := by
  have bit (i : ℕ) (h : i ≤ j) : u.testBit i = decide (i < j) := by
    have he := congrArg (fun z : ℕ => z.testBit i) e
    simpa only [Nat.testBit_and, low_bit, decide_eq_true (Nat.lt_succ_of_le h),
      Bool.and_true] using he
  refine ⟨by simp [bit j le_rfl], ?_⟩
  intro i hi
  apply Nat.le_of_not_gt
  intro h
  rw [bit i h.le, decide_eq_true h] at hi
  contradiction

private theorem seek_spec (s p fuel u : ℕ) (h : seek s p fuel u ≠ 0) :
    (u.testBit (seek s p fuel u) = false) ∧
    (s + seek s p fuel u) ∣ p * seek s p fuel u ∧
    ∀ r, u.testBit r = false → (s + r) ∣ p * r → seek s p fuel u ≤ r := by
  induction fuel generalizing u with
  | zero => simp [seek] at h
  | succ fuel ih =>
    rw [seek] at h ⊢
    by_cases he : u &&& low (pick u + 1) = low (pick u)
    · simp only [beq_iff_eq, he, if_true] at h ⊢
      by_cases hd : p * pick u % (s + pick u) = 0
      · simp only [hd, if_true] at h ⊢
        exact ⟨(available he).1, Nat.dvd_of_mod_eq_zero hd,
          fun r hr _ => (available he).2 r hr⟩
      · simp only [hd, if_false] at h ⊢
        obtain ⟨hb, hm, hl⟩ := ih _ h
        rw [mark_bit, Bool.or_eq_false_iff] at hb
        refine ⟨hb.1, hm, fun r hr hdv => hl r ?_ hdv⟩
        have hn : pick u ≠ r := by
          rintro rfl
          exact hd (Nat.mod_eq_zero_of_dvd hdv)
        rw [mark_bit]
        simp [hr, hn]
    · simp only [beq_iff_eq, he, if_false, ne_eq, not_true_eq_false] at h

-- Bit zero stays set to exclude zero from the search.
private def Mask (l : List ℕ) (u : ℕ) : Prop :=
  ∀ i, u.testBit i = true ↔ i = 0 ∨ i ∈ l

private theorem mask_mark {l : List ℕ} {u : ℕ} (h : Mask l u) (j : ℕ) :
    Mask (l ++ [j]) (u ||| (1 <<< j)) := by
  intro i
  simp only [mark_bit, Bool.or_eq_true, h i, decide_eq_true_eq, List.mem_append,
    List.mem_singleton, eq_comm (a := j) (b := i), or_assoc]

private theorem mask_full {l : List ℕ} {u n : ℕ} (h : Mask l u)
    (nd : l.Nodup) (pos : ∀ i ∈ l, 0 < i) :
    u = low (n+1) ↔ l.Perm (List.range' 1 n) := by
  constructor
  · intro hu
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range').mpr
    intro i
    have hi := h i
    rw [hu, low_bit, decide_eq_true_eq] at hi
    rw [List.mem_range']
    constructor
    · intro hm
      have := pos i hm
      have := hi.mpr (Or.inr hm)
      exact ⟨i-1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hi.mp (by omega)).resolve_left (by omega)
  · intro hp
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [h i, hp.mem_iff, List.mem_range', low_bit, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨j,hj,rfl⟩) <;> omega
    · intro hi
      by_cases hi0 : i = 0
      · exact .inl hi0
      · exact .inr ⟨i-1, by omega, by omega⟩

private theorem pick_next {l : List ℕ} {u j : ℕ} (hm : Mask l u)
    (hj : seek l.sum l.prod 17 u = j) (hn : j ≠ 0) :
    next l = j ∧ j ∉ l := by
  have hs := seek_spec l.sum l.prod 17 u (by omega)
  rw [hj] at hs
  obtain ⟨hb, hd, least⟩ := hs
  have fresh : j ∉ l := fun h => by
    have := (hm j).mpr (.inr h)
    simp [hb] at this
  refine ⟨?_, fresh⟩
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, fresh, hd⟩, ?_⟩
  rintro r ⟨hr, hu, hdv⟩
  exact least r (by simp [Bool.eq_false_iff, hm r, hu, hr.ne']) hdv

private def Returns (l : List ℕ) (n k : ℕ) : Prop :=
  ((fun w => w ++ [next w])^[k] l).Perm (List.range' 1 (n + k))

private theorem shift (l : List ℕ) (n k : ℕ) :
    Returns l n (k+1) ↔ Returns (l ++ [next l]) (n+1) k := by
  unfold Returns
  rw [Function.iterate_succ_apply, show n+(k+1) = n+1+k by omega]

-- A nonzero answer certifies both a return and the absence of earlier returns.
private theorem first_spec (fuel n : ℕ) {l : List ℕ} {u d : ℕ} (hm : Mask l u)
    (nd : l.Nodup) (pos : ∀ i ∈ l, 0 < i)
    (hd : first fuel n l.sum l.prod u = d) (hp : 0 < d) :
    Returns l n d ∧ ∀ k, 0 < k → Returns l n k → d ≤ k := by
  induction fuel generalizing n l u d with
  | zero => simp [first] at hd; omega
  | succ fuel ih =>
    rw [first] at hd
    have hj : seek l.sum l.prod 17 u ≠ 0 := by
      intro hz
      simp only [hz, beq_self_eq_true, if_true] at hd
      omega
    obtain ⟨e, fresh⟩ := pick_next hm rfl hj
    have hn : next l ≠ 0 := e.symm ▸ hj
    simp only [← e, beq_iff_eq, hn, if_false] at hd
    let w := l ++ [next l]
    let v := u ||| (1 <<< next l)
    have nw : w.Nodup := by
      simp only [w, List.nodup_append, nd, List.nodup_singleton, List.mem_singleton,
        true_and]
      rintro a ha b rfl hab
      exact fresh (by rwa [← e, ← hab])
    have pw : ∀ i ∈ w, 0 < i := by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact pos i hi
      · have he := List.mem_singleton.mp hi
        omega
    have hv : Mask w v := mask_mark hm _
    have full : v = low (n+2) ↔ Returns l n 1 :=
      mask_full hv nw pw
    by_cases hit : v = low (n+2)
    · have h1 : 1 = d := by
        unfold v at hit
        simpa only [hit, if_true] using hd
      rw [← h1]
      exact ⟨full.mp hit, fun k hk _ => hk⟩
    · let r := first fuel (n+1) w.sum w.prod v
      have cond : (if r = 0 then 0 else r + 1) = d := by
        unfold v at hit
        simpa only [r, w, v, List.sum_append, List.prod_append, List.sum_singleton,
          List.prod_singleton, hit, if_false] using hd
      have hr : 0 < r := by split at cond <;> omega
      rw [if_neg hr.ne'] at cond
      obtain ⟨hret, hmin⟩ := ih (n+1) hv nw pw rfl hr
      rw [← cond]
      refine ⟨(shift l n r).mpr hret, ?_⟩
      rintro (_ | k) hk hk'
      · omega
      have hkn : k ≠ 0 := by
        rintro rfl
        exact hit (full.mpr hk')
      exact Nat.succ_le_succ (hmin k (by omega) ((shift l n k).mp hk'))

private theorem totals (n : ℕ) :
    2 * (List.range' 1 n).sum = n * (n+1) ∧ (List.range' 1 n).prod = fact n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have eq : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [List.range'_concat, one_mul, Nat.add_comm 1 n]
    rw [eq, List.sum_append, List.prod_append, List.sum_singleton, List.prod_singleton,
      Nat.mul_add, ih.1, ih.2]
    exact ⟨by ring, rfl⟩

private theorem prefix_mask (n : ℕ) : Mask (List.range' 1 n) (low (n+1)) := by
  intro i
  rw [low_bit, decide_eq_true_eq, List.mem_range']
  constructor
  · intro hi
    by_cases hi0 : i = 0
    · exact .inl hi0
    · exact .inr ⟨i-1, by omega, by omega⟩
  · rintro (rfl | ⟨j,hj,rfl⟩) <;> omega

private theorem at_index (a k i : ℕ) (hc : check a k = true) (hi : i < k) :
    test (a+i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (check a k && test (a+k)) = true at hc
    obtain ⟨prev, last⟩ := Bool.and_eq_true_iff.mp hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih prev h
    · exact last

private theorem sharp (n : ℕ) (lo : 651 ≤ n) (hi : n ≤ 1250) :
    ∃ d, 0 < d ∧ d ≤ 50 ∧ (d = 50 ↔ n = 917 ∨ n = 1235) ∧
      Returns (List.range' 1 n) n d ∧
      ∀ k, 0 < k → Returns (List.range' 1 n) n k → d ≤ k := by
  have ht := at_index 651 600 (n-651) certified (by omega)
  rw [Nat.add_sub_of_le lo] at ht
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨pos, le⟩, att⟩ := ht
  rw [Bool.eq_iff_iff] at att
  simp only [beq_iff_eq, Bool.or_eq_true] at att
  refine ⟨timeToReturn n, pos, le, att, ?_⟩
  refine first_spec 50 n (prefix_mask n) List.nodup_range' ?_ ?_ pos
  · intro i h
    obtain ⟨j, _, rfl⟩ := List.mem_range'.mp h
    omega
  · obtain ⟨hs, hp⟩ := totals n
    have es : (List.range' 1 n).sum = n*(n+1)/2 := by omega
    rw [es, hp]
    rfl

private theorem any_order (n : ℕ) (lo : 651 ≤ n) (hi : n ≤ 1250)
    (l : List ℕ) (hl : l.Perm (List.range' 1 n)) :
    ∃ d, 0 < d ∧ d ≤ 50 ∧ (d = 50 ↔ n = 917 ∨ n = 1235) ∧
      Returns l n d ∧ ∀ k, 0 < k → Returns l n k → d ≤ k := by
  obtain ⟨d, pos, le, att, ret, least⟩ := sharp n lo hi
  refine ⟨d, pos, le, att, (sameOrbit hl d).trans ret, ?_⟩
  intro k hk hret
  exact least k hk ((sameOrbit hl k).symm.trans hret)

end ReturnTime

theorem OMA.solution : OMA.R_oeis_a253897_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h _ _
  obtain ⟨d, pos, _, _, ret, _⟩ :=
    ReturnTime.any_order (n+50) (by omega) (by omega) _ h
  refine ⟨d, pos, ?_⟩
  rw [Nat.add_comm n d, Function.iterate_add_apply, show d+n+50 = n+50+d by omega]
  exact ret
