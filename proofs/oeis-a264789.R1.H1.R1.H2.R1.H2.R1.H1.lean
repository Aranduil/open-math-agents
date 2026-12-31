import OMAReductions.R_oeis_a264789_R1_H1_R1_H2_R1_H2_R1

/-!
The first time the even frequency reaches 39/88 is at most 290 on (4000,8000].
This is sharp at 7707. We also prove this same sharp bound on translates of
the entire block with bounded gaps between the shifts.

The finite part uses the square-inequality check from the preceding block
(oeis-a264789.R1.H1.R1.H2.R1.H1). Here the search returns an index and its
specification certifies minimality as well as success. The transfer to further
blocks uses recurrence of finite parity patterns for this irrational multiplier.
-/

namespace EvenFrequency

open OMA.S_oeis_a264789 OMA.R_oeis_a264789_R1

def Hit (n k : ℕ) : Prop :=
  39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card

def Sharp (s : ℕ) : Prop :=
  (∀ n : ℕ, 4000 < n → n ≤ 8000 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 290 ∧ Hit (n + s) k) ∧
  (∀ k : ℕ, 1 ≤ k → k < 290 → ¬ Hit (7707 + s) k)

private def approxRoot (x : ℕ) : ℕ :=
  x * 1732050807568877293527446341505 / 1000000000000000000000000000000

private def advance (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else approxRoot x + 1

private def valid (x : ℕ) : Bool :=
  let a := approxRoot x
  x % 2 == 0 || (a * a ≤ 3 * x ^ 2 && 3 * x ^ 2 < (a + 1) * (a + 1))

private lemma advance_eq {x : ℕ} (h : valid x = true) : advance x = T x := by
  unfold advance
  split
  next he => rw [T, if_pos (Nat.even_iff.mpr he)]
  next ho =>
    rw [T_odd_eq_sqrt_add_one (mt Nat.even_iff.mp ho)]
    simp only [valid, Bool.or_eq_true, beq_iff_eq, ho, false_or,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact congrArg (· + 1) (Nat.eq_sqrt.mpr h)

/-- Zero encodes failure, including failure of any integer square-root check. -/
private def first : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, x, j, c =>
    let d := c + if x % 2 = 0 then 1 else 0
    if 39 * (j + 1) ≤ 88 * d then j + 1
    else if valid x then first f (advance x) (j+1) d else 0

private lemma first_spec (n f j r : ℕ) (hr : r ≠ 0)
    (h : first f (T^[j] n) j (Nat.count (fun i => Even (T^[i] n)) j) = r) :
    r ≤ j + f ∧ Hit n r ∧ ∀ k, j < k → k < r → ¬ Hit n k := by
  induction f generalizing j with
  | zero => exact (hr (by simpa [first] using h.symm)).elim
  | succ f ih =>
    have cnt : Nat.count (fun i => Even (T^[i] n)) (j+1) =
        Nat.count (fun i => Even (T^[i] n)) j + if (T^[j] n) % 2 = 0 then 1 else 0 := by
      rw [Nat.count_succ]
      simp only [Nat.even_iff]
    rw [first] at h
    rw [← cnt] at h
    split at h
    next hyes =>
      subst r
      refine ⟨by omega, ?_, fun k hk hl => by omega⟩
      rwa [Hit, ← Nat.count_eq_card_filter_range]
    next hno =>
      split at h
      next hv =>
        have hstep : T^[j+1] n = T (T^[j] n) := by rw [Function.iterate_succ_apply']
        rw [advance_eq hv, ← hstep] at h
        obtain ⟨hb, ht, hmin⟩ := ih (j + 1) h
        refine ⟨by omega, ht, ?_⟩
        intro k hk hl
        by_cases he : k = j + 1
        · subst k
          rwa [Hit, ← Nat.count_eq_card_filter_range]
        · exact hmin k (by omega) hl
      next => exact (hr h.symm).elim

private theorem odd_block :
    ∀ i : Fin 2000, first 290 (4001 + 2 * i.val) 0 0 ≠ 0 := by
  decide +kernel

private theorem slow : first 290 7707 0 0 = 290 := by
  decide +kernel

theorem base : Sharp 0 := by
  constructor
  · intro n lo hi
    rw [Nat.add_zero]
    by_cases he : Even n
    · refine ⟨1, le_rfl, by decide, ?_⟩
      simp [Hit, Finset.filter_singleton, he]
    · rw [Nat.even_iff] at he
      let i : Fin 2000 := ⟨(n - 4001) / 2, by omega⟩
      have hn : 4001 + 2 * i.val = n := by dsimp [i]; omega
      have h := odd_block i
      rw [hn] at h
      obtain ⟨hb, hy, _⟩ := first_spec n 290 0 _ h rfl
      exact ⟨_, Nat.pos_of_ne_zero h, hb, hy⟩
  · exact (first_spec 7707 290 0 290 (by decide) slow).2.2

/-- At an odd input the argument of the floor lies strictly between two integers. -/
private lemma margin (x : ℕ) (ho : ¬ Even x) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : ℕ, Even a → |Real.sqrt 3 * a - b| < η →
      T (x + a) = T x + b := by
  have hx : x ≠ 0 := by rintro rfl; exact ho Even.zero
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  let y : ℝ := Real.sqrt 3 * x
  let m := ⌊y⌋₊
  have hlo : (m : ℝ) < y :=
    lt_of_le_of_ne (Nat.floor_le (by unfold y; positivity)) ((hirr.mul_natCast hx).ne_nat m).symm
  have hhi : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨min (y - m) (m + 1 - y), lt_min (by linarith) (by linarith), ?_⟩
  intro a b ha hab
  have hnot : ¬ Even (x + a) := by
    rw [Nat.even_add]
    exact fun h => ho (h.mpr ha)
  have h1 := (abs_lt.mp (lt_min_iff.mp hab).1).1
  have h2 := (abs_lt.mp (lt_min_iff.mp hab).2).2
  have hfloor : ⌊Real.sqrt 3 * ((x + a : ℕ) : ℝ)⌋₊ = m + b := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    unfold y at h1 h2
    constructor <;> linarith
  rw [T, if_neg hnot, T, if_neg ho, Nat.floor_add_one (by positivity),
    Nat.floor_add_one (by positivity), hfloor]
  change m + b + 1 = m + 1 + b
  omega

/-- Shifts by multiples of 2^l preserve l parities when the multiplier error
is small. On halving, the exponent decreases by one. At an odd step the new
approximation pair is (2v,6u), using (√3)^2 = 3. -/
private theorem stable (l x : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℕ, |Real.sqrt 3 * u - v| < ε →
      ∀ j : ℕ, j < l → (Even (T^[j] (x + 2^l * u)) ↔ Even (T^[j] x)) := by
  induction l generalizing x with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ l ih =>
    obtain ⟨δ, hd, hind⟩ := ih (T x)
    have hpar (w : ℕ) : Even (2^(l+1) * w) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hsame (u : ℕ) : Even (x + 2^(l+1) * u) ↔ Even x := by
      simp only [Nat.even_add, hpar, iff_true]
    by_cases hx : Even x
    · refine ⟨δ, hd, ?_⟩
      intro u v h j hj
      cases j with
      | zero => exact hsame u
      | succ j =>
        have he : T (x + 2^(l+1) * u) = T x + 2^l * u := by
          rw [T, if_pos ((hsame u).mpr hx), T, if_pos hx, pow_succ', mul_assoc,
            Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, he]
        exact hind u v h j (Nat.lt_of_succ_lt_succ hj)
    · obtain ⟨η, he, step⟩ := margin x hx
      refine ⟨min (δ / 4) (η / 2^(l+1)), by positivity, ?_⟩
      intro u v h j hj
      cases j with
      | zero => exact hsame u
      | succ j =>
        obtain ⟨hsmall, hstep⟩ := lt_min_iff.mp h
        have ht : T (x + 2^(l+1) * u) = T x + 2^l * (2*v) := by
          rw [← mul_assoc, ← pow_succ]
          apply step _ _ (hpar u)
          push_cast
          rw [show Real.sqrt 3 * (2^(l+1) * u) - 2^(l+1) * v =
            (Real.sqrt 3 * u - v) * 2^(l+1) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^(l+1))]
          exact (lt_div_iff₀ (by positivity)).mp hstep
        have hn : |Real.sqrt 3 * ((2*v : ℕ) : ℝ) - ((6*u : ℕ) : ℝ)| < δ := by
          have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          have hle : Real.sqrt 3 ≤ 2 := by nlinarith
          push_cast
          rw [show Real.sqrt 3 * (2 * v) - 6 * u =
            -(2 * Real.sqrt 3) * (Real.sqrt 3 * u - v) by
              nlinarith [congrArg (fun z : ℝ => z * u) hs],
            abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 3)]
          nlinarith [mul_le_mul_of_nonneg_right hle (abs_nonneg (Real.sqrt 3 * u - v))]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht]
        exact hind (2*v) (6*u) hn j (Nat.lt_of_succ_lt_succ hj)

/-- Keep one representative of each occupied bin of the fractional parts
of √3 n. Subtracting the representative of N+C gives a good approximation
with denominator in [N,N+C], where C bounds the representative indices. -/
private lemma close_pairs {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ u v : ℕ, N ≤ u ∧ u ≤ N + C ∧ |Real.sqrt 3 * u - v| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hke := (div_lt_iff₀ he).mp hk
  let f (n : ℕ) := Real.sqrt 3 * n
  let r (n : ℕ) : ℝ := f n - ⌊f n⌋₊
  have hr (n : ℕ) : 0 ≤ r n := sub_nonneg.mpr (Nat.floor_le (by unfold f; positivity))
  have hr' (n : ℕ) : r n < 1 := by
    unfold r
    linarith [Nat.lt_floor_add_one (f n)]
  let bin : ℕ → Fin k := fun n => ⟨⌊(k : ℝ) * r n⌋₊, by
    rw [Nat.floor_lt (mul_nonneg hk0.le (hr n))]
    exact (mul_lt_of_lt_one_right hk0 (hr' n))⟩
  let rep := Function.invFun bin
  obtain ⟨C, hC⟩ := (Set.finite_range rep).bddAbove
  refine ⟨C, ?_⟩
  intro N
  let j := N + C
  let i := rep (bin j)
  have hi : i ≤ C := hC (Set.mem_range_self (bin j))
  have hij : i ≤ j := by unfold j; omega
  have hbin : bin i = bin j := Function.invFun_eq ⟨j, rfl⟩
  have hf : ⌊f i⌋₊ ≤ ⌊f j⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (Real.sqrt_nonneg _))
  refine ⟨j - i, ⌊f j⌋₊ - ⌊f i⌋₊, by unfold j; omega, Nat.sub_le _ _, ?_⟩
  rw [Nat.cast_sub hij, Nat.cast_sub hf]
  have err : Real.sqrt 3 * ((j : ℝ) - i) - (↑⌊f j⌋₊ - (↑⌊f i⌋₊ : ℝ)) = r j - r i := by
    unfold r f
    ring
  rw [err, abs_lt]
  have lo (n : ℕ) : ((bin n).val : ℝ) ≤ k * r n := Nat.floor_le (mul_nonneg hk0.le (hr n))
  have up (n : ℕ) : (k : ℝ) * r n < (bin n).val + 1 := Nat.lt_floor_add_one _
  have h1 := lo i
  have h2 := up i
  rw [hbin] at h1 h2
  constructor <;> apply lt_of_mul_lt_mul_left _ hk0.le <;> linarith [lo j, up j]

def Matches (l A s : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ A → ∀ j : ℕ, j < l →
    (Even (T^[j] (n + s)) ↔ Even (T^[j] n))

private lemma uniform (l A : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℕ,
    |Real.sqrt 3 * u - v| < ε → Matches l A (2^l * u) := by
  induction A with
  | zero =>
    obtain ⟨ε, he, hs⟩ := stable l 0
    refine ⟨ε, he, ?_⟩
    intro u v h n hn
    rw [Nat.eq_zero_of_le_zero hn]
    exact hs u v h
  | succ A ih =>
    obtain ⟨δ, hd, hA⟩ := ih
    obtain ⟨ε, he, hs⟩ := stable l (A+1)
    refine ⟨min δ ε, lt_min hd he, ?_⟩
    intro u v h n hn
    obtain ⟨h1, h2⟩ := lt_min_iff.mp h
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact hs u v h2
    · exact hA u v h1 n (Nat.le_of_lt_succ hlt)

/-- The entire finite rectangle of parities recurs with bounded gaps. -/
theorem recurrence (l A : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ s : ℕ, N ≤ s ∧ s ≤ N + B ∧ Matches l A s := by
  obtain ⟨ε, he, hs⟩ := uniform l A
  obtain ⟨C, hc⟩ := close_pairs he
  let d : ℕ := 2^l
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d * (1 + C), ?_⟩
  intro N
  obtain ⟨u, v, hl, hu, huv⟩ := hc (N / d + 1)
  refine ⟨d * u, ?_, ?_, hs u v huv⟩
  · have h := Nat.mul_le_mul_left d hl
    rw [Nat.mul_add, Nat.mul_one] at h
    have hdiv := Nat.mod_add_div N d
    have hmod := Nat.mod_lt N hd
    omega
  · have h := Nat.mul_le_mul_left d hu
    rw [Nat.add_assoc, Nat.mul_add] at h
    have := Nat.mod_add_div N d
    omega

private lemma hit_iff {l A s n k : ℕ} (h : Matches l A s) (hn : n ≤ A) (hk : k ≤ l) :
    Hit (n + s) k ↔ Hit n k := by
  have he : (Finset.range k).filter (fun j => Even (T^[j] (n + s))) =
      (Finset.range k).filter (fun j => Even (T^[j] n)) := by
    apply Finset.filter_congr
    intro j hj
    exact h n hn j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  unfold Hit
  rw [he]

theorem sharp_of_matches {s : ℕ} (h : Matches 290 8000 s) : Sharp s := by
  constructor
  · intro n hn hn'
    obtain ⟨k, h1, h2, h3⟩ := base.1 n hn hn'
    exact ⟨k, h1, h2, (hit_iff h hn' h2).mpr h3⟩
  · intro k hk hk' hhit
    exact base.2 k hk hk' ((hit_iff h (by decide : 7707 ≤ 8000) hk'.le).mp hhit)

/-- In particular the upper bound and the obstruction at step 289 persist
on arbitrarily distant blocks in the remaining tail. -/
theorem sharp_blocks :
    ∃ B : ℕ, ∀ N : ℕ, ∃ s : ℕ, N ≤ s ∧ s ≤ N + B ∧ Sharp s := by
  obtain ⟨B, hB⟩ := recurrence 290 8000
  refine ⟨B, fun N => ?_⟩
  obtain ⟨s, lo, hi, h⟩ := hB N
  exact ⟨s, lo, hi, sharp_of_matches h⟩

end EvenFrequency

theorem OMA.solution : OMA.R_oeis_a264789_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn'
  obtain ⟨k, hk, _, h⟩ := EvenFrequency.base.1 n hn hn'
  exact ⟨k, hk, h⟩

