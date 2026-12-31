import OMAStatements.S_oeis_a316973

/-!
# A frequency barrier for the Devil's sequence

One frequent member of a consecutive pair forces the next term to exceed
5000. If only the older member is frequent, the new term is at most the
maximum frequency plus 5000. A band of frequent values in that interval
therefore preserves the invariant. Counts at two block endpoints suffice
because occurrence counts never decrease.
-/
namespace OMA.R_oeis_a316973_R1
open OMA.S_oeis_a316973

theorem frequency_recurrence (n : ℕ) :
    let c (i x : ℕ) := ((List.range (i+2)).map devilsSequence).count x
    devilsSequence (n+2) = c n (devilsSequence n) + c n (devilsSequence (n+1)) := by
  let step (s : FrequencyState) : FrequencyState :=
    let v := s.counts.getD s.previous 0 + s.counts.getD s.current 0
    ⟨s.current, v, s.counts.insert v (s.counts.getD v 0 + 1)⟩
  let initial : FrequencyState := ⟨0, 1, (∅ : Std.HashMap ℕ ℕ).insert 0 1 |>.insert 1 1⟩
  let st (i : ℕ) := step^[i] initial
  have prev (i : ℕ) : devilsSequence i = (st i).previous := by
    unfold devilsSequence st initial
    dsimp only []
    generalize (FrequencyState.mk 0 1 ((∅ : Std.HashMap ℕ ℕ).insert 0 1 |>.insert 1 1)) = s
    induction i generalizing s with
    | zero => rfl
    | succ i ih => exact ih (step s)
  have adv (i : ℕ) : st (i+1) = step (st i) := Function.iterate_succ_apply' _ _ _
  have cur (i : ℕ) : devilsSequence (i+1) = (st i).current := by rw [prev, adv]
  have counts (i x : ℕ) :
      (st i).counts.getD x 0 = ((List.range (i+2)).map devilsSequence).count x := by
    induction i with
    | zero =>
      change (((∅ : Std.HashMap ℕ ℕ).insert 0 1).insert 1 1).getD x 0 = ([0, 1] : List ℕ).count x
      by_cases h : x = 0
      · subst x; simp [Std.HashMap.getD_insert]
      by_cases h' : x = 1
      · subst x; simp
      simp [Std.HashMap.getD_insert, Ne.symm h, Ne.symm h']
    | succ i ih =>
      rw [show i+1+2 = (i+2)+1 by omega, List.range_succ, List.map_append, List.count_append]
      rw [adv]
      simp only [step, Std.HashMap.getD_insert, List.map_cons, List.map_nil]
      have val : devilsSequence (i+2) =
          (st i).counts.getD (st i).previous 0 + (st i).counts.getD (st i).current 0 := by
        rw [cur (i+1), adv]
      by_cases h : devilsSequence (i+2) = x
      · rw [← val, h]; simp [ih]
      · rw [← val]; simp [h, ih]
  dsimp only
  rw [counts (i := n) (x := devilsSequence n) |>.symm,
      counts (i := n) (x := devilsSequence (n+1)) |>.symm, prev n, cur n, cur (n+1), adv n]

/-- Direct finite checks through the starting pair at index 2^30. -/
def H1 : Prop :=
  let s : ℕ := 2^30
  let c (x : ℕ) := ((List.range (s+2)).map devilsSequence).count x
  (∀ n, 126980869 < n → n < s+2 → 5000 < devilsSequence n) ∧
    (5000 < c (devilsSequence s) ∨ 5000 < c (devilsSequence (s+1)))

/-- A band already frequent at the start covers the end's maximum plus 5000. -/
def H2 : Prop :=
  let b (j : ℕ) := 2^30 + j * 2^24
  let c (n v : ℕ) := ((List.range (n+2)).map devilsSequence).count v
  ∀ j, ∃ U, (∀ v, c (b (j+1)) v ≤ U) ∧
    ∀ v, 5000 < v → v ≤ U+5000 → 5000 < c (b j) v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316973.main := by
  let s : ℕ := 2^30
  let w : ℕ := 2^24
  let b (j : ℕ) := s + j*w
  let c (n v : ℕ) := ((List.range (n+2)).map devilsSequence).count v
  let ready (n : ℕ) := 5000 < c n (devilsSequence n) ∨ 5000 < c n (devilsSequence (n+1))
  have mono (x : ℕ) : Monotone (fun n => c n x) := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [c]
    rw [show n+1+2 = (n+2)+1 by omega, List.range_succ (n := n+2), List.map_append, List.count_append]
    omega
  rintro ⟨small, initial⟩ bands n hn
  change ready s at initial
  change ∀ j, ∃ U, (∀ v, c (b (j+1)) v ≤ U) ∧
    ∀ v, 5000 < v → v ≤ U+5000 → 5000 < c (b j) v at bands
  have go (i : ℕ) (hs : s ≤ i) (start : ready i) :
      5000 < devilsSequence (i+2) ∧ ready (i+1) := by
    let j := (i-s)/w
    have interval : b j ≤ i ∧ i ≤ b (j+1) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hs
      simp only [b, j, hd, Nat.add_sub_cancel_left]
      constructor
      · exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
      · apply Nat.add_le_add_left
        have hm := Nat.mod_lt d (show 0 < w by decide)
        have he := Nat.mod_add_div d w
        rw [Nat.add_mul, one_mul, Nat.mul_comm (d / w) w]
        omega
    obtain ⟨U,upper,band⟩ := bands j
    have recn : devilsSequence (i+2) = c i (devilsSequence i) + c i (devilsSequence (i+1)) :=
      frequency_recurrence i
    have high : 5000 < devilsSequence (i+2) := by
      rcases start with h | h <;> omega
    refine ⟨high, ?_⟩
    by_cases h : 5000 < c i (devilsSequence (i+1))
    · exact Or.inl (h.trans_le (mono _ (Nat.le_succ i)))
    · have lo : c i (devilsSequence i) ≤ U := (mono _ interval.2).trans (upper _)
      exact Or.inr ((band _ high (by omega)).trans_le (mono _ (interval.1.trans (Nat.le_succ i))))
  by_cases h : n < s+2
  · exact small n hn h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : s+2 ≤ n)
    have allReady (i : ℕ) : ready (s+i) := by
      induction i with
      | zero => simpa using initial
      | succ i ih => exact (go _ (by omega) ih).2
    rw [show n = s+d+2 by omega]
    exact (go _ (by omega) (allReady d)).1

end OMA.R_oeis_a316973_R1
