import OMAStatements.S_oeis_a377027

-- Credit: @sunidhiashtekar

/-!
# A377027 via the asymptotic density of ones

A reset-free tail cannot have positive lower density of ones. Linear supply
first bounds every fixed occurrence rank by a linear time. By taking
divisible labels, each fixed rank can then reach a common linear deadline.
A rank larger than that common coefficient contradicts the reset-free
capacity bound. The two remaining obligations are positive upper density
and a regularity result that rules out a zero lower density in this case.

Source: https://oeis.org/A377027
The base lemmas below come from @vick33's merged R1 reduction. This file
includes their proofs so its only import is the root statement.
-/

namespace OMA.R_oeis_a377027_R3.Base
open S_oeis_a377027

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

private theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_first {a : ℕ → ℕ} {n v : ℕ}
    (hn : n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}) (hfirst : ∀ i < n, i ∉ {n : ℕ | 1 ≤ n ∧ a n = v}) : count a n v = 1 := by
  unfold count
  rw [show (Finset.Icc 1 n).filter (fun i => a i = v) = {n} by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, hin⟩, hiv⟩
      exact eq_of_le_of_not_lt hin (fun h => hfirst i h ⟨hi, hiv⟩)
    · rintro rfl
      exact ⟨⟨hn.1, le_rfl⟩, hn.2⟩]
  simp

/-- At the first occurrence of index j, the next term copies the value at j. -/
theorem later_copy {a : ℕ → ℕ} (ha : IsA377027 a) {j : ℕ}
    (represented : ({n : ℕ | 1 ≤ n ∧ a n = j}).Nonempty) :
    ∃ k, j < k ∧ a k = a j := by
  classical
  let i := Nat.find represented
  have hi : i ∈ {n : ℕ | 1 ≤ n ∧ a n = j} := Nat.find_spec represented
  have hfirst : ∀ t < i, t ∉ {n : ℕ | 1 ≤ n ∧ a n = j} := fun t ht => Nat.find_min represented ht
  have hji : j ≤ i := hi.2 ▸ (term_bounds ha i hi.1).2.1
  have hnovel := (ha.2 (i + 1) (by have := hi.1; omega)).1
  rw [Nat.add_sub_cancel, hi.2] at hnovel
  exact ⟨i + 1, by omega, hnovel (count_first hi hfirst)⟩

/-- Coverage of the positive integers implies recurrence of every value. -/
theorem recurrent_of_surjective {a : ℕ → ℕ} (ha : IsA377027 a)
    (hs : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty) :
    ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite := by
  intro m hm
  obtain ⟨start, hstart⟩ := hs m hm
  have later : ∀ j ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, ∃ k ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, j < k := by
    intro j hj
    obtain ⟨k, hjk, hcopy⟩ := later_copy ha (hs j hj.1)
    exact ⟨k, ⟨by have := hj.1; omega, hcopy.trans hj.2⟩, hjk⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero => exact ⟨start, hstart, hstart.1⟩
  | succ n ih =>
    obtain ⟨j, hj, hnj⟩ := ih
    obtain ⟨k, hk, hjk⟩ := later j hj
    exact ⟨k, hk, by omega⟩

theorem count_unbounded {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite) (m : ℕ) :
    ∃ n, m ≤ count a n v := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
    refine ⟨j, ?_⟩
    have hmono : m ≤ count a (j - 1) v := hi.trans (count_mono (by omega))
    have hj1 : j - 1 + 1 = j := by have := hj.1; omega
    have hstep := count_succ a (j - 1) v
    rw [hj1, if_pos hj.2] at hstep
    omega

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

/-- The m-th occurrence of one produces m, for m ≥ 2. -/
theorem nth_occurrence {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite)
    {m : ℕ} (hm : 1 ≤ m) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m :=
  count_reaches hm (count_unbounded hinf m)

theorem surjective_of_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a)
    (hones : ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite) : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty := by
  intro m hm
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, le_rfl, ha.1⟩
  obtain ⟨n, hn, hcount⟩ := nth_occurrence hones hm
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  have hprod := (ha.2 (n + 1) (by have := hn.1; omega)).2.1
  rw [Nat.add_sub_cancel, hn.2, hcount, mul_one] at hprod
  have hle : m ≤ n := hcount ▸ count_le a n 1
  exact hprod (by omega) (by omega)

theorem recurrent_iff_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a) :
    (∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite) ↔ ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite :=
  ⟨fun h => h 1 le_rfl, fun h => recurrent_of_surjective ha (surjective_of_one_recurrent ha h)⟩

end OMA.R_oeis_a377027_R3.Base

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R3.Base

namespace OMA.R_oeis_a377027_R3.Density

theorem product_source_value {a : ℕ → ℕ} (ha : IsA377027 a) {i v : ℕ}
    (h : (1 ≤ i ∧ 2 ≤ count a i (a i) ∧ v = count a i (a i) * a i ∧ v < i + 1)) : a (i + 1) = v := by
  obtain ⟨hi, hc, hv, ht⟩ := h
  have hstep := (ha.2 (i + 1) (by omega)).2.1
  rw [Nat.add_sub_cancel] at hstep
  exact (hstep hc (hv ▸ ht)).trans hv.symm

theorem bounded_occurrence_rank {a : ℕ → ℕ} {N d k : ℕ}
    (hk : 1 ≤ k) (h : k ≤ count a N d) :
    ∃ i ≤ N, 1 ≤ i ∧ a i = d ∧ count a i d = k := by
  classical
  have hex : ∃ i, k ≤ count a i d := ⟨N, h⟩
  let i := Nat.find hex
  have hiN : i ≤ N := Nat.find_min' hex h
  have hic : k ≤ count a i d := Nat.find_spec hex
  have hi : 1 ≤ i := by
    by_contra hzero
    have heq : i = 0 := by omega
    rw [heq, count_zero] at hic
    omega
  have hprev : count a (i - 1) d < k :=
    Nat.lt_of_not_ge (Nat.find_min hex (show i - 1 < i by omega))
  have hstep := count_succ a (i - 1) d
  rw [show i - 1 + 1 = i by omega] at hstep
  split at hstep
  · rename_i hvalue
    exact ⟨i, hiN, hi, hvalue, by omega⟩
  · omega

/-- A sufficiently large candidate product cannot have reset before the specified cutoff. -/
theorem divisor_threshold_source {a : ℕ → ℕ} (ha : IsA377027 a)
    {T N v d k : ℕ} (hlarge : T * T < v)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) →
      count a i (a i) * a i < i + 1)
    (hk : 2 ≤ k) (hd : k * d = v) (hcount : k ≤ count a N d) :
    ∃ i ≤ N, a i = d ∧ (1 ≤ i ∧ 2 ≤ count a i (a i) ∧ v = count a i (a i) * a i ∧ v < i + 1) := by
  obtain ⟨i, hiN, hi, hvalue, hrank⟩ := bounded_occurrence_rank (by omega) hcount
  have hci := count_le a i d
  have hdi := (term_bounds ha i hi).2.1
  have hTi : T < i := by
    by_contra hh
    have hiT : i ≤ T := by omega
    have hkT : k ≤ T := by omega
    have hdT : d ≤ T := by omega
    have hle : v ≤ T * T := hd ▸ Nat.mul_le_mul hkT hdT
    omega
  have hc2 : 2 ≤ count a i (a i) := by simpa [hvalue, hrank] using hk
  have hprod : count a i (a i) * a i < i + 1 := hnoReset i hTi hc2
  rw [hvalue, hrank, hd] at hprod
  exact ⟨i, hiN, hvalue, hi, hc2, by rw [hvalue, hrank, hd], hprod⟩

/-- Distinct proper divisors that reach the required rank contribute distinct copies. -/
theorem divisor_thresholds_le_count {a : ℕ → ℕ} (ha : IsA377027 a)
    {T N v : ℕ} (hlarge : T * T < v)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) →
      count a i (a i) * a i < i + 1)
    (D : Finset ℕ) (hD : ∀ d ∈ D, ∃ k, 2 ≤ k ∧ k * d = v ∧ k ≤ count a N d) :
    D.card ≤ count a (N + 1) v := by
  classical
  have witness (d : D) : ∃ i ≤ N, a i = (d : ℕ) ∧ (1 ≤ i ∧ 2 ≤ count a i (a i) ∧ v = count a i (a i) * a i ∧ v < i + 1) := by
    obtain ⟨k, hk, hd, hr⟩ := hD d d.property
    exact divisor_threshold_source ha hlarge hnoReset hk hd hr
  let f (d : D) : ((Finset.Icc 1 (N + 1)).filter fun t => a t = v) :=
    ⟨(witness d).choose + 1, by
      obtain ⟨hiN, _, hs⟩ := (witness d).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        product_source_value ha hs⟩⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro d e heq
  have hie : (witness d).choose = (witness e).choose :=
    Nat.add_right_cancel (congrArg Subtype.val heq)
  exact Subtype.ext ((witness d).choose_spec.2.1.symm.trans
    ((congrArg a hie).trans (witness e).choose_spec.2.1))

/-- A reset-free tail gives a linear capacity bound on the copies of every large label. -/
theorem count_weight_le_of_no_reset {a : ℕ → ℕ} (ha : IsA377027 a)
    {T N v : ℕ} (hlarge : T * T < v)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) →
      count a i (a i) * a i < i + 1) :
    count a N v * v ≤ N := by
  by_cases hzero : count a N v = 0
  · simp [hzero]
  obtain ⟨i, hiN, hi, hvalue, hrank⟩ := bounded_occurrence_rank (by omega) (le_refl (count a N v))
  have hvi : v ≤ i := hvalue ▸ (term_bounds ha i hi).2.1
  by_cases hone : count a N v = 1
  · simpa [hone] using hvi.trans hiN
  have hTi : T < i := (Nat.le_mul_self T).trans_lt (hlarge.trans_le hvi)
  have hc2 : 2 ≤ count a i (a i) := by rw [hvalue, hrank]; omega
  have hprod := hnoReset i hTi hc2
  rw [hvalue, hrank] at hprod
  omega

theorem represented_by_linear_one_supply {a : ℕ → ℕ} (ha : IsA377027 a)
    {H : ℕ} (supply : ∀ v : ℕ, 1 ≤ v → v ≤ count a (H * v) 1)
    {v : ℕ} (hv : 1 ≤ v) : ∃ i, 1 ≤ i ∧ i ≤ H * v + 1 ∧ a i = v := by
  by_cases hone : v = 1
  · subst v
    exact ⟨1, le_rfl, by omega, ha.1⟩
  obtain ⟨i, hiH, hi, hiOne, hiCount⟩ := bounded_occurrence_rank hv (supply v hv)
  have hvI : v ≤ i := hiCount ▸ count_le a i 1
  have hsource : (1 ≤ i ∧ 2 ≤ count a i (a i) ∧ v = count a i (a i) * a i ∧ v < i + 1) := by
    refine ⟨hi, ?_, ?_, by omega⟩
    · rw [hiOne, hiCount]
      omega
    · simp [hiOne, hiCount]
  exact ⟨i + 1, by omega, by omega, product_source_value ha hsource⟩

theorem copy_by_linear_one_supply {a : ℕ → ℕ} (ha : IsA377027 a)
    {H : ℕ} (supply : ∀ v : ℕ, 1 ≤ v → v ≤ count a (H * v) 1)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ i, j ≤ i ∧ i + 1 ≤ H * j + 2 ∧ a (i + 1) = a j := by
  obtain ⟨i, hi, hiH, hiv⟩ := represented_by_linear_one_supply ha supply hj
  let P : ℕ → Prop := fun x => 1 ≤ x ∧ a x = j
  classical
  have hP : ∃ x, P x := ⟨i, hi, hiv⟩
  let first := Nat.find hP
  have hfirst := Nat.find_spec hP
  have hfirstI : first ≤ i := Nat.find_min' hP ⟨hi, hiv⟩
  have hfirstJ : j ≤ first := hfirst.2 ▸ (term_bounds ha first hfirst.1).2.1
  have hnovel := (ha.2 (first + 1) (by have := hfirst.1; omega)).1
  rw [Nat.add_sub_cancel, hfirst.2] at hnovel
  exact ⟨first, hfirstJ, by omega, hnovel (count_first hfirst (fun x hx => Nat.find_min hP hx))⟩

/-- Linear supply of ones bounds the arrival time of every fixed occurrence rank linearly. -/
theorem uniform_rank_bound {a : ℕ → ℕ} (ha : IsA377027 a)
    {H : ℕ} (supply : ∀ v : ℕ, 1 ≤ v → v ≤ count a (H * v) 1) :
    ∀ k : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∀ v, 1 ≤ v → k ≤ count a (D * v) v := by
  intro k
  induction k with
  | zero => exact ⟨1, le_rfl, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨D, hD, hbound⟩ := ih
    refine ⟨(H + 2) * D, Nat.mul_pos (by omega) (by omega), ?_⟩
    intro v hv
    by_cases hk : k = 0
    · subst k
      obtain ⟨i, hi, hiH, hiv⟩ := represented_by_linear_one_supply ha supply hv
      have hcapacity : H * v + 1 ≤ (H + 2) * D * v := by
        calc
          H * v + 1 ≤ (H + 2) * v := by rw [Nat.add_mul]; omega
          _ ≤ (H + 2) * D * v :=
            Nat.mul_le_mul_right v (Nat.le_mul_of_pos_right _ (by omega))
      have hcount := count_pos (a := a) hi
      rw [hiv] at hcount
      exact hcount.trans_le (count_mono (hiH.trans hcapacity))
    have hk1 : 1 ≤ k := by omega
    obtain ⟨j, hjD, hj, hjv, hjRank⟩ := bounded_occurrence_rank hk1 (hbound v hv)
    obtain ⟨i, hji, hiH, hiv⟩ := copy_by_linear_one_supply ha supply hj
    have hcap : H * j + 2 ≤ (H + 2) * D * v := by
      calc
        H * j + 2 ≤ (H + 2) * j := by rw [Nat.add_mul]; omega
        _ ≤ (H + 2) * (D * v) := Nat.mul_le_mul_left _ hjD
        _ = _ := by rw [Nat.mul_assoc]
    have hc : k ≤ count a i v := hjRank ▸ count_mono hji
    have hs := count_succ a i v
    rw [hiv, hjv, if_pos rfl] at hs
    have ht : k + 1 ≤ count a (i + 1) v := by omega
    exact ht.trans (count_mono (hiH.trans hcap))

/-- At least `k` distinct product sources reach `v` when the specified ranks of
the divisors are all available. Source `1` provides the first of these copies. -/
theorem count_of_proper_divisor_ranks {a : ℕ → ℕ} (ha : IsA377027 a)
    {T N v k : ℕ} (hlarge : T * T < v) (hk : 2 ≤ k) (hkv : k < v)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) →
      count a i (a i) * a i < i + 1)
    (hones : v ≤ count a N 1)
    (hproper : ∀ m, 2 ≤ m → m ≤ k → ∃ d, m * d = v ∧ m ≤ count a N d) :
    k ≤ count a (N + 1) v := by
  let f (m : ℕ) := if m = 1 then 1 else v / m
  have hsource (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k) :
      m * f m = v ∧ m ≤ count a N (f m) := by
    obtain ⟨d, hd, hrank⟩ := hproper m hm hmk
    have hf : f m = d := by
      dsimp [f]
      rw [if_neg (by omega), ← hd, Nat.mul_div_cancel_left _ (by omega)]
    simpa only [hf] using And.intro hd hrank
  have hne (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k) : f m ≠ 1 := by
    intro heq
    have hmul := (hsource m hm hmk).1
    rw [heq, mul_one] at hmul
    omega
  let I := Finset.Icc 1 k
  have hinj : (I : Set ℕ).InjOn f := by
    intro m hm n hn hf
    have hmI : 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp hm
    have hnI : 1 ≤ n ∧ n ≤ k := Finset.mem_Icc.mp hn
    by_cases hm1 : m = 1
    · by_contra hmn
      have hn2 : 2 ≤ n := by omega
      exact hne n hn2 hnI.2 (by simpa [f, hm1] using hf.symm)
    by_cases hn1 : n = 1
    · exact False.elim (hne m (by omega) hmI.2 (by simpa [f, hn1] using hf))
    have hmul := (hsource m (by omega) hmI.2).1
    have hnMul := (hsource n (by omega) hnI.2).1
    have hp : 0 < f n := by
      by_contra! hnzero
      rw [show f n = 0 by omega, mul_zero] at hnMul
      omega
    exact Nat.eq_of_mul_eq_mul_right hp (calc
      m * f n = m * f m := congrArg (m * ·) hf.symm
      _ = v := hmul
      _ = n * f n := hnMul.symm)
  have hD : ∀ d ∈ I.image f, ∃ r, 2 ≤ r ∧ r * d = v ∧ r ≤ count a N d := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have hmI : 1 ≤ m ∧ m ≤ k := Finset.mem_Icc.mp hm
    by_cases hm1 : m = 1
    · exact ⟨v, by omega, by simp [f, hm1], by simpa [f, hm1] using hones⟩
    have hm2 : 2 ≤ m := by omega
    exact ⟨m, hm2, hsource m hm2 hmI.2⟩
  have hcard : (I.image f).card = k := by
    rw [Finset.card_image_of_injOn hinj]
    simp [I, Nat.card_Icc]
  simpa [hcard] using divisor_thresholds_le_count ha hlarge hnoReset (I.image f) hD

/-- Under a last reset, higher occurrence ranks can be reached by a common
linear deadline on progressions with sufficient divisibility. -/
theorem fast_ranks_on_multiples {a : ℕ → ℕ} (ha : IsA377027 a) {H T : ℕ}
    (supply : ∀ v : ℕ, 1 ≤ v → v ≤ count a (H * v) 1)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1) :
    ∀ k : ℕ, ∃ M : ℕ, T * T < M ∧
      ∀ v, 0 < v → M ∣ v → k ≤ count a ((H + 2) * v) v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : 2 ≤ k
    · classical
      obtain ⟨D, hD, hDfast⟩ := uniform_rank_bound ha supply k
      have lower (m : Finset.Ico 2 k) : ∃ M : ℕ, T * T < M ∧
          ∀ v, 0 < v → M ∣ v → (m : ℕ) ≤ count a ((H + 2) * v) v :=
        ih m (Finset.mem_Ico.mp m.property).2
      choose modulus hmod hfast using lower
      let A : ℕ := ∏ m : Finset.Ico 2 k, (m : ℕ) * modulus m
      have hA : 0 < A := by
        apply Finset.prod_pos
        intro m _
        have hm := (Finset.mem_Ico.mp m.property).1
        have hmodPos := hmod m
        exact Nat.mul_pos (by omega) (by omega)
      have hAfactor (m : Finset.Ico 2 k) : (m : ℕ) * modulus m ∣ A :=
        Finset.dvd_prod_of_mem (fun m : Finset.Ico 2 k => (m : ℕ) * modulus m)
          (Finset.mem_univ m)
      let B := T * T + k + D + 1
      let M := A * B * k ^ D
      have hAB : B ≤ A * B := Nat.le_mul_of_pos_left _ hA
      have hM : B ≤ M := hAB.trans (Nat.le_mul_of_pos_right _ (by positivity))
      refine ⟨M, by dsimp [B] at hM; omega, ?_⟩
      intro v hv hMv
      obtain ⟨w, hw⟩ := hMv
      have hwpos : 0 < w := by
        by_contra! hzero
        rw [show w = 0 by omega, mul_zero] at hw
        omega
      let base := A * B * w
      have hbase : B ≤ base := hAB.trans (Nat.le_mul_of_pos_right _ hwpos)
      have hbasepos : 0 < base := by dsimp [B] at hbase; omega
      have hvbase : v = base * k ^ D := by
        rw [hw]
        dsimp [M, base]
        ac_rfl
      let deadline := (H + 1) * v
      have hExp (e : ℕ) : e ≤ k ^ e := by
        induction e with
        | zero => simp
        | succ e he =>
          have hp : 0 < k ^ e := by positivity
          calc
            e + 1 ≤ k ^ e * 2 := by omega
            _ ≤ k ^ e * k := Nat.mul_le_mul_left _ hk
            _ = k ^ (e + 1) := (pow_succ k e).symm
      have hBaseTime : D * base ≤ deadline := by
        calc
          D * base = base * D := Nat.mul_comm _ _
          _ ≤ base * k ^ D := Nat.mul_le_mul_left _ (hExp D)
          _ = v := hvbase.symm
          _ ≤ deadline := Nat.le_mul_of_pos_left _ (by omega)
      have levels (e : ℕ) (heD : e ≤ D) :
          k ≤ count a (deadline + e) (base * k ^ e) := by
        induction e with
        | zero => simpa using (hDfast base hbasepos).trans (count_mono hBaseTime)
        | succ e hprev =>
          let x := base * k ^ (e + 1)
          have hxv : x ≤ v := by
            rw [hvbase]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) heD)
          have hxb : base ≤ x := Nat.le_mul_of_pos_right _ (by positivity)
          have hlarge : T * T < x := by dsimp [B] at hbase; omega
          have hkx : k < x := by dsimp [B] at hbase; omega
          have hxpos : 1 ≤ x := by omega
          have hOneTime : H * x ≤ deadline + e := by
            have := Nat.mul_le_mul_left H hxv
            dsimp [deadline]
            rw [Nat.add_mul]
            omega
          have hOne := (supply x hxpos).trans (count_mono hOneTime)
          have hAdiv : A ∣ x := ⟨B * w * k ^ (e + 1), by dsimp [x, base]; ac_rfl⟩
          have hproper (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k) :
              ∃ d, m * d = x ∧ m ≤ count a (deadline + e) d := by
            by_cases heq : m = k
            · subst m
              refine ⟨base * k ^ e, ?_, hprev (by omega)⟩
              dsimp [x]
              rw [pow_succ, ← Nat.mul_assoc]
              ac_rfl
            let j : Finset.Ico 2 k := ⟨m, Finset.mem_Ico.mpr ⟨hm, by omega⟩⟩
            obtain ⟨q, hq⟩ := (hAfactor j).trans hAdiv
            let d := modulus j * q
            have hmd : m * d = x := by
              change x = (m * modulus j) * q at hq
              simpa only [d, Nat.mul_assoc] using hq.symm
            have hdpos : 0 < d := by
              by_contra! hh
              rw [show d = 0 by omega, mul_zero] at hmd
              omega
            have h2 : 2 * d ≤ v := (Nat.mul_le_mul_right d hm).trans (by simpa [hmd] using hxv)
            have hTime : (H + 2) * d ≤ deadline + e := by
              have hdv : d ≤ v := by omega
              have hmul := Nat.mul_le_mul_left H hdv
              dsimp [deadline]
              rw [Nat.add_mul, Nat.add_mul]
              omega
            have hRank := hfast j d hdpos (show modulus j ∣ d from ⟨q, rfl⟩)
            exact ⟨d, hmd, hRank.trans (count_mono hTime)⟩
          have hnext := count_of_proper_divisor_ranks ha hlarge hk hkx hnoReset hOne hproper
          simpa only [x, Nat.add_assoc] using hnext
      have hDdeadline : deadline + D ≤ (H + 2) * v := by
        have hbasev : base ≤ v := by
          rw [hvbase]
          exact Nat.le_mul_of_pos_right _ (by positivity)
        have hDv : D ≤ v := by dsimp [B] at hbase; omega
        dsimp [deadline]
        rw [Nat.add_mul, Nat.add_mul]
        omega
      have hfinal := levels D le_rfl
      rw [← hvbase] at hfinal
      exact hfinal.trans (count_mono hDdeadline)
    · refine ⟨T * T + 1, by omega, ?_⟩
      intro v hv _
      obtain ⟨i, hi, hiH, hiv⟩ := represented_by_linear_one_supply ha supply hv
      have hTime : H * v + 1 ≤ (H + 2) * v := by rw [Nat.add_mul]; omega
      have hRank := count_pos (a := a) hi
      rw [hiv] at hRank
      exact (show k ≤ count a i v by omega).trans (count_mono (hiH.trans hTime))

/-- Linear supply of ones contradicts the capacity bounds of any reset-free tail. -/
theorem no_reset_tail_excludes_linear_one_supply {a : ℕ → ℕ} (ha : IsA377027 a)
    {H T : ℕ}
    (supply : ∀ v : ℕ, 1 ≤ v → v ≤ count a (H * v) 1)
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1) :
    False := by
  obtain ⟨M, hM, hfast⟩ := fast_ranks_on_multiples ha supply hnoReset (H + 3)
  have hpos : 0 < M := by omega
  have hcount := hfast M hpos dvd_rfl
  have hcapacity := count_weight_le_of_no_reset (N := (H + 2) * M) ha hM hnoReset
  have hcontr := (Nat.mul_le_mul_right M hcount).trans hcapacity
  rw [Nat.add_mul, Nat.add_mul] at hcontr
  omega

/-- Any reset-free tail has zero lower asymptotic density of ones, expressed
without real division as arbitrarily late failures of each linear bound. -/
theorem arbitrarily_sparse_one_prefixes {a : ℕ → ℕ} (ha : IsA377027 a) {T : ℕ}
    (hnoReset : ∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1)
    (H K : ℕ) (hH : 0 < H) : ∃ n, K ≤ n ∧ H * count a n 1 < n := by
  by_contra! hbound
  let L := H + K + 1
  have supply (v : ℕ) (hv : 1 ≤ v) : v ≤ count a (L * v) 1 := by
    have hLv : L ≤ L * v := Nat.le_mul_of_pos_right _ (by omega)
    have hKn : K ≤ L * v := by dsimp [L] at hLv ⊢; omega
    have hHn : H * v ≤ L * v := Nat.mul_le_mul_right _ (by dsimp [L]; omega)
    exact Nat.le_of_mul_le_mul_left (hHn.trans (hbound _ hKn)) hH
  exact no_reset_tail_excludes_linear_one_supply ha supply hnoReset

end OMA.R_oeis_a377027_R3.Density

namespace OMA.R_oeis_a377027_R3

open S_oeis_a377027

/-- A sequence with a last reset has positive upper density of ones. -/
def H1 : Prop :=
  ∀ a, IsA377027 a → ∀ T, (∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1) → (∃ H : ℕ, 0 < H ∧ ∀ K : ℕ, ∃ n, K ≤ n ∧ n ≤ H * count a n 1)

/-- In a reset-free tail, positive upper density of ones forces positive lower density. -/
def H2 : Prop :=
  ∀ a, IsA377027 a → ∀ T, (∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1) →
    (∃ H : ℕ, 0 < H ∧ ∀ K : ℕ, ∃ n, K ≤ n ∧ n ≤ H * count a n 1) → (∃ H : ℕ, 0 < H ∧ ∃ K : ℕ, ∀ n, K ≤ n → n ≤ H * count a n 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027.main := by
  intro h1 h2 a ha
  let resets := {n : ℕ | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
    n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}
  have hresets : resets.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro T
    by_contra! hlast
    have htail : (∀ i, T < i → 2 ≤ count a i (a i) → count a i (a i) * a i < i + 1) := by
      intro i hi hcount
      by_contra! hprod
      have hmem : i + 1 ∈ resets := by
        change 2 ≤ i + 1 ∧ 2 ≤ count a (i + 1 - 1) (a (i + 1 - 1)) ∧
          i + 1 ≤ count a (i + 1 - 1) (a (i + 1 - 1)) * a (i + 1 - 1)
        simpa only [Nat.add_sub_cancel] using (And.intro (by omega) ⟨hcount, hprod⟩)
      have := hlast (i + 1) hmem
      omega
    obtain ⟨H, hH, K, hbound⟩ := h2 a ha T htail (h1 a ha T htail)
    obtain ⟨n, hn, hlt⟩ := OMA.R_oeis_a377027_R3.Density.arbitrarily_sparse_one_prefixes ha htail H K hH
    exact (not_lt_of_ge (hbound n hn)) hlt
  refine ⟨hresets, (OMA.R_oeis_a377027_R3.Base.recurrent_iff_one_recurrent ha).2 (hresets.mono ?_)⟩
  intro n hn
  obtain ⟨hn2, hcount, hprod⟩ := hn
  exact ⟨by omega, (ha.2 n hn2).2.2 hcount hprod⟩

end OMA.R_oeis_a377027_R3
