import OMAStatements.S_oeis_a377027_c2

-- Reduction oeis-a377027-c2.R1
-- Credit: @minimumnz
-- Source problem: David James Sycamore, OEIS A377027, https://oeis.org/A377027
-- Corrected Lean statement by @mradon1337.
-- The related original thread, https://lefttosolve.com/p/oeis-a377027,
-- includes the propagation observation by @vick33 and prior counting
-- arguments by @lindsaya and others. All code here is written afresh.
--
-- Each first visit points to one past position, which no other first visit
-- uses. Sum the actual distances along these links. On any set of values
-- the sum is bounded by the prefix length times the number of chain starts.
-- For values up to B, products can start only a divisor sum's worth of
-- chains. At length B^2 this is negligible. Thus near-diagonal first
-- visits and the number of ones control the whole mass of small entries.

open OMA.S_oeis_a377027_c2 Finset

namespace OMA.R_oeis_a377027_c2_R1

/-- Along some squares a fixed positive proportion of entries are at most
    the side length. The witness for the small entry can vary with i. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    ∃ A : ℕ, 0 < A ∧ ∀ L : ℕ, ∃ B ≥ L,
      B^2 ≤ A * #{i ∈ Icc 1 (B^2) | a i ≤ B}

/-- Among the first B² positions, copies with lag at most B² / D
    can be made arbitrarily sparse by choosing D sufficiently large. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    ∀ K : ℕ, 0 < K → ∃ D L : ℕ, 0 < D ∧ ∀ B ≥ L,
      K * #{i ∈ Icc 2 (B^2) | count a (i-1) (a (i-1)) = 1 ∧
        D * (i - a (i-1)) ≤ B^2} ≤ B^2

namespace CopyLag

/-- A partial injection on a finite prefix cannot have a large total forward
    displacement unless it misses many target positions. The complement of C
    measures how many chains can start. -/
theorem travel (S C : Finset ℕ) (p : ℕ → ℕ) (N : ℕ)
    (hs : C ⊆ S) (hN : ∀ i ∈ S, i ≤ N)
    (hp : ∀ i ∈ C, p i ∈ S) (ht : ∀ i ∈ C, p i ≤ i)
    (hinj : Set.InjOn p ↑C) :
    ∑ i ∈ C, (i - p i) ≤ (#S - #C) * N := by
  have sub : C.image p ⊆ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hp i hi
  have h1 : (∑ i ∈ C, (i - p i)) + ∑ j ∈ C.image p, j = ∑ i ∈ C, i := by
    rw [sum_image hinj, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (ht i hi)
  have h2 := sum_sdiff (f := fun i : ℕ => i) sub
  have h3 := sum_le_sum_of_subset (f := fun i : ℕ => i) hs
  have h4 := sum_le_card_nsmul (S \ C.image p) (fun i : ℕ => i) N
    (fun i hi => hN i (mem_sdiff.mp hi).1)
  rw [smul_eq_mul, card_sdiff_of_subset sub, card_image_of_injOn hinj] at h4
  omega

/-- Charge long arcs using total travel, independently of how often the
    chains interleave. R bounds the number of positions without an incoming
    arc. Q includes all short arcs by their right endpoints. -/
theorem cut (S C Q : Finset ℕ) (p : ℕ → ℕ) {N : ℕ} (D R : ℕ)
    (hpos : 0 < N) (hs : C ⊆ S) (hN : ∀ i ∈ S, i ≤ N)
    (hp : ∀ i ∈ C, p i ∈ S) (ht : ∀ i ∈ C, p i ≤ i)
    (hinj : Set.InjOn p ↑C) (hr : #S ≤ R + #C)
    (hq : ∀ i ∈ C, D * (i - p i) ≤ N → i ∈ Q) :
    #S ≤ #Q + (D + 1) * R := by
  let F := C.filter fun i => N < D * (i - p i)
  have sub : F ⊆ C := filter_subset _ _
  have hf : #F ≤ D * R := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      N * #F = ∑ _i ∈ F, N := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ F, D * (i - p i) := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ C, D * (i - p i) := sum_le_sum_of_subset sub
      _ = D * ∑ i ∈ C, (i - p i) := (mul_sum _ _ _).symm
      _ ≤ D * ((#S - #C) * N) := Nat.mul_le_mul_left _ (travel S C p N hs hN hp ht hinj)
      _ ≤ D * (R * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N (by omega))
      _ = N * (D * R) := by ac_rfl
  have hc : C ⊆ Q ∪ F := by
    intro i hi
    rcases le_or_gt (D * (i - p i)) N with hh | hh
    · exact mem_union_left _ (hq i hi hh)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, hh⟩)
  have := (card_le_card hc).trans (card_union_le Q F)
  rw [Nat.add_mul, one_mul]
  omega

variable {a : ℕ → ℕ}

theorem rank_step (a : ℕ → ℕ) (n v : ℕ) :
    count a (n + 1) v = count a n v + if a (n + 1) = v then 1 else 0 := by
  have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold count
  rw [e, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem rank_pos (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ count a i (a i) := by
  apply card_pos.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, le_rfl⟩, rfl⟩⟩

theorem rank_le (a : ℕ → ℕ) (i v : ℕ) : count a i v ≤ i := by
  unfold count
  exact (card_filter_le _ _).trans (by simp)

theorem rank_strict {i j v : ℕ} (h : i < j) (hv : a j = v) :
    count a i v < count a j v := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨j, ?_, ?_⟩
  · exact filter_subset_filter _ (Icc_subset_Icc le_rfl h.le)
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, hv⟩
  · simp [h.not_ge]

theorem rank_injective {i j : ℕ} (e : a i = a j)
    (h : count a i (a i) = count a j (a j)) : i = j := by
  rw [e] at h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact ((rank_strict hlt (show a j = a j from rfl)).ne h).elim
  · exact heq
  · exact ((rank_strict hgt e).ne h.symm).elim

theorem position (ha : IsA377027 a) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ a i ∧ a i ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases one : i = 1
    · rw [one, ha.1]
      exact ⟨le_rfl, le_rfl⟩
    have two : 2 ≤ i := by omega
    obtain ⟨f, p, r⟩ := ha.2 i two
    obtain ⟨l, u⟩ := ih (i-1) (by omega) (by omega)
    rcases (rank_pos a (show 1 ≤ i - 1 by omega)).eq_or_lt with e | h
    · rw [f e.symm]
      obtain ⟨l', u'⟩ := ih (a (i-1)) (by omega) l
      exact ⟨l', by omega⟩
    · rcases lt_or_ge (count a (i-1) (a (i-1)) * a (i-1)) i with lt | ge
      · rw [p h lt]
        exact ⟨Nat.mul_pos (by omega) l, lt.le⟩
      · rw [r h ge]
        exact ⟨le_rfl, hi⟩

/-- Every positive rank up to a given count is attained at a visit. -/
theorem at_rank {m v N : ℕ} (hm : 1 ≤ m) (h : m ≤ count a N v) :
    ∃ i, 1 ≤ i ∧ a i = v ∧ count a i v = m := by
  induction N with
  | zero =>
    have := rank_le a 0 v
    omega
  | succ n ih =>
    by_cases large : m ≤ count a n v
    · exact ih large
    rw [rank_step] at h
    by_cases hv : a (n+1) = v
    · refine ⟨n+1, Nat.succ_pos _, hv, ?_⟩
      rw [rank_step]
      simp only [hv, if_true] at h ⊢
      omega
    · simp [hv] at h
      omega

/-- The count of ones generates the labels, then the first appearance of
    any index copies its value to a strictly later position. -/
theorem propagate (ha : IsA377027 a) (hone : ∀ M, ∃ N, M < count a N 1) :
    ∀ m : ℕ, 1 ≤ m → {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite := by
  have seen : ∀ v : ℕ, 1 ≤ v → ∃ i, 1 ≤ i ∧ a i = v := by
    intro v hv
    by_cases e : v = 1
    · exact ⟨1, le_rfl, ha.1.trans e.symm⟩
    obtain ⟨N, hN⟩ := hone v
    obtain ⟨i, hi, h1, hr⟩ := at_rank hv hN.le
    have hv' := hr.symm.le.trans (rank_le a i 1)
    refine ⟨i+1, Nat.succ_pos _, ?_⟩
    have h := (ha.2 (i+1) (by omega)).2.1
    simp only [Nat.add_sub_cancel, h1, hr, mul_one] at h
    exact h (by omega) (by omega)
  have later : ∀ i : ℕ, 1 ≤ i → ∃ j, i < j ∧ a j = a i := by
    intro i hi
    obtain ⟨k, hk, ek⟩ := seen i hi
    have c := rank_pos a hk
    rw [ek] at c
    obtain ⟨t, ht, et, rt⟩ := at_rank le_rfl c
    have u := (position ha ht).2
    rw [et] at u
    have h := (ha.2 (t+1) (by omega)).1
    simp only [Nat.add_sub_cancel, et] at h
    exact ⟨t+1, by omega, h rt⟩
  intro m hm
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  induction b with
  | zero =>
    obtain ⟨i, hi, ei⟩ := seen m hm
    exact ⟨i, ⟨hi, ei⟩, hi⟩
  | succ b ih =>
    obtain ⟨i, ⟨hi, ei⟩, hb⟩ := ih
    obtain ⟨j, hj, ej⟩ := later i hi
    exact ⟨j, ⟨by omega, ej.trans ei⟩, by omega⟩

/-- For a successful product at position i, the value and occurrence rank
    at i-1 determine i uniquely. Count the possible pairs under a hyperbola. -/
theorem product_bound (ha : IsA377027 a) {P : Finset ℕ} (B : ℕ)
    (prod : ∀ i ∈ P, 2 ≤ i ∧ a i ≤ B ∧
      a i = count a (i-1) (a (i-1)) * a (i-1)) :
    #P ≤ ∑ v ∈ Icc 1 B, B / v := by
  let T := (Icc 1 B).sigma fun v => Icc 1 (B / v)
  let pair : ℕ → (Σ _ : ℕ, ℕ) := fun i => ⟨a (i-1), count a (i-1) (a (i-1))⟩
  have maps : Set.MapsTo pair ↑P ↑T := by
    intro i hi
    obtain ⟨lo, up, e⟩ := prod i hi
    rw [e] at up
    have hx := (position ha (show 1 ≤ i-1 by omega)).1
    have hr := rank_pos a (show 1 ≤ i-1 by omega)
    have hu := (Nat.mul_le_mul_right (a (i-1)) hr).trans up
    rw [one_mul] at hu
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hx, hu⟩,
      mem_Icc.mpr ⟨hr, (Nat.le_div_iff_mul_le hx).mpr up⟩⟩
  have inj : Set.InjOn pair ↑P := by
    intro i hi j hj eq
    have lo := (prod i hi).1
    have lo' := (prod j hj).1
    have e : a (i-1) = a (j-1) := congrArg Sigma.fst eq
    have r : count a (i-1) (a (i-1)) = count a (j-1) (a (j-1)) :=
      congrArg (fun p : (Σ _ : ℕ, ℕ) => p.2) eq
    have := rank_injective e r
    omega
  have h := card_le_card_of_injOn pair maps inj
  simpa [T, card_sigma, Nat.card_Icc] using h

/-- A finite comparison between the visits to values at most B, fast
    returns from first visits, and the number of ones. No density
    assumption is needed. The parameter D controls the maximum lag N/D
    counted as fast. -/
theorem small_visits (ha : IsA377027 a) {N : ℕ} (hpos : 0 < N) (B D : ℕ) :
    #{i ∈ Icc 1 N | a i ≤ B} ≤
      #{i ∈ Icc 2 N | count a (i-1) (a (i-1)) = 1 ∧ D * (i - a (i-1)) ≤ N} +
        (D + 1) * (count a N 1 + ∑ v ∈ Icc 1 B, B / v) := by
  let S := (Icc 1 N).filter fun i => a i ≤ B
  let C := S.filter fun i => 2 ≤ i ∧ count a (i-1) (a (i-1)) = 1
  let P := S.filter fun i => 2 ≤ i ∧ a i = count a (i-1) (a (i-1)) * a (i-1)
  let O := (Icc 1 N).filter fun i => a i = 1
  let p : ℕ → ℕ := fun i => a (i-1)
  have hN : ∀ i ∈ S, i ≤ N := fun _ hi => (mem_Icc.mp (mem_filter.mp hi).1).2
  have sub : C ⊆ S := filter_subset _ _
  have data : ∀ i ∈ C, p i ∈ S ∧ p i ≤ i := by
    intro i hi
    obtain ⟨hs, lo, first⟩ := mem_filter.mp hi
    have copy := (ha.2 i lo).1 first
    have hb := (mem_filter.mp hs).2
    rw [copy] at hb
    obtain ⟨l, u⟩ := position ha (show 1 ≤ i-1 by omega)
    have bound := hN i hs
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨l, u.trans ((Nat.sub_le i 1).trans bound)⟩, hb⟩, u.trans (Nat.sub_le _ _)⟩
  have inj : Set.InjOn p ↑C := by
    intro i hi j hj eq
    obtain ⟨_, li, fi⟩ := mem_filter.mp hi
    obtain ⟨_, lj, fj⟩ := mem_filter.mp hj
    have eq' : a (i-1) = a (j-1) := eq
    have := rank_injective eq' (fi.trans fj.symm)
    omega
  have bound : #P ≤ ∑ v ∈ Icc 1 B, B / v := by
    apply product_bound ha
    intro i hi
    obtain ⟨hs, lo, e⟩ := mem_filter.mp hi
    exact ⟨lo, (mem_filter.mp hs).2, e⟩
  have cover : S ⊆ (O ∪ P) ∪ C := by
    intro i hi
    obtain ⟨mem, _⟩ := mem_filter.mp hi
    by_cases one : a i = 1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem, one⟩))
    have lo : 2 ≤ i := by
      have l := (mem_Icc.mp mem).1
      have : i ≠ 1 := fun e => one ((congrArg a e).trans ha.1)
      omega
    rcases (rank_pos a (show 1 ≤ i - 1 by omega)).eq_or_lt with e | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, lo, e.symm⟩)
    · have lt := lt_of_not_ge (fun ge => one ((ha.2 i lo).2.2 h ge))
      exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hi, lo, (ha.2 i lo).2.1 h lt⟩))
  refine cut S C _ p D _ hpos sub hN (fun i hi => (data i hi).1)
    (fun i hi => (data i hi).2) inj ?_ ?_
  · exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le O P).trans (Nat.add_le_add (le_refl #O) bound)) (le_refl #C)))
  · intro i hi fast
    obtain ⟨hs, lo, first⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, hN i hs⟩, first, fast⟩

/-- Split the hyperbola at a free integer K. For a fixed K the first
    K rows together contribute at most K*B pairs. -/
theorem hyperbola (B K : ℕ) (hb : K*K < B) :
    K * (∑ v ∈ Icc 1 B, B / v) < 2 * B^2 := by
  have c : #((Icc 1 B).filter fun v => v ≤ K) ≤ K := by
    have h : (Icc 1 B).filter (fun v => v ≤ K) ⊆ Icc 1 K := by
      intro i hi
      obtain ⟨mem, le⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp mem).1, le⟩
    simpa using card_le_card h
  calc
    K * (∑ v ∈ Icc 1 B, B / v) = ∑ v ∈ Icc 1 B, K * (B / v) := mul_sum _ _ _
    _ ≤ ∑ v ∈ Icc 1 B, (B + if v ≤ K then K * B else 0) := by
      apply sum_le_sum
      intro v _
      split
      · exact (Nat.mul_le_mul_left K (Nat.div_le_self _ _)).trans (Nat.le_add_left _ _)
      · rw [Nat.add_zero]
        exact (Nat.mul_le_mul_right _ (show K ≤ v by omega)).trans (Nat.mul_div_le B v)
    _ = B * B + #((Icc 1 B).filter fun v => v ≤ K) * (K * B) := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ B * B + K * (K * B) := Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ c)
    _ < B * B + B * B := by
      rw [← Nat.mul_assoc]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hb (by omega)) _
    _ = 2 * B^2 := by ring

/-- A finite density certificate. Abundant small entries and a deficit of
    short copies force a proportion of ones, with explicit constants. -/
theorem force_ones (ha : IsA377027 a) (B A D : ℕ)
    (large : (4 * A * (D+1)) * (4 * A * (D+1)) < B)
    (mass : B^2 ≤ A * #{i ∈ Icc 1 (B^2) | a i ≤ B})
    (sparse : 4 * A * #{i ∈ Icc 2 (B^2) | count a (i-1) (a (i-1)) = 1 ∧
      D * (i - a (i-1)) ≤ B^2} ≤ B^2) :
    B^2 < 4 * A * (D+1) * count a (B^2) 1 := by
  have bp : 0 < B := by omega
  have hb := small_visits ha (N := B^2) (by positivity) B D
  have est := hyperbola B (4 * A * (D+1)) large
  have u0 := Nat.mul_le_mul_left 4 mass
  rw [← Nat.mul_assoc] at u0
  have u := u0.trans (Nat.mul_le_mul_left (4 * A) hb)
  rw [Nat.mul_add, ← Nat.mul_assoc (4 * A) (D+1), Nat.mul_add (4 * A * (D+1))] at u
  omega

end CopyLag

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027_c2.main := by
  intro hsmall hshort a ha
  obtain ⟨A, hA, many⟩ := hsmall a ha
  obtain ⟨D, L, _, few⟩ := hshort a ha (4 * A) (by positivity)
  apply CopyLag.propagate ha
  intro M
  let K := 4 * A * (D+1)
  obtain ⟨B, hB, mass⟩ := many (L + K*K + K*M + 1)
  have high : K*K < B := by omega
  have hp : 1 ≤ B := by omega
  have above : K*M < B^2 := by
    have le : B ≤ B^2 := by simpa [pow_two] using Nat.mul_le_mul_left B hp
    omega
  have forced := CopyLag.force_ones ha B A D high mass (few B (by omega))
  refine ⟨B^2, ?_⟩
  by_contra! small
  exact (above.trans forced).not_ge (Nat.mul_le_mul_left K small)

end OMA.R_oeis_a377027_c2_R1
