import OMAReductions.R_oeis_a255370_R1_H1_R1

-- Step oeis-a255370.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a255370.R1.H1.R1
-- Credit: @HoganV

/-!
# Axial extension in the coprime spiral

Sources: https://oeis.org/A255370 and https://oeis.org/A257112.

Use a coordinate frame turning with the spiral. All earlier axial cells
are behind us or to our right. Given a cell two steps away, its midpoint
cannot use any of its primes. At most one other immediate neighbor can
interfere. This neighbor is a knight move from the two-step cell, so it
cannot contain all its primes. The product of the available primes works
for every two-step cell simultaneously.
-/

namespace SpiralAxis

open OMA.S_oeis_a255370 SpiralProgress

abbrev near (d : ℤ × ℤ) := d.1.natAbs + d.2.natAbs = 1
abbrev far (d : ℤ × ℤ) :=
  (d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2)
abbrev jump (d : ℤ × ℤ) :=
  (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1)

/-! ## The geometry of the earlier cells -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L56-L57 (via LTS Wiki)
lemma moves_succ (r : ℕ) : moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ]

abbrev ml (r : ℕ) := (moves r).length
abbrev ms (r : ℕ) := (moves r).sum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L62-L64 (via LTS Wiki)
lemma len_succ (r : ℕ) : ml (r+1) = ml r + (r/2+1) := by
  unfold ml
  simp [moves_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L66-L68 (via LTS Wiki)
lemma sum_succ (r : ℕ) : ms (r+1) = ms r + (r/2+1) • dir r := by
  unfold ms
  rw [moves_succ, List.sum_append, List.sum_replicate]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L70-L73 (via LTS Wiki)
lemma len_ge (r : ℕ) : r ≤ ml r := by
  induction r with
  | zero => omega
  | succ r ih => rw [len_succ]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L75-L82 (via LTS Wiki)
lemma take_stable {r s k : ℕ} (hrs : r ≤ s) (hk : k ≤ ml r) : (moves s).take k = (moves r).take k := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have he := congrArg List.length ih
    simp only [List.length_take, min_eq_left hk] at he
    have hh : k ≤ (moves s).length := by omega
    rw [moves_succ, List.take_append_of_le_length hh, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a324480.lean#L84-L91 (via LTS Wiki)
lemma run_pos {r k : ℕ} (h₁ : ml r ≤ k) (h₂ : k ≤ ml (r+1)) :
    pos k = ms r + (k - ml r) • dir r := by
  have h := len_ge r
  have hd : k - ml r ≤ r/2+1 := by rw [len_succ] at h₂; omega
  unfold pos
  rw [take_stable (r := r+1) (by omega) h₂, moves_succ, List.take_append,
    List.take_of_length_le h₁, List.take_replicate, min_eq_left hd,
    List.sum_append, List.sum_replicate]

/-- First coordinate points along the run, second to the right. -/
def frame (r : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if r%4 = 0 then (x.1, -x.2) else if r%4 = 1 then (-x.2, -x.1)
  else if r%4 = 2 then (-x.1, x.2) else (x.2, x.1)

lemma translate (r t : ℕ) (x y : ℤ × ℤ) :
    frame r (x - (y + t • dir r)) =
      ((frame r (x-y)).1 - t, (frame r (x-y)).2) := by
  unfold frame dir
  split_ifs <;> apply Prod.ext <;> simp <;> omega

lemma turn (r : ℕ) (x : ℤ × ℤ) :
    frame (r+1) x = ((frame r x).2, -(frame r x).1) := by
  unfold frame
  split_ifs <;> simp <;> omega

lemma frame_zero (r : ℕ) : frame r 0 = 0 := by
  unfold frame
  split_ifs <;> rfl

lemma on_run (r i : ℕ) :
    frame r (ms r + (i-ml r) • dir r - ms r) = (((i-ml r : ℕ) : ℤ), 0) := by
  rw [add_sub_cancel_left]
  unfold frame dir
  split_ifs <;> apply Prod.ext <;> simp

/-- At each turn the whole previous path is strictly on the right of
the new run. The upper bounds turn into lower bounds at the next corner. -/
lemma box (r i : ℕ) (hi : i < ml r) :
    let v := frame r (pos i - ms r)
    0 ≤ v.1 ∧ v.1 ≤ (r/2 : ℕ) ∧ 0 < v.2 ∧ v.2 ≤ ((r+1)/2 : ℕ) := by
  induction r with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ r ih =>
    dsimp only
    rw [sum_succ, turn, translate]
    by_cases h : i < ml r
    · have := ih h
      dsimp only at this ⊢
      omega
    · rw [run_pos (le_of_not_gt h) hi.le, on_run]
      rw [len_succ] at hi
      dsimp only
      omega

lemma past (n : ℕ) : ∃ r, ∀ i < n,
    let z := frame r (pos i - pos n)
    0 < z.2 ∨ (z.2 = 0 ∧ z.1 < 0) := by
  have ex : ∃ r, n < ml (r+1) := ⟨n, Nat.lt_of_succ_le (len_ge _)⟩
  let r := Nat.find ex
  have hn : n < ml (r+1) := Nat.find_spec ex
  have lo : ml r ≤ n := by
    by_cases e : r = 0
    · rw [e]; exact Nat.zero_le _
    have h := Nat.find_min ex (show r-1 < r by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r), not_lt] at h
  refine ⟨r, ?_⟩
  intro i hi
  dsimp only
  rw [run_pos lo hn.le, translate]
  by_cases h : i < ml r
  · exact .inl (box r i h).2.2.1
  · rw [run_pos (le_of_not_gt h) (hi.trans hn).le, on_run]
    exact .inr ⟨rfl, by dsimp; omega⟩

lemma pos_inj : Function.Injective pos := by
  have sep (i j : ℕ) (h : i < j) : pos i ≠ pos j := by
    intro he
    obtain ⟨r, hr⟩ := past j
    have hh := hr i h
    simp [he, frame_zero] at hh
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (sep _ _ h he).elim
  · exact h
  · exact (sep _ _ h he.symm).elim

lemma frame_sub (r : ℕ) (x y : ℤ × ℤ) : frame r (x-y) = frame r x - frame r y := by
  unfold frame
  split_ifs <;> apply Prod.ext <;> simp <;> omega

lemma frame_props (r : ℕ) (d : ℤ × ℤ) :
    (near (frame r d) ↔ near d) ∧ (far (frame r d) ↔ far d) ∧
    (jump (frame r d) ↔ jump d) ∧ (frame r d = 0 ↔ d = 0) := by
  unfold frame
  split_ifs <;> simp [near, far, jump, Prod.ext_iff, add_comm, and_comm, or_comm]

/-- For any earlier two-step cell `j`, all immediate neighbors are
adjacent to `j` except at most one, which is a knight move from `j`. -/
lemma geometry {n j : ℕ} (hj : j < n) (hf : far (pos j - pos n)) :
    ∃ V : ℕ → Prop, (∀ i k, V i → V k → i = k) ∧
      ∀ i < n, near (pos i - pos n) →
        near (pos j - pos i) ∨ (jump (pos j - pos i) ∧ V i) := by
  obtain ⟨r, hr⟩ := past n
  let f := fun i => frame r (pos i - pos n)
  have hjf : f j = (-2,0) ∨ f j = (0,2) := by
    have h := hr j hj
    have e := (frame_props r _).2.1.mpr hf
    simp only [Prod.ext_iff, f, far] at *
    omega
  have unique (v : ℤ × ℤ) (i k : ℕ) (hi : f i = v) (hk : f k = v) : i = k := by
    apply pos_inj
    apply sub_eq_zero.mp
    apply (frame_props r _).2.2.2.mp
    rw [← sub_sub_sub_cancel_right (pos i) (pos k) (pos n), frame_sub]
    exact sub_eq_zero.mpr (hi.trans hk.symm)
  let v : ℤ × ℤ := if f j = (-2,0) then (0,1) else (-1,0)
  refine ⟨fun i => f i = v, unique v, ?_⟩
  intro i hi hn
  have hif : f i = (-1,0) ∨ f i = (0,1) := by
    have h := hr i hi
    have e := (frame_props r _).1.mpr hn
    simp only [Prod.ext_iff, f, near] at *
    omega
  have diff : frame r (pos j - pos i) = f j - f i := by
    unfold f
    rw [← frame_sub, sub_sub_sub_cancel_right]
  rw [← (frame_props r _).1, ← (frame_props r _).2.2.1, diff]
  change near (f j - f i) ∨ (jump (f j - f i) ∧ f i = v)
  unfold v near jump
  rcases hjf with e | e <;> rcases hif with h | h <;> rw [e, h] <;> decide

/-! ## Certifying the prefix through the last reservation

The positivity of `a n` does not by itself rule out a zero before a
reservation. Check the initial greedy minima, including the comparisons
with future reserved cells, rather than assuming the printed terms.
-/

def initial : List ℕ :=
  [1,2,11,4,55,6,25,8,165,14,3,16,15,26,5,12,35,18,7,22,21,32,9]

def spot (i : ℕ) : ℤ × ℤ :=
  [(0,0),(1,0),(1,-1),(0,-1),(-1,-1),(-1,0),(-1,1),(0,1),(1,1),
   (2,1),(2,0),(2,-1),(2,-2),(1,-2),(0,-2),(-1,-2),(-2,-2),(-2,-1),
   (-2,0),(-2,1),(-2,2),(-1,2),(0,2)].getD i 0

set_option maxRecDepth 4000 in
lemma spot_eq : ∀ i < 23, pos i = spot i := by decide +kernel

def legal (n m : ℕ) : Prop :=
  0 < m ∧ m ∉ initial.take n ∧ (∀ j < 23, initVal j ≠ m) ∧
    ∀ j < 23, j ≠ n → (j < n ∨ initVal j ≠ 0) →
      let d := spot j - spot n
      let y := val (initial.take n) j
      (near d → m.Coprime y) ∧ (far d → ¬ m.Coprime y) ∧
      (jump d → ¬ StrictConn m y)

set_option synthInstance.maxSize 2048 in
instance (n m : ℕ) : Decidable (legal n m) := by
  unfold legal StrictConn near far jump
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma minima : ∀ n < 23,
    let m := initial.getD n 0
    if initVal n ≠ 0 then initVal n = m
    else legal n m ∧ ∀ k < m, ¬ legal n k := by
  decide +kernel

lemma legal_iff {n : ℕ} (hn : n < 23) (m : ℕ) :
    legal n m ↔ 0 < m ∧ m ∉ initial.take n ∧ (∀ j, initVal j ≠ m) ∧ Ok (initial.take n) m := by
  have len : (initial.take n).length = n := by
    rw [List.length_take, min_eq_left (show n ≤ initial.length from hn.le)]
  unfold Ok
  simp only [len]
  constructor
  · rintro ⟨posm, fresh, seeds, good⟩
    refine ⟨posm, fresh, ?_, ?_⟩
    · intro j
      by_cases hj : j < 23
      · exact seeds j hj
      · rw [no_seed (by omega : 23 ≤ j)]
        exact posm.ne
    · intro j diff occ
      have hj : j < 23 := by
        by_contra! h
        rw [no_seed h] at occ
        omega
      rw [spot_eq j hj, spot_eq n hn]
      exact good j hj diff occ
  · rintro ⟨posm, fresh, seeds, good⟩
    refine ⟨posm, fresh, fun j _ => seeds j, ?_⟩
    intro j hj diff occ
    have := good j diff occ
    rw [spot_eq j hj, spot_eq n hn] at this
    exact this

lemma initial_step {n : ℕ} (hn : n < 23) : next (initial.take n) = initial.getD n 0 := by
  have len : (initial.take n).length = n := by
    rw [List.length_take, min_eq_left (show n ≤ initial.length from hn.le)]
  have cert := minima n hn
  dsimp only at cert
  rw [next, len]
  by_cases h : initVal n ≠ 0
  · rw [if_pos h] at cert ⊢
    exact cert
  rw [if_neg h] at cert ⊢
  let S := {m : ℕ | 0 < m ∧ m ∉ initial.take n ∧ (∀ j, initVal j ≠ m) ∧ Ok (initial.take n) m}
  have mem : initial.getD n 0 ∈ S := (legal_iff hn _).mp cert.1
  exact le_antisymm (Nat.sInf_le mem) (le_of_not_gt fun lt =>
    cert.2 _ lt ((legal_iff hn _).mpr (Nat.sInf_mem ⟨_, mem⟩)))

lemma initial_tab (n : ℕ) (hn : n ≤ 23) : tab n = initial.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < initial.length := hn
    rw [tab, ih (by omega), initial_step (by omega), List.take_succ_eq_append_getElem lt]
    simp [List.getD_eq_getElem?_getD, lt]

noncomputable abbrev b (i : ℕ) := a (i+1)

lemma initial_b {i : ℕ} (hi : i < 23) : b i = initial.getD i 0 := by
  rw [b, term_next, initial_tab i hi.le, initial_step hi]

lemma positive {n i : ℕ} (live : 0 < a n) (hi : i < n) (ne : i ≠ 0) : 1 < b i := by
  by_cases small : i < 23
  · rw [initial_b small]
    exact (show ∀ j < 23, j ≠ 0 → 1 < initial.getD j 0 by decide) i small ne
  have h : 0 < a (i+1) := by
    by_contra! hz
    have h0 := SpiralGeometry.zero_tail (i := i) (by omega) (by omega) (n-i-1)
    rw [show i+(n-i-1)+1 = n by omega] at h0
    omega
  have diff : 1 ≠ a (i+1) := (mem_allowed (by omega : 23 ≤ i) h).2.2.1 0
  unfold b
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/oeis-a275877.lean#L17-L27 (via LTS Wiki)
lemma tab_get (n j : ℕ) (h : j < n) : (tab n).getD j 0 = b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (show j ≤ n by omega) with hj | he
    · rw [tab]
      change (tab n ++ [next (tab n)])[j]?.getD 0 = _
      rw [List.getElem?_append_left (by simpa [length_tab] using hj)]
      exact ih hj
    · subst j
      rfl

lemma val_eq {n j : ℕ} (h : j < n) : val (tab n) j = b j := by
  rw [val, length_tab, if_pos h, tab_get n j h]

def compatible (i j : ℕ) : Prop :=
  (near (pos i - pos j) → (b i).Coprime (b j)) ∧
  (jump (pos i - pos j) → ¬ StrictConn (b i) (b j))

/- The seeds 9 and 6 (indices 22 and 5) are a knight move apart.
The support of 9 is contained in that of 6. Only the indicated direction
of non-containment is needed below, with 5 excluded as the near cell. -/
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
lemma initial_compat : ∀ i < 23, ∀ j < 23,
    (near (spot i - spot j) → (initial.getD i 0).Coprime (initial.getD j 0)) ∧
    (jump (spot i - spot j) → j ≠ 5 → 1 < initial.getD i 0 → 1 < initial.getD j 0 →
      ¬ (initial.getD i 0).primeFactors ⊆ (initial.getD j 0).primeFactors) := by
  unfold near jump
  decide +kernel

lemma near_rev {x y : ℤ × ℤ} (h : near (x-y)) : near (y-x) := by
  rw [← neg_sub]
  simpa only [near, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg] using h

lemma jump_rev {x y : ℤ × ℤ} (h : jump (x-y)) : jump (y-x) := by
  rw [← neg_sub]
  simpa only [jump, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg] using h

lemma compatible_comm {i j : ℕ} (h : compatible i j) : compatible j i := by
  constructor
  · intro e
    exact (h.1 (near_rev e)).symm
  · intro e bad
    apply h.2 (jump_rev e)
    exact ⟨bad.2.1, bad.1, bad.2.2.symm⟩

lemma compatible_of_lt {n i j : ℕ} (live : 0 < a n) (hi : i < n) (hj : j < i)
    (late : 23 ≤ i) : compatible i j := by
  have gt := positive live hi (by omega)
  have ok := (mem_allowed late (lt_trans Nat.zero_lt_one gt)).2.2.2
    j (by rw [length_tab]; omega) (.inl (by rw [length_tab]; omega))
  rw [length_tab, val_eq hj] at ok
  exact ⟨fun e => ok.1 (near_rev e), fun e => ok.2.2 (jump_rev e)⟩

lemma pair {n i j : ℕ} (live : 0 < a n) (hi : i < n) (hj : j < n) :
    (near (pos i - pos j) → (b i).Coprime (b j)) ∧
    (jump (pos i - pos j) → j ≠ 5 → 1 < b i → 1 < b j →
      ¬ (b i).primeFactors ⊆ (b j).primeFactors) := by
  by_cases h : i < 23 ∧ j < 23
  · rw [spot_eq i h.1, spot_eq j h.2, initial_b h.1, initial_b h.2]
    exact initial_compat i h.1 j h.2
  have both : compatible i j := by
    rcases lt_trichotomy i j with e | e | e
    · exact compatible_comm (compatible_of_lt live hj e (by omega))
    · subst j
      simp [compatible, near, jump]
    · exact compatible_of_lt live hi e (by omega)
  exact ⟨both.1, fun hk _ gi gj sub => both.2 hk ⟨gi, gj, .inl sub⟩⟩

/-! ## One surviving prime for each demand -/

lemma away {n i : ℕ} (late : 23 ≤ n)
    (h : near (pos i - pos n) ∨ far (pos i - pos n)) : i ≠ 0 := by
  rintro rfl
  have out (k : ℕ) (hk : k < 23) : pos n ≠ spot k := by
    rw [← spot_eq k hk]
    exact fun he => (show n ≠ k by omega) (pos_inj he)
  have a1 : pos n ≠ (1,0) := out 1 (by decide)
  have a2 : pos n ≠ (0,-1) := out 3 (by decide)
  have a3 : pos n ≠ (-1,0) := out 5 (by decide)
  have a4 : pos n ≠ (0,1) := out 7 (by decide)
  have a5 : pos n ≠ (2,0) := out 10 (by decide)
  have a6 : pos n ≠ (0,-2) := out 14 (by decide)
  have a7 : pos n ≠ (-2,0) := out 18 (by decide)
  have a8 : pos n ≠ (0,2) := out 22 (by decide)
  rw [show pos 0 = (0,0) by rfl] at h
  simp only [near, far, Prod.fst_sub, Prod.snd_sub] at h
  simp only [Ne, Prod.ext_iff] at a1 a2 a3 a4 a5 a6 a7 a8
  omega

lemma away_six {n i : ℕ} (late : 23 ≤ n) (h : near (pos i - pos n)) : i ≠ 5 := by
  rintro rfl
  have out (k : ℕ) (hk : k < 23) : pos n ≠ spot k := by
    rw [← spot_eq k hk]
    exact fun he => (show n ≠ k by omega) (pos_inj he)
  have a1 : pos n ≠ (0,0) := out 0 (by decide)
  have a2 : pos n ≠ (-1,-1) := out 4 (by decide)
  have a3 : pos n ≠ (-1,1) := out 6 (by decide)
  have a4 : pos n ≠ (-2,0) := out 18 (by decide)
  rw [show pos 5 = (-1,0) from spot_eq 5 (by decide)] at h
  simp only [near, Prod.fst_sub, Prod.snd_sub] at h
  simp only [Ne, Prod.ext_iff] at a1 a2 a3 a4
  omega

def free (n p : ℕ) : Prop :=
  ∀ i < n, near (pos i - pos n) → p ∉ (b i).primeFactors

lemma available {n j : ℕ} (late : 23 ≤ n) (live : 0 < a n) (hj : j < n)
    (hf : far (pos j - pos n)) : ∃ p ∈ (b j).primeFactors, free n p := by
  have gt := positive live hj (away late (.inr hf))
  obtain ⟨V, unique, cases'⟩ := geometry hj hf
  have choose : ∃ p ∈ (b j).primeFactors,
      ∀ i < n, near (pos i - pos n) → jump (pos j - pos i) → V i → p ∉ (b i).primeFactors := by
    by_cases ex : ∃ i < n, near (pos i - pos n) ∧ jump (pos j - pos i) ∧ V i
    · obtain ⟨i, hi, hn, hk, vi⟩ := ex
      have gi := positive live hi (away late (.inl hn))
      have nonsub := (pair live hj hi).2 hk (away_six late hn) gt gi
      obtain ⟨p, hp, miss⟩ := Finset.not_subset.mp nonsub
      refine ⟨p, hp, ?_⟩
      intro k _ _ _ vk
      rw [unique k i vk vi]
      exact miss
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr gt
      exact ⟨p, hp, fun i hi hn hk vi => (ex ⟨i, hi, hn, hk, vi⟩).elim⟩
  obtain ⟨p, hp, safe⟩ := choose
  refine ⟨p, hp, ?_⟩
  intro i hi hn
  rcases cases' i hi hn with adj | ⟨hk, vi⟩
  · exact Finset.disjoint_left.mp ((pair live hj hi).1 adj).disjoint_primeFactors hp
  · exact safe i hi hn hk vi

lemma bound {n i : ℕ} (hi : i < n) : b i ≤ max 9 ((tab n).toFinset.sup id) := by
  have lt : i < (tab n).length := by rw [length_tab]; exact hi
  have mem : b i ∈ tab n := by
    rw [← tab_get n i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  exact (Finset.le_sup (f := id) (List.mem_toFinset.mpr mem)).trans (le_max_right _ _)

end SpiralAxis

open SpiralAxis OMA.S_oeis_a255370 SpiralProgress

theorem OMA.solution : OMA.R_oeis_a255370_R1_H1_R1.H1 := by
  classical
  intro n late live
  let B := max 9 ((tab n).toFinset.sup id)
  let p := (B.factorial+1).minFac
  have large : p.Prime ∧ B < p := SpiralSupport.large_prime (tab n)
  let S := B.factorial.primeFactors.filter (free n)
  let g := ∏ q ∈ S, q
  have sub : S ⊆ B.factorial.primeFactors := Finset.filter_subset _ _
  have dvd : g ∣ B.factorial :=
    (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have gp := Nat.pos_of_dvd_of_pos dvd (Nat.factorial_pos _)
  have supp : g.primeFactors = S :=
    Nat.primeFactors_prod (fun _ hq => Nat.prime_of_mem_primeFactors (sub hq))
  refine ⟨g, Nat.mem_divisors.mpr ⟨dvd, (Nat.factorial_pos _).ne'⟩, ?_⟩
  rintro ⟨j, hj⟩ _
  rw [length_tab, max_eq_left late] at hj
  change (near (pos j - pos (tab n).length) → (p*g).Coprime (val (tab n) j)) ∧
    (far (pos j - pos (tab n).length) → ¬ (p*g).Coprime (val (tab n) j))
  rw [length_tab, val_eq hj]
  have le : b j ≤ B := bound hj
  constructor
  · intro hn
    have gt := positive live hj (away late (.inl hn))
    have nz : b j ≠ 0 := by omega
    refine Nat.Coprime.mul_left (large.1.coprime_iff_not_dvd.mpr ?_) ?_
    · intro h
      exact large.2.not_ge ((Nat.le_of_dvd (by omega : 0 < b j) h).trans le)
    · apply (Nat.disjoint_primeFactors gp.ne' nz).mp
      rw [supp]
      exact Finset.disjoint_left.mpr (fun _ hq => (Finset.mem_filter.mp hq).2 j hj hn)
  · intro hf cop
    obtain ⟨q, hq, hfree⟩ := available late live hj hf
    have qprime := Nat.prime_of_mem_primeFactors hq
    have qle := (Nat.le_of_mem_primeFactors hq).trans le
    have qg : q ∈ g.primeFactors := by
      rw [supp]
      exact Finset.mem_filter.mpr ⟨qprime.mem_primeFactors
        (Nat.dvd_factorial qprime.pos qle) (Nat.factorial_pos _).ne', hfree⟩
    exact Finset.disjoint_left.mp (Nat.coprime_mul_iff_left.mp cop).2.disjoint_primeFactors qg hq

