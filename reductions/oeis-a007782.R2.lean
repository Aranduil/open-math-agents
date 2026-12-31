import OMAStatements.S_oeis_a007782

-- Reduction oeis-a007782.R2 of oeis-a007782
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a007782_R2

open OMA.S_oeis_a007782 Filter Topology
open scoped Classical

/-!
# The complexity exponent from two exceptional sets

Source https://oeis.org/A007782 and the imported statement.
Compare Paglino, https://hexagonmath.org/pdf/2612.09925v1,
on existence of the exponent. We do not use existence as an input.

All counts below are of distinct factors of the actual infinite word.
D(n) counts those lacking a parity among positive starts.
E(n,m) counts those with at least m letter changes. For r+1 runs
and 3(r+1) < n+N, compare_counts proves

    a(n) ≤ 3a(r+1) + 2D(r+1) + E(n,r+1)
    3a(r) ≤ a(N) + 4E(n,r+1) + 12D(r+1) + 2D(r).

The code remembers the phase, a first run clipped on the left, and
r complete run lengths. Remaining length 1 gives two phases for each
good r-word. Remaining length 2 gives two for each good (r+1)-word
beginning with 2. Complementation, except for ≤ 2D missing mates,
makes the latter count close to half the total before doubling.
A long code becomes a short expansion by complementing all run lengths.
Such short words inject into E. This explains the same E in both bounds.

Apply the estimates at r = 2kt, n = (3k-1)t, N = (3k+2)t. The
two hypotheses make both exceptional proportions vanish. Discrete
descent absorbs rounding at integer scales, then k tends to infinity.
Both hypotheses are open here. No ambient smooth language is assumed.
-/

/- Generation and stability, adapted to zero indexing from our earlier
https://github.com/lefttosolve2/open-math-agents/blob/8b2be915ef9e9e599a2eb0e81900a791000cddd6/reductions/oeis-a249507.R2.lean -/
theorem state_spec (t : ℕ) :
    t + 3 ≤ (gen t).length ∧
    ∀ i < (gen t).length, (gen t).getD i 0 = 1 ∨ (gen t).getD i 0 = 2 := by
  induction t with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  | succ t ih =>
    obtain ⟨hlen, hval⟩ := ih
    have hv := hval (t + 2) (by omega)
    simp only [gen, List.length_append, List.length_replicate]
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases h : i < (gen t).length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      exact hval i h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.getElem?_replicate, if_pos (by omega)]
      simp only [Option.getD_some]
      split <;> simp

theorem state_read (t i : ℕ) (hi : i < (gen t).length) (u : ℕ) (htu : t ≤ u) :
    (gen u).getD i 0 = (gen t).getD i 0 := by
  have mono : Monotone (fun v : ℕ => (gen v).length) := by
    apply monotone_nat_of_le_succ
    intro v
    simp [gen]
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    simp only [gen, List.getD_eq_getElem?_getD, List.getElem?_append_left (hi.trans_le (mono hu))]
    exact ih

theorem letter (i : ℕ) : kol i = 1 ∨ kol i = 2 := by
  obtain ⟨h, v⟩ := state_spec i
  exact v i (by omega)

theorem runs_exist : ∃ b : ℕ → ℕ,
    b 0 = 0 ∧ (∀ j, b (j + 1) = b j + kol j) ∧
    ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2 := by
  let b : ℕ → ℕ
    | 0 => 0
    | 1 => 1
    | j + 2 => (gen j).length
  have read (t : ℕ) : (gen t).getD (t + 2) 0 = kol (t + 2) := by
    have := (state_spec t).1
    exact (state_read t (t + 2) (by omega) _ (by omega)).symm
  have step (j : ℕ) : b (j + 1) = b j + kol j := by
    match j with
    | 0 => decide
    | 1 => decide
    | t + 2 =>
      change (gen (t + 1)).length = (gen t).length + kol (t + 2)
      simp only [gen, List.length_append, List.length_replicate, read t]
  refine ⟨b, rfl, step, ?_⟩
  intro j x hx hy
  match j with
  | 0 =>
    change x < 1 at hy
    rw [show x = 0 by omega]
    decide
  | 1 =>
    change 1 ≤ x at hx
    change x < 3 at hy
    interval_cases x <;> decide
  | t + 2 =>
    change (gen t).length ≤ x at hx
    change x < (gen (t + 1)).length at hy
    have hl := (state_spec t).1
    rw [kol, state_read (t + 1) x hy x (by omega)]
    simp only [gen, List.length_append, List.length_replicate] at hy
    rw [gen, List.getD_eq_getElem?_getD, List.getElem?_append_right hx, List.getElem?_replicate,
      if_pos (show x - (gen t).length < (gen t).getD (t + 2) 0 by omega), Option.getD_some]

section Cuts

variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)

include step in
theorem cuts_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [step j]
  have := letter j
  omega

include zero step in
theorem covers (x : ℕ) : ∃ j, b j ≤ x ∧ x < b (j + 1) := by
  have inc := cuts_strict step
  have h : ∃ j, x < b (j+1) := ⟨x, (Nat.lt_succ_self x).trans_le (inc.id_le _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => omega
  | succ j => exact le_of_not_gt (Nat.find_min h (show j < Nat.find h by omega))

end Cuts


/-- Count a family by descriptions. The same member can have several
descriptions, but a description determines at most one member. -/
theorem describe {α β : Type} [Nonempty β] {A : Set α} {B : Set β}
    (fB : B.Finite) (R : α → β → Prop)
    (cov : ∀ x ∈ A, ∃ y ∈ B, R x y)
    (uniq : ∀ x x' y, R x y → R x' y → x = x') :
    A.ncard ≤ B.ncard := by
  choose! f hf hr using cov
  apply Set.ncard_le_ncard_of_injOn f hf _ fB
  intro x hx x' hx' eq
  exact uniq x x' (f x') (eq ▸ hr x hx) (hr x' hx')

theorem split_size {α : Type} {A : Set α} (f : A.Finite) {B : Set α} (h : B.Finite) :
    A.ncard ≤ (A \ B).ncard + B.ncard := by
  rw [Set.ncard_sdiff_add_ncard _ _ f h]
  exact Set.ncard_le_ncard Set.subset_union_left (f.union h)

section Words

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))

include word

theorem wcons (r j : ℕ) : W (r+1) j = kol j :: W r (j+1) := by
  rw [word, word, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  congr 1
  omega

theorem weq {n i j : ℕ} :
    W n i = W n j ↔ ∀ t < n, kol (i+t) = kol (j+t) := by
  simp only [word, List.map_inj_left, List.mem_range]

theorem wcard (n : ℕ) : (Set.range (W n)).ncard = a n := by
  unfold a
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq, word, eq_comm]

theorem wfin (n : ℕ) : (Set.range (W n)).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    rintro _ ⟨i, rfl⟩
    simp [word]
  | succ r ih =>
    apply ((ih.image (List.cons 1)).union (ih.image (List.cons 2))).subset
    rintro _ ⟨i, rfl⟩
    rw [wcons word]
    rcases letter i with hi | hi
    · exact Or.inl ⟨_, ⟨i+1, rfl⟩, by rw [hi]⟩
    · exact Or.inr ⟨_, ⟨i+1, rfl⟩, by rw [hi]⟩

theorem pos_count (n : ℕ) : 0 < a n := by
  rw [← wcard word, Set.ncard_pos (wfin word n)]
  exact ⟨_, 0, rfl⟩

theorem mono_count : Monotone a := by
  intro n m h
  rw [← wcard word, ← wcard word]
  apply describe (wfin word m) (fun u v => ∃ i, W n i = u ∧ W m i = v)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, i, rfl, rfl⟩
  · rintro _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, e⟩
    exact (weq word).2 fun t ht => (weq word).1 e.symm t (ht.trans_le h)

end Words


section Decode

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)

include run in
theorem same_phase {j k x y : ℕ} (h : b j ≤ x) (h' : x < b (j+1))
    (g : b k ≤ y) (g' : y < b (k+1)) :
    kol x = kol y ↔ j % 2 = k % 2 := by
  rw [run _ _ h h', run _ _ g g']
  split_ifs <;> omega

include word step run

/-- The code consists of phase, the remaining part of the first run
and the next r complete run lengths. It determines letters up to the
cut. Switching phase gives the opposite letters throughout. -/
theorem aligned {r j k x y : ℕ} (hx : b j ≤ x) (hx' : x < b (j+1))
    (hy : b k ≤ y) (hy' : y < b (k+1))
    (d : b (j+1) - x = b (k+1) - y) (e : W r (j+1) = W r (k+1))
    (t : ℕ) (ht : x+t < b (j+r+1)) :
    kol (x+t) = kol (y+t) ↔ j%2 = k%2 := by
  induction r generalizing j k x y t with
  | zero =>
    rw [Nat.add_zero] at ht
    exact same_phase run (by omega : b j ≤ x+t) ht (by omega : b k ≤ y+t) (by omega)
  | succ r ih =>
    by_cases h : x+t < b (j+1)
    · exact same_phase run (by omega : b j ≤ x+t) h (by omega : b k ≤ y+t) (by omega)
    rw [wcons word, wcons word, List.cons.injEq] at e
    have inc := cuts_strict step
    let u := x+t - b (j+1)
    have hu : b (j+1) + u = x+t := by unfold u; omega
    have hv : b (k+1) + u = y+t := by omega
    have hcut := ih (j:=j+1) (k:=k+1) le_rfl (inc (Nat.lt_succ_self _))
      le_rfl (inc (Nat.lt_succ_self _)) (by rw [step (j+1), step (k+1), e.1]; omega) e.2
      u (by rw [hu, show j+1+r+1 = j+(r+1)+1 by omega]; exact ht)
    rw [hu, hv] at hcut
    rw [hcut]
    omega

theorem decode {r n j k x y : ℕ} (hx : b j ≤ x) (hx' : x < b (j+1))
    (hy : b k ≤ y) (hy' : y < b (k+1))
    (long : b (j+r+1) < x+n) (e : W n x = W n y) :
    j%2 = k%2 ∧ b (j+1) - x = b (k+1) - y ∧ W r (j+1) = W r (k+1) := by
  have inc := cuts_strict step
  induction r using Nat.strong_induction_on generalizing n j k x y with
  | h r ih =>
    have cut := inc.monotone (show j+1 ≤ j+r+1 by omega)
    have h := (weq word).1 e
    have p := (same_phase run hx hx' hy hy').1 (by simpa using h 0 (by omega))
    have d : b (j+1) - x = b (k+1) - y := by
      rcases lt_trichotomy (b (j+1) - x) (b (k+1) - y) with hl | he | hg
      · have ht := h (b (j+1) - x) (by omega)
        rw [Nat.add_sub_of_le (by omega)] at ht
        have := (same_phase run le_rfl (inc (Nat.lt_succ_self (j+1)))
          (by omega : b k ≤ y+(b (j+1) - x)) (by omega)).1 ht
        omega
      · exact he
      · have ht := h (b (k+1) - y) (by omega)
        rw [Nat.add_sub_of_le (by omega : y ≤ b (k+1))] at ht
        have := (same_phase run (by omega : b j ≤ x+(b (k+1) - y)) (by omega)
          le_rfl (inc (Nat.lt_succ_self (k+1)))).1 ht
        omega
    refine ⟨p, d, ?_⟩
    cases r with
    | zero => simp [word]
    | succ r =>
      let s := b (j+1) - x
      have hs : x+s = b (j+1) := by unfold s; omega
      have ht : y+s = b (k+1) := by unfold s; omega
      have eq : W (n-s) (b (j+1)) = W (n-s) (b (k+1)) := by
        apply (weq word).2
        intro t h'
        rw [← hs, ← ht, Nat.add_assoc, Nat.add_assoc]
        exact h (s+t) (by omega)
      obtain ⟨_, dd, ee⟩ := ih r (Nat.lt_succ_self r) (j:=j+1) (k:=k+1)
        le_rfl (inc (Nat.lt_succ_self _)) le_rfl (inc (Nat.lt_succ_self _))
        (by rw [show j+1+r+1 = j+(r+1)+1 by omega]; omega) eq
      rw [step (j+1), step (k+1), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at dd
      rw [wcons word, wcons word, dd, ee]

end Decode

section Flip

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)
variable {G : ℕ → Set (List ℕ)}
    (good : ∀ n w, w ∈ G n ↔ ∀ p : ℕ, p < 2 →
      ∃ i, 0 < i ∧ i % 2 = p ∧ W n i = w)
variable {Q : ℕ → Set (List ℕ)}
    (two : ∀ n w, w ∈ Q n ↔ ∃ j, kol j = 2 ∧ W n j = w)
variable {F : List ℕ → List ℕ} (flip : ∀ w, F w = w.map fun t => 3-t)

include word flip in
theorem flip_data (n i : ℕ) : F (F (W n i)) = W n i ∧
    (F (W n i)).sum + (W n i).sum = 3*n := by
  induction n generalizing i with
  | zero => simp [word, flip]
  | succ n ih =>
    obtain ⟨h, g⟩ := ih (i+1)
    have cons (c : ℕ) (u : List ℕ) : F (c::u) = (3-c)::F u := by simp [flip]
    rw [wcons word, cons, cons, h, List.sum_cons, List.sum_cons]
    have := letter i
    exact ⟨by rw [show 3-(3-kol i) = kol i by omega], by omega⟩

include word step run in
theorem full_align {j k n x : ℕ} (hn : 0 < n)
    (hx : b j ≤ x) (hx' : x < b (j+1)) (e : W n j = W n k)
    (t : ℕ) (ht : t < n) :
    kol (x+t) = kol (b k + (x-b j) + t) ↔ j%2 = k%2 := by
  obtain _ | r := n
  · omega
  rw [wcons word, wcons word, List.cons.injEq] at e
  have hk := step k
  have hj := step j
  have hs : b (j+1) + r ≤ b (j+r+1) := by
    rw [show j+r+1 = j+1+r by omega]
    rw [Nat.add_comm (b _), Nat.add_comm (j+1)]
    exact (cuts_strict step).add_le_nat _ _
  exact aligned word step run hx hx' (by omega : b k ≤ b k + (x-b j))
    (by omega) (by omega) e.2 t (by omega)

include word zero step run good flip in
theorem flip_error {n : ℕ} (hn : 0 < n) :
    {w | w ∈ Set.range (W n) ∧ F w ∉ Set.range (W n)}.ncard ≤
      2 * (Set.range (W n) \ G n).ncard := by
  let A := Set.range (W n) \ G n
  have fA : A.Finite := (wfin word n).sdiff
  rw [← Set.ncard_Iio_nat 2, ← Set.ncard_prod]
  apply describe ((Set.finite_Iio 2).prod fA) (fun w u =>
    ∃ j x, b j ≤ x ∧ x < b (j+1) ∧ (∀ k, W n k = W n j → j%2 = k%2) ∧
      W n x = w ∧ (x - b j, W n j) = u)
  · rintro _ ⟨⟨x, rfl⟩, h⟩
    obtain ⟨j, hx, hx'⟩ := covers zero step x
    have parity : ∀ k, W n k = W n j → j%2 = k%2 := by
      intro k e
      by_contra hk
      apply h
      refine ⟨b k + (x-b j), ?_⟩
      rw [flip, word n (b k + _), word n x, List.map_map]
      apply List.map_congr_left
      intro t ht
      have hh := full_align word step run hn hx hx' e.symm t (List.mem_range.mp ht)
      have := letter (x+t)
      have := letter (b k + (x-b j) + t)
      simp only [Function.comp_apply]
      omega
    have hg : W n j ∉ G n := by
      intro g
      obtain ⟨k, _, hk, e⟩ := (good _ _).1 g (1-j%2) (by omega)
      have := parity k e
      omega
    have h2 := letter j
    have := step j
    exact ⟨(x - b j, W n j), ⟨show x - b j < 2 by omega, ⟨j, rfl⟩, hg⟩,
      j, x, hx, hx', parity, rfl, rfl⟩
  · rintro _ _ _ ⟨j,x,hx,hx',hg,rfl,rfl⟩ ⟨k,y,hy,hy',_,rfl,e⟩
    obtain ⟨d, h⟩ := Prod.mk.inj e
    have p := hg k h
    apply (weq word).2
    intro t ht
    have := (full_align word step run hn hx hx' h.symm t ht).2 p
    rwa [show b k + (x-b j) = y by omega] at this


include two in
theorem qsub (n : ℕ) : Q n ⊆ Set.range (W n) := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := (two _ _).1 hu
  exact ⟨i, rfl⟩

include word two in
theorem qspec {n : ℕ} (hn : 0 < n) (i : ℕ) : W n i ∈ Q n ↔ kol i = 2 := by
  refine ⟨fun h => ?_, fun hi => (two _ _).2 ⟨i, hi, rfl⟩⟩
  obtain ⟨j, he, h'⟩ := (two _ _).1 h
  have := (weq word).1 h' 0 hn
  simpa [he] using this.symm

include word zero step run good flip

/-- Except for at most twice the parity defect, complementing gives
an injection into any family containing the occurring complements. -/
theorem mirror_bound {n : ℕ} (hn : 0 < n) {A B : Set (List ℕ)}
    (sub : A ⊆ Set.range (W n)) (fin : B.Finite)
    (toB : ∀ w ∈ A, F w ∈ Set.range (W n) → F w ∈ B) :
    A.ncard ≤ B.ncard + 2 * (Set.range (W n) \ G n).ncard := by
  let D := {w | w ∈ Set.range (W n) ∧ F w ∉ Set.range (W n)}
  have df : D.Finite := (wfin word n).subset fun _ h => h.1
  refine (split_size ((wfin word n).subset sub) df).trans
    (Nat.add_le_add ?_ (flip_error word zero step run good flip hn))
  apply Set.ncard_le_ncard_of_injOn F _ _ fin
  · intro w h
    exact toB w h.1 (by by_contra h'; exact h.2 ⟨sub h.1,h'⟩)
  · intro u hu v hv e
    obtain ⟨i,rfl⟩ := sub hu.1
    obtain ⟨j,rfl⟩ := sub hv.1
    rw [← (flip_data word flip n i).1, ← (flip_data word flip n j).1, e]

include two in
theorem balance {n : ℕ} (hn : 0 < n) :
    2 * (Q n).ncard ≤ a n + 2 * (Set.range (W n) \ G n).ncard ∧
    a n ≤ 2 * (Q n).ncard + 2 * (Set.range (W n) \ G n).ncard := by
  have hsub := qsub two n
  have hf := wfin word n
  have hh := Set.ncard_sdiff_add_ncard_of_subset hsub hf
  rw [wcard word] at hh
  have flips (u : List ℕ) (hu : u ∈ Set.range (W n)) (hv : F u ∈ Set.range (W n)) :
      F u ∈ Q n ↔ u ∉ Q n := by
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,hj⟩ := hv
    rw [← hj, qspec word two hn, qspec word two hn]
    rw [flip, word, word, List.map_map] at hj
    have h := List.map_inj_left.mp hj 0 (List.mem_range.mpr hn)
    simp only [Function.comp_apply, Nat.add_zero] at h
    have := letter i
    omega
  have le := mirror_bound word zero step run good flip hn hsub
    (show (Set.range (W n) \ Q n).Finite from hf.sdiff)
    (fun w hw hv => ⟨hv, fun h => (flips w (hsub hw) hv).1 h hw⟩)
  have ge := mirror_bound word zero step run good flip hn (Set.sdiff_subset (t:=Q n))
    (hf.subset hsub) (fun w hw hv => (flips w hw.1 hv).2 hw.2)
  omega

end Flip

section Stretch

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)
variable {G : ℕ → Set (List ℕ)}
    (good : ∀ n w, w ∈ G n ↔ ∀ p : ℕ, p < 2 →
      ∃ i, 0 < i ∧ i % 2 = p ∧ W n i = w)
variable {E : ℕ → ℕ → Set (List ℕ)}
    (many : ∀ n m w, w ∈ E n m ↔ ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
      b (j+m) < x + n ∧ W n x = w)
variable {Q : ℕ → Set (List ℕ)}
    (two : ∀ n w, w ∈ Q n ↔ ∃ j, kol j = 2 ∧ W n j = w)

include word step in
theorem wsum (j m : ℕ) : b (j+m) = b j + (W m j).sum := by
  induction m generalizing j with
  | zero => simp [word]
  | succ m ih =>
    rw [show j+(m+1) = j+1+m by omega, ih, step j, wcons word, List.sum_cons, Nat.add_assoc]

include word many in
theorem efin (n m : ℕ) : (E n m).Finite := by
  apply (wfin word n).subset
  intro w h
  obtain ⟨_,x,_,_,_,e⟩ := (many _ _ _).1 h
  exact ⟨x,e⟩

include word step run many in
theorem short_bound (r n : ℕ) :
    {w | w ∈ Set.range (W (r+1)) ∧ w.sum < n}.ncard ≤ (E n (r+1)).ncard := by
  have inc := cuts_strict step
  apply describe (efin word many n (r+1)) (fun u v =>
    ∃ j, b (j+r+1) < b j+n ∧ W (r+1) j = u ∧ W n (b j) = v)
  · rintro _ ⟨⟨j,rfl⟩,h⟩
    have a' : b (j+(r+1)) < b j+n := by rw [wsum word step]; omega
    refine ⟨W n (b j), (many _ _ _).2 ⟨j,b j,le_rfl,inc (Nat.lt_succ_self _),a',rfl⟩,
      j,?_,rfl,rfl⟩
    rwa [Nat.add_assoc]
  · rintro _ _ _ ⟨j,h,rfl,rfl⟩ ⟨k,_,rfl,e⟩
    obtain ⟨_,d,g⟩ := decode word step run le_rfl (inc (Nat.lt_succ_self j))
      le_rfl (inc (Nat.lt_succ_self k)) h e.symm
    rw [step j, step k, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at d
    rw [wcons word, wcons word, d, g]

/- A long compressed word either lacks its complement, or gives
a short one. The latter expands at a cut and injects into E. -/
include word zero step run good many in
theorem high_bound {r n N : ℕ} (hN : 3*(r+1) < n+N) :
    {w | w ∈ Set.range (W (r+1)) ∧ N ≤ w.sum}.ncard ≤
      (E n (r+1)).ncard + 2 * (Set.range (W (r+1)) \ G (r+1)).ncard := by
  let F : List ℕ → List ℕ := fun w => w.map fun t => 3-t
  have f : ∀ w, F w = w.map fun t => 3-t := fun _ => rfl
  have fin : {w | w ∈ Set.range (W (r+1)) ∧ w.sum < n}.Finite :=
    (wfin word _).subset fun _ h => h.1
  refine (mirror_bound word zero step run good f (Nat.succ_pos r)
    (fun _ h => h.1) fin ?_).trans (Nat.add_le_add_right (short_bound word step run many r n) _)
  rintro _ ⟨⟨i,rfl⟩,h⟩ hv
  have := (flip_data word f (r+1) i).2
  exact ⟨hv,by omega⟩

include word zero step run two many in
theorem cover_bound (r n : ℕ) :
    a n ≤ 2 * (a r + (Q (r+1)).ncard) + (E n (r+1)).ncard := by
  let L := List.cons 1 '' Set.range (W r)
  let T := Set.Iio 2 ×ˢ (L ∪ Q (r+1))
  have fT : T.Finite := (Set.finite_Iio 2).prod (((wfin word r).image (List.cons 1)).union
    ((wfin word _).subset (qsub two _)))
  have smaller : T.ncard ≤ 2 * (a r + (Q (r+1)).ncard) := by
    unfold T
    rw [Set.ncard_prod, Set.ncard_Iio_nat, ← wcard word]
    apply Nat.mul_le_mul_left
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right
      (Set.ncard_image_le (wfin word r)) _)
  rw [← wcard word n]
  refine (split_size (wfin word n) (efin word many n (r+1))).trans
    (Nat.add_le_add_right (le_trans ?_ smaller) _)
  apply describe fT (fun w u => ∃ j x, b j ≤ x ∧ x < b (j+1) ∧ x+n ≤ b (j+r+1) ∧
    W n x = w ∧ (j%2, (b (j+1)-x)::W r (j+1)) = u)
  · rintro _ ⟨⟨x,rfl⟩,h⟩
    obtain ⟨j,hx,hx'⟩ := covers zero step x
    have hcut : x+n ≤ b (j+r+1) := by
      by_contra! hl
      exact h ((many _ _ _).2 ⟨j,x,hx,hx',by rwa [← Nat.add_assoc],rfl⟩)
    refine ⟨(j%2, (b (j+1)-x)::W r (j+1)), ⟨Nat.mod_lt _ (by decide),?_⟩,
      j,x,hx,hx',hcut,rfl,rfl⟩
    change (b (j+1)-x)::W r (j+1) ∈ L ∪ Q (r+1)
    have := step j
    have := letter j
    by_cases d : b (j+1)-x = 1
    · exact Or.inl ⟨_,⟨j+1,rfl⟩,by rw [d]⟩
    · exact Or.inr ((two _ _).2 ⟨j,by omega,by rw [wcons word, show b (j+1)-x = kol j by omega]⟩)
  · rintro _ _ _ ⟨j,x,hx,hx',hl,rfl,rfl⟩ ⟨k,y,hy,hy',_,rfl,e⟩
    obtain ⟨p,h⟩ := Prod.mk.inj e.symm
    obtain ⟨d,g⟩ := List.cons.inj h
    exact (weq word).2 fun t ht => (aligned word step run hx hx' hy hy' d g t (by omega)).2 p

end Stretch

section Lower

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)
variable {G : ℕ → Set (List ℕ)}
    (good : ∀ n w, w ∈ G n ↔ ∀ p : ℕ, p < 2 →
      ∃ i, 0 < i ∧ i % 2 = p ∧ W n i = w)
variable {Q : ℕ → Set (List ℕ)}
    (two : ∀ n w, w ∈ Q n ↔ ∃ j, kol j = 2 ∧ W n j = w)

include word step good in
theorem realize {r p : ℕ} {u : List ℕ} (hp : p < 2)
    (hu : u ∈ List.cons 1 '' (Set.range (W r) ∩ G r) ∪ (Q (r+1) ∩ G (r+1))) :
    ∃ j x, b j ≤ x ∧ x < b (j+1) ∧ (j%2, (b (j+1)-x)::W r (j+1)) = (p,u) := by
  rcases hu with ⟨v,⟨_,hg⟩,rfl⟩ | ⟨hq,hg⟩
  · obtain ⟨j,hj,he,rfl⟩ := (good _ _).1 hg (1-p) (by omega)
    obtain _ | j := j
    · omega
    have h : b j < b (j+1) := cuts_strict step (Nat.lt_succ_self j)
    refine ⟨j,b (j+1)-1,by omega,by omega,?_⟩
    rw [show j%2 = p by omega, show b (j+1)-(b (j+1)-1) = 1 by omega]
  · obtain ⟨j,_,he,rfl⟩ := (good _ _).1 hg p hp
    refine ⟨j,b j,le_rfl,cuts_strict step (Nat.lt_succ_self _),?_⟩
    rw [step j, Nat.add_sub_cancel_left, he, wcons word]

include word step run in
theorem tag_bound {r N : ℕ} {T : Set (ℕ × List ℕ)} (ft : T.Finite)
    (realized : ∀ t ∈ T, ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
      (j%2, (b (j+1)-x)::W r (j+1)) = t) :
    T.ncard ≤ a N + 4 * {w | w ∈ Set.range (W (r+1)) ∧ N ≤ w.sum}.ncard := by
  let D := {t | t ∈ T ∧ ∃ j x, b j ≤ x ∧ x < b (j+1) ∧ x+N ≤ b (j+r+1) ∧
      (j%2, (b (j+1)-x)::W r (j+1)) = t}
  let H := {w | w ∈ Set.range (W (r+1)) ∧ N ≤ w.sum}
  have fD : D.Finite := ft.subset fun _ h => h.1
  have fH : H.Finite := (wfin word _).subset fun _ h => h.1
  refine (split_size ft fD).trans (Nat.add_le_add ?_ ?_)
  · rw [← wcard word N]
    apply describe (wfin word N) (fun t w => ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
      b (j+r+1) < x+N ∧ (j%2, (b (j+1)-x)::W r (j+1)) = t ∧ W N x = w)
    · intro t ht
      obtain ⟨j,x,hx,hx',he⟩ := realized t ht.1
      exact ⟨_,⟨x,rfl⟩,j,x,hx,hx',lt_of_not_ge
        (fun hl => ht.2 ⟨ht.1,j,x,hx,hx',hl,he⟩),he,rfl⟩
    · rintro _ _ _ ⟨j,x,hx,hx',hl,rfl,rfl⟩ ⟨k,y,hy,hy',_,rfl,e⟩
      obtain ⟨p,d,g⟩ := decode word step run hx hx' hy hy' hl e.symm
      rw [p,d,g]
  · have ft' := ((Set.finite_Iio 2).prod (Set.finite_Iio 2)).prod fH
    have hsize : ((Set.Iio 2 ×ˢ Set.Iio 2) ×ˢ H).ncard = 4 * H.ncard := by
      rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_Iio_nat]
    change D.ncard ≤ 4 * H.ncard
    rw [← hsize]
    apply describe ft' (fun t u => ∃ j x,
      (j%2, (b (j+1)-x)::W r (j+1)) = t ∧ ((j%2,b (j+1)-x-1),W (r+1) j) = u ∧
        x < b (j+1))
    · rintro _ ⟨_,j,x,hx,hx',hl,rfl⟩
      have ht := step j
      have hw := letter j
      have hh := wsum word step j (r+1)
      rw [← Nat.add_assoc] at hh
      refine ⟨((j%2,b (j+1)-x-1),W (r+1) j), ⟨⟨Nat.mod_lt _ (by decide),?_⟩,?_,?_⟩,
        j,x,rfl,rfl,hx'⟩
      · change b (j+1)-x-1 < 2
        omega
      · exact ⟨j,rfl⟩
      · change N ≤ (W (r+1) j).sum
        omega
    · rintro _ _ _ ⟨j,x,rfl,rfl,hx⟩ ⟨k,y,rfl,e,hy⟩
      obtain ⟨h,g⟩ := Prod.mk.inj e.symm
      obtain ⟨p,d⟩ := Prod.mk.inj h
      rw [wcons word, wcons word, List.cons.injEq] at g
      rw [p,show b (j+1)-x = b (k+1)-y by omega,g.2]


include word step run good two in
theorem floor_bound (r N : ℕ) :
    2 * (a r + (Q (r+1)).ncard) ≤
      a N + 4 * {w | w ∈ Set.range (W (r+1)) ∧ N ≤ w.sum}.ncard +
      2 * ((Set.range (W r) \ G r).ncard + (Set.range (W (r+1)) \ G (r+1)).ncard) := by
  let A := Set.range (W r) ∩ G r
  let B := Q (r+1) ∩ G (r+1)
  let T := Set.Iio 2 ×ˢ ((List.cons 1 '' A) ∪ B)
  have fA : A.Finite := (wfin word r).subset Set.inter_subset_left
  have fQ := (wfin word _).subset (qsub two (r+1))
  have fB : B.Finite := fQ.subset Set.inter_subset_left
  have ft : T.Finite := (Set.finite_Iio 2).prod ((fA.image _).union fB)
  have dis : Disjoint (List.cons 1 '' A) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨v,_,rfl⟩ h
    obtain ⟨j,hj,he⟩ := (two _ _).1 h.1
    rw [wcons word, hj] at he
    have := (List.cons.inj he).1
    omega
  have sz : T.ncard = 2 * (A.ncard + B.ncard) := by
    unfold T
    rw [Set.ncard_prod, Set.ncard_Iio_nat, Set.ncard_union_eq dis (fA.image _) fB,
      Set.ncard_image_of_injective A (show Function.Injective (List.cons 1) by
        intro u v h; exact (List.cons.inj h).2)]
  have h := tag_bound word step run (r:=r) (N:=N) ft (by
    rintro ⟨p,u⟩ ht
    exact realize word step good ht.1 ht.2)
  have hf := wfin word (r+1)
  have har : a r ≤ A.ncard + (Set.range (W r) \ G r).ncard := by
    rw [← wcard word]
    refine (split_size (wfin word r) ((wfin word r).sdiff (t:=G r))).trans ?_
    exact Nat.add_le_add_right (Set.ncard_le_ncard (by
      intro w hw
      exact ⟨hw.1,by by_contra hg; exact hw.2 ⟨hw.1,hg⟩⟩) fA) _
  have hbr : (Q (r+1)).ncard ≤ B.ncard + (Set.range (W (r+1)) \ G (r+1)).ncard := by
    refine (split_size fQ (hf.sdiff (t:=G (r+1)))).trans ?_
    exact Nat.add_le_add_right (Set.ncard_le_ncard (by
      intro w hw
      exact ⟨hw.1,by by_contra hg; exact hw.2 ⟨qsub two _ hw.1,hg⟩⟩) fB) _
  omega

end Lower

section Counts

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)
variable {G : ℕ → Set (List ℕ)}
    (good : ∀ n w, w ∈ G n ↔ ∀ p : ℕ, p < 2 →
      ∃ i, 0 < i ∧ i % 2 = p ∧ W n i = w)
variable {E : ℕ → ℕ → Set (List ℕ)}
    (many : ∀ n m w, w ∈ E n m ↔ ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
      b (j+m) < x + n ∧ W n x = w)

include word zero step run good many

/-- Unconditional inequalities. D counts words missing a parity at
positive positions. E counts words with at least m changes. -/
theorem compare_counts (D : ℕ → ℕ)
    (defD : ∀ n, D n = (Set.range (W n) \ G n).ncard)
    {r n N : ℕ} (hN : 3*(r+1) < n+N) :
    a n ≤ 3*a (r+1) + 2*D (r+1) + (E n (r+1)).ncard ∧
    3*a r ≤ a N + 4*(E n (r+1)).ncard + 12*D (r+1) + 2*D r := by
  let Q := fun n => {w | ∃ j, kol j = 2 ∧ W n j = w}
  have two : ∀ n w, w ∈ Q n ↔ ∃ j, kol j = 2 ∧ W n j = w := fun _ _ => Iff.rfl
  let F : List ℕ → List ℕ := fun w => w.map fun t => 3-t
  have flip : ∀ w, F w = w.map fun t => 3-t := fun _ => rfl
  have h := balance word zero step run good two flip (show 0 < r+1 by omega)
  have hu := cover_bound word zero step run many two r n
  have hl := floor_bound word step run good two r N
  have hb := high_bound word zero step run good many hN
  have h' := mono_count word (show r ≤ r+1 by omega)
  rw [defD, defD]
  omega

end Counts

/-- If the two exceptional proportions are at most 1/(64 k), then
the growth factors at the two nearby scales straddle 3 up to 1/k. -/
theorem squeeze_finite {k r n N d e m : ℕ} (hk : 0 < k)
    (h : a n ≤ 3*a (r+1) + 2*d + m ∧ 3*a r ≤ a N + 4*m + 12*d + 2*e)
    (hd : 64*k*d ≤ a (r+1)) (he : 64*k*e ≤ a r) (hm : 64*k*m ≤ a n)
    (h' : a r ≤ a (r+1)) (h'' : a (r+1) ≤ a N) (h''' : a n ≤ a N) :
    k * a n ≤ (3*k+1) * a (r+1) ∧ (3*k-1) * a r ≤ k * a N := by
  have hu := Nat.mul_le_mul_left k h.1
  have hl := Nat.mul_le_mul_left k h.2
  have hmd : 64 * d ≤ a (r+1) :=
    le_trans (Nat.mul_le_mul_right d (by omega)) hd
  have hmm : 64 * m ≤ a n :=
    le_trans (Nat.mul_le_mul_right m (by omega)) hm
  have hu' : a n ≤ 4 * a (r+1) := by omega
  have hh : (3*k-1) * a r + a r = 3*k*a r := by
    rw [← Nat.succ_mul, show (3*k-1).succ = 3*k by omega]
  rw [Nat.add_mul, one_mul]
  simp only [Nat.mul_add, show ∀ x : ℕ, 3*k*x = 3*(k*x) from fun x => Nat.mul_assoc _ _ _,
    show ∀ x : ℕ, 64*k*x = 64*(k*x) from fun x => Nat.mul_assoc _ _ _,
    Nat.mul_left_comm k 3, Nat.mul_left_comm k 2, Nat.mul_left_comm k 4,
    Nat.mul_left_comm k 12] at hd he hm hu hl hh ⊢
  by_cases hb : 3*a r ≤ a N
  · have hp := Nat.mul_le_mul_left k hb
    rw [Nat.mul_left_comm] at hp
    omega
  · omega

section Scale

/-- Discrete descent controls an additive error at all lengths. -/
theorem descent (h : ℕ → ℝ)
    (step : ∀ᶠ n in atTop, ∃ u < n, h n ≤ h u) :
    ∃ A, ∀ n, h n ≤ A := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 step
  obtain ⟨A,hA⟩ := ((Set.finite_Iio n₀).image h).bddAbove
  refine ⟨A,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n n₀ with ht | ht
    · exact hA ⟨n,ht,rfl⟩
    · obtain ⟨u,hu,he⟩ := hn n ht
      exact he.trans (ih u hu)

theorem log_diff {v q t : ℕ} (hq : 0 < q) (hv : 0 < v) (ht : 0 < t) :
    Real.log ((v : ℝ) / q) =
      Real.log ((v*t : ℕ) : ℝ) - Real.log ((q*t : ℕ) : ℝ) := by
  rw [Real.log_div (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

theorem upper_scale {f : ℕ → ℝ} (mono : Monotone f) {p q : ℕ}
    (hp : q+1 < p) (hq : 0 < q) {C d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ t in atTop, f (p*t) ≤ f (q*t) + C)
    (slack : C ≤ d * Real.log (((p-1 : ℕ) : ℝ) / q)) :
    ∃ A, ∀ n : ℕ, f n - d * Real.log n ≤ A := by
  apply descent
  obtain ⟨t₀,hh⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((t₀+p)*p)] with n hn
  have hpp : 0 < p := by omega
  let t := n / p + 1
  have large := (Nat.le_div_iff_mul_le hpp).2 hn
  have ht : 0 < t := by unfold t; omega
  have ht' : t₀ ≤ t := by unfold t; omega
  have hn' : (p-1)*t ≤ n := by
    have h1 := Nat.mul_div_le n p
    rw [Nat.sub_mul, one_mul, show p*t = p*(n/p)+p by unfold t; ring]
    unfold t
    omega
  have hq' : q*t < n := (Nat.mul_lt_mul_of_pos_right (by omega : q < p-1) ht).trans_le hn'
  have hm := mono (Nat.lt_mul_div_succ n hpp).le
  change f n ≤ f (p*t) at hm
  have hp' : 0 < p-1 := by omega
  have logle := Real.log_le_log (by positivity : 0 < (((p-1)*t : ℕ) : ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr hn')
  rw [log_diff hq hp' ht] at slack
  exact ⟨q*t, hq', by linarith [hh t ht', mul_le_mul_of_nonneg_left logle hd.le]⟩

theorem lower_scale {f : ℕ → ℝ} (mono : Monotone f) {p q : ℕ}
    (hp : q < p) (hq : 0 < q) {C d : ℝ} (hd : 0 < d)
    (h : ∀ᶠ t in atTop, f (q*t) + C ≤ f (p*t))
    (slack : d * Real.log (((p+1 : ℕ) : ℝ) / q) ≤ C) :
    ∃ A, ∀ n : ℕ, d * Real.log n - f n ≤ A := by
  apply descent
  obtain ⟨t₀,hh⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((t₀+p)*p)] with n hn
  have hpp : 0 < p := by omega
  let t := n / p
  have large := (Nat.le_div_iff_mul_le hpp).2 hn
  have ht : 0 < t := by unfold t; omega
  have ht' : t₀ ≤ t := by unfold t; omega
  have hn' : p*t ≤ n := Nat.mul_div_le n p
  have hn'' : n ≤ (p+1)*t := by
    have h' := Nat.lt_mul_div_succ n hpp
    rw [Nat.mul_add, mul_one] at h'
    rw [Nat.add_mul, one_mul]
    unfold t
    omega
  have hq' : q*t < n := (Nat.mul_lt_mul_of_pos_right hp ht).trans_le hn'
  have hm := mono hn'
  have logle := Real.log_le_log (by exact_mod_cast show 0 < n by omega : 0 < (n : ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr hn'')
  rw [log_diff hq (Nat.succ_pos p) ht] at slack
  exact ⟨q*t, hq', by linarith [hh t ht', mul_le_mul_of_nonneg_left logle hd.le]⟩

end Scale

theorem slope_limit (f : ℕ → ℝ) (mono : Monotone f)
    (up : ∀ k : ℕ, 4 ≤ k → ∀ᶠ t in atTop,
      f ((3*k-1)*t) ≤ f ((2*k+1)*t) + Real.log (3 + 1/(k:ℝ)))
    (down : ∀ k : ℕ, 4 ≤ k → ∀ᶠ t in atTop,
      f (2*k*t) + Real.log (3 - 1/(k:ℝ)) ≤ f ((3*k+2)*t)) :
    Tendsto (fun n => f n / Real.log n) atTop (𝓝 (Real.log 3 / Real.log (3/2))) := by
  let b := Real.log 3 / Real.log (3/2)
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hb : 0 < b := div_pos (Real.log_pos (by norm_num)) hlog
  have z : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hz : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hl hb)
    obtain ⟨hld,hd0⟩ := max_lt_iff.mp hd
    have small := (lt_div_iff₀ hlog).1 hd'
    have e : ∀ᶠ k : ℕ in atTop, d * Real.log ((3 + 3 * (1/(k:ℝ))) / 2)
        < Real.log (3 - 1/(k:ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => (3 + 3 * (1/(k:ℝ))) / 2) atTop (𝓝 (3/2)) := by
        simpa using ((z.const_mul 3).const_add 3).div_const 2
      have h2 : Tendsto (fun k : ℕ => 3 - 1/(k:ℝ)) atTop (𝓝 3) := by
        simpa using z.const_sub 3
      exact tendsto_const_nhds.mul (h1.log (by norm_num)) |>.eventually_lt
        (h2.log (by norm_num)) small
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 4).and e).exists
    have kk : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    have eq : (((3*k+2+1 : ℕ) : ℝ) / ((2*k : ℕ) : ℝ)) = (3 + 3 * (1/(k:ℝ))) / 2 := by
      push_cast
      field_simp
      ring
    rw [← eq] at hk'
    obtain ⟨A,hA⟩ := lower_scale mono (by omega) (by omega) hd0 (down k hk) hk'.le
    filter_upwards [hz.eventually (eventually_gt_atTop 0),
      (hz.const_mul_atTop (sub_pos.mpr hld)).eventually (eventually_gt_atTop A)] with n hn h
    apply (lt_div_iff₀ hn).2
    change A < (d-l) * Real.log n at h
    linarith [hA n]
  · intro u hu
    obtain ⟨d,hd,hd'⟩ := exists_between hu
    have hd0 := hb.trans hd
    have big := (div_lt_iff₀ hlog).1 hd
    have e : ∀ᶠ k : ℕ in atTop, Real.log (3 + 1/(k:ℝ)) <
        d * Real.log ((3 - 2 * (1/(k:ℝ))) / (2 + 1/(k:ℝ))) := by
      have h1 : Tendsto (fun k : ℕ => (3 - 2 * (1/(k:ℝ))) / (2 + 1/(k:ℝ)))
          atTop (𝓝 (3/2)) := by
        simpa only [mul_zero, sub_zero, add_zero] using! ((z.const_mul 2).const_sub 3).div (z.const_add 2) (by norm_num)
      have h2 : Tendsto (fun k : ℕ => 3 + 1/(k:ℝ)) atTop (𝓝 3) := by
        simpa using z.const_add 3
      exact (h2.log (by norm_num)).eventually_lt
        (tendsto_const_nhds.mul (h1.log (by norm_num))) big
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 4).and e).exists
    have kk : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    have eq : (((3*k-1-1 : ℕ) : ℝ) / ((2*k+1 : ℕ) : ℝ)) =
        (3 - 2 * (1/(k:ℝ))) / (2 + 1/(k:ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [← eq] at hk'
    obtain ⟨A,hA⟩ := upper_scale mono (by omega) (by omega) hd0 (up k hk) hk'.le
    filter_upwards [hz.eventually (eventually_gt_atTop 0),
      (hz.const_mul_atTop (sub_pos.mpr hd')).eventually (eventually_gt_atTop A)] with n hn h
    apply (div_lt_iff₀ hn).2
    change A < (u-d) * Real.log n at h
    linarith [hA n]

theorem growth (pos : ∀ n, 0 < a n) (mono : Monotone a)
    (raw : ∀ k : ℕ, 4 ≤ k → ∀ᶠ t : ℕ in atTop,
      k * a ((3*k-1)*t) ≤ (3*k+1) * a ((2*k+1)*t) ∧
      (3*k-1) * a (2*k*t) ≤ k * a ((3*k+2)*t)) :
    Tendsto (fun n : ℕ => Real.log (a n) / Real.log n) atTop
      (𝓝 (Real.log 3 / Real.log (3 / 2))) := by
  have hp (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast pos n
  refine slope_limit (fun n => Real.log (a n)) (fun i j h =>
    Real.log_le_log (hp _) (Nat.cast_le.mpr (mono h))) ?_ ?_
  · intro k hk
    filter_upwards [raw k hk] with t ht
    have kk : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    have h : (k:ℝ) * a ((3*k-1)*t) ≤ (3*(k:ℝ)+1) * a ((2*k+1)*t) := by
      exact_mod_cast ht.1
    rw [← Real.log_mul (hp _).ne' (by positivity)]
    apply Real.log_le_log (hp _)
    apply le_of_mul_le_mul_left _ kk
    refine h.trans_eq ?_
    field_simp
  · intro k hk
    filter_upwards [raw k hk] with t ht
    have kk : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    have h : ((↑(3*k-1 : ℕ) : ℝ)) * a (2*k*t) ≤ (k:ℝ) * a ((3*k+2)*t) := by
      exact_mod_cast ht.2
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    have h' : 0 < 3 - 1/(k:ℝ) := by
      have h4 : (4:ℝ) ≤ k := by exact_mod_cast hk
      rw [sub_pos, div_lt_iff₀ kk]
      linarith
    rw [← Real.log_mul (hp _).ne' h'.ne']
    apply Real.log_le_log (mul_pos (hp _) h')
    apply le_of_mul_le_mul_left _ kk
    refine le_trans (le_of_eq ?_) h
    field_simp

section Typical

variable {W : ℕ → ℕ → List ℕ}
    (word : ∀ n i, W n i = (List.range n).map fun t => kol (i + t))
variable {b : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ j, b (j + 1) = b j + kol j)
    (run : ∀ j x, b j ≤ x → x < b (j + 1) → kol x = if j % 2 = 0 then 1 else 2)
variable {G : ℕ → Set (List ℕ)}
    (good : ∀ n w, w ∈ G n ↔ ∀ p : ℕ, p < 2 →
      ∃ i, 0 < i ∧ i % 2 = p ∧ W n i = w)
variable {E : ℕ → ℕ → Set (List ℕ)}
    (many : ∀ n m w, w ∈ E n m ↔ ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
      b (j+m) < x + n ∧ W n x = w)

include word zero step run good many

theorem typical
    (D : ℕ → ℕ) (defD : ∀ n, D n = (Set.range (W n) \ G n).ncard)
    (rarity : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, K * D n ≤ a n)
    (tail₀ : ∀ k : ℕ, 0 < k → ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, (2*k+1)*n ≤ 3*k*m → K * (E n m).ncard ≤ a n)
    (k : ℕ) (hk : 4 ≤ k) :
    ∀ᶠ t : ℕ in atTop,
      k * a ((3*k-1)*t) ≤ (3*k+1) * a ((2*k+1)*t) ∧
      (3*k-1) * a (2*k*t) ≤ k * a ((3*k+2)*t) := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (rarity (64*k))
  obtain ⟨p,hp⟩ := eventually_atTop.1 (tail₀ (2*k) (by omega) (64*k))
  filter_upwards [eventually_ge_atTop (s+p+4)] with t ht
  have ht₀ : 4 ≤ t := by omega
  have hk₀ : 0 < k := by omega
  have hkt : t ≤ k*t := by simpa using Nat.mul_le_mul_right t hk₀
  have h1 : 2*k*t+1 ≤ (2*k+1)*t := by rw [Nat.add_mul, one_mul]; omega
  have h2 : (3*k-1)*t ≤ (3*k+2)*t :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2*k*t+1 ≤ (3*k+2)*t := h1.trans (Nat.mul_le_mul_right _ (by omega))
  have ha : (3*k-1)*t = 3*(k*t) - t := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
  have hb : (3*k+2)*t = 3*(k*t) + 2*t := by rw [Nat.add_mul, Nat.mul_assoc]
  have hc : 2*k*t = 2*(k*t) := Nat.mul_assoc _ _ _
  have hd : 3*(2*k*t+1) < (3*k-1)*t + (3*k+2)*t := by omega
  have he : (2*(2*k)+1)*((3*k-1)*t) ≤ 3*(2*k)*(2*k*t+1) := by
    have hcoeff : (2*(2*k)+1)*(3*k-1) ≤ 3*(2*k)*(2*k) := by
      rw [Nat.mul_sub, mul_one]
      apply Nat.sub_le_iff_le_add.mpr
      nlinarith
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right t hcoeff).trans ?_
    rw [Nat.mul_assoc (3*(2*k)) (2*k) t]
    exact Nat.mul_le_mul_left _ (by omega)
  have mon := mono_count word
  have H := squeeze_finite hk₀ (compare_counts word zero step run good many D defD hd)
    (hs _ (by omega)) (hs _ (by omega)) (hp _ (by omega) _ he)
    (mon (Nat.le_succ _)) (mon h3) (mon h2)
  exact ⟨H.1.trans (Nat.mul_le_mul_left _ (mon h1)),H.2⟩

end Typical

/-- Among distinct words of length n the proportion failing to occur
at positive positions of both parities goes to zero. -/
def H1 : Prop :=
  let W := fun n i : ℕ => (List.range n).map fun t => kol (i+t)
  let G := fun n => {w : List ℕ | ∀ p : ℕ, p < 2 →
    ∃ i, 0 < i ∧ i%2 = p ∧ W n i = w}
  ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, K * (Set.range (W n) \ G n).ncard ≤ a n

/-- For every fixed excess over 2/3, a vanishing proportion of
distinct n-words have that many changes per letter. Membership in
E n m means that the window reaches the m-th subsequent run, so at
least m adjacent pairs differ. The grid of excesses is 1/(3k). -/
def H2 : Prop :=
  let W := fun n i : ℕ => (List.range n).map fun t => kol (i+t)
  let b := fun j => ∑ i ∈ Finset.range j, kol i
  let E := fun n m => {w : List ℕ | ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
    b (j+m) < x+n ∧ W n x = w}
  ∀ k : ℕ, 0 < k → ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, (2*k+1)*n ≤ 3*k*m → K * (E n m).ncard ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007782.main := by
  intro h1 h2
  let W := fun n i : ℕ => (List.range n).map fun t => kol (i+t)
  let G := fun n => {w : List ℕ | ∀ p : ℕ, p < 2 →
    ∃ i, 0 < i ∧ i%2 = p ∧ W n i = w}
  let b := fun j => ∑ i ∈ Finset.range j, kol i
  let E := fun n m => {w : List ℕ | ∃ j x, b j ≤ x ∧ x < b (j+1) ∧
    b (j+m) < x+n ∧ W n x = w}
  have word : ∀ n i, W n i = (List.range n).map fun t => kol (i+t) := fun _ _ => rfl
  have step (j : ℕ) : b (j+1) = b j + kol j := Finset.sum_range_succ _ _
  obtain ⟨c,hz,hs,hr⟩ := runs_exist
  have eq : c = b := by
    funext j
    induction j with
    | zero => simp [b,hz]
    | succ j ih => rw [hs, step, ih]
  subst c
  exact growth (pos_count word) (mono_count word)
    (typical word hz step hr (G:=G) (E:=E) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      (fun n => (Set.range (W n) \ G n).ncard) (fun _ => rfl) h1 h2)

end OMA.R_oeis_a007782_R2
