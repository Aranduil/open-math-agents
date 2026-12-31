import OMAReductions.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Optimal spacing of the odd coordinates in the 125 form

Source: https://oeis.org/A187054. The reduction is due to @qadmium.
The masks for the two squares and the valuation tests adapt the proof of
oeis-a187054.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 in this repository.

For n = 127 + 8m, each equality
  m = u² + v(v+1) + 125 j(j+1)/2
gives n = 125(2j+1)² + 2((2u)² + (2v+1)²). Here u may be zero.
We choose several indices at once by keeping sets of feasible m for every
prefix of the indices. Adding j requires an earlier prefix shortened by the
required separation. The gap in z is twice the gap in j.

Two squarefree inputs suffice to show that all six guarantees are optimal,
even for the weaker valuation tests of the requested step.
-/

namespace SpacedCoordinates

def Admissible (n z : ℕ) : Prop :=
  Odd z ∧ 125*z^2 < n ∧ ∀ p : ℕ, p.Prime → p%4 = 3 →
    p*p < (n-125*z^2)/2 → Even (padicValNat p ((n-125*z^2)/2))

abbrev Spaced (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x + d ≤ y

def Feasible (n k d : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ (∀ z ∈ S, Admissible n z) ∧ Spaced S d

private def squares : ℕ → ℕ
  | 0 => 1
  | u+1 => squares u ||| 2 ^ ((u+1)^2)

private def pairs : ℕ → ℕ
  | 0 => 0
  | v+1 => pairs v ||| (squares 795 <<< (v*(v+1)))

private def layer (j : ℕ) : ℕ := pairs 795 <<< (125 * (j*(j+1)/2))

private def sweep (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => sweep f j ||| f j

-- A set bit in packs g k b records k+1 indices below b, each at least
-- g beyond its predecessor. For a last index j the prefix ends before j+1-g.
private def packs (g : ℕ) : ℕ → ℕ → ℕ
  | 0 => sweep layer
  | k+1 => sweep (fun j => packs g k (j+1-g) &&& layer j)

/-- Best simultaneous lower bounds on the gaps for two through seven choices. -/
def spacing : ℕ → ℕ
  | 2 => 82
  | 3 => 28
  | 4 => 18
  | 5 => 6
  | 6 => 4
  | 7 => 2
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem certificate :
    ∀ i : Fin 6, (packs (spacing (i.val+2) / 2) (i.val+1) 101 >>> 315967) %
      2^315983 = 2^315983 - 1 := by
  decide +kernel

private lemma in_range (i : Fin 6) (m : ℕ) (lo : 315967 ≤ m) (hi : m ≤ 631949) :
    (packs (spacing (i.val+2) / 2) (i.val+1) 101).testBit m = true := by
  have h := congrArg (fun x : ℕ => x.testBit (m-315967)) (certificate i)
  have lt : m-315967 < 315983 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel' lo, decide_eq_true lt,
    Bool.true_and] using h

private lemma square_sound (r m : ℕ) (h : (squares r).testBit m = true) :
    ∃ u : ℕ, m = u^2 := by
  induction r with
  | zero =>
    change ((2 : ℕ)^0).testBit m = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨0, by omega⟩
  | succ u ih =>
    rw [squares, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun e => ⟨u+1, e.symm⟩)

private lemma pair_sound (r m : ℕ) (h : (pairs r).testBit m = true) :
    ∃ u v : ℕ, m = u^2 + v*(v+1) := by
  induction r with
  | zero => simp [pairs] at h
  | succ v ih =>
    rw [pairs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    obtain ⟨u, he⟩ := square_sound _ _ h
    exact ⟨u, v, by omega⟩

private lemma layer_sound (j m : ℕ) (h : (layer j).testBit m = true) :
    Admissible (127 + 8*m) (2*j+1) := by
  rw [layer, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, he⟩ := pair_sound _ _ h.2
  have hm : m = u^2 + v*(v+1) + 125 * (j*(j+1)/2) := by omega
  have hj : 2 * (j*(j+1)/2) = j*(j+1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd j with hj | hj
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hj) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (hj.add_odd (by decide : Odd 1))) _
  have eq : 127 + 8*m = 125*(2*j+1)^2 + 2*((2*u)^2 + (2*v+1)^2) := by
    rw [hm]
    linear_combination (500 : ℕ) * hj
  have pos : 0 < (2*u)^2 + (2*v+1)^2 := by positivity
  have repr : (127 + 8*m - 125*(2*j+1)^2)/2 = (2*u)^2 + (2*v+1)^2 := by omega
  refine ⟨⟨j, rfl⟩, by omega, ?_⟩
  intro p hp h4 _
  by_cases hd : p ∣ (127 + 8*m - 125*(2*j+1)^2)/2
  · have hn : (127 + 8*m - 125*(2*j+1)^2)/2 ≠ 0 := by omega
    exact Nat.eq_sq_add_sq_iff.mp ⟨2*u, 2*v+1, repr⟩ p
      (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩) h4
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Even.zero

private lemma sweep_sound (f : ℕ → ℕ) (b m : ℕ) (h : (sweep f b).testBit m = true) :
    ∃ j < b, (f j).testBit m = true := by
  induction b with
  | zero => simp [sweep] at h
  | succ j ih =>
    rw [sweep, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨j, by omega, h⟩

private lemma packs_sound (g k b m : ℕ) (hg : 0 < g)
    (h : (packs g k b).testBit m = true) :
    ∃ S : Finset ℕ, S.card = k+1 ∧
      (∀ z ∈ S, z < 2*b ∧ Admissible (127 + 8*m) z) ∧ Spaced S (2*g) := by
  induction k generalizing b with
  | zero =>
    rw [packs] at h
    obtain ⟨j, hj, hjm⟩ := sweep_sound _ _ _ h
    refine ⟨{2*j+1}, Finset.card_singleton _, ?_, ?_⟩
    · simpa using And.intro (show 2*j+1 < 2*b by omega) (layer_sound j m hjm)
    · simp [Spaced]
  | succ k ih =>
    rw [packs] at h
    obtain ⟨j, hj, hjm⟩ := sweep_sound _ _ _ h
    simp only [Nat.testBit_and, Bool.and_eq_true] at hjm
    obtain ⟨S, size, good, sep⟩ := ih (j+1-g) hjm.1
    have small (x : ℕ) (hx : x ∈ S) : x + 2*g ≤ 2*j+1 := by
      have := (good x hx).1
      omega
    have fresh : 2*j+1 ∉ S := by
      intro mem
      have := small _ mem
      omega
    refine ⟨insert (2*j+1) S, by rw [Finset.card_insert_of_notMem fresh, size], ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨by omega, layer_sound j m hjm.2⟩
      · exact ⟨by have := small z hz; omega, (good z hz).2⟩
    · intro x hx y hy lt
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact small _ ((Finset.mem_insert.mp hx).resolve_left (by omega))
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have := small y hy
        omega
      · exact sep x hx y hy lt

/-- The bounds hold throughout the interval, including multiples of five
and numbers with repeated prime factors. -/
theorem attainable (n k : ℕ) (lo : 2527862 < n) (hi : n ≤ 5055724)
    (res : n%8 = 7) (hk : 2 ≤ k) (hk' : k ≤ 7) : Feasible n k (spacing k) := by
  let m := (n-127)/8
  have eq : 127 + 8*m = n := by unfold m; omega
  have h := in_range ⟨k-2, by omega⟩ m (by omega) (by omega)
  change (packs (spacing (k-2+2) / 2) (k-2+1) 101).testBit m = true at h
  rw [Nat.sub_add_cancel hk] at h
  have hg : 0 < spacing k / 2 ∧ 2 * (spacing k / 2) = spacing k := by
    interval_cases k <;> decide
  obtain ⟨S, size, good, sep⟩ := packs_sound _ _ _ _ hg.1 h
  rw [eq] at good
  rw [hg.2] at sep
  exact ⟨S, by omega, fun z hz => (good z hz).2, sep⟩

-- For an excluded odd coordinate it is enough to find one obstruction
-- prime satisfying the strict inequality in the definition of Admissible.
private lemma restrict (n b : ℕ) (S : Finset ℕ) (P : List ℕ)
    (cert : ∀ i : Fin b, Odd i.val → i.val ∈ S ∨
      ∃ p ∈ P,
        let r := (n-125*i.val^2)/2
        p.Prime ∧ p%4 = 3 ∧ p*p < r ∧ padicValNat p r % 2 = 1)
    {z : ℕ} (hz : z < b) (h : Admissible n z) : z ∈ S := by
  rcases cert ⟨z, hz⟩ h.1 with mem | ⟨p, _, hp, h4, lt, odd⟩
  · exact mem
  · have he := Nat.even_iff.mp (h.2.2 p hp h4 lt)
    exact absurd (he.symm.trans odd) Nat.zero_ne_one

private def pool : Finset ℕ := {5, 9, 31, 33, 123, 129, 141}

private lemma pool_bound {z : ℕ} (h : Admissible 2536967 z) : z ∈ pool := by
  have hz : z < 143 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 2
    have := h.2.1
    omega
  exact restrict 2536967 143 pool [3,7,11,19,23,31,67,79,103,107]
    (by decide +kernel) hz h

private lemma diameter_bound {z : ℕ} (h : Admissible 2648999 z) :
    59 ≤ z ∧ z ≤ 141 := by
  have hz : z < 146 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 2
    have := h.2.1
    omega
  have mem := restrict 2648999 146 {59,67,77,85,99,111,113,129,141}
    [3,7,11,19,23,31,43,67,71,103,239,439,547,839] (by decide +kernel) hz h
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma pool_gaps :
    ∀ S ∈ pool.powerset, 3 ≤ S.card → ¬ Spaced S (spacing S.card + 1) := by
  decide +kernel

private lemma prime_test (p : ℕ) (size : 2 ≤ p ∧ p.sqrt ≤ 120)
    (test : ∀ d : Fin 121, 2 ≤ d.val → ¬ d.val ∣ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨size.1, ?_⟩
  intro m hm hu
  exact test ⟨m, by omega⟩ hm

private lemma two_inputs : Squarefree (2648999 : ℕ) ∧ Squarefree (2536967 : ℕ) := by
  constructor
  · rw [show (2648999 : ℕ) = 19 * (107 * 1303) by decide]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(show Nat.Prime 19 by decide).squarefree,
       (Nat.squarefree_mul (by decide +kernel)).mpr
        ⟨(show Nat.Prime 107 by decide +kernel).squarefree,
          (prime_test 1303 (by decide +kernel) (by decide +kernel)).squarefree⟩⟩
  · rw [show (2536967 : ℕ) = 179 * 14173 by decide]
    exact (Nat.squarefree_mul (by decide +kernel)).mpr
      ⟨(prime_test 179 (by decide +kernel) (by decide +kernel)).squarefree,
        (prime_test 14173 (by decide +kernel) (by decide +kernel)).squarefree⟩

/-- Even on the requested squarefree inputs, no entry can be raised by one. -/
theorem sharp (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 7) :
    ∃ n : ℕ, 2527862 < n ∧ n ≤ 5055724 ∧ Squarefree n ∧ n%8 = 7 ∧ ¬ 5 ∣ n ∧
      ¬ Feasible n k (spacing k + 1) := by
  by_cases two : k = 2
  · subst k
    refine ⟨2648999, by decide, by decide, two_inputs.1, by decide, by decide, ?_⟩
    rintro ⟨S, size, good, sep⟩
    obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have bx := diameter_bound (good x hx)
    have by' := diameter_bound (good y hy)
    change Spaced S 83 at sep
    rcases lt_or_gt_of_ne ne with lt | gt
    · have := sep x hx y hy lt
      omega
    · have := sep y hy x hx gt
      omega
  · refine ⟨2536967, by decide, by decide, two_inputs.2, by decide, by decide, ?_⟩
    rintro ⟨S, size, good, sep⟩
    have sub : S ⊆ pool := fun z hz => pool_bound (good z hz)
    apply pool_gaps S (Finset.mem_powerset.mpr sub) (by omega)
    rw [size]
    exact sep

/-- The seven-coordinate guarantee also has optimal cardinality. -/
theorem no_eighth : ¬ Feasible 2536967 8 0 := by
  rintro ⟨S, size, good, _⟩
  have sub : S ⊆ pool := fun z hz => pool_bound (good z hz)
  have le := Finset.card_le_card sub
  rw [size, show pool.card = 7 by decide] at le
  omega

end SpacedCoordinates

theorem OMA.solution : OMA.R_oeis_a187054_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ res _
  obtain ⟨S, size, good, _⟩ :=
    SpacedCoordinates.attainable n 7 lo hi res (by decide) le_rfl
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact ⟨z, good z hz⟩
