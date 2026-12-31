import OMAReductions.R_good_permutations_composite_mersenne_R1_H3_R1

-- Reduction good-permutations-composite-mersenne.R1.H3.R1.H1.R1 of step good-permutations-composite-mersenne.R1.H3.R1.H1

/-
Write q = 2^(m−1). A start i is marked if the high bits at i,i+1,i+2
coincide. By paired nondivisibility this is equivalent to a nonzero
projected triple sum modulo three (team note 3188491).

We first produce a marked start strictly inside the range. The proof
combines rigidity under dyadic projection with a median argument on
prefix counts (team notes 3319461 and 3319565). We exclude single
intervals of at most six marks.
Three consecutive marks and no others would force a swap at the
half-period up to symmetries. A shifted median cut and two expanding
interval counts rule this out. Four would force a shift of six on the
odd positions. A common density for sliding windows and a modular
inverse exclude that case. Five and six fail at smaller projections.
For m = 5 we check a finite tree of lifts directly in the kernel.

There is also a restriction one level further down. Put p = q/2.
The projection modulo p has two strictly interior nonzero triple sums
at starts at least two apart. To see this, first exclude every lift
of the identity or reflection through two free bits. In the identity
case write the permutation in four rows of length p. A bounded check
at the three seams orients the rows. The signs of sums between bit
changes force all possible projection defects to have low neighbours.
Sliding a balanced median cut then gives a forbidden integral mean.
An induction from order 16 separates two nonzero starts modulo p.

Three configurations remain for m ≥ 6. For isolated marks we find
two pairs across the two rows of length p, with columns differing by
at most one in each pair. H3 excludes these. From an adjacent pair,
H1 rules out a gap before any later mark. Reversal then leaves one
interval. H2 excludes an interval of at least seven marks with a
nonempty left flank. Complementation lets us take the selected run
in H1 and H2 to be low.
-/

namespace OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1

open Finset
open OMA.R_good_permutations_composite_mersenne_R1_H3_R1

namespace InteriorPairs

/-- If neither translated triple has integral mean, then exactly the triples
with a change of high bit have projected sum divisible by three.
The comparison is from root note 3188491, restricted to paired interior blocks. -/
theorem pair_three {q B k : ℕ} (hq : ¬ 3 ∣ q) (hk : k ≤ 3)
    (h : ¬ 3 ∣ B + q * k) (h' : ¬ 3 ∣ B + q * (3 - k)) :
    3 ∣ B ↔ k = 1 ∨ k = 2 := by
  rw [Nat.dvd_iff_mod_eq_zero] at hq ⊢
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod] at h h'
  have rq : q%3 = 1 ∨ q%3 = 2 := by omega
  have rb : B%3 = 0 ∨ B%3 = 1 ∨ B%3 = 2 := by omega
  interval_cases k <;> rcases rq with rq | rq <;> rcases rb with rb | rb | rb <;>
    simp [rq, rb] at *

theorem no_triple {n : ℕ} {a : ℕ → ℕ}
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ n → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, a i)
    {s : ℕ} (hs : 2 ≤ s) (hu : s+2 ≤ n) :
    ¬ 3 ∣ a s + a (s+1) + a (s+2) := by
  have he := h s (s+2) hs (by omega) hu
  rw [sum_Icc_three' a rfl rfl rfl rfl, show s+2-s+1=3 by omega] at he
  exact he

theorem three_decompose (q x y z : ℕ) :
    x+y+z = (x%q + y%q + z%q) + q*(x/q + y/q + z/q) := by
  rw [mul_add, mul_add]
  have := Nat.mod_add_div x q
  have := Nat.mod_add_div y q
  have := Nat.mod_add_div z q
  omega

theorem paired_window {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q s : ℕ} (eq : q = 2^(m-1)) (hs : 2 ≤ s) (hu : s+2 ≤ q-2) :
    (¬ 3 ∣ a s%q + a (s+1)%q + a (s+2)%q) ↔
    a s/q = a (s+1)/q ∧ a (s+1)/q = a (s+2)/q := by
  have hN : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hq : ¬ 3 ∣ q := by
    rw [eq]
    exact fun he => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he)
  have hb (u : ℕ) (l : 2 ≤ u) (r : u ≤ q-2) :
      a (u+q)%q = a u%q ∧ a u/q + a (u+q)/q = 1 ∧ a u/q ≤ 1 := by
    subst q
    exact (top_bit (m:=m) (by omega) ha (t:=u) (by omega) (by omega)).2
  obtain ⟨rs, ps, bs⟩ := hb s hs (by omega)
  obtain ⟨rt, pt, bt⟩ := hb (s+1) (by omega) (by omega)
  obtain ⟨ru, pu, bu⟩ := hb (s+2) (by omega) hu
  have f := no_triple h hs (by omega)
  have g := no_triple h (s:=s+q) (by omega) (by omega)
  rw [three_decompose q] at f
  rw [show s+q+1=s+1+q by omega, show s+q+2=s+2+q by omega,
      three_decompose q, rs, rt, ru,
      show a (s+q)/q + a (s+1+q)/q + a (s+2+q)/q =
        3 - (a s/q + a (s+1)/q + a (s+2)/q) by omega] at g
  rw [pair_three hq (by omega : a s/q + a (s+1)/q + a (s+2)/q ≤ 3) f g]
  exact (show ∀ x y z : ℕ, x ≤ 1 → y ≤ 1 → z ≤ 1 →
      (¬ (x+y+z=1 ∨ x+y+z=2) ↔ x=y ∧ y=z) from by
    intro x y z hx hy hz
    interval_cases x <;> interval_cases y <;> interval_cases z <;> decide) _ _ _ bs bt bu

end InteriorPairs

namespace InteriorPairs

/-- The paired positions in an isometry differ by exactly one half in the range. -/
theorem paired_choices {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    {r i : ℕ} (hr : r = 2^(m-1)) (lo : 1 ≤ i) (hi : i < r) :
    a i = a (i+r)+r ∨ a (i+r) = a i+r := by
  have hn : 2^m = 2*r := hr ▸ pow_succ_pred (m:=m) (by omega)
  have h1 := bmem ha.1 (t:=i) lo (by omega)
  have h2 := bmem ha.1 (t:=i+r) (by omega) (by omega)
  apply eq_add_or_of_modEq (by omega) (by omega)
  · intro e
    have := binj ha.1 lo (by omega) (by omega) (by omega) e
    omega
  subst r
  apply ha.2 (m-1) (by omega) (by omega) _ _ lo (by omega) (by omega) (by omega)
  unfold Nat.ModEq
  simp

theorem incompatible_shift {x y r : ℕ} (hr : ¬ 3 ∣ r) (h : x ≡ y [MOD 3])
    (g : x+r ≡ y [MOD 3]) : False := by
  apply hr
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel h
  simpa using g

/-- Already on seven points the two missing endpoint residues are redundant. -/
theorem anchor_seven {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^3-1)) (Set.Icc 1 (2^3-1)) ∧
      ∀ j, 1 ≤ j → j < 3 → ∀ s t, 1 ≤ s → s ≤ 2^3-1 → 1 ≤ t → t ≤ 2^3-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ i, 2 ≤ i → i ≤ 2^3-2 → a i ≡ i [MOD 3]) :
    ∀ i, 1 ≤ i → i < 2^3 → a i = i := by
  have mid (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 6) : a i = i := by
    have low : 1 ≤ i := by omega
    have high : i ≤ 2^3-1 := by omega
    have hpar : a i ≡ i [MOD 2] := by
      have e : a i % 2 = 0 ↔ i % 2 = 0 :=
        ⟨iso_zero (m:=3) (j:=1) (by decide) (by decide) ha low high,
         iso_zero' (m:=3) (j:=1) (by decide) (by decide) ha low high⟩
      unfold Nat.ModEq
      omega
    have h6 : a i ≡ i [MOD 6] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
        ⟨hpar, h i lo hi⟩
    have hb := bmem ha.1 low high
    unfold Nat.ModEq at h6
    omega
  intro i lo hi
  have h1 := paired_choices (m:=3) (by decide) ha (i:=1) (r:=4) rfl (by decide) (by decide)
  have h3 := paired_choices (m:=3) (by decide) ha (i:=3) (r:=4) rfl (by decide) (by decide)
  have hb := bmem ha.1 lo (by omega)
  have e3 := mid 3 (by decide) (by decide)
  have e5 := mid 5 (by decide) (by decide)
  norm_num at h1 h3
  by_cases l : i=1
  · subst i
    omega
  by_cases u : i=7
  · subst i
    omega
  exact mid i (by omega) (by omega)

/-- A dyadic isometry is forced by agreement with the identity modulo three
on the interior. At every scale a swapped pair would require three to divide
twice a power of two. The offset of an endpoint is read at its interior partner. -/
theorem fix_of_three {m : ℕ} (hm : 4 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ i, 3 ≤ i → i ≤ 2^m-3 → a i ≡ i [MOD 3]) :
    ∀ i, 1 ≤ i → i < 2^m → a i = i := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    let r := 2^(m-1)
    have hr : r = 2^(m-1) := rfl
    have hlo : 8 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
    have hn : 2^m = 2*r := pow_succ_pred (by omega)
    have h3 : ¬ 3 ∣ r :=
      fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    have h32 : ¬ 3 ∣ r+r := by
      rw [← two_mul, ← hn]
      exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    have bar (i : ℕ) (il : 3 ≤ i) (iu : i ≤ r-3) : a i % r ≡ i [MOD 3] := by
      have f := h i il (by omega)
      have g := h (i+r) (by omega) (by omega)
      rcases paired_choices (by omega) ha hr (i:=i) (by omega) (by omega) with e|e
      · have bad := g.add_right r
        rw [← e, Nat.add_assoc] at bad
        exact (incompatible_shift h32 f.symm bad.symm).elim
      · have hb := bmem ha.1 (t:=i+r) (by omega) (by omega)
        rw [Nat.mod_eq_of_lt (show a i < r by omega)]
        exact f
    have low : ∀ i, 1 ≤ i → i < r → a i % r = i := by
      rcases hm.eq_or_lt with eq|lt
      · subst m
        -- At sixteen points the two extra residues are read from positions 6 and 10.
        have aux (i : ℕ) (hi : i=6 ∨ i=10) : a i = i := by
          have l : 1 ≤ i := by omega
          have u : i ≤ 2^4-1 := by omega
          have hb := bmem ha.1 l u
          have h2 : a i % 2^1 = 0 :=
            iso_zero' (m:=4) (j:=1) (by decide) (by decide) ha l u (by omega)
          have h4 : a i % 2^2 ≠ 0 := fun he =>
            (show i % 2^2 ≠ 0 by omega) (iso_zero (m:=4) (j:=2) (by decide) (by decide) ha l u he)
          have h4' : a i ≡ i [MOD 4] := by unfold Nat.ModEq; omega
          have h12 : a i ≡ i [MOD 12] :=
            (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 3)).mp
              ⟨h4', h i (by omega) (by omega)⟩
          unfold Nat.ModEq at h12
          omega
        apply anchor_seven (a:=fun i => a i % 8) (isIso_bar (m:=4) (by decide) ha)
        intro i l u
        by_cases l2 : i = 2
        · subst i
          have e : a 10 % 8 = a 2 % 8 := (top_bit (m:=4) (by decide) ha
            (t:=2) (by decide) (by decide)).2.1
          rw [← e, aux 10 (by decide)]
        by_cases u6 : i = 6
        · subst i
          rw [aux 6 (by decide)]
        exact bar i (by omega) (by norm_num [r]; omega)
      · exact ih (m-1) (by omega) (by omega) (isIso_bar (by omega) ha) bar
    have pair (i : ℕ) (il : 1 ≤ i) (iu : i < r) : a i = i ∧ a (i+r) = i+r := by
      have f := low i il iu
      have hb := bmem ha.1 (t:=i) il (by omega)
      rcases paired_choices (by omega) ha hr il iu with e|e
      · rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show a (i+r) < r by omega)] at f
        by_cases l : 3 ≤ i
        · have bad := h i l (by omega)
          rw [e, f] at bad
          exact (incompatible_shift h3 (Nat.ModEq.refl _) bad).elim
        · have bad := h (i+r) (by omega) (by omega)
          rw [f] at bad
          exact (incompatible_shift h3 (Nat.ModEq.refl _) bad.symm).elim
      · rw [Nat.mod_eq_of_lt (show a i < r by
          have := bmem ha.1 (t:=i+r) (by omega) (by omega)
          omega)] at f
        exact ⟨f, by rw [e, f]⟩
    intro i il iu
    rcases lt_trichotomy i r with lt | eq | gt
    · exact (pair i il lt).1
    · subst i
      exact a_half (by omega) ha
    · obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ i = j+r := ⟨i-r, by omega, by omega⟩
      exact (pair j hj (by omega)).2

end InteriorPairs

namespace InteriorPairs

/-- Two adjacent values and the sums of overlapping triples determine every residue. -/
theorem propagate_three {q r : ℕ} (b c : ℕ → ℕ)
    (h : ∀ i, 3 ≤ i → i+2 ≤ q-3 →
      b i + b (i+1) + b (i+2) ≡ c i + c (i+1) + c (i+2) [MOD 3])
    (e : b r ≡ c r [MOD 3]) (f : b (r+1) ≡ c (r+1) [MOD 3])
    (hr : 3 ≤ r) (hR : r+1 ≤ q-3) :
    ∀ i, 3 ≤ i → i ≤ q-3 → b i ≡ c i [MOD 3] := by
  have ball (k : ℕ) : ∀ i, 3 ≤ i → i ≤ q-3 → r ≤ i+k → i ≤ r+1+k →
      b i ≡ c i [MOD 3] := by
    induction k with
    | zero =>
      intro i lo hi l u
      rcases show i = r ∨ i = r+1 by omega with h | h
      · exact h ▸ e
      · exact h ▸ f
    | succ k ih =>
      intro i lo hi l u
      by_cases small : i < r
      · have e1 := ih (i+1) (by omega) (by omega) (by omega) (by omega)
        have e2 := ih (i+2) (by omega) (by omega) (by omega) (by omega)
        exact e1.add_right_cancel (e2.add_right_cancel (h i lo (by omega)))
      by_cases large : r+1 < i
      · obtain ⟨j, hj⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
        subst i
        have e1 := ih j (by omega) (by omega) (by omega) (by omega)
        have e2 := ih (j+1) (by omega) (by omega) (by omega) (by omega)
        exact (e1.add e2).add_left_cancel (h j (by omega) hi)
      exact ih i lo hi (by omega) (by omega)
  intro i lo hi
  exact ball q i lo hi (by omega) (by omega)

/-- A projected triple sum vanishes on a linear word of either slope. -/
theorem triple_line (i : ℕ) : 3 ∣ i + (i+1) + (i+2) :=
  ⟨i+1, by omega⟩

/-- Complementing an output exchanges its high bit, as the residue is nonzero. -/
theorem flip_bit {q n x : ℕ} (hn : n = 2*q) (lo : 1 ≤ x) (hi : x < n)
    (nz : 1 ≤ x % q) : (q ≤ n-1+1-x ↔ ¬ q ≤ x) := by
  have ne : x ≠ q := by
    intro bad
    rw [bad, Nat.mod_self] at nz
    omega
  omega

theorem residue_sum_compl {q n x : ℕ} (hn : n = 2*q) (lo : 1 ≤ x) (hi : x < n)
    (nz : 1 ≤ x % q) : (n-1+1-x) % q + x%q = q := by
  have ne : x ≠ q := by
    intro bad
    rw [bad, Nat.mod_self] at nz
    omega
  rcases lt_or_gt_of_ne ne with l|g
  · rw [Nat.mod_eq_of_lt l, Nat.mod_eq_sub_mod (show q ≤ n-1+1-x by omega),
        Nat.mod_eq_of_lt (show n-1+1-x-q < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show n-1+1-x < q by omega), Nat.mod_eq_sub_mod g.le,
        Nat.mod_eq_of_lt (show x-q < q by omega)]
    omega

end InteriorPairs

namespace InteriorIdentity

/-- A cut-count version of the median obstruction in team note 3319565.
If the sum of consecutive counts skips the total, it jumps by two.
Unless a width-three chord hits the total, this forces three high bits in a row. -/
theorem median_chord {q : ℕ} (P : ℕ → ℕ) (hq : 16 ≤ q) (h0 : P 0 = 0)
    (hstep : ∀ i, i + 1 < q → P i ≤ P (i + 1) ∧ P (i + 1) ≤ P i + 1)
    (hthree : ∀ i, 1 ≤ i → i + 3 ≤ q - 2 → P (i + 3) < P i + 3) :
    ∃ i j, j < q ∧ (j = i + 1 ∨ j = i + 3) ∧ P i + P j = P (q - 1) := by
  by_contra hn
  have miss (i j : ℕ) (hj : j < q) (hd : j = i + 1 ∨ j = i + 3) :
      P i + P j ≠ P (q - 1) := fun he => hn ⟨i, j, hj, hd, he⟩
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j < q) : P i ≤ P j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hstep j (by omega)).1
  have below (i : ℕ) (hi : i + 1 < q) : P i + P (i + 1) < P (q - 1) := by
    induction i with
    | zero =>
      change P 0 + P 1 < P (q - 1)
      have hle := mono 1 (q - 1) (by omega) (by omega)
      have hne := miss 0 1 (by omega) (Or.inl rfl)
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have h1 := hstep i (by omega)
      have h2 : P (i + 1) ≤ P (i + 2) ∧ P (i + 2) ≤ P (i + 1) + 1 := hstep (i + 1) hi
      have hne := miss (i + 1) (i + 2) hi (Or.inl rfl)
      change P (i + 1) + P (i + 2) < P (q - 1)
      by_contra he
      have left (hl : 1 ≤ i) : P i = P (i - 1) + 1 := by
        have hs := hstep (i - 1) (by omega)
        rw [Nat.sub_add_cancel hl] at hs
        have hm := miss (i - 1) (i + 2) hi (Or.inr (by omega))
        omega
      have right (hr : i + 3 < q) : P (i + 3) = P (i + 2) + 1 := by
        have hs : P (i + 2) ≤ P (i + 3) ∧ P (i + 3) ≤ P (i + 2) + 1 := hstep (i + 2) hr
        have hm := miss i (i + 3) hr (Or.inr rfl)
        omega
      have hl : 1 ≤ i := by
        by_contra h
        have hz : i = 0 := by omega
        subst i
        have hr := right (by omega)
        have hle := mono (0 + 3) (q - 1) (by omega) (by omega)
        omega
      have hr : i + 3 < q := by
        by_contra h
        have ht := left hl
        have hu := congrArg P (show i + 2 = q - 1 by omega)
        omega
      by_cases hu : i + 3 ≤ q - 2
      · have ht := right hr
        have hh := hthree i hl hu
        omega
      · have ht := left hl
        have hh := hthree (i - 1) (by omega) (by omega)
        rw [show i - 1 + 3 = i + 2 by omega] at hh
        omega
  have hlast := below (q - 2) (by omega)
  rw [show q - 2 + 1 = q - 1 by omega] at hlast
  omega

/-- The mean of an odd number of consecutive integers is integral. -/
theorem identity_mean {j u : ℕ} (hj : j ≤ u) (he : (u + j + 1) % 2 = 0) :
    (u - j) ∣ ∑ t ∈ Icc (j + 1) u, t := by
  obtain ⟨s, hs⟩ : ∃ s, u + j + 1 = 2 * s := ⟨(u + j + 1) / 2, by omega⟩
  refine ⟨s, ?_⟩
  have hsum := two_mul_sum_Icc_id u
  rw [sum_Icc_split (fun t => t) (m := j) (by omega) hj,
    mul_add, two_mul_sum_Icc_id] at hsum
  have hfac : j * (j + 1) + 2 * ((u - j) * s) = u * (u + 1) := by
    rw [show 2 * ((u - j) * s) = (u - j) * (2 * s) by ring, ← hs]
    have hu : u = j + (u - j) := by omega
    generalize u - j = v at hu ⊢
    rw [hu]
    ring
  omega

end InteriorIdentity

open InteriorIdentity

namespace InteriorPairs

/-- The complementary interval of a short chord has integral mean
when the prefix counts balance and the projection fixes the chord. -/
theorem fixed_chord {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q i j : ℕ} (eq : q = 2^(m-1)) (hj : j < q) (hd : j = i+1 ∨ j = i+3)
    (hc : (∑ t ∈ Icc 1 i, a t / q) + (∑ t ∈ Icc 1 j, a t / q) =
            ∑ t ∈ Icc 1 (q-1), a t / q)
    (fix : ∀ t, i < t → t ≤ j → a t % q = t) : False := by
  have hq : 16 ≤ q := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have he : q = 2 * 2^(m-1-1) := eq.trans (pow_succ_pred (by omega))
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hmid : a q = q := eq ▸ a_half (by omega) ha
  let b (t : ℕ) := a t % q
  let P (n : ℕ) := ∑ t ∈ Icc 1 n, a t / q
  change P i + P j = P (q-1) at hc
  have total : ∑ t ∈ Icc 1 (q-1), b t = ∑ t ∈ Icc 1 (q-1), t := by
    unfold b
    subst q
    exact sum_bij_eq_sum_id (isIso_bar (by omega) ha).1
  have cut : ∑ t ∈ Icc 1 j, b t =
      (∑ t ∈ Icc 1 i, b t) + (∑ t ∈ Icc (i+1) j, t) := by
    rw [sum_Icc_split b (m:=i) (by omega) (by omega)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro t ht
    exact fix t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
  have pair (t : ℕ) (ht : t < q) :
      ∑ u ∈ Icc 1 t, a u = (∑ u ∈ Icc 1 t, b u) + q * P t ∧
      (∑ u ∈ Icc (1+q) (t+q), a u) + q * P t =
          (∑ u ∈ Icc 1 t, b u) + q * (t+1-1) := by
    unfold b P
    subst q
    exact paired_sums (by omega) ha le_rfl ht
  have x := (pair (q-1) (by omega)).1
  rw [sum_Icc_split a (m:=j) (by omega) (by omega), (pair j hj).1, cut,
    total, ← hc, mul_add] at x
  have y := (pair i (by omega)).2
  rw [Nat.add_sub_cancel, add_comm 1 q] at y
  have z : ∑ t ∈ Icc (q+1) (i+q), t = (∑ t ∈ Icc 1 i, t) + q * i := by
    rw [add_comm q 1, sum_Icc_shift (fun u => u), Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  have f := sum_Icc_last a (s:=j+1) (e:=q-1) (by omega)
  have g := sum_Icc_last (fun t => t) (s:=j+1) (e:=q-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q), hmid] at f
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at g
  have v := sum_Icc_split (fun t => t) (s:=1) (m:=j) (e:=q-1) (by omega) (by omega)
  rw [sum_Icc_split (fun t => t) (s:=1) (m:=i) (e:=j) (by omega) (by omega)] at v
  have equal : ∑ t ∈ Icc (j+1) (i+q), a t = ∑ t ∈ Icc (j+1) (i+q), t := by
    rw [sum_Icc_split a (m:=q) (by omega) (by omega),
        sum_Icc_split (fun t => t) (m:=q) (by omega) (by omega)]
    omega
  have bad := h (j+1) (i+q) (by omega) (by omega) (by omega)
  rw [equal, show i+q-(j+1)+1 = i+q-j by omega] at bad
  exact bad (identity_mean (by omega) (by omega))

end InteriorPairs

open InteriorIdentity

namespace InteriorPairs

/-- A lone possible deviation can be bypassed if the five surrounding
entries are low. This includes the case of an identity projection. -/
theorem low_exception {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q z : ℕ} (eq : q = 2^(m-1)) (zl : 5 ≤ z) (zu : z+2 ≤ q-2)
    (hz : ∀ t, 1 ≤ t → t ≤ q-2 → a t % q ≠ t →
      t = z ∧ ∀ i, z-2 ≤ i → i ≤ z+2 → a i / q = 0) : False := by
  have hq : 16 ≤ q := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  let v (t : ℕ) := a t / q
  let P (n : ℕ) := ∑ t ∈ Icc 1 n, a t / q
  have step (i : ℕ) : P (i+1) = P i + v (i+1) :=
    sum_Icc_last (fun t => a t / q) (by omega)
  have mono (i j : ℕ) (le : i ≤ j) : P i ≤ P j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [step]; exact ih.trans (Nat.le_add_right _ _)
  have cap (i : ℕ) (lo : 1 ≤ i) (hi : i < q) : v i ≤ 1 := by
    subst q
    exact (top_bit (by omega) ha lo hi).2.2.2
  have inc (i : ℕ) (hi : i+1 < q) : P i ≤ P (i+1) ∧ P (i+1) ≤ P i + 1 := by
    rw [step]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add le_rfl (cap _ (by omega) hi)⟩
  have plain (i : ℕ) (lo : 2 ≤ i) (hi : i+2 ≤ q-2)
      (col : v i = v (i+1) ∧ v (i+1) = v (i+2)) :
      i ≤ z ∧ z ≤ i+2 ∧ v i = 0 := by
    have off := (paired_window hm ha h eq lo hi).mpr col
    have miss : ∃ t, i ≤ t ∧ t ≤ i+2 ∧ a t % q ≠ t := by
      by_contra! none
      rw [none i le_rfl (by omega), none (i+1) (by omega) (by omega),
        none (i+2) (by omega) le_rfl] at off
      exact off (triple_line i)
    obtain ⟨t, tl, tu, ne⟩ := miss
    obtain ⟨e, low⟩ := hz t (by omega) (by omega) ne
    exact ⟨by omega, by omega, low i (by omega) (by omega)⟩
  have hthree (i : ℕ) (hl : 1 ≤ i) (hu : i+3 ≤ q-2) : P (i+3) < P i+3 := by
    have s3 : P (i+3) = P i + v (i+1) + v (i+2) + v (i+3) := by
      rw [step (i+2), step (i+1), step i]
    rw [s3]
    have b1 := cap (i+1) (by omega) (by omega)
    have b2 := cap (i+2) (by omega) (by omega)
    have b3 := cap (i+3) (by omega) (by omega)
    by_contra bad
    have c : v (i+1) = v (i+2) ∧ v (i+2) = v (i+3) := by omega
    have := plain (i+1) (by omega) (by omega) c
    omega
  have pos : 0 < P 4 := by
    by_contra bad
    rw [step 3, step 2, step 1] at bad
    change ¬ 0 < P 1 + v 2 + v 3 + v 4 at bad
    have c : v 2 = v 3 ∧ v 3 = v 4 := by omega
    have := plain 2 le_rfl (by omega) c
    omega
  obtain ⟨i, j, hj, hd, hc⟩ := median_chord P hq (by simp [P]) inc hthree
  have ju : j ≤ q-2 := by
    by_contra hn
    rw [show j=q-1 by omega] at hc
    have := mono 4 i (by omega)
    omega
  by_cases fix : ∀ t, i < t → t ≤ j → a t % q = t
  · exact fixed_chord hm ha h eq hj hd hc fix
  push Not at fix
  obtain ⟨t, tl, tu, ne⟩ := fix
  obtain ⟨e, low⟩ := hz t (by omega) (by omega) ne
  change ∀ k, z-2 ≤ k → k ≤ z+2 → v k = 0 at low
  have flat (k : ℕ) (kl : i ≤ k) (ku : k ≤ z+2) : P k = P i := by
    induction k, kl using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [step, low _ (by omega) ku, ih (by omega), Nat.add_zero]
  apply fixed_chord hm ha h eq (i:=z) (j:=z+1) (by omega) (Or.inl rfl)
  · change P z + P (z+1) = P (q-1)
    rw [flat z (by omega) (by omega), flat (z+1) (by omega) (by omega)]
    rw [flat j (by omega) (by omega)] at hc
    exact hc
  · intro t' l u
    by_contra neq
    have := (hz t' (by omega) (by omega) neq).1
    omega

end InteriorPairs

namespace InteriorIdentity

theorem identity_impossible {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    (hid : ∀ t, 1 ≤ t → t < 2^(m-1) → a t % 2^(m-1) = t) : False := by
  have hq : 16 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  apply InteriorPairs.low_exception hm ha h (z:=5) rfl (by omega) (by omega)
  intro t l u off
  exact False.elim (off (hid t l (by omega)))

end InteriorIdentity

namespace InteriorPairs

theorem three_residues {r : ℕ} (hr : 1 ≤ r) (v : ℕ) :
    v ≡ r [MOD 3] ∨ v ≡ r+1 [MOD 3] ∨ v ≡ r-1 [MOD 3] := by
  rcases Nat.le.dest hr with ⟨s, hs⟩
  subst r
  rw [Nat.add_sub_cancel_left]
  unfold Nat.ModEq
  rw [show 1+s+1 = s+2 by omega, show 1+s=s+1 by omega,
      Nat.add_mod s 1, Nat.add_mod s 2]
  have e : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  rcases e with e|e|e <;> rw [e] <;> omega

/-- A projected isometry with every interior triple divisible by three
is either the identity or the reflection, including at the two endpoints. -/
theorem flat_rigidity {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ i, 3 ≤ i → i+2 ≤ 2^m-3 → 3 ∣ b i + b (i+1) + b (i+2)) :
    (∀ t, 1 ≤ t → t < 2^m → b t = t) ∨ (∀ t, 1 ≤ t → t < 2^m → b t + t = 2^m) := by
  let r := 2^(m-1)
  have hn : 2^m = 2*r := pow_succ_pred (by omega)
  have hr : 8 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have h3 : ¬ 3 ∣ r := fun bad =>
    (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have e : b r = r := a_half (by omega) hb
  have aux (c : ℕ → ℕ) (hc : ∀ i, 3 ≤ i → i+2 ≤ 2^m-3 →
      3 ∣ c i + c (i+1) + c (i+2)) (u : c r = r) (v : b (r+1) ≡ c (r+1) [MOD 3]) :
      ∀ i, 3 ≤ i → i ≤ 2^m-3 → b i ≡ c i [MOD 3] :=
    propagate_three b c (fun i l w => (Nat.modEq_zero_iff_dvd.mpr (h i l w)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hc i l w)).symm)
      (by rw [e, u]) v (by omega) (by omega)
  rcases three_residues (by omega : 1 ≤ r) (b (r+1)) with f|f|f
  · have flat := aux (fun _ => r) (fun _ _ _ => ⟨r, by omega⟩) rfl f
    have eq := (flat 3 (by omega) (by omega)).trans (flat (3+r) (by omega) (by omega)).symm
    rcases paired_choices (by omega) hb (i:=3) (r:=r) rfl (by omega) (by omega) with g|g
    · rw [g] at eq
      exact (incompatible_shift h3 (Nat.ModEq.refl _) eq).elim
    · rw [g] at eq
      exact (incompatible_shift h3 (Nat.ModEq.refl _) eq.symm).elim
  · exact Or.inl (fix_of_three hm hb (aux (fun i => i) (fun i _ _ => triple_line i) rfl f))
  · right
    have flip := aux (fun i => 2^m-i)
      (fun i l u => ⟨2^m-i-1, by omega⟩) (by omega)
      (by rw [show 2^m-(r+1)=r-1 by omega]; exact f)
    have fix : ∀ i, 1 ≤ i → i < 2^m → 2^m-1+1-b i = i := by
      apply fix_of_three hm (iso_compl hb)
      intro i l u
      have hi := bmem hb.1 (t:=i) (by omega) (by omega)
      have v := sub_modEq_sub (c:=2^m) (by omega) (by omega) (flip i l u)
      rw [show 2^m-(2^m-i)=i by omega] at v
      rw [show 2^m-1+1=2^m by omega]
      exact v
    intro i l u
    have := fix i l u
    omega

/-- No assumption about an endpoint triple is needed: if all interior
triples are mixed, the projection is flat, and the median chord obstructs
the resulting identity or its complement. -/
theorem constant_window {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) :
    ∃ i, 3 ≤ i ∧ i+2 ≤ q-3 ∧ a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q := by
  subst q
  by_contra hn
  have hw (i : ℕ) (l : 3 ≤ i) (u : i+2 ≤ 2^(m-1)-3) :
      3 ∣ a i%2^(m-1) + a (i+1)%2^(m-1) + a (i+2)%2^(m-1) := by
    by_contra bad
    exact hn ⟨i, l, u, (paired_window hm ha h rfl (s:=i) (by omega) (by omega)).mp bad⟩
  rcases flat_rigidity (by omega : 4 ≤ m-1) (isIso_bar (by omega) ha) hw with hid|hrev
  · exact InteriorIdentity.identity_impossible hm ha h hid
  · apply InteriorIdentity.identity_impossible hm (iso_compl ha) (irb_compl ha h)
    intro t l u
    have hb := bmem ha.1 (t:=t) l (by have := pow_succ_pred (m:=m) (by omega); omega)
    have e := residue_sum_compl (pow_succ_pred (m:=m) (by omega)) hb.1 (by omega)
      (top_bit (by omega) ha l u).1
    have f : a t % 2^(m-1) + t = 2^(m-1) := hrev t l u
    omega

end InteriorPairs

namespace InteriorPairs

/-- Consecutive slopes modulo three agree exactly at a divisible triple. -/
theorem slope_three_iff (b : ℕ → ℕ) (i : ℕ) :
    3 ∣ b i + b (i+1) + b (i+2) ↔ (b (i+1) + 2*b i) % 3 = (b (i+2) + 2*b (i+1)) % 3 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem slope_three_interval (b : ℕ → ℕ) {l u : ℕ} (hu : l ≤ u)
    (h : ∀ i, l ≤ i → i < u → 3 ∣ b i + b (i+1) + b (i+2)) :
    (b (l+1) + 2*b l) % 3 = (b (u+1) + 2*b u) % 3 := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hl ih =>
    exact (ih (fun i hi hj => h i hi (by omega))).trans
      ((slope_three_iff b u).mp (h u hl (by omega)))

/-- When a triple and its dyadic translate both have vanishing sum
modulo three, their initial slopes agree modulo three. -/
theorem translated_slope {r x y z X Y Z : ℕ} (h : 3 ∣ x + y + z) (g : 3 ∣ X + Y + Z)
    (h₀ : x = X + r ∨ X = x + r) (h₁ : y = Y + r ∨ Y = y + r)
    (h₂ : z = Z + r ∨ Z = z + r) :
    (y + 2*x) % 3 = (Y + 2*X) % 3 := by
  rw [Nat.dvd_iff_mod_eq_zero] at h g
  rcases h₀ with hx|hx <;> rcases h₁ with hy|hy <;> rcases h₂ with hz|hz <;> omega

/-- A single exceptional projected triple must touch an interior endpoint.
Otherwise two translated triples straddle it and identify the slopes
on opposite sides of the supposed change. -/
theorem singleton_boundary {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {s : ℕ} (sl : 2 ≤ s) (su : s+2 ≤ 2^m-2)
    (nz : ¬ 3 ∣ b s + b (s+1) + b (s+2))
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 → i ≠ s → 3 ∣ b i + b (i+1) + b (i+2)) :
    s = 2 ∨ s+2 = 2^m-2 := by
  by_contra hn
  let r := 2^(m-1)
  have hN : 2^m = 2*r := pow_succ_pred (by omega)
  have hr : 8 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  obtain ⟨j, jl, js, sj, ju⟩ :
      ∃ j : ℕ, 2 ≤ j ∧ j < s ∧ s < j+r ∧ j+r+2 ≤ 2^m-2 := by
    by_cases hs : s < 2 + r
    · exact ⟨2, le_rfl, by omega, hs, by omega⟩
    · exact ⟨s+1-r, by omega, by omega, by omega, by omega⟩
  have left := slope_three_interval b (l := j) (u := s) js.le
    (fun i hi hj => h i (by omega) (by omega) (by omega))
  have right := slope_three_interval b (l := s+1) (u := j+r) sj
    (fun i hi hj => h i (by omega) (by omega) (by omega))
  have pairs (t : ℕ) (lo : 1 ≤ t) (hi : t < r) : b t = b (t+r)+r ∨ b (t+r) = b t+r :=
    paired_choices (by omega) hb rfl lo hi
  have second := h (j+r) (by omega) ju (by omega)
  rw [show j+r+1 = j+1+r by omega, show j+r+2 = j+2+r by omega] at second
  have eq : (b (j+1) + 2*b j) % 3 = (b (j+r+1) + 2*b (j+r)) % 3 := by
    rw [show j+r+1 = j+1+r by omega]
    exact translated_slope (h j jl (by omega) js.ne) second
      (pairs j (by omega) (by omega)) (pairs (j+1) (by omega) (by omega))
      (pairs (j+2) (by omega) (by omega))
  exact nz ((slope_three_iff b s).mpr (left.symm.trans (eq.trans right.symm)))

end InteriorPairs

namespace InteriorPairs

/-- Equal slopes at two mirror edges preserve the sum of the mirrored values. -/
theorem mirrored_slope {x y u v : ℕ} :
    (y + 2*x) % 3 = (u + 2*v) % 3 ↔ (x+u) % 3 = (y+v) % 3 := by
  omega

theorem mirrored_interval (b : ℕ → ℕ) {n l u : ℕ} (h₁ : l ≤ u)
    (h : ∀ i, l ≤ i → i < u →
        (b (i+1) + 2*b i) % 3 = (b (n-i) + 2*b (n-i-1)) % 3) :
    (b l + b (n-l)) % 3 = (b u + b (n-u)) % 3 := by
  induction u, h₁ using Nat.le_induction with
  | base => rfl
  | succ u hl ih =>
    have f := ih (fun i hi hj => h i hi (by omega))
    rw [show n-u.succ = n-u-1 by omega]
    exact f.trans (mirrored_slope.mp (h u hl (by omega)))

/-- The sum on a pair is determined by its common residue. -/
theorem paired_image_sum {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p t : ℕ} (ep : p = 2^(m-1)) (lo : 1 ≤ t) (hi : t < p) :
    b t + b (t+p) = 2 * (b t % p) + p := by
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have l := bmem hb.1 (t:=t) lo (by omega)
  have u := bmem hb.1 (t:=t+p) (by omega) (by omega)
  rcases paired_choices hm hb ep lo hi with e|e
  · rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show b (t+p) < p by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show b t < p by omega)]
    omega

/-- If the upper triple is divisible by three, the lower triple and the
projection have the same divisibility status. -/
theorem projected_triple {b : ℕ → ℕ} {p i : ℕ}
    (f : ∀ j, i ≤ j → j ≤ i+2 → b j + b (j+p) = 2 * (b j % p) + p)
    (g : 3 ∣ b (i+p) + b (i+p+1) + b (i+p+2)) :
    3 ∣ b i % p + b (i+1) % p + b (i+2) % p ↔ 3 ∣ b i + b (i+1) + b (i+2) := by
  have h₀ := f i le_rfl (by omega)
  have h₁ := f (i+1) (by omega) (by omega)
  have h₂ := f (i+2) (by omega) le_rfl
  rw [show i+p+1 = i+1+p by omega, show i+p+2 = i+2+p by omega,
    Nat.dvd_iff_mod_eq_zero] at g
  simp only [Nat.dvd_iff_mod_eq_zero]
  omega

/-- Two exceptional starts at s,s+1 would give one exceptional edge.
If it falls between a quarter and the midpoint, the sum on the pair of
quarter points shows that even this edge must have the common slope. -/
theorem central_two {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p r s : ℕ} (ep : p = 2^(m-1)) (er : r = 2^(m-1-1))
    (sl : r ≤ s+1) (su : s+2 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1)) : False := by
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : p = 2*r := by rw [ep, er, pow_succ_pred (m:=m-1) (by omega)]
  have hr : 4 ≤ r := er ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1-1)
  have mid : b p = p := by rw [ep]; exact a_half (by omega) hb
  have anchor : b r + b (2^m-r) = b p + b (2^m-p) := by
    have hf : b r % p = r := by
      rw [ep, er]
      exact a_half (m:=m-1) (by omega) (isIso_bar (by omega) hb)
    rw [show 2^m-r = r+p by omega, show 2^m-p = p by omega,
        paired_image_sum (by omega) hb ep (by omega : 1 ≤ r) (by omega), hf, mid]
    omega
  have ok (i : ℕ) (lo : 2 ≤ i) (hi : i+2 ≤ 2^m-2) (u : i < s ∨ s+1 < i) :
      3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have v := (h i lo hi).mp bad
    omega
  have partner := ok (2+p) (by omega) (by omega) (by omega)
  rw [show 2+p+1 = 3+p by omega, show 2+p+2 = 4+p by omega] at partner
  have pair (j : ℕ) (l : 1 ≤ j) (u : j < p) :
      b j = b (j+p)+p ∨ b (j+p) = b j+p := paired_choices (by omega) hb ep l u
  have equal : (b 3 + 2*b 2) % 3 = (b (2+p+1) + 2*b (2+p)) % 3 := by
    rw [show 2+p+1 = 3+p by omega]
    exact translated_slope (ok 2 le_rfl (by omega) (by omega)) partner
      (pair 2 (by omega) (by omega)) (pair 3 (by omega) (by omega))
      (pair 4 (by omega) (by omega))
  have left (i : ℕ) (l : 2 ≤ i) (u : i ≤ s) :
      (b (i+1) + 2*b i) % 3 = (b 3 + 2*b 2) % 3 :=
    (slope_three_interval b l (fun j hj hj' => ok j hj (by omega) (by omega))).symm
  have right (i : ℕ) (l : s+2 ≤ i) (u : i+1 ≤ 2^m-2) :
      (b (i+1) + 2*b i) % 3 = (b (2+p+1) + 2*b (2+p)) % 3 := by
    have aux (k : ℕ) (l' : s+2 ≤ k) (u' : k+1 ≤ 2^m-2) :
        (b (s+2+1) + 2*b (s+2)) % 3 = (b (k+1) + 2*b k) % 3 :=
      slope_three_interval b l' (fun j hj hj' => ok j (by omega) (by omega) (by omega))
    exact (aux i l u).symm.trans (aux (2+p) (by omega) (by omega))
  have reflected (i : ℕ) (l : r ≤ i) (u : i < p) :
      (b (2^m-i) + 2*b (2^m-i-1)) % 3 = (b (2+p+1) + 2*b (2+p)) % 3 := by
    have eq := right (2^m-i-1) (by omega) (by omega)
    rw [show 2^m-i-1+1 = 2^m-i by omega] at eq
    exact eq
  have low := mirrored_interval b (n:=2^m) sl (fun i l u =>
    (left i (by omega) (by omega)).trans
      (equal.trans (reflected i l (by omega)).symm))
  have high := mirrored_interval b (n:=2^m) su (fun i l u =>
    (right i l (by omega)).trans (reflected i (by omega) u).symm)
  rw [anchor] at low
  have e : (b (s+2) + 2*b (s+1)) % 3 = (b (2^m-(s+1)) + 2*b (2^m-(s+1)-1)) % 3 := by
    apply mirrored_slope.mpr
    rw [show 2^m-(s+1)-1 = 2^m-(s+2) by omega]
    exact low.symm.trans high.symm
  have f := (left s (by omega) le_rfl).trans equal
  have g := e.trans (reflected (s+1) sl (by omega))
  exact (h s (by omega) (by omega)).mpr (Or.inl rfl) ((slope_three_iff b s).mpr (f.trans g.symm))

/-- At size sixteen a clean right flank fixes the needed short-end residue.
The paired odd values 5,11 have the center's residue, hence use up 5 and 11. -/
theorem two_sixteen {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^4-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=2 ∨ i=2+1)) : False := by
  have ok (i : ℕ) (l : 4 ≤ i) (u : i ≤ 12) : 3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have v := (h i (by omega) (by omega)).mp bad
    omega
  have period (i : ℕ) (l : 4 ≤ i) (u : i ≤ 11) : b i % 3 = b (i+3) % 3 := by
    have f := ok i l (by omega)
    have g : 3 ∣ b (i+1) + b (i+2) + b (i+3) := ok (i+1) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at f g
    omega
  have v5 : b 5 % 3 = b 8 % 3 := period 5 (by decide) (by decide)
  have v8 : b 8 % 3 = b 11 % 3 := period 8 (by decide) (by decide)
  have v4 : b 4 % 3 = b 13 % 3 := (period 4 (by decide) (by decide)).trans
    ((period 7 (by decide) (by decide)).trans (period 10 (by decide) (by decide)))
  have mid : b 8 = 8 := a_half (m:=4) (by decide) hb
  have odd (i : ℕ) (w : i=5 ∨ i=11) : b i = 5 ∨ b i = 11 := by
    have lo : 1 ≤ i := by omega
    have hi : i ≤ 2^4-1 := by omega
    have bound := bmem hb.1 lo hi
    have parity : b i % 2 ≠ 0 := fun e =>
      (show i % 2^1 ≠ 0 by omega) (iso_zero (m:=4) (j:=1) (by decide) (by decide) hb lo hi e)
    rcases w with rfl|rfl <;> omega
  have o5 := odd 5 (Or.inl rfl)
  have o11 := odd 11 (Or.inr rfl)
  have ne : b 5 ≠ b 11 := fun e => (by decide : (5:ℕ) ≠ 11)
    (binj hb.1 (by decide) (by decide) (by decide) (by decide) e)
  have pair (i : ℕ) (l : 1 ≤ i) (u : i < 8) :
      b i = b (i+8)+8 ∨ b (i+8) = b i+8 := paired_choices (m:=4) (by decide) hb rfl l u
  have p3 : b 3 = b 11+8 ∨ b 11 = b 3+8 := pair 3 (by decide) (by decide)
  have p5 : b 5 = b 13+8 ∨ b 13 = b 5+8 := pair 5 (by decide) (by decide)
  have u3 := bmem hb.1 (t:=3) (by decide) (by decide)
  have u13 := bmem hb.1 (t:=13) (by decide) (by decide)
  have bad : ¬ 3 ∣ b 3 + b 4 + b 5 := (h 3 (by decide) (by decide)).mpr (Or.inr rfl)
  rw [Nat.dvd_iff_mod_eq_zero] at bad
  omega

/-- The only exceptional triples cannot be one adjacent pair.
After reversal the two starts lie on the left. Projecting to half size
preserves both starts until the quarter-point argument applies, or
the size-sixteen boundary case is reached. -/
theorem exact_two_impossible {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {s : ℕ} (sl : 2 ≤ s) (su : s+3 ≤ 2^m-2)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1)) : False := by
  induction m using Nat.strong_induction_on generalizing b s with
  | h m ih =>
    let p := 2^(m-1)
    let r := 2^(m-1-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : p = 2*r := pow_succ_pred (m:=m-1) (by omega)
    have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1-1)
    have half (c : ℕ → ℕ)
        (hc : Set.BijOn c (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
          ∀ j, 1 ≤ j → j < m → ∀ i t, 1 ≤ i → i ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
              i ≡ t [MOD 2^j] → c i ≡ c t [MOD 2^j])
        (w : ℕ) (wl : 2 ≤ w) (wu : w+2 ≤ p)
        (hw : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
          ((¬ 3 ∣ c i + c (i+1) + c (i+2)) ↔ i=w ∨ i=w+1)) : False := by
      by_cases cent : r ≤ w+1
      · exact central_two hm hc rfl rfl cent wu hw
      rcases hm.eq_or_lt with eq|lt
      · subst m
        have r4 : r = 4 := rfl
        have e : w = 2 := by omega
        subst w
        exact two_sixteen hc hw
      · refine ih (m-1) (by omega) (by omega) (isIso_bar (by omega) hc) wl
          (by change w+3 ≤ p-2; omega) ?_
        intro i il iu
        change i+2 ≤ p-2 at iu
        have up : 3 ∣ c (i+p) + c (i+p+1) + c (i+p+2) := by
          by_contra bad
          have v := (hw (i+p) (by omega) (by omega)).mp bad
          omega
        have sum (j : ℕ) (l : i ≤ j) (u : j ≤ i+2) :
            c j + c (j+p) = 2*(c j % p)+p :=
          paired_image_sum (by omega) hc rfl (by omega) (by omega)
        exact (not_congr (projected_triple sum up)).trans (hw i il (by omega))
    by_cases le : s+2 ≤ p
    · exact half b hb s sl le h
    · refine half _ (iso_rev hb) (2^m-s-3) (by omega) (by omega) ?_
      intro i il iu
      have v := h (2^m-(i+2)) (by omega) (by omega)
      rw [show 2^m-(i+2)+1 = 2^m-(i+1) by omega, show 2^m-(i+2)+2 = 2^m-i by omega] at v
      rw [show 2^m-1+1 = 2^m by omega]
      rw [Nat.dvd_iff_mod_eq_zero] at v ⊢
      omega

end InteriorPairs

namespace InteriorPairs

theorem same_colour {q x y : ℕ} (hq : 0 < q) (hx : x/q ≤ 1) (hy : y/q ≤ 1) :
    (x/q = y/q ↔ (x < q ↔ y < q)) := by
  have aux (w : ℕ) : w < q ↔ w/q = 0 := (Nat.div_eq_zero_iff_lt hq).symm
  rw [aux, aux]
  generalize x/q = a at hx ⊢
  generalize y/q = b at hy ⊢
  omega

/-- Complement the outputs if necessary to put the selected column below q.
The set of starts of monochromatic triples does not change. -/
theorem orient {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q r : ℕ} (eq : q = 2^(m-1)) (lr : 2 ≤ r) (ur : r ≤ q-2) :
    ∃ f : ℕ → ℕ, (Set.BijOn f (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → f s ≡ f t [MOD 2^j]) ∧
      (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, f i) ∧
      (∀ i, 2 ≤ i → i ≤ q-2 → (f i < q ↔ a i/q = a r/q)) ∧
      ∀ i, 2 ≤ i → i+2 ≤ q-2 →
        ((¬ 3 ∣ f i%q + f (i+1)%q + f (i+2)%q) ↔
         a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q) := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hq : 0 < q := by omega
  have bc (i : ℕ) (l : 2 ≤ i) (u : i ≤ q-2) : 1 ≤ a i%q ∧ a i/q ≤ 1 := by
    subst q
    have t := top_bit (by omega) ha (t:=i) (by omega) (by omega)
    exact ⟨t.1, t.2.2.2⟩
  by_cases low : a r < q
  · refine ⟨a, ha, h, ?_, fun i li ui => paired_window hm ha h eq li ui⟩
    intro i li ui
    rw [same_colour hq (bc i li ui).2 (bc r lr ur).2]
    tauto
  · let f := fun i => 2^m-1+1-a i
    have hf (i : ℕ) (l : 2 ≤ i) (u : i ≤ q-2) : f i%q + a i%q = q := by
      have mem := bmem ha.1 (t:=i) (by omega) (by omega)
      exact residue_sum_compl hn mem.1 (by omega) (bc i l u).1
    refine ⟨f, iso_compl ha, irb_compl ha h, ?_, ?_⟩
    · intro i li ui
      rw [same_colour hq (bc i li ui).2 (bc r lr ur).2]
      have mem := bmem ha.1 (t:=i) (by omega) (by omega)
      have bit := flip_bit hn mem.1 (by omega) (bc i li ui).1
      unfold f
      omega
    · intro i li ui
      have hi := hf i li (by omega)
      have hj := hf (i+1) (by omega) (by omega)
      have hk := hf (i+2) (by omega) ui
      have total :
          (f i%q + f (i+1)%q + f (i+2)%q) + (a i%q + a (i+1)%q + a (i+2)%q) = 3*q := by
        omega
      rw [← paired_window hm ha h eq li ui]
      have divsum : 3 ∣ (f i%q + f (i+1)%q + f (i+2)%q) +
          (a i%q + a (i+1)%q + a (i+2)%q) := ⟨q, total⟩
      exact not_congr ⟨fun h1 => (Nat.dvd_add_iff_right h1).mpr divsum,
        fun h2 => (Nat.dvd_add_iff_left h2).mpr divsum⟩

/-- Reversing the inputs exchanges the two halves. Pairing the positions
back into the first half reverses the word and complements each bit. -/
theorem mirror {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    {q i : ℕ} (eq : q = 2^(m-1)) (l : 2 ≤ i) (u : i+2 ≤ q-2) :
    let v := fun t => a t / q
    let w := fun t => a (2^m-1+1-t) / q
    (w i = w (i+1) ∧ w (i+1) = w (i+2)) ↔
      (v (q-i-2) = v (q-i-2+1) ∧ v (q-i-2+1) = v (q-i-2+2)) := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have pair (t j : ℕ) (ht : 2 ≤ t) (hj : 2 ≤ j) (e : t+j=q) :
      a j/q + a (2^m-1+1-t)/q = 1 := by
    rw [show 2^m-1+1-t = j+q by omega]
    subst q
    exact (top_bit (by omega) ha (t:=j) (by omega) (by omega)).2.2.1
  have p0 := pair i (q-i-2+2) l (by omega) (by omega)
  have p1 := pair (i+1) (q-i-2+1) (by omega) (by omega) (by omega)
  have p2 := pair (i+2) (q-i-2) (by omega) (by omega) (by omega)
  dsimp only
  omega

end InteriorPairs

namespace InteriorPairs

/-- A nonempty set of starts with no bounded gap is a single interval. -/
theorem one_interval {P : ℕ → Prop} {q : ℕ}
    (hseed : ∃ i, 3 ≤ i ∧ i+2 ≤ q-3 ∧ P i)
    (hgap : ∀ i j, 2 ≤ i → i+1 < j → j+2 ≤ q-2 → P i → ¬ P (i+1) →
      (∀ k, i < k → k < j → ¬ P k) → ¬ P j) :
    ∃ l u, 2 ≤ l ∧ l ≤ u ∧ u+2 ≤ q-2 ∧
      ∀ i, 2 ≤ i → i+2 ≤ q-2 → (P i ↔ l ≤ i ∧ i ≤ u) := by
  classical
  let B := (Icc 2 (q-4)).filter P
  have bn : B.Nonempty := by
    obtain ⟨i, il, iu, pi⟩ := hseed
    exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, pi⟩⟩
  let l := B.min' bn
  let u := B.max' bn
  have el : l ∈ B := B.min'_mem bn
  have eu : u ∈ B := B.max'_mem bn
  obtain ⟨ll, lu⟩ := mem_Icc.mp (mem_filter.mp el).1
  obtain ⟨ul, uu⟩ := mem_Icc.mp (mem_filter.mp eu).1
  have pu := (mem_filter.mp eu).2
  have next (i : ℕ) (li : 2 ≤ i) (iu : i < u) (pi : P i) : P (i+1) := by
    by_contra bad
    have forbid (k : ℕ) : i < k → k ≤ u → ¬ P k := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro ki ku
        by_cases h1 : k=i+1
        · exact h1 ▸ bad
        exact hgap i k li (by omega) (by omega) pi bad (fun j a b => ih j b a (by omega))
    exact forbid u iu le_rfl pu
  refine ⟨l, u, ll, B.min'_le _ eu, by omega, ?_⟩
  intro i il iu
  constructor
  · intro pi
    have e : i ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨il, by omega⟩, pi⟩
    exact ⟨B.min'_le _ e, B.le_max' _ e⟩
  · rintro ⟨li, ui⟩
    clear il iu
    induction i, li using Nat.le_induction with
    | base => exact (mem_filter.mp el).2
    | succ i ii ih => exact next i (by omega) (by omega) (ih (by omega))

theorem span_of_starts {v : ℕ → ℕ} {l u : ℕ} (lu : l ≤ u)
    (h : ∀ i, l ≤ i → i ≤ u → v i = v (i+1) ∧ v (i+1) = v (i+2)) :
    ∀ i, l ≤ i → i ≤ u+2 → v i = v l := by
  have base (i : ℕ) (li : l ≤ i) (iu : i ≤ u) : v i = v l := by
    induction i, li using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (h i hi (by omega)).1.symm.trans (ih (by omega))
  intro i il iu
  rcases le_or_gt i u with small | large
  · exact base i il small
  have a := h u lu le_rfl
  have b := base u lu le_rfl
  rcases show i = u+1 ∨ i = u+2 by omega with e|e
  · exact e ▸ a.1.symm.trans b
  · exact e ▸ a.2.symm.trans (a.1.symm.trans b)

end InteriorPairs

namespace InteriorPairs

/-- A transposition at p−1 and q−1 changes the projected sum by p at
each of the three interior windows containing p−1. All five bits agree. -/
theorem swapped_run {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t) :
    ∀ i, p-3 ≤ i → i ≤ p+1 → a i/q = a (p-1)/q := by
  have hq : 16 ≤ q := by
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have h3 : ¬ 3 ∣ p := by
    intro bad
    have hd : 3 ∣ 2^(m-1) := by rw [← eq, hp]; exact dvd_mul_of_dvd_right bad 2
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have triple (j : ℕ) (l : p-3 ≤ j) (u : j ≤ p-1) :
      a j/q = a (j+1)/q ∧ a (j+1)/q = a (j+2)/q := by
    apply (paired_window hm ha h eq (s:=j) (by omega) (by omega)).mp
    have total : a j%q + a (j+1)%q + a (j+2)%q = j+(j+1)+(j+2)+p := by
      rw [hswap j (by omega) (by omega), hswap (j+1) (by omega) (by omega),
          hswap (j+2) (by omega) (by omega)]
      split_ifs <;> omega
    rw [total, ← Nat.dvd_add_iff_right (triple_line j)]
    exact h3
  have hc := span_of_starts (v:=fun i => a i/q) (l:=p-3) (u:=p-1) (by omega) triple
  intro i li ui
  exact (hc i li (by omega)).trans (hc (p-1) (by omega) (by omega)).symm

end InteriorPairs

namespace InteriorPairs

/-- For odd lengths 2i+1 the forbidden count is i+1. Extending a window
by two bits leaves the left count above, and the right count below,
this moving threshold. At the last length their difference cannot be one. -/
theorem expanding_counts (L R : ℕ → ℕ) {K : ℕ} (hk : 1 ≤ K)
    (hL : L 1 = 3) (hR : R 1 ≤ 1)
    (hLstep : ∀ i, 1 ≤ i → i < K → L i ≤ L (i+1))
    (hRstep : ∀ i, 1 ≤ i → i < K → R (i+1) ≤ R i + 2)
    (hmissL : ∀ i, 1 ≤ i → i ≤ K → L i ≠ i+1)
    (hmissR : ∀ i, 1 ≤ i → i ≤ K → R i ≠ i+1)
    (hclose : L K ≤ R K + 1) : False := by
  have gap (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ K) : i+2 ≤ L i ∧ R i ≤ i := by
    induction i, lo using Nat.le_induction with
    | base => exact ⟨by omega, hR⟩
    | succ i lo ih =>
      have prev := ih (by omega)
      have left := hLstep i lo (by omega)
      have right := hRstep i lo (by omega)
      have ml := hmissL (i+1) (by omega) hi
      have mr := hmissR (i+1) (by omega) hi
      omega
  have last := gap K hk le_rfl
  omega

/-- The sum of the indices on an odd window remains divisible by the
length after adding a constant to every entry. -/
theorem odd_window_shift {s e i p S : ℕ} (hs : 1 ≤ s) (he : e+1-s = 2*i+1)
    (h : S = (∑ t ∈ Icc s e, t) + p*(2*i+1)) : 2*i+1 ∣ S := by
  obtain ⟨j,hj⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
  have ht : (e-j) ∣ ∑ t ∈ Icc (j+1) e, t :=
    InteriorIdentity.identity_mean (by omega) (by omega)
  rw [show e-j = 2*i+1 by omega, ← hj] at ht
  rw [h]
  exact dvd_add ht ⟨p, Nat.mul_comm _ _⟩

/-- In the projection swapping p−1 and q−1, an interval containing
only the first exceptional site gains p in its sum. An interval
containing only the second loses p. -/
theorem swap_end_sums {a : ℕ → ℕ} {q p : ℕ} (hq : 16 ≤ q) (hp : q = 2*p)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t) :
    (∀ e, p-1 ≤ e → e ≤ q-2 →
      ∑ t ∈ Icc (p-1) e, a t % q = (∑ t ∈ Icc (p-1) e, t) + p) ∧
    (∀ s, p ≤ s → s ≤ q-2 →
      (∑ t ∈ Icc s (q-1), a t % q) + p = ∑ t ∈ Icc s (q-1), t) := by
  have mid (s e : ℕ) (hs : p ≤ s) (he : e ≤ q-2) :
      ∑ t ∈ Icc s e, a t % q = ∑ t ∈ Icc s e, t := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
    rw [hswap t (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  constructor
  · intro e lo hi
    rw [sum_Icc_first (fun t => a t % q) lo, sum_Icc_first (fun t => t) lo,
        mid (p-1+1) e (by omega) hi, hswap (p-1) (by omega) (by omega), if_pos rfl]
    omega
  · intro s lo hi
    have h₁ := sum_Icc_last (fun t => a t % q) (s:=s) (e:=q-2) (by omega)
    have h₂ := sum_Icc_last (fun t => t) (s:=s) (e:=q-2) (by omega)
    rw [show q-2+1 = q-1 by omega] at h₁ h₂
    rw [h₁, h₂, mid s (q-2) lo le_rfl, hswap (q-1) (by omega) (by omega),
        if_neg (by omega), if_pos rfl]
    omega

/-- Counts of high bits from p−1 to the right and from q−1 to the left
cannot hit i+1 at length 2i+1. In each case one of the two lifts would
have the same sum as consecutive integers shifted by p. -/
theorem swap_forbidden_counts {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ t ∈ Icc s e, a t)
    {q p : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t)
    {i : ℕ} (lo : 1 ≤ i) (hi : 2*i+1 ≤ p-1) :
    (∑ t ∈ Icc (p-1) (p-1+2*i), a t / q) ≠ i+1 ∧
    (∑ t ∈ Icc (q-1-2*i) (q-1), a t / q) ≠ i+1 := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hq : 16 ≤ q := by
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have sums (s e : ℕ) (hs : 1 ≤ s) (he : e < q) :
      (∑ t ∈ Icc s e, a t) = (∑ t ∈ Icc s e, a t % q) + q*(∑ t ∈ Icc s e, a t / q) ∧
      (∑ t ∈ Icc (s+q) (e+q), a t) + q*(∑ t ∈ Icc s e, a t / q) =
        (∑ t ∈ Icc s e, a t % q) + q*(e+1-s) := by
    subst q
    exact paired_sums (by omega) ha hs he
  obtain ⟨left,right⟩ := swap_end_sums hq hp hswap
  constructor
  · intro hit
    have hs := (sums (p-1) (p-1+2*i) (by omega) (by omega)).2
    rw [hit, left _ (by omega) (by omega), show p-1+2*i+1-(p-1) = 2*i+1 by omega] at hs
    have he := h (p-1+q) (p-1+2*i+q) (by omega) (by omega) (by omega)
    rw [show p-1+2*i+q-(p-1+q)+1 = 2*i+1 by omega] at he
    have balance : p+q*(2*i+1) = p*(2*i+1) + q*(i+1) := by rw [hp]; ring
    exact he (odd_window_shift (s:=p-1) (e:=p-1+2*i) (p:=p) (by omega) (by omega) (by omega))
  · intro hit
    have hs := (sums (q-1-2*i) (q-1) (by omega) (by omega)).1
    rw [hit] at hs
    have hr := right (q-1-2*i) (by omega) (by omega)
    have he := h (q-1-2*i) (q-1) (by omega) (by omega) (by omega)
    rw [show q-1-(q-1-2*i)+1 = 2*i+1 by omega] at he
    have balance : q*(i+1) = p + p*(2*i+1) := by rw [hp]; ring
    exact he (odd_window_shift (s:=q-1-2*i) (e:=q-1) (p:=p) (by omega) (by omega) (by omega))

/-- If the last bit is zero, count towards the left from p−1 and
towards the right from 1. For the second window include q−1 and q
before the translate of the prefix. -/
theorem swap_prefix_forbidden {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ t ∈ Icc s e, a t)
    {q p : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t)
    (hlast : a (q-1)/q = 0) {i : ℕ} (lo : 1 ≤ i) (hi : 2*i+1 ≤ p-1) :
    (∑ t ∈ Icc (p-1-2*i) (p-1), a t / q) ≠ i+1 ∧
    1 + (∑ t ∈ Icc 1 (2*i-1), a t / q) ≠ i+1 := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hq : 16 ≤ q := by
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have sums (s e : ℕ) (hs : 1 ≤ s) (he : e < q) :
      (∑ t ∈ Icc (s+q) (e+q), a t) + q*(∑ t ∈ Icc s e, a t / q) =
        (∑ t ∈ Icc s e, a t % q) + q*(e+1-s) := by
    subst q
    exact (paired_sums (by omega) ha hs he).2
  have regular (s e : ℕ) (hs : 1 ≤ s) (he : e ≤ p-2) :
      ∑ t ∈ Icc s e, a t % q = ∑ t ∈ Icc s e, t := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp ht
    rw [hswap t (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  constructor
  · intro hit
    have left :
        ∑ t ∈ Icc (p-1-2*i) (p-1), a t % q = (∑ t ∈ Icc (p-1-2*i) (p-1), t) + p := by
      have h₁ := sum_Icc_last (fun t => a t % q) (s:=p-1-2*i) (e:=p-2) (by omega)
      have h₂ := sum_Icc_last (fun t => t) (s:=p-1-2*i) (e:=p-2) (by omega)
      rw [show p-2+1 = p-1 by omega] at h₁ h₂
      rw [h₁, h₂, regular _ _ (by omega) le_rfl,
          hswap (p-1) (by omega) (by omega), if_pos rfl]
      omega
    have hs := sums (p-1-2*i) (p-1) (by omega) (by omega)
    rw [hit, left, show p-1+1-(p-1-2*i) = 2*i+1 by omega] at hs
    have he := h (p-1-2*i+q) (p-1+q) (by omega) (by omega) (by omega)
    rw [show p-1+q-(p-1-2*i+q)+1 = 2*i+1 by omega] at he
    have balance : p+q*(2*i+1) = p*(2*i+1) + q*(i+1) := by rw [hp]; ring
    exact he (odd_window_shift (s:=p-1-2*i) (e:=p-1) (p:=p) (by omega) (by omega) (by omega))
  · intro hit
    have mid : a q = q := by rw [eq]; exact a_half (by omega) ha
    have last := Nat.mod_add_div (a (q-1)) q
    rw [hswap (q-1) (by omega) (by omega), if_neg (by omega), if_pos rfl,
        hlast, Nat.mul_zero, Nat.add_zero] at last
    have count : (∑ t ∈ Icc 1 (2*i-1), a t / q) = i := by omega
    have hs := sums 1 (2*i-1) le_rfl (by omega)
    rw [count, regular _ _ le_rfl (by omega), Nat.add_sub_cancel] at hs
    have st : ∑ t ∈ Icc (1+q) (2*i-1+q), t =
        (∑ t ∈ Icc 1 (2*i-1), t) + q*(2*i-1) := by
      rw [sum_Icc_shift (fun t => t) 1 (2*i-1) q, Finset.sum_add_distrib]
      simp [Nat.mul_comm]
    have expand (f : ℕ → ℕ) : ∑ t ∈ Icc (q-1) (2*i-1+q), f t =
        f (q-1) + (f q + ∑ t ∈ Icc (1+q) (2*i-1+q), f t) := by
      rw [sum_Icc_first f (by omega), show q-1+1 = q by omega,
          sum_Icc_first f (by omega), add_comm q 1]
    have mean : (∑ t ∈ Icc (q-1) (2*i-1+q), a t) + p*(2*i+1) =
        ∑ t ∈ Icc (q-1) (2*i-1+q), t := by
      rw [expand a, expand (fun t => t), mid, ← last, st]
      have balance : p*(2*i+1) = p + q*i := by rw [hp]; ring
      omega
    have ht : 2*i+1 ∣ ∑ t ∈ Icc (q-1) (2*i-1+q), t :=
      odd_window_shift (s:=q-1) (e:=2*i-1+q) (p:=0) (by omega) (by omega) (by simp)
    rw [← mean] at ht
    have he := h (q-1) (2*i-1+q) (by omega) (by omega) (by omega)
    rw [show 2*i-1+q-(q-1)+1 = 2*i+1 by omega] at he
    exact he ((Nat.dvd_add_iff_left (show 2*i+1 ∣ p*(2*i+1) from ⟨p, Nat.mul_comm _ _⟩)).mpr ht)

/-- When the last bit is zero the two counts come from opposite ends
of the positions 1 through p−1. At the final length the first count
uses that whole interval. The second omits two bits and adds one. -/
theorem swap_last_high {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ t ∈ Icc s e, a t)
    {q p K : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p) (hK : p = 2*K+2)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t)
    (hone : a (p-1) / q = 1) : a (q-1) / q = 1 := by
  have hq : 16 ≤ q := by
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  let v (t : ℕ) := a t / q
  have bit (i : ℕ) (lo : 1 ≤ i) (hi : i < q) : v i ≤ 1 := by
    unfold v
    subst q
    exact (top_bit (by omega) ha lo hi).2.2.2
  by_contra bad
  have low : a (q-1) / q = 0 := by
    have h₀ : a (q-1)/q ≤ 1 := bit (q-1) (by omega) (by omega)
    generalize a (q-1)/q = w at h₀ bad ⊢
    omega
  let L (i : ℕ) := ∑ t ∈ Icc (p-1-2*i) (p-1), v t
  let R (i : ℕ) := 1 + ∑ t ∈ Icc 1 (2*i-1), v t
  have miss (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ K) : L i ≠ i+1 ∧ R i ≠ i+1 :=
    swap_prefix_forbidden hm ha h eq hp hswap low lo (by omega)
  have extend (j : ℕ) (l : 1 ≤ j) (u : j+2 < q) :
      (∑ t ∈ Icc 1 (j+2), v t) ≤ (∑ t ∈ Icc 1 j, v t) + 2 := by
    have h₁ := bit (j+1) (by omega) (by omega)
    have h₂ := bit (j+2) (by omega) u
    have b₁ := sum_Icc_last v (s:=1) (e:=j) (by omega)
    have b₂ := sum_Icc_last v (s:=1) (e:=j+1) (by omega)
    change (∑ t ∈ Icc 1 (j+2), v t) = (∑ t ∈ Icc 1 (j+1), v t) + v (j+2) at b₂
    omega
  refine expanding_counts L R (K:=K) (by omega) ?_ ?_ ?_ ?_
    (fun i l u => (miss i l u).1) (fun i l u => (miss i l u).2) ?_
  · have bits := swapped_run hm ha h eq hp hswap
    have hi (i : ℕ) (l : p-3 ≤ i) (u : i ≤ p+1) : v i = 1 :=
      (bits i l u).trans hone
    unfold L
    rw [sum_Icc_three' v (x:=p-3) (y:=p-2) (z:=p-1) (by omega) (by omega) (by omega) (by omega),
        hi _ (by omega) (by omega), hi _ (by omega) (by omega), hi _ (by omega) (by omega)]
  · have h₁ := bit 1 le_rfl (by omega)
    have h₂ := (miss 1 le_rfl (by omega)).2
    have h₃ : R 1 = 1 + v 1 := by change 1 + ∑ t ∈ Icc 1 1, v t = _; simp
    omega
  · intro i _ hi
    have next : p-1-2*(i+1)+1+1 = p-1-2*i := by omega
    unfold L
    rw [sum_Icc_first v (s:=p-1-2*(i+1)) (by omega),
        sum_Icc_first v (s:=p-1-2*(i+1)+1) (by omega), next]
    omega
  · intro i lo hi
    have bound := extend (2*i-1) (by omega) (by omega)
    unfold R
    rw [show 2*(i+1)-1 = 2*i-1+2 by omega]
    omega
  · have bound := extend (p-3) (by omega) (by omega)
    rw [show p-3+2 = p-1 by omega] at bound
    unfold L R
    rw [show p-1-2*K = 1 by omega, show 2*K-1 = p-3 by omega]
    omega

/-- The transposition cannot have a high bit at p−1. -/
theorem transposition_high {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p)
    (hswap : ∀ t, 1 ≤ t → t < q →
      a t % q = if t = p-1 then q-1 else if t = q-1 then p-1 else t)
    (hone : a (p-1) / q = 1) : False := by
  have hq : 16 ≤ q := by
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hmid : a q = q := by rw [eq]; exact a_half (by omega) ha
  have bit (i : ℕ) (lo : 1 ≤ i) (hi : i < q) : a i/q ≤ 1 := by
    subst q
    exact (top_bit (by omega) ha lo hi).2.2.2
  have tail : a (q-2)/q + a (q-1)/q ≤ 1 := by
    have b₁ := bit (q-2) (by omega) (by omega)
    have b₂ := bit (q-1) (by omega) (by omega)
    by_contra bad
    have first := Nat.mod_add_div (a (q-2)) q
    have last := Nat.mod_add_div (a (q-1)) q
    rw [hswap (q-2) (by omega) (by omega), if_neg (by omega), if_neg (by omega),
        show a (q-2)/q = 1 by omega, Nat.mul_one] at first
    rw [hswap (q-1) (by omega) (by omega), if_neg (by omega), if_pos rfl,
        show a (q-1)/q = 1 by omega, Nat.mul_one] at last
    have hf := h (q-2) q (by omega) (by omega) (by omega)
    rw [show q-(q-2)+1 = 3 by omega,
        sum_Icc_three' a (x:=q-2) (y:=q-1) (z:=q) rfl (by omega) (by omega) (by omega)] at hf
    exact hf ⟨q-1+p, by omega⟩
  have pe : p = 2 * 2^(m-1-1-1) := by
    have h₁ : 2^(m-1) = 2 * 2^(m-1-1) := pow_succ_pred (by omega)
    have h₂ : 2^(m-1-1) = 2 * 2^(m-1-1-1) := pow_succ_pred (by omega)
    omega
  obtain ⟨K,hK⟩ : ∃ K, p = 2*K+2 := ⟨2^(m-1-1-1)-1, by omega⟩
  let v (t : ℕ) := a t / q
  let L (i : ℕ) := ∑ t ∈ Icc (p-1) (p-1+2*i), v t
  let R (i : ℕ) := ∑ t ∈ Icc (q-1-2*i) (q-1), v t
  have miss (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ K) : L i ≠ i+1 ∧ R i ≠ i+1 :=
    swap_forbidden_counts hm ha h eq hp hswap lo (by omega)
  refine expanding_counts L R (K:=K) (by omega) ?_ ?_ ?_ ?_
    (fun i l u => (miss i l u).1) (fun i l u => (miss i l u).2) ?_
  · have bits := swapped_run hm ha h eq hp hswap
    have hi (i : ℕ) (l : p-3 ≤ i) (u : i ≤ p+1) : v i = 1 :=
      (bits i l u).trans hone
    unfold L
    rw [sum_Icc_three' v (x:=p-1) (y:=p) (z:=p+1) rfl (by omega) (by omega) (by omega),
        hi _ (by omega) (by omega), hi _ (by omega) (by omega), hi _ (by omega) (by omega)]
  · have cap := bit (q-3) (by omega) (by omega)
    have ne := (miss 1 le_rfl (by omega)).2
    have total : R 1 = a (q-3)/q + a (q-2)/q + a (q-1)/q :=
      sum_Icc_three' v (s:=q-1-2*1) (e:=q-1) (x:=q-3) (y:=q-2) (z:=q-1)
        (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i _ _
    have add := sum_Icc_split v (s:=p-1) (m:=p-1+2*i) (e:=p-1+2*(i+1)) (by omega) (by omega)
    unfold L
    rw [add]
    exact Nat.le_add_right _ _
  · intro i _ hi
    let s := q-1-2*(i+1)
    have b₁ : v s ≤ 1 := bit s (by unfold s; omega) (by unfold s; omega)
    have b₂ : v (s+1) ≤ 1 := bit (s+1) (by unfold s; omega) (by unfold s; omega)
    have next : s+1+1 = q-1-2*i := by unfold s; omega
    change (∑ t ∈ Icc s (q-1), v t) ≤ R i + 2
    rw [sum_Icc_first v (by unfold s; omega), sum_Icc_first v (by unfold s; omega), next]
    change v s + (v (s+1) + R i) ≤ R i + 2
    omega
  · have endL : p-1+2*K = q-3 := by omega
    have endR : q-1-2*K = p+1 := by omega
    have hs := sum_Icc_last v (s:=p+1) (e:=q-2) (by omega)
    have ht := sum_Icc_last v (s:=p+1) (e:=q-3) (by omega)
    have hv : v (p-1) = 1 := hone
    have hu : v p ≤ 1 := bit p (by omega) (by omega)
    have last : v (q-1) = 1 := swap_last_high hm ha h eq hp hK hswap hone
    rw [show q-2+1 = q-1 by omega] at hs
    rw [show q-3+1 = q-2 by omega] at ht
    unfold L R
    rw [endL, endR, sum_Icc_first v (by omega), show p-1+1 = p by omega,
        sum_Icc_first v (by omega), hs, ht, hv, last]
    omega

end InteriorPairs

namespace InteriorPairs

/-- All four symmetries of a projected word come from symmetries of
the entire permutation. In particular reversal uses the partner column. -/
theorem lift_symmetry {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) {c : ℕ → ℕ}
    (hc : c = (fun t => a t % q) ∨ c = (fun t => q - a t % q) ∨
      c = (fun t => a (q-t) % q) ∨ c = (fun t => q - a (q-t) % q)) :
    ∃ f : ℕ → ℕ, (Set.BijOn f (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → f s ≡ f t [MOD 2^j]) ∧
      (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, f i) ∧
      ∀ t, 1 ≤ t → t < q → f t % q = c t := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have mirrorResidue (t : ℕ) (tl : 1 ≤ t) (tu : t < q) :
      a (2^m-1+1-t) % q = a (q-t) % q := by
    rw [show 2^m-1+1-t = q-t+q by omega]
    subst q
    exact (top_bit (by omega) ha (t:=2^(m-1)-t) (by omega) (by omega)).2.1
  have comp (t : ℕ) (tl : 1 ≤ t) (tu : t < 2^m) (nz : 1 ≤ a t % q) :
      (2^m-1+1-a t) % q = q - a t % q := by
    have b := bmem ha.1 tl (by omega)
    exact Nat.eq_sub_of_add_eq (residue_sum_compl hn b.1 (by omega) nz)
  have nz (t : ℕ) (tl : 1 ≤ t) (tu : t < q) : 1 ≤ a t % q := by
    subst q
    exact (top_bit (by omega) ha tl tu).1
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨a, ha, h, fun _ _ _ => rfl⟩
  · refine ⟨_, iso_compl ha, irb_compl ha h, ?_⟩
    intro t l u
    exact comp t l (by omega) (nz t l u)
  · exact ⟨_, iso_rev ha, irb_rev h, mirrorResidue⟩
  · refine ⟨_, iso_compl (iso_rev ha), irb_compl (iso_rev ha) (irb_rev h), ?_⟩
    intro t l u
    have mr := mirrorResidue t l u
    have base := nz (q-t) (by omega) (by omega)
    exact (comp (2^m-1+1-t) (by omega) (by omega) (mr.symm ▸ base)).trans
      (congrArg (q - ·) mr)

end InteriorPairs

namespace InteriorPairs

/-- The transposition and all its symmetries are ruled out by the two
possible values of the high bit at the displaced interior column. -/
theorem no_transposition {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p : ℕ} (eq : q = 2^(m-1)) (hp : q = 2*p) {c : ℕ → ℕ}
    (hc : c = (fun t => a t % q) ∨ c = (fun t => q - a t % q) ∨
      c = (fun t => a (q-t) % q) ∨ c = (fun t => q - a (q-t) % q))
    (hswap : ∀ t, 1 ≤ t → t < q →
      c t = if t = p-1 then q-1 else if t = q-1 then p-1 else t) : False := by
  have hq : 16 ≤ q := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  obtain ⟨f, hf, hB, proj⟩ := lift_symmetry hm ha h eq hc
  have swap (t : ℕ) (lo : 1 ≤ t) (hi : t < q) :=
    (proj t lo hi).trans (hswap t lo hi)
  have bound : f (p-1) / q ≤ 1 := by
    subst q
    exact (top_bit (by omega) hf (t:=p-1) (by omega) (by omega)).2.2.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with low | high
  · apply low_exception hm hf hB eq (z:=p-1) (by omega) (by omega)
    intro t l u off
    constructor
    · by_contra hn
      exact off ((swap t l (by omega)).trans (by rw [if_neg hn, if_neg (by omega)]))
    · intro i il iu
      exact (swapped_run hm hf hB eq hp swap i (by omega) (by omega)).trans low
  · exact transposition_high hm hf hB eq hp swap high

end InteriorPairs

namespace InteriorPairs

/-- A projected swap leaves two even test values fixed and moves an odd
test value up by a quarter. These three facts alone contradict a clean
upper half, because that half must then have slope one modulo three. -/
theorem no_swap_above {b : ℕ → ℕ} {r p w : ℕ} (hp : p = 2*r) (hr : 4 ≤ r)
    (hn : ¬ 3 ∣ r) (hw : 1 ≤ w) (hu : w < r) (hm : b p = p)
    (h : ∀ i, p ≤ i → i+2 ≤ 2*p-2 → 3 ∣ b i + b (i+1) + b (i+2))
    (h₂ : b (p+2) = 2 ∨ b (p+2) = 2+p)
    (h₄ : b (p+4) = 4 ∨ b (p+4) = 4+p)
    (hx : b (p+w) = w+r ∨ b (p+w) = w+r+p) : False := by
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  have first : b (p+1) % 3 = (p+1) % 3 := by
    have v := h p le_rfl (by omega)
    have f : 3 ∣ b (p+1) + b (p+2) + b (p+3) := h (p+1) (by omega) (by omega)
    have g : 3 ∣ b (p+2) + b (p+3) + b (p+4) := h (p+2) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at v f g
    omega
  have line (i : ℕ) (hi : i+1 ≤ p-2) :
      b (p+i) % 3 = (p+i) % 3 ∧ b (p+i+1) % 3 = (p+i+1) % 3 := by
    induction i with
    | zero =>
      rw [add_zero, hm]
      exact ⟨rfl, first⟩
    | succ i ih =>
      have f := ih (by omega)
      have g := h (p+i) (by omega) (by omega)
      rw [Nat.dvd_iff_mod_eq_zero] at g
      change b (p+i+1) % 3 = (p+i+1) % 3 ∧ b (p+i+2) % 3 = (p+i+2) % 3
      omega
  have v := (line w (by omega)).1
  omega

/-- The two possible images at one residue, in either order. -/
theorem pair_values {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p i : ℕ} (ep : p = 2^(m-1)) (lo : 1 ≤ i) (hi : i < p) :
    (b i = b i % p ∧ b (i+p) = b i % p+p) ∨
    (b i = b i % p+p ∧ b (i+p) = b i % p) := by
  have e := paired_image_sum hm hb ep lo hi
  rcases paired_choices hm hb ep lo hi with v|v <;> omega

/-- Complementing images does not change the support of the triple test. -/
theorem complement_triple {m : ℕ} {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)))
    {i : ℕ} (lo : 2 ≤ i) (hi : i+2 ≤ 2^m-2) :
    3 ∣ (2^m-b i) + (2^m-b (i+1)) + (2^m-b (i+2)) ↔
      3 ∣ b i + b (i+1) + b (i+2) := by
  have f := bmem hb (t:=i) (by omega) (by omega)
  have g := bmem hb (t:=i+1) (by omega) (by omega)
  have v := bmem hb (t:=i+2) (by omega) (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero]
  omega

/-- A swap in the projection also obstructs a lift after reflection. -/
theorem no_swap_projection {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p r : ℕ} (ep : p = 2^(m-1)) (er : r = 2^(m-1-1))
    (h : ∀ i, p ≤ i → i+2 ≤ 2*p-2 → 3 ∣ b i + b (i+1) + b (i+2))
    (v : ∃ w, 1 ≤ w ∧ w < r ∧ ((b 2 % p = 2 ∧ b 4 % p = 4 ∧ b w % p = w+r) ∨
       (b 2 % p + 2 = p ∧ b 4 % p + 4 = p ∧ b w % p + (w+r) = p))) : False := by
  have hp : p = 2*r := by rw [ep, er, pow_succ_pred (m:=m-1) (by omega)]
  have hN : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hr : 4 ≤ r := er ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1-1)
  have hn : ¬ 3 ∣ r := by
    rw [er]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  obtain ⟨w, wl, wu, v⟩ := v
  have mid : b p = p := by rw [ep]; exact a_half (by omega) hb
  have val (i : ℕ) (lo : 1 ≤ i) (hi : i < p) :
      b (p+i) = b i % p ∨ b (p+i) = b i % p+p := by
    rw [add_comm p i]
    have f := pair_values (by omega) hb ep lo hi
    omega
  have pos (t u : ℕ) (l : 1 ≤ t) (g : t < p) (e : b t % p = u) :
      b (p+t) = u ∨ b (p+t) = u+p := by
    rw [← e]
    exact val t l g
  have neg (t u : ℕ) (l : 1 ≤ t) (g : t < p) (e : b t % p + u = p) :
      2^m-b (p+t) = u ∨ 2^m-b (p+t) = u+p := by
    rcases val t l g with y|y <;> omega
  rcases v with v|v
  · exact no_swap_above hp hr hn wl wu mid h
      (pos 2 2 (by omega) (by omega) v.1) (pos 4 4 (by omega) (by omega) v.2.1)
      (pos w (w+r) wl (by omega) v.2.2)
  · have g (i : ℕ) (lo : p ≤ i) (hi : i+2 ≤ 2*p-2) :
        3 ∣ (2^m-b i) + (2^m-b (i+1)) + (2^m-b (i+2)) :=
      (complement_triple hb.1 (by omega : 2 ≤ i) (by omega)).mpr (h i lo hi)
    exact no_swap_above (b:=fun t => 2^m-b t) hp hr hn wl wu
      (by omega) g (neg 2 2 (by omega) (by omega) v.1) (neg 4 4 (by omega) (by omega) v.2.1)
      (neg w (w+r) wl (by omega) v.2.2)

/-- Read the three test values from any input or output orientation of
a swap between the end and the last position before the midpoint. -/
theorem swap_marker {d : ℕ → ℕ} {p r : ℕ} (hp : p = 2*r) (hr : 8 ≤ r)
    (h : ∃ c : ℕ → ℕ, (c = d ∨ c = (fun t => p-d t) ∨ c = (fun t => d (p-t)) ∨
      c = (fun t => p-d (p-t))) ∧ ∀ t, 1 ≤ t → t < p →
        c t = if t = r-1 then p-1 else if t = p-1 then r-1 else t) :
    ∃ w, 1 ≤ w ∧ w < r ∧ ((d 2 = 2 ∧ d 4 = 4 ∧ d w = w+r) ∨
       (d 2 + 2 = p ∧ d 4 + 4 = p ∧ d w + (w+r) = p)) := by
  obtain ⟨c, hc, v⟩ := h
  have e₂ : c 2 = 2 := by rw [v 2 (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  have e₄ : c 4 = 4 := by rw [v 4 (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  have e₁ : c (r-1) = p-1 := by rw [v (r-1) (by omega) (by omega), if_pos rfl]
  have f₂ : c (p-2) = p-2 := by
    rw [v (p-2) (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  have f₄ : c (p-4) = p-4 := by
    rw [v (p-4) (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  have f₁ : c (p-1) = r-1 := by
    rw [v (p-1) (by omega) (by omega), if_neg (by omega), if_pos rfl]
  rcases hc with rfl|rfl|rfl|rfl
  · exact ⟨r-1, by omega, by omega, Or.inl ⟨e₂, e₄, by omega⟩⟩
  · dsimp at e₁ e₂ e₄
    exact ⟨r-1, by omega, by omega, Or.inr (by omega)⟩
  · dsimp at f₁ f₂ f₄
    rw [show p-(p-1) = 1 by omega] at f₁
    rw [show p-(p-2) = 2 by omega] at f₂
    rw [show p-(p-4) = 4 by omega] at f₄
    exact ⟨1, le_rfl, by omega, Or.inr (by omega)⟩
  · dsimp at f₁ f₂ f₄
    rw [show p-(p-1) = 1 by omega] at f₁
    rw [show p-(p-2) = 2 by omega] at f₂
    rw [show p-(p-4) = 4 by omega] at f₄
    exact ⟨1, le_rfl, by omega, Or.inl (by omega)⟩

/-- At size eight, vanishing of the first interior triple leaves only
a straight projection or the three test values for an upper obstruction. -/
theorem small_three_marker {d : ℕ → ℕ}
    (hd : Set.BijOn d (Set.Icc 1 (2^3-1)) (Set.Icc 1 (2^3-1)) ∧
      ∀ j, 1 ≤ j → j < 3 → ∀ s t, 1 ≤ s → s ≤ 2^3-1 → 1 ≤ t → t ≤ 2^3-1 →
          s ≡ t [MOD 2^j] → d s ≡ d t [MOD 2^j])
    (h : 3 ∣ d 2 + d 3 + d 4) :
    (∀ t, 1 ≤ t → t < 8 → d t = t) ∨ (∀ t, 1 ≤ t → t < 8 → d t + t = 8) ∨
    (¬ 3 ∣ d 4 + d 5 + d 6) ∧ (∃ w, 1 ≤ w ∧ w < 4 ∧ ((d 2 = 2 ∧ d 4 = 4 ∧ d w = w+4) ∨
       (d 2 + 2 = 8 ∧ d 4 + 4 = 8 ∧ d w + (w+4) = 8))) := by
  have mid : d 4 = 4 := a_half (m:=3) (by decide) hd
  have odd (i : ℕ) (hi : i = 1 ∨ i = 3) : d i % 2 ≠ 0 := fun e =>
    (show i % 2^1 ≠ 0 by omega) (iso_zero (m:=3) (j:=1) (by decide) (by decide) hd
      (by omega) (by omega) e)
  have even : d 2 % 2 = 0 := iso_zero' (m:=3) (j:=1) (by decide) (by decide) hd
    (t:=2) (by decide) (by decide) (by decide)
  have pair (i : ℕ) (lo : 1 ≤ i) (hi : i < 4) :
      d i = d (i+4)+4 ∨ d (i+4) = d i+4 := paired_choices (m:=3) (by decide) hd rfl lo hi
  have bound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 7) : 1 ≤ d i ∧ d i ≤ 7 := bmem hd.1 lo hi
  have h2 := bound 2 (by decide) (by decide)
  have n24 : d 2 ≠ 4 := by
    intro e
    have f := binj hd.1 (s:=2) (t:=4) (by decide) (by decide) (by decide) (by decide)
      (e.trans mid.symm)
    omega
  have v2 : d 2 = 2 ∨ d 2 = 6 := by omega
  clear h2 n24 even
  have h3 := bound 3 (by decide) (by decide)
  have o3 := odd 3 (Or.inr rfl)
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have core : (d 2 = 2 ∧ d 3 = 3) ∨ (d 2 = 6 ∧ d 3 = 5) := by omega
  clear h3 o3 h v2
  have f (x y : ℕ) (hl : 1 ≤ y) (hu : y ≤ 7)
      (e : x = y+4 ∨ y = x+4) (t : x = 1 ∨ x = 2 ∨ x = 3) : y = x+4 := by omega
  have g (x y : ℕ) (hl : 1 ≤ y) (hu : y ≤ 7)
      (e : x = y+4 ∨ y = x+4) (t : x = 7 ∨ x = 6 ∨ x = 5) : y+4 = x := by omega
  have v1 (u : ℕ) (e : d 3 = u) (w : u = 3 ∨ u = 5) :
      (u = 3 ∧ (d 1 = 1 ∨ d 1 = 5)) ∨ (u = 5 ∧ (d 1 = 7 ∨ d 1 = 3)) := by
    have h1 := bound 1 (by decide) (by decide)
    have o1 := odd 1 (Or.inl rfl)
    have distinct : d 1 % 4 ≠ d 3 % 4 := fun eq =>
      (by decide : ¬ (1:ℕ) ≡ 3 [MOD 2^2]) ((iso_iff (m:=3) (j:=2)
        (by decide) (by decide) hd (s:=1) (t:=3)
        (by decide) (by decide) (by decide) (by decide)).mp eq)
    rw [e] at distinct
    rcases w with rfl|rfl <;> omega
  have h5 := bound 5 (by decide) (by decide)
  have h6 := bound 6 (by decide) (by decide)
  have h7 := bound 7 (by decide) (by decide)
  rcases core with ⟨e2,e3⟩|⟨e2,e3⟩
  · have d1 : d 1 = 1 ∨ d 1 = 5 := by
      have e := v1 3 e3 (Or.inl rfl)
      omega
    rcases d1 with e1|e1
    · have e5 : d 5 = 5 := by
        have f1 : d 1 = d 5+4 ∨ d 5 = d 1+4 := pair 1 (by decide) (by decide)
        omega
      have e6 := f (d 2) (d 6) h6.1 h6.2 (pair 2 (by decide) (by decide)) (by omega)
      have e7 := f (d 3) (d 7) h7.1 h7.2 (pair 3 (by decide) (by decide)) (by omega)
      left
      intro t l u
      interval_cases t <;> omega
    · have p5 : d 1 = d 5+4 ∨ d 5 = d 1+4 := pair 1 (by decide) (by decide)
      have p6 : d 2 = d 6+4 ∨ d 6 = d 2+4 := pair 2 (by decide) (by decide)
      have bad : ¬ 3 ∣ d 4 + d 5 + d 6 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      exact Or.inr (Or.inr ⟨bad, 1, le_rfl, by decide, Or.inl ⟨e2, mid, e1⟩⟩)
  · have d1 : d 1 = 7 ∨ d 1 = 3 := by
      have e := v1 5 e3 (Or.inr rfl)
      omega
    rcases d1 with e1|e1
    · have f5 := g (d 1) (d 5) h5.1 h5.2 (pair 1 (by decide) (by decide)) (by omega)
      have f6 := g (d 2) (d 6) h6.1 h6.2 (pair 2 (by decide) (by decide)) (by omega)
      have f7 := g (d 3) (d 7) h7.1 h7.2 (pair 3 (by decide) (by decide)) (by omega)
      have e5 : d 5 = 3 := by omega
      have e6 : d 6 = 2 := by omega
      have e7 : d 7 = 1 := by omega
      right
      left
      intro t l u
      interval_cases t <;> omega
    · have p5 : d 1 = d 5+4 ∨ d 5 = d 1+4 := pair 1 (by decide) (by decide)
      have p6 : d 2 = d 6+4 ∨ d 6 = d 2+4 := pair 2 (by decide) (by decide)
      have bad : ¬ 3 ∣ d 4 + d 5 + d 6 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      exact Or.inr (Or.inr ⟨bad, 1, le_rfl, by decide, Or.inr (by omega)⟩)

/-- At size sixteen the clean flank starting at 5 extends one position
farther by the quarter-point identity. -/
theorem three_edge_sixteen {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^4-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=2 ∨ i=2+1 ∨ i=2+2)) : False := by
  have mid : b 8 = 8 := a_half (m:=4) (by decide) hb
  have half : b 4 % 8 = 4 := a_half (m:=3) (by decide) (isIso_bar (m:=4) (by decide) hb)
  have pair : b 4 + b 12 = 2*(b 4 % 8)+8 := paired_image_sum (m:=4) (by decide) hb
    (p:=8) (t:=4) rfl (by decide) (by decide)
  rw [half] at pair
  have clean (i : ℕ) (lo : 5 ≤ i) (hi : i ≤ 12) : 3 ∣ b i + b (i+1) + b (i+2) := by
    by_contra bad
    have f := (h i (by omega) (by omega)).mp bad
    omega
  have periodic (i : ℕ) (lo : 5 ≤ i) (hi : i ≤ 11) : b i % 3 = b (i+3) % 3 := by
    have f := clean i lo (by omega)
    have g : 3 ∣ b (i+1) + b (i+2) + b (i+3) := clean (i+1) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at f g
    omega
  have v5 : b 5 % 3 = b 8 % 3 := periodic 5 (by decide) (by decide)
  have v6 : b 6 % 3 = b 12 % 3 :=
    (periodic 6 (by decide) (by decide)).trans (periodic 9 (by decide) (by decide))
  have bad : ¬ 3 ∣ b 4 + b 5 + b 6 := (h 4 (by decide) (by decide)).mpr (Or.inr (Or.inr rfl))
  rw [Nat.dvd_iff_mod_eq_zero] at bad
  omega

/-- On a straight projection, a clean upper triple uses the same
orientation at all three positions. -/
theorem clean_projected_line {p i x y z : ℕ} (hn : ¬ 3 ∣ p)
    (xv : x = i ∨ x = i+p) (yv : y = i+1 ∨ y = i+1+p)
    (zv : z = i+2 ∨ z = i+2+p) (h : 3 ∣ x+y+z) :
    y = x+1 ∧ z = y+1 := by
  rw [Nat.dvd_iff_mod_eq_zero] at hn h
  rcases xv with x|x <;> rcases yv with y|y <;> rcases zv with z|z <;> omega

/-- Lifts of the identity. Since the right flank is clean, all the
paired values have a common orientation except possibly the final pair.
The exceptional triples determine the choice at that pair as well. -/
theorem straight_three_lift {b : ℕ → ℕ} {p s : ℕ} (hp : 8 ≤ p) (hn : ¬ 3 ∣ p)
    (sl : 2 ≤ s) (su : s+2 ≤ p) (mid : b p = p)
    (pair : ∀ i, 1 ≤ i → i < p →
      (b i = i ∧ b (i+p) = i+p) ∨ (b i = i+p ∧ b (i+p) = i))
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2*p-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2)) :
    ∀ t, 1 ≤ t → t < 2*p →
      b t = if t = p-1 then 2*p-1 else if t = 2*p-1 then p-1 else t := by
  have upper (i : ℕ) (lo : 1 ≤ i) (hi : i+2 ≤ p-2) :
      b (i+1) = b i+1 ∧ b (i+2) = b (i+1)+1 := by
    have v : 3 ∣ b (i+p) + b (i+1+p) + b (i+2+p) := by
      rw [show i+1+p = i+p+1 by omega, show i+2+p = i+p+2 by omega]
      by_contra bad
      have f := (h (i+p) (by omega) (by omega)).mp bad
      omega
    have x := pair i lo (by omega)
    have y := pair (i+1) (by omega) (by omega)
    have z := pair (i+2) (by omega) (by omega)
    have t := clean_projected_line hn (i:=i) (by omega) (by omega) (by omega) v
    omega
  have step (i : ℕ) (lo : 1 ≤ i) (hi : i+1 ≤ p-2) : b (i+1) = b i+1 := by
    by_cases u : i+2 ≤ p-2
    · exact (upper i lo u).1
    · have e := (upper (i-1) (by omega) (by omega)).2
      rw [show i-1+2 = i+1 by omega, Nat.sub_add_cancel lo] at e
      exact e
  have line (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ p-2) : b t+1 = b 1+t := by
    induction t, lo using Nat.le_induction with
    | base => rfl
    | succ t l ih =>
      have e := step t l hi
      have f := ih (by omega)
      change b (t+1)+1 = b 1+(t+1)
      omega
  have near : p-3 ≤ s := by
    by_contra bad
    have x := step s (by omega) (by omega)
    have y : b (s+2) = b (s+1)+1 := step (s+1) (by omega) (by omega)
    have v := (h s sl (by omega)).mpr (Or.inl rfl)
    exact v ⟨b s+1, by omega⟩
  have special : ¬ 3 ∣ b (p-1) + b p + b (p+1) := by
    have v := (h (p-1) (by omega) (by omega)).mpr (by omega)
    rw [show p-1+1 = p by omega, show p-1+2 = p+1 by omega] at v
    exact v
  have v1 := pair 1 le_rfl (by omega)
  rw [add_comm 1 p] at v1
  have start : s = p-3 := by
    by_contra bad
    have z : 3 ∣ b (p-3) + b (p-2) + b (p-1) := by
      rw [show p-2 = p-3+1 by omega, show p-1 = p-3+2 by omega]
      by_contra f
      have u := (h (p-3) (by omega) (by omega)).mp f
      omega
    have x := line (p-3) (by omega) (by omega)
    have y := line (p-2) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at special z
    omega
  have first : b 1 = 1 := by
    have z : 3 ∣ b p + b (p+1) + b (p+2) := by
      by_contra f
      have u := (h p (by omega) (by omega)).mp f
      omega
    have x := line 2 (by omega) (by omega)
    have v2 := pair 2 (by omega) (by omega)
    rw [add_comm 2 p] at v2
    rw [Nat.dvd_iff_mod_eq_zero] at z hn
    omega
  have last : b (p-1) = 2*p-1 ∧ b (2*p-1) = p-1 := by
    have v := pair (p-1) (by omega) (by omega)
    rw [show p-1+p = 2*p-1 by omega] at v
    rw [Nat.dvd_iff_mod_eq_zero] at special
    omega
  intro t lo hi
  by_cases e : t = p-1
  · rw [if_pos e, e]
    exact last.1
  rw [if_neg e]
  by_cases f : t = 2*p-1
  · rw [if_pos f, f]
    exact last.2
  rw [if_neg f]
  rcases lt_trichotomy t p with l|u|g
  · have x := line t lo (by omega)
    omega
  · exact u ▸ mid
  · obtain ⟨i, il, iu, rfl⟩ : ∃ i, 1 ≤ i ∧ i ≤ p-2 ∧ t = i+p := ⟨t-p, by omega, by omega, by omega⟩
    have x := line i il iu
    have y := pair i il (by omega)
    omega

/-- Normalize a straight projection by complementing the full images
when necessary, then apply the classification of its paired lifts. -/
theorem flat_three_lift {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+2 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2))
    (straight : (∀ t, 1 ≤ t → t < p → b t % p = t) ∨
      (∀ t, 1 ≤ t → t < p → b t % p + t = p)) :
    ∃ c : ℕ → ℕ, (c = b ∨ c = (fun t => 2^m-b t)) ∧
      ∀ t, 1 ≤ t → t < 2^m → c t = if t = p-1 then 2^m-1 else if t = 2^m-1 then p-1 else t := by
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have hn : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have hn' : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have mid : b p = p := by rw [ep]; exact a_half (by omega) hb
  rcases straight with st|st
  · refine ⟨b, Or.inl rfl, ?_⟩
    rw [hn'] at h ⊢
    refine straight_three_lift hp hn sl su mid ?_ h
    intro i l u
    have e := pair_values (by omega) hb ep l u
    rw [st i l u] at e
    exact e
  · refine ⟨fun t => 2^m-b t, Or.inr rfl, ?_⟩
    have g (i : ℕ) (l : 2 ≤ i) (u : i+2 ≤ 2*p-2) :
        ((¬ 3 ∣ (2^m-b i) + (2^m-b (i+1)) + (2^m-b (i+2))) ↔
          i=s ∨ i=s+1 ∨ i=s+2) :=
      (not_congr (complement_triple hb.1 l (by omega))).trans (h i l (by omega))
    rw [hn'] at g ⊢
    refine straight_three_lift (b:=fun t => 2*p-b t) hp hn sl su (by omega) ?_ g
    intro i l u
    have e := pair_values (by omega) hb ep l u
    have f := st i l u
    omega

/-- Exactly three consecutive exceptional starts determine the projection
up to input and output reflection. To prove this, orient the run to the
left. Projecting either leaves a straight word, gives the forbidden pair,
or leaves three exceptional starts at a smaller size. The last possibility
is ruled out by the right-flank test on the smaller swap. -/
theorem exact_three_classification {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {s : ℕ} (sl : 2 ≤ s) (su : s+4 ≤ 2^m-2)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2))
    {q p : ℕ} (eq : q = 2^m) (ep : p = 2^(m-1)) :
    ∃ c : ℕ → ℕ, (c = b ∨ c = (fun t => q-b t) ∨ c = (fun t => b (q-t)) ∨
      c = (fun t => q-b (q-t))) ∧ ∀ t, 1 ≤ t → t < q →
        c t = if t = p-1 then q-1 else if t = q-1 then p-1 else t := by
  subst q
  subst p
  induction m using Nat.strong_induction_on generalizing b s with
  | h m ih =>
    let p := 2^(m-1)
    let r := 2^(m-1-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : p = 2*r := pow_succ_pred (m:=m-1) (by omega)
    have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1-1)
    have half (a : ℕ → ℕ)
        (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
          ∀ j, 1 ≤ j → j < m → ∀ i t, 1 ≤ i → i ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
              i ≡ t [MOD 2^j] → a i ≡ a t [MOD 2^j])
        (w : ℕ) (wl : 2 ≤ w) (wu : w+2 ≤ p)
        (hw : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
          ((¬ 3 ∣ a i + a (i+1) + a (i+2)) ↔ i=w ∨ i=w+1 ∨ i=w+2)) :
        ∃ c : ℕ → ℕ, (c = a ∨ c = (fun t => 2^m-a t)) ∧ ∀ t, 1 ≤ t → t < 2^m →
          c t = if t = p-1 then 2^m-1 else if t = 2^m-1 then p-1 else t := by
      let d (t : ℕ) := a t % p
      have hd := isIso_bar (by omega : 2 ≤ m) ha
      have lower (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ p-2) :
          (¬ 3 ∣ d i + d (i+1) + d (i+2)) ↔ i=w ∨ i=w+1 ∨ i=w+2 := by
        have up : 3 ∣ a (i+p) + a (i+p+1) + a (i+p+2) := by
          by_contra bad
          have v := (hw (i+p) (by omega) (by omega)).mp bad
          omega
        have sum (j : ℕ) (l : i ≤ j) (u : j ≤ i+2) :
            a j + a (j+p) = 2*(a j % p)+p :=
          paired_image_sum (by omega) ha rfl (by omega) (by omega)
        exact (not_congr (projected_triple sum up)).trans (hw i il (by omega))
      have shape :
          (∀ t, 1 ≤ t → t < p → d t = t) ∨ (∀ t, 1 ≤ t → t < p → d t + t = p) ∨
          (w+2 < p ∧ ∃ x, 1 ≤ x ∧ x < r ∧
            ((d 2 = 2 ∧ d 4 = 4 ∧ d x = x+r) ∨
             (d 2 + 2 = p ∧ d 4 + 4 = p ∧ d x + (x+r) = p))) := by
        rcases hm.eq_or_lt with eq|gt
        · subst m
          by_cases edge : w = 2
          · subst w
            exact (three_edge_sixteen ha hw).elim
          have p8 : p = 8 := rfl
          have h₂ : 3 ∣ d 2 + d 3 + d 4 := by
            by_contra bad
            have t := (lower 2 le_rfl (by omega)).mp bad
            omega
          rcases small_three_marker (d:=d) hd h₂ with id|flip|⟨bad,mark⟩
          · exact Or.inl id
          · exact Or.inr (Or.inl flip)
          · have t := (lower 4 (by decide) (by omega)).mp bad
            exact Or.inr (Or.inr ⟨by omega, mark⟩)
        · have hm' : 4 ≤ m-1 := by omega
          have hr' : 8 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1-1)
          by_cases full : w+4 ≤ p-2
          · have pred := ih (m-1) (by omega) hm' (b:=d) hd (s:=w) wl full lower
            exact Or.inr (Or.inr ⟨by omega, swap_marker hp hr' pred⟩)
          by_cases two : w+3 ≤ p-2
          · exfalso
            refine exact_two_impossible hm' (b:=d) hd wl two ?_
            intro i il iu
            change i+2 ≤ p-2 at iu
            rw [lower i il iu]
            omega
          have good (i : ℕ) (l : 3 ≤ i) (u : i+2 ≤ p-3) : 3 ∣ d i + d (i+1) + d (i+2) := by
            by_contra bad
            have v := (lower i (by omega) (by omega)).mp bad
            omega
          rcases flat_rigidity hm' (b:=d) hd good with id|flip
          · exact Or.inl id
          · exact Or.inr (Or.inl flip)
      apply flat_three_lift hm ha rfl wl wu hw
      rcases shape with id|flip|⟨early,mark⟩
      · exact Or.inl id
      · exact Or.inr flip
      · exfalso
        refine no_swap_projection hm ha (p:=p) (r:=r) rfl rfl ?_ mark
        intro i il iu
        by_contra bad
        have v := (hw i (by omega) (by omega)).mp bad
        omega
    by_cases le : s+2 ≤ p
    · obtain ⟨c, v, g⟩ := half b hb s sl le h
      exact ⟨c, v.elim Or.inl (fun e => Or.inr (Or.inl e)), g⟩
    · have hrb : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
          ((¬ 3 ∣ b (2^m-1+1-i) + b (2^m-1+1-(i+1)) + b (2^m-1+1-(i+2))) ↔
             i=2^m-s-4 ∨ i=2^m-s-4+1 ∨ i=2^m-s-4+2) := by
        intro i il iu
        have v := h (2^m-(i+2)) (by omega) (by omega)
        rw [show 2^m-(i+2)+1 = 2^m-(i+1) by omega, show 2^m-(i+2)+2 = 2^m-i by omega] at v
        rw [show 2^m-1+1 = 2^m by omega]
        rw [Nat.dvd_iff_mod_eq_zero] at v ⊢
        omega
      obtain ⟨c, v, g⟩ := half _ (iso_rev hb) (2^m-s-4) (by omega) (by omega) hrb
      rw [show 2^m-1+1 = 2^m by omega] at v
      exact ⟨c, Or.inr (Or.inr v), g⟩

end InteriorPairs

namespace InteriorDensity

/-- Double counting the triangular weights produced by sliding a
window of length c by d−1 steps, or one of length d by c−1 steps. -/
theorem rectangle_sum (e : ℕ → ℕ) (c d : ℕ) :
    (∑ i ∈ range d, ∑ j ∈ range c, e (6+i+j)) =
      ∑ j ∈ range c, ∑ i ∈ range d, e (6+j+i) := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => congrArg e (by omega)

/-- All lengths up to p−3 have the same density between their smallest
and largest window averages. Both extreme windows are in the clean strip. -/
theorem common_density {p q : ℕ} (hp : q = 2*p) (hq : 16 ≤ q) (e : ℕ → ℕ)
    (h : ∀ i, 6 ≤ i → i+2 ≤ q-2 → e i + e (i+1) + e (i+2) = 1 ∨
      e i + e (i+1) + e (i+2) = 2) :
    ∃ α : ℚ, 1/3 ≤ α ∧ α ≤ 2/3 ∧ ∀ d : ℕ, 3 ≤ d → d ≤ p-3 →
      ∃ s t : ℕ, 6 ≤ s ∧ s+d ≤ q-1 ∧ 6 ≤ t ∧ t+d ≤ q-1 ∧
        (↑(∑ i ∈ range d, e (s+i)) : ℚ) ≤ d*α ∧ d*α ≤ ↑(∑ i ∈ range d, e (t+i)) := by
  let W (d s : ℕ) := ∑ i ∈ range d, e (s+i)
  let I (d : ℕ) := Icc 6 (q-1-d)
  let J := Icc 3 (p-3)
  have h3 : 3 ∈ J := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have ne (d : ℕ) (hd : d ∈ J) : (I d).Nonempty := by
    have := mem_Icc.mp hd
    exact ⟨6, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have mins : ∀ d ∈ J, ∃ s ∈ I d, ∀ s' ∈ I d, W d s ≤ W d s' :=
    fun d hd => exists_min_image (I d) (W d) (ne d hd)
  choose! L hL minL using mins
  let A (d : ℕ) := (W d (L d) : ℚ) / d
  obtain ⟨c, hc, best⟩ := exists_max_image J A ⟨3,h3⟩
  have cl := mem_Icc.mp hc
  have cp : 0 < (c:ℚ) := by exact_mod_cast (show 0 < c by omega)
  have bracket (d : ℕ) (dl : 3 ≤ d) (du : d ≤ p-3) :
      ∃ s t : ℕ, 6 ≤ s ∧ s+d ≤ q-1 ∧ 6 ≤ t ∧ t+d ≤ q-1 ∧
        (W d s : ℚ) ≤ d*A c ∧ d*A c ≤ (W d t : ℚ) := by
    have hd : d ∈ J := mem_Icc.mpr ⟨dl, du⟩
    have dp : 0 < (d:ℚ) := by exact_mod_cast (show 0 < d by omega)
    have ls := mem_Icc.mp (hL d hd)
    obtain ⟨t, ht, mt⟩ := exists_max_image (I d) (W d) (ne d hd)
    have lt' := mem_Icc.mp ht
    refine ⟨L d, t, ls.1, by omega, lt'.1, by omega, ?_, ?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ dp).mp (best d hd)
    have cmp : d * W c (L c) ≤ c * W d t := by
      calc
        _ = ∑ _i ∈ range d, W c (L c) := by simp
        _ ≤ ∑ i ∈ range d, ∑ j ∈ range c, e (6+i+j) := by
          refine sum_le_sum fun i hi => minL c hc (6+i) ?_
          have := mem_range.mp hi
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        _ = ∑ j ∈ range c, ∑ i ∈ range d, e (6+j+i) := rectangle_sum e c d
        _ ≤ ∑ _j ∈ range c, W d t := by
          refine sum_le_sum fun j hj => mt (6+j) ?_
          have := mem_range.mp hj
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        _ = c * W d t := by simp
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ cp, mul_comm (W d t : ℚ)]
    exact_mod_cast cmp
  obtain ⟨s, t, sl, su, tl, tu, lo, hi⟩ := bracket 3 le_rfl (by omega)
  have eq (i : ℕ) : W 3 i = e i + e (i+1) + e (i+2) := by
    simp [W, sum_range_succ]
  have hs := h s sl (by omega)
  have ht := h t tl (by omega)
  have left : (1:ℚ) ≤ W 3 s := by exact_mod_cast (show 1 ≤ W 3 s by rw [eq]; omega)
  have right : (W 3 t:ℚ) ≤ 2 := by exact_mod_cast (show W 3 t ≤ 2 by rw [eq]; omega)
  norm_num only [Nat.cast_ofNat] at lo hi
  exact ⟨A c, by linarith only [left,lo], by linarith only [right,hi], bracket⟩

end InteriorDensity

namespace InteriorDensity

/-- Of the two consecutive odd integers surrounding qα at least one
avoids both exceptional values. The chosen integer is a unit modulo q. -/
theorem choose_odd {p q : ℕ} (hq : 16 ≤ q) (α : ℚ) (hl : 1/3 ≤ α) (hu : α ≤ 2/3) :
    ∃ L : ℕ, Odd L ∧ 3 < L ∧ L+3 < q ∧ L+3 ≠ p ∧ L ≠ p+3 ∧
      q*α-2 ≤ L ∧ (L:ℚ) ≤ q*α+2 := by
  have q16 : (16:ℚ) ≤ q := by exact_mod_cast hq
  have l := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q)
  have u := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q)
  let w := (q*α - 1) / 2
  let k := ⌊w⌋₊
  have fl : (k:ℚ) ≤ w := Nat.floor_le (by unfold w; linarith only [q16,l])
  have fu : w < (k:ℚ) + 1 := Nat.lt_floor_add_one w
  unfold w at fl fu
  obtain ⟨L, pair, first, second⟩ :
      ∃ L : ℕ, (L = 2*k+1 ∨ L = 2*k+3) ∧ L+3 ≠ p ∧ L ≠ p+3 := by
    by_cases ok : 2*k+1+3 ≠ p ∧ 2*k+1 ≠ p+3
    · exact ⟨2*k+1, Or.inl rfl, ok⟩
    exact ⟨2*k+3, Or.inr rfl, by omega, by omega⟩
  have low : q*α-2 ≤ L := by
    rcases pair with h | h <;> rw [h] <;> push_cast <;> linarith only [fu]
  have high : (L:ℚ) ≤ q*α+2 := by
    rcases pair with h | h <;> rw [h] <;> push_cast <;> linarith only [fl]
  have lo : (3:ℚ) < L := by linarith only [low,l,q16]
  have hi : (L:ℚ)+3 < q := by linarith only [high,u,q16]
  exact ⟨L, Nat.odd_iff.mpr (by omega), by exact_mod_cast lo, by exact_mod_cast hi,
    first, second, low, high⟩

/-- Solve L*r = 3 mod q using the reduced representative of the inverse. -/
theorem inverse_three {L q n : ℕ} (eq : q = 2^n) (hq : 16 ≤ q) (hL : Odd L) :
    ∃ r k : ℕ, r < q ∧ r*L = q*k+3 := by
  have : NeZero q := ⟨by omega⟩
  have cop : Nat.Coprime L q := by
    rw [eq]
    exact (Nat.coprime_two_left.mpr hL).symm.pow_right n
  let x := ZMod.unitOfCoprime L cop
  let z : ZMod q := 3 * ↑(x⁻¹)
  have mod3 : z.val * L ≡ 3 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    change 3 * ↑(x⁻¹) * (x : ZMod q) = 3
    rw [mul_assoc, Units.inv_mul, mul_one]
  have rem : z.val * L % q = 3 := by
    change z.val * L % q = 3 % q at mod3
    exact mod3.trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨z.val, z.val * L / q, ZMod.val_lt z, ?_⟩
  have h := Nat.div_add_mod (z.val * L) q
  rw [rem] at h
  exact h.symm

end InteriorDensity

namespace InteriorDensity

/-- Reducing a signed inverse to the shorter distance gives an odd
length. The excluded choices of L rule out lengths one and p−1. -/
theorem short_inverse {q p n L : ℕ} (eq : q = 2^n) (hp : q = 2*p) (he : p%2 = 0)
    (hq : 16 ≤ q) (oddL : Odd L) (lo : 3 < L) (hi : L+3 < q)
    (first : L+3 ≠ p) (second : L ≠ p+3) :
    ∃ d S : ℕ, 3 ≤ d ∧ d ≤ p-3 ∧ Odd d ∧ (d*L = q*S+3 ∨ d*L+3 = q*S) := by
  obtain ⟨r,k,rl,hk⟩ := inverse_three eq hq oddL
  obtain ⟨d,S,du,hs⟩ : ∃ d S : ℕ, d ≤ p ∧ (d*L = q*S+3 ∨ d*L+3 = q*S) := by
    by_cases small : r ≤ p
    · exact ⟨r, k, small, Or.inl hk⟩
    refine ⟨q-r, L-k, by omega, Or.inr ?_⟩
    rw [Nat.sub_mul, Nat.mul_sub]
    have := Nat.mul_le_mul_right L rl.le
    omega
  have odd : Odd d := by
    have even : q*S % 2 = 0 := by rw [Nat.mul_mod, show q%2 = 0 by omega]; simp
    have r3 : d*L % 2 = 1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp oddL, Nat.mul_one, Nat.mod_mod] at r3
    exact Nat.odd_iff.mpr r3
  have small_cancel {a b i j : ℕ} (al : a < q) (bl : b < q)
      (e : a+q*i = b+q*j) : a = b := by
    have v := congrArg (fun x => x%q) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt al, Nat.mod_eq_of_lt bl] at v
    exact v
  have one : d ≠ 1 := by
    intro a
    subst d
    rw [one_mul] at hs
    rcases hs with h | h
    · have := small_cancel (a:=L) (b:=3) (i:=0) (j:=S) (by omega) (by omega)
        (by rw [Nat.mul_zero]; omega)
      omega
    · have := small_cancel (a:=L+3) (b:=0) (i:=0) (j:=S) hi (by omega)
        (by rw [Nat.mul_zero]; omega)
      omega
  have far : d+1 ≠ p := by
    intro hdp
    obtain ⟨w, hw⟩ := oddL
    have left : d*L + L = p + q*w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, hdp, hw, hp]
      ring
    rcases hs with h | h
    · exact first (small_cancel (i:=S) (j:=w) hi (by omega) (by omega))
    · exact second (small_cancel (i:=S) (j:=w) (by omega) (by omega) (by omega))
  have := Nat.odd_iff.mp odd
  exact ⟨d,S,by omega,by omega,odd,hs⟩

/-- A count within one of the common density and satisfying one of
the two forbidden congruences. The error is at most (2d+3)/q. -/
theorem close_count {q p n : ℕ} (eq : q = 2^n) (hp : q = 2*p) (he : p%2 = 0)
    (hq : 16 ≤ q) (α : ℚ) (hl : 1/3 ≤ α) (hu : α ≤ 2/3) :
    ∃ d S : ℕ, 3 ≤ d ∧ d ≤ p-3 ∧ Odd d ∧ |(S:ℚ)-d*α| < 1 ∧
      (d ∣ q*S+3 ∨ q*S ≡ 3 [MOD d]) := by
  obtain ⟨L,oddL,lo,hi,f,g,lb,ub⟩ := choose_odd (p:=p) hq α hl hu
  obtain ⟨d,S,dl,du,odd,hs⟩ := short_inverse eq hp he hq oddL lo hi f g
  refine ⟨d,S,dl,du,odd,?_,?_⟩
  · have q0 : 0 ≤ (q:ℚ) := Nat.cast_nonneg q
    have near : 2*(d:ℚ)+3 < q := by exact_mod_cast (show 2*d+3 < q by omega)
    have l := mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg d)
    have u := mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg d)
    have E : (d:ℚ)*L = q*(S:ℚ)+3 ∨ (d:ℚ)*L+3 = q*(S:ℚ) := by exact_mod_cast hs
    apply abs_lt.mpr
    constructor <;> apply lt_of_mul_lt_mul_left _ q0 <;>
      rcases E with e | e <;> linarith only [e,l,u,near]
  · rcases hs with e | e
    · exact Or.inl ⟨L,e.symm⟩
    · right
      change q*S % d = 3%d
      rw [← e, Nat.add_comm, Nat.add_mul_mod_self_left]

end InteriorDensity

namespace InteriorDensity

/-- A window count changes by at most one per shift. It attains every
integer at distance less than one from a bracketed real number. -/
theorem sliding_count {q d S s t : ℕ} (e : ℕ → ℕ)
    (bit : ∀ i, 6 ≤ i → i ≤ q-2 → e i ≤ 1)
    (sl : 6 ≤ s) (su : s+d ≤ q-1) (tl : 6 ≤ t) (tu : t+d ≤ q-1)
    (x : ℚ) (near : |(S:ℚ)-x| < 1)
    (lo : (↑(∑ j ∈ range d, e (s+j)) : ℚ) ≤ x)
    (hi : x ≤ ↑(∑ j ∈ range d, e (t+j))) :
    ∃ i : ℕ, 6 ≤ i ∧ i+d ≤ q-1 ∧ (∑ j ∈ range d, e (i+j)) = S := by
  let W (i : ℕ) := ∑ j ∈ range d, e (i+j)
  have step (i : ℕ) : W (i+1) + e i = W i + e (i+d) := by
    have f := sum_range_succ' (fun j => e (i+j)) d
    rw [sum_range_succ] at f
    simpa only [W,Nat.add_zero,← Nat.add_assoc,add_right_comm i] using f.symm
  have interval := abs_lt.mp near
  have a : W s ≤ S := by
    have less : (W s:ℚ) < S+1 := by change (W s:ℚ) ≤ x at lo; linarith
    have nat : W s < S+1 := by exact_mod_cast less
    omega
  have b : S ≤ W t := by
    have less : (S:ℚ) < W t+1 := by change x ≤ (W t:ℚ) at hi; linarith
    have nat : S < W t+1 := by exact_mod_cast less
    omega
  by_contra! hn
  have miss (i : ℕ) (il : 6 ≤ i) (iu : i+d ≤ q-1) : W i ≠ S := hn i il iu
  have side (i : ℕ) (il : 6 ≤ i) (iu : i+d ≤ q-1) : W i < S ↔ W 6 < S := by
    induction i, il using Nat.le_induction with
    | base => rfl
    | succ i il ih =>
      have a0 := bit i il (by omega)
      have a1 := bit (i+d) (by omega) (by omega)
      have b0 := miss i il (by omega)
      have b1 := miss (i+1) (by omega) iu
      have c := step i
      exact (show W (i+1) < S ↔ W i < S by omega).trans (ih (by omega))
  have z := (side t tl tu).mpr ((side s sl su).mp
    (lt_of_le_of_ne a (miss s sl su)))
  exact Nat.not_lt_of_le b z

/-- No binary word on this strip can avoid both signed residues at
every odd window length in the indicated range. -/
theorem forbidden_density {q p n : ℕ} (eq : q = 2^n) (hp : q = 2*p) (he : p%2 = 0)
    (hq : 16 ≤ q) (e : ℕ → ℕ) (bit : ∀ i, 6 ≤ i → i ≤ q-2 → e i ≤ 1)
    (h : ∀ s d : ℕ, 6 ≤ s → s+d ≤ q-1 → 3 ≤ d → Odd d →
      let S := ∑ j ∈ range d, e (s+j)
      ¬ (d ∣ q*S+3 ∨ q*S ≡ 3 [MOD d])) : False := by
  have triple (i : ℕ) (l : 6 ≤ i) (u : i+2 ≤ q-2) :
      e i + e (i+1) + e (i+2) = 1 ∨ e i + e (i+1) + e (i+2) = 2 := by
    have guard := h i 3 l (by omega) le_rfl (by decide)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero] at guard
    have x := bit i l (by omega)
    have y := bit (i+1) (by omega) (by omega)
    have z := bit (i+2) (by omega) u
    by_contra bad
    apply guard
    left
    rcases show e i + e (i+1) + e (i+2) = 0 ∨ e i + e (i+1) + e (i+2) = 3 by omega with v|v
    · rw [v, Nat.mul_zero, Nat.zero_add]
    · rw [v]
      exact dvd_add (dvd_mul_left 3 q) (dvd_refl 3)
  obtain ⟨α, hl, hu, bracket⟩ := common_density hp hq e triple
  obtain ⟨d, S, dl, du, odd, near, hit⟩ := close_count eq hp he hq α hl hu
  obtain ⟨s,t,sl,su,tl,tu,lo,hi⟩ := bracket d dl du
  obtain ⟨i, il, iu, hw⟩ := sliding_count e bit sl su tl tu (d*α) near lo hi
  apply h i d il iu dl odd
  rw [hw]
  exact hit

end InteriorDensity

namespace InteriorDensity

/-- The two sums in a paired block exclude the two signed residues
of a correction C whenever the corrected base sum is divisible by d. -/
theorem exclude_signed {d B X C Y q : ℕ} (base : d ∣ B+C)
    (corr : d ∣ C+3 ∨ C ≡ 3 [MOD d]) (pair : Y+X = B+q*d)
    (first : ¬ d ∣ B+X) (second : ¬ d ∣ Y) :
    ¬ (d ∣ X+3 ∨ X ≡ 3 [MOD d]) := by
  have zero := Nat.modEq_zero_iff_dvd.mpr base
  have left (same : X ≡ C [MOD d]) : False :=
    first (Nat.modEq_zero_iff_dvd.mp ((same.add_left B).trans zero))
  have right (opp : d ∣ X+C) : False := by
    have BX : B ≡ X [MOD d] := Nat.ModEq.add_right_cancel' C
      (zero.trans (Nat.modEq_zero_iff_dvd.mpr opp).symm)
    have rem : B+q*d ≡ X+0 [MOD d] :=
      BX.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d q))
    rw [← pair, add_zero, add_comm Y] at rem
    have v : X+Y ≡ X+0 [MOD d] := by rw [add_zero]; exact rem
    exact second (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' X v))
  rintro (a | a)
  · rcases corr with b | b
    · exact left (Nat.ModEq.add_right_cancel' 3
        ((Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm))
    · exact right (Nat.modEq_zero_iff_dvd.mp
        ((b.add_left X).trans (Nat.modEq_zero_iff_dvd.mpr a)))
  · rcases corr with b | b
    · apply right
      rw [add_comm]
      exact Nat.modEq_zero_iff_dvd.mp ((a.add_left C).trans (Nat.modEq_zero_iff_dvd.mpr b))
    · exact left (a.trans b.symm)

/-- Six times the number of odd positions on any odd window
is congruent to 3 or −3 modulo its length. -/
theorem odd_charge (s d : ℕ) (odd : Odd d) :
    let C := ∑ i ∈ range d, 6*((s+i)%2)
    d ∣ C+3 ∨ C ≡ 3 [MOD d] := by
  obtain ⟨k,rfl⟩ := odd
  have form (n : ℕ) : ∑ i ∈ range (2*n+1), 6*((s+i)%2) = 6*n + 6*(s%2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*n.succ+1 = (2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih]
      omega
  dsimp only
  rw [form]
  rcases show s%2 = 0 ∨ s%2 = 1 by omega with h|h
  · exact Or.inl ⟨3, by omega⟩
  · right
    change _ % (2*k+1) = 3 % (2*k+1)
    rw [show 6*k+6*(s%2) = 3+(2*k+1)*3 by omega, Nat.add_mul_mod_self_left]

theorem count_range (f : ℕ → ℕ) {s u d : ℕ} (len : u+1-s = d) :
    ∑ i ∈ Icc s u, f i = ∑ j ∈ range d, f (s+j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, len]

/-- On the regular part of t−6[t odd] a signed residue hit would
make the mean on one of the two translated intervals integral. -/
theorem strip_excludes {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1))
    (hb : ∀ t, 6 ≤ t → t ≤ q-2 → a t % q + 6*(t%2) = t)
    (s d : ℕ) (sl : 6 ≤ s) (su : s+d ≤ q-1) (dl : 3 ≤ d) (odd : Odd d) :
    let S := ∑ j ∈ range d, a (s+j)/q
    ¬ (d ∣ q*S+3 ∨ q*S ≡ 3 [MOD d]) := by
  let u := s+d-1
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have len : u+1-s = d := by unfold u; omega
  have side : s < u ∧ u ≤ q-2 := by unfold u; omega
  let B := ∑ t ∈ Icc s u, a t % q
  let C := ∑ t ∈ Icc s u, 6*(t%2)
  have base : d ∣ B+C := by
    have same : B+C = ∑ t ∈ Icc s u, t := by
      unfold B C
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      exact hb i (by omega) (by omega)
    rw [same]
    have od := Nat.odd_iff.mp odd
    have v := InteriorIdentity.identity_mean (j:=s-1) (u:=u) (by omega) (by omega)
    rw [show u-(s-1) = d by omega, Nat.sub_add_cancel (by omega : 1 ≤ s)] at v
    exact v
  have corr : d ∣ C+3 ∨ C ≡ 3 [MOD d] := by
    unfold C
    rw [count_range _ len]
    exact odd_charge s d odd
  have pair : (∑ t ∈ Icc s u, a t) = B + q * (∑ t ∈ Icc s u, a t / q) ∧
      (∑ t ∈ Icc (s+q) (u+q), a t) + q * (∑ t ∈ Icc s u, a t / q) = B+q*(u+1-s) := by
    unfold B
    subst q
    exact paired_sums (by omega) ha (by omega) (by omega)
  rw [count_range (fun t => a t/q) len, len] at pair
  have first := h s u (by omega) side.1 (by omega)
  have second := h (s+q) (u+q) (by omega) (by omega) (by omega)
  rw [show u-s+1=d by omega, pair.1] at first
  rw [show u+q-(s+q)+1=d by omega] at second
  exact exclude_signed base corr pair.2 first second

end InteriorDensity

namespace InteriorPairs

/-- Exclude the boundary pattern even when only its regular strip is
known, with no constraint on the choice of the high bits. -/
theorem no_shift_six {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) {c : ℕ → ℕ}
    (hc : c = (fun t => a t % q) ∨ c = (fun t => q - a t % q) ∨
      c = (fun t => a (q-t) % q) ∨ c = (fun t => q - a (q-t) % q))
    (hb : ∀ t, 6 ≤ t → t ≤ q-2 → c t + 6*(t%2) = t) : False := by
  have hq : 16 ≤ q := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  obtain ⟨f, hf, hB, proj⟩ := lift_symmetry hm ha h eq hc
  let p := 2^(m-1-1)
  have hp : q = 2*p := eq.trans (pow_succ_pred (by omega))
  have he : p%2 = 0 := by
    have : p = 2*2^(m-1-1-1) := pow_succ_pred (by omega)
    omega
  apply InteriorDensity.forbidden_density eq hp he hq (fun i => f i / q)
  · intro i lo hi
    subst q
    exact (top_bit (by omega) hf (t:=i) (by omega) (by omega)).2.2.2
  · apply InteriorDensity.strip_excludes hm hf hB eq
    intro t l u
    rw [proj t (by omega) (by omega)]
    exact hb t l u

end InteriorPairs

namespace InteriorPairs

/-- Since the multiples of a given power of two are permuted among
themselves, a single residue disagreement on that set is impossible. -/
theorem power_pin {m : ℕ} {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {j i : ℕ} (jl : 1 ≤ j) (ju : j < m) (lo : 1 ≤ i) (hi : i < 2^m)
    (di : 2^j ∣ i)
    (h : ∀ t, 1 ≤ t → t < 2^m → 2^j ∣ t → t ≠ i → b t % 3 = t % 3) :
    b i % 3 = i % 3 := by
  let S := (Icc 1 (2^m-1)).filter (fun t => 2^j ∣ t)
  have sub (t : ℕ) (ht : t ∈ S) : t ∈ Set.Icc 1 (2^m-1) :=
    mem_Icc.mp (mem_filter.mp ht).1
  have maps (t : ℕ) (ht : t ∈ S) : b t ∈ S := by
    have ht' := sub t ht
    have hb' := hb.1.mapsTo ht'
    exact mem_filter.mpr ⟨mem_Icc.mpr hb', Nat.dvd_iff_mod_eq_zero.mpr
      (iso_zero' jl ju hb ht'.1 ht'.2 (Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp ht).2))⟩
  have same : ∑ t ∈ S, b t = ∑ t ∈ S, t := by
    refine Finset.sum_nbij b maps ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy
      exact hb.1.injOn (sub _ hx) (sub _ hy)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hb.1.surjOn (sub _ hy)
      have e := Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp (show b x ∈ S from hy)).2
      exact ⟨x, mem_filter.mpr ⟨mem_Icc.mpr hx, Nat.dvd_iff_mod_eq_zero.mpr
        (iso_zero jl ju hb hx.1 hx.2 e)⟩, rfl⟩
  have reduce (U : Finset ℕ) (hu : ∀ t ∈ U, b t ≡ t [MOD 3]) :
      (∑ t ∈ U, b t) ≡ (∑ t ∈ U, t) [MOD 3] := by
    induction U using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty]
    | @insert x U hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (hu x (mem_insert_self _ _)).add (ih (fun t ht => hu t (mem_insert_of_mem ht)))
  have rest : (∑ t ∈ S.erase i, b t) ≡ (∑ t ∈ S.erase i, t) [MOD 3] := by
    apply reduce
    intro t ht
    obtain ⟨ne, inS⟩ := mem_erase.mp ht
    have v := sub t inS
    exact h t v.1 (by have := v.2; omega) (mem_filter.mp inS).2 ne
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, by omega⟩, di⟩
  change b i ≡ i [MOD 3]
  apply rest.add_right_cancel
  rw [Finset.add_sum_erase S b hiS, Finset.add_sum_erase S (fun t => t) hiS, same]

/-- Locate the largest power below a cut. -/
theorem power_before {u : ℕ} (hu : 4 ≤ u) :
    ∃ j : ℕ, 2 ≤ j ∧ 2^j ≤ u ∧ u < 2*2^j := by
  induction u, hu using Nat.le_induction with
  | base => exact ⟨2, le_rfl, le_rfl, by decide⟩
  | succ u hu ih =>
    obtain ⟨j, hl, hs, hb⟩ := ih
    by_cases h : u+1 < 2*2^j
    · exact ⟨j, hl, by omega, h⟩
    · exact ⟨j+1, by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

theorem separated_multiple {d i : ℕ} (h : d ∣ i) (hi : 1 ≤ i) :
    i = d ∨ i = 2*d ∨ 3*d ≤ i := by
  obtain ⟨k, rfl⟩ := h
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with e|e|e|e
  · rw [e, mul_zero] at hi
    omega
  · left
    rw [e, mul_one]
  · right; left
    rw [e, mul_comm]
  · right; right
    rw [mul_comm]
    exact Nat.mul_le_mul_left d e

/-- Match two words on an interval by comparing a single value and
a single slope, as both slope sequences are constant modulo three. -/
theorem match_clean_interval (b c : ℕ → ℕ) {l u d r : ℕ}
    (dl : l ≤ d) (du : d ≤ u) (rl : l ≤ r) (ru : r < u)
    (hb : ∀ i, l ≤ i → i+2 ≤ u → 3 ∣ b i + b (i+1) + b (i+2))
    (hc : ∀ i, l ≤ i → i+2 ≤ u → 3 ∣ c i + c (i+1) + c (i+2))
    (v : b d % 3 = c d % 3)
    (slope : (b (r+1) + 2*b r) % 3 = (c (r+1) + 2*c r) % 3) :
    ∀ i, l ≤ i → i ≤ u → b i % 3 = c i % 3 := by
  have common (i : ℕ) (lo : l ≤ i) (hi : i < u) :
      (b (i+1) + 2*b i) % 3 = (c (i+1) + 2*c i) % 3 := by
    have f := slope_three_interval b lo (fun j jl ju => hb j jl (by omega))
    have g := slope_three_interval c lo (fun j jl ju => hc j jl (by omega))
    have x := slope_three_interval b rl (fun j jl ju => hb j jl (by omega))
    have y := slope_three_interval c rl (fun j jl ju => hc j jl (by omega))
    exact f.symm.trans (x.trans (slope.trans (y.symm.trans g)))
  have offset (i : ℕ) (lo : l ≤ i) (hi : i ≤ u) :
      (b i + 2*c i) % 3 = (b l + 2*c l) % 3 := by
    induction i, lo using Nat.le_induction with
    | base => rfl
    | succ i h ih =>
      have prev := ih (by omega)
      have eq := common i h hi
      change (b (i+1) + 2*c (i+1)) % 3 = _
      omega
  intro i lo hi
  have f := offset i lo hi
  have g := offset d dl du
  omega

/-- A clean flank covering the midpoint has slope +1 or -1. The
quarter-point pair rules out a constant residue. -/
theorem right_flank {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p l : ℕ} (ep : p = 2^(m-1)) (lo : 2 ≤ l) (hi : l ≤ p)
    (clean : ∀ i, l ≤ i → i+2 ≤ 2^m-2 → 3 ∣ b i + b (i+1) + b (i+2)) :
    (∀ i, l ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) ∨
    (∀ i, l ≤ i → i ≤ 2^m-2 → (2^m-b i) % 3 = i % 3) := by
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have mid : b p = p := by rw [ep]; exact a_half (by omega) hb
  rcases three_residues (by omega : 1 ≤ p) (b (p+1)) with f|f|f
  · let r := 2^(m-1-1)
    have pr : p = 2*r := by rw [ep]; exact pow_succ_pred (by omega)
    have nz : ¬ 3 ∣ r := fun bad =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
    have mark : b r % p = r := by
      rw [ep]
      exact a_half (m:=m-1) (by omega) (isIso_bar (by omega) hb)
    have v := pair_values (by omega) hb ep (i:=r) (by omega) (by omega)
    rw [mark] at v
    unfold Nat.ModEq at f
    have flat := match_clean_interval b (fun _ => p) hi (by omega) hi (by omega)
      clean (fun _ _ _ => ⟨p, by omega⟩) (by omega) (by omega) (r+p) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at nz
    omega
  · left
    unfold Nat.ModEq at f
    exact match_clean_interval b (fun i => i) hi (by omega) hi (by omega)
      clean (fun i _ _ => triple_line i) (by omega) (by omega)
  · right
    unfold Nat.ModEq at f
    have u := bmem hb.1 (t:=p+1) (by omega) (by omega)
    exact match_clean_interval (fun i => 2^m-b i) (fun i => i) hi (by omega) hi (by omega)
      (fun i l' u' => (complement_triple hb.1 (by omega : 2 ≤ i) u').mpr (clean i l' u'))
      (fun i _ _ => triple_line i) (by omega) (by omega)

/-- If the right flank starts just after at most four unknown sites, first recover
the residue at the largest power d on the left. The only other possible
unresolved multiple of d is 2d, determined first by its own class. -/
theorem wide_flank_anchor {m : ℕ} {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {u : ℕ} (ul : 4 ≤ u) (uu : 2*u < 2^m)
    (right : ∀ i, u+5 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) :
    ∃ d, 2 ≤ d ∧ d ≤ u ∧ b d % 3 = d % 3 := by
  obtain ⟨j, jl, l, r⟩ := power_before ul
  let d := 2^j
  have hd : 4 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) jl
  have hu : 2*d < 2^m := by dsimp [d]; omega
  have e : 2^(j+1) = 2*d := by rw [pow_succ]; exact Nat.mul_comm _ _
  have ju : j+1 < m := by
    by_contra bad
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ j+1 by omega)
    omega
  have up (i : ℕ) (l' : 3*d ≤ i) (h : i < 2^m) (di : d ∣ i) : b i % 3 = i % 3 := by
    have v : 2 ∣ i := dvd_trans (pow_dvd_pow 2 (show 1 ≤ j by omega)) di
    have w : 2 ∣ 2^m := pow_dvd_pow 2 (show 1 ≤ m by omega)
    change u < 2*d at r
    exact right i (by omega) (by omega)
  have other : b (2*d) % 3 = 2*d % 3 := by
    refine power_pin hb (by omega : 1 ≤ j+1) ju (by omega) hu (by rw [e]) ?_
    intro i il iu di ne
    rw [e] at di
    have f := separated_multiple di il
    exact up i (by omega) iu (dvd_trans (dvd_mul_left d 2) di)
  refine ⟨d, by omega, l, ?_⟩
  refine power_pin hb (by omega : 1 ≤ j) (by omega) (by omega) (by omega) dvd_rfl ?_
  intro i il iu di ne
  rcases separated_multiple di il with v|v|v
  · exact (ne v).elim
  · change i = 2*d at v
    rw [v]
    exact other
  · exact up i v iu di

/-- A clean left interval agrees with the identity modulo three if
the right interval already agrees and the gap has at most four sites.
Translated triples fix the slope and the anchor fixes the intercept. -/
theorem identity_left_flank {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 3 ≤ s) (su : s+4 ≤ p)
    (clean : ∀ i, 2 ≤ i → i+2 ≤ s+1 → 3 ∣ b i + b (i+1) + b (i+2))
    (right : ∀ i, s+6 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) :
    ∀ i, 2 ≤ i → i ≤ s+1 → b i % 3 = i % 3 := by
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  obtain ⟨d, dl, du, anchor⟩ := wide_flank_anchor hb (u:=s+1) (by omega) (by omega) right
  have x := right (2+p) (by omega) (by omega)
  have y := right (3+p) (by omega) (by omega)
  have z := right (4+p) (by omega) (by omega)
  have g : 3 ∣ b (2+p) + b (3+p) + b (4+p) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have pair (j : ℕ) (l : 1 ≤ j) (u : j < p) :
      b j = b (j+p)+p ∨ b (j+p) = b j+p := paired_choices (by omega) hb ep l u
  have slope : (b 3 + 2*b 2) % 3 = (3 + 2*2 : ℕ) % 3 := by
    have v : (b 3 + 2*b 2) % 3 = (b (3+p) + 2*b (2+p)) % 3 :=
      translated_slope (clean 2 le_rfl (by omega)) g
        (pair 2 (by omega) (by omega)) (pair 3 (by omega) (by omega))
        (pair 4 (by omega) (by omega))
    omega
  exact match_clean_interval b (fun t => t) dl du le_rfl (by omega)
    clean (fun i _ _ => triple_line i) anchor slope

/-- Away from the midpoint, a length-four run of exceptions must start
at 2. Otherwise the translated triple at 2 determines the left slope.
The flank anchor fixes the intercept. The only even site in the two
remaining positions is then fixed by summing on the even class. -/
theorem four_left_edge {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+4 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3))
    (right : ∀ i, s+4 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) : s = 2 := by
  by_contra bad
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have left : ∀ i, 2 ≤ i → i ≤ s+1 → b i % 3 = i % 3 := by
    apply identity_left_flank hm hb ep (by omega) su
    · intro i l u
      by_contra f
      have g := (h i l (by omega)).mp f
      omega
    · exact fun i l v => right i (by omega) v
  obtain ⟨t, tpos, even⟩ : ∃ t, (t=s+2 ∨ t=s+3) ∧ 2 ∣ t := by
    by_cases e : 2 ∣ s+2
    · exact ⟨s+2, Or.inl rfl, e⟩
    · exact ⟨s+3, Or.inr rfl, by omega⟩
  have fixed : b t % 3 = t % 3 := by
    refine power_pin hb (j:=1) (by decide) (by omega) (by omega) (by omega) even ?_
    intro i il iu di ne
    change 2 ∣ i at di
    rcases le_or_gt i (s+1) with l|u
    · exact left i (by omega) l
    · exact right i (by omega) (by omega)
  rcases tpos with rfl|rfl
  · have x := left s sl (by omega)
    have y := left (s+1) (by omega) le_rfl
    have v := (h s sl (by omega)).mpr (Or.inl rfl)
    rw [Nat.dvd_iff_mod_eq_zero] at v
    omega
  · have x := right (s+4) le_rfl (by omega)
    have y := right (s+5) (by omega) (by omega)
    have v : ¬ 3 ∣ b (s+3) + b (s+4) + b (s+5) :=
      (h (s+3) (by omega) (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rw [Nat.dvd_iff_mod_eq_zero] at v
    omega

/-- At the left edge the only possible residue discrepancies are 3,5.
Both must occur, and comparing to the opposite columns fixes their sign. -/
theorem edge_profile {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (z₂ : ¬ 3 ∣ b 2 + b 3 + b 4) (z₅ : ¬ 3 ∣ b 5 + b 6 + b 7)
    (right : ∀ i, 6 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3) :
    ∀ t, 2 ≤ t → t ≤ 2^m-2 →
      b t % 3 = (t + if t=3 ∨ t=5 then 2^m else 0) % 3 := by
  let p := 2^(m-1)
  have hn : 2^m = 2*p := pow_succ_pred (by omega)
  have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have f₄ : b 4 % 3 = 4 % 3 := by
    refine power_pin (j:=2) hb (by decide) (by omega) (by decide) (by omega) (by decide) ?_
    intro t l u d n
    change 4 ∣ t at d
    exact right t (by omega) (by omega)
  have f₂ : b 2 % 3 = 2 % 3 := by
    refine power_pin (j:=1) hb (by decide) (by omega) (by decide) (by omega) (by decide) ?_
    intro t l u d n
    change 2 ∣ t at d
    by_cases e : t=4
    · rw [e]; exact f₄
    exact right t (by omega) (by omega)
  have f₆ := right 6 le_rfl (by omega)
  have f₇ := right 7 (by decide) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at z₂ z₅
  intro t l u
  by_cases e : t=3 ∨ t=5
  · rw [if_pos e]
    have bad : b t % 3 ≠ t % 3 := by rcases e with rfl|rfl <;> omega
    have g := paired_choices (by omega) hb (r:=p) rfl (i:=t) (by omega) (by omega)
    have f := right (t+p) (by omega) (by omega)
    omega
  rw [if_neg e, add_zero]
  rcases show t=2 ∨ t=4 ∨ 6 ≤ t by omega with rfl|rfl|v
  · exact f₂
  · exact f₄
  · exact right t v u

/-- The initial lifting profile at modulus eight. -/
theorem base_edge_profile {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^3-1)) (Set.Icc 1 (2^3-1)) ∧
      ∀ j, 1 ≤ j → j < 3 → ∀ s t, 1 ≤ s → s ≤ 2^3-1 → 1 ≤ t → t ≤ 2^3-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ t, 2 ≤ t → t ≤ 8-2 → b t % 3 = (t + if t=3 ∨ t=5 then 8 else 0) % 3) :
    ∀ t, 1 ≤ t → t < 8 → b t+6*(t%2) = t + if t=1 ∨ t=3 ∨ t=5 then 8 else 0 := by
  have pair (i : ℕ) (lo : 1 ≤ i) (hi : i < 4) :
      b i = b (i+4)+4 ∨ b (i+4) = b i+4 := paired_choices (m:=3) (by decide) hb rfl lo hi
  have bound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 7) : 1 ≤ b i ∧ b i ≤ 7 := bmem hb.1 lo hi
  have odd (i : ℕ) (hi : i = 3 ∨ i = 5) : b i % 2 ≠ 0 := fun e =>
    (show i % 2^1 ≠ 0 by omega) (iso_zero (m:=3) (j:=1) (by decide) (by decide) hb
      (by omega) (by omega) e)
  have b₄ : b 4 = 4 := a_half (m:=3) (by decide) hb
  have b₂ : b 2 = 2 := by
    have e : b 2 % 2 = 0 := iso_zero' (m:=3) (j:=1) (by decide) (by decide) hb
      (t:=2) (by decide) (by decide) (by decide)
    have f : b 2 % 3 = 2 := h 2 (by decide) (by decide)
    have g := bound 2 (by decide) (by decide)
    omega
  have b₆ : b 6 = 6 := by
    have f : b 2 = b 6+4 ∨ b 6 = b 2+4 := pair 2 (by decide) (by decide)
    omega
  have b₃ : b 3 = 5 := by
    have e := odd 3 (Or.inl rfl)
    have f : b 3 % 3 = 2 := h 3 (by decide) (by decide)
    have g := bound 3 (by decide) (by decide)
    omega
  have b₇ : b 7 = 1 := by
    have f : b 3 = b 7+4 ∨ b 7 = b 3+4 := pair 3 (by decide) (by decide)
    have g := bound 7 (by decide) (by decide)
    omega
  have b₅ : b 5 = 7 := by
    have e := odd 5 (Or.inr rfl)
    have f : b 5 % 3 = 1 := h 5 (by decide) (by decide)
    have g := bound 5 (by decide) (by decide)
    have ne : b 5 ≠ b 7 := fun k =>
      (by decide : (5:ℕ) ≠ 7) (binj hb.1 (by decide) (by decide) (by decide) (by decide) k)
    omega
  have b₁ : b 1 = 3 := by
    have f : b 1 = b 5+4 ∨ b 5 = b 1+4 := pair 1 (by decide) (by decide)
    have g := bound 1 (by decide) (by decide)
    omega
  intro t l u
  interval_cases t <;> split <;> omega

/-- The edge profile is inherited by projection. The residues at an
interior member of every pair recover the orientation on lifting, so the
word shifts precisely its odd positions by six. -/
theorem recover_edge {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ t, 2 ≤ t → t ≤ 2^m-2 →
      b t % 3 = (t + if t=3 ∨ t=5 then 2^m else 0) % 3) :
    ∀ t, 1 ≤ t → t < 2^m →
      b t+6*(t%2) = t + if t=1 ∨ t=3 ∨ t=5 then 2^m else 0 := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    rcases hm.eq_or_lt with he|gt
    · subst m
      exact base_edge_profile hb h
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
    have even : 2 ∣ p := pow_dvd_pow 2 (by omega : 1 ≤ m-1)
    have nz : ¬ 3 ∣ p := fun f =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow f)
    rw [Nat.dvd_iff_mod_eq_zero] at nz
    have high (t : ℕ) (l : 1 ≤ t) (u : t ≤ p-2) : b (t+p) % 3 = (t+p) % 3 := by
      have v := h (t+p) (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at v
      exact v
    have projected (t : ℕ) (l : 2 ≤ t) (u : t ≤ p-2) :
        b t % p % 3 = (t + if t=3 ∨ t=5 then p else 0) % 3 := by
      have low := h t l (by omega)
      have upper := high t (by omega) u
      have e := paired_image_sum (by omega) hb (p:=p) rfl (t:=t) (by omega) (by omega)
      by_cases w : t=3 ∨ t=5
      · rw [if_pos w] at low ⊢
        omega
      · rw [if_neg w] at low ⊢
        omega
    have pred := ih (m-1) (by omega) (by omega) (isIso_bar (by omega) hb) projected
    have lift (i : ℕ) (il : 1 ≤ i) (iu : i < p) :
        (b i+6*(i%2) = i + if i=1 ∨ i=3 ∨ i=5 then 2^m else 0) ∧
        b (i+p)+6*((i+p)%2) = i+p := by
      have e : b i % p+6*(i%2) = i + if i=1 ∨ i=3 ∨ i=5 then p else 0 :=
        pred i il iu
      have v := pair_values (by omega) hb (p:=p) rfl il iu
      have par : (i+p) % 2 = i % 2 := by omega
      rw [par]
      by_cases w : i=1 ∨ i=3 ∨ i=5
      · rw [if_pos w] at e ⊢
        have hi := high i il (by omega)
        omega
      · rw [if_neg w] at e ⊢
        have low := h i (by omega) (by omega)
        rw [if_neg (by omega)] at low
        omega
    intro t l u
    rcases lt_trichotomy t p with v|v|v
    · exact (lift t l v).1
    · subst t
      have mid : b p = p := a_half (by omega) hb
      rw [if_neg (by omega)]
      omega
    · obtain ⟨i, il, iu, rfl⟩ : ∃ i, 1 ≤ i ∧ i < p ∧ t = i+p :=
        ⟨t-p, by omega, by omega, by omega⟩
      rw [if_neg (by omega), add_zero]
      exact (lift i il iu).2

/-- When the exceptional starts end at the midpoint and the projection
is straight, the two adjacent clean triples and three of the exceptional
ones fix the entire five-column window ending at the midpoint. -/
theorem four_midpoint_columns {b : ℕ → ℕ} {p u : ℕ} (hp : 8 ≤ p) (hn : ¬ 3 ∣ p)
    (center : u+4=p) (mid : b p=p)
    (pair : ∀ i, 1 ≤ i → i < p →
      (b i = i ∧ b (i+p) = i+p) ∨ (b i = i+p ∧ b (i+p) = i))
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2*p-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=u+1 ∨ i=u+2 ∨ i=u+3 ∨ i=u+4)) :
    b u=u+p ∧ b (u+1)=u+1+p ∧ b (u+2)=u+2+p ∧ b (u+3)=u+3 ∧ b (u+4)=u+4 := by
  have first : b (1+p) = 1 := by
    have clean : 3 ∣ b (1+p) + b (2+p) + b (3+p) := by
      rw [show 2+p=1+p+1 by omega, show 3+p=1+p+2 by omega]
      by_contra bad
      have e := (h (1+p) (by omega) (by omega)).mp bad
      omega
    have last : ¬ 3 ∣ b p + b (1+p) + b (2+p) := by
      rw [show 1+p=p+1 by omega, show 2+p=p+2 by omega]
      exact (h p (by omega) (by omega)).mpr (by omega)
    have x := pair 1 (by omega) (by omega)
    have y := pair 2 (by omega) (by omega)
    have z := pair 3 (by omega) (by omega)
    have t := clean_projected_line hn (i:=1) (by omega) (by omega) (by omega) clean
    rw [Nat.dvd_iff_mod_eq_zero] at last
    omega
  have penultimate : b (u+3) = u+3 := by
    have v : ¬ 3 ∣ b (u+3) + b p + b (1+p) := by
      rw [show 1+p=u+3+2 by omega, ← center]
      exact (h (u+3) (by omega) (by omega)).mpr (by omega)
    have x := pair (u+3) (by omega) (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at v
    omega
  have clean : 3 ∣ b u + b (u+1) + b (u+2) := by
    by_contra bad
    have e := (h u (by omega) (by omega)).mp bad
    omega
  have next : ¬ 3 ∣ b (u+1) + b (u+2) + b (u+3) :=
    (h (u+1) (by omega) (by omega)).mpr (by omega)
  have x := pair u (by omega) (by omega)
  have y := pair (u+1) (by omega) (by omega)
  have z := pair (u+2) (by omega) (by omega)
  have t := clean_projected_line hn (i:=u) (by omega) (by omega) (by omega) clean
  rw [Nat.dvd_iff_mod_eq_zero] at next
  rw [center, mid]
  omega

/-- In the central case the projection is straight. Choose the sign
of the current word so the projected action is the identity. -/
theorem four_midpoint {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p u : ℕ} (ep : p = 2^(m-1)) (center : u+4=p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=u+1 ∨ i=u+2 ∨ i=u+3 ∨ i=u+4)) :
    ∃ c : ℕ → ℕ, (c=b ∨ c=(fun t => 2^m-b t)) ∧
      c u=u+p ∧ c (u+1)=u+1+p ∧ c (u+2)=u+2+p ∧ c (u+3)=u+3 ∧ c (u+4)=u+4 := by
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have hn : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  have hn' : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have mid : b p=p := by rw [ep]; exact a_half (by omega) hb
  have straight : (∀ t, 1 ≤ t → t < p → b t % p = t) ∨
      (∀ t, 1 ≤ t → t < p → b t % p + t = p) := by
    subst p
    let r := 2^(m-1)
    let d (t : ℕ) := b t % r
    have hd := isIso_bar (by omega : 2 ≤ m) hb
    have good (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ r-2) : 3 ∣ d i + d (i+1) + d (i+2) := by
      have up : 3 ∣ b (i+r) + b (i+r+1) + b (i+r+2) := by
        by_contra bad
        have v := (h (i+r) (by omega) (by omega)).mp bad
        omega
      have sum (j : ℕ) (l : i ≤ j) (v : j ≤ i+2) :
          b j + b (j+r) = 2*(b j % r)+r :=
        paired_image_sum (by omega) hb rfl (by omega) (by omega)
      apply (projected_triple sum up).mpr
      by_contra bad
      have v := (h i il (by omega)).mp bad
      omega
    rcases hm.eq_or_lt with eq|gt
    · subst m
      have h₂ : 3 ∣ d 2 + d 3 + d 4 := good 2 le_rfl (by decide)
      rcases small_three_marker (d:=d) hd h₂ with id|flip|⟨bad,_⟩
      · exact Or.inl id
      · exact Or.inr flip
      · exact (bad (good 4 (by decide) (by decide))).elim
    · exact flat_rigidity (by omega : 4 ≤ m-1) (b:=d) hd
        (fun i l v => good i (by omega) (by omega))
  rcases straight with st|st
  · refine ⟨b, Or.inl rfl, ?_⟩
    rw [hn'] at h
    refine four_midpoint_columns hp hn center mid ?_ h
    intro i l v
    have e := pair_values (by omega) hb ep l v
    rw [st i l v] at e
    exact e
  · refine ⟨fun t => 2^m-b t, Or.inr rfl, ?_⟩
    have g (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ 2*p-2) :
        ((¬ 3 ∣ (2^m-b i) + (2^m-b (i+1)) + (2^m-b (i+2))) ↔
          i=u+1 ∨ i=u+2 ∨ i=u+3 ∨ i=u+4) :=
      (not_congr (complement_triple hb.1 l (by omega))).trans (h i l (by omega))
    rw [hn'] at g ⊢
    refine four_midpoint_columns (b:=fun t => 2*p-b t) hp hn center (by omega) ?_ g
    intro i l v
    have e := pair_values (by omega) hb ep l v
    have f := st i l v
    omega

/-- After input reversal the run ends at or before the midpoint.
Either the right flank covers the midpoint and fixes an edge profile,
or the run reaches the midpoint and gives the five special columns. -/
theorem four_half {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+3 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3)) :
    ∃ c : ℕ → ℕ, (c=b ∨ c=(fun t => 2^m-b t)) ∧
      ((∀ t, 6 ≤ t → t ≤ 2^m-2 → c t + 6*(t%2) = t) ∨
       ∃ u, u+4=p ∧ c u=u+p ∧ c (u+1)=u+1+p ∧ c (u+2)=u+2+p ∧
         c (u+3)=u+3 ∧ c (u+4)=u+4) := by
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  by_cases early : s+4 ≤ p
  · have clean (i : ℕ) (l : s+4 ≤ i) (v : i+2 ≤ 2^m-2) : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have w := (h i (by omega) v).mp bad
      omega
    have finish {d : ℕ → ℕ}
        (hd : Set.BijOn d (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
          ∀ j, 1 ≤ j → j < m → ∀ i t, 1 ≤ i → i ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
            i ≡ t [MOD 2^j] → d i ≡ d t [MOD 2^j])
        (hz : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
          ((¬ 3 ∣ d i + d (i+1) + d (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3))
        (reg : ∀ i, s+4 ≤ i → i ≤ 2^m-2 → d i % 3 = i % 3) :
        ∀ t, 6 ≤ t → t ≤ 2^m-2 → d t+6*(t%2)=t := by
      have e := four_left_edge hm hd ep sl early hz reg
      subst s
      have z₂ : ¬ 3 ∣ d 2 + d 3 + d 4 := (hz 2 le_rfl (by omega)).mpr (Or.inl rfl)
      have z₅ : ¬ 3 ∣ d 5 + d 6 + d 7 :=
        (hz 5 (by omega) (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl)))
      intro t l v
      have w := recover_edge (by omega) hd (edge_profile hm hd z₂ z₅ reg) t (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at w
      exact w
    rcases right_flank hm hb ep (by omega) early clean with r|r
    · exact ⟨b, Or.inl rfl, Or.inl (finish hb h r)⟩
    · have hc := iso_compl hb
      rw [show 2^m-1+1=2^m by omega] at hc
      refine ⟨fun t => 2^m-b t, Or.inr rfl, Or.inl (finish hc ?_ r)⟩
      intro i l v
      exact (not_congr (complement_triple hb.1 l v)).trans (h i l v)
  · have center : s-1+4=p := by omega
    have g (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ 2^m-2) :
        ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔
          i=s-1+1 ∨ i=s-1+2 ∨ i=s-1+3 ∨ i=s-1+4) := by
      rw [h i l v]
      omega
    obtain ⟨c, eq, col⟩ := four_midpoint hm hb ep center g
    exact ⟨c, eq, Or.inr ⟨s-1, center, col⟩⟩

/-- Geometry of all length-four runs, before lifting the top bit. -/
theorem four_shapes {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {q p : ℕ} (eq : q = 2^m) (ep : p = 2^(m-1))
    {s : ℕ} (sl : 2 ≤ s) (su : s+5 ≤ q-2)
    (h : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3)) :
    ∃ c : ℕ → ℕ, (c=b ∨ c=(fun t => q-b t) ∨ c=(fun t => b (q-t)) ∨
      c=(fun t => q-b (q-t))) ∧
      ((∀ t, 6 ≤ t → t ≤ q-2 → c t + 6*(t%2) = t) ∨
       ∃ u, u+4=p ∧ c u=u+p ∧ c (u+1)=u+1+p ∧ c (u+2)=u+2+p ∧
         c (u+3)=u+3 ∧ c (u+4)=u+4) := by
  subst q
  have hn : 2^m = 2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  by_cases le : s+3 ≤ p
  · obtain ⟨c, v, g⟩ := four_half hm hb ep sl le h
    exact ⟨c, v.elim Or.inl (fun e => Or.inr (Or.inl e)), g⟩
  · have hrb : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
        ((¬ 3 ∣ b (2^m-1+1-i) + b (2^m-1+1-(i+1)) + b (2^m-1+1-(i+2))) ↔
           i=2^m-s-5 ∨ i=2^m-s-5+1 ∨ i=2^m-s-5+2 ∨ i=2^m-s-5+3) := by
      intro i il iu
      have v := h (2^m-(i+2)) (by omega) (by omega)
      rw [show 2^m-(i+2)+1 = 2^m-(i+1) by omega, show 2^m-(i+2)+2 = 2^m-i by omega] at v
      rw [show 2^m-1+1 = 2^m by omega]
      rw [Nat.dvd_iff_mod_eq_zero] at v ⊢
      omega
    obtain ⟨c, v, g⟩ := four_half hm (iso_rev hb) ep (s:=2^m-s-5) (by omega) (by omega) hrb
    rw [show 2^m-1+1 = 2^m by omega] at v
    exact ⟨c, Or.inr (Or.inr v), g⟩

/-- The five special columns cannot appear in a lift. Consecutive
triple tests force the first bit to differ from the other four.
The window or its partner then has exactly one high bit, making its
sum divisible by five. -/
theorem no_four_midpoint {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q p u : ℕ} (eq : q = 2^(m-1)) (ep : p = 2^(m-1-1)) (center : u+4=p)
    (col : a u%q=u+p ∧ a (u+1)%q=u+1+p ∧ a (u+2)%q=u+2+p ∧
      a (u+3)%q=u+3 ∧ a (u+4)%q=u+4) : False := by
  have hn : 2^m = 2*q := eq ▸ pow_succ_pred (m:=m) (by omega)
  have hq : q = 2*p := by rw [eq, ep]; exact pow_succ_pred (m:=m-1) (by omega)
  have hp : 8 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1-1)
  have nz : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  rw [Nat.dvd_iff_mod_eq_zero] at nz
  have tail : a (u+1)/q = a (u+2)/q ∧ a (u+2)/q = a (u+3)/q := by
    apply (paired_window hm ha h eq (s:=u+1) (by omega) (by omega)).mp
    change ¬ 3 ∣ a (u+1)%q + a (u+2)%q + a (u+3)%q
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have last : a (u+3)/q = a (u+4)/q := by
    have e : ¬ 3 ∣ a (u+2)%q + a (u+3)%q + a (u+4)%q := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact ((paired_window hm ha h eq (s:=u+2) (by omega) (by omega)).mp e).2
  have diff : a u/q ≠ a (u+1)/q := by
    intro same
    have bad := (paired_window hm ha h eq (s:=u) (by omega) (by omega)).mpr ⟨same, tail.1⟩
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega
  have bit (t : ℕ) (l : 1 ≤ t) (v : t < q) : a t/q ≤ 1 := by
    rw [eq] at v ⊢
    exact (top_bit (by omega) ha l v).2.2.2
  have sum5 (f : ℕ → ℕ) : ∑ t ∈ Icc u (u+4), f t =
      f u + f (u+1) + f (u+2) + f (u+3) + f (u+4) := by
    rw [show u+4=u+3+1 by rfl, sum_Icc_last f (by omega),
      sum_Icc_four' f (s:=u) (e:=u+3) rfl rfl rfl rfl rfl]
  have low : ∑ t ∈ Icc u (u+4), a t % q = 5*(p-2)+3*p := by
    rw [sum5 (fun t => a t % q)]
    omega
  have bits : (∑ t ∈ Icc u (u+4), a t/q) = 1 ∨ (∑ t ∈ Icc u (u+4), a t/q) = 4 := by
    rw [sum5 (fun t => a t/q)]
    have x := bit u (by omega) (by omega)
    have y := bit (u+1) (by omega) (by omega)
    rw [← last, ← tail.2, ← tail.1]
    exact (show ∀ x y : ℕ, x ≤ 1 → y ≤ 1 → x ≠ y →
        x+y+y+y+y = 1 ∨ x+y+y+y+y = 4 from by
      intro x y hx hy ne
      omega) _ _ x y diff
  have sums := paired_sums (by omega) ha (s:=u) (e:=u+4) (by omega) (by omega)
  rw [← eq, low, show u+4+1-u=5 by omega] at sums
  rcases bits with f|f
  · rw [f] at sums
    have bad := h u (u+4) (by omega) (by omega) (by omega)
    rw [show u+4-u+1=5 by omega, Nat.dvd_iff_mod_eq_zero] at bad
    omega
  · rw [f] at sums
    have bad := h (u+q) (u+4+q) (by omega) (by omega) (by omega)
    rw [show u+4+q-(u+q)+1=5 by omega, Nat.dvd_iff_mod_eq_zero] at bad
    omega

/-- Four consecutive exceptional starts force an odd shift by six,
up to input and output reflection. -/
theorem exact_four_classification {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) {s : ℕ} (sl : 2 ≤ s) (su : s+5 ≤ q-2)
    (exactSet : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      ((¬ 3 ∣ a i % q + a (i+1) % q + a (i+2) % q) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3)) :
    ∃ c : ℕ → ℕ, (c = (fun t => a t % q) ∨ c = (fun t => q - a t % q) ∨
      c = (fun t => a (q-t) % q) ∨ c = (fun t => q - a (q-t) % q)) ∧
      ∀ t, 6 ≤ t → t ≤ q-2 → c t + 6*(t%2) = t := by
  let p := 2^(m-1-1)
  have bar : Set.BijOn (fun t => a t % q) (Set.Icc 1 (2^(m-1)-1)) (Set.Icc 1 (2^(m-1)-1)) ∧
      ∀ j, 1 ≤ j → j < m-1 → ∀ s t, 1 ≤ s → s ≤ 2^(m-1)-1 → 1 ≤ t → t ≤ 2^(m-1)-1 →
          s ≡ t [MOD 2^j] → a s % q ≡ a t % q [MOD 2^j] := by
    rw [eq]
    exact isIso_bar (by omega) ha
  obtain ⟨c, sym, g|⟨u, center, col⟩⟩ :=
    four_shapes (by omega : 4 ≤ m-1) bar eq (p:=p) rfl sl su exactSet
  · exact ⟨c, sym, g⟩
  · obtain ⟨f, hf, hf', proj⟩ := lift_symmetry hm ha h eq sym
    have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1-1)
    have hq : q=2*p := by rw [eq]; exact pow_succ_pred (m:=m-1) (by omega)
    exfalso
    apply no_four_midpoint hm hf hf' eq (p:=p) rfl center
    rw [proj u (by omega) (by omega), proj (u+1) (by omega) (by omega),
      proj (u+2) (by omega) (by omega), proj (u+3) (by omega) (by omega),
      proj (u+4) (by omega) (by omega)]
    exact col

end InteriorPairs

namespace InteriorPairs

/-- When the last exceptional site is 6, compare the even positions
2 and 6 through successive projections. The required residues cannot
coexist at modulus eight. -/
theorem impossible_six_residue {m : ℕ} (hm : 3 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (right : ∀ t, 8 ≤ t → t ≤ 2^m-2 → b t % 3 = t % 3)
    (two : b 2 % 3 = 2 % 3 ∨ b 2 % 3 = (2+2^m) % 3)
    (six : b 6 % 3 = (6+2^m) % 3) : False := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    rcases hm.eq_or_lt with he|gt
    · subst m
      have f : b 6 % 2 = 0 := iso_zero' (m:=3) (j:=1) (by decide) (by decide) hb
        (t:=6) (by decide) (by decide) (by decide)
      have g : b 2 = b 6+4 ∨ b 6 = b 2+4 :=
        paired_choices (m:=3) (by decide) hb (r:=4) rfl (i:=2) (by decide) (by decide)
      have bound : 1 ≤ b 6 ∧ b 6 ≤ 7 := bmem hb.1 (by decide) (by decide)
      omega
    let p := 2^(m-1)
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
    have pair (t : ℕ) (l : 2 ≤ t) (u : t ≤ p-2) :
        b t + b (t+p) = 2*(b t%p)+p ∧ b (t+p) % 3 = (t+p) % 3 :=
      ⟨paired_image_sum (by omega) hb rfl (by omega) (by omega), right (t+p) (by omega) (by omega)⟩
    refine ih (m-1) (by omega) (by omega) (isIso_bar (by omega) hb) ?_ ?_ ?_
    · intro t l u
      change t ≤ p-2 at u
      change b t % p % 3 = t % 3
      have f := pair t (by omega) u
      have g := right t l (by omega)
      omega
    · change b 2 % p % 3 = 2 % 3 ∨ b 2 % p % 3 = (2+p) % 3
      have f := pair 2 le_rfl (by omega)
      omega
    · change b 6 % p % 3 = (6+p) % 3
      have f := pair 6 (by omega) (by omega)
      omega

/-- Terminal projection for a pair of exceptional sites at 5 and 7
in a word of size sixteen. -/
theorem small_five_pair {d : ℕ → ℕ}
    (hd : Set.BijOn d (Set.Icc 1 (2^3-1)) (Set.Icc 1 (2^3-1)) ∧
      ∀ j, 1 ≤ j → j < 3 → ∀ s t, 1 ≤ s → s ≤ 2^3-1 → 1 ≤ t → t ≤ 2^3-1 →
          s ≡ t [MOD 2^j] → d s ≡ d t [MOD 2^j])
    (h₁ : d 1 % 3 = 1 ∨ d 1 % 3 = 0) (h₃ : d 3 % 3 = 0) (h₅ : d 5 % 3 = 1) : False := by
  have odd (i : ℕ) (hi : i=3 ∨ i=5) : d i % 2 ≠ 0 := fun e =>
    (show i % 2^1 ≠ 0 by omega) (iso_zero (m:=3) (j:=1) (by decide) (by decide) hd
      (by omega) (by omega) e)
  have bound (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 7) : 1 ≤ d i ∧ d i ≤ 7 := bmem hd.1 lo hi
  have v : d 3 = 3 := by
    have f := odd 3 (Or.inl rfl)
    have g := bound 3 (by decide) (by decide)
    omega
  have ne : d 1 ≠ d 3 := fun e =>
    (by decide : (1:ℕ) ≠ 3) (binj hd.1 (by decide) (by decide) (by decide) (by decide) e)
  have f := odd 5 (Or.inr rfl)
  have g := bound 5 (by decide) (by decide)
  have w := bound 1 (by decide) (by decide)
  have pair : d 1 = d 5+4 ∨ d 5 = d 1+4 :=
    paired_choices (m:=3) (by decide) hd (r:=4) rfl (i:=1) (by decide) (by decide)
  omega

/-- An isolated pair of residue anomalies at u and u+2 descends with
the same sign until one reaches an endpoint of the projection.
There the paired image relation determines the missing information. -/
theorem no_profile_pair {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {u : ℕ} (ul : 5 ≤ u) (uu : u+2 ≤ 2^m-2)
    (h : ∀ t, 2 ≤ t → t ≤ 2^m-2 →
      b t % 3 = (t + if t=u ∨ t=u+2 then 2^m else 0) % 3) : False := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    let p := 2^(m-1)
    let d (t : ℕ) := b t % p
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
    have nz : ¬ 3 ∣ p := fun f =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow f)
    rw [Nat.dvd_iff_mod_eq_zero] at nz
    have last := h (u+2) (by omega) uu
    rw [if_pos (Or.inr rfl)] at last
    have bound : u+2 ≤ p+1 := by
      by_contra bad
      let t := u+2-p
      have e : t+p=u+2 := by dsimp [t]; omega
      have low := h t (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at low
      have pair := paired_choices (by omega) hb (r:=p) rfl (i:=t) (by omega) (by omega)
      rw [e] at pair
      omega
    have ne : u+2 ≠ p := by
      have mid : b p = p := a_half (by omega) hb
      intro e
      rw [e, mid] at last
      omega
    have hd := isIso_bar (by omega : 2 ≤ m) hb
    have lower (t : ℕ) (l : 2 ≤ t) (v : t ≤ p-2) :
        d t % 3 = (t + if t=u ∨ t=u+2 then p else 0) % 3 := by
      have low := h t l (by omega)
      have upper := h (t+p) (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at upper
      have e := paired_image_sum (by omega) hb (p:=p) rfl (t:=t) (by omega) (by omega)
      dsimp [d]
      by_cases w : t=u ∨ t=u+2
      · rw [if_pos w] at low ⊢
        omega
      · rw [if_neg w] at low ⊢
        omega
    by_cases full : u+2 ≤ p-2
    · have big : 4 ≤ m-1 := by
        by_contra bad
        have g : p ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m-1 ≤ 3)
        omega
      exact ih (m-1) (by omega) big (b:=d) hd full lower
    by_cases flank : u=p-1
    · have good (t : ℕ) (l : 2 ≤ t) (v : t ≤ p-2) : d t ≡ t [MOD 3] := by
        have g := lower t l v
        rw [if_neg (by omega), add_zero] at g
        exact g
      have val : b u % p = u := by
        rcases hm.eq_or_lt with eq|gt
        · subst m
          exact anchor_seven (a:=d) hd good u (by omega) (by omega)
        · exact fix_of_three (by omega : 4 ≤ m-1) (a:=d) hd
            (fun i l v => good i (by omega) (by omega)) u (by omega) (by omega)
      have f := pair_values (by omega) hb (p:=p) rfl (i:=u) (by omega) (by omega)
      have g := h u (by omega) (by omega)
      rw [if_pos (Or.inl rfl)] at g
      omega
    have edge : u=p-3 := by omega
    rcases hm.eq_or_lt with eq|gt
    · subst m
      have p8 : p=8 := rfl
      have x := h (1+p) (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at x
      have y := pair_values (by omega) hb (p:=p) rfl (i:=1) (by omega) (by omega)
      have g := lower 3 (by omega) (by omega)
      have f := lower 5 (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at g
      rw [if_pos (by omega)] at f
      exact small_five_pair (d:=d) hd (by dsimp [d]; omega) (by omega) (by omega)
    · let r := 2^(m-1-1)
      have pr : p=2*r := pow_succ_pred (m:=m-1) (by omega)
      have hr : 8 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1-1)
      have low := lower (u-r) (by omega) (by omega)
      have high := lower u (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at low
      rw [if_pos (Or.inl rfl)] at high
      have pair := paired_choices (by omega : 2 ≤ m-1) (a:=d) hd (r:=r) rfl (i:=u-r)
        (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : r ≤ u)] at pair
      omega

/-- If the exceptional starts all precede the midpoint, orient the
right interval to agree with the identity. The first and last triples
pin two exceptional residues, and the middle triple pins the gap. -/
theorem five_before {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+6 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4))
    (right : ∀ t, s+5 ≤ t → t ≤ 2^m-2 → b t % 3 = t % 3) : False := by
  have hn : 2^m=2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 16 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have choice (i : ℕ) (l : 2 ≤ i) (v : i ≤ s+4) :
      b i % 3 = i % 3 ∨ b i % 3 = (i+2^m) % 3 := by
    have y := right (i+p) (by omega) (by omega)
    have pair := paired_choices (by omega) hb ep (i:=i) (by omega) (by omega)
    omega
  have last : b (s+4) % 3 = (s+4+2^m) % 3 := by
    have bad : ¬ 3 ∣ b (s+4) + b (s+5) + b (s+6) :=
      (h (s+4) (by omega) (by omega)).mpr (by omega)
    have f := right (s+5) le_rfl (by omega)
    have g := right (s+6) (by omega) (by omega)
    have v := choice (s+4) (by omega) le_rfl
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega
  rcases sl.eq_or_lt with eq|gt
  · subst s
    exact impossible_six_residue (by omega) hb (fun i l v => right i (by omega) v)
      (choice 2 le_rfl (by omega)) last
  have left : ∀ i, 2 ≤ i → i ≤ s+1 → b i % 3 = i % 3 := by
    apply identity_left_flank (by omega) hb ep gt (by omega)
    · intro i l v
      by_contra bad
      have e := (h i l (by omega)).mp bad
      omega
    · exact fun i l v => right i (by omega) v
  have first : b (s+2) % 3 = (s+2+2^m) % 3 := by
    have f := left s sl (by omega)
    have g := left (s+1) (by omega) le_rfl
    have v := choice (s+2) (by omega) (by omega)
    have bad := (h s sl (by omega)).mpr (Or.inl rfl)
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega
  have mid : b (s+3) % 3 = (s+3) % 3 := by
    have v := choice (s+3) (by omega) (by omega)
    have bad : ¬ 3 ∣ b (s+2) + b (s+3) + b (s+4) :=
      (h (s+2) (by omega) (by omega)).mpr (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega
  refine no_profile_pair (by omega) hb (u:=s+2) (by omega) (by omega) ?_
  intro t l v
  by_cases marked : t=s+2 ∨ t=s+2+2
  · rw [if_pos marked]
    rcases marked with rfl|rfl
    · exact first
    · exact last
  rw [if_neg marked, add_zero]
  rcases show t ≤ s+1 ∨ t = s+3 ∨ s+5 ≤ t by omega with a|rfl|a
  · exact left t l a
  · exact mid
  · exact right t a v

/-- A straight projection would force a common orientation on
columns 2 through p−2. The two endpoint columns would have to reverse
this orientation, making the middle exceptional triple clean. -/
theorem five_center_columns {b : ℕ → ℕ} {p s : ℕ} (hp : 16 ≤ p) (hn : ¬ 3 ∣ p)
    (center : s+3=p) (mid : b p=p)
    (pair : ∀ i, 1 ≤ i → i < p →
      (b i = i ∧ b (i+p) = i+p) ∨ (b i = i+p ∧ b (i+p) = i))
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2*p-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4)) :
    False := by
  have low (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ p-2) :
      b (i+1) = b i+1 ∧ b (i+2) = b (i+1)+1 := by
    have clean : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have f := (h i l (by omega)).mp bad
      omega
    have x := pair i (by omega) (by omega)
    have y := pair (i+1) (by omega) (by omega)
    have z := pair (i+2) (by omega) (by omega)
    exact clean_projected_line hn (i:=i) (by omega) (by omega) (by omega) clean
  have line (i : ℕ) (l : 2 ≤ i) (v : i ≤ s) : b i + 2 = b 2 + i := by
    induction i, l using Nat.le_induction with
    | base => rfl
    | succ i l ih =>
      have prev := ih (by omega)
      have f := (low i l (by omega)).1
      change b (i+1)+2 = b 2+(i+1)
      omega
  have start : b (1+p)+1 = b 2 := by
    have z : ¬ 3 ∣ b (1+p) + b (2+p) + b (3+p) := by
      rw [show 2+p=1+p+1 by omega, show 3+p=1+p+2 by omega]
      exact (h (1+p) (by omega) (by omega)).mpr (by omega)
    have x := pair 1 (by omega) (by omega)
    have y := pair 2 (by omega) (by omega)
    have w := pair 3 (by omega) (by omega)
    have f : b 3 = b 2+1 := (low 2 le_rfl (by omega)).1
    rw [Nat.dvd_iff_mod_eq_zero] at z
    omega
  have finish : b (s+1) = b s+1 := by
    have f := (low (s-1) (by omega) (by omega)).2
    rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at f
    exact f
  have first := (h s (by omega) (by omega)).mpr (Or.inl rfl)
  have middle : ¬ 3 ∣ b (s+2) + b p + b (1+p) := by
    rw [show 1+p=s+2+2 by omega, ← center]
    exact (h (s+2) (by omega) (by omega)).mpr (by omega)
  have x := pair 2 (by omega) (by omega)
  have y := pair (s+2) (by omega) (by omega)
  have w := line s (by omega) le_rfl
  rw [Nat.dvd_iff_mod_eq_zero] at first middle
  omega

/-- For a run ending just before the midpoint, two projected starts
would remain, which is impossible. For a run reaching it, all centered
projected starts are clean. Rigidity leaves a straight projection,
which precludes the two possible positions of the run. -/
theorem five_half {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+3 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4)) :
    False := by
  have hn : 2^m=2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 16 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have hc (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ 2*p-2) :
      (¬ 3 ∣ (2^m-b i) + (2^m-b (i+1)) + (2^m-b (i+2))) ↔
        i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4 :=
    (not_congr (complement_triple hb.1 l (by omega))).trans (h i l (by omega))
  by_cases early : s+6 ≤ p
  · have clean (i : ℕ) (l : s+5 ≤ i) (v : i+2 ≤ 2^m-2) : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have w := (h i (by omega) v).mp bad
      omega
    rcases right_flank (by omega) hb ep (l:=s+5) (by omega) (by omega) clean with r|r
    · exact five_before hm hb ep sl early h r
    · have comp := iso_compl hb
      rw [show 2^m-1+1=2^m by omega] at comp
      exact five_before hm comp ep sl early (fun i l v => hc i l (by omega)) r
  let d (t : ℕ) := b t % p
  have projected (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ p-2) :
      3 ∣ d i + d (i+1) + d (i+2) ↔ 3 ∣ b i + b (i+1) + b (i+2) := by
    have up : 3 ∣ b (i+p) + b (i+p+1) + b (i+p+2) := by
      by_contra bad
      have f := (h (i+p) (by omega) (by omega)).mp bad
      omega
    have sum (j : ℕ) (l' : i ≤ j) (v' : j ≤ i+2) :
        b j + b (j+p) = 2*(b j % p)+p :=
      paired_image_sum (by omega) hb ep (by omega) (by omega)
    exact projected_triple sum up
  by_cases clipped : s+5=p
  · subst p
    refine exact_two_impossible (by omega : 4 ≤ m-1) (b:=d) (isIso_bar (by omega) hb)
      sl (by omega) ?_
    intro i l v
    rw [projected i l v, h i l (by omega)]
    omega
  have straight : (∀ t, 1 ≤ t → t < p → d t = t) ∨
      (∀ t, 1 ≤ t → t < p → d t + t = p) := by
    subst p
    apply flat_rigidity (by omega : 4 ≤ m-1) (b:=d) (isIso_bar (by omega) hb)
    intro i l v
    apply (projected i (by omega) (by omega)).mpr
    by_contra bad
    have w := (h i (by omega) (by omega)).mp bad
    omega
  have center : s+3=p := by
    by_contra bad
    have ex := (h s sl (by omega)).mpr (Or.inl rfl)
    apply ex
    apply (projected s sl (by omega)).mp
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases straight with f|f
    · rw [f s (by omega) (by omega), f (s+1) (by omega) (by omega),
        f (s+2) (by omega) (by omega)]
      omega
    · have x := f s (by omega) (by omega)
      have y := f (s+1) (by omega) (by omega)
      have z := f (s+2) (by omega) (by omega)
      omega
  have mid : b p=p := by rw [ep]; exact a_half (by omega) hb
  have nz : ¬ 3 ∣ p := by
    rw [ep]
    exact fun bad => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow bad)
  rcases straight with st|st
  · rw [hn] at h
    refine five_center_columns hp nz center mid ?_ h
    intro i l v
    have e := pair_values (by omega) hb ep l v
    have f : b i % p = i := st i l v
    rw [f] at e
    exact e
  · refine five_center_columns (b:=fun t => 2^m-b t) hp nz center (by omega) ?_ hc
    intro i l v
    have e := pair_values (by omega) hb ep l v
    have f : b i % p + i = p := st i l v
    omega

/-- The nonzero triple residues cannot be precisely five consecutive
starts in a dyadic isometry of size at least 32. -/
theorem exact_five_impossible {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {s : ℕ} (sl : 2 ≤ s) (su : s+6 ≤ 2^m-2)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4)) :
    False := by
  let p := 2^(m-1)
  have hn : 2^m=2*p := pow_succ_pred (by omega)
  by_cases le : s+3 ≤ p
  · exact five_half hm hb rfl sl le h
  · have hrb : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
        ((¬ 3 ∣ b (2^m-1+1-i) + b (2^m-1+1-(i+1)) + b (2^m-1+1-(i+2))) ↔
          i=2^m-s-6 ∨ i=2^m-s-6+1 ∨ i=2^m-s-6+2 ∨ i=2^m-s-6+3 ∨ i=2^m-s-6+4) := by
      intro i il iu
      have v := h (2^m-(i+2)) (by omega) (by omega)
      rw [show 2^m-(i+2)+1 = 2^m-(i+1) by omega, show 2^m-(i+2)+2 = 2^m-i by omega] at v
      rw [show 2^m-1+1 = 2^m by omega]
      rw [Nat.dvd_iff_mod_eq_zero] at v ⊢
      omega
    exact five_half hm (iso_rev hb) (p:=p) rfl (s:=2^m-s-6) (by omega) (by omega) hrb

end InteriorPairs

namespace InteriorPairs

/-- The odd sites 3,5,7 cannot be exactly the residue anomalies.
At size sixteen the projection to eight would be the shift by six,
whose last image has the wrong residue to allow the prescribed lift. -/
theorem impossible_three_odd {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (h : ∀ t, 2 ≤ t → t ≤ 2^m-2 →
      b t % 3 = (t + if t=3 ∨ t=5 ∨ t=7 then 2^m else 0) % 3) : False := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    let p := 2^(m-1)
    let d (t : ℕ) := b t % p
    have hn : 2^m = 2*p := pow_succ_pred (by omega)
    have hp : 8 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m-1)
    have hd := isIso_bar (by omega : 2 ≤ m) hb
    have lower (t : ℕ) (l : 2 ≤ t) (u : t ≤ p-2) :
        d t % 3 = (t + if t=3 ∨ t=5 ∨ t=7 then p else 0) % 3 := by
      have low := h t l (by omega)
      have high := h (t+p) (by omega) (by omega)
      rw [if_neg (by omega), add_zero] at high
      have e := paired_image_sum (by omega) hb (p:=p) rfl (t:=t) (by omega) (by omega)
      dsimp [d]
      by_cases w : t=3 ∨ t=5 ∨ t=7
      · rw [if_pos w] at low ⊢
        omega
      · rw [if_neg w] at low ⊢
        omega
    rcases hm.eq_or_lt with eq|gt
    · subst m
      have p8 : p=8 := rfl
      have g : b 7 % p + 6 = 7 := by
        have e : ∀ t, 2 ≤ t → t ≤ 8-2 → d t % 3 = (t + if t=3 ∨ t=5 then 8 else 0) % 3 := by
          intro t l u
          have f := lower t l (by omega)
          by_cases v : t=3 ∨ t=5
          · rw [if_pos (by omega), p8] at f
            rw [if_pos v]
            exact f
          · rw [if_neg (by omega)] at f
            rw [if_neg v]
            exact f
        exact base_edge_profile (b:=d) hd e 7 (by decide) (by decide)
      have f := h 7 (by decide) (by decide)
      rw [if_pos (by decide)] at f
      have v := pair_values (by omega) hb (p:=p) rfl (i:=7) (by omega) (by omega)
      omega
    · exact ih (m-1) (by omega) (by omega) (b:=d) hd lower

/-- All even positions have the correct residue when only a
four-site gap is unresolved. Pin its lone multiple of four first. -/
theorem even_gap_four {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {u : ℕ} (off : ∀ i, 2 ≤ i → i ≤ 2^m-2 → 2 ∣ i → (i < u ∨ u+3 < i) → b i % 3 = i % 3) :
    ∀ i, 2 ≤ i → i ≤ 2^m-2 → 2 ∣ i → b i % 3 = i % 3 := by
  have even : 2 ∣ 2^m := pow_dvd_pow 2 (by omega : 1 ≤ m)
  have four (i : ℕ) (l : 2 ≤ i) (v : i ≤ 2^m-2) (di : 4 ∣ i) : b i % 3 = i % 3 := by
    by_cases e : i < u ∨ u+3 < i
    · exact off i l v (by omega) e
    refine power_pin hb (j:=2) (by decide) (by omega) (by omega) (by omega) di ?_
    intro t tl tv dt ne
    change 4 ∣ t at dt
    exact off t (by omega) (by omega) (by omega) (by omega)
  intro i l v di
  by_cases e : i < u ∨ u+3 < i
  · exact off i l v (by omega) e
  by_cases f : 4 ∣ i
  · exact four i l v f
  refine power_pin hb (j:=1) (by decide) (by omega) (by omega) (by omega) di ?_
  intro t tl tv dt ne
  change 2 ∣ t at dt
  by_cases g : t < u ∨ u+3 < t
  · exact off t (by omega) (by omega) dt g
  exact four t (by omega) (by omega) (by omega)

/-- A left-edge run of six would force exactly the three forbidden
odd residues. In particular 6 must first be checked separately. -/
theorem six_left_edge {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (right : ∀ i, 8 ≤ i → i ≤ 2^m-2 → b i % 3 = i % 3)
    (h : ∀ i, 2 ≤ i → i ≤ 7 → ¬ 3 ∣ b i + b (i+1) + b (i+2)) : False := by
  let p := 2^(m-1)
  have hn : 2^m=2*p := pow_succ_pred (by omega)
  have hp : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have choice (i : ℕ) (l : 2 ≤ i) (v : i ≤ 7) :
      b i % 3 = i % 3 ∨ b i % 3 = (i+2^m) % 3 := by
    have y := right (i+p) (by omega) (by omega)
    have pair := paired_choices (by omega) hb (r:=p) rfl (i:=i) (by omega) (by omega)
    omega
  have six : b 6 % 3 = 6 % 3 := by
    rcases choice 6 (by decide) (by decide) with v|v
    · exact v
    · exact (impossible_six_residue (by omega) hb right (choice 2 le_rfl (by decide)) v).elim
  have even (i : ℕ) (l : 2 ≤ i) (v : i ≤ 2^m-2) (di : 2 ∣ i) : b i % 3 = i % 3 := by
    refine even_gap_four (by omega) hb (u:=2) ?_ i l v di
    intro t tl tv dt out
    rcases show t=6 ∨ 8 ≤ t by omega with rfl|w
    · exact six
    · exact right t w tv
  refine impossible_three_odd (by omega) hb ?_
  intro t l v
  by_cases marked : t=3 ∨ t=5 ∨ t=7
  · rw [if_pos marked]
    have f := even (t-1) (by omega) (by omega) (by omega)
    have g := even (t+1) (by omega) (by omega) (by omega)
    have z := h (t-1) (by omega) (by omega)
    rw [show t-1+1=t by omega, show t-1+2=t+1 by omega, Nat.dvd_iff_mod_eq_zero] at z
    have e := choice t l (by omega)
    omega
  rw [if_neg marked, add_zero]
  rcases show 2 ∣ t ∨ 8 ≤ t by omega with w|w
  · exact even t l v w
  · exact right t w v

/-- Six exceptional starts before the midpoint would require both
ends of a four-site gap to disagree with the identity. One end is
even, which is impossible. -/
theorem six_before {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+6 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4 ∨ i=s+5))
    (right : ∀ t, s+6 ≤ t → t ≤ 2^m-2 → b t % 3 = t % 3) : False := by
  have hn : 2^m=2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 16 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  rcases sl.eq_or_lt with eq|gt
  · subst s
    exact six_left_edge hm hb right (fun i l v => (h i l (by omega)).mpr (by omega))
  have left : ∀ i, 2 ≤ i → i ≤ s+1 → b i % 3 = i % 3 := by
    refine identity_left_flank (by omega) hb ep gt (by omega) ?_ right
    intro i l v
    by_contra bad
    have f := (h i l (by omega)).mp bad
    omega
  have even : ∀ i, 2 ≤ i → i ≤ 2^m-2 → 2 ∣ i → b i % 3 = i % 3 := by
    apply even_gap_four (by omega) hb (u:=s+2)
    intro i l v _ out
    rcases out with e|e
    · exact left i l (by omega)
    · exact right i (by omega) v
  by_cases d : 2 ∣ s+2
  · have x := left s sl (by omega)
    have y := left (s+1) (by omega) le_rfl
    have z := even (s+2) (by omega) (by omega) d
    have bad := (h s sl (by omega)).mpr (Or.inl rfl)
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega
  · have x := even (s+5) (by omega) (by omega) (by omega)
    have y := right (s+6) le_rfl (by omega)
    have z := right (s+7) (by omega) (by omega)
    have bad : ¬ 3 ∣ b (s+5) + b (s+6) + b (s+7) :=
      (h (s+5) (by omega) (by omega)).mpr (by omega)
    rw [Nat.dvd_iff_mod_eq_zero] at bad
    omega

/-- The two possible central runs project to a singleton or a pair
of consecutive exceptional starts, neither of which can occur. -/
theorem six_half {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p s : ℕ} (ep : p = 2^(m-1)) (sl : 2 ≤ s) (su : s+4 ≤ p)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4 ∨ i=s+5)) :
    False := by
  have hn : 2^m=2*p := ep ▸ pow_succ_pred (m:=m) (by omega)
  have hp : 16 ≤ p := ep ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  by_cases early : s+6 ≤ p
  · have clean (i : ℕ) (l : s+6 ≤ i) (v : i+2 ≤ 2^m-2) : 3 ∣ b i + b (i+1) + b (i+2) := by
      by_contra bad
      have w := (h i (by omega) v).mp bad
      omega
    rcases right_flank (by omega) hb ep (by omega) early clean with r|r
    · exact six_before hm hb ep sl early h r
    · have comp := iso_compl hb
      rw [show 2^m-1+1=2^m by omega] at comp
      exact six_before hm comp ep sl early
        (fun i l v => (not_congr (complement_triple hb.1 l v)).trans (h i l v)) r
  let d (t : ℕ) := b t % p
  have projected (i : ℕ) (l : 2 ≤ i) (v : i+2 ≤ p-2) :
      (¬ 3 ∣ d i + d (i+1) + d (i+2)) ↔ i=s ∨ i=s+1 := by
    have up : 3 ∣ b (i+p) + b (i+p+1) + b (i+p+2) := by
      by_contra bad
      have f := (h (i+p) (by omega) (by omega)).mp bad
      omega
    have sum (j : ℕ) (l' : i ≤ j) (v' : j ≤ i+2) :
        b j + b (j+p) = 2*(b j % p)+p :=
      paired_image_sum (by omega) hb ep (by omega) (by omega)
    exact (not_congr (projected_triple sum up)).trans ((h i l (by omega)).trans (by omega))
  subst p
  have hd := isIso_bar (by omega : 2 ≤ m) hb
  by_cases clipped : s+5=2^(m-1)
  · exact exact_two_impossible (by omega : 4 ≤ m-1) (b:=d) hd sl (by omega) projected
  have good (i : ℕ) (l : 3 ≤ i) (v : i+2 ≤ 2^(m-1)-3) : 3 ∣ d i + d (i+1) + d (i+2) := by
    by_contra bad
    have e := (projected i (by omega) (by omega)).mp bad
    omega
  have ex := (projected s sl (by omega)).mpr (Or.inl rfl)
  rw [Nat.dvd_iff_mod_eq_zero] at ex
  rcases flat_rigidity (by omega : 4 ≤ m-1) (b:=d) hd good with f|f
  · rw [f s (by omega) (by omega), f (s+1) (by omega) (by omega),
      f (s+2) (by omega) (by omega)] at ex
    omega
  · have x := f s (by omega) (by omega)
    have y := f (s+1) (by omega) (by omega)
    have z := f (s+2) (by omega) (by omega)
    omega

/-- Six nonzero triple residues in a single run are impossible
for a dyadic isometry of size at least 32. -/
theorem exact_six_impossible {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {s : ℕ} (sl : 2 ≤ s) (su : s+7 ≤ 2^m-2)
    (h : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
      ((¬ 3 ∣ b i + b (i+1) + b (i+2)) ↔ i=s ∨ i=s+1 ∨ i=s+2 ∨ i=s+3 ∨ i=s+4 ∨ i=s+5)) :
    False := by
  let p := 2^(m-1)
  have hn : 2^m=2*p := pow_succ_pred (by omega)
  by_cases le : s+4 ≤ p
  · exact six_half hm hb rfl sl le h
  · have hrb : ∀ i, 2 ≤ i → i+2 ≤ 2^m-2 →
        ((¬ 3 ∣ b (2^m-1+1-i) + b (2^m-1+1-(i+1)) + b (2^m-1+1-(i+2))) ↔
          i=2^m-s-7 ∨ i=2^m-s-7+1 ∨ i=2^m-s-7+2 ∨ i=2^m-s-7+3 ∨
          i=2^m-s-7+4 ∨ i=2^m-s-7+5) := by
      intro i il iu
      have v := h (2^m-(i+2)) (by omega) (by omega)
      rw [show 2^m-(i+2)+1 = 2^m-(i+1) by omega, show 2^m-(i+2)+2 = 2^m-i by omega] at v
      rw [show 2^m-1+1 = 2^m by omega]
      rw [Nat.dvd_iff_mod_eq_zero] at v ⊢
      omega
    exact six_half hm (iso_rev hb) (p:=p) rfl (s:=2^m-s-7) (by omega) (by omega) hrb

end InteriorPairs

namespace InteriorSmall

theorem two_lifts (x : ℕ) {r : ℕ} (hr : 0 < r) :
    x%(2*r) = x%r ∨ x%(2*r) = x%r+r := by
  have lift : x%(2*r)%r = x%r := Nat.mod_mod_of_dvd _ (dvd_mul_left r 2)
  have top := Nat.mod_lt x (by omega : 0 < 2*r)
  generalize x%(2*r) = u at lift top ⊢
  by_cases h : u < r
  · rw [Nat.mod_eq_of_lt h] at lift
    exact Or.inl lift
  rw [Nat.mod_eq_sub_mod (by omega : r ≤ u), Nat.mod_eq_of_lt (by omega : u-r < r)] at lift
  exact Or.inr (by omega)

theorem toggle_column {x y r : ℕ} (hr : 0 < r) :
    x%(2*r) = (y+r)%(2*r) ↔ x%r = y%r ∧ x%(2*r) ≠ y%(2*r) := by
  have ne : (y+r)%(2*r) ≠ y%(2*r) := by
    intro same
    have eq : y+r ≡ y+0 [MOD 2*r] := by rw [add_zero]; exact same
    have bad : r%(2*r) = 0%(2*r) := Nat.ModEq.add_left_cancel' y eq
    rw [Nat.mod_eq_of_lt (by omega : r < 2*r), Nat.zero_mod] at bad
    omega
  constructor
  · intro ha
    refine ⟨?_, ha.symm ▸ ne⟩
    have e := congrArg (fun z => z%r) ha
    simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left r 2), Nat.add_mod_right] at e
    exact e
  · rintro ⟨e, h⟩
    have f := two_lifts x hr
    have g := two_lifts y hr
    have k := two_lifts (y+r) hr
    rw [Nat.add_mod_right] at k
    generalize x%(2*r) = A at f h ⊢
    generalize y%(2*r) = B at g h ne
    generalize (y+r)%(2*r) = C at k ne ⊢
    omega

/-- At order 31 a known value at j determines the next value at i
modulo twice the largest power of two dividing i−j. The other member
of the column is then fixed. -/
theorem digit {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^5-1)) (Set.Icc 1 (2^5-1)) ∧
      ∀ j, 1 ≤ j → j < 5 → ∀ s t, 1 ≤ s → s ≤ 2^5-1 → 1 ≤ t → t ≤ 2^5-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    {i j r : ℕ} (hi : 1 ≤ i ∧ i < 16) (hj : 1 ≤ j ∧ j < 16)
    (hr : r=1 ∨ r=2 ∨ r=4 ∨ r=8) (addr : i%(2*r) = (j+r)%(2*r)) :
    ∃ k, k < 16/r ∧ (a j+r)%(2*r)+2*r*k = a i ∧ (a i+16)%32 = a (i+16) := by
  have ti : i ≤ 2^5-1 := by omega
  have tj : j ≤ 2^5-1 := by omega
  have iso (b : ℕ) (l : 1 ≤ b) (u : b < 5) :
      a i % 2^b = a j % 2^b ↔ i % 2^b = j % 2^b := iso_iff l u ha hi.1 ti hj.1 tj
  have h1 : a i % 2 = a j % 2 ↔ i % 2 = j % 2 := iso 1 le_rfl (by decide)
  have h2 : a i % 4 = a j % 4 ↔ i % 4 = j % 4 := iso 2 (by decide) (by decide)
  have h3 : a i % 8 = a j % 8 ↔ i % 8 = j % 8 := iso 3 (by decide) (by decide)
  have h4 : a i % 16 = a j % 16 ↔ i % 16 = j % 16 := iso 4 (by decide) (by decide)
  have rp : 0 < r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  have high : a i % (2*r) = a j % (2*r) ↔ i % (2*r) = j % (2*r) := by
    rcases hr with rfl|rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have low : a i % r = a j % r ↔ i % r = j % r := by
    rcases hr with rfl|rfl|rfl|rfl
    · exact iff_of_true ((Nat.mod_one _).trans (Nat.mod_one _).symm) ((Nat.mod_one _).trans (Nat.mod_one _).symm)
    · exact h1
    · exact h2
    · exact h3
  have corr : a i%(2*r) = (a j+r)%(2*r) :=
    (toggle_column rp).mpr ((and_congr low (not_congr high)).mpr ((toggle_column rp).mp addr))
  clear h1 h2 h3 h4 high low iso addr
  have bd := bmem ha.1 hi.1 ti
  have pair : a (i+16) % 16 = a i % 16 ∧ a i/16 + a (i+16)/16 = 1 ∧ a i/16 ≤ 1 :=
    (top_bit (m:=5) (by decide) ha hi.1 hi.2).2
  refine ⟨a i/(2*r), ?_, ?_, by clear hr corr; omega⟩
  · clear corr pair
    rcases hr with rfl|rfl|rfl|rfl <;> omega
  · rw [← corr, Nat.mod_add_div]

/-- Infer the arithmetic tests from the actual interval hypothesis. -/
theorem check_window {a : ℕ → ℕ}
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^5-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {d : ℕ} (s : ℕ) (hd : 2 ≤ d) (hl : 2 ≤ s ∧ s+d ≤ 31) :
    ((∑ i ∈ range d, a (s+i)) % d != 0) = true := by
  have v := h s (s+d-1) hl.1 (by omega) (by omega)
  rw [show s+d-1-s+1=d by omega, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, show s+d-1+1-s=d by omega, Nat.dvd_iff_mod_eq_zero] at v
  simpa using v

end InteriorSmall

namespace InteriorSmall

/- At order 31 orient the outputs by a₈=8. Traverse columns from 7
down to 1 and then from 15 down to 9, with their partners 16 later.
Only interior lengths 3, 5, 7 and the length-15 windows starting at
7, 9, 11 are needed. The kernel checks the finite part. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2400 in
theorem normalized_small {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^5-1)) (Set.Icc 1 (2^5-1)) ∧
      ∀ j, 1 ≤ j → j < 5 → ∀ s t, 1 ≤ s → s ≤ 2^5-1 → 1 ≤ t → t ≤ 2^5-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^5-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    (low : a 8 < 16) : ∀ i, 2 ≤ i → i ≤ 14 → a i < 16 := by
  let pick (r x : ℕ) (f : ℕ → ℕ → Bool) :=
    (List.range (16/r)).any fun k =>
      let v := (x+r)%(2*r)+2*r*k
      f v ((v+16)%32)
  let search (pick : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (x8 x16 x24 : ℕ) :=
    pick 1 x8 fun x7 x23 =>
    pick 2 x8 fun x6 x22 =>
    ((x6+x7+x8)%3 != 0) && (
    ((x22+x23+x24)%3 != 0) && (
    pick 2 x7 fun x5 x21 =>
    ((x5+x6+x7)%3 != 0) && (
    ((x21+x22+x23)%3 != 0) && (
    pick 4 x8 fun x4 x20 =>
    ((x4+x5+x6)%3 != 0) && (
    ((x20+x21+x22)%3 != 0) && (
    ((x4+x5+x6+x7+x8)%5 != 0) && (
    ((x20+x21+x22+x23+x24)%5 != 0) && (
    pick 4 x7 fun x3 x19 =>
    ((x3+x4+x5)%3 != 0) && (
    ((x19+x20+x21)%3 != 0) && (
    ((x3+x4+x5+x6+x7)%5 != 0) && (
    ((x19+x20+x21+x22+x23)%5 != 0) && (
    pick 4 x6 fun x2 x18 =>
    ((x2+x3+x4)%3 != 0) && (
    ((x18+x19+x20)%3 != 0) && (
    ((x2+x3+x4+x5+x6)%5 != 0) && (
    ((x18+x19+x20+x21+x22)%5 != 0) && (
    ((x2+x3+x4+x5+x6+x7+x8)%7 != 0) && (
    ((x18+x19+x20+x21+x22+x23+x24)%7 != 0) && (
    pick 4 x5 fun x1 x17 =>
    ((x16+x17+x18)%3 != 0) && (
    ((x17+x18+x19)%3 != 0) && (
    ((x16+x17+x18+x19+x20)%5 != 0) && (
    ((x17+x18+x19+x20+x21)%5 != 0) && (
    ((x16+x17+x18+x19+x20+x21+x22)%7 != 0) && (
    ((x17+x18+x19+x20+x21+x22+x23)%7 != 0) && (
    pick 8 x7 fun x15 x31 =>
    ((x15+x16+x17)%3 != 0) && (
    ((x15+x16+x17+x18+x19)%5 != 0) && (
    ((x15+x16+x17+x18+x19+x20+x21)%7 != 0) && (
    pick 8 x6 fun x14 x30 =>
    ((x14+x15+x16)%3 != 0) && (
    ((x14+x15+x16+x17+x18)%5 != 0) && (
    ((x14+x15+x16+x17+x18+x19+x20)%7 != 0) && (
    pick 8 x5 fun x13 x29 =>
    ((x13+x14+x15)%3 != 0) && (
    ((x13+x14+x15+x16+x17)%5 != 0) && (
    ((x13+x14+x15+x16+x17+x18+x19)%7 != 0) && (
    pick 8 x4 fun x12 x28 =>
    ((x12+x13+x14)%3 != 0) && (
    ((x28+x29+x30)%3 != 0) && (
    ((x12+x13+x14+x15+x16)%5 != 0) && (
    ((x12+x13+x14+x15+x16+x17+x18)%7 != 0) && (
    pick 8 x3 fun x11 x27 =>
    ((x11+x12+x13)%3 != 0) && (
    ((x27+x28+x29)%3 != 0) && (
    ((x11+x12+x13+x14+x15)%5 != 0) && (
    ((x11+x12+x13+x14+x15+x16+x17)%7 != 0) && (
    pick 8 x2 fun x10 x26 =>
    ((x10+x11+x12)%3 != 0) && (
    ((x26+x27+x28)%3 != 0) && (
    ((x10+x11+x12+x13+x14)%5 != 0) && (
    ((x26+x27+x28+x29+x30)%5 != 0) && (
    ((x10+x11+x12+x13+x14+x15+x16)%7 != 0) && (
    pick 8 x1 fun x9 x25 =>
    ((x7+x8+x9)%3 != 0) && (
    ((x8+x9+x10)%3 != 0) && (
    ((x9+x10+x11)%3 != 0) && (
    ((x23+x24+x25)%3 != 0) && (
    ((x24+x25+x26)%3 != 0) && (
    ((x25+x26+x27)%3 != 0) && (
    ((x5+x6+x7+x8+x9)%5 != 0) && (
    ((x6+x7+x8+x9+x10)%5 != 0) && (
    ((x7+x8+x9+x10+x11)%5 != 0) && (
    ((x8+x9+x10+x11+x12)%5 != 0) && (
    ((x9+x10+x11+x12+x13)%5 != 0) && (
    ((x21+x22+x23+x24+x25)%5 != 0) && (
    ((x22+x23+x24+x25+x26)%5 != 0) && (
    ((x23+x24+x25+x26+x27)%5 != 0) && (
    ((x24+x25+x26+x27+x28)%5 != 0) && (
    ((x25+x26+x27+x28+x29)%5 != 0) && (
    ((x3+x4+x5+x6+x7+x8+x9)%7 != 0) && (
    ((x4+x5+x6+x7+x8+x9+x10)%7 != 0) && (
    ((x5+x6+x7+x8+x9+x10+x11)%7 != 0) && (
    ((x6+x7+x8+x9+x10+x11+x12)%7 != 0) && (
    ((x7+x8+x9+x10+x11+x12+x13)%7 != 0) && (
    ((x8+x9+x10+x11+x12+x13+x14)%7 != 0) && (
    ((x9+x10+x11+x12+x13+x14+x15)%7 != 0) && (
    ((x19+x20+x21+x22+x23+x24+x25)%7 != 0) && (
    ((x20+x21+x22+x23+x24+x25+x26)%7 != 0) && (
    ((x21+x22+x23+x24+x25+x26+x27)%7 != 0) && (
    ((x22+x23+x24+x25+x26+x27+x28)%7 != 0) && (
    ((x23+x24+x25+x26+x27+x28+x29)%7 != 0) && (
    ((x24+x25+x26+x27+x28+x29+x30)%7 != 0) && (
    ((x7+x8+x9+x10+x11+x12+x13+x14+x15+x16+x17+x18+x19+x20+x21)%15 != 0) && (
    ((x9+x10+x11+x12+x13+x14+x15+x16+x17+x18+x19+x20+x21+x22+x23)%15 != 0) && (
    ((x11+x12+x13+x14+x15+x16+x17+x18+x19+x20+x21+x22+x23+x24+x25)%15 != 0) && (
    (decide (16 ≤ x2) || decide (16 ≤ x3) || decide (16 ≤ x4) || decide (16 ≤ x5) || decide (16 ≤ x6) || decide (16 ≤ x7) || decide (16 ≤ x9) || decide (16 ≤ x10) || decide (16 ≤ x11) || decide (16 ≤ x12) || decide (16 ≤ x13) || decide (16 ≤ x14))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have run : search pick 8 16 24 = false := by decide +kernel
  have anchor : a 8 = 8 := by
    have half : a 8 % 16 = 8 := a_half (m:=4) (by decide)
      (isIso_bar (m:=5) (by decide) ha)
    omega
  have mid : a 16 = 16 := a_half (m:=5) (by decide) ha
  have top : a 24 = 24 := by
    have v : a 24 % 16 = a 8 % 16 ∧ a 8/16+a 24/16 = 1 ∧ a 8/16 ≤ 1 :=
      (top_bit (m:=5) (by decide) ha (t:=8) (by decide) (by decide)).2
    omega
  have take_digit {i j r : ℕ} (hi : 1 ≤ i ∧ i < 16) (hj : 1 ≤ j ∧ j < 16)
      (hr : r=1 ∨ r=2 ∨ r=4 ∨ r=8) (hij : i%(2*r) = (j+r)%(2*r))
      {f : ℕ → ℕ → Bool} (rest : f (a i) (a (i+16)) = true) : pick r (a j) f = true := by
    obtain ⟨k, hk, hv, hv'⟩ := digit ha hi hj hr hij
    unfold pick
    rw [List.any_eq_true]
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    rw [hv]
    dsimp only
    rw [hv']
    exact rest
  have both {A B : Bool} (hA : A = true) (hB : B = true) : (A && B) = true := by
    rw [hA, hB]
    rfl
  have win3 (s : ℕ) (hs : 2 ≤ s ∧ s+3 ≤ 31) :
      ((a s+a (s+1)+a (s+2))%3 != 0) = true := by
    simpa only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero]
      using check_window h s (d:=3) (by decide) hs
  have win5 (s : ℕ) (hs : 2 ≤ s ∧ s+5 ≤ 31) :
      ((a s+a (s+1)+a (s+2)+a (s+3)+a (s+4))%5 != 0) = true := by
    simpa only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero]
      using check_window h s (d:=5) (by decide) hs
  have win7 (s : ℕ) (hs : 2 ≤ s ∧ s+7 ≤ 31) :
      ((a s+a (s+1)+a (s+2)+a (s+3)+a (s+4)+a (s+5)+a (s+6))%7 != 0) = true := by
    simpa only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero]
      using check_window h s (d:=7) (by decide) hs
  have win15 (s : ℕ) (hs : 2 ≤ s ∧ s+15 ≤ 31) :
      ((a s+a (s+1)+a (s+2)+a (s+3)+a (s+4)+a (s+5)+a (s+6)+a (s+7)+a (s+8)+a (s+9)+a (s+10)+a (s+11)+a (s+12)+a (s+13)+a (s+14))%15 != 0) = true := by
    simpa only [sum_range_succ, range_zero, sum_empty, Nat.zero_add, Nat.add_zero]
      using check_window h s (d:=15) (by decide) hs
  intro i l u
  by_contra bad
  have pos : 16 ≤ a i := Nat.le_of_not_gt bad
  suffices pass : search pick (a 8) (a 16) (a 24) = true by
    rw [anchor, mid, top, run] at pass
    contradiction
  have all (P : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool)
      (take_digit : ∀ {i j r : ℕ}, 1 ≤ i ∧ i < 16 → 1 ≤ j ∧ j < 16 →
        (r=1 ∨ r=2 ∨ r=4 ∨ r=8) → i%(2*r) = (j+r)%(2*r) →
        ∀ {f : ℕ → ℕ → Bool}, f (a i) (a (i+16)) = true → P r (a j) f = true) :
      search P (a 8) (a 16) (a 24) = true := by
    unfold search
    apply take_digit (i:=7) (j:=8) (r:=1) (by decide) (by decide) (by decide) (by decide)
    apply take_digit (i:=6) (j:=8) (r:=2) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 6 (by decide)) ?_
    refine both (win3 22 (by decide)) ?_
    apply take_digit (i:=5) (j:=7) (r:=2) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 5 (by decide)) ?_
    refine both (win3 21 (by decide)) ?_
    apply take_digit (i:=4) (j:=8) (r:=4) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 4 (by decide)) ?_
    refine both (win3 20 (by decide)) ?_
    refine both (win5 4 (by decide)) ?_
    refine both (win5 20 (by decide)) ?_
    apply take_digit (i:=3) (j:=7) (r:=4) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 3 (by decide)) ?_
    refine both (win3 19 (by decide)) ?_
    refine both (win5 3 (by decide)) ?_
    refine both (win5 19 (by decide)) ?_
    apply take_digit (i:=2) (j:=6) (r:=4) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 2 (by decide)) ?_
    refine both (win3 18 (by decide)) ?_
    refine both (win5 2 (by decide)) ?_
    refine both (win5 18 (by decide)) ?_
    refine both (win7 2 (by decide)) ?_
    refine both (win7 18 (by decide)) ?_
    apply take_digit (i:=1) (j:=5) (r:=4) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 16 (by decide)) ?_
    refine both (win3 17 (by decide)) ?_
    refine both (win5 16 (by decide)) ?_
    refine both (win5 17 (by decide)) ?_
    refine both (win7 16 (by decide)) ?_
    refine both (win7 17 (by decide)) ?_
    apply take_digit (i:=15) (j:=7) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 15 (by decide)) ?_
    refine both (win5 15 (by decide)) ?_
    refine both (win7 15 (by decide)) ?_
    apply take_digit (i:=14) (j:=6) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 14 (by decide)) ?_
    refine both (win5 14 (by decide)) ?_
    refine both (win7 14 (by decide)) ?_
    apply take_digit (i:=13) (j:=5) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 13 (by decide)) ?_
    refine both (win5 13 (by decide)) ?_
    refine both (win7 13 (by decide)) ?_
    apply take_digit (i:=12) (j:=4) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 12 (by decide)) ?_
    refine both (win3 28 (by decide)) ?_
    refine both (win5 12 (by decide)) ?_
    refine both (win7 12 (by decide)) ?_
    apply take_digit (i:=11) (j:=3) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 11 (by decide)) ?_
    refine both (win3 27 (by decide)) ?_
    refine both (win5 11 (by decide)) ?_
    refine both (win7 11 (by decide)) ?_
    apply take_digit (i:=10) (j:=2) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 10 (by decide)) ?_
    refine both (win3 26 (by decide)) ?_
    refine both (win5 10 (by decide)) ?_
    refine both (win5 26 (by decide)) ?_
    refine both (win7 10 (by decide)) ?_
    apply take_digit (i:=9) (j:=1) (r:=8) (by decide) (by decide) (by decide) (by decide)
    refine both (win3 7 (by decide)) ?_
    refine both (win3 8 (by decide)) ?_
    refine both (win3 9 (by decide)) ?_
    refine both (win3 23 (by decide)) ?_
    refine both (win3 24 (by decide)) ?_
    refine both (win3 25 (by decide)) ?_
    refine both (win5 5 (by decide)) ?_
    refine both (win5 6 (by decide)) ?_
    refine both (win5 7 (by decide)) ?_
    refine both (win5 8 (by decide)) ?_
    refine both (win5 9 (by decide)) ?_
    refine both (win5 21 (by decide)) ?_
    refine both (win5 22 (by decide)) ?_
    refine both (win5 23 (by decide)) ?_
    refine both (win5 24 (by decide)) ?_
    refine both (win5 25 (by decide)) ?_
    refine both (win7 3 (by decide)) ?_
    refine both (win7 4 (by decide)) ?_
    refine both (win7 5 (by decide)) ?_
    refine both (win7 6 (by decide)) ?_
    refine both (win7 7 (by decide)) ?_
    refine both (win7 8 (by decide)) ?_
    refine both (win7 9 (by decide)) ?_
    refine both (win7 19 (by decide)) ?_
    refine both (win7 20 (by decide)) ?_
    refine both (win7 21 (by decide)) ?_
    refine both (win7 22 (by decide)) ?_
    refine both (win7 23 (by decide)) ?_
    refine both (win7 24 (by decide)) ?_
    refine both (win15 7 (by decide)) ?_
    refine both (win15 9 (by decide)) ?_
    refine both (win15 11 (by decide)) ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    interval_cases i <;> omega
  exact all pick @take_digit

end InteriorSmall

namespace InteriorPairs

/-- If the two outer triples are clean in both rows, so are the
middle triples together, or neither is. Compare their two slopes. -/
theorem middle_equiv {b : ℕ → ℕ} {p i : ℕ}
    (pair : ∀ k, i ≤ k → k ≤ i+4 → b k = b (k+p)+p ∨ b (k+p) = b k+p)
    (clean : ∀ k, k=i ∨ k=i+2 →
      3 ∣ b k + b (k+1) + b (k+2) ∧ 3 ∣ b (k+p) + b (k+p+1) + b (k+p+2)) :
    3 ∣ b (i+1) + b (i+1+1) + b (i+1+2) ↔
      3 ∣ b (i+1+p) + b (i+1+p+1) + b (i+1+p+2) := by
  have slopes (k : ℕ) (hk : k=i ∨ k=i+2) :
      (b (k+1) + 2*b k)%3 = (b (k+p+1) + 2*b (k+p))%3 := by
    have a := clean k hk
    apply translated_slope a.1 a.2
    · exact pair k (by omega) (by omega)
    · rw [show k+p+1=k+1+p by omega]
      exact pair (k+1) (by omega) (by omega)
    · rw [show k+p+2=k+2+p by omega]
      exact pair (k+2) (by omega) (by omega)
  have edge := slopes i (Or.inl rfl)
  have outer := clean i (Or.inl rfl)
  rw [(slope_three_iff b i).mp outer.1,
    (slope_three_iff b (i+p)).mp outer.2] at edge
  have other := slopes (i+2) (Or.inr rfl)
  rw [show i+2+p=i+p+2 by omega] at other
  rw [show i+1+p=i+p+1 by omega, slope_three_iff, slope_three_iff]
  exact iff_of_eq (congrArg₂ Eq edge other)

end InteriorPairs

namespace InteriorPairs

/-- Once two neighbouring starts have been found, the bounded-gap
condition for such pairs fills in the interval to any later start. -/
theorem fill_right {P : ℕ → Prop} {q : ℕ}
    (stop : ∀ s t, 2 ≤ s → s+3 ≤ t → t+2 ≤ q-2 →
      P s → P (s+1) → ¬ P (s+2) → (∀ i, s+1 < i → i < t → ¬ P i) → ¬ P t)
    {x j : ℕ} (lx : 2 ≤ x) (px : P x) (px1 : P (x+1)) (pj : P j) (ju : j+2 ≤ q-2) :
    ∀ k, x ≤ k → k ≤ j → P k := by
  have step (i : ℕ) (il : 2 ≤ i) (ij : i+2 ≤ j) (pi : P i) (pi1 : P (i+1)) :
      P (i+2) := by
    by_contra bad
    have forbid (t : ℕ) : i+2 ≤ t → t ≤ j → ¬ P t := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro lo hi
        by_cases e : t = i+2
        · exact e ▸ bad
        exact stop i t il (by omega) (by omega) pi pi1 bad (fun k a b => ih k b a (by omega))
    exact forbid j ij le_rfl pj
  have pair (k : ℕ) (l : x ≤ k) (u : k ≤ j) : P k ∧ (k < j → P (k+1)) := by
    induction k, l using Nat.le_induction with
    | base => exact ⟨px, fun _ => px1⟩
    | succ k lo ih =>
      obtain ⟨p, pn⟩ := ih (by omega)
      exact ⟨pn u, fun h => step k (by omega) h p (pn u)⟩
  exact fun k l u => (pair k l u).1

end InteriorPairs

namespace InteriorBits

theorem unit_parity {v : ℕ → ℤ} {l u : ℕ} (h : ∀ i, l ≤ i → i ≤ u → Odd (v i)) :
    (∑ k ∈ Icc l u, v k) % 2 = (↑(u+1-l : ℕ) : ℤ) % 2 := by
  have e : ∑ k ∈ Icc l u, v k = ∑ k ∈ Icc l u, (2*(v k / 2) + 1) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    obtain ⟨j,hj⟩ := h k a b
    omega
  rw [e, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  omega

theorem safe_ne {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {l u : ℕ} (ll : 2 ≤ l) (le : l < u) (uu : u ≤ 4*r-2) (o : Odd (u-l+1)) (c : ℤ) :
    ∑ k ∈ Icc l u, (s k - c) ≠ 0 := by
  intro eq
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, show u+1-l = u-l+1 by omega] at eq
  exact safe l u ll le uu o ⟨c, sub_eq_zero.mp eq⟩

theorem sign_left {v : ℕ → ℤ} {l u : ℕ} (le : l ≤ u)
    (units : ∀ i, l < i → i ≤ u → v i = -1 ∨ v i = 1)
    (nonzero : ∀ i, l ≤ i → i ≤ u → ∑ k ∈ Icc l i, v k ≠ 0) :
    (0 < v l → 0 < ∑ k ∈ Icc l u, v k) ∧ (v l < 0 → ∑ k ∈ Icc l u, v k < 0) := by
  have sign (i : ℕ) (li : l ≤ i) (iu : i ≤ u) :
      (0 < ∑ k ∈ Icc l i, v k) ↔ 0 < v l := by
    induction i, li using Nat.le_induction with
    | base => simp
    | succ i li ih =>
      have a := nonzero i li (by omega)
      have b := nonzero (i+1) (by omega) iu
      have c := units (i+1) (by omega) iu
      have e : ∑ k ∈ Icc l (i+1), v k = (∑ k ∈ Icc l i, v k) + v (i+1) := by
        rw [sum_Icc_split v (m:=i) (by omega) (by omega), Icc_self, sum_singleton]
      have t := ih (by omega)
      omega
  have := nonzero u le le_rfl
  have z := sign u le le_rfl
  omega

theorem sign_right {v : ℕ → ℤ} {l u : ℕ} (le : l ≤ u)
    (units : ∀ i, l ≤ i → i < u → v i = -1 ∨ v i = 1)
    (nonzero : ∀ i, l ≤ i → i ≤ u → ∑ k ∈ Icc i u, v k ≠ 0) :
    (0 < v u → 0 < ∑ k ∈ Icc l u, v k) ∧ (v u < 0 → ∑ k ∈ Icc l u, v k < 0) := by
  have sign (i : ℕ) (li : l ≤ i) (iu : i ≤ u) :
      (0 < ∑ k ∈ Icc i u, v k) ↔ 0 < ∑ k ∈ Icc l u, v k := by
    induction i, li using Nat.le_induction with
    | base => rfl
    | succ i li ih =>
      have a := nonzero i li (by omega)
      have b := nonzero (i+1) (by omega) iu
      have c := units i li iu
      have e : ∑ k ∈ Icc i u, v k = v i + ∑ k ∈ Icc (i+1) u, v k := by
        rw [sum_Icc_split v (m:=i) (by omega) (by omega), Icc_self, sum_singleton]
      have t := ih (by omega)
      omega
  have := nonzero l le_rfl le
  have z := sign u le le_rfl
  rw [Icc_self, sum_singleton] at z
  omega

theorem safe_left {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {l u : ℕ} {c : ℤ} (ll : 3 ≤ l) (le : l ≤ u) (uu : u ≤ 4*r-2)
    (zero : s (l-1) = c) (odd : Odd (s l - c))
    (units : ∀ i, l < i → i ≤ u → s i - c = -1 ∨ s i - c = 1) :
    (0 < s l - c → 0 < ∑ k ∈ Icc l u, (s k - c)) ∧
    (s l - c < 0 → ∑ k ∈ Icc l u, (s k - c) < 0) := by
  apply sign_left (v:=fun k => s k - c) le units
  intro i li iu eq
  have parity := unit_parity (v:=fun k => s k - c) (l:=l) (u:=i) (by
    intro j jl ji
    rcases eq_or_lt_of_le jl with e|e
    · subst j; exact odd
    rcases units j e (by omega) with h|h
    · exact ⟨-1, by omega⟩
    · exact ⟨0, by omega⟩)
  rw [eq] at parity
  apply safe_ne safe (l:=l-1) (u:=i) (by omega) (by omega) (by omega)
    (Nat.odd_iff.mpr (by omega)) c
  rw [sum_Icc_split _ (m:=l-1) (by omega) (by omega), Icc_self, sum_singleton,
    show l-1+1=l by omega, eq, zero, sub_self, add_zero]

theorem safe_right {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {l u : ℕ} {c : ℤ} (ll : 2 ≤ l) (le : l ≤ u) (uu : u+1 ≤ 4*r-2)
    (zero : s (u+1) = c) (odd : Odd (s u - c))
    (units : ∀ i, l ≤ i → i < u → s i - c = -1 ∨ s i - c = 1) :
    (0 < s u - c → 0 < ∑ k ∈ Icc l u, (s k - c)) ∧
    (s u - c < 0 → ∑ k ∈ Icc l u, (s k - c) < 0) := by
  apply sign_right (v:=fun k => s k - c) le units
  intro i li iu eq
  have parity := unit_parity (v:=fun k => s k - c) (l:=i) (u:=u) (by
    intro j ij ju
    rcases eq_or_lt_of_le ju with e|e
    · subst j; exact odd
    rcases units j (by omega) e with h|h
    · exact ⟨-1, by omega⟩
    · exact ⟨0, by omega⟩)
  rw [eq] at parity
  apply safe_ne safe (l:=i) (u:=u+1) (by omega) (by omega) uu
    (Nat.odd_iff.mpr (by omega)) c
  rw [sum_Icc_split _ (m:=u) (by omega) (by omega), Icc_self, sum_singleton,
    eq, zero, sub_self, add_zero]
end InteriorBits

open InteriorPairs
open InteriorIdentity

namespace InteriorBits

/-- A projection fixed two levels down admits a four-row description.
The two free bits give one common transposition bit f and independent
upper bits A,B. The displacement in units of r is the signed word s. -/
theorem data_of_identity {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    {r : ℕ} (er : r = 2^(m-2)) (flat : ∀ i, 1 ≤ i → i < r → a i % r = i) :
    ∃ f A B s : ℕ → ℤ,
      (∀ i, i < r → f i = 0 ∨ f i = 1) ∧
      (∀ i, i < r → A i = 0 ∨ A i = 1) ∧
      (∀ i, i < r → B i = 0 ∨ B i = 1) ∧
      f 0 = 0 ∧ A 0 = 0 ∧
      (∀ i, i < r → s i = f i + 2*A i) ∧
      (∀ i, i < r → s (r+i) = -f i + 2*B i) ∧
      (∀ i, i < r → s (2*r+i) = f i - 2*A i) ∧
      (∀ i, i < r → s (3*r+i) = -f i - 2*B i) ∧
      ∀ i, 1 ≤ i → i < 4*r → (a i : ℤ) = i + (r:ℤ)*s i := by
  have hr : 16 ≤ r := er ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-2)
  have eq : 2*r = 2^(m-1) := by rw [er]; exact (pow_succ_pred (by omega : 1 ≤ m-1)).symm
  let f (i : ℕ) : ℤ := if i = 0 ∨ a i % (2*r) = i then 0 else 1
  let A (i : ℕ) : ℤ := if i = 0 then 0 else ↑(a i / (2*r))
  let B (i : ℕ) : ℤ := ↑(a (r+i) / (2*r))
  let s (t : ℕ) : ℤ := if t < r then f t + 2*A t else if t < 2*r then
    -f (t-r) + 2*B (t-r) else if t < 3*r then f (t-2*r) - 2*A (t-2*r)
    else -f (t-3*r) - 2*B (t-3*r)
  have s0 (i : ℕ) (hi : i < r) : s i = f i + 2*A i := by simp [s,hi]
  have s1 (i : ℕ) (hi : i < r) : s (r+i) = -f i + 2*B i := by
    simp [s, show ¬ r+i < r by omega, show r+i < 2*r by omega]
  have s2 (i : ℕ) (hi : i < r) : s (2*r+i) = f i - 2*A i := by
    simp [s, show ¬ 2*r+i < r by omega, show ¬ 2*r+i < 2*r by omega, show 2*r+i < 3*r by omega]
  have s3 (i : ℕ) (hi : i < r) : s (3*r+i) = -f i - 2*B i := by
    simp [s, show ¬ 3*r+i < r by omega, show ¬ 3*r+i < 2*r by omega,
      show ¬ 3*r+i < 3*r by omega]
  have bit (i : ℕ) (il : 1 ≤ i) (iu : i < 2*r) : a i / (2*r) ≤ 1 := by
    rw [eq] at iu ⊢
    exact (top_bit (by omega) ha il iu).2.2.2
  refine ⟨f,A,B,s,?_,?_,?_,by simp [f],by simp [A],s0,s1,s2,s3,?_⟩
  · intro i _
    unfold f
    split <;> simp
  · intro i hi
    by_cases e : i=0
    · simp [A,e]
    simp only [A, if_neg e]
    have := bit i (by omega) (by omega)
    exact (show ∀ n : ℕ, n ≤ 1 → (n:ℤ)=0 ∨ (n:ℤ)=1 by intro n hn; omega) _ this
  · intro i hi
    unfold B
    have := bit (r+i) (by omega) (by omega)
    exact (show ∀ n : ℕ, n ≤ 1 → (n:ℤ)=0 ∨ (n:ℤ)=1 by intro n hn; omega) _ this
  have pair (t : ℕ) (lo : 1 ≤ t) (hi : t < 2*r) :
      (a t : ℤ) = ↑(a t % (2*r)) + 2*(r:ℤ)*↑(a t / (2*r)) ∧
      (a (2*r+t) : ℤ) = ↑(a t % (2*r)) + 2*(r:ℤ)*(1-↑(a t / (2*r))) := by
    have bt := top_bit (by omega) ha lo (hi.trans_eq eq)
    rw [← eq, Nat.add_comm t] at bt
    have p (j : ℕ) : (a j : ℤ) = ↑(a j % (2*r)) + 2*(r:ℤ)*↑(a j / (2*r)) := by
      exact_mod_cast (Nat.mod_add_div (a j) (2*r)).symm
    refine ⟨p t, ?_⟩
    have d : (↑(a (2*r+t)/(2*r)) : ℤ) = 1-↑(a t/(2*r)) := by omega
    rw [p (2*r+t), bt.2.1, d]
  have bar := isIso_bar (by omega) ha
  have low (i : ℕ) (il : 1 ≤ i) (iu : i < r) :
      (↑(a i % (2*r)) : ℤ) = i + (r:ℤ)*f i ∧
      (↑(a (r+i) % (2*r)) : ℤ) = r + (i:ℤ) - (r:ℤ)*f i := by
    have p := pair_values (by omega) bar er il iu
    rw [← eq, Nat.mod_mod_of_dvd _ (dvd_mul_left r 2), flat i il iu, add_comm i r] at p
    rcases p with h|h
    · simp [f,h.1,h.2]
    · simp [f,h.1,h.2, show i ≠ 0 by omega]
      omega
  have up (i : ℕ) (iu : i < r) :
      (↑(a (r+i) % (2*r)) : ℤ) = r + (i:ℤ) - (r:ℤ)*f i := by
    rcases Nat.eq_zero_or_pos i with e|e
    · subst i
      have mid := a_half (by omega) bar
      rw [← eq, show m-1-1=m-2 by omega, ← er] at mid
      simp [f, mid]
    exact (low i e iu).2
  intro t tl tu
  by_cases h₀ : t < r
  · rw [s0 _ h₀, (pair t tl (by omega)).1, (low t tl h₀).1, show A t = ↑(a t / (2*r)) by
      simp [A,show t ≠ 0 by omega]]
    ring
  by_cases h₁ : t < 2*r
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ t)
    rw [s1 _ (by omega), (pair (r+i) (by omega) h₁).1, up i (by omega)]
    unfold B
    push_cast
    ring
  by_cases h₂ : t < 3*r
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*r ≤ t)
    rw [s2 _ (by omega)]
    rcases Nat.eq_zero_or_pos i with e|e
    · subst i
      have mid := a_half (by omega) ha
      rw [← eq] at mid
      simp [mid, f, A]
    rw [(pair i e (by omega)).2, (low i e (by omega)).1, show A i = ↑(a i / (2*r)) by
      simp [A,show i ≠ 0 by omega]]
    push_cast
    ring
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3*r ≤ t)
  have p := (pair (r+i) (by omega) (by omega)).2
  rw [show 2*r+(r+i) = 3*r+i by omega] at p
  rw [s3 _ (by omega), p, up i (by omega)]
  unfold B
  push_cast
  ring

end InteriorBits

open InteriorIdentity

namespace InteriorBits

/-- An odd interval has integral mean in the index sequence. The signed
displacements therefore cannot sum to a multiple of the length. -/
theorem safe_rows {r : ℕ} {a : ℕ → ℕ} {s : ℕ → ℤ}
    (h : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → ¬ (u-l+1) ∣ ∑ i ∈ Icc l u, a i)
    (rep : ∀ i, 1 ≤ i → i < 4*r → (a i : ℤ) = i + (r:ℤ)*s i) :
    ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i := by
  intro l u ll lu uu o bad
  apply h l u ll lu uu
  have d := identity_mean (j:=l-1) (u:=u) (by omega)
    (by have := Nat.odd_iff.mp o; omega)
  rw [show l-1+1=l by omega, show u-(l-1)=u-l+1 by omega] at d
  have use : (↑(u-l+1 : ℕ) : ℤ) ∣ ↑(∑ i ∈ Icc l u, a i) := by
    have add : ∑ i ∈ Icc l u, (a i : ℤ) =
        ∑ i ∈ Icc l u, ((i:ℤ) + (r:ℤ)*s i) :=
      sum_congr rfl (fun i hi => rep i (by have := mem_Icc.mp hi; omega)
        (by have := mem_Icc.mp hi; omega))
    rw [Nat.cast_sum, add, sum_add_distrib, ← mul_sum]
    have ind : (↑(u-l+1 : ℕ) : ℤ) ∣ ↑(∑ i ∈ Icc l u, i) := by exact_mod_cast d
    rw [Nat.cast_sum] at ind
    exact dvd_add ind (dvd_mul_of_dvd_right bad _)
  exact_mod_cast use

/-- Restrict the global test to one row. -/
theorem row_safe {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {l u : ℕ} (le : l < u) (o : Odd (u-l+1))
    (d : ℕ) (lo : 2 ≤ d+l) (hi : d+u ≤ 4*r-2) :
    ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s (d+i) := by
  have e := safe (l+d) (u+d) (by omega) (by omega) (by omega) (by
    rw [show u+d-(l+d)=u-l by omega]
    exact o)
  rw [show u+d-(l+d)=u-l by omega, ← Finset.map_add_right_Icc, Finset.sum_map] at e
  simp only [add_comm d]
  exact e

theorem pair_first {r : ℕ} (hr : 16 ≤ r) {f A s : ℕ → ℤ}
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i) :
    ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ r-1 → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*A i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*A i)) := by
  intro l u ll lu uu o
  constructor
  · have eq : ∑ i ∈ Icc l u, s i = ∑ i ∈ Icc l u, (f i + 2*A i) :=
      sum_congr rfl (fun i hi => s0 i (by have := mem_Icc.mp hi; omega))
    rw [← eq]
    exact safe l u ll lu (by omega) o
  · have eq : ∑ i ∈ Icc l u, s (2*r+i) = ∑ i ∈ Icc l u, (f i - 2*A i) :=
      sum_congr rfl (fun i hi => s2 i (by have := mem_Icc.mp hi; omega))
    rw [← eq]
    exact row_safe safe lu o _ (by omega) (by omega)

theorem pair_second {r : ℕ} (hr : 16 ≤ r) {f B s : ℕ → ℤ}
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i) :
    ∀ l u : ℕ, 0 ≤ l → l < u → u ≤ r-2 → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*B i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*B i)) := by
  intro l u _ lu uu o
  constructor
  · have eq : ∑ i ∈ Icc l u, s (3*r+i) = -∑ i ∈ Icc l u, (f i + 2*B i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      rw [s3 _ (by have := mem_Icc.mp hi; omega)]
      ring
    have e := row_safe safe lu o (3*r) (by omega) (by omega)
    rwa [eq, dvd_neg] at e
  · have eq : ∑ i ∈ Icc l u, s (r+i) = -∑ i ∈ Icc l u, (f i - 2*B i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      rw [s1 _ (by have := mem_Icc.mp hi; omega)]
      ring
    have e := row_safe safe lu o r (by omega) (by omega)
    rwa [eq, dvd_neg] at e

end InteriorBits

namespace InteriorBits

theorem row_first (g : ℕ → ℤ) {l u : ℕ} (h : l ≤ u) :
    ∑ i ∈ Icc l u, g i = g l + ∑ i ∈ Icc (l+1) u, g i := by
  rw [OMA.R_good_permutations_composite_mersenne_R1_H3_R1.sum_Icc_split g (m:=l)
    (by omega) h, Icc_self, sum_singleton]

theorem row_last (g : ℕ → ℤ) {l u : ℕ} (h : l ≤ u+1) :
    ∑ i ∈ Icc l (u+1), g i = (∑ i ∈ Icc l u, g i) + g (u+1) := by
  rw [OMA.R_good_permutations_composite_mersenne_R1_H3_R1.sum_Icc_split g (m:=u)
    h (by omega), Icc_self, sum_singleton]

theorem row_test {f C : ℕ → ℤ} {lo hi : ℕ}
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {l u : ℕ} (ll : lo ≤ l) (lt : l < u) (uu : u ≤ hi) (odd : Odd (u-l+1)) :
    (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ (∑ i ∈ Icc l u, f i) + 2 * ∑ i ∈ Icc l u, C i) ∧
    (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ (∑ i ∈ Icc l u, f i) - 2 * ∑ i ∈ Icc l u, C i) := by
  have v := pair l u ll lt uu odd
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum] at v
  exact v

theorem row_three (g : ℕ → ℤ) (i : ℕ) :
    ∑ t ∈ Icc i (i+2), g t = g i + g (i+1) + g (i+2) := by
  rw [show i+2=i+1+1 by rfl, row_last g (by omega), row_last g (by omega),
    Icc_self, sum_singleton]

/-- On a horizontal triple exactly one of the two bit words is constant. -/
theorem horizontal_three {f C : ℕ → ℤ} {lo hi : ℕ}
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {i : ℕ} (l : lo ≤ i) (u : i+2 ≤ hi) :
    (f i=f (i+1) ∧ f (i+1)=f (i+2)) ↔ ¬ (C i=C (i+1) ∧ C (i+1)=C (i+2)) := by
  have v := row_test pair l (by omega : i < i+2) u ⟨1, by omega⟩
  rw [row_three f, row_three C, show (↑(i+2-i+1 : ℕ) : ℤ) = 3 by omega] at v
  have const (g : ℕ → ℤ) (bg : ∀ j, lo ≤ j → j ≤ hi → g j=0 ∨ g j=1) :
      (g i=g (i+1) ∧ g (i+1)=g (i+2)) ↔ 3 ∣ g i + g (i+1) + g (i+2) := by
    have x := bg i l (by omega)
    have y := bg (i+1) (by omega) (by omega)
    have z := bg (i+2) (by omega) u
    omega
  have bound (g : ℕ → ℤ) (bg : ∀ j, lo ≤ j → j ≤ hi → g j=0 ∨ g j=1) :
      0 ≤ g i + g (i+1) + g (i+2) ∧ g i + g (i+1) + g (i+2) ≤ 3 := by
    have x := bg i l (by omega)
    have y := bg (i+1) (by omega) (by omega)
    have z := bg (i+2) (by omega) u
    omega
  have check (x y : ℤ) (a : 0 ≤ x ∧ x ≤ 3) (b : 0 ≤ y ∧ y ≤ 3) :
      (¬ 3 ∣ x+2*y) ∧ (¬ 3 ∣ x-2*y) → (3 ∣ x ↔ ¬ 3 ∣ y) := by
    obtain ⟨xl, xu⟩ := a
    obtain ⟨yl, yu⟩ := b
    interval_cases x <;> interval_cases y <;> decide
  rw [const f bf, const C bc]
  exact check _ _ (bound f bf) (bound C bc) v

/-- A zero sum of the signed second bits on a constant run gives
an even length. Adjoining the opposite first bit then violates one
of the two odd-block tests, independently of the adjoining second bit. -/
theorem row_arithmetic {n : ℕ} {F T x y : ℤ} (bx : x=0 ∨ x=1) (by' : y=0 ∨ y=1)
    (one : F=(n:ℤ)*(1-x)) (two : 2*T=n)
    (test : Odd (n+1) → (¬ (↑(n+1 : ℕ) : ℤ) ∣ (x+F) + 2*(y+T)) ∧
      (¬ (↑(n+1 : ℕ) : ℤ) ∣ (x+F) - 2*(y+T))) : False := by
  obtain ⟨plus, minus⟩ := test ⟨n/2, by omega⟩
  rcases bx with rfl|rfl
  · rw [sub_zero, mul_one] at one
    rcases by' with rfl|rfl
    · exact minus ⟨0, by omega⟩
    · exact plus ⟨2, by omega⟩
  · rw [sub_self, mul_zero] at one
    rcases by' with rfl|rfl
    · exact plus ⟨1, by omega⟩
    · exact minus ⟨-1, by omega⟩

/-- Either orientation of a constant interval next to a transition. -/
theorem row_nonzero {f C : ℕ → ℤ} {lo hi : ℕ}
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {l u t : ℕ} (ll : lo ≤ l) (le : l ≤ u) (uu : u ≤ hi) (tl : lo ≤ t) (tu : t ≤ hi)
    (next : t+1=l ∨ u+1=t) (diff : ∀ i, l ≤ i → i ≤ u → f i ≠ f t) :
    ∑ i ∈ Icc l u, (2*C i - 1) ≠ 0 := by
  intro zero
  have card : #(Icc l u) = u-l+1 := by rw [Nat.card_Icc]; omega
  have count : ∑ i ∈ Icc l u, f i = (↑(u-l+1 : ℕ) : ℤ)*(1-f t) := by
    calc
      _ = ∑ _i ∈ Icc l u, (1-f t) := by
        refine sum_congr rfl ?_
        intro i h
        obtain ⟨il, iu⟩ := mem_Icc.mp h
        have x := bf i (by omega) (by omega)
        have y := bf t tl tu
        have z := diff i il iu
        omega
      _ = _ := by rw [sum_const, card, nsmul_eq_mul]
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, card, nsmul_eq_mul, mul_one] at zero
  refine row_arithmetic (bf t tl tu) (bc t tl tu) count
    (sub_eq_zero.mp zero) ?_
  intro odd
  rcases next with left|right
  · have eq : u-t+1=u-l+1+1 := by omega
    have v := row_test pair tl (by omega : t < u) uu (eq.symm ▸ odd)
    rw [row_first f (by omega), row_first C (by omega), left, eq] at v
    exact v
  · subst t
    have eq : u+1-l+1=u-l+1+1 := by omega
    have v := row_test pair ll (by omega : l < u+1) tu (eq.symm ▸ odd)
    rw [row_last f (by omega), row_last C (by omega), eq,
      add_comm _ (f (u+1)), add_comm _ (C (u+1))] at v
    exact v

/-- The sign of a partial sum into a run agrees with the first
signed bit, from either endpoint of the run. -/
theorem row_sign_left {f C : ℕ → ℤ} {lo hi : ℕ}
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {t u : ℕ} (ll : lo ≤ t) (le : t < u) (uu : u ≤ hi)
    (diff : ∀ i, t < i → i ≤ u → f i ≠ f t) :
    (C (t+1)=1 → 0 < ∑ i ∈ Icc (t+1) u, (2*C i - 1)) ∧
    (C (t+1)=0 → (∑ i ∈ Icc (t+1) u, (2*C i - 1)) < 0) := by
  have z := sign_left (v:=fun i => 2*C i - 1) (show t+1 ≤ u from le)
    (fun i l v => by have a := bc i (by omega) (by omega); omega)
    (fun i l v => row_nonzero bf bc pair (by omega) l (by omega) ll (by omega) (Or.inl rfl)
      (fun j jl jv => diff j jl (by omega)))
  exact ⟨fun e => z.1 (by omega), fun e => z.2 (by omega)⟩

theorem row_sign_right {f C : ℕ → ℤ} {lo hi : ℕ}
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {l u : ℕ} (ll : lo ≤ l) (le : l ≤ u) (uu : u+1 ≤ hi)
    (diff : ∀ i, l ≤ i → i ≤ u → f i ≠ f (u+1)) :
    (C u=1 → 0 < ∑ i ∈ Icc l u, (2*C i - 1)) ∧
    (C u=0 → (∑ i ∈ Icc l u, (2*C i - 1)) < 0) := by
  have z := sign_right (v:=fun i => 2*C i - 1) le
    (fun i a v => by have b := bc i (by omega) (by omega); omega)
    (fun i a v => row_nonzero bf bc pair (by omega) v (by omega) (by omega) uu (Or.inr rfl)
      (fun j jl jv => diff j (by omega) jv))
  exact ⟨fun e => z.1 (by omega), fun e => z.2 (by omega)⟩

/-- The two transition bits on either side of a constant run agree,
since both give the sign of its total sum. Induct across intermediate
transitions to obtain a common bit on the full interval. -/
theorem horizontal_common {f C : ℕ → ℤ} {lo hi : ℕ} (size : lo+2 ≤ hi)
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i))) :
    ∃ c : ℤ, (c=0 ∨ c=1) ∧ ∀ i, lo ≤ i → i < hi → f i ≠ f (i+1) →
      C i = c ∧ C (i+1) = c := by
  have edge (i : ℕ) (l : lo ≤ i) (u : i < hi) (ne : f i ≠ f (i+1)) : C i = C (i+1) := by
    by_cases h : i+2 ≤ hi
    · by_contra bad
      exact ne ((horizontal_three bf bc pair l h).mpr (fun e => bad e.1)).1
    · have z := horizontal_three bf bc pair (i:=i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at z
      by_contra bad
      exact ne (z.mpr (fun e => bad e.2)).2
  have link (n : ℕ) : ∀ i j, j-i=n → lo ≤ i → i ≤ j → j < hi →
      f i ≠ f (i+1) → f j ≠ f (j+1) → C i = C j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j len l le u a b
      rcases le.eq_or_lt with e|lt
      · rw [e]
      by_cases inside : ∃ k, i < k ∧ k < j ∧ f k ≠ f (k+1)
      · obtain ⟨k, kl, ku, diff⟩ := inside
        exact (ih (k-i) (by omega) i k rfl l (by omega) (by omega) a diff).trans
          (ih (j-k) (by omega) k j rfl (by omega) (by omega) u diff b)
      have line (k : ℕ) (kl : i+1 ≤ k) (ku : k ≤ j) : f (i+1) = f k := by
        induction k, kl using Nat.le_induction with
        | base => rfl
        | succ k h prev =>
          apply (prev (by omega)).trans
          by_contra bad
          exact inside ⟨k, h, ku, bad⟩
      have x := row_sign_left bf bc pair l lt (by omega) (fun k kl ku => by
        rw [← line k kl ku]
        exact Ne.symm a)
      have y := row_sign_right bf bc pair (by omega : lo ≤ i+1) lt u (fun k kl ku => by
        rw [← line k kl ku, line j lt le_rfl]
        exact b)
      have r := bc (i+1) (by omega) (by omega)
      have s := bc j (by omega) (by omega)
      rw [edge i l (by omega) a]
      omega
  by_cases found : ∃ k, lo ≤ k ∧ k < hi ∧ f k ≠ f (k+1)
  · obtain ⟨k, kl, ku, diff⟩ := found
    refine ⟨C k, bc k kl (by omega), ?_⟩
    intro i l u ne
    have e : C i = C k := by
      rcases le_total i k with le|le
      · exact link _ i k rfl l le ku ne diff
      · exact (link _ k i rfl kl le u diff ne).symm
    exact ⟨e, (edge i l u ne).symm.trans e⟩
  · exact ⟨0, Or.inl rfl, fun i l u d => (found ⟨i, l, u, d⟩).elim⟩

/-- In the first gap a transition bit equal to one makes the
sum positive back to column two, including column two if j=2. -/
theorem horizontal_pos {r : ℕ} (hr : 16 ≤ r) {f A : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    {j : ℕ} (hj : j=1 ∨ j=2) {c : ℤ}
    (ca : ∀ i, 2 ≤ i → i < r-1 → f i ≠ f (i+1) → A i = c ∧ A (i+1) = c)
    (pair : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ r-1 → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*A i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*A i))) :
    ∀ l, 5 ≤ l → l ≤ r-4 → f l = 1 → (∀ i, j < i → i < l → f i = 0) →
      c = 1 → 0 < ∑ i ∈ Icc 2 (l-1), (2*A i - 1) := by
  intro l ll lu fl gap eq
  have endA : A (l-1)=1 := by
    rw [← eq]
    exact (ca (l-1) (by omega) (by omega) (by
      rw [gap (l-1) (by omega) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ l), fl]
      decide)).1
  have positive (i : ℕ) (il : 2 ≤ i) (ij : j < i) (iu : i ≤ l-1) :
      0 < ∑ t ∈ Icc i (l-1), (2*A t - 1) := by
    refine (row_sign_right (lo:=2) (hi:=r-1) (f:=f) (C:=A)
      (fun t _ v => bf t (by omega)) (fun t _ v => ba t (by omega)) pair il iu (by omega) ?_).1 endA
    intro t tl tu
    rw [gap t (by omega) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ l), fl]
    decide
  rcases hj with first|second
  · exact positive 2 le_rfl (by omega) (by omega)
  · have z := positive 3 (by omega) (by omega) (by omega)
    by_cases bit : f 2=0
    · refine (row_sign_right (lo:=2) (hi:=r-1) (f:=f) (C:=A)
        (fun t _ v => bf t (by omega)) (fun t _ v => ba t (by omega)) pair
        le_rfl (by omega : 2 ≤ l-1) (by omega) ?_).1 endA
      intro t tl tu
      rw [Nat.sub_add_cancel (by omega : 1 ≤ l), fl]
      rcases tl.eq_or_lt with e|gt
      · rw [← e, bit]; decide
      · rw [gap t (by omega) (by omega)]; decide
    have a := (ca 2 le_rfl (by omega) (by
      change f 2 ≠ f 3
      rw [gap 3 (by omega) (by omega)]
      exact bit)).1
    rw [row_first _ (by omega)]
    change 0 < 2*A 2 - 1 + ∑ t ∈ Icc 3 (l-1), (2*A t - 1)
    omega

end InteriorBits

namespace InteriorBits

theorem row_five (g : ℕ → ℤ) (i : ℕ) :
    ∑ t ∈ Icc i (i+4), g t = g i + g (i+1) + g (i+2) + g (i+3) + g (i+4) := by
  rw [show i+4=i+2+1+1 by rfl, row_last g (by omega), row_last g (by omega), row_three]

theorem row_seven (g : ℕ → ℤ) (i : ℕ) :
    ∑ t ∈ Icc i (i+6), g t =
      g i + g (i+1) + g (i+2) + g (i+3) + g (i+4) + g (i+5) + g (i+6) := by
  rw [show i+6=i+4+1+1 by rfl, row_last g (by omega), row_last g (by omega), row_five]

/-- In five columns, four first bits and two or three second
bits give a forbidden sum. So do three first bits and one or
four second bits. In seven columns the corresponding counts
are five and one or six. -/
theorem row_five_test {f C : ℕ → ℤ} {lo hi : ℕ}
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {i : ℕ} (l : lo ≤ i) (v : i+4 ≤ hi) :
    ¬ ((f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) = 4 ∧
        (C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) = 2 ∨
         C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) = 3)) ∨
       (f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) = 3 ∧
        (C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) = 1 ∨
         C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) = 4))) := by
  have z := row_test pair l (by omega : i < i+4) v ⟨2, by omega⟩
  rw [row_five f, row_five C, show (↑(i+4-i+1 : ℕ) : ℤ)=5 by omega] at z
  rintro (⟨a,b|b⟩|⟨a,b|b⟩) <;> rw [a,b] at z <;> revert z <;> decide

theorem row_seven_test {f C : ℕ → ℤ} {lo hi : ℕ}
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {i : ℕ} (l : lo ≤ i) (v : i+6 ≤ hi) :
    f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) + f (i+5) + f (i+6) = 5 →
    ¬ (C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) + C (i+5) + C (i+6) = 1 ∨
       C i + C (i+1) + C (i+2) + C (i+3) + C (i+4) + C (i+5) + C (i+6) = 6) := by
  have z := row_test pair l (by omega : i < i+6) v ⟨3, by omega⟩
  rw [row_seven f, row_seven C, show (↑(i+6-i+1 : ℕ) : ℤ)=7 by omega] at z
  rintro a (b|b) <;> rw [a,b] at z <;> revert z <;> decide

/-- A run beginning with 0111 would force another triple of ones
four columns earlier. Use windows of length five to recover the
first preceding bit, then length seven to recover its two neighbors. -/
theorem row_previous_three {f C : ℕ → ℤ} {lo hi : ℕ}
    (bf : ∀ i, lo ≤ i → i ≤ hi → f i = 0 ∨ f i = 1)
    (bc : ∀ i, lo ≤ i → i ≤ hi → C i = 0 ∨ C i = 1)
    (pair : ∀ l u : ℕ, lo ≤ l → l < u → u ≤ hi → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*C i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*C i)))
    {t : ℕ} (l : lo ≤ t) (u : t+7 ≤ hi)
    (f₃ : f (t+3)=0) (f₄ : f (t+4)=1) (f₅ : f (t+5)=1) (f₆ : f (t+6)=1) :
    f t=1 ∧ f (t+1)=1 ∧ f (t+2)=1 := by
  have tri (k : ℕ) (v : k+2 ≤ 7) :
      (f (t+k)=f (t+(k+1)) ∧ f (t+(k+1))=f (t+(k+2))) ↔
      ¬ (C (t+k)=C (t+(k+1)) ∧ C (t+(k+1))=C (t+(k+2))) := by
    have z := horizontal_three bf bc pair (i:=t+k) (by omega) (by omega)
    rw [Nat.add_assoc, Nat.add_assoc] at z
    exact z
  have d := bc (t+3) (by omega) (by omega)
  have left : C (t+2)=C (t+3) ∧ C (t+3)=C (t+4) := by
    by_contra bad
    have y := (tri 2 (by decide)).mpr bad
    have : f (t+3)=f (t+4) := y.2
    omega
  have right : C (t+3)=C (t+4) ∧ C (t+4)=C (t+5) := by
    by_contra bad
    have y := (tri 3 (by decide)).mpr bad
    have : f (t+3)=f (t+4) := y.1
    omega
  have turn : C (t+6)=1-C (t+3) := by
    have w : ¬ (C (t+4)=C (t+5) ∧ C (t+5)=C (t+6)) :=
      (tri 4 (by decide)).mp ⟨f₄.trans f₅.symm, f₅.trans f₆.symm⟩
    have v := bc (t+6) (by omega) (by omega)
    omega
  have f₇ : f (t+7)=1 := by
    have w : f (t+5)=f (t+6) ∧ f (t+6)=f (t+7) := by
      apply (tri 5 (by decide)).mpr
      intro e
      have : C (t+5)=C (t+6) := e.1
      omega
    exact w.2.symm.trans f₆
  have c₇ : C (t+7)=C (t+3) := by
    have v := bc (t+7) (by omega) u
    by_contra bad
    apply row_five_test pair (i:=t+3) (by omega) (by omega)
    left
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  have f₂ : f (t+2)=1 := by
    have v := bf (t+2) (by omega) (by omega)
    by_contra bad
    apply row_five_test pair (i:=t+2) (by omega) (by omega)
    right
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  have c₁ : C (t+1)=C (t+2) ∧ C (t+2)=C (t+3) := by
    by_contra bad
    have y := (tri 1 (by decide)).mpr bad
    have : f (t+2)=f (t+3) := y.2
    omega
  have f₁ : f (t+1)=1 := by
    have v := bf (t+1) (by omega) (by omega)
    by_contra bad
    have z := row_seven_test pair (i:=t+1) (by omega) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at z
    exact z (by omega) (by omega)
  refine ⟨?_, f₁, f₂⟩
  have v := bf t l (by omega)
  by_contra bad
  have c₀ : C t=C (t+1) ∧ C (t+1)=C (t+2) := by
    by_contra ne
    have y := (tri 0 (by decide)).mpr ne
    have : f t=f (t+1) := y.1
    omega
  exact row_seven_test pair l (by omega) (by omega) (by omega)

/-- If three consecutive ones occurred, the first such start would
be at least five and away from the right boundary. The local test
then forces a strictly earlier start. -/
theorem horizontal_no111 {r : ℕ} (hr : 16 ≤ r) {f B : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) {j : ℕ} (hj : j=1 ∨ j=2)
    (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (pair : ∀ l u : ℕ, 0 ≤ l → l < u → u ≤ r-2 → Odd (u-l+1) →
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i + 2*B i)) ∧
      (¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, (f i - 2*B i))) :
    ∀ i, i+2 ≤ r-2 → f i = 1 → f (i+1) = 1 → f (i+2) ≠ 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro iu a b c
    have low : 5 ≤ i := by
      by_contra bad
      have pos : 1 ≤ i := by
        by_contra e
        rw [show i=0 by omega, f0] at a
        omega
      by_cases eq : i=j
      · have z := early (i+1) (by omega) (by omega) (by omega)
        omega
      · have z := early i pos (by omega) eq
        omega
    have high : i+3 ≤ r-2 := by
      by_contra bad
      have z := late (i+2) (by omega) (by omega)
      omega
    have prior : f (i-1)=0 := by
      rcases bf (i-1) (by omega) with z|z
      · exact z
      · have f' := ih (i-1) (by omega) (by omega) z
        rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at f'
        exact (f' a b).elim
    obtain ⟨t, rfl⟩ : ∃ t, i=t+4 := ⟨i-4, by omega⟩
    rw [show t+4-1=t+3 by omega] at prior
    obtain ⟨x,y,z⟩ := row_previous_three (lo:=0) (hi:=r-2) (f:=f) (C:=B)
      (fun k _ v => bf k (by omega)) (fun k _ v => bb k (by omega))
      pair (t:=t) (by omega) (by omega) prior a b c
    exact ih t (by omega) (by omega) x y z

end InteriorBits

namespace InteriorBits

/- Express each possible window test in terms of the shifted values.
The three lengths differ only in the number of entries. -/
theorem bit_test_3 {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (l : ℕ) (hl : 2 ≤ l ∧ l+2 ≤ 4*r-2)
    {x0 x1 x2 : ℕ}
    (e0 : s (l+0) + 3 = (x0:ℤ))
    (e1 : s (l+1) + 3 = (x1:ℤ))
    (e2 : s (l+2) + 3 = (x2:ℤ)) :
    ((x0+x1+x2)%3 != 0) = true := by
  have h := safe l (l+2) hl.1 (by omega) hl.2 (by
    rw [show l+2-l+1=3 by omega]
    exact ⟨1, by decide⟩)
  rw [show l+2-l+1=3 by omega, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show l+2+1-l=3 by omega] at h
  have hh : ¬ (3:ℤ) ∣ s (l+0)+s (l+1)+s (l+2) := by
    simpa only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.add_zero, Nat.cast_ofNat] using h
  simp only [bne_iff_ne, ne_eq]
  omega

theorem bit_test_5 {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (l : ℕ) (hl : 2 ≤ l ∧ l+4 ≤ 4*r-2)
    {x0 x1 x2 x3 x4 : ℕ}
    (e0 : s (l+0) + 3 = (x0:ℤ))
    (e1 : s (l+1) + 3 = (x1:ℤ))
    (e2 : s (l+2) + 3 = (x2:ℤ))
    (e3 : s (l+3) + 3 = (x3:ℤ))
    (e4 : s (l+4) + 3 = (x4:ℤ)) :
    ((x0+x1+x2+x3+x4)%5 != 0) = true := by
  have h := safe l (l+4) hl.1 (by omega) hl.2 (by
    rw [show l+4-l+1=5 by omega]
    exact ⟨2, by decide⟩)
  rw [show l+4-l+1=5 by omega, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show l+4+1-l=5 by omega] at h
  have hh : ¬ (5:ℤ) ∣ s (l+0)+s (l+1)+s (l+2)+s (l+3)+s (l+4) := by
    simpa only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.add_zero, Nat.cast_ofNat] using h
  simp only [bne_iff_ne, ne_eq]
  omega

theorem bit_test_7 {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (l : ℕ) (hl : 2 ≤ l ∧ l+6 ≤ 4*r-2)
    {x0 x1 x2 x3 x4 x5 x6 : ℕ}
    (e0 : s (l+0) + 3 = (x0:ℤ))
    (e1 : s (l+1) + 3 = (x1:ℤ))
    (e2 : s (l+2) + 3 = (x2:ℤ))
    (e3 : s (l+3) + 3 = (x3:ℤ))
    (e4 : s (l+4) + 3 = (x4:ℤ))
    (e5 : s (l+5) + 3 = (x5:ℤ))
    (e6 : s (l+6) + 3 = (x6:ℤ)) :
    ((x0+x1+x2+x3+x4+x5+x6)%7 != 0) = true := by
  have h := safe l (l+6) hl.1 (by omega) hl.2 (by
    rw [show l+6-l+1=7 by omega]
    exact ⟨3, by decide⟩)
  rw [show l+6-l+1=7 by omega, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show l+6+1-l=7 by omega] at h
  have hh : ¬ (7:ℤ) ∣ s (l+0)+s (l+1)+s (l+2)+s (l+3)+s (l+4)+s (l+5)+s (l+6) := by
    simpa only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.add_zero, Nat.cast_ofNat] using h
  simp only [bne_iff_ne, ne_eq]
  omega

theorem bit_finish {r : ℕ} (hr : 16 ≤ r) {f A B : ℕ → ℤ}
    (H : (f (r-1) = 0 ∧ f (r-2) = 0 ∧ f (r-3) = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ B 1 = B 0 ∧ B 2 = B 0 ∧ B 3 = B 0 ∧
          ((f 1 = 1 ∧ f 2 = 0) ∨ (f 1 = 0 ∧ f 2 = 1 ∧ A 2 = 0 ∧ B 4 = B 0)))) :
    ∃ j : ℕ, (j=1 ∨ j=2) ∧ f j = 1 ∧
      (∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0) ∧
      (∀ i, r-3 ≤ i → i < r → f i = 0) ∧
      (∀ i, i ≤ j+2 → B i = B 0) ∧ (j=2 → A 2 = 0) := by
  obtain ⟨l1,l2,l3,r3,r4,b1,b2,b3,h⟩ := H
  have late : ∀ i, r-3 ≤ i → i < r → f i = 0 := by
    intro i hi hu
    rcases (show i = r-1 ∨ i = r-2 ∨ i = r-3 by omega) with e|e|e
    · exact e.symm ▸ l1
    · exact e.symm ▸ l2
    · exact e.symm ▸ l3
  rcases h with ⟨r1,r2⟩ | ⟨r1,r2,a2,b4⟩
  · refine ⟨1, Or.inl rfl, r1, ?_, late, ?_, by omega⟩
    · intro i hi hu hne
      interval_cases i <;> first | contradiction | assumption
    · intro i hi
      interval_cases i <;> first | rfl | assumption
  · refine ⟨2, Or.inr rfl, r2, ?_, late, ?_, fun _ => a2⟩
    · intro i hi hu hne
      interval_cases i <;> first | contradiction | assumption
    · intro i hi
      interval_cases i <;> first | rfl | assumption

theorem bit_corner_R {a b c d : ℤ}
    (_ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (g0 : ((3+(3+0-2*a.toNat)+(3+1-2*b.toNat))%3 != 0) = true)
    (g1 : (((3+0-2*a.toNat)+(3+1-2*b.toNat)+(3+0-2*c.toNat))%3 != 0) = true)
    (g2 : (((3+1-2*b.toNat)+(3+0-2*c.toNat)+(3+0-2*d.toNat))%3 != 0) = true)
    (g3 : (((3+1+2*b.toNat)+(3+0+2*c.toNat)+(3+0+2*d.toNat))%3 != 0) = true) : b.toNat = 0 := by
  simp only [bne_iff_ne, ne_eq] at g0 g1 g2 g3
  omega

theorem bit_corner_L {a b c d : ℤ}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (g0 : (((3-1+2*b.toNat)+(3-0+2*a.toNat)+3)%3 != 0) = true)
    (g1 : (((3-0+2*c.toNat)+(3-1+2*b.toNat)+(3-0+2*a.toNat))%3 != 0) = true)
    (g2 : (((3-0+2*d.toNat)+(3-0+2*c.toNat)+(3-1+2*b.toNat))%3 != 0) = true)
    (g3 : (((3-0-2*d.toNat)+(3-0-2*c.toNat)+(3-1-2*b.toNat))%3 != 0) = true) : b.toNat = 0 := by
  simp only [bne_iff_ne, ne_eq] at g0 g1 g2 g3
  omega

/- Check the two radius-four margins. The central seam and the
outside triples rule out four zero f bits at offsets ±1, ±2.
Given this, the other two seams suffice to orient the first 1.
Values are shifted by 3 to evaluate the short sums in ℕ. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem bit_certificate
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    : ((f (r-1)).toNat = 0 ∧ (f (r-2)).toNat = 0 ∧ (f (r-3)).toNat = 0 ∧ (f 3).toNat = 0 ∧ (f 4).toNat = 0 ∧
          (B 1).toNat = (B 0).toNat ∧ (B 2).toNat = (B 0).toNat ∧ (B 3).toNat = (B 0).toNat ∧
          (((f 1).toNat = 1 ∧ (f 2).toNat = 0) ∨ ((f 1).toNat = 0 ∧ (f 2).toNat = 1 ∧ (A 2).toNat = 0 ∧
          (B 4).toNat = (B 0).toNat))) ∨
        ((f 1).toNat = 0 ∧ (f 2).toNat = 0 ∧ (f 3).toNat = 0 ∧ (f (r-3)).toNat = 0 ∧ (f (r-4)).toNat = 0 ∧
          (A (r-1)).toNat = (B 0).toNat ∧ (A (r-2)).toNat = (B 0).toNat ∧ (A (r-3)).toNat = (B 0).toNat ∧
          (((f (r-1)).toNat = 1 ∧ (f (r-2)).toNat = 0) ∨ ((f (r-1)).toNat = 0 ∧ (f (r-2)).toNat = 1 ∧
          (B (r-2)).toNat = 0 ∧ (A (r-4)).toNat = (B 0).toNat))) := by
  let pick (h : ℕ → Bool) := h 0 || h 1
  let x0 (f a : ℕ) := 3+f+2*a
  let x1 (f b : ℕ) := 3-f+2*b
  let x2 (f a : ℕ) := 3+f-2*a
  let x3 (f b : ℕ) := 3-f-2*b
  let w3 (a0 a1 a2 : ℕ) := ((a0+a1+a2)%3 != 0)
  let w5 (a0 a1 a2 a3 a4 : ℕ) := ((a0+a1+a2+a3+a4)%5 != 0)
  let w7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) := ((a0+a1+a2+a3+a4+a5+a6)%7 != 0)
  have row0 (i : ℕ) (hi : i < r) : s i + 3 = (↑(3+(f i).toNat+2*(A i).toNat) : ℤ) := by
    rw [s0 i hi]
    have := bf i hi
    have hv := ba i hi
    omega
  have row1 (i : ℕ) (hi : i < r) : s (r+i) + 3 = (↑(3-(f i).toNat+2*(B i).toNat) : ℤ) := by
    rw [s1 i hi]
    have := bf i hi
    have hv := bb i hi
    omega
  have row2 (i : ℕ) (hi : i < r) : s (2*r+i) + 3 = (↑(3+(f i).toNat-2*(A i).toNat) : ℤ) := by
    rw [s2 i hi]
    have := bf i hi
    have hv := ba i hi
    omega
  have row3 (i : ℕ) (hi : i < r) : s (3*r+i) + 3 = (↑(3-(f i).toNat-2*(B i).toNat) : ℤ) := by
    rw [s3 i hi]
    have := bf i hi
    have hv := bb i hi
    omega
  -- In eXY, X is the number of a seam and Y is the offset plus four.
  -- Each group uses a common base so the successive offsets reduce in ℕ.
  have e06 : s (0+2) + 3 = (↑(3+(f 2).toNat+2*(A 2).toNat) : ℤ) := by
    rw [show 0+2 = 2 by omega]
    exact row0 2 (by omega)
  have e07 : s (0+3) + 3 = (↑(3+(f 3).toNat+2*(A 3).toNat) : ℤ) := by
    rw [show 0+3 = 3 by omega]
    exact row0 3 (by omega)
  have e08 : s (0+4) + 3 = (↑(3+(f 4).toNat+2*(A 4).toNat) : ℤ) := by
    rw [show 0+4 = 4 by omega]
    exact row0 4 (by omega)
  have e10 : s (r-4+0) + 3 = (↑(3+(f (r-4)).toNat+2*(A (r-4)).toNat) : ℤ) := by
    rw [show r-4+0 = (r-4) by omega]
    exact row0 (r-4) (by omega)
  have e11 : s (r-4+1) + 3 = (↑(3+(f (r-3)).toNat+2*(A (r-3)).toNat) : ℤ) := by
    rw [show r-4+1 = (r-3) by omega]
    exact row0 (r-3) (by omega)
  have e12 : s (r-4+2) + 3 = (↑(3+(f (r-2)).toNat+2*(A (r-2)).toNat) : ℤ) := by
    rw [show r-4+2 = (r-2) by omega]
    exact row0 (r-2) (by omega)
  have e13 : s (r-4+3) + 3 = (↑(3+(f (r-1)).toNat+2*(A (r-1)).toNat) : ℤ) := by
    rw [show r-4+3 = (r-1) by omega]
    exact row0 (r-1) (by omega)
  have e14 : s (r-4+4) + 3 = (↑(3+2*(B 0).toNat) : ℤ) := by
    rw [show r-4+4 = r+0 by omega]
    simpa only [f0, a0, Int.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.cast_ofNat] using row1 0 (by omega)
  have e15 : s (r-4+5) + 3 = (↑(3-(f 1).toNat+2*(B 1).toNat) : ℤ) := by
    rw [show r-4+5 = r+1 by omega]
    exact row1 1 (by omega)
  have e16 : s (r-4+6) + 3 = (↑(3-(f 2).toNat+2*(B 2).toNat) : ℤ) := by
    rw [show r-4+6 = r+2 by omega]
    exact row1 2 (by omega)
  have e17 : s (r-4+7) + 3 = (↑(3-(f 3).toNat+2*(B 3).toNat) : ℤ) := by
    rw [show r-4+7 = r+3 by omega]
    exact row1 3 (by omega)
  have e18 : s (r-4+8) + 3 = (↑(3-(f 4).toNat+2*(B 4).toNat) : ℤ) := by
    rw [show r-4+8 = r+4 by omega]
    exact row1 4 (by omega)
  have e20 : s (2*r-4+0) + 3 = (↑(3-(f (r-4)).toNat+2*(B (r-4)).toNat) : ℤ) := by
    rw [show 2*r-4+0 = r+(r-4) by omega]
    exact row1 (r-4) (by omega)
  have e21 : s (2*r-4+1) + 3 = (↑(3-(f (r-3)).toNat+2*(B (r-3)).toNat) : ℤ) := by
    rw [show 2*r-4+1 = r+(r-3) by omega]
    exact row1 (r-3) (by omega)
  have e22 : s (2*r-4+2) + 3 = (↑(3-(f (r-2)).toNat+2*(B (r-2)).toNat) : ℤ) := by
    rw [show 2*r-4+2 = r+(r-2) by omega]
    exact row1 (r-2) (by omega)
  have e23 : s (2*r-4+3) + 3 = (↑(3-(f (r-1)).toNat+2*(B (r-1)).toNat) : ℤ) := by
    rw [show 2*r-4+3 = r+(r-1) by omega]
    exact row1 (r-1) (by omega)
  have e24 : s (2*r-4+4) + 3 = (↑(3) : ℤ) := by
    rw [show 2*r-4+4 = 2*r+0 by omega]
    simpa only [f0, a0, Int.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.cast_ofNat] using row2 0 (by omega)
  have e25 : s (2*r-4+5) + 3 = (↑(3+(f 1).toNat-2*(A 1).toNat) : ℤ) := by
    rw [show 2*r-4+5 = 2*r+1 by omega]
    exact row2 1 (by omega)
  have e26 : s (2*r-4+6) + 3 = (↑(3+(f 2).toNat-2*(A 2).toNat) : ℤ) := by
    rw [show 2*r-4+6 = 2*r+2 by omega]
    exact row2 2 (by omega)
  have e27 : s (2*r-4+7) + 3 = (↑(3+(f 3).toNat-2*(A 3).toNat) : ℤ) := by
    rw [show 2*r-4+7 = 2*r+3 by omega]
    exact row2 3 (by omega)
  have e28 : s (2*r-4+8) + 3 = (↑(3+(f 4).toNat-2*(A 4).toNat) : ℤ) := by
    rw [show 2*r-4+8 = 2*r+4 by omega]
    exact row2 4 (by omega)
  have e30 : s (3*r-4+0) + 3 = (↑(3+(f (r-4)).toNat-2*(A (r-4)).toNat) : ℤ) := by
    rw [show 3*r-4+0 = 2*r+(r-4) by omega]
    exact row2 (r-4) (by omega)
  have e31 : s (3*r-4+1) + 3 = (↑(3+(f (r-3)).toNat-2*(A (r-3)).toNat) : ℤ) := by
    rw [show 3*r-4+1 = 2*r+(r-3) by omega]
    exact row2 (r-3) (by omega)
  have e32 : s (3*r-4+2) + 3 = (↑(3+(f (r-2)).toNat-2*(A (r-2)).toNat) : ℤ) := by
    rw [show 3*r-4+2 = 2*r+(r-2) by omega]
    exact row2 (r-2) (by omega)
  have e33 : s (3*r-4+3) + 3 = (↑(3+(f (r-1)).toNat-2*(A (r-1)).toNat) : ℤ) := by
    rw [show 3*r-4+3 = 2*r+(r-1) by omega]
    exact row2 (r-1) (by omega)
  have e34 : s (3*r-4+4) + 3 = (↑(3-2*(B 0).toNat) : ℤ) := by
    rw [show 3*r-4+4 = 3*r+0 by omega]
    simpa only [f0, a0, Int.toNat_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_zero, Nat.cast_ofNat] using row3 0 (by omega)
  have e35 : s (3*r-4+5) + 3 = (↑(3-(f 1).toNat-2*(B 1).toNat) : ℤ) := by
    rw [show 3*r-4+5 = 3*r+1 by omega]
    exact row3 1 (by omega)
  have e36 : s (3*r-4+6) + 3 = (↑(3-(f 2).toNat-2*(B 2).toNat) : ℤ) := by
    rw [show 3*r-4+6 = 3*r+2 by omega]
    exact row3 2 (by omega)
  have e37 : s (3*r-4+7) + 3 = (↑(3-(f 3).toNat-2*(B 3).toNat) : ℤ) := by
    rw [show 3*r-4+7 = 3*r+3 by omega]
    exact row3 3 (by omega)
  have e38 : s (3*r-4+8) + 3 = (↑(3-(f 4).toNat-2*(B 4).toNat) : ℤ) := by
    rw [show 3*r-4+8 = 3*r+4 by omega]
    exact row3 4 (by omega)
  have e40 : s (4*r-4+0) + 3 = (↑(3-(f (r-4)).toNat-2*(B (r-4)).toNat) : ℤ) := by
    rw [show 4*r-4+0 = 3*r+(r-4) by omega]
    exact row3 (r-4) (by omega)
  have e41 : s (4*r-4+1) + 3 = (↑(3-(f (r-3)).toNat-2*(B (r-3)).toNat) : ℤ) := by
    rw [show 4*r-4+1 = 3*r+(r-3) by omega]
    exact row3 (r-3) (by omega)
  have e42 : s (4*r-4+2) + 3 = (↑(3-(f (r-2)).toNat-2*(B (r-2)).toNat) : ℤ) := by
    rw [show 4*r-4+2 = 3*r+(r-2) by omega]
    exact row3 (r-2) (by omega)
  have both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
    rw [ha, hb]
    rfl
  have takeBit {x : ℤ} (hx : x=0 ∨ x=1) {g : ℕ → Bool}
      (rest : g x.toNat = true) : pick g = true := by
    rcases hx with h|h <;> rw [h] at rest
    · change g 0 = true at rest
      simp [pick, rest]
    · change g 1 = true at rest
      simp [pick, rest]
  have inv {b : Bool} (hb : ¬ b = true) : (!b) = true := by
    cases b
    · rfl
    · exact False.elim (hb rfl)
  -- The letters fLk, fRk denote f at r−k, k, respectively.
  -- At the middle seam the other letters are B on the left and A on the right.
  have hot : ((f (r-1)).toNat == 1 || (f 1).toNat == 1 || (f (r-2)).toNat == 1 || (f 2).toNat == 1) = true := by
    let qSearch (pick : (ℕ → Bool) → Bool) :=
      pick fun fL1 =>
      pick fun fR1 =>
      pick fun fL2 =>
      pick fun fR2 =>
      !(fL1 == 1 || fR1 == 1 || fL2 == 1 || fR2 == 1) && (
      pick fun bL1 =>
      pick fun aR1 =>
      w3 (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) && (
      pick fun bL2 =>
      w3 (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) && (
      pick fun aR2 =>
      w3 (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) && (
      w5 (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) && (
      pick fun fL3 =>
      pick fun bL3 =>
      w3 (x1 fL3 bL3) (x1 fL2 bL2) (x1 fL1 bL1) && (
      w5 (x1 fL3 bL3) (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) && (
      pick fun fR3 =>
      pick fun aR3 =>
      w3 (x2 fR1 aR1) (x2 fR2 aR2) (x2 fR3 aR3) && (
      w5 (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) (x2 fR3 aR3) && (
      w7 (x1 fL3 bL3) (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) (x2 fR3 aR3) && (
      pick fun fL4 =>
      pick fun bL4 =>
      w3 (x1 fL4 bL4) (x1 fL3 bL3) (x1 fL2 bL2) && (
      w5 (x1 fL4 bL4) (x1 fL3 bL3) (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) && (
      w7 (x1 fL4 bL4) (x1 fL3 bL3) (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) && (
      w3 (x3 fL4 bL4) (x3 fL3 bL3) (x3 fL2 bL2) && (
      pick fun fR4 =>
      pick fun aR4 =>
      w3 (x2 fR2 aR2) (x2 fR3 aR3) (x2 fR4 aR4) && (
      w5 (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) (x2 fR3 aR3) (x2 fR4 aR4) && (
      w7 (x1 fL2 bL2) (x1 fL1 bL1) (x2 0 0) (x2 fR1 aR1) (x2 fR2 aR2) (x2 fR3 aR3) (x2 fR4 aR4) && (
      w3 (x0 fR2 aR2) (x0 fR3 aR3) (x0 fR4 aR4) && (
      true))))))))))))))))))
    by_contra bad
    have full (P : (ℕ → Bool) → Bool)
        (take : ∀ {x : ℤ}, x=0 ∨ x=1 → ∀ {g : ℕ → Bool}, g x.toNat = true → P g = true) :
        qSearch P = true := by
      unfold qSearch
      apply take (bf (r-1) (by omega))
      apply take (bf 1 (by omega))
      apply take (bf (r-2) (by omega))
      apply take (bf 2 (by omega))
      refine both (inv bad) ?_
      apply take (bb (r-1) (by omega))
      apply take (ba 1 (by omega))
      refine both (bit_test_3 safe (2*r-4+3) (by omega) e23 e24 e25) ?_
      apply take (bb (r-2) (by omega))
      refine both (bit_test_3 safe (2*r-4+2) (by omega) e22 e23 e24) ?_
      apply take (ba 2 (by omega))
      refine both (bit_test_3 safe (2*r-4+4) (by omega) e24 e25 e26) ?_
      refine both (bit_test_5 safe (2*r-4+2) (by omega) e22 e23 e24 e25 e26) ?_
      apply take (bf (r-3) (by omega))
      apply take (bb (r-3) (by omega))
      refine both (bit_test_3 safe (2*r-4+1) (by omega) e21 e22 e23) ?_
      refine both (bit_test_5 safe (2*r-4+1) (by omega) e21 e22 e23 e24 e25) ?_
      apply take (bf 3 (by omega))
      apply take (ba 3 (by omega))
      refine both (bit_test_3 safe (2*r-4+5) (by omega) e25 e26 e27) ?_
      refine both (bit_test_5 safe (2*r-4+3) (by omega) e23 e24 e25 e26 e27) ?_
      refine both (bit_test_7 safe (2*r-4+1) (by omega) e21 e22 e23 e24 e25 e26 e27) ?_
      apply take (bf (r-4) (by omega))
      apply take (bb (r-4) (by omega))
      refine both (bit_test_3 safe (2*r-4+0) (by omega) e20 e21 e22) ?_
      refine both (bit_test_5 safe (2*r-4+0) (by omega) e20 e21 e22 e23 e24) ?_
      refine both (bit_test_7 safe (2*r-4+0) (by omega) e20 e21 e22 e23 e24 e25 e26) ?_
      refine both (bit_test_3 safe (4*r-4+0) (by omega) e40 e41 e42) ?_
      apply take (bf 4 (by omega))
      apply take (ba 4 (by omega))
      refine both (bit_test_3 safe (2*r-4+6) (by omega) e26 e27 e28) ?_
      refine both (bit_test_5 safe (2*r-4+4) (by omega) e24 e25 e26 e27 e28) ?_
      refine both (bit_test_7 safe (2*r-4+2) (by omega) e22 e23 e24 e25 e26 e27 e28) ?_
      refine both (bit_test_3 safe (0+2) (by omega) e06 e07 e08) ?_
      rfl
    have pass := full pick takeBit
    have runq : qSearch pick = false := by decide +kernel
    exact Bool.false_ne_true (runq.symm.trans pass)
  -- At the other two seams use A on the left and B on the right.
  -- Their common remaining central bit is z = B 0.
  have orientK : (((f (r-1)).toNat == 0 && (f (r-2)).toNat == 0 && (f (r-3)).toNat == 0 && (f 3).toNat == 0 &&
          (f 4).toNat == 0 && (B 1).toNat == (B 0).toNat && (B 2).toNat == (B 0).toNat &&
          (B 3).toNat == (B 0).toNat && (((f 1).toNat == 1 && (f 2).toNat == 0) || ((f 1).toNat == 0 &&
          (f 2).toNat == 1 && (B 4).toNat == (B 0).toNat))) ||
        ((f 1).toNat == 0 && (f 2).toNat == 0 && (f 3).toNat == 0 && (f (r-3)).toNat == 0 &&
          (f (r-4)).toNat == 0 && (A (r-1)).toNat == (B 0).toNat && (A (r-2)).toNat == (B 0).toNat &&
          (A (r-3)).toNat == (B 0).toNat && (((f (r-1)).toNat == 1 &&
          (f (r-2)).toNat == 0) || ((f (r-1)).toNat == 0 && (f (r-2)).toNat == 1 &&
          (A (r-4)).toNat == (B 0).toNat)))) = true := by
    let pSearch (pick : (ℕ → Bool) → Bool) :=
      pick fun z =>
      pick fun fL1 =>
      pick fun aL1 =>
      pick fun fR1 =>
      pick fun bR1 =>
      w3 (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) && (
      w3 (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) && (
      pick fun fL2 =>
      pick fun aL2 =>
      w3 (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) && (
      w3 (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) && (
      pick fun fR2 =>
      (fL1 == 1 || fR1 == 1 || fL2 == 1 || fR2 == 1) && (
      pick fun bR2 =>
      w3 (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) && (
      w5 (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) && (
      w3 (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) && (
      w5 (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) && (
      pick fun fL3 =>
      pick fun aL3 =>
      w3 (x0 fL3 aL3) (x0 fL2 aL2) (x0 fL1 aL1) && (
      w5 (x0 fL3 aL3) (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) && (
      w3 (x2 fL3 aL3) (x2 fL2 aL2) (x2 fL1 aL1) && (
      w5 (x2 fL3 aL3) (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) && (
      pick fun fR3 =>
      pick fun bR3 =>
      w3 (x1 fR1 bR1) (x1 fR2 bR2) (x1 fR3 bR3) && (
      w5 (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) (x1 fR3 bR3) && (
      w7 (x0 fL3 aL3) (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) (x1 fR3 bR3) && (
      w3 (x3 fR1 bR1) (x3 fR2 bR2) (x3 fR3 bR3) && (
      w5 (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) (x3 fR3 bR3) && (
      w7 (x2 fL3 aL3) (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) (x3 fR3 bR3) && (
      pick fun fL4 =>
      pick fun aL4 =>
      w3 (x0 fL4 aL4) (x0 fL3 aL3) (x0 fL2 aL2) && (
      w5 (x0 fL4 aL4) (x0 fL3 aL3) (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) && (
      w7 (x0 fL4 aL4) (x0 fL3 aL3) (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) && (
      w3 (x2 fL4 aL4) (x2 fL3 aL3) (x2 fL2 aL2) && (
      w5 (x2 fL4 aL4) (x2 fL3 aL3) (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) && (
      w7 (x2 fL4 aL4) (x2 fL3 aL3) (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) && (
      pick fun fR4 =>
      pick fun bR4 =>
      w3 (x1 fR2 bR2) (x1 fR3 bR3) (x1 fR4 bR4) && (
      w5 (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) (x1 fR3 bR3) (x1 fR4 bR4) && (
      w7 (x0 fL2 aL2) (x0 fL1 aL1) (x1 0 z) (x1 fR1 bR1) (x1 fR2 bR2) (x1 fR3 bR3) (x1 fR4 bR4) && (
      w3 (x3 fR2 bR2) (x3 fR3 bR3) (x3 fR4 bR4) && (
      w5 (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) (x3 fR3 bR3) (x3 fR4 bR4) && (
      w7 (x2 fL2 aL2) (x2 fL1 aL1) (x3 0 z) (x3 fR1 bR1) (x3 fR2 bR2) (x3 fR3 bR3) (x3 fR4 bR4) && (
      !((fL1 == 0 && fL2 == 0 && fL3 == 0 && fR3 == 0 && fR4 == 0 && bR1 == z && bR2 == z && bR3 == z &&
            ((fR1 == 1 && fR2 == 0) || (fR1 == 0 && fR2 == 1 && bR4 == z))) ||
          (fR1 == 0 && fR2 == 0 && fR3 == 0 && fL3 == 0 && fL4 == 0 && aL1 == z && aL2 == z && aL3 == z &&
            ((fL1 == 1 && fL2 == 0) || (fL1 == 0 && fL2 == 1 && aL4 == z)))))))))))))))))))))))))))))))))))
    by_contra bad
    have full (P : (ℕ → Bool) → Bool)
        (take : ∀ {x : ℤ}, x=0 ∨ x=1 → ∀ {g : ℕ → Bool}, g x.toNat = true → P g = true) :
        pSearch P = true := by
      unfold pSearch
      apply take (bb 0 (by omega))
      apply take (bf (r-1) (by omega))
      apply take (ba (r-1) (by omega))
      apply take (bf 1 (by omega))
      apply take (bb 1 (by omega))
      refine both (bit_test_3 safe (r-4+3) (by omega) e13 e14 e15) ?_
      refine both (bit_test_3 safe (3*r-4+3) (by omega) e33 e34 e35) ?_
      apply take (bf (r-2) (by omega))
      apply take (ba (r-2) (by omega))
      refine both (bit_test_3 safe (r-4+2) (by omega) e12 e13 e14) ?_
      refine both (bit_test_3 safe (3*r-4+2) (by omega) e32 e33 e34) ?_
      apply take (bf 2 (by omega))
      refine both hot ?_
      apply take (bb 2 (by omega))
      refine both (bit_test_3 safe (r-4+4) (by omega) e14 e15 e16) ?_
      refine both (bit_test_5 safe (r-4+2) (by omega) e12 e13 e14 e15 e16) ?_
      refine both (bit_test_3 safe (3*r-4+4) (by omega) e34 e35 e36) ?_
      refine both (bit_test_5 safe (3*r-4+2) (by omega) e32 e33 e34 e35 e36) ?_
      apply take (bf (r-3) (by omega))
      apply take (ba (r-3) (by omega))
      refine both (bit_test_3 safe (r-4+1) (by omega) e11 e12 e13) ?_
      refine both (bit_test_5 safe (r-4+1) (by omega) e11 e12 e13 e14 e15) ?_
      refine both (bit_test_3 safe (3*r-4+1) (by omega) e31 e32 e33) ?_
      refine both (bit_test_5 safe (3*r-4+1) (by omega) e31 e32 e33 e34 e35) ?_
      apply take (bf 3 (by omega))
      apply take (bb 3 (by omega))
      refine both (bit_test_3 safe (r-4+5) (by omega) e15 e16 e17) ?_
      refine both (bit_test_5 safe (r-4+3) (by omega) e13 e14 e15 e16 e17) ?_
      refine both (bit_test_7 safe (r-4+1) (by omega) e11 e12 e13 e14 e15 e16 e17) ?_
      refine both (bit_test_3 safe (3*r-4+5) (by omega) e35 e36 e37) ?_
      refine both (bit_test_5 safe (3*r-4+3) (by omega) e33 e34 e35 e36 e37) ?_
      refine both (bit_test_7 safe (3*r-4+1) (by omega) e31 e32 e33 e34 e35 e36 e37) ?_
      apply take (bf (r-4) (by omega))
      apply take (ba (r-4) (by omega))
      refine both (bit_test_3 safe (r-4+0) (by omega) e10 e11 e12) ?_
      refine both (bit_test_5 safe (r-4+0) (by omega) e10 e11 e12 e13 e14) ?_
      refine both (bit_test_7 safe (r-4+0) (by omega) e10 e11 e12 e13 e14 e15 e16) ?_
      refine both (bit_test_3 safe (3*r-4+0) (by omega) e30 e31 e32) ?_
      refine both (bit_test_5 safe (3*r-4+0) (by omega) e30 e31 e32 e33 e34) ?_
      refine both (bit_test_7 safe (3*r-4+0) (by omega) e30 e31 e32 e33 e34 e35 e36) ?_
      apply take (bf 4 (by omega))
      apply take (bb 4 (by omega))
      refine both (bit_test_3 safe (r-4+6) (by omega) e16 e17 e18) ?_
      refine both (bit_test_5 safe (r-4+4) (by omega) e14 e15 e16 e17 e18) ?_
      refine both (bit_test_7 safe (r-4+2) (by omega) e12 e13 e14 e15 e16 e17 e18) ?_
      refine both (bit_test_3 safe (3*r-4+6) (by omega) e36 e37 e38) ?_
      refine both (bit_test_5 safe (3*r-4+4) (by omega) e34 e35 e36 e37 e38) ?_
      refine both (bit_test_7 safe (3*r-4+2) (by omega) e32 e33 e34 e35 e36 e37 e38) ?_
      exact inv bad
    have pass := full pick takeBit
    have runp : pSearch pick = false := by decide +kernel
    exact Bool.false_ne_true (runp.symm.trans pass)
  -- When the first 1 is at offset two, three adjacent triples at
  -- the middle seam and the corresponding outside triple fix the extra bit.
  have auxR (h1 : (f 1).toNat = 0) (h2 : (f 2).toNat = 1)
      (h3 : (f 3).toNat = 0) (h4 : (f 4).toNat = 0) : (A 2).toNat = 0 := by
    have g0 := bit_test_3 safe (2*r-4+4) (by omega) e24 e25 e26
    have g1 := bit_test_3 safe (2*r-4+5) (by omega) e25 e26 e27
    have g2 := bit_test_3 safe (2*r-4+6) (by omega) e26 e27 e28
    have g3 := bit_test_3 safe (0+2) (by omega) e06 e07 e08
    have a1 := ba 1 (by omega)
    have a2 := ba 2 (by omega)
    have a3 := ba 3 (by omega)
    have a4 := ba 4 (by omega)
    simp only [h1, h2, h3, h4] at g0 g1 g2 g3
    exact bit_corner_R a1 a2 a3 a4 g0 g1 g2 g3
  have auxL (h1 : (f (r-1)).toNat = 0) (h2 : (f (r-2)).toNat = 1)
      (h3 : (f (r-3)).toNat = 0) (h4 : (f (r-4)).toNat = 0) : (B (r-2)).toNat = 0 := by
    have g0 := bit_test_3 safe (2*r-4+2) (by omega) e22 e23 e24
    have g1 := bit_test_3 safe (2*r-4+1) (by omega) e21 e22 e23
    have g2 := bit_test_3 safe (2*r-4+0) (by omega) e20 e21 e22
    have g3 := bit_test_3 safe (4*r-4+0) (by omega) e40 e41 e42
    have a1 := bb (r-1) (by omega)
    have a2 := bb (r-2) (by omega)
    have a3 := bb (r-3) (by omega)
    have a4 := bb (r-4) (by omega)
    simp only [h1, h2, h3, h4] at g0 g1 g2 g3
    exact bit_corner_L a1 a2 a3 a4 g0 g1 g2 g3
  have weak : ((f (r-1)).toNat = 0 ∧ (f (r-2)).toNat = 0 ∧ (f (r-3)).toNat = 0 ∧ (f 3).toNat = 0 ∧
          (f 4).toNat = 0 ∧ (B 1).toNat = (B 0).toNat ∧ (B 2).toNat = (B 0).toNat ∧
          (B 3).toNat = (B 0).toNat ∧ (((f 1).toNat = 1 ∧ (f 2).toNat = 0) ∨ ((f 1).toNat = 0 ∧
          (f 2).toNat = 1 ∧ (B 4).toNat = (B 0).toNat))) ∨
        ((f 1).toNat = 0 ∧ (f 2).toNat = 0 ∧ (f 3).toNat = 0 ∧ (f (r-3)).toNat = 0 ∧ (f (r-4)).toNat = 0 ∧
          (A (r-1)).toNat = (B 0).toNat ∧ (A (r-2)).toNat = (B 0).toNat ∧ (A (r-3)).toNat = (B 0).toNat ∧
          (((f (r-1)).toNat = 1 ∧ (f (r-2)).toNat = 0) ∨ ((f (r-1)).toNat = 0 ∧ (f (r-2)).toNat = 1 ∧
          (A (r-4)).toNat = (B 0).toNat))) := by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] using orientK
  rcases weak with h|h
  · obtain ⟨x,y,z,u,v,b,c,d,w⟩ := h
    refine Or.inl ⟨x,y,z,u,v,b,c,d,?_⟩
    rcases w with w|⟨g,j,k⟩
    · exact Or.inl w
    · exact Or.inr ⟨g,j,auxR g j u v,k⟩
  · obtain ⟨x,y,z,u,v,b,c,d,w⟩ := h
    refine Or.inr ⟨x,y,z,u,v,b,c,d,?_⟩
    rcases w with w|⟨g,j,k⟩
    · exact Or.inl w
    · exact Or.inr ⟨g,j,auxL g j u v,k⟩

/- The first four columns next to either end determine the initial
orientation and the common transition value in the second row. -/
set_option maxHeartbeats 1000000 in
theorem bit_boundary
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    : let orient := fun (x a b : ℕ → ℤ) =>
        ∃ j : ℕ, (j=1 ∨ j=2) ∧ x j = 1 ∧
          (∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → x i = 0) ∧
          (∀ i, r-3 ≤ i → i < r → x i = 0) ∧
          (∀ i, i ≤ j+2 → b i = b 0) ∧ (j=2 → a 2 = 0)
      orient f A B ∨ orient (fun i => f (r-i)) (fun i => B (r-i))
        (fun i => if i=0 then B 0 else A (r-i)) := by
  have eqNat {x : ℤ} (hx : x=0 ∨ x=1) (n : ℕ) : x.toNat = n ↔ x = n := by omega
  have eqTop {x : ℤ} (hx : x=0 ∨ x=1) : x.toNat = (B 0).toNat ↔ x = B 0 := by
    have := bb 0 (by omega)
    omega
  have cert := bit_certificate hr bf ba bb f0 a0 s0 s1 s2 s3 safe
  have solved : (f (r-1) = 0 ∧ f (r-2) = 0 ∧ f (r-3) = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ B 1 = B 0 ∧ B 2 = B 0 ∧
          B 3 = B 0 ∧ ((f 1 = 1 ∧ f 2 = 0) ∨ (f 1 = 0 ∧ f 2 = 1 ∧ A 2 = 0 ∧ B 4 = B 0))) ∨
        (f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f (r-3) = 0 ∧ f (r-4) = 0 ∧ A (r-1) = B 0 ∧ A (r-2) = B 0 ∧
          A (r-3) = B 0 ∧ ((f (r-1) = 1 ∧ f (r-2) = 0) ∨ (f (r-1) = 0 ∧ f (r-2) = 1 ∧ B (r-2) = 0 ∧
          A (r-4) = B 0))) := by
    simpa only [eqNat (bf (r-1) (by omega)), eqNat (bf (r-2) (by omega)),
    eqNat (bf (r-3) (by omega)), eqNat (bf 3 (by omega)),
    eqNat (bf 4 (by omega)), eqTop (bb 1 (by omega)),
    eqTop (bb 2 (by omega)), eqTop (bb 3 (by omega)),
    eqNat (bf 1 (by omega)), eqNat (bf 2 (by omega)),
    eqNat (ba 2 (by omega)), eqTop (bb 4 (by omega)),
    eqNat (bf (r-4) (by omega)), eqTop (ba (r-1) (by omega)),
    eqTop (ba (r-2) (by omega)), eqTop (ba (r-3) (by omega)),
    eqNat (bb (r-2) (by omega)), eqTop (ba (r-4) (by omega)), Nat.cast_zero, Nat.cast_one] using cert
  rcases solved with h|h
  · exact Or.inl (bit_finish hr h)
  · refine Or.inr (bit_finish (r:=r) (f:=fun i => f (r-i))
      (A:=fun i => B (r-i)) (B:=fun i => if i=0 then B 0 else A (r-i)) hr ?_)
    simpa only [show r-(r-1)=1 by omega, show r-(r-2)=2 by omega,
      show r-(r-3)=3 by omega, if_pos rfl, if_pos True.intro, if_neg (by decide : (1:ℕ)≠0),
      if_neg (by decide : (2:ℕ)≠0), if_neg (by decide : (3:ℕ)≠0),
      if_neg (by decide : (4:ℕ)≠0)] using h

end InteriorBits

namespace InteriorBits

/-- Count-based obstruction from an interval bounded by zero steps.
The first and last steps cannot have opposite strict signs. -/
theorem gap_opposite {r : ℕ} {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {L U : ℕ} {z : ℤ} (lo : 3 ≤ L) (le : L ≤ U) (hi : U+1 ≤ 4*r-2)
    (left : s (L-1) = z) (right : s (U+1) = z)
    (neg : s L - z = -1) (pos : s U - z = 1)
    (steps : ∀ i, L ≤ i → i ≤ U → s i - z = -1 ∨ s i - z = 1) : False := by
  have hl := (safe_left safe lo le (by omega) left
    (by rw [neg]; exact ⟨-1, by decide⟩)
    (fun i x y => steps i (by omega) y)).2 (by omega)
  have hu := (safe_right safe (by omega) le hi right
    (by rw [pos]; exact ⟨0, by decide⟩)
    (fun i x y => steps i x (by omega))).1 (by omega)
  omega

/-- A shift by two rows negates the relevant steps. -/
theorem gap_shift {x y : ℕ → ℤ} {l u w : ℕ}
    (h : ∀ i, l ≤ i → i ≤ u → x (w+i) = -y i) :
    (∑ i ∈ Icc (w+l) (w+u), x i) = -(∑ i ∈ Icc l u, y i) := by
  rw [add_comm w l, add_comm w u, ← Finset.map_add_right_Icc, Finset.sum_map,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨il,iu⟩ := Finset.mem_Icc.mp hi
  change x (i+w) = -y i
  rw [add_comm, h i il iu]

/-- The terminal marker of the first row and the initial marker of the
second row must carry the same transition bit. -/
theorem gap_match
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {j : ℕ} (hj : j=1 ∨ j=2) (fj : f j = 1)
    (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0)
    (init : ∀ i, i ≤ j+2 → B i = B 0)
    {c : ℤ} (bc : c=0 ∨ c=1)
    (ca : ∀ i, 2 ≤ i → i < r-1 → f i ≠ f (i+1) → A i = c ∧ A (i+1) = c)
    {k : ℕ} (jk : j < k) (ku : k ≤ r-4) (fk : f k = 1)
    (tail : ∀ i, k < i → i < r → f i = 0) :
    c = B 0 := by
  have ak := ca k (by omega) (by omega) (by rw [fk, tail (k+1) (by omega) (by omega)]; decide)
  have front (i : ℕ) (hi : i < j) : f i = 0 := by
    by_cases e : i = 0
    · exact e.symm ▸ f0
    exact early i (by omega) (by omega) (by omega)
  have boundary (i : ℕ) (hi : i < j) : B i = B 0 := init i (by omega)
  by_contra ne
  have bd := bb 0 (by omega)
  have ea : (c=0 ∧ B 0=1) ∨ (c=1 ∧ B 0=0) := by omega
  rcases ea with h | h
  · apply gap_opposite safe (L:=k+1) (U:=r+j-1) (z:=1)
      (by omega) (by omega) (by omega)
    · rw [Nat.add_sub_cancel, s0 k (by omega)]; omega
    · rw [Nat.sub_add_cancel (by omega), s1 j (by omega), init j (by omega)]; omega
    · rw [s0 (k+1) (by omega), tail (k+1) (by omega) (by omega)]; omega
    · rw [show r+j-1 = r+(j-1) by omega, s1 (j-1) (by omega),
        front (j-1) (by omega), boundary (j-1) (by omega)]; omega
    · intro i l u
      by_cases q : i < r
      · rw [s0 i q, tail i (by omega) q]
        have := ba i q
        omega
      obtain ⟨v,hv,eq⟩ : ∃ v, v < j ∧ i = r+v := ⟨i-r, by omega, by omega⟩
      rw [eq, s1 v (by omega), front v hv, boundary v hv]
      omega
  · apply gap_opposite safe (L:=2*r+k+1) (U:=3*r+j-1) (z:=-1)
      (by omega) (by omega) (by omega)
    · rw [Nat.add_sub_cancel, s2 k (by omega)]; omega
    · rw [Nat.sub_add_cancel (by omega), s3 j (by omega), init j (by omega)]; omega
    · rw [show 2*r+k+1 = 2*r+(k+1) by omega, s2 (k+1) (by omega),
        tail (k+1) (by omega) (by omega)]; omega
    · rw [show 3*r+j-1 = 3*r+(j-1) by omega, s3 (j-1) (by omega),
        front (j-1) (by omega), boundary (j-1) (by omega)]; omega
    · intro i l u
      by_cases q : i < 3*r
      · obtain ⟨v,vl,vu,eq⟩ : ∃ v, k < v ∧ v < r ∧ i = 2*r+v :=
          ⟨i-2*r, by omega, by omega, by omega⟩
        rw [eq, s2 v vu, tail v vl vu]
        have := ba v vu
        omega
      obtain ⟨v,hv,eq⟩ : ∃ v, v < j ∧ i = 3*r+v := ⟨i-3*r, by omega, by omega⟩
      rw [eq, s3 v (by omega), front v hv, boundary v hv]
      omega

/-- For the marker in column two, the final step before the next zero
can have size three. The preceding even sum then leaves a deficit of one,
exactly balanced by the extra step before the first zero. -/
theorem gap_deficit {r : ℕ} (hr : 16 ≤ r) (hr2 : Even r) {s : ℕ → ℤ}
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (before : s (r+1) - 1 = 1) (start : s (r+2) = 1)
    (units : ∀ i, r+3 ≤ i → i ≤ 2*r → s i - 1 = -1 ∨ s i - 1 = 1)
    (extra : s (2*r+1) - 1 = -1 ∨ s (2*r+1) - 1 = -3)
    (stop : s (2*r+2) = 1)
    (pos : 0 < ∑ i ∈ Icc (r+3) (2*r), (s i - 1)) : False := by
  obtain ⟨t,ht⟩ := hr2
  have neg := (safe_right safe (l:=r+3) (u:=2*r+1) (c:=1)
    (by omega) (by omega) (by omega) stop
    (by rcases extra with e | e
        · exact ⟨-1, by omega⟩
        · exact ⟨-2, by omega⟩)
    (fun i l u => units i l (by omega))).2 (by omega)
  have parity := unit_parity (v:=fun i => s i - 1) (l:=r+3) (u:=2*r) (by
    intro i l u
    rcases units i l u with e | e
    · exact ⟨-1, by omega⟩
    · exact ⟨0, by omega⟩)
  have split := sum_Icc_split (fun i => s i - 1) (s:=r+3) (m:=2*r) (e:=2*r+1)
    (by omega) (by omega)
  rw [Finset.Icc_self, Finset.sum_singleton] at split
  have deficit : (∑ i ∈ Icc (r+3) (2*r+1), (s i - 1)) = -1 := by omega
  have miss := safe_ne safe (l:=r+1) (u:=2*r+1) (by omega) (by omega) (by omega)
    ⟨t, by omega⟩ 1
  rw [sum_Icc_split (fun i => s i - 1) (m:=r+2) (by omega) (by omega),
    sum_Icc_split (fun i => s i - 1) (m:=r+1) (by omega) (by omega),
    Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton] at miss
  rw [show r+2+1=r+3 by omega, show r+1+1=r+2 by omega] at miss
  omega

/-- If the transition bit of the middle row is one, a zero at the
initial marked column in the third row violates both gap signs. -/
theorem gap_low
    {r : ℕ} (hr : 16 ≤ r) (hr2 : Even r) {f A B s : ℕ → ℤ}
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0)
    (a0 : A 0 = 0)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {j : ℕ} (hj : j=1 ∨ j=2) (fj : f j = 1)
    (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0)
    (init : ∀ i, i ≤ j+2 → B i = B 0)
    {k : ℕ} (jk : j ≤ k) (ku : k ≤ r-4) (fk : f k = 1)
    (tail : ∀ i, k < i → i < r → f i = 0)
    (bk : B k = B 0 ∧ B (k+1) = B 0)
    (one : B 0 = 1) (aj : A j = 0) (eq : j=2 → k=j) : False := by
  have left : s (r+k) = 1 := by rw [s1 k (by omega), fk, bk.1, one]; decide
  have first : s (r+k+1) - 1 = 1 := by
    rw [show r+k+1 = r+(k+1) by omega, s1 (k+1) (by omega),
      tail (k+1) (by omega) (by omega), bk.2, one]
    decide
  have endval : s (2*r) = 0 := by simpa [f0, a0] using s2 0 (by omega)
  have right : s (2*r+j) = 1 := by rw [s2 j (by omega), fj, aj]; decide
  have units (i : ℕ) (lo : r+k+1 ≤ i) (hi : i ≤ 2*r) :
      s i - 1 = -1 ∨ s i - 1 = 1 := by
    by_cases he : i = 2*r
    · rw [he, endval]; decide
    obtain ⟨v,vl,vu,ev⟩ : ∃ v, k < v ∧ v < r ∧ i = r+v :=
      ⟨i-r, by omega, by omega, by omega⟩
    rw [ev, s1 v vu, tail v vl vu]
    have := bb v vu
    omega
  have pos := (safe_left safe (l:=r+k+1) (u:=2*r) (c:=1)
    (by omega) (by omega) (by omega) (by rw [Nat.add_sub_cancel, left])
    (by rw [first]; exact ⟨0, by decide⟩)
    (fun i l u => units i (by omega) u)).1 (by omega)
  rcases hj with j1 | j2
  · subst j
    have neg := (safe_right safe (l:=r+k+1) (u:=2*r) (c:=1)
      (by omega) (by omega) (by omega) right (by rw [endval]; exact ⟨-1, by decide⟩)
      (fun i l u => units i l (by omega))).2 (by omega)
    omega
  · have hk := eq j2
    subst k
    subst j
    have prev : s (r+1) - 1 = 1 := by
      rw [s1 1 (by omega), early 1 (by omega) (by omega) (by omega), init 1 (by omega), one]
      decide
    refine gap_deficit hr hr2 safe prev left units ?_ right pos
    rw [s2 1 (by omega), early 1 (by omega) (by omega) (by omega)]
    have := ba 1 (by omega)
    omega

/-- With a one at the first column of A, the zero at the third-row
marker makes the shifted sum positive. Its unshifted counterpart must
therefore be negative. -/
theorem gap_high
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (f0 : f 0 = 0)
    (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (f1 : f 1 = 1) (a1 : A 1 = 1) (b0 : B 0 = 1)
    {u : ℕ} (lu : 2 ≤ u) (uu : u ≤ r)
    (flat : ∀ i, 2 ≤ i → i ≤ u → i < r → f i = 0) :
    (∑ i ∈ Icc 2 u, (s i - 1)) < 0 := by
  have r0 : s r = 2 := by simpa [f0, b0] using s1 0 (by omega)
  have m0 : s (2*r) = 0 := by simpa [f0, a0] using s2 0 (by omega)
  have t0 : s (3*r) = -2 := by simpa [f0, b0] using s3 0 (by omega)
  have zero : s (2*r+1) = -1 := by
    rw [s2 1 (by omega), f1, a1]
    omega
  have shift (i : ℕ) (l : 2 ≤ i) (h : i ≤ u) :
      s (2*r+i) - (-1) = -(s i - 1) := by
    by_cases hi : i < r
    · rw [s2 i hi, s0 i hi, flat i l h hi]
      omega
    have e : i = r := by omega
    rw [e, show 2*r+r=3*r by omega, t0, r0]
    omega
  have units (k : ℕ) (l : 2*r+2 ≤ k) (h : k ≤ 2*r+u) :
      s k - (-1) = -1 ∨ s k - (-1) = 1 := by
    obtain ⟨i,il,iu,e⟩ : ∃ i, 2 ≤ i ∧ i ≤ u ∧ k = 2*r+i :=
      ⟨k-2*r, by omega, by omega, by omega⟩
    rw [e, shift i il iu]
    by_cases hi : i < r
    · rw [s0 i hi, flat i il iu hi]
      have := ba i hi
      omega
    rw [show i=r by omega, r0]
    omega
  have next : s (2*r+2) - (-1) = 1 := by
    have miss := safe_ne safe (l:=2*r) (u:=2*r+2) (by omega) (by omega) (by omega)
      ⟨1, by omega⟩ (-1)
    rw [sum_Icc_split (fun i => s i - (-1)) (m:=2*r) (by omega) (by omega),
      Finset.Icc_self, Finset.sum_singleton,
      sum_Icc_split (fun i => s i - (-1)) (m:=2*r+1) (by omega) (by omega),
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton] at miss
    rw [show 2*r+1+1=2*r+2 by omega] at miss
    have := units (2*r+2) le_rfl (by omega)
    omega
  have pos := (safe_left safe (l:=2*r+2) (u:=2*r+u) (c:=-1)
    (by omega) (by omega) (by omega)
    (by rw [show 2*r+2-1=2*r+1 by omega, zero])
    (by rw [next]; exact ⟨0, by decide⟩)
    (fun i l h => units i (by omega) h)).1 (by omega)
  have neg := gap_shift (x:=fun i => s i - (-1)) (y:=fun i => s i - 1)
    (w:=2*r) (l:=2) (u:=u) shift
  omega

/-- The first subsequent marker, if present, bounds a positive sum in
the first row by the horizontal sign rule. With no further marker the
same conclusion follows at the end of the row. -/
theorem gap_positive
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (f0 : f 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    (fj : f 1 = 1) (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ 1 → f i = 0)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (one : B 0 = 1) (b1 : B 1 = B 0) {c : ℤ}
    (matchBit : (∃ k, 1 < k ∧ k < r ∧ f k = 1) → c = B 0)
    (pos : ∀ l, 5 ≤ l → l ≤ r-4 → f l = 1 → (∀ i, 1 < i → i < l → f i = 0) →
      c = 1 → 0 < ∑ i ∈ Icc 2 (l-1), (2*A i - 1)) :
    ∃ u, 2 ≤ u ∧ u ≤ r ∧ (∀ i, 2 ≤ i → i ≤ u → i < r → f i = 0) ∧
      0 < ∑ i ∈ Icc 2 u, (s i - 1) := by
  by_cases later : ∃ k, 1 < k ∧ k < r ∧ f k = 1
  · let l := Nat.find later
    have spec : 1 < l ∧ l < r ∧ f l = 1 := Nat.find_spec later
    have ll : 5 ≤ l := by
      by_contra h
      have := early l (by omega) (by omega) (by omega)
      omega
    have lu : l ≤ r-4 := by
      by_contra h
      have := late l (by omega) (by omega)
      omega
    have zeros (i : ℕ) (il : 1 < i) (iu : i < l) : f i = 0 := by
      rcases bf i (by omega) with z | z
      · exact z
      exact False.elim (Nat.find_min later iu ⟨il, by omega, z⟩)
    refine ⟨l-1, by omega, by omega, fun i a b _ => zeros i a (by omega), ?_⟩
    have eq : (∑ i ∈ Icc 2 (l-1), (s i - 1)) =
        ∑ i ∈ Icc 2 (l-1), (2*A i - 1) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
      rw [s0 i (by omega), zeros i a (by omega), zero_add]
    rw [eq]
    exact pos l ll lu spec.2.2 zeros ((matchBit later).trans one)
  · have zeros (i : ℕ) (l : 2 ≤ i) (h : i < r) : f i = 0 := by
      rcases bf i h with z | z
      · exact z
      exact False.elim (later ⟨i,l,h,z⟩)
    refine ⟨r, by omega, le_rfl, fun i a _ b => zeros i a b, ?_⟩
    have r0 : s r = 2 := by simpa [f0, one] using s1 0 (by omega)
    have r1 : s (r+1) = 1 := by
      rw [s1 1 (by omega), fj, b1, one]
      omega
    refine (safe_right safe (l:=2) (u:=r) (c:=1)
      le_rfl (by omega) (by omega) r1 (by exact ⟨0, by omega⟩) ?_).1 (by omega)
    intro i l h
    rw [s0 i h, zeros i l h]
    have := ba i h
    omega

/-- Select the final marked column and record the trailing zeros. -/
theorem gap_last {r j : ℕ} (hr : 16 ≤ r) {f : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (jl : j < r) (fj : f j = 1) :
    ∃ k, j ≤ k ∧ k ≤ r-4 ∧ f k = 1 ∧ ∀ i, k < i → i < r → f i = 0 := by
  let S := (Finset.range r).filter (fun i => f i = 1)
  have start : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jl, fj⟩
  have ne : S.Nonempty := ⟨j,start⟩
  let k := S.max' ne
  have mk : k ∈ S := S.max'_mem ne
  obtain ⟨m,fk⟩ := Finset.mem_filter.mp mk
  have kr := Finset.mem_range.mp m
  have bound : k ≤ r-4 := by
    by_contra h
    have := late k (by omega) kr
    omega
  refine ⟨k, S.le_max' _ start, bound, fk, ?_⟩
  intro i il iu
  rcases bf i iu with h | h
  · exact h
  have mi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr iu,h⟩
  exact False.elim (il.not_ge (S.le_max' _ mi))

/-- The gaps crossing the two middle seams force the transition bit
of B to vanish. If there is a second marked column the transition bit
of A must agree with it. -/
theorem central_gaps
    {r : ℕ} (hr : 16 ≤ r) (hr2 : Even r) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (safe : ∀ l u : ℕ, 2 ≤ l → l < u → u ≤ 4*r-2 → Odd (u-l+1) →
      ¬ (↑(u-l+1 : ℕ) : ℤ) ∣ ∑ i ∈ Icc l u, s i)
    {j : ℕ} (hj : j=1 ∨ j=2) (fj : f j = 1)
    (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (init : ∀ i, i ≤ j+2 → B i = B 0)
    (two : j=2 → A 2 = 0)
    {c : ℤ} (bc : c=0 ∨ c=1)
    (ca : ∀ i, 2 ≤ i → i < r-1 → f i ≠ f (i+1) → A i = c ∧ A (i+1) = c)
    (cb : ∀ i, 0 ≤ i → i < r-2 → f i ≠ f (i+1) → B i = B 0 ∧ B (i+1) = B 0)
    (pos : ∀ l, 5 ≤ l → l ≤ r-4 → f l = 1 → (∀ i, j < i → i < l → f i = 0) →
      c = 1 → 0 < ∑ i ∈ Icc 2 (l-1), (2*A i - 1))
    : B 0 = 0 ∧ ((∃ k, j < k ∧ k < r ∧ f k = 1) → c = 0) := by
  obtain ⟨k,jk,ku,fk,tail⟩ := gap_last hr bf late (by omega) fj
  have equal : (∃ v, j < v ∧ v < r ∧ f v = 1) → c = B 0 := by
    rintro ⟨v,vl,vu,fv⟩
    have jlt : j < k := by
      by_contra h
      have := tail v (by omega) vu
      omega
    exact gap_match hr ba bb f0 s0 s1 s2 s3 safe hj fj early init bc ca jlt ku fk tail
  have zero : B 0 = 0 := by
    rcases bb 0 (by omega) with e | one
    · exact e
    exfalso
    rcases ba j (by omega) with aj | aj
    · have bk := cb k (by omega) (by omega)
        (by rw [fk, tail (k+1) (by omega) (by omega)]; decide)
      refine gap_low hr hr2 ba bb f0 a0 s1 s2 safe hj fj early init jk ku fk tail bk one aj ?_
      intro j2
      by_contra h
      have ec := equal ⟨k, by omega, by omega, fk⟩
      have atj := ca j (by omega) (by omega)
        (by rw [fj, early (j+1) (by omega) (by omega) (by omega)]; decide)
      omega
    · have j1 : j = 1 := by
        rcases hj with j1 | j2
        · exact j1
        have := two j2
        rw [j2] at aj
        omega
      subst j
      obtain ⟨u,lu,uu,flat,positive⟩ :=
        gap_positive hr bf ba f0 s0 s1 safe fj early late one (init 1 (by omega)) equal pos
      have negative := gap_high hr ba f0 a0 s0 s1 s2 s3 safe fj aj one lu uu flat
      omega
  exact ⟨zero, fun h => (equal h).trans zero⟩

end InteriorBits

namespace InteriorBits

/-- A triple containing a marked column cannot be constant in the first
bit, because a run of three ones is ruled out. The second bit is therefore
constant, with value read at a transition inside the triple. -/
theorem near_transition {r lo hi : ℕ} (hr : 16 ≤ r) (hu : r-2 ≤ hi)
    {f C : ℕ → ℤ} {z : ℤ}
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (short : ∀ i, i+2 ≤ r-2 → f i = 1 → f (i+1) = 1 → f (i+2) ≠ 1)
    (change : ∀ i, lo ≤ i → i < hi → f i ≠ f (i+1) → C i = z ∧ C (i+1) = z)
    (triple : ∀ i, lo ≤ i → i+2 ≤ hi →
      ((f i=f (i+1) ∧ f (i+1)=f (i+2)) ↔ ¬ (C i=C (i+1) ∧ C (i+1)=C (i+2))))
    {i k : ℕ} (il : lo ≤ i) (iu : i < r) (mark : f i = 1)
    (kl : lo ≤ k) (left : k ≤ i+1) (right : i ≤ k+1) : C k = z := by
  have bound : i ≤ r-4 := by
    by_contra h
    have := late i (by omega) iu
    omega
  let t := min i k
  have tl : lo ≤ t := le_min il kl
  have tu : t+2 ≤ r-2 := by unfold t; omega
  have first : f t = 1 ∨ f (t+1) = 1 := by
    rcases (show i = t ∨ i = t+1 by unfold t; omega) with e | e
    · exact Or.inl (e ▸ mark)
    · exact Or.inr (e ▸ mark)
  have mixed : ¬ (f t=f (t+1) ∧ f (t+1)=f (t+2)) := by
    intro same
    exact short t tu (by omega) (by omega) (by omega)
  have common : C t=C (t+1) ∧ C (t+1)=C (t+2) := by
    by_contra h
    exact mixed ((triple t tl (by omega)).mpr h)
  have start : C t = z := by
    by_cases h : f t = f (t+1)
    · have next : f (t+1) ≠ f (t+1+1) := fun e => mixed ⟨h,e⟩
      exact common.1.trans (change (t+1) (by omega) (by omega) next).1
    exact (change t tl (by omega) h).1
  rcases (show k=t ∨ k=t+1 by unfold t; omega) with e | e
  · rw [e, start]
  · rw [e, ← common.1, start]

/-- The last three columns supply a high entry. At every marked column
and its immediate neighbors in the relevant row the entry is low. -/
theorem low_near_support {r : ℕ} (hr : 16 ≤ r) {f A B : ℕ → ℤ}
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    {j : ℕ} (hj : j=1 ∨ j=2)
    (early : ∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (two : j=2 → A 2 = 0)
    {c : ℤ} (ca : ∀ i, 2 ≤ i → i < r-1 → f i ≠ f (i+1) → A i = c ∧ A (i+1) = c)
    (cb : ∀ i, 0 ≤ i → i < r-2 → f i ≠ f (i+1) → B i = B 0 ∧ B (i+1) = B 0)
    (zero : B 0 = 0 ∧ ((∃ k, j < k ∧ k < r ∧ f k = 1) → c = 0))
    (short : ∀ i, i+2 ≤ r-2 → f i = 1 → f (i+1) = 1 → f (i+2) ≠ 1)
    (ta : ∀ i, 2 ≤ i → i+2 ≤ r-1 →
      ((f i=f (i+1) ∧ f (i+1)=f (i+2)) ↔ ¬ (A i=A (i+1) ∧ A (i+1)=A (i+2))))
    (tb : ∀ i, 0 ≤ i → i+2 ≤ r-2 →
      ((f i=f (i+1) ∧ f (i+1)=f (i+2)) ↔ ¬ (B i=B (i+1) ∧ B (i+1)=B (i+2)))) :
    (∃ i, r-3 ≤ i ∧ i ≤ r-1 ∧ A i = 1) ∧
    (∀ i, 2 ≤ i → i < r → f i = 1 →
      ∀ k, 2 ≤ k → k < r → k ≤ i+1 → i ≤ k+1 → A k = 0) ∧
    (∀ i, 0 ≤ i → i < r → f i = 1 →
      ∀ k, 0 ≤ k → k < r → k ≤ i+1 → i ≤ k+1 → B k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have last := (ta (r-3) (by omega) (by omega)).mp (by
      rw [late (r-3) le_rfl (by omega), late (r-3+1) (by omega) (by omega),
        late (r-3+2) (by omega) (by omega)]
      exact ⟨rfl,rfl⟩)
    by_contra h
    have vanish (i : ℕ) (l : r-3 ≤ i) (u : i ≤ r-1) : A i = 0 :=
      (ba i (by omega)).resolve_right (fun e => h ⟨i,l,u,e⟩)
    apply last
    rw [vanish (r-3) le_rfl (by omega), vanish (r-3+1) (by omega) (by omega),
      vanish (r-3+2) (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  · intro i il iu mark k kl _ left right
    have h := near_transition hr (by omega : r-2 ≤ r-1) late short ca ta
      il iu mark kl left right
    apply h.trans
    by_cases newer : j < i
    · exact zero.2 ⟨i,newer,iu,mark⟩
    have j2 : j = 2 := by omega
    have i2 : i = 2 := by omega
    rw [i2] at mark
    have edge := ca 2 le_rfl (by omega)
      (by rw [mark, early 3 (by omega) (by omega) (by omega)]; decide)
    exact edge.1.symm.trans (two j2)
  · intro i il iu mark k kl _ left right
    exact (near_transition hr le_rfl late short cb tb il iu mark kl left right).trans zero.1

end InteriorBits

open InteriorPairs
open InteriorIdentity

namespace InteriorBits

/-- A median chord cannot be blocked solely by defects that lie
strictly among low bits. A balanced singleton at any defect slides
one place to the right and a blocked triple shortens to a singleton. -/
theorem surrounded_median {m : ℕ} (hm : 5 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1))
    (pos : ∃ z, 4 ≤ z ∧ z ≤ q-4 ∧ a z/q = 1)
    (low : ∀ t, 2 ≤ t → t ≤ q-2 → a t % q ≠ t →
      ∀ k, 2 ≤ k → k < q → k ≤ t+1 → t ≤ k+1 → a k/q = 0) : False := by
  have hq : 16 ≤ q := eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  let v (t : ℕ) := a t / q
  let P (n : ℕ) := ∑ t ∈ Icc 1 n, a t / q
  have step (i : ℕ) : P (i+1) = P i + v (i+1) :=
    sum_Icc_last (fun t => a t / q) (by omega)
  have mono (i j : ℕ) (le : i ≤ j) : P i ≤ P j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [step]; exact ih.trans (Nat.le_add_right _ _)
  have cap (i : ℕ) (lo : 1 ≤ i) (hi : i < q) : v i ≤ 1 := by
    subst q
    exact (top_bit (by omega) ha lo hi).2.2.2
  have inc (i : ℕ) (hi : i+1 < q) : P i ≤ P (i+1) ∧ P (i+1) ≤ P i + 1 := by
    rw [step]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add le_rfl (cap _ (by omega) hi)⟩
  have fixed (t : ℕ) (tl : 2 ≤ t) (tu : t ≤ q-2) (ht : v t = 1) : a t % q = t := by
    by_contra bad
    have hv : v t = 0 := low t tl tu bad t tl (by omega) (by omega) (by omega)
    omega
  have hthree (i : ℕ) (hl : 1 ≤ i) (hu : i+3 ≤ q-2) : P (i+3) < P i+3 := by
    rw [step (i+2), step (i+1), step i]
    change P i + v (i+1) + v (i+2) + v (i+3) < P i + 3
    have b1 := cap (i+1) (by omega) (by omega)
    have b2 := cap (i+2) (by omega) (by omega)
    have b3 := cap (i+3) (by omega) (by omega)
    by_contra bad
    have col : v (i+1) = v (i+2) ∧ v (i+2) = v (i+3) := by omega
    have off := (paired_window hm ha h eq (s:=i+1) (by omega) hu).mpr col
    rw [fixed (i+1) (by omega) (by omega) (by omega),
      fixed (i+2) (by omega) (by omega) (by omega),
      fixed (i+3) (by omega) (by omega) (by omega)] at off
    exact off (triple_line (i+1))
  obtain ⟨z, zl, zu, ze⟩ := pos
  have jump : P z = P (z-1) + 1 := by
    have e := step (z-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at e
    exact e.trans (by change P (z-1) + a z/q = _; rw [ze])
  have block (k : ℕ) (kl : 1 ≤ k) (ku : k+1 < q) (balance : P k + P (k+1) = P (q-1)) :
      False := by
    have slide (i : ℕ) (li : k ≤ i) (ui : i+1 < q) : P i + P (i+1) = P (q-1) := by
      induction i, li using Nat.le_induction with
      | base => exact balance
      | succ i li ih =>
        have e := ih (by omega)
        have wrong : a (i+1) % q ≠ i+1 := by
          intro ok
          apply fixed_chord hm ha h eq (i:=i) (j:=i+1) (by omega) (Or.inl rfl) e
          intro t lo hi
          rw [show t=i+1 by omega, ok]
        have x : v (i+1) = 0 := low (i+1) (by omega) (by omega) wrong (i+1)
          (by omega) (by omega) (by omega) (by omega)
        have y : v (i+2) = 0 := low (i+1) (by omega) (by omega) wrong (i+2)
          (by omega) (by omega) (by omega) (by omega)
        have p1 : P (i+1) = P i := by rw [step i, x, add_zero]
        have p2 : P (i+2) = P (i+1) := by rw [step (i+1), y, add_zero]
        exact (show P (i+1) + P (i+2) = P i + P (i+1) from congrArg₂ (· + ·) p1 p2).trans e
    have endp := slide (q-2) (by omega) (by omega)
    rw [show q-2+1=q-1 by omega] at endp
    have := mono z (q-2) (by omega)
    omega
  obtain ⟨i, j, hj, hd, hc⟩ := median_chord P hq (by simp [P]) inc hthree
  have il : 1 ≤ i := by
    by_contra bad
    have zero : P i = 0 := by rw [show i=0 by omega]; simp [P]
    have k := mono j (z-1) (by omega)
    have := mono z (q-1) (by omega)
    omega
  rcases hd with one|three
  · subst j
    exact block i il hj hc
  subst j
  have iu : i+3 ≤ q-2 := by
    by_contra bad
    have h₀ := mono z i (by omega)
    rw [show i+3=q-1 by omega] at hc
    omega
  by_cases fix : ∀ t, i < t → t ≤ i+3 → a t % q = t
  · exact fixed_chord hm ha h eq hj (Or.inr rfl) hc fix
  push Not at fix
  obtain ⟨t, tl, tu, ne⟩ := fix
  have lk (k : ℕ) (l : k ≤ t+1) (u : t ≤ k+1) (li : 2 ≤ k) (ki : k < q) : v k = 0 :=
    low t (by omega) (by omega) ne k li ki l u
  have b := lk (i+2) (by omega) (by omega) (by omega) (by omega)
  by_cases first : t=i+1
  · have e := lk (i+1) (by omega) (by omega) (by omega) (by omega)
    apply block (i+2) (by omega) hj
    rw [step (i+1), step i, b, e, add_zero, add_zero]
    exact hc
  have e := lk (i+3) (by omega) (by omega) (by omega) (by omega)
  rw [step (i+2), step (i+1), e, b, add_zero, add_zero] at hc
  exact block i il (by omega) hc

end InteriorBits

open InteriorPairs

namespace InteriorBits

/-- In the first two rows the support of f consists of the possible
defects of the projection modulo 2r. Read the high bits from A and B. -/
theorem read_rows {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {r : ℕ} (hr : 16 ≤ r) (eq : 2*r = 2^(m-1)) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (rep : ∀ i, 1 ≤ i → i < 4*r → (a i : ℤ) = i + (r:ℤ)*s i)
    (late : ∀ i, r-3 ≤ i → i < r → f i = 0)
    (pos : ∃ i, r-3 ≤ i ∧ i ≤ r-1 ∧ A i = 1)
    (lowA : ∀ i, 2 ≤ i → i < r → f i = 1 →
      ∀ k, 2 ≤ k → k < r → k ≤ i+1 → i ≤ k+1 → A k = 0)
    (lowB : ∀ i, 0 ≤ i → i < r → f i = 1 →
      ∀ k, 0 ≤ k → k < r → k ≤ i+1 → i ≤ k+1 → B k = 0) : False := by
  have regular {t : ℕ} (lo : 1 ≤ t) (hi : t < 2*r) (w : s t = 0 ∨ s t = 2) :
      a t % (2*r) = t := by
    have e := rep t lo (by omega)
    rcases w with h0|h2
    · rw [h0, mul_zero, add_zero] at e
      rw [show a t = t by omega, Nat.mod_eq_of_lt hi]
    rw [h2] at e
    rw [show a t = t+2*r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  apply surrounded_median (by omega) ha h eq
  · obtain ⟨z, zl, zu, one⟩ := pos
    refine ⟨z, by omega, by omega, ?_⟩
    have e := rep z (by omega) (by omega)
    rw [s0 _ (by omega), late z zl (by omega), one] at e
    have h1 := (Nat.one_le_div_iff (by omega : 0 < 2*r)).mpr (show 2*r ≤ a z by omega)
    have h2 := (top_bit (by omega) ha (t:=z) (by omega) (by omega)).2.2.2
    rw [← eq] at h2
    exact Nat.le_antisymm h2 h1
  intro t tl tu bad k kl ku lk uk
  apply Nat.div_eq_of_lt
  have e := rep k (by omega) (by omega)
  by_cases first : t < r
  · have ft : f t = 1 := by
      rcases bf t first with z|o
      · apply False.elim
        apply bad
        apply regular (by omega) (by omega)
        rw [s0 _ first,z]
        have := ba t first
        omega
      exact o
    have kt : k < r := by
      by_contra no
      have := late t (by omega) first
      omega
    rw [s0 _ kt, lowA t tl first ft k kl kt lk uk] at e
    rcases bf k kt with z|z <;> rw [z] at e <;> omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ t)
  have fi : f i = 1 := by
    rcases bf i (by omega) with z|o
    · apply False.elim
      apply bad
      apply regular (by omega) (by omega)
      rw [s1 _ (by omega), z]
      have := bb i (by omega)
      omega
    exact o
  have posi : 1 ≤ i := by
    by_contra no
    rw [show i=0 by omega] at fi
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ k)
  rw [s1 _ (by omega), lowB i (by omega) (by omega) fi j (by omega) (by omega)
    (by omega) (by omega)] at e
  rcases bf j (by omega) with z|z <;> rw [z] at e <;> omega

/-- Once the boundary is oriented, the horizontal transition constraints
and the two central gaps force the hypotheses of the median argument. -/
theorem oriented_impossible {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {r : ℕ} (hr : 16 ≤ r) (hr2 : Even r) (eq : 2*r = 2^(m-1)) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (rep : ∀ i, 1 ≤ i → i < 4*r → (a i : ℤ) = i + (r:ℤ)*s i)
    (start : ∃ j : ℕ, (j=1 ∨ j=2) ∧ f j = 1 ∧
        (∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0) ∧
        (∀ i, r-3 ≤ i → i < r → f i = 0) ∧
        (∀ i, i ≤ j+2 → B i = B 0) ∧ (j=2 → A 2 = 0)) : False := by
  have n : 2^m = 4*r := by
    have := pow_succ_pred (by omega : 1 ≤ m)
    omega
  have safe := safe_rows (n ▸ h) rep
  have first := pair_first hr s0 s2 safe
  have second := pair_second hr s1 s3 safe
  have fx := fun i (_ : 2 ≤ i) (u : i ≤ r-1) => bf i (by omega)
  have ax := fun i (_ : 2 ≤ i) (u : i ≤ r-1) => ba i (by omega)
  have fy := fun i (_ : 0 ≤ i) (u : i ≤ r-2) => bf i (by omega)
  have by' := fun i (_ : 0 ≤ i) (u : i ≤ r-2) => bb i (by omega)
  obtain ⟨c,bc,ca⟩ := horizontal_common (by omega) fx ax first
  obtain ⟨d,_,cd⟩ := horizontal_common (by omega) fy by' second
  obtain ⟨j,hj,fj,early,late,init,two⟩ := start
  have trans : f (j-1) ≠ f (j-1+1) := by
    rw [show j-1+1=j by omega,fj]
    rcases hj with e|e
    · rw [e, show 1-1=0 by decide,f0]; decide
    rw [early _ (by omega) (by omega) (by omega)]
    decide
  have bd : B 0 = d := (init (j-1) (by omega)).symm.trans
    (cd (j-1) (by omega) (by omega) trans).1
  rw [← bd] at cd
  have pos := horizontal_pos hr bf ba hj ca first
  have zero := central_gaps hr hr2 bf ba bb f0 a0 s0 s1 s2 s3 safe hj fj early late init two bc ca cd pos
  have short := horizontal_no111 hr bf bb f0 hj early late second
  obtain ⟨point,left,right⟩ := low_near_support hr ba hj early late two ca cd zero short
    (fun _ l u => horizontal_three fx ax first l u)
    (fun _ l u => horizontal_three fy by' second l u)
  exact read_rows hm ha h hr eq bf ba bb f0 s0 s1 rep late point left right

end InteriorBits

namespace InteriorBits

/-- Reflect both indices and values. The signed displacements are
reversed and negated, and the two upper rows of bits exchange roles.
Column zero is handled separately, keeping its central bit unchanged. -/
theorem flip_data {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)))
    {r : ℕ} (hr : 16 ≤ r) {f A B s : ℕ → ℤ}
    (bf : ∀ i, i < r → f i = 0 ∨ f i = 1)
    (ba : ∀ i, i < r → A i = 0 ∨ A i = 1)
    (bb : ∀ i, i < r → B i = 0 ∨ B i = 1)
    (f0 : f 0 = 0) (a0 : A 0 = 0)
    (s0 : ∀ i, i < r → s i = f i + 2*A i)
    (s1 : ∀ i, i < r → s (r+i) = -f i + 2*B i)
    (s2 : ∀ i, i < r → s (2*r+i) = f i - 2*A i)
    (s3 : ∀ i, i < r → s (3*r+i) = -f i - 2*B i)
    (n : 2^m = 4*r)
    (rep : ∀ i, 1 ≤ i → i < 4*r → (a i : ℤ) = i + (r:ℤ)*s i)
    (opp : ∃ j : ℕ, (j=1 ∨ j=2) ∧ f (r-j) = 1 ∧
        (∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f (r-i) = 0) ∧
        (∀ i, r-3 ≤ i → i < r → f (r-i) = 0) ∧
        (∀ i, i ≤ j+2 → (if i=0 then B 0 else A (r-i)) = B 0) ∧
        (j=2 → B (r-2) = 0)) :
    ∃ f A B s : ℕ → ℤ,
      (∀ i, i < r → f i = 0 ∨ f i = 1) ∧
      (∀ i, i < r → A i = 0 ∨ A i = 1) ∧
      (∀ i, i < r → B i = 0 ∨ B i = 1) ∧
      f 0 = 0 ∧ A 0 = 0 ∧
      (∀ i, i < r → s i = f i + 2*A i) ∧
      (∀ i, i < r → s (r+i) = -f i + 2*B i) ∧
      (∀ i, i < r → s (2*r+i) = f i - 2*A i) ∧
      (∀ i, i < r → s (3*r+i) = -f i - 2*B i) ∧
      (∀ i, 1 ≤ i → i < 4*r → ((↑(2^m-1+1-a (2^m-1+1-i) : ℕ)) : ℤ) = i + (r:ℤ)*s i) ∧
      ∃ j : ℕ, (j=1 ∨ j=2) ∧ f j = 1 ∧
        (∀ i, 1 ≤ i → i ≤ 4 → i ≠ j → f i = 0) ∧
        (∀ i, r-3 ≤ i → i < r → f i = 0) ∧
        (∀ i, i ≤ j+2 → B i = B 0) ∧ (j=2 → A 2 = 0) := by
  let F (i : ℕ) := if i=0 then 0 else f (r-i)
  let U (i : ℕ) := if i=0 then 0 else B (r-i)
  let V (i : ℕ) := if i=0 then B 0 else A (r-i)
  let w (t : ℕ) := if t=0 then 0 else -s (4*r-t)
  refine ⟨F, U, V, w, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases e : i=0
    · exact Or.inl (by simp [F, e])
    · simp only [F, if_neg e]
      exact bf (r-i) (by omega)
  · intro i hi
    by_cases e : i=0
    · exact Or.inl (by simp [U, e])
    · simp only [U, if_neg e]
      exact bb (r-i) (by omega)
  · intro i hi
    by_cases e : i=0
    · simp only [V, if_pos e]
      exact bb 0 (by omega)
    · simp only [V, if_neg e]
      exact ba (r-i) (by omega)
  · intro i hi
    by_cases e : i=0
    · simp [w,F,U,e]
    simp only [w,F,U, if_neg e, show 4*r-i=3*r+(r-i) by omega, s3 (r-i) (by omega)]
    omega
  · intro i hi
    by_cases e : i=0
    · subst i
      have z : s (3*r) = -f 0 - 2*B 0 := s3 0 (by omega)
      simp only [w,F,V, if_pos rfl, add_zero, if_neg (by omega : r ≠ 0),
        show 4*r-r=3*r by omega, z, f0]
      omega
    simp only [w,F,V, if_neg e, if_neg (by omega : r+i ≠ 0),
      show 4*r-(r+i)=2*r+(r-i) by omega, s2 (r-i) (by omega)]
    omega
  · intro i hi
    by_cases e : i=0
    · subst i
      have z : s (2*r) = f 0 - 2*A 0 := s2 0 (by omega)
      simp only [w,F,U, if_pos rfl, add_zero, if_neg (by omega : 2*r ≠ 0),
        show 4*r-2*r=2*r by omega, z, f0, a0]
      omega
    simp only [w,F,U, if_neg e, if_neg (by omega : 2*r+i ≠ 0),
      show 4*r-(2*r+i)=r+(r-i) by omega, s1 (r-i) (by omega)]
    omega
  · intro i hi
    by_cases e : i=0
    · subst i
      have z : s r = -f 0 + 2*B 0 := s1 0 (by omega)
      simp only [w,F,V, if_pos rfl, add_zero, if_neg (by omega : 3*r ≠ 0),
        show 4*r-3*r=r by omega, z, f0]
      omega
    simp only [w,F,V, if_neg e, if_neg (by omega : 3*r+i ≠ 0),
      show 4*r-(3*r+i)=r-i by omega, s0 (r-i) (by omega)]
    omega
  · intro i il iu
    have size : 64 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have total : 2^m-1+1=4*r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^m), n]
    have bound := ha.mapsTo (show 4*r-i ∈ Set.Icc 1 (2^m-1) from ⟨by omega, by omega⟩)
    have upper : a (4*r-i) ≤ 4*r := by have := bound.2; omega
    simp only [w, if_neg (by omega : i ≠ 0), total]
    rw [Nat.cast_sub upper, rep (4*r-i) (by omega) (by omega),
      Nat.cast_sub (show i ≤ 4*r by omega), mul_neg]
    omega
  · obtain ⟨j, hj, fj, early, late, init, two⟩ := opp
    refine ⟨j, hj, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [F, if_neg (by omega : j ≠ 0)]
      exact fj
    · intro i il iu ne
      simp only [F, if_neg (by omega : i ≠ 0)]
      exact early i il iu ne
    · intro i il iu
      simp only [F, if_neg (by omega : i ≠ 0)]
      exact late i il iu
    · exact init
    · exact two

end InteriorBits

namespace InteriorPairs

/-- At size sixteen, a known column fixes the next one modulo
twice their dyadic distance. The remaining digit is read by division. -/
theorem strict_digit {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {i j d : ℕ} (hi : 1 ≤ i ∧ i < 8) (hj : 1 ≤ j ∧ j ≤ 8)
    (hd : d=1 ∨ d=2 ∨ d=4) (addr : i%(2*d)=(j+d)%(2*d)) :
    ∃ k, k < 8/d ∧ (b j+d)%(2*d)+2*d*k = b i := by
  have il : i ≤ 2^4-1 := by omega
  have jl : j ≤ 2^4-1 := by omega
  have iso (r : ℕ) (l : 1 ≤ r) (u : r < 4) :
      b i % 2^r = b j % 2^r ↔ i % 2^r = j % 2^r :=
    iso_iff l u hb hi.1 il hj.1 jl
  have h₁ : b i % 2 = b j % 2 ↔ i % 2 = j % 2 := iso 1 (by decide) (by decide)
  have h₂ : b i % 4 = b j % 4 ↔ i % 4 = j % 4 := iso 2 (by decide) (by decide)
  have h₃ : b i % 8 = b j % 8 ↔ i % 8 = j % 8 := iso 3 (by decide) (by decide)
  have corr : b i%(2*d)=(b j+d)%(2*d) := by
    rcases hd with rfl|rfl|rfl <;> omega
  have bound : 1 ≤ b i ∧ b i ≤ 15 := bmem hb.1 hi.1 il
  refine ⟨b i/(2*d), ?_, ?_⟩
  · clear corr addr h₁ h₂ h₃
    rcases hd with rfl|rfl|rfl <;> omega
  · rw [← corr, Nat.mod_add_div]

/- The kernel enumerates 8·4·4·2·2·2·2 choices at columns 1..7.
Column 8 is fixed. Starts 3..11 need only the first five partners.
The test searches for a mark with no two marks separated by at least
two positions. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
theorem strict_sixteen {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^4-1)) (Set.Icc 1 (2^4-1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2^4-1 → 1 ≤ t → t ≤ 2^4-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (seed : ∃ i, 3 ≤ i ∧ i+2 ≤ 2^4-3 ∧ ¬ 3 ∣ b i + b (i+1) + b (i+2)) :
    ∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ 2^4-3 ∧
      (¬ 3 ∣ b i + b (i+1) + b (i+2)) ∧ ¬ 3 ∣ b j + b (j+1) + b (j+2) := by
  let pick (d x : ℕ) (f : ℕ → Bool) :=
    (List.range (8/d)).any fun k => f ((x+d)%(2*d)+2*d*k)
  let test (g : ℕ → Bool) :=
    (List.range 9).any g && !((List.range 7).any fun i =>
      g i && (List.range (7-i)).any fun j => g (i+j+2))
  let sums (x₁ x₂ x₃ x₄ x₅ x₆ x₇ m : ℕ) :=
    let x₉ := (x₁+8)%16
    let x₁₀ := (x₂+8)%16
    let x₁₁ := (x₃+8)%16
    let x₁₂ := (x₄+8)%16
    let x₁₃ := (x₅+8)%16
    [x₃+x₄+x₅, x₄+x₅+x₆, x₅+x₆+x₇, x₆+x₇+m, x₇+m+x₉,
      m+x₉+x₁₀, x₉+x₁₀+x₁₁, x₁₀+x₁₁+x₁₂, x₁₁+x₁₂+x₁₃]
  let mark (xs : List ℕ) (i : ℕ) := xs.getD i 0 % 3 != 0
  let search (pick : ℕ → ℕ → (ℕ → Bool) → Bool) (m : ℕ) :=
    pick 1 m fun x₁ =>
    pick 2 m fun x₂ =>
    pick 2 x₁ fun x₃ =>
    pick 4 m fun x₄ =>
    pick 4 x₁ fun x₅ =>
    pick 4 x₂ fun x₆ =>
    pick 4 x₃ fun x₇ =>
    test (mark (sums x₁ x₂ x₃ x₄ x₅ x₆ x₇ m))
  have run : search pick 8 = false := by decide +kernel
  have mid : b 8 = 8 := a_half (m:=4) (by decide) hb
  have take {i j d : ℕ} (hi : 1 ≤ i ∧ i < 8) (hj : 1 ≤ j ∧ j ≤ 8)
      (hd : d=1 ∨ d=2 ∨ d=4) (addr : i%(2*d)=(j+d)%(2*d))
      {f : ℕ → Bool} (rest : f (b i) = true) : pick d (b j) f = true := by
    obtain ⟨k,hk,eq⟩ := strict_digit hb hi hj hd addr
    exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by rw [eq]; exact rest⟩
  have paired (i : ℕ) (l : 1 ≤ i) (u : i < 8) : (b i+8)%16=b (i+8) := by
    have x : 1 ≤ b i ∧ b i ≤ 15 := bmem hb.1 l (by omega)
    have y : 1 ≤ b (i+8) ∧ b (i+8) ≤ 15 := bmem hb.1 (by omega) (by omega)
    have z := paired_choices (m:=4) (by decide) hb (r:=8) rfl l u
    omega
  let g := mark (sums (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8))
  have read (i : ℕ) (u : i < 9) :
      g i = true ↔ ¬ 3 ∣ b (i+3) + b (i+4) + b (i+5) := by
    unfold g mark sums
    simp only [paired 1 (by decide) (by decide), paired 2 (by decide) (by decide),
      paired 3 (by decide) (by decide), paired 4 (by decide) (by decide),
      paired 5 (by decide) (by decide), bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
    interval_cases i <;> rfl
  by_contra bad
  have path (P : ℕ → ℕ → (ℕ → Bool) → Bool)
      (take : ∀ {i j d : ℕ}, 1 ≤ i ∧ i < 8 → 1 ≤ j ∧ j ≤ 8 →
        (d=1 ∨ d=2 ∨ d=4) → i%(2*d)=(j+d)%(2*d) →
        ∀ {f : ℕ → Bool}, f (b i) = true → P d (b j) f = true) :
      search P (b 8) = true := by
    unfold search
    refine take (i:=1) (j:=8) (d:=1) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=2) (j:=8) (d:=2) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=3) (j:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=4) (j:=8) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=5) (j:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=6) (j:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    refine take (i:=7) (j:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) ?_
    change test g = true
    have yes : (List.range 9).any g = true := by
      obtain ⟨i,il,iu,nz⟩ := seed
      refine List.any_eq_true.mpr ⟨i-3, List.mem_range.mpr (by omega), (read (i-3) (by omega)).mpr ?_⟩
      rw [show i-3+3=i by omega, show i-3+4=i+1 by omega, show i-3+5=i+2 by omega]
      exact nz
    have no : ((List.range 7).any fun i =>
        g i && (List.range (7-i)).any fun j => g (i+j+2)) ≠ true := by
      intro h
      obtain ⟨i, im, hi⟩ := List.any_eq_true.mp h
      obtain ⟨v, w⟩ := Bool.and_eq_true_iff.mp hi
      obtain ⟨j, jm, z⟩ := List.any_eq_true.mp w
      have iu := List.mem_range.mp im
      have ju := List.mem_range.mp jm
      exact bad ⟨i+3, i+j+2+3, by omega, by omega, by omega,
        (read i (by omega)).mp v, (read (i+j+2) (by omega)).mp z⟩
    unfold test
    rw [yes, Bool.true_and]
    simpa using no
  have hit := path pick take
  rw [mid, run] at hit
  contradiction

end InteriorPairs

open InteriorPairs

namespace InteriorPairs

/-- A clean upper row fixes every column except the last two. Either
remaining transposition creates two marks at distance at least two. -/
theorem strict_upper {b : ℕ → ℕ} {p : ℕ} (hp : 16 ≤ p) (hn : ¬ 3 ∣ p)
    (mid : b p = p)
    (pair : ∀ i, 1 ≤ i → i < p →
      (b i = i ∧ b (i+p) = i+p) ∨ (b i = i+p ∧ b (i+p) = i))
    (clean : ∀ i, p ≤ i → i+2 ≤ 2*p-3 → 3 ∣ b i + b (i+1) + b (i+2))
    (near : ∀ i j, 3 ≤ i → i+2 ≤ j → j+2 ≤ 2*p-3 →
      (¬ 3 ∣ b i + b (i+1) + b (i+2)) → (¬ 3 ∣ b j + b (j+1) + b (j+2)) → False) :
    ∀ t, 3 ≤ t → t ≤ 2*p-3 → b t = t := by
  have high (i : ℕ) (hi : i < p) : b (p+i) = i ∨ b (p+i) = i+p := by
    by_cases z : i=0
    · simp [z,mid]
    rw [add_comm p i]
    exact (pair i (by omega) hi).symm.imp And.right And.right
  have straight (i : ℕ) (iu : i+2 ≤ p-3) :
      b (p+i+1) = b (p+i)+1 ∧ b (p+i+2) = b (p+i+1)+1 := by
    refine clean_projected_line (i:=i) hn (high i (by omega)) ?_ ?_
      (clean (p+i) (by omega) (by omega))
    · rw [add_assoc]; exact high (i+1) (by omega)
    · rw [add_assoc]; exact high (i+2) (by omega)
  have up (i : ℕ) (lo : p ≤ i) (hi : i ≤ 2*p-3) : b i = i := by
    induction i, lo using Nat.le_induction with
    | base => exact mid
    | succ i il ih =>
      have e : b (i+1) = b i+1 := by
        by_cases t : i=p
        · subst i
          exact (straight 0 (by omega)).1
        have v := (straight (i-p-1) (by omega)).2
        rw [show p+(i-p-1)+2=i+1 by omega, show p+(i-p-1)+1=i by omega] at v
        exact v
      rw [e, ih (by omega)]
  have low (i : ℕ) (l : 1 ≤ i) (u : i ≤ p-3) : b i = i := by
    have := up (i+p) (by omega) (by omega)
    have := pair i l (by omega)
    omega
  have f₄ := low (p-4) (by omega) (by omega)
  have f₃ := low (p-3) (by omega) (by omega)
  have f₂ := pair (p-2) (by omega) (by omega)
  have f₁ := pair (p-1) (by omega) (by omega)
  have v := up (p+1) (by omega) (by omega)
  have last : b (p-1) = p-1 := by
    by_contra bad
    apply near (p-3) (p-1) (by omega) (by omega) (by omega)
    · rw [show p-3+1=p-2 by omega, show p-3+2=p-1 by omega]
      omega
    · rw [show p-1+1=p by omega, show p-1+2=p+1 by omega]
      omega
  have pen : b (p-2) = p-2 := by
    by_contra bad
    apply near (p-4) (p-2) (by omega) (by omega) (by omega)
    · rw [show p-4+1=p-3 by omega, show p-4+2=p-2 by omega]
      omega
    · rw [show p-2+1=p-1 by omega, show p-2+2=p by omega]
      omega
  intro t l u
  by_cases e : t ≥ p
  · exact up t e u
  rcases show t ≤ p-3 ∨ t=p-2 ∨ t=p-1 by omega with h|h|h
  · exact low t (by omega) h
  · exact h ▸ pen
  exact h ▸ last

/-- For a lift of the identity, marks confined to two successive starts
would leave one of the two rows clean. Reflect both axes if necessary. -/
theorem strict_on_line {b : ℕ → ℕ} {p : ℕ} (hp : 16 ≤ p) (hn : ¬ 3 ∣ p)
    (mid : b p = p)
    (pair : ∀ i, 1 ≤ i → i < p →
      (b i = i ∧ b (i+p) = i+p) ∨ (b i = i+p ∧ b (i+p) = i))
    (near : ∀ i j, 3 ≤ i → i+2 ≤ j → j+2 ≤ 2*p-3 →
      (¬ 3 ∣ b i + b (i+1) + b (i+2)) → (¬ 3 ∣ b j + b (j+1) + b (j+2)) → False) :
    ∀ t, 3 ≤ t → t ≤ 2*p-3 → b t = t := by
  by_cases hi : ∀ i, p ≤ i → i+2 ≤ 2*p-3 → 3 ∣ b i + b (i+1) + b (i+2)
  · exact strict_upper hp hn mid pair hi near
  push Not at hi
  obtain ⟨k,kl,ku,mk⟩ := hi
  let c := fun t => 2*p-b (2*p-t)
  have cp (i : ℕ) (l : 1 ≤ i) (u : i < p) :
      (c i = i ∧ c (i+p) = i+p) ∨ (c i = i+p ∧ c (i+p) = i) := by
    unfold c
    rw [show 2*p-i=p-i+p by omega, show 2*p-(i+p)=p-i by omega]
    have := pair (p-i) (by omega) (by omega)
    omega
  have bound (t : ℕ) (l : 1 ≤ t) (u : t < 2*p) : b t < 2*p := by
    rcases lt_trichotomy t p with h|h|h
    · have := pair t l h
      omega
    · rw [h,mid]; omega
    have := pair (t-p) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ t)] at this
    omega
  have rev (i : ℕ) (l : 3 ≤ i) (u : i+2 ≤ 2*p-3) :
      3 ∣ c i + c (i+1) + c (i+2) ↔
        3 ∣ b (2*p-i-2)+b (2*p-i-2+1)+b (2*p-i-2+2) := by
    have x := bound (2*p-i) (by omega) (by omega)
    have y := bound (2*p-(i+1)) (by omega) (by omega)
    have z := bound (2*p-(i+2)) (by omega) (by omega)
    unfold c
    rw [show 2*p-i-2+2=2*p-i by omega, show 2*p-i-2+1=2*p-(i+1) by omega,
      show 2*p-i-2=2*p-(i+2) by omega]
    omega
  have right (i : ℕ) (l : p ≤ i) (u : i+2 ≤ 2*p-3) :
      3 ∣ c i + c (i+1) + c (i+2) := by
    apply (rev i (by omega) u).mpr
    by_contra bad
    exact near (2*p-i-2) k (by omega) (by omega) ku bad mk
  have cc : c p = p := by
    unfold c
    rw [show 2*p-p=p by omega,mid]
    omega
  have fixed := strict_upper hp hn cc cp right (fun i j il ij ju mi mj =>
    near (2*p-j-2) (2*p-i-2) (by omega) (by omega) (by omega)
      (fun e => mj ((rev j (by omega) ju).mpr e))
      (fun e => mi ((rev i il (by omega)).mpr e)))
  intro i l u
  have f := fixed (2*p-i) (by omega) (by omega)
  unfold c at f
  rw [show 2*p-(2*p-i)=i by omega] at f
  omega

end InteriorPairs

namespace InteriorPairs

/-- Strictly interior nonzero triples of a dyadic isometry either
do not exist or include two whose starts differ by at least two.
Project once. Each mark of the projection lifts to one of the two
rows. If the projection has none, use rigidity and the preceding lemma. -/
theorem strict_separation {m : ℕ} (hm : 4 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    (seed : ∃ i, 3 ≤ i ∧ i+2 ≤ 2^m-3 ∧ ¬ 3 ∣ b i + b (i+1) + b (i+2)) :
    ∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ 2^m-3 ∧
      (¬ 3 ∣ b i + b (i+1) + b (i+2)) ∧ ¬ 3 ∣ b j + b (j+1) + b (j+2) := by
  induction m,hm using Nat.le_induction generalizing b with
  | base => exact strict_sixteen hb seed
  | succ m hm ih =>
    let p := 2^m
    have hp : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hn : ¬ 3 ∣ p := fun d =>
      (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d)
    have hN : 2^(m+1) = 2*p := pow_succ_pred (by omega)
    have bar := isIso_bar (by omega) hb
    rw [hN] at seed ⊢
    let M := fun i => ¬ 3 ∣ b i + b (i+1) + b (i+2)
    let N := fun i => ¬ 3 ∣ b i % p + b (i+1) % p + b (i+2) % p
    have lift (i : ℕ) (l : 3 ≤ i) (u : i+2 ≤ p-3) (n : N i) : M i ∨ M (i+p) := by
      by_cases top : 3 ∣ b (i+p) + b (i+p+1) + b (i+p+2)
      · left
        intro clean
        exact n ((projected_triple (i:=i)
          (fun j jl ju => paired_image_sum (by omega) hb (p:=p) rfl (by omega) (by omega))
          top).mpr clean)
      exact Or.inr top
    by_cases mark : ∃ i, 3 ≤ i ∧ i+2 ≤ p-3 ∧ N i
    · obtain ⟨i,j,il,ij,ju,ni,nj⟩ := ih bar mark
      change j+2 ≤ p-3 at ju
      rcases lift i il (by omega) ni with a|a <;> rcases lift j (by omega) ju nj with d|d
      · exact ⟨i,j,il,ij,by omega,a,d⟩
      · exact ⟨i,j+p,il,by omega,by omega,a,d⟩
      · exact ⟨j,i+p,by omega,by omega,by omega,d,a⟩
      · exact ⟨i+p,j+p,by omega,by omega,by omega,a,d⟩
    obtain ⟨k,kl,ku,nk⟩ := seed
    have flat : ∀ i, 3 ≤ i → i+2 ≤ p-3 → 3 ∣ b i%p + b (i+1)%p + b (i+2)%p := by
      intro i il iu
      by_contra n
      exact mark ⟨i,il,iu,n⟩
    by_contra fail
    have near (i j : ℕ) (li : 3 ≤ i) (ij : i+2 ≤ j) (ju : j+2 ≤ 2*p-3) :
        M i → M j → False := fun a d => fail ⟨i,j,li,ij,ju,a,d⟩
    have mid : b p = p := a_half (by omega) hb
    rcases flat_rigidity hm bar flat with pos|neg
    · have fix := strict_on_line hp hn mid (fun i il iu => by
        have v := pair_values (by omega) hb (p:=p) rfl il iu
        rw [show b i%p=i from pos i il iu] at v
        exact v) near
      rw [fix k kl (by omega), fix (k+1) (by omega) (by omega), fix (k+2) (by omega) ku] at nk
      exact nk (triple_line k)
    let c := fun i => 2*p-b i
    have eq (i : ℕ) (l : 3 ≤ i) (u : i+2 ≤ 2*p-3) :
        (¬ 3 ∣ c i + c (i+1) + c (i+2)) ↔ M i := by
      have v := complement_triple hb.1 (i:=i) (by omega) (by omega)
      rw [hN] at v
      exact not_congr v
    have fix := strict_on_line (b:=c) hp hn (by unfold c; omega)
      (fun i il iu => by
        have v := pair_values (by omega) hb (p:=p) rfl il iu
        have n : b i%p + i = p := neg i il iu
        unfold c
        omega) (fun i j li ij ju mi mj => near i j li ij ju
          ((eq i li (by omega)).mp mi) ((eq j (by omega) ju).mp mj))
    apply (eq k kl ku).mpr nk
    rw [fix k kl (by omega), fix (k+1) (by omega) (by omega), fix (k+2) (by omega) ku]
    exact triple_line k

end InteriorPairs

namespace InteriorPairs

/-- When marked starts are isolated, each lower-level defect produces
a mark in each row within one position of its column. At least one of
the two marks lies exactly in that column. -/
theorem paired_defect {m : ℕ} (hm : 5 ≤ m) {b : ℕ → ℕ}
    (hb : Set.BijOn b (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j])
    {p : ℕ} (ep : p = 2^(m-1)) {M : ℕ → Prop}
    (mark : ∀ i, M i ↔ ¬ 3 ∣ b i + b (i+1) + b (i+2))
    (space : ∀ i j, 2 ≤ i → i < j → j+2 ≤ 2*p-2 → M i → M j → i+3 ≤ j)
    {t : ℕ} (lo : 3 ≤ t) (hi : t+2 ≤ p-3)
    (nz : ¬ 3 ∣ b t % p + b (t+1) % p + b (t+2) % p) :
    ∃ x y, 2 ≤ x ∧ x+2 ≤ p-2 ∧ 2 ≤ y ∧ y+2 ≤ p-2 ∧
      x ≤ y+1 ∧ y ≤ x+1 ∧ (x=t ∨ y=t) ∧ M x ∧ M (y+p) := by
  have one : M t ∨ M (t+p) := by
    by_cases g : 3 ∣ b (t+p) + b (t+p+1) + b (t+p+2)
    · left
      apply (mark t).mpr
      intro h
      exact nz ((projected_triple (i:=t)
        (fun j jl ju => paired_image_sum (by omega) hb ep (by omega) (by omega)) g).mpr h)
    exact Or.inr ((mark _).mpr g)
  have outer : ∃ z, t ≤ z+1 ∧ z ≤ t+1 ∧ M z ∧ M (t+p) ∨
      t ≤ z+1 ∧ z ≤ t+1 ∧ M t ∧ M (z+p) := by
    by_contra no
    have common : M t ↔ M (t+p) := by
      have same := middle_equiv (b:=b) (p:=p) (i:=t-1)
        (fun k kl ku => paired_choices (by omega) hb ep (by omega) (by omega))
        (by
          intro k hk
          constructor
          · by_contra bad
            have mk := (mark _).mpr bad
            rcases one with u|u
            · rcases hk with h|h
              · have := space k t (by omega) (by omega) (by omega) mk u
                omega
              · have := space t k (by omega) (by omega) (by omega) u mk
                omega
            exact no ⟨k, Or.inl ⟨by omega,by omega,mk,u⟩⟩
          · by_contra bad
            have mk := (mark _).mpr bad
            rcases one with u|u
            · exact no ⟨k, Or.inr ⟨by omega,by omega,u,mk⟩⟩
            rcases hk with h|h
            · have := space (k+p) (t+p) (by omega) (by omega) (by omega) mk u
              omega
            · have := space (t+p) (k+p) (by omega) (by omega) (by omega) u mk
              omega)
      rw [show t-1+1=t by omega] at same
      exact (mark t).trans ((not_congr same).trans (mark (t+p)).symm)
    have left := one.elim id common.mpr
    exact no ⟨t, Or.inl ⟨by omega,by omega,left,common.mp left⟩⟩
  obtain ⟨z,h⟩ := outer
  rcases h with ⟨l,u,x,y⟩|⟨l,u,x,y⟩
  · exact ⟨z,t,by omega,by omega,by omega,by omega,u,l,Or.inr rfl,x,y⟩
  exact ⟨t,z,by omega,by omega,by omega,by omega,l,u,Or.inl rfl,x,y⟩

/-- Separated defects cannot reuse one member of a matched pair.
Otherwise their partners in the other row are only two columns apart. -/
theorem match_two {p : ℕ} {M : ℕ → Prop}
    (space : ∀ i j, 2 ≤ i → i < j → j+2 ≤ 2*p-2 → M i → M j → i+3 ≤ j)
    {i j x y X Y : ℕ} (sep : i+2 ≤ j)
    (xl : 2 ≤ x) (_xu : x+2 ≤ p-2) (yl : 2 ≤ y) (yu : y+2 ≤ p-2)
    (xy : x ≤ y+1) (yx : y ≤ x+1) (atI : x=i ∨ y=i) (mx : M x) (my : M (y+p))
    (_Xl : 2 ≤ X) (Xu : X+2 ≤ p-2) (Yl : 2 ≤ Y) (Yu : Y+2 ≤ p-2)
    (XY : X ≤ Y+1) (YX : Y ≤ X+1) (atJ : X=j ∨ Y=j) (mX : M X) (mY : M (Y+p)) :
    x+3 ≤ X ∧ y+3 ≤ Y := by
  have a : x < X → x+3 ≤ X :=
    fun h => space x X xl h (by omega) mx mX
  have b : y < Y → y+3 ≤ Y := by
    intro h
    have := space (y+p) (Y+p) (by omega) (by omega) (by omega) my mY
    omega
  omega

end InteriorPairs

open InteriorPairs

namespace InteriorBits

/-- No lift of the identity through the two most significant bits
satisfies the interior block condition, even with both bits free. -/
theorem two_level_identity {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {r : ℕ} (er : r = 2^(m-2)) (flat : ∀ i, 1 ≤ i → i < r → a i % r = i) : False := by
  have hr : 16 ≤ r := er ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-2)
  have hr2 : Even r := by
    have g := pow_succ_pred (by omega : 1 ≤ m-2)
    exact ⟨2^(m-2-1), by omega⟩
  have eq : 2*r = 2^(m-1) := by rw [er]; exact (pow_succ_pred (by omega : 1 ≤ m-1)).symm
  have n : 2^m = 4*r := by have := pow_succ_pred (by omega : 1 ≤ m); omega
  obtain ⟨f,A,B,s,bf,ba,bb,f0,a0,s0,s1,s2,s3,rep⟩ := data_of_identity hm ha er flat
  have safe := safe_rows (n ▸ h) rep
  rcases bit_boundary hr bf ba bb f0 a0 s0 s1 s2 s3 safe with base|opp
  · exact oriented_impossible hm ha h hr hr2 eq bf ba bb f0 a0 s0 s1 s2 s3 rep base
  obtain ⟨F,C,D,w,bF,bC,bD,F0,C0,w0,w1,w2,w3,rw',norm⟩ :=
    flip_data hm ha.1 hr bf ba bb f0 a0 s0 s1 s2 s3 n rep opp
  exact oriented_impossible hm (iso_compl (iso_rev ha)) (irb_compl (iso_rev ha) (irb_rev h))
    hr hr2 eq bF bC bD F0 C0 w0 w1 w2 w3 rw' norm

/-- At the second projection there must be two strictly interior
nonzero triples with starts at least two apart. Flatness there would determine the lower bits up to
reflection, which can be undone by complementing the original outputs. -/
theorem lower_defects {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {r : ℕ} (er : r = 2^(m-2)) :
    ∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ r-3 ∧
      (¬ 3 ∣ a i%r + a (i+1)%r + a (i+2)%r) ∧ ¬ 3 ∣ a j%r + a (j+1)%r + a (j+2)%r := by
  let q := 2^(m-1)
  have eq : q = 2*r := by rw [er]; exact pow_succ_pred (by omega)
  have nq : 2^m = 2*q := pow_succ_pred (by omega)
  have hm2 : 2 ≤ m-1 := by omega
  have hh := isIso_bar hm2 (isIso_bar (by omega) ha)
  have dv : r ∣ q := eq.symm ▸ dvd_mul_left r 2
  have bar : Set.BijOn (fun t => a t % r) (Set.Icc 1 (2^(m-2)-1)) (Set.Icc 1 (2^(m-2)-1)) ∧
      ∀ j, 1 ≤ j → j < m-2 → ∀ s t, 1 ≤ s → s ≤ 2^(m-2)-1 → 1 ≤ t → t ≤ 2^(m-2)-1 →
          s ≡ t [MOD 2^j] → a s%r ≡ a t%r [MOD 2^j] := by
    have nh : m-1-1=m-2 := by omega
    rw [nh, ← er] at hh
    change r ∣ 2^(m-1) at dv
    simp only [Nat.mod_mod_of_dvd _ dv] at hh
    rw [← er]
    exact hh
  suffices seed : ∃ i, 3 ≤ i ∧ i+2 ≤ r-3 ∧ ¬ 3 ∣ a i%r + a (i+1)%r + a (i+2)%r by
    obtain ⟨t,l,u,v⟩ := seed
    obtain ⟨i,j,il,ij,ju,x,y⟩ := strict_separation (by omega) bar ⟨t,l,by omega,v⟩
    exact ⟨i,j,il,ij,by omega,x,y⟩
  by_contra! none
  rcases flat_rigidity (by omega) bar (fun i l u => none i l (by omega)) with id|co
  · exact two_level_identity hm ha h er (fun i l u => id i l (by omega))
  apply two_level_identity hm (iso_compl ha) (irb_compl ha h) er
  intro i l u
  have x := co i l (by omega)
  change a i%r + i = 2^(m-2) at x
  have nz : 1 ≤ a i % r := (bmem bar.1 (t:=i) l (by omega)).1
  have z1 : 1 ≤ a i % q := (top_bit (by omega) ha (t:=i) l (show i < q by omega)).1
  have z2 := Nat.mod_lt (a i) (by omega : 0 < q)
  have z3 := bmem ha.1 (t:=i) l (by omega)
  have cr := residue_sum_compl nq z3.1 (by omega) z1
  have r0 := Nat.mod_mod_of_dvd (a i) dv
  have inr := residue_sum_compl eq z1 z2 (by omega)
  rw [r0, show q-1+1-a i%q = (2^m-1+1-a i)%q by omega] at inr
  rw [Nat.mod_mod_of_dvd _ dv] at inr
  omega

end InteriorBits

open InteriorPairs
open InteriorBits

/-- A bounded gap. Four low entries are followed by a high one. Once
projected triples start having zero sum modulo three, this step asks that
they keep doing so through the last available start. -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-2)
    let c := fun i => a i % p
    (∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ p-3 ∧
      (¬ 3 ∣ c i + c (i+1) + c (i+2)) ∧ ¬ 3 ∣ c j + c (j+1) + c (j+2)) →
    ∀ s t : ℕ, 2 ≤ s → s+4 ≤ t → t+2 ≤ q-2 →
      a s < q → a (s+1) < q → a (s+2) < q → a (s+3) < q → q ≤ a (s+4) →
      (∀ i, s+1 < i → i < t → 3 ∣ b i + b (i+1) + b (i+2)) →
      3 ∣ b t + b (t+1) + b (t+2)

/-- A single interval of at least nine low entries. The two exterior strings of projected
triple sums vanish modulo three, so the residues on each flank are affine.
After reversing inputs we need only consider a nonempty left flank. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-2)
    let c := fun i => a i % p
    (∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ p-3 ∧
      (¬ 3 ∣ c i + c (i+1) + c (i+2)) ∧ ¬ 3 ∣ c j + c (j+1) + c (j+2)) →
    ∀ l u : ℕ, 3 ≤ l → l+6 ≤ u → u+2 ≤ q-2 →
      q ≤ a (l-1) →
      (∀ j, l ≤ j → j ≤ u+2 → a j < q) →
      (∀ i, 2 ≤ i → i < l → 3 ∣ b i + b (i+1) + b (i+2)) →
      (∀ i, u < i → i+2 ≤ q-2 → 3 ∣ b i + b (i+1) + b (i+2)) → False

/-- For isolated marks, exclude two matched pairs across the two rows
of length p. Within each matched pair the columns differ by at most one. -/
def H3 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
       s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i) →
    let q := 2^(m-1)
    let b := fun i => a i % q
    let p := 2^(m-2)
    let c := fun i => a i % p
    (∃ i j, 3 ≤ i ∧ i+2 ≤ j ∧ j+2 ≤ p-3 ∧
      (¬ 3 ∣ c i + c (i+1) + c (i+2)) ∧ ¬ 3 ∣ c j + c (j+1) + c (j+2)) →
    let M := fun i => ¬ 3 ∣ b i + b (i+1) + b (i+2)
    (∀ i, 2 ≤ i → i+3 ≤ q-2 → M i → ¬ M (i+1)) →
    ∀ x X y Y, 2 ≤ x → x+3 ≤ X → X+2 ≤ p-2 → 2 ≤ y → y+3 ≤ Y → Y+2 ≤ p-2 →
      x ≤ y+1 → y ≤ x+1 → X ≤ Y+1 → Y ≤ X+1 →
      M x → M X → M (y+p) → M (Y+p) → False

/-- At least one adjacent pair of starts exists. -/
theorem marked_pair (thin : H3) {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) :
    ∃ i, 2 ≤ i ∧ i+3 ≤ q-2 ∧
      (a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q) ∧
       a (i+1)/q = a (i+2)/q ∧ a (i+2)/q = a (i+3)/q := by
  have hm5 : 5 ≤ m := by omega
  let p := 2^(m-2)
  have hp : p = 2^(m-1-1) := rfl
  have hq : q = 2*p := eq.trans (pow_succ_pred (by omega))
  let b := fun i => a i % q
  let M := fun i => ¬ 3 ∣ b i + b (i+1) + b (i+2)
  have win (i : ℕ) (lo : 2 ≤ i) (hi : i+2 ≤ q-2) :
      M i ↔ a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q :=
    paired_window hm5 ha h eq lo hi
  by_contra no
  have isolated (i : ℕ) (l : 2 ≤ i) (u : i+3 ≤ q-2) (h₀ : M i) (h₁ : M (i+1)) : False :=
    no ⟨i,l,u,(win i l (by omega)).mp h₀,(win (i+1) (by omega) u).mp h₁⟩
  have space (i j : ℕ) (li : 2 ≤ i) (ij : i < j) (ju : j+2 ≤ 2*p-2)
      (mi : M i) (mj : M j) : i+3 ≤ j := by
    by_contra bad
    apply isolated i li (by omega) mi
    rcases show j=i+1 ∨ j=i+2 by omega with e|e
    · exact e ▸ mj
    subst j
    exact (win (i+1) (by omega) (by omega)).mpr
      ⟨((win i li (by omega)).mp mi).2,((win (i+2) (by omega) (by omega)).mp mj).1⟩
  have bar : Set.BijOn b (Set.Icc 1 (2^(m-1)-1)) (Set.Icc 1 (2^(m-1)-1)) ∧
      ∀ j, 1 ≤ j → j < m-1 → ∀ s t, 1 ≤ s → s ≤ 2^(m-1)-1 → 1 ≤ t → t ≤ 2^(m-1)-1 →
          s ≡ t [MOD 2^j] → b s ≡ b t [MOD 2^j] := by
    unfold b
    rw [eq]
    exact isIso_bar (by omega) ha
  have defect := lower_defects hm ha h (r:=p) rfl
  obtain ⟨i,j,il,ij,ju,d₁,d₂⟩ := defect
  have dv : p ∣ q := hq.symm ▸ dvd_mul_left p 2
  have get := fun t (l : 3 ≤ t) (u : t+2 ≤ p-3)
      (d : ¬ 3 ∣ a t%p + a (t+1)%p + a (t+2)%p) =>
    paired_defect (by omega) bar hp (M:=M) (fun _ => Iff.rfl) space l u (by
      unfold b
      simpa only [Nat.mod_mod_of_dvd _ dv] using d)
  obtain ⟨x,y,xl,xu,yl,yu,xy,yx,ti,mx,my⟩ := get i il (by omega) d₁
  obtain ⟨X,Y,Xl,Xu,Yl,Yu,XY,YX,tj,mX,mY⟩ := get j (by omega) ju d₂
  have apart := match_two space ij xl xu yl yu xy yx ti mx my Xl Xu Yl Yu XY YX tj mX mY
  subst q
  exact thin m hm a ha.1 ha.2 h (lower_defects hm ha h rfl) isolated x X y Y
    xl apart.1 Xu yl apart.2 Yu xy yx XY YX mx mX my mY

/-- An adjacent pair forces every intervening start to be marked. -/
theorem rightward (gap : H1) {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1))
    {x j : ℕ} (lx : 2 ≤ x)
    (px : a x/q = a (x+1)/q ∧ a (x+1)/q = a (x+2)/q)
    (px1 : a (x+1)/q = a (x+2)/q ∧ a (x+2)/q = a (x+3)/q)
    (pj : a j/q = a (j+1)/q ∧ a (j+1)/q = a (j+2)/q) (ju : j+2 ≤ q-2) :
    ∀ k, x ≤ k → k ≤ j → a k/q = a (k+1)/q ∧ a (k+1)/q = a (k+2)/q := by
  refine fill_right (P:=fun i => a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q)
    (q:=q) ?_ lx px px1 pj ju
  intro i t li it tu mono next nmono run last
  have e3 : a i/q = a (i+3)/q := (mono.1.trans mono.2).trans next.2
  have ne : a (i+4)/q ≠ a i/q := by
    intro e
    exact nmono ⟨next.2, e3.symm.trans e.symm⟩
  by_cases adj : t = i+3
  · subst t
    exact nmono ⟨next.2, last.1⟩
  obtain ⟨f, hf, hB, low, win⟩ := orient (by omega) ha h eq li (by omega)
  have h0 := (low i li (by omega)).mpr rfl
  have h1 := (low (i+1) (by omega) (by omega)).mpr mono.1.symm
  have h2 := (low (i+2) (by omega) (by omega)).mpr (mono.1.trans mono.2).symm
  have h3 := (low (i+3) (by omega) (by omega)).mpr e3.symm
  have h4 : q ≤ f (i+4) := Nat.le_of_not_gt fun e =>
    ne ((low (i+4) (by omega) (by omega)).mp e)
  apply (win t (by omega) tu).mpr last
  subst q
  apply gap m hm f hf.1 hf.2 hB (lower_defects hm hf hB rfl) i t li (by omega) tu h0 h1 h2 h3 h4
  intro k l u
  by_contra hn
  exact run k l u ((win k (by omega) (by omega)).mp hn)

/-- Fill from a neighbouring pair in both directions using reversal. -/
theorem starts_interval (gap : H1) (thin : H3) {m : ℕ} (hm : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q : ℕ} (eq : q = 2^(m-1)) :
    ∃ l u, 2 ≤ l ∧ l ≤ u ∧ u+2 ≤ q-2 ∧ ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      (a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q ↔ l ≤ i ∧ i ≤ u) := by
  have hm5 : 5 ≤ m := by omega
  obtain ⟨x, xl, xu, px, px1⟩ := marked_pair thin hm ha h eq
  apply one_interval (constant_window hm5 ha h eq)
  intro i j li ij ju mono nmono _ last
  apply nmono
  by_cases le : x ≤ i
  · exact rightward gap hm ha h eq xl px px1 last ju (i+1) (by omega) (by omega)
  have flip := fun k (lo : 2 ≤ k) (hi : k+2 ≤ q-2) => mirror hm5 ha eq lo hi
  have turn := flip (q-i-3) (by omega) (by omega)
  dsimp only at turn
  rw [show q-(q-i-3)-2=i+1 by omega] at turn
  apply turn.mp
  refine rightward gap hm (iso_rev ha) (irb_rev h) eq (x:=q-x-3) (j:=q-i-2)
    (by omega) ?_ ?_ ?_ (by omega) (q-i-3) (by omega) (by omega)
  · apply (flip (q-x-3) (by omega) (by omega)).mpr
    rw [show q-(q-x-3)-2=x+1 by omega]
    exact px1
  · apply (flip (q-x-3+1) (by omega) (by omega)).mpr
    rw [show q-(q-x-3+1)-2=x by omega]
    exact px
  · apply (flip (q-i-2) (by omega) (by omega)).mpr
    rw [show q-(q-i-2)-2=i by omega]
    exact mono

/-- An isolated nonzero projected triple must be at an end, yet a constant
triple occurs strictly inside. Two adjacent starts are impossible. Three force the excluded swap,
while four would force the excluded displacement on the odd positions.
Five and six fail the constraints on the next dyadic projections. -/
theorem starts_width {m : ℕ} (hm6 : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q = 2^(m-1)) (ll : 2 ≤ l) (uu : u+2 ≤ q-2)
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      (a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q ↔ l ≤ i ∧ i ≤ u)) : l+6 ≤ u := by
  have hm : 5 ≤ m := by omega
  subst q
  obtain ⟨s, sl, su, mono⟩ := constant_window hm ha h rfl
  have inS := (seg s (by omega) (by omega)).mp mono
  have exactSet (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ 2^(m-1)-2) :=
    (paired_window hm ha h rfl il iu).trans (seg i il iu)
  have bar := isIso_bar (by omega) ha
  by_contra narrow
  by_cases six : u = l+5
  · apply exact_six_impossible (by omega) bar (s:=l) ll (by omega)
    intro i il iu
    exact (exactSet i il iu).trans (by omega)
  by_cases five : u = l+4
  · apply exact_five_impossible (by omega) bar (s:=l) ll (by omega)
    intro i il iu
    exact (exactSet i il iu).trans (by omega)
  by_cases four : u = l+3
  · have z (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ 2^(m-1)-2) :=
      (exactSet i il iu).trans
        (show l ≤ i ∧ i ≤ u ↔ i=l ∨ i=l+1 ∨ i=l+2 ∨ i=l+3 by omega)
    obtain ⟨c, symm, shift⟩ := exact_four_classification hm ha h rfl ll (by omega) z
    exact no_shift_six hm ha h rfl symm shift
  by_cases triple : u = l+2
  · have z (i : ℕ) (il : 2 ≤ i) (iu : i+2 ≤ 2^(m-1)-2) :=
      (exactSet i il iu).trans (show l ≤ i ∧ i ≤ u ↔ i=l ∨ i=l+1 ∨ i=l+2 by omega)
    obtain ⟨c, symm, swap⟩ := exact_three_classification
      (by omega) bar ll (by omega) z rfl rfl
    exact no_transposition hm ha h rfl (pow_succ_pred (by omega)) symm swap
  by_cases pair : u = l+1
  · apply exact_two_impossible (by omega) bar (s:=l) (by omega) (by omega)
    intro i il iu
    exact (exactSet i il iu).trans (by omega)
  have nz := (exactSet s (by omega) (by omega)).mpr inS
  have endpt := singleton_boundary (by omega) bar (s:=s) (by omega) (by omega) nz
    (fun i il iu ne => by
      by_contra bad
      have := (exactSet i il iu).mp bad
      omega)
  omega

/-- Orient the single interval toward the lower half. A left overhang
would be exactly the configuration of the second step. -/
theorem reaches_left (edge : H2) {m : ℕ} (hm6 : 6 ≤ m) {a : ℕ → ℕ}
    (ha : Set.BijOn a (Set.Icc 1 (2^m-1)) (Set.Icc 1 (2^m-1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2^m-1 → 1 ≤ t → t ≤ 2^m-1 →
          s ≡ t [MOD 2^j] → a s ≡ a t [MOD 2^j])
    (h : ∀ s e, 2 ≤ s → s < e → e ≤ 2^m-2 → ¬ (e-s+1) ∣ ∑ i ∈ Icc s e, a i)
    {q l u : ℕ} (eq : q = 2^(m-1)) (ll : 2 ≤ l) (lu : l+6 ≤ u) (uu : u+2 ≤ q-2)
    (seg : ∀ i, 2 ≤ i → i+2 ≤ q-2 →
      (a i/q = a (i+1)/q ∧ a (i+1)/q = a (i+2)/q ↔ l ≤ i ∧ i ≤ u)) : l = 2 := by
  have hm : 5 ≤ m := by omega
  by_contra hn
  have span := span_of_starts (v:=fun i => a i/q) (l:=l) (u:=u) (by omega)
    (fun i li iu => (seg i (by omega) (by omega)).mpr ⟨li, iu⟩)
  obtain ⟨f, hf, hB, low, win⟩ := orient hm ha h eq ll (by omega)
  have left : q ≤ f (l-1) := by
    by_contra! bad
    have e := (low (l-1) (by omega) (by omega)).mp bad
    have g := span (l+1) (by omega) (by omega)
    have pair := (seg (l-1) (by omega) (by omega)).mp (by
      rw [show l-1+1=l by omega, show l-1+2=l+1 by omega]
      exact ⟨e, g.symm⟩)
    omega
  subst q
  apply edge m hm6 f hf.1 hf.2 hB (lower_defects hm6 hf hB rfl) l u (by omega) lu uu left
  · intro j jl ju
    exact (low j (by omega) (by omega)).mpr (span j jl ju)
  · intro i il iu
    by_contra bad
    have := (seg i il (by omega)).mp ((win i il (by omega)).mp bad)
    omega
  · intro i il iu
    by_contra bad
    have := (seg i (by omega) iu).mp ((win i (by omega) iu).mp bad)
    omega

theorem main : H1 → H2 → H3 → OMA.R_good_permutations_composite_mersenne_R1_H3_R1.H1 := by
  intro gap edge thin m hm a hb hi h
  let q := 2^(m-1)
  have hq : 16 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m-1)
  have ha := And.intro hb hi
  by_cases small : m=5
  · subst m
    obtain ⟨f,hf,hB,low,_⟩ := orient (m:=5) (by decide) ha h (q:=16) (r:=8) rfl
      (by decide) (by decide)
    have ff := InteriorSmall.normalized_small hf hB ((low 8 (by decide) (by decide)).mpr rfl)
    intro t tl tu
    change t ≤ 14 at tu
    have ht := (low t tl tu).mp (ff t tl tu)
    have h2 := (low 2 (by decide) (by decide)).mp (ff 2 (by decide) (by decide))
    change 16 ≤ a t ↔ 16 ≤ a 2
    omega
  have hm6 : 6 ≤ m := by omega
  obtain ⟨l, u, ll, _, uu, seg⟩ := starts_interval gap thin hm6 ha h (q:=q) rfl
  have lu := starts_width hm6 ha h (q:=q) (l:=l) (u:=u) rfl ll uu seg
  have left := reaches_left edge hm6 ha h (q:=q) (l:=l) (u:=u) rfl ll lu uu seg
  have right : q-u-2 = 2 := by
    apply reaches_left edge hm6 (iso_rev ha) (irb_rev h)
      (q:=q) (l:=q-u-2) (u:=q-l-2) rfl (by omega) (by omega) (by omega)
    intro i il iu
    exact (mirror hm ha (q:=q) rfl il iu).trans
      ((seg (q-i-2) (by omega) (by omega)).trans (by omega))
  have span := span_of_starts (v:=fun i => a i/q) (l:=l) (u:=u) (by omega)
    (fun i li iu => (seg i (by omega) (by omega)).mpr ⟨li, iu⟩)
  intro t tl tu
  change t ≤ q-2 at tu
  change q ≤ a t ↔ q ≤ a 2
  rw [← Nat.one_le_div_iff (by omega : 0 < q), ← Nat.one_le_div_iff (by omega : 0 < q)]
  have f : a t/q = a l/q := span t (by omega) (by omega)
  rw [f, left]

end OMA.R_good_permutations_composite_mersenne_R1_H3_R1_H1_R1
