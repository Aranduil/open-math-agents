import OMAReductions.R_oeis_a363381_R1_H2_R1

-- Reduction oeis-a363381.R1.H2.R1.H2.R1 of the opposite-edge step.
-- Credit: @sunidhiashtekar
-- Uses the split-prime distinction in the orientation analysis of @JinhyeokYun.
-- The side-spanning reduction of @ajghergich remains the parent target.

open OMA.S_oeis_a363381 Finset

namespace PrimeSquarePatterns

private def Enclosed (width height : ℕ) (P : Finset Cell) : Prop :=
  ∃ a b : ℤ, ∀ z ∈ P,
    a ≤ z.1 ∧ z.1 < a + width ∧ b ≤ z.2 ∧ z.2 < b + height

private def residueZero (q : ℕ) (z : Cell) : Prop := z.1 % q = 0 ∧ z.2 % q = 0

private instance (q : ℕ) : DecidablePred (residueZero q) := fun z =>
  inferInstanceAs (Decidable (z.1 % (q : ℤ) = 0 ∧ z.2 % (q : ℤ) = 0))

private theorem same_of_div_eq {q a x y : ℤ} (h : x % q = y % q)
    (d : (x - a) / q = (y - a) / q) : x = y := by
  have e : (x - a) % q = (y - a) % q := by
    calc
      (x - a) % q = (x % q - a % q) % q := Int.sub_emod ..
      _ = (y % q - a % q) % q := by rw [h]
      _ = (y - a) % q := (Int.sub_emod ..).symm
  have hx := Int.emod_add_mul_ediv (x - a) q
  have hy := Int.emod_add_mul_ediv (y - a) q
  rw [d, e] at hx
  omega

private theorem residue_card_bound {q w h : ℕ} (hq : 0 < q) {P : Finset Cell}
    (hP : Enclosed (q * w) (q * h) P) :
    (P.filter (residueZero q)).card ≤ w * h := by
  obtain ⟨a, b, enclosed⟩ := hP
  let f (z : Cell) := (((z.1 - a) / (q : ℤ)).toNat, ((z.2 - b) / (q : ℤ)).toNat)
  have bound {x c : ℤ} {n : ℕ} (hl : c ≤ x) (hu : x < c + ((q * n : ℕ) : ℤ)) :
      0 ≤ (x - c) / (q : ℤ) ∧ ((x - c) / (q : ℤ)).toNat < n := by
    have hqi : 0 < (q : ℤ) := by exact_mod_cast hq
    have hn : 0 ≤ (x - c) / (q : ℤ) := Int.ediv_nonneg (by omega) hqi.le
    refine ⟨hn, ?_⟩
    have hu' : (x - c) / (q : ℤ) < (n : ℤ) := by
      apply (Int.ediv_lt_iff_lt_mul hqi).2
      push_cast at hu
      nlinarith
    omega
  have maps : ∀ z ∈ P.filter (residueZero q), f z ∈ (range w).product (range h) := by
    intro z hz
    obtain ⟨hx, hx', hy, hy'⟩ := enclosed z (mem_filter.mp hz).1
    exact mem_product.mpr ⟨mem_range.mpr (bound hx hx').2, mem_range.mpr (bound hy hy').2⟩
  have inject : ∀ x ∈ P.filter (residueZero q), ∀ y ∈ P.filter (residueZero q),
      f x = f y → x = y := by
    intro x hx y hy eq
    obtain ⟨hlx, hux, hly, huy⟩ := enclosed x (mem_filter.mp hx).1
    obtain ⟨hlx', hux', hly', huy'⟩ := enclosed y (mem_filter.mp hy).1
    have rx := (mem_filter.mp hx).2
    have ry := (mem_filter.mp hy).2
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    change ((x.1 - a) / (q : ℤ)).toNat = ((y.1 - a) / (q : ℤ)).toNat at ex
    change ((x.2 - b) / (q : ℤ)).toNat = ((y.2 - b) / (q : ℤ)).toNat at ey
    refine Prod.ext (same_of_div_eq (a := a) (rx.1.trans ry.1.symm) ?_)
      (same_of_div_eq (a := b) (rx.2.trans ry.2.symm) ?_)
    · have := (bound hlx hux).1
      have := (bound hlx' hux').1
      omega
    · have := (bound hly huy).1
      have := (bound hly' huy').1
      omega
  simpa using card_le_card_of_injOn f maps inject

private theorem oriented_window (flip : Bool) {l x : ℤ} {w : ℕ}
    (hl : l ≤ x) (hu : x < l + w) :
    let low := if flip then 1 - (l + w) else l
    let value := if flip then -x else x
    low ≤ value ∧ value < low + w := by
  cases flip <;> simp_all
  omega

private theorem copy_enclosed {w h : ℕ} {P : Finset Cell} (hp : Enclosed w h P)
    (m : Motion) (v : Cell) : if m.swap then Enclosed h w (copy P m v)
      else Enclosed w h (copy P m v) := by
  obtain ⟨a, b, hp⟩ := hp
  obtain ⟨swap, fx, fy⟩ := m
  cases swap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨(if fx then 1 - (a + w) else a) + v.1,
      (if fy then 1 - (b + h) else b) + v.2, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hp x hx
    have hx' := oriented_window fx hx₁ hx₂
    have hy' := oriented_window fy hy₁ hy₂
    dsimp [Motion.move] at *
    omega
  · simp only [↓reduceIte]
    refine ⟨(if fx then 1 - (b + h) else b) + v.1,
      (if fy then 1 - (a + w) else a) + v.2, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hp x hx
    have hx' := oriented_window fx hy₁ hy₂
    have hy' := oriented_window fy hx₁ hx₂
    dsimp [Motion.move] at *
    omega

/-- The zero residue class of a square bounds the area of any common enclosing rectangle. -/
private theorem mesh_card_le_enclosed_area {p q w h k : ℕ} {P : Finset Cell} (hq : 0 < q)
    (pattern : IsPattern p P) (hp : Enclosed (q * w) (q * h) P)
    (mesh : ∀ j < k, q * j < p) : k * k ≤ p * (w * h) := by
  obtain ⟨_, _, m, v, _, _, covers⟩ := pattern
  let place (i : Fin p) := (copy P (m i) (v i)).filter (residueZero q)
  let lattice (z : ℕ × ℕ) : Cell := ((q * z.1 : ℕ), (q * z.2 : ℕ))
  have inject : Function.Injective lattice := by
    intro x y eq
    refine Prod.ext ?_ ?_
    · have e' : ((q * x.1 : ℕ) : ℤ) = ((q * y.1 : ℕ) : ℤ) := congrArg Prod.fst eq
      have e : q * x.1 = q * y.1 := by exact_mod_cast e'
      exact Nat.eq_of_mul_eq_mul_left hq e
    · have e' : ((q * x.2 : ℕ) : ℤ) = ((q * y.2 : ℕ) : ℤ) := congrArg Prod.snd eq
      have e : q * x.2 = q * y.2 := by exact_mod_cast e'
      exact Nat.eq_of_mul_eq_mul_left hq e
  have incl : ((range k).product (range k)).image lattice ⊆ (univ : Finset (Fin p)).biUnion place := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    obtain ⟨hj₁, hj₂⟩ := mem_product.mp hj
    have hb : lattice j ∈ board p := mem_image.mpr ⟨(q * j.1, q * j.2),
      mem_product.mpr ⟨mem_range.mpr (mesh _ (mem_range.mp hj₁)),
        mem_range.mpr (mesh _ (mem_range.mp hj₂))⟩, rfl⟩
    obtain ⟨i, hi⟩ := covers _ hb
    apply mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
    change lattice j ∈ (copy P (m i) (v i)).filter (residueZero q)
    exact mem_filter.mpr ⟨hi, by simp [residueZero, lattice]⟩
  have item (i : Fin p) : (place i).card ≤ w * h := by
    have hc := copy_enclosed hp (m i) (v i)
    split at hc
    · simpa [place, Nat.mul_comm h w] using residue_card_bound hq hc
    · exact residue_card_bound hq hc
  calc
    k * k = (((range k).product (range k)).image lattice).card := by
      rw [card_image_of_injective _ inject]
      change k * k = ((range k) ×ˢ (range k)).card
      simp
    _ ≤ ((univ : Finset (Fin p)).biUnion place).card := card_le_card incl
    _ ≤ ∑ i : Fin p, (place i).card := card_biUnion_le
    _ ≤ ∑ _ : Fin p, w * h := sum_le_sum fun i _ => item i
    _ = p * (w * h) := by simp

/-- A prototype inside a `q * w` by `q * h` window must have enough copies
of that window to cover the board's densest residue class. -/
private theorem ceiling_area_le {p q w h : ℕ} {P : Finset Cell} (hq : 0 < q) (hp : 0 < p)
    (pattern : IsPattern p P) (box : Enclosed (q * w) (q * h) P) :
    ((p - 1) / q + 1) ^ 2 ≤ p * (w * h) := by
  rw [pow_two]
  apply mesh_card_le_enclosed_area hq pattern box
  intro j hj
  have le := Nat.le_of_lt_succ hj
  have hdiv := Nat.mul_div_le (p - 1) q
  have hmul := Nat.mul_le_mul_left q le
  omega

end PrimeSquarePatterns

open OMA.S_oeis_a363381 Finset

namespace PrimeSquarePatterns

private def sign (x : ℤ) : ℤ := x.negOnePow.val

private theorem sign_add (x y : ℤ) : sign (x + y) = sign x * sign y := by
  simp [sign, Int.negOnePow_add]

private theorem sign_neg (x : ℤ) : sign (-x) = sign x := by simp [sign]

private theorem sign_sq (x : ℤ) : sign x ^ 2 = 1 := by
  have h := Int.abs_negOnePow x
  change |sign x| = 1 at h
  rcases le_or_gt 0 (sign x) with h' | h'
  · rw [abs_of_nonneg h'] at h
    simp [h]
  · rw [abs_of_neg h'] at h
    have e : sign x = -1 := by omega
    norm_num [e]

private def horizontal (P : Finset Cell) : ℤ := ∑ z ∈ P, sign z.1
private def vertical (P : Finset Cell) : ℤ := ∑ z ∈ P, sign z.2
private def checker (P : Finset Cell) : ℤ := ∑ z ∈ P, sign z.1 * sign z.2

private theorem motion_injective (m : Motion) (v : Cell) :
    Function.Injective fun z : Cell => m.move z + v := by
  obtain ⟨swap, fx, fy⟩ := m
  intro x y h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  all_goals
    cases swap <;> cases fx <;> cases fy <;> dsimp [Motion.move] at hx hy <;> omega

private theorem copy_weight (P : Finset Cell) (m : Motion) (v : Cell) :
    horizontal (copy P m v) = sign v.1 * (if m.swap then vertical P else horizontal P) ∧
    vertical (copy P m v) = sign v.2 * (if m.swap then horizontal P else vertical P) ∧
    checker (copy P m v) = sign v.1 * sign v.2 * checker P := by
  have sx (z : Cell) : sign (m.move z + v).1 = sign v.1 * (if m.swap then sign z.2 else sign z.1) := by
    obtain ⟨swap, fx, fy⟩ := m
    cases swap <;> cases fx <;> simp [Motion.move, sign_add, sign_neg, mul_comm]
  have sy (z : Cell) : sign (m.move z + v).2 = sign v.2 * (if m.swap then sign z.1 else sign z.2) := by
    obtain ⟨swap, fx, fy⟩ := m
    cases swap <;> cases fy <;> simp [Motion.move, sign_add, sign_neg, mul_comm]
  simp only [horizontal, vertical, checker, copy, sum_image (motion_injective m v).injOn]
  constructor
  · cases h : m.swap <;> simp only [↓reduceIte, Bool.false_eq_true, mul_sum] <;>
      apply sum_congr rfl <;> intro z _ <;> simpa [h] using sx z
  constructor
  · cases h : m.swap <;> simp only [↓reduceIte, Bool.false_eq_true, mul_sum] <;>
      apply sum_congr rfl <;> intro z _ <;> simpa [h] using sy z
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [sx, sy]
    cases h : m.swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem two_range (k : ℕ) : ∑ j ∈ range (2 * k), sign (j : ℤ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
    push_cast
    simp [sign]

private theorem odd_range {p : ℕ} (h : Odd p) : ∑ j ∈ range p, sign (j : ℤ) = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [sum_range_succ, two_range]
  push_cast
  simp [sign]

private theorem board_weights {p : ℕ} (hp : Odd p) :
    horizontal (board p) = p ∧ vertical (board p) = p ∧ checker (board p) = 1 := by
  have inject : Function.Injective (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ))) := by
    intro x y eq
    have ex : (x.1 : ℤ) = (y.1 : ℤ) := congrArg Prod.fst eq
    have ey : (x.2 : ℤ) = (y.2 : ℤ) := congrArg Prod.snd eq
    exact Prod.ext (by exact_mod_cast ex) (by exact_mod_cast ey)
  simp only [horizontal, vertical, checker, board, sum_image inject.injOn]
  constructor
  · change (∑ x ∈ range p ×ˢ range p, sign (x.1 : ℤ)) = (p : ℤ)
    rw [sum_product]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_sum, odd_range hp, mul_one]
  constructor
  · change (∑ x ∈ range p ×ˢ range p, sign (x.2 : ℤ)) = (p : ℤ)
    rw [sum_product]
    simp [odd_range hp]
  · change (∑ x ∈ range p ×ˢ range p, sign (x.1 : ℤ) * sign (x.2 : ℤ)) = 1
    rw [sum_product]
    simp [← mul_sum, odd_range hp]

private theorem sum_board_eq {p : ℕ} {P : Finset Cell} {m : Fin p → Motion} {v : Fin p → Cell}
    (inside : ∀ j, copy P (m j) (v j) ⊆ board p)
    (distinct : ∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (cover : ∀ z ∈ board p, ∃ j, z ∈ copy P (m j) (v j)) (weight : Cell → ℤ) :
    ∑ z ∈ board p, weight z = ∑ i : Fin p, ∑ z ∈ copy P (m i) (v i), weight z := by
  let piece (i : Fin p) := copy P (m i) (v i)
  have union : (univ : Finset (Fin p)).biUnion piece = board p := by
    ext z
    exact ⟨fun hz => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz; exact inside i hi,
      fun hz => by obtain ⟨i, hi⟩ := cover z hz; exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩⟩
  rw [← union, sum_biUnion]
  intro i _ j _ neq
  exact disjoint_iff_inter_eq_empty.mpr (distinct i j neq)

/-- A tile for an odd square must have an imbalance of at least three in one stripe direction. -/
private theorem not_both_stripes_balanced {p : ℕ} {P : Finset Cell} (hp : Odd p) (pgt : 1 < p)
    (pattern : IsPattern p P) : ¬ (|horizontal P| ≤ 1 ∧ |vertical P| ≤ 1) := by
  intro ⟨hx, hy⟩
  obtain ⟨_, _, m, v, inside, distinct, cover⟩ := pattern
  let piece (i : Fin p) := copy P (m i) (v i)
  have sx : ∑ i : Fin p, horizontal (piece i) = (p : ℤ) :=
    (sum_board_eq inside distinct cover fun z => sign z.1).symm.trans (board_weights hp).1
  have sy : ∑ i : Fin p, vertical (piece i) = (p : ℤ) :=
    (sum_board_eq inside distinct cover fun z => sign z.2).symm.trans (board_weights hp).2.1
  have sc : ∑ i : Fin p, checker (piece i) = 1 :=
    (sum_board_eq inside distinct cover fun z => sign z.1 * sign z.2).symm.trans (board_weights hp).2.2
  have xle (i : Fin p) : horizontal (piece i) ≤ 1 := by
    rw [(copy_weight P (m i) (v i)).1]
    apply (le_abs_self _).trans
    rw [abs_mul, show |sign (v i).1| = 1 from Int.abs_negOnePow _, one_mul]
    split <;> assumption
  have yle (i : Fin p) : vertical (piece i) ≤ 1 := by
    rw [(copy_weight P (m i) (v i)).2.1]
    apply (le_abs_self _).trans
    rw [abs_mul, show |sign (v i).2| = 1 from Int.abs_negOnePow _, one_mul]
    split <;> assumption
  have saturated (f : Fin p → ℤ) (le : ∀ i, f i ≤ 1) (total : ∑ i, f i = (p : ℤ))
      (i : Fin p) : f i = 1 := by
    by_contra neq
    have h : ∑ j : Fin p, f j < ∑ _ : Fin p, (1 : ℤ) :=
      sum_lt_sum (fun j _ => le j) ⟨i, mem_univ _, lt_of_le_of_ne (le i) neq⟩
    simp [total] at h
  have fixed (i : Fin p) : checker (piece i) = horizontal P * vertical P * checker P := by
    have w := copy_weight P (m i) (v i)
    have same : horizontal (piece i) * vertical (piece i) * checker (piece i) =
        horizontal P * vertical P * checker P := by
      change horizontal (copy P (m i) (v i)) * vertical (copy P (m i) (v i)) *
        checker (copy P (m i) (v i)) = _
      rw [w.1, w.2.1, w.2.2]
      calc
        _ = sign (v i).1 ^ 2 * sign (v i).2 ^ 2 *
            (horizontal P * vertical P * checker P) := by
          cases (m i).swap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
        _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul]
    simpa [saturated _ xle sx i, saturated _ yle sy i] using same
  simp_rw [fixed] at sc
  have e : (p : ℤ) * (horizontal P * vertical P * checker P) = 1 := by simpa using sc
  have d : (p : ℤ) ∣ 1 := ⟨_, e.symm⟩
  have d' : p ∣ 1 := by exact_mod_cast d
  have e' := Nat.dvd_one.mp d'
  omega

end PrimeSquarePatterns

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R1

open OMA.S_oeis_a363381 PrimeSquarePatterns

/-- The split-prime case, including unrestricted reflected placements. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ Q : Finset Cell, IsPattern p Q →
    (∀ q w h : ℕ, 0 < q → (∃ a b : ℤ, ∀ z ∈ Q,
      a ≤ z.1 ∧ z.1 < a + ((q * w : ℕ) : ℤ) ∧
      b ≤ z.2 ∧ z.2 < b + ((q * h : ℕ) : ℤ)) → ((p - 1) / q + 1) ^ 2 ≤ p * (w * h)) →
    (1 < |∑ z ∈ Q, z.1.negOnePow.val| ∨ 1 < |∑ z ∈ Q, z.2.negOnePow.val|) →
    (((∃ c ∈ Q, c.1 = 0) ∧ (∃ d ∈ Q, d.1 = (p : ℤ) - 1)) ∨
     ((∃ c ∈ Q, c.2 = 0) ∧ (∃ d ∈ Q, d.2 = (p : ℤ) - 1)))

/-- The inert-prime case, including unrestricted reflected placements. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ Q : Finset Cell, IsPattern p Q →
    (∀ q w h : ℕ, 0 < q → (∃ a b : ℤ, ∀ z ∈ Q,
      a ≤ z.1 ∧ z.1 < a + ((q * w : ℕ) : ℤ) ∧
      b ≤ z.2 ∧ z.2 < b + ((q * h : ℕ) : ℤ)) → ((p - 1) / q + 1) ^ 2 ≤ p * (w * h)) →
    (1 < |∑ z ∈ Q, z.1.negOnePow.val| ∨ 1 < |∑ z ∈ Q, z.2.negOnePow.val|) →
    (((∃ c ∈ Q, c.1 = 0) ∧ (∃ d ∈ Q, d.1 = (p : ℤ) - 1)) ∨
     ((∃ c ∈ Q, c.2 = 0) ∧ (∃ d ∈ Q, d.2 = (p : ℤ) - 1)))

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1.H2 := by
  intro split inert p hp ho Q pattern
  have hg := hp.one_lt
  have capacity (q w h : ℕ) (hq : 0 < q) (box : Enclosed (q * w) (q * h) Q) :=
    ceiling_area_le hq hp.pos pattern box
  have stripes : 1 < |horizontal Q| ∨ 1 < |vertical Q| := by
    by_contra! bad
    exact not_both_stripes_balanced ho hg pattern bad
  have residue : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨n, hn⟩ := ho
    omega
  exact residue.elim (fun h => split p hp h Q pattern capacity stripes)
    (fun h => inert p hp h Q pattern capacity stripes)

end OMA.R_oeis_a363381_R1_H2_R1_H2_R1
