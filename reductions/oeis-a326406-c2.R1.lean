import OMAStatements.S_oeis_a326406_c2

-- Reduction oeis-a326406-c2.R1 of A326406: Minesweeper sequence of positive integers arranged on a 2D grid along a triangular maze.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a326406_c2_R1

open OMA.S_oeis_a326406_c2

-- Coordinate inversion for the alternating maze. Compare the analogous
-- coordinates lemma of @huynd2210 for the different layout in oeis-a326405-c2.R1.
def H1 : Prop :=
  ∀ r c : ℕ, row (val r c) = r ∧ col (val r c) = c

-- A sufficient arithmetic conjecture on two pairs with gaps in ratio 1:2.
-- No condition on primality of the center or the other neighbors is needed.
-- Examples (m,w,y) are (88,15443,15359) and (109,23741,23567).
def H2 : Prop :=
  ∀ N : ℕ, ∃ m w y : ℕ, N < m ∧
    2 * m ^ 2 + 1 < w + m ∧ w < 2 * m ^ 2 + m + 1 ∧
    w + y + 2 * m = 4 * m ^ 2 + 2 ∧
    w.Prime ∧ (w + 4 * m + 2).Prime ∧ y.Prime ∧ (y + 8 * m + 4).Prime

lemma excludes {n p : ℕ} (hp : 1 < p) (hn : p < n) (hd : p ∣ n) : ¬ n.Prime := by
  intro prime
  rcases (Nat.dvd_prime prime).mp hd with h | h <;> omega

-- Modulo three the two pairs must avoid zero. Combined with their sum
-- constraint this forces the middle label to vanish modulo three.
lemma middle {m w y : ℕ} (sum : w + y + 2 * m = 4 * m ^ 2 + 2)
    (hw : 3 < w) (hy : 3 < y)
    (pw : w.Prime) (ps : (w + 4 * m + 2).Prime)
    (py : y.Prime) (pz : (y + 8 * m + 4).Prime) :
    3 ∣ y + 4 * m := by
  have a1 : ¬ 3 ∣ w := fun h => excludes (by decide : 1 < 3) hw h pw
  have a2 : ¬ 3 ∣ w + 4 * m + 2 :=
    fun h => excludes (by decide : 1 < 3) (by omega) h ps
  have a3 : ¬ 3 ∣ y := fun h => excludes (by decide : 1 < 3) hy h py
  have a4 : ¬ 3 ∣ y + 8 * m + 4 :=
    fun h => excludes (by decide : 1 < 3) (by omega) h pz
  obtain ⟨k, e | e | e⟩ : ∃ k : ℕ, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 :=
    ⟨m / 3, by omega⟩
  all_goals subst m; ring_nf at sum; omega

lemma even_label (t i j : ℕ) (h : i + j = 2 * t) :
    val i j = 2 * t ^ 2 + t + j + 1 := by
  rw [val, h, if_neg (by omega)]
  rw [show 2 * t * (2 * t + 1) = 2 * (2 * t ^ 2 + t) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma odd_label (t i j : ℕ) (h : i + j = 2 * t + 1) :
    val i j = 2 * t ^ 2 + 3 * t + 1 + i + 1 := by
  rw [val, h, if_pos (by omega)]
  rw [show (2 * t + 1) * (2 * t + 1 + 1) = 2 * (2 * t ^ 2 + 3 * t + 1) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma block (r c m w y : ℕ) (rc : r + c + 2 = 2 * m)
    (west : w + m = 2 * m ^ 2 + r + 2) (mid : y + 4 * m = 2 * m ^ 2 + m + c + 2) :
    val (r+1) (c+1) = y + 4*m ∧
    val r c = y ∧ val r (c+1) + 1 = w ∧ val r (c+2) = y + 4*m + 1 ∧
    val (r+1) c = w ∧ val (r+1) (c+2) = w + 4*m + 1 ∧
    val (r+2) c + 1 = y + 4*m ∧ val (r+2) (c+1) = w + 4*m + 2 ∧
    val (r+2) (c+2) = y + 8*m + 4 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [even_label (t+1) (r+1) (c+1) (by omega), even_label t r c (by omega),
    odd_label t r (c+1) (by omega), even_label (t+1) r (c+2) (by omega),
    odd_label t (r+1) c (by omega), odd_label (t+1) (r+1) (c+2) (by omega),
    even_label (t+1) (r+2) c (by omega), odd_label (t+1) (r+2) (c+1) (by omega),
    even_label (t+2) (r+2) (c+2) (by omega)]
  ring_nf at west mid ⊢
  omega

lemma count (r c : ℕ)
    (nw : (val r c).Prime) (north : ¬ (val r (c+1)).Prime) (ne : ¬ (val r (c+2)).Prime)
    (west : (val (r+1) c).Prime) (east : ¬ (val (r+1) (c+2)).Prime)
    (sw : ¬ (val (r+2) c).Prime) (south : (val (r+2) (c+1)).Prime)
    (se : (val (r+2) (c+2)).Prime) :
    ((Finset.Icc r (r+2) ×ˢ Finset.Icc c (c+2)).filter
      (fun p => p ≠ (r+1,c+1) ∧ (val p.1 p.2).Prime)).card = 4 := by
  have eq : (Finset.Icc r (r+2) ×ˢ Finset.Icc c (c+2)).filter
      (fun p => p ≠ (r+1,c+1) ∧ (val p.1 p.2).Prime) =
      {(r,c), (r+1,c), (r+2,c+1), (r+2,c+2)} := by
    apply Finset.ext
    intro p
    constructor
    · obtain ⟨i,j⟩ := p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq]
      rintro ⟨⟨hi,hj⟩, diff, prime⟩
      have a1 : i = r ∨ i = r+1 ∨ i = r+2 := by omega
      have a2 : j = c ∨ j = c+1 ∨ j = c+2 := by omega
      rcases a1 with rfl | rfl | rfl <;> rcases a2 with rfl | rfl | rfl
      all_goals first | contradiction | omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      all_goals
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq]
        exact ⟨by omega, by omega, by assumption⟩
  rw [eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp

lemma beside (x p k : ℕ) (prime : p.Prime) (large : 3 < p)
    (near : x + 1 = p + 4*k ∨ x = p + 4*k + 1) : ¬ x.Prime := by
  have odd : ¬ 2 ∣ p :=
    fun h => excludes (n := p) (p := 2) (by decide) (by omega) h prime
  exact excludes (n := x) (p := 2) (by decide) (by omega) (by omega)

lemma interior (N m w y : ℕ) (hm : N + 4 < m)
    (lo : 2 * m ^ 2 + 1 < w + m) (hi : w < 2 * m ^ 2 + m + 1)
    (sum : w + y + 2 * m = 4 * m ^ 2 + 2) :
    3 < w ∧ 3 < y ∧ 1 ≤ y + 4*m ∧ N < y + 4*m ∧
      ∃ r c : ℕ, r + c + 2 = 2*m ∧ w + m = 2*m^2 + r + 2 ∧
        y + 4*m = 2*m^2 + m + c + 2 := by
  have sq : 4 * m ≤ m ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right m (by omega)
  refine ⟨by omega, by omega, by omega, by omega,
    w + m - (2*m^2 + 2), 2*m^2 + m - w, ?_⟩
  omega

lemma read_cell (coords : H1) (r c n : ℕ) (mid : val (r+1) (c+1) = n)
    (center : ¬ n.Prime)
    (four : ((Finset.Icc r (r+2) ×ˢ Finset.Icc c (c+2)).filter
      (fun p => p ≠ (r+1,c+1) ∧ (val p.1 p.2).Prime)).card = 4) : a n = 4 := by
  obtain ⟨hr, hc⟩ := coords (r+1) (c+1)
  rw [mid] at hr hc
  rw [a, if_neg center, hr, hc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact congrArg Int.ofNat four

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326406_c2.main := by
  intro coords pairs
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, w, y, hm, lo, hi, sum, pw, ps, py, pz⟩ := pairs (N + 4)
  obtain ⟨hw, hy, pos, large, r, c, rc, hwest, hmid⟩ := interior N m w y hm lo hi sum
  have center := excludes (n := y + 4*m) (p := 3) (by decide)
    (lt_of_lt_of_le hy (Nat.le_add_right y (4*m))) (middle sum hw hy pw ps py pz)
  obtain ⟨mid, nw, north, ne, west, east, sw, south, se⟩ := block r c m w y rc hwest hmid
  refine ⟨y + 4*m, ⟨pos, read_cell coords r c (y + 4*m) mid center ?_⟩, large⟩
  exact count r c (nw.symm ▸ py)
    (beside (val r (c+1)) w 0 pw hw (Or.inl north))
    (beside (val r (c+2)) y m py hy (Or.inr ne))
    (west.symm ▸ pw)
    (beside (val (r+1) (c+2)) w m pw hw (Or.inr east))
    (beside (val (r+2) c) y m py hy (Or.inl sw))
    (south.symm ▸ ps) (se.symm ▸ pz)

end OMA.R_oeis_a326406_c2_R1
