import OMAStatements.S_oeis_a288731_c2
import Mathlib

namespace OMA.P_oeis_a288731_c2

open OMA.S_oeis_a288731_c2 Filter Topology

/-! ### The scan and the blocks -/

/-- The block (101)^e 1000. -/
def R : ℕ → List Bool
  | 0 => [true, false, false, false]
  | e + 1 => true :: false :: true :: R e

lemma R_cons (e : ℕ) : ∃ t, R e = true :: t := by
  cases e <;> exact ⟨_, rfl⟩

/-- A letter in front of a 1 that is not used by a pair is copied. -/
lemma scan_copy (b : Bool) (e : ℕ) (w : List Bool) :
    scan (b :: (R e ++ w)) = b :: scan (R e ++ w) := by
  obtain ⟨t, ht⟩ := R_cons e
  rw [ht]
  cases b <;> rfl

lemma scan_R (e : ℕ) (w : List Bool) : scan (R e ++ w) = false :: true :: (R e ++ scan w) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change scan (true :: false :: true :: (R e ++ w)) = _
    have h : scan (true :: false :: true :: (R e ++ w)) =
        false :: true :: scan (true :: (R e ++ w)) := rfl
    rw [h, scan_copy, ih]
    rfl

/-- The blocks of the iterates with index 0 and 1 mod 4. -/
def D0 (e : ℕ) : List Bool := false :: false :: true :: R e
def D1 (e : ℕ) : List Bool := true :: false :: false :: false :: R (e + 1)

lemma scan_D0 (e : ℕ) (w : List Bool) : scan (D0 e ++ w) = D1 e ++ scan w := by
  have h : scan (D0 e ++ w) = true :: false :: false :: false :: scan (true :: (R e ++ w)) := rfl
  rw [h, scan_copy, scan_R]
  rfl

lemma scan_D1 (e : ℕ) (w : List Bool) :
    scan (D1 e ++ w) = false :: true :: (R 0 ++ (false :: true :: (R (e + 1) ++ scan w))) := by
  have h : scan (D1 e ++ w) =
      false :: true :: true :: false :: false :: false :: scan (R (e + 1) ++ w) := rfl
  rw [h, scan_R]
  rfl

/-- `01` in front of a block: copied, and the block gains one more `101`. -/
lemma scan_01 (e : ℕ) (w : List Bool) :
    scan (false :: true :: (R e ++ w)) = false :: (R (e + 1) ++ scan w) := by
  have h : scan (false :: true :: (R e ++ w)) = false :: scan (true :: (R e ++ w)) := rfl
  rw [h, scan_copy, scan_R]
  rfl

lemma scan_0 (e : ℕ) (w : List Bool) :
    scan (false :: (R e ++ w)) = D0 e ++ scan w := by
  rw [scan_copy, scan_R]
  rfl

/-- Four passes turn the block `e` into the two blocks `1` and `e + 2`. -/
lemma scan4 (e : ℕ) (w : List Bool) :
    scan (scan (scan (scan (D0 e ++ w)))) = D0 1 ++ (D0 (e + 2) ++ scan (scan (scan (scan w)))) := by
  rw [scan_D0, scan_D1, scan_01, scan_01, scan_0, scan_0]

/-- The lists of block indices. -/
def sub (C : List ℕ) : List ℕ := C.flatMap fun e => [1, e + 2]

def C : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => sub (C k)

lemma scan4_all (L : List ℕ) :
    scan (scan (scan (scan (L.flatMap D0)))) = (sub L).flatMap D0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons, scan4, ih]
    simp [sub]

lemma scan_all (L : List ℕ) : scan (L.flatMap D0) = L.flatMap D1 := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.flatMap_cons, scan_D0, ih, List.flatMap_cons]

lemma word0 (k : ℕ) : word (4 * k + 4) = (C k).flatMap D0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change scan (scan (scan (scan (word (4 * k + 4))))) = _
    rw [ih, scan4_all]
    rfl

lemma word1 (k : ℕ) : word (4 * k + 5) = (C k).flatMap D1 := by
  change scan (word (4 * k + 4)) = _
  rw [word0, scan_all]

/-- The blocks of the iterates in question. -/
def E (e : ℕ) : List Bool := D0 e

lemma word_E (k : ℕ) : word (4 * (k + 1) + 0) = (C k).flatMap E := by
  exact word0 k

lemma C_prefix (k : ℕ) : C k <+: C (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨sub t, ?_⟩
    change sub (C k) ++ sub t = sub (C (k + 1))
    rw [← ht]
    simp [sub]

lemma word_prefix (k : ℕ) : word (4 * k + 0) <+: word (4 * (k + 1) + 0) := by
  rcases k with _ | k
  · decide
  · rw [word_E, word_E]
    obtain ⟨t, ht⟩ := C_prefix k
    rw [← ht, List.flatMap_append]
    exact List.prefix_append _ _

lemma word_prefix_le {k l : ℕ} (h : k ≤ l) : word (4 * k + 0) <+: word (4 * l + 0) := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ l _ ih => exact ih.trans (word_prefix l)

/-! ### The balance of zeros and ones in front of a 1 -/

lemma R_split (e : ℕ) : ∀ u v : List Bool, R e = u ++ true :: v →
    u.count false ≤ u.count true ∧ u.count true ≤ u.count false + e := by
  induction e with
  | zero =>
    intro u v h
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u⟩⟩⟩⟩ <;> simp_all [R]
  | succ e ih =>
    intro u v h
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · simp
    · simp [R] at h
    · simp only [R, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp
    · simp only [R, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have := ih u v h
      simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide),
        List.count_cons_of_ne (show false ≠ true by decide)]
      omega

lemma R_count (e : ℕ) : (R e).count false = e + 3 ∧ (R e).count true = 2 * e + 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    simp only [R, List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide),
      List.count_cons_of_ne (show false ≠ true by decide)]
    omega

lemma E_count (e : ℕ) : (E e).count true + 3 = (E e).count false + e ∧ 1 ≤ (E e).count true := by
  have h := R_count e
  have h' := R_count (e + 1)
  simp only [E, D0, List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide),
    List.count_cons_of_ne (show false ≠ true by decide)]
  omega

lemma E_split (e : ℕ) (u v : List Bool) (h : E e = u ++ true :: v) :
    (u.count true ≤ u.count false ∨ u.count true + 1 ≤ u.count false + e) ∧
      u.count false ≤ u.count true + 2 := by
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp
  · simp [E, D0] at h
  · simp only [E, D0, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    simp
  · simp only [E, D0, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    have := R_split e u v h
    simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide),
      List.count_cons_of_ne (show false ≠ true by decide)]
    omega

/-- What is known about a list of blocks that starts with surplus `σ` of zeros at block `i`. -/
def Ok : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | σ, i, e :: L => e ≤ σ + 1 ∧ σ ≤ 2 * Nat.log 2 (i + 1) ∧ Ok (σ + 3 - e) (i + 1) L

lemma Ok_sub (L : List ℕ) : ∀ σ i : ℕ, Ok σ i L → Ok σ (2 * i) (sub L) := by
  induction L with
  | nil => intro σ i _; trivial
  | cons e L ih =>
    rintro σ i ⟨h1, h2, h3⟩
    have hl1 : Nat.log 2 (i + 1) ≤ Nat.log 2 (2 * i + 1) := Nat.log_mono_right (by omega)
    have hl2 : Nat.log 2 (2 * i + 1 + 1) = Nat.log 2 (i + 1) + 1 := by
      rw [show 2 * i + 1 + 1 = (i + 1) * 2 by ring, Nat.log_mul_base (by norm_num) (by omega)]
    have h4 := ih _ _ h3
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have e1 : σ + 3 - 1 + 3 - (e + 2) = σ + 3 - e := by omega
    rw [e1]
    exact h4

lemma Ok_C (k : ℕ) : Ok 0 0 (C k) := by
  induction k with
  | zero => exact ⟨by norm_num, by norm_num, trivial⟩
  | succ k ih => exact Ok_sub _ 0 0 ih

lemma balance (L : List ℕ) : ∀ (σ i : ℕ) (u v : List Bool), Ok σ i L →
    L.flatMap E = u ++ true :: v →
    u.count true ≤ σ + u.count false ∧
      σ + u.count false ≤ u.count true + 2 + 2 * Nat.log 2 (i + u.count true + 1) := by
  induction L with
  | nil =>
    intro σ i u v _ h
    simp at h
  | cons e L ih =>
    rintro σ i u v ⟨h1, h2, h3⟩ h
    rw [List.flatMap_cons, List.append_eq_append_iff] at h
    have hm : Nat.log 2 (i + 1) ≤ Nat.log 2 (i + u.count true + 1) :=
      Nat.log_mono_right (by omega)
    have inside : ∀ w, E e = u ++ true :: w → u.count true ≤ σ + u.count false ∧
        σ + u.count false ≤ u.count true + 2 + 2 * Nat.log 2 (i + u.count true + 1) := by
      intro w hw
      have := E_split e u w hw
      omega
    have outside : ∀ u', u = E e ++ u' → L.flatMap E = u' ++ true :: v →
        u.count true ≤ σ + u.count false ∧
        σ + u.count false ≤ u.count true + 2 + 2 * Nat.log 2 (i + u.count true + 1) := by
      rintro u' rfl hw
      have h5 := ih _ _ _ _ h3 hw
      have h6 := E_count e
      rw [List.count_append, List.count_append]
      have h7 : Nat.log 2 (i + 1 + u'.count true + 1) ≤
          Nat.log 2 (i + ((E e).count true + u'.count true) + 1) :=
        Nat.log_mono_right (by omega)
      omega
    rcases h with ⟨u', rfl, hw⟩ | ⟨w, hw, hw2⟩
    · exact outside u' rfl hw
    · rcases w with _ | ⟨b, w⟩
      · rw [List.append_nil] at hw
        exact outside [] (by rw [hw, List.append_nil]) (by simpa using hw2.symm)
      · rw [List.cons_append, List.cons.injEq] at hw2
        obtain ⟨rfl, -⟩ := hw2
        exact inside w hw

/-! ### Occurrences -/

lemma len_eq (u : List Bool) : u.length = u.count true + u.count false := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;>
    simp only [List.length_cons, List.count_cons_self,
      List.count_cons_of_ne (show true ≠ false by decide),
      List.count_cons_of_ne (show false ≠ true by decide), ih] <;> omega

/-- An occurrence is also one in a later iterate. -/
lemma occ_later {k l : ℕ} (h : k ≤ l) {u v : List Bool}
    (hw : word (4 * k + 0) = u ++ true :: v) :
    ∃ v', word (4 * l + 0) = u ++ true :: v' := by
  obtain ⟨t, ht⟩ := word_prefix_le h
  exact ⟨v ++ t, by rw [← ht, hw]; simp⟩

lemma occ_bounds {n p : ℕ} (h : occurrence n p) :
    1 ≤ n ∧ 2 * n ≤ p + 1 ∧ p ≤ 2 * n + 1 + 2 * Nat.log 2 n := by
  obtain ⟨k, u, v, hw, rfl, rfl⟩ := h
  obtain ⟨v', hw'⟩ := occ_later (Nat.le_succ k) hw
  rw [word_E] at hw'
  have := balance (C k) 0 0 u v' (Ok_C k) hw'
  have h2 := len_eq u
  simp only [zero_add] at this
  omega

lemma split_unique : ∀ u u' v v' : List Bool, u ++ true :: v = u' ++ true :: v' →
    u.count true = u'.count true → u = u' := by
  intro u
  induction u with
  | nil =>
    intro u' v v' h hc
    rcases u' with _ | ⟨b, u'⟩
    · rfl
    · rw [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hc
  | cons b u ih =>
    intro u' v v' h hc
    rcases u' with _ | ⟨b', u'⟩
    · rw [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hc
    · rw [List.cons_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [ih u' v v' h (by cases b <;> simpa using hc)]

lemma occ_unique {n p p' : ℕ} (h : occurrence n p) (h' : occurrence n p') : p = p' := by
  obtain ⟨k, u, v, hw, hn, rfl⟩ := h
  obtain ⟨k', u', v', hw', hn', rfl⟩ := h'
  obtain ⟨w, h1⟩ := occ_later (le_max_left k k') hw
  obtain ⟨w', h2⟩ := occ_later (le_max_right k k') hw'
  rw [split_unique u u' w w' (h1.symm.trans h2) (by omega)]

lemma split_exists : ∀ (w : List Bool) (m : ℕ), m < w.count true →
    ∃ u v, w = u ++ true :: v ∧ u.count true = m := by
  intro w
  induction w with
  | nil => intro m h; simp at h
  | cons b w ih =>
    intro m h
    cases b with
    | false =>
      obtain ⟨u, v, h1, h2⟩ := ih m (by simpa using h)
      exact ⟨false :: u, v, by rw [h1]; rfl, by simpa using h2⟩
    | true =>
      rcases m with _ | m
      · exact ⟨[], w, rfl, rfl⟩
      · obtain ⟨u, v, h1, h2⟩ := ih m (by simpa using h)
        exact ⟨true :: u, v, by rw [h1]; rfl, by simpa using h2⟩

lemma ones_ge (L : List ℕ) : L.length ≤ (L.flatMap E).count true := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have := (E_count e).2
    rw [List.flatMap_cons, List.count_append, List.length_cons]
    omega

lemma C_length (k : ℕ) : (C k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : ∀ L : List ℕ, (sub L).length = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons e L ih => simp only [sub, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢; omega
    change (sub (C k)).length = _
    rw [this, ih]
    ring

lemma word_ones (k : ℕ) : k < (word (4 * (k + 1) + 0)).count true := by
  rw [word_E]
  have h1 := ones_ge (C k)
  rw [C_length] at h1
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) h1

lemma occ_exists (n : ℕ) (hn : 1 ≤ n) : ∃ p, occurrence n p := by
  obtain ⟨u, v, h1, h2⟩ := split_exists _ (n - 1)
    (lt_of_le_of_lt (Nat.sub_le n 1) (word_ones n))
  exact ⟨_, n + 1, u, v, h1, by omega, rfl⟩

/-! ### The ends of the iterates -/

/-- The surplus of zeros over all blocks. -/
lemma total (k : ℕ) : ((C k).flatMap E).count false = ((C k).flatMap E).count true + 2 := by
  have h1 : ∀ L : List ℕ, (L.flatMap E).count true + 3 * L.length =
      (L.flatMap E).count false + L.sum := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      have := (E_count e).1
      rw [List.flatMap_cons, List.count_append, List.count_append, List.length_cons, List.sum_cons]
      omega
  have h2 : ∀ L : List ℕ, (sub L).sum = L.sum + 3 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih =>
      have : sub (e :: L) = 1 :: (e + 2) :: sub L := rfl
      rw [this]
      simp only [List.sum_cons, List.length_cons]
      omega
  have h3 : (C k).sum + 2 = 3 * (C k).length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h4 := h2 (C k)
      have h5 := C_length k
      have h6 := C_length (k + 1)
      change (C (k + 1)).sum = _ at h4
      rw [pow_succ] at h6
      omega
  have := h1 (C k)
  omega

/-- Each iterate in question ends in 11000. -/
lemma word_end (k : ℕ) : ∃ X, word (4 * (k + 1) + 0) =
    X ++ [true, true, false, false, false] := by
  have hR : ∀ e, ∃ X, R (e + 1) = X ++ [true, true, false, false, false] := by
    intro e
    induction e with
    | zero => exact ⟨[true, false], rfl⟩
    | succ e ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨true :: false :: true :: X, by rw [R, hX]; rfl⟩
  have hpos : ∀ k, ∃ L e, C k = L ++ [e + 1] := by
    intro k
    induction k with
    | zero => exact ⟨[], 0, rfl⟩
    | succ k ih =>
      obtain ⟨L, e, h⟩ := ih
      refine ⟨sub L ++ [1], e + 2, ?_⟩
      change sub (C k) = _
      rw [h]
      simp [sub]
  obtain ⟨L, e, h⟩ := hpos k
  rw [word_E, h, List.flatMap_append]
  obtain ⟨X, hX⟩ := hR e
  refine ⟨L.flatMap E ++ false :: false :: true :: X, ?_⟩
  simp [E, D0, hX]

/-- The last two letters 1 of an iterate stand at the places 2n for n = m + 1 and 2n - 1 for
n = m + 2. -/
lemma last_two (k : ℕ) : ∃ m, k ≤ m + 1 ∧ occurrence (m + 1) (2 * m + 2) ∧
    occurrence (m + 2) (2 * m + 3) := by
  obtain ⟨X, hX⟩ := word_end k
  have h1 := total k
  have h2 := word_ones k
  rw [← word_E, hX] at h1
  rw [hX] at h2
  simp only [List.count_append] at h1 h2
  have e1 : [true, true, false, false, false].count false = 3 := rfl
  have e2 : [true, true, false, false, false].count true = 2 := rfl
  rw [e1, e2] at h1
  rw [e2] at h2
  have h3 := len_eq X
  refine ⟨X.count true, by omega, ?_, ?_⟩
  · exact ⟨k + 1, X, [true, false, false, false], hX, rfl, by omega⟩
  · refine ⟨k + 1, X ++ [true], [false, false, false], by rw [hX]; simp, ?_, ?_⟩
    · simp
    · simp only [List.length_append, List.length_singleton]
      omega

end OMA.P_oeis_a288731_c2

open OMA.S_oeis_a288731_c2 OMA.P_oeis_a288731_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288731_c2.main := by
  refine ⟨word_prefix, ?_⟩
  choose! a ha using occ_exists
  have hb := fun n hn => occ_bounds (ha n hn)
  have hiff : ∀ n : ℕ, 1 ≤ n → (0 < 2 - (a n : ℝ) / n ↔ a n + 1 = 2 * n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sub_pos, div_lt_iff₀ hn0]
    have := (hb n hn).2.1
    constructor
    · intro h
      have h' : a n < 2 * n := by exact_mod_cast h
      omega
    · intro h
      exact_mod_cast (show a n < 2 * n by omega)
  refine ⟨a, fun n p => ⟨fun h => ?_, ?_⟩, ?_, fun n hn => (hb n hn).2, ?_, hiff, ?_, ?_⟩
  · have hn := (occ_bounds h).1
    exact ⟨hn, occ_unique h (ha n hn)⟩
  · rintro ⟨hn, rfl⟩
    exact ha n hn
  · -- the limit
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun n => ?_
      simp
    have h3 : Tendsto (fun n : ℕ => 2 - (1 : ℝ) / n) atTop (𝓝 2) := by
      simpa using h1.const_sub 2
    have h4 : Tendsto (fun n : ℕ => 2 + (1 : ℝ) / n + 2 / Real.log 2 * (Real.log n / n))
        atTop (𝓝 2) := by
      simpa using (h1.const_add 2).add (h2.const_mul (2 / Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h4 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h : (2 * n : ℝ) ≤ a n + 1 := by exact_mod_cast (hb n hn).2.1
      rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h : (a n : ℝ) ≤ 2 * n + 1 + 2 * Nat.log 2 n := by exact_mod_cast (hb n hn).2.2
      have h5 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := Real.natLog_le_logb n 2
      have e : 2 + (1 : ℝ) / n + 2 / Real.log 2 * (Real.log n / n) =
          (2 * n + 1 + 2 * (Real.log n / Real.log 2)) / n := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · -- the printed upper bound
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h : (2 * n : ℝ) ≤ a n + 1 := by exact_mod_cast (hb n hn1).2.1
    have hN : (5 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_lt_comm, lt_div_iff₀ hn0]
    linarith
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨m, hm, _, h⟩ := last_two N
    refine ⟨m + 2, ⟨by omega, (hiff _ (by omega)).mpr ?_⟩, by omega⟩
    rw [← occ_unique h (ha _ (by omega))]
    ring
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨m, hm, h, _⟩ := last_two (N + 1)
    refine ⟨m + 1, ⟨by omega, fun h' => ?_⟩, by omega⟩
    have := (hiff _ (by omega)).mp h'
    rw [← occ_unique h (ha _ (by omega))] at this
    omega
