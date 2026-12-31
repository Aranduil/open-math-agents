import OMAStatements.S_oeis_a298819_c2
import Mathlib

/-!
# OEIS A298819: periods of a line of cells in an isotropic cellular automaton

Proof. Let `A m` be the adjacency matrix of the path with `m` points and `W m t` the matrix
`(A m)^t` mod 2, with zeros outside. At time `t` the cell `(x, y)` of the pattern started from
`n` cells is live exactly when the entry `((x+y)/2, (x-y)/2)` of `W ⌈n/2⌉ t` is 1 (for `x + y` even)
or the entry `((x+y-1)/2, (x-y-1)/2)` of `W ⌊n/2⌋ t` is 1 (for `x + y` odd): `plane_eq`.
Live cells never survive, and since `A m` commutes with its powers the four corners of a dead cell
satisfy `sw + ne = nw + se` mod 2; under this relation the birth list says born exactly when
`sw + ne = 1`, whatever the cells above and below are (`rule_in`, `rule_out`, `rule_die`).
The strip is the first column of `W k t` (`strip_eq`), and it determines the other columns
(`columns`). So the pattern of `n` cells has the common periods of the two strips, whose least one is
their lcm. For odd `n` it never dies, because one of the two widths is even and `A m` is invertible
mod 2 for even `m` (`W_alive`).

See the statement file for earlier work by Air-crypto, Charlie Neder and Nathaniel Johnston.
-/

namespace OMA.P_oeis_a298819_c2

open OMA.S_oeis_a298819_c2

private def W (m : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, i, j => decide (0 ≤ i ∧ i < m ∧ i = j)
  | t + 1, i, j =>
    decide (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m) && (W m t (i - 1) j ^^ W m t (i + 1) j)

private lemma W_in {m t : ℕ} {i j : ℤ} (h : W m t i j = true) :
    0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m := by
  cases t with
  | zero => simp only [W, decide_eq_true_eq] at h; omega
  | succ t => simp only [W, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private lemma W_out {m t : ℕ} {i j : ℤ} (h : ¬ (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m)) :
    W m t i j = false := by
  by_contra h'
  exact h (W_in (by simpa using h'))

private lemma W_par {m t : ℕ} : ∀ {i j : ℤ}, W m t i j = true → (i + j + t) % 2 = 0 := by
  induction t with
  | zero => intro i j h; simp only [W, decide_eq_true_eq] at h; push_cast; omega
  | succ t ih =>
    intro i j h
    simp only [W, Bool.and_eq_true] at h
    have h2 := h.2
    rcases h3 : W m t (i - 1) j with _ | _
    · rcases h4 : W m t (i + 1) j with _ | _
      · rw [h3, h4] at h2; simp at h2
      · have := ih h4; push_cast; omega
    · have := ih h3; push_cast; omega

private lemma W_odd {m t : ℕ} {i j : ℤ} (h : (i + j + t) % 2 ≠ 0) : W m t i j = false := by
  by_contra h'
  exact h (W_par (by simpa using h'))

private lemma W_row {m t : ℕ} {i j : ℤ} (h : 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m) :
    W m (t + 1) i j = (W m t (i - 1) j ^^ W m t (i + 1) j) := by
  simp only [W, h, and_self, decide_true, Bool.true_and]

private lemma W_col {m t : ℕ} : ∀ {i j : ℤ}, 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m →
    W m (t + 1) i j = (W m t i (j - 1) ^^ W m t i (j + 1)) := by
  induction t with
  | zero =>
    intro i j h
    rw [W_row h]
    simp only [W]
    have e1 : (0 ≤ i - 1 ∧ i - 1 < (m : ℤ) ∧ i - 1 = j) ↔ (0 ≤ i ∧ i < (m : ℤ) ∧ i = j + 1) := by
      omega
    have e2 : (0 ≤ i + 1 ∧ i + 1 < (m : ℤ) ∧ i + 1 = j) ↔ (0 ≤ i ∧ i < (m : ℤ) ∧ i = j - 1) := by
      omega
    simp only [e1, e2]
    exact Bool.xor_comm _ _
  | succ t ih =>
    intro i j h
    rw [W_row h]
    have c : ∀ a : ℤ, W m (t + 1) a j = (W m t a (j - 1) ^^ W m t a (j + 1)) := by
      intro a
      by_cases ha : 0 ≤ a ∧ a < m
      · exact ih ⟨ha.1, ha.2, h.2.2⟩
      · rw [W_out (by tauto), W_out (by tauto), W_out (by tauto)]; rfl
    have r : ∀ b : ℤ, W m (t + 1) i b = (W m t (i - 1) b ^^ W m t (i + 1) b) := by
      intro b
      by_cases hb : 0 ≤ b ∧ b < m
      · exact W_row ⟨h.1, h.2.1, hb⟩
      · rw [W_out (by tauto), W_out (by tauto), W_out (by tauto)]; rfl
    rw [c, c, r, r]
    generalize W m t (i - 1) (j - 1) = p
    generalize W m t (i - 1) (j + 1) = q
    generalize W m t (i + 1) (j - 1) = u
    generalize W m t (i + 1) (j + 1) = v
    revert p q u v; decide

/-! ### The rule on the neighbourhoods that occur -/

private def nbh (nw n ne w e sw s se : Bool) : ℕ :=
  nw.toNat * 1 + n.toNat * 2 + ne.toNat * 4 + w.toNat * 8 + e.toNat * 32 +
    sw.toNat * 64 + s.toNat * 128 + se.toNat * 256

private lemma rule_in : ∀ nw n ne sw s se : Bool, (sw ^^ ne) = (nw ^^ se) →
    InClass birth (nbh nw n ne false false sw s se) = (sw ^^ ne) := by
  decide +kernel

private lemma rule_out : ∀ nw n ne sw s se : Bool,
    (nw.toNat + ne.toNat + sw.toNat + se.toNat ≤ 1) → (n && s) = false →
    InClass birth (nbh nw n ne false false sw s se) = false := by
  decide +kernel

private lemma rule_die : ∀ c w e : Bool,
    InClass (if c then survival else birth) (nbh false false false w e false false false) = false := by
  decide +kernel

/-! ### The pattern of a line is a pair of matrix powers -/

private def S (n t : ℕ) (x y : ℤ) : Bool :=
  if (x + y) % 2 = 0 then W ((n + 1) / 2) t ((x + y) / 2) ((x - y) / 2)
  else W (n / 2) t ((x + y - 1) / 2) ((x - y - 1) / 2)

private lemma S_even {n t : ℕ} {x y : ℤ} (i j : ℤ) (hx : x = i + j) (hy : y = i - j) :
    S n t x y = W ((n + 1) / 2) t i j := by
  have h1 : (x + y) / 2 = i := by omega
  have h2 : (x - y) / 2 = j := by omega
  rw [S, if_pos (by omega), h1, h2]

private lemma S_odd {n t : ℕ} {x y : ℤ} (i j : ℤ) (hx : x = i + j + 1) (hy : y = i - j) :
    S n t x y = W (n / 2) t i j := by
  have h1 : (x + y - 1) / 2 = i := by omega
  have h2 : (x - y - 1) / 2 = j := by omega
  rw [S, if_neg (by omega), h1, h2]

private lemma cell {m t : ℕ} {i j : ℤ} {c w e n s : Bool}
    (h0 : (i + j + t) % 2 = 0 → n = false ∧ s = false)
    (h1 : (i + j + t) % 2 ≠ 0 → c = false ∧ w = false ∧ e = false)
    (h2 : ¬ (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m) → (n && s) = false) :
    InClass (if c then survival else birth)
      (nbh (W m t i (j - 1)) n (W m t (i + 1) j) w e (W m t (i - 1) j) s (W m t i (j + 1))) =
      W m (t + 1) i j := by
  by_cases hp : (i + j + t) % 2 = 0
  · obtain ⟨rfl, rfl⟩ := h0 hp
    rw [W_odd (i := i) (j := j - 1) (by omega), W_odd (i := i + 1) (by omega),
      W_odd (i := i - 1) (by omega), W_odd (i := i) (j := j + 1) (by omega), rule_die,
      W_odd (by push_cast; omega)]
  · obtain ⟨rfl, rfl, rfl⟩ := h1 hp
    rw [if_neg (by simp)]
    by_cases hi : 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m
    · rw [rule_in _ _ _ _ _ _ (by rw [← W_row hi, W_col hi]), W_row hi]
    · rw [W_out hi]
      refine rule_out _ _ _ _ _ _ ?_ (h2 hi)
      have f1 : W m t i (j - 1) = true → _ := W_in
      have f2 : W m t (i + 1) j = true → _ := W_in
      have f3 : W m t (i - 1) j = true → _ := W_in
      have f4 : W m t i (j + 1) = true → _ := W_in
      generalize W m t i (j - 1) = p1 at *
      generalize W m t (i + 1) j = p2 at *
      generalize W m t (i - 1) j = p3 at *
      generalize W m t i (j + 1) = p4 at *
      cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
        simp only [Bool.toNat_true, Bool.toNat_false, forall_const] at f1 f2 f3 f4 ⊢ <;> omega

private lemma plane_eq (n t : ℕ) : ∀ x y, plane n t x y = S n t x y := by
  induction t with
  | zero =>
    intro x y
    simp only [plane, S, W]
    split_ifs with h
    · apply decide_eq_decide.mpr; push_cast; omega
    · apply decide_eq_decide.mpr; push_cast; omega
  | succ t ih =>
    intro x y
    have hf : plane n t = S n t := by funext x y; exact ih x y
    have hstep : plane n (t + 1) x y = InClass (if S n t x y then survival else birth)
        (nbh (S n t (x - 1) (y + 1)) (S n t x (y + 1)) (S n t (x + 1) (y + 1)) (S n t (x - 1) y)
          (S n t (x + 1) y) (S n t (x - 1) (y - 1)) (S n t x (y - 1)) (S n t (x + 1) (y - 1))) := by
      rw [← hf]; rfl
    rw [hstep]
    by_cases h : (x + y) % 2 = 0
    · obtain ⟨i, j, hx, hy⟩ : ∃ i j : ℤ, x = i + j ∧ y = i - j :=
        ⟨(x + y) / 2, (x - y) / 2, by omega, by omega⟩
      rw [S_even i j hx hy, S_even i j hx hy, S_even (x := x - 1) (y := y + 1) i (j - 1) (by omega) (by omega),
        S_even (x := x + 1) (y := y + 1) (i + 1) j (by omega) (by omega), S_even (x := x - 1) (y := y - 1) (i - 1) j (by omega) (by omega),
        S_even (x := x + 1) (y := y - 1) i (j + 1) (by omega) (by omega), S_odd (x := x) (y := y + 1) i (j - 1) (by omega) (by omega),
        S_odd (x := x) (y := y - 1) (i - 1) j (by omega) (by omega), S_odd (x := x + 1) (y := y) i j (by omega) (by omega),
        S_odd (x := x - 1) (y := y) (i - 1) (j - 1) (by omega) (by omega)]
      apply cell
      · intro hp; exact ⟨W_odd (by omega), W_odd (by omega)⟩
      · intro hp; exact ⟨W_odd (by omega), W_odd (by omega), W_odd (by omega)⟩
      · intro hi
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
        have a := W_in hc.1
        have b := W_in hc.2
        push_cast at *
        omega
    · obtain ⟨i, j, hx, hy⟩ : ∃ i j : ℤ, x = i + j + 1 ∧ y = i - j :=
        ⟨(x + y - 1) / 2, (x - y - 1) / 2, by omega, by omega⟩
      rw [S_odd i j hx hy, S_odd i j hx hy, S_odd (x := x - 1) (y := y + 1) i (j - 1) (by omega) (by omega),
        S_odd (x := x + 1) (y := y + 1) (i + 1) j (by omega) (by omega), S_odd (x := x - 1) (y := y - 1) (i - 1) j (by omega) (by omega),
        S_odd (x := x + 1) (y := y - 1) i (j + 1) (by omega) (by omega), S_even (x := x) (y := y + 1) (i + 1) j (by omega) (by omega),
        S_even (x := x) (y := y - 1) i (j + 1) (by omega) (by omega), S_even (x := x + 1) (y := y) (i + 1) (j + 1) (by omega) (by omega),
        S_even (x := x - 1) (y := y) i j (by omega) (by omega)]
      apply cell
      · intro hp; exact ⟨W_odd (by omega), W_odd (by omega)⟩
      · intro hp; exact ⟨W_odd (by omega), W_odd (by omega), W_odd (by omega)⟩
      · intro hi
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
        have a := W_in hc.1
        have b := W_in hc.2
        push_cast at *
        omega

/-! ### The strip is the first column -/

private lemma strip_eq {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : ∀ i, strip k t i = W k t i 0 := by
  induction t with
  | zero => intro i; simp only [strip, W]
  | succ t ih =>
    intro i
    simp only [strip, W, ih]
    have e : (0 ≤ i ∧ i < (k : ℤ) ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < k) ↔ (0 ≤ i ∧ i < (k : ℤ)) := by omega
    simp only [e]
    by_cases hp : (i + 0 + t) % 2 = 0
    · rw [W_odd (i := i - 1) (by omega), W_odd (i := i + 1) (by omega)]; simp
    · rw [W_odd hp]
      generalize W k t (i - 1) 0 = p
      generalize W k t (i + 1) 0 = q
      generalize decide (0 ≤ i ∧ i < (k : ℤ)) = r
      revert p q r; decide

private lemma columns {m T p : ℕ} {c : Bool}
    (h : ∀ t ≥ T, ∀ i, W m (t + p) i 0 = (c && W m t i 0)) :
    ∀ t ≥ T, ∀ i j, W m (t + p) i j = (c && W m t i j) := by
  have out : ∀ (t : ℕ) (i j : ℤ), ¬ (0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m) → W m t i j = false :=
    fun _ _ _ h => W_out h
  have alg : ∀ c u v w : Bool, ((c && w) ^^ u) = (c && (w ^^ v)) → u = (c && v) := by decide
  have key : ∀ q : ℕ, (∀ t ≥ T, ∀ i, W m (t + p) i ((q : ℤ) - 1) = (c && W m t i ((q : ℤ) - 1))) ∧
      (∀ t ≥ T, ∀ i, W m (t + p) i q = (c && W m t i q)) := by
    intro q
    induction q with
    | zero =>
      refine ⟨fun t _ i => ?_, by simpa using h⟩
      rw [out _ i (((0 : ℕ) : ℤ) - 1) (by rintro ⟨-, -, h, -⟩; norm_num at h),
        out _ i (((0 : ℕ) : ℤ) - 1) (by rintro ⟨-, -, h, -⟩; norm_num at h)]
      simp
    | succ q ih =>
      have e : ((q + 1 : ℕ) : ℤ) - 1 = q := by push_cast; ring
      refine ⟨by rw [e]; exact ih.2, fun t ht i => ?_⟩
      by_cases hi : 0 ≤ i ∧ i < m ∧ 0 ≤ (q : ℤ) ∧ (q : ℤ) < m
      · have a1 := W_col (t := t + p) hi
        have a2 := W_col (t := t) hi
        have a3 := ih.2 (t + 1) (by omega) i
        rw [show t + 1 + p = t + p + 1 by ring, a1, a2, ih.1 t ht i] at a3
        push_cast
        exact alg _ _ _ _ a3
      · rw [out _ i ((q + 1 : ℕ) : ℤ) (by push_cast; omega),
          out _ i ((q + 1 : ℕ) : ℤ) (by push_cast; omega)]
        simp
  intro t ht i j
  by_cases hj : 0 ≤ j
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    exact (key q).2 t ht i
  · rw [out _ i j (by omega), out _ i j (by omega)]; simp

/-! ### Eventual periods -/

private def Per {α : Type} (v : ℕ → α) (p : ℕ) : Prop := 0 < p ∧ ∃ T, ∀ t ≥ T, v (t + p) = v t

private lemma per_mul {α : Type} {v : ℕ → α} {q T : ℕ} (h : ∀ t ≥ T, v (t + q) = v t) (a : ℕ) :
    ∀ t ≥ T, v (t + a * q) = v t := by
  induction a with
  | zero => intro t _; simp
  | succ a ih =>
    intro t ht
    rw [show t + (a + 1) * q = t + a * q + q by ring, h _ (by omega), ih t ht]

private lemma per_iff {α : Type} {v : ℕ → α} (hv : ∃ p, Per v p) {p : ℕ} (hp : 0 < p) :
    Per v p ↔ eventualPeriod v ∣ p := by
  have hm : Per v (eventualPeriod v) := Nat.sInf_mem hv
  obtain ⟨hq, T, hT⟩ := hm
  constructor
  · rintro ⟨-, T', hT'⟩
    by_contra hd
    have hr : 0 < p % eventualPeriod v := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hle : eventualPeriod v ≤ p % eventualPeriod v := by
      refine Nat.sInf_le ⟨hr, max T T', fun t ht => ?_⟩
      have a := per_mul hT (p / eventualPeriod v) (t + p % eventualPeriod v)
        (by have := le_max_left T T'; omega)
      have e : t + p % eventualPeriod v + p / eventualPeriod v * eventualPeriod v = t + p := by
        have := Nat.mod_add_div' p (eventualPeriod v); omega
      rw [← a, e, hT' t (le_trans (le_max_right T T') ht)]
    exact absurd hle (not_le.mpr (Nat.mod_lt _ hq))
  · rintro ⟨a, rfl⟩
    refine ⟨hp, T, fun t ht => ?_⟩
    rw [Nat.mul_comm]
    exact per_mul hT a t ht

private lemma strip_out {k t : ℕ} {i : ℤ} (h : ¬ (0 ≤ i ∧ i < k)) : strip k t i = false := by
  cases t with
  | zero => simp only [strip, decide_eq_false_iff_not]; tauto
  | succ t => simp [strip, h]

private lemma strip_per (k : ℕ) : ∃ p, Per (strip k) p := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ => fun i : Fin k => strip k t (i.val : ℤ))
  have hs : strip k a = strip k b := by
    funext i
    by_cases hi : 0 ≤ i ∧ i < k
    · have := congrFun hab ⟨i.toNat, by omega⟩
      simpa [Int.toNat_of_nonneg hi.1] using this
    · rw [strip_out hi, strip_out hi]
  have go : ∀ a b : ℕ, a < b → strip k a = strip k b → ∃ p, Per (strip k) p := by
    intro a b hlt hs
    refine ⟨b - a, by omega, a, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => rw [show a + (b - a) = b by omega]; exact hs.symm
    | succ t ht ih =>
      rw [show t + 1 + (b - a) = t + (b - a) + 1 by ring]
      funext i
      simp only [strip, ih]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact go a b h hs
  · exact go b a h hs.symm

private lemma strip_dead {k T : ℕ} (h : ∀ i, strip k T i = false) :
    ∀ t ≥ T, ∀ i, strip k t i = false := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => intro i; simp [strip, ih]

private lemma strip_dead_W {k T : ℕ} (hk : 1 ≤ k) (h : ∀ i, strip k T i = false) :
    ∀ i j, W k T i j = false := by
  have := columns (m := k) (T := T) (p := 0) (c := false) (fun t ht i => by
    rw [Nat.add_zero, ← strip_eq hk, strip_dead h t ht i]; rfl)
  intro i j
  simpa using this T le_rfl i j

private lemma per_plane {n p : ℕ} (hn : 2 ≤ n) :
    Per (plane n) p ↔ Per (strip ((n + 1) / 2)) p ∧ Per (strip (n / 2)) p := by
  have h1 : 1 ≤ (n + 1) / 2 := by omega
  have h2 : 1 ≤ n / 2 := by omega
  constructor
  · rintro ⟨hp, T, hT⟩
    refine ⟨⟨hp, T, fun t ht => ?_⟩, ⟨hp, T, fun t ht => ?_⟩⟩
    · funext i
      have := congrFun (congrFun (hT t ht) i) i
      rw [plane_eq, plane_eq, S_even i 0 (by ring) (by ring), S_even i 0 (by ring) (by ring)] at this
      rw [strip_eq h1, strip_eq h1, this]
    · funext i
      have := congrFun (congrFun (hT t ht) (i + 1)) i
      rw [plane_eq, plane_eq, S_odd i 0 (by ring) (by ring), S_odd i 0 (by ring) (by ring)] at this
      rw [strip_eq h2, strip_eq h2, this]
  · rintro ⟨⟨hp, T, hT⟩, ⟨-, T', hT'⟩⟩
    have c1 := columns (m := (n + 1) / 2) (T := T) (p := p) (c := true) (fun t ht i => by
      rw [← strip_eq h1, ← strip_eq h1, hT t ht, Bool.true_and])
    have c2 := columns (m := n / 2) (T := T') (p := p) (c := true) (fun t ht i => by
      rw [← strip_eq h2, ← strip_eq h2, hT' t ht, Bool.true_and])
    refine ⟨hp, max T T', fun t ht => ?_⟩
    funext x y
    rw [plane_eq, plane_eq, S, S, c1 t (le_trans (le_max_left _ _) ht),
      c2 t (le_trans (le_max_right _ _) ht), Bool.true_and, Bool.true_and]

/-! ### Strips of even width never die -/

private lemma W_alive {m : ℕ} (hm : 1 ≤ m) (h2 : m % 2 = 0) (t : ℕ) :
    ¬ ∀ i j, W m t i j = false := by
  induction t with
  | zero =>
    intro h
    have := h 0 0
    simp only [W, decide_eq_false_iff_not] at this
    exact this ⟨le_rfl, by exact_mod_cast hm, trivial⟩
  | succ t ih =>
    intro h
    apply ih
    intro i j
    by_cases hj : 0 ≤ j ∧ j < m
    · have st : ∀ i : ℤ, 0 ≤ i → i < m → W m t (i - 1) j = W m t (i + 1) j := by
        intro i a b
        have := h i j
        rw [W_row ⟨a, b, hj⟩] at this
        simpa using this
      have up : ∀ q : ℕ, W m t (2 * q - 1) j = false := by
        intro q
        induction q with
        | zero => exact W_out (by rintro ⟨h, -⟩; norm_num at h)
        | succ q ihq =>
          by_cases hq : (2 * q : ℤ) < m
          · rw [st _ (by omega) hq] at ihq
            rw [← ihq]; congr 1; push_cast; ring
          · exact W_out (by push_cast; omega)
      have dn : ∀ q : ℕ, W m t (m - 2 * q) j = false := by
        intro q
        induction q with
        | zero => exact W_out (by push_cast; omega)
        | succ q ihq =>
          by_cases hq : (0 : ℤ) ≤ m - 2 * q - 1
          · have := st (m - 2 * q - 1) hq (by omega)
            rw [show (m - 2 * q - 1 + 1 : ℤ) = m - 2 * q by ring, ihq] at this
            rw [← this]; congr 1; push_cast; ring
          · exact W_out (by push_cast; omega)
      by_cases hi : 0 ≤ i ∧ i < m
      · by_cases hodd : i % 2 = 0
        · have := dn ((m - i) / 2).toNat
          rwa [show (m - 2 * (((m - i) / 2).toNat : ℕ) : ℤ) = i by omega] at this
        · have := up ((i + 1) / 2).toNat
          rwa [show (2 * (((i + 1) / 2).toNat : ℕ) - 1 : ℤ) = i by omega] at this
      · exact W_out (by tauto)
    · exact W_out (by tauto)

private lemma plane_dead {n t : ℕ} :
    (∀ x y, plane n t x y = false) ↔
      (∀ i j, W ((n + 1) / 2) t i j = false) ∧ ∀ i j, W (n / 2) t i j = false := by
  constructor
  · intro h
    exact ⟨fun i j => by rw [← S_even (n := n) i j rfl rfl, ← plane_eq, h],
      fun i j => by rw [← S_odd (n := n) i j rfl rfl, ← plane_eq, h]⟩
  · rintro ⟨h1, h2⟩ x y
    rw [plane_eq, S, h1, h2, ite_self]

end OMA.P_oeis_a298819_c2

open OMA.S_oeis_a298819_c2 OMA.P_oeis_a298819_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298819_c2.main := by
  classical
  intro k hk
  have pk := strip_per k
  have pk' := strip_per (k + 1)
  have pos : ∀ j, 0 < a268754 j := fun j => (Nat.sInf_mem (strip_per j)).1
  refine ⟨pos k, ?_, ?_, ?_⟩
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : 2 * k / 2 = k := by omega
    have hd : (∃ t, ∀ x y, plane (2 * k) t x y = false) ↔ ∃ t, ∀ i, strip k t i = false := by
      constructor
      · rintro ⟨t, ht⟩
        rw [plane_dead, e2] at ht
        exact ⟨t, fun i => by rw [strip_eq hk, ht.2]⟩
      · rintro ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [plane_dead, e1, e2]
        exact ⟨strip_dead_W hk ht, strip_dead_W hk ht⟩
    have hp : eventualPeriod (plane (2 * k)) = a268754 k := by
      unfold a268754 eventualPeriod
      congr 1
      ext p
      have := per_plane (n := 2 * k) (p := p) (by omega)
      rw [e1, e2, and_self] at this
      exact this
    unfold a298819
    rw [hp]
    by_cases h : ∃ t, ∀ i, strip k t i = false
    · rw [if_pos (hd.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hd.mp h')), if_neg h]
  · rintro ⟨T, hT⟩
    have : Per (strip k) 1 := ⟨one_pos, T, fun t ht => by
      funext i
      rw [strip_dead hT t ht, strip_dead hT (t + 1) (by omega)]⟩
    exact Nat.dvd_one.mp ((per_iff pk one_pos).mp this)
  · have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e2 : (2 * k + 1) / 2 = k := by omega
    have hd : ¬ ∃ t, ∀ x y, plane (2 * k + 1) t x y = false := by
      rintro ⟨t, ht⟩
      rw [plane_dead, e1, e2] at ht
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact W_alive hk h t ht.2
      · exact W_alive (by omega) (by omega) t ht.1
    unfold a298819
    rw [if_neg hd]
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · have hl : 0 < Nat.lcm (a268754 k) (a268754 (k + 1)) := Nat.lcm_pos (pos k) (pos (k + 1))
      refine (per_plane (by omega)).mpr ?_
      rw [e1, e2]
      exact ⟨(per_iff pk' hl).mpr (Nat.dvd_lcm_right _ _), (per_iff pk hl).mpr (Nat.dvd_lcm_left _ _)⟩
    · intro p hp
      have h0 : 0 < p := hp.1
      have h1 := (per_plane (by omega)).mp hp
      rw [e1, e2] at h1
      exact Nat.le_of_dvd h0
        (Nat.lcm_dvd ((per_iff pk h0).mp h1.2) ((per_iff pk' h0).mp h1.1))
