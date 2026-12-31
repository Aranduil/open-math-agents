import OMAStatements.S_oeis_a159715_c2
import Mathlib

/-!
Proof of oeis-a159715-c2.

* From every place where w goes up one can walk to a local maximum without going below the start (`climb`). So with one
  local maximum the set of places with a number at least k has only one start (`one_start`) and is an arc (`is_arc`). It
  has 2(n + 1 - k) places.
* So an arrangement with one local maximum is a chain of arcs of lengths 2, 4, ..., 2(n - 1), each in the next one. The start
  moves back by 0, 1 or 2 places from one arc to the next (`psi_surj`). Every chain gives an arrangement (`psi_arr`) with one
  local maximum (`peak_iff`), and different chains give different ones (`psi_inj`).
* There are 2n places for the first arc and three choices for each of the other n - 2 (`chain_card_gen`, `count`).
-/

open Finset

namespace OMA.S_oeis_a159715_c2

/-! ### Arcs -/

section arcs

variable {N : ℕ} [NeZero N]

private lemma cast_val (x : ZMod N) : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x

omit [NeZero N] in
private lemma val_nat {j : ℕ} (h : j < N) : ((j : ℕ) : ZMod N).val = j := ZMod.val_cast_of_lt h

private lemma pred_cast : ((N - 1 : ℕ) : ZMod N) = -1 := by
  have h : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Nat.cast_sub h, ZMod.natCast_self]; simp

private lemma arc_card (s : ZMod N) {m : ℕ} (hm : m ≤ N) : (univ.filter fun y => (y - s).val < m).card = m := by
  conv_rhs => rw [← card_range m]
  symm
  refine card_nbij' (fun j => s + (j : ℕ)) (fun y => (y - s).val) ?_ ?_ ?_ ?_
  · intro j hj
    have hj := mem_range.mp hj
    rw [mem_coe, mem_filter, add_sub_cancel_left, val_nat (by omega)]
    exact ⟨mem_univ _, hj⟩
  · intro y hy
    simpa using hy
  · intro j hj
    have hj := mem_range.mp hj
    simp only [add_sub_cancel_left]
    exact val_nat (by omega)
  · intro y _
    simp only [cast_val]; ring

/-- The start of an arc is its only element whose predecessor is outside. -/
private lemma start_unique {s x : ZMod N} {m : ℕ} (h1 : (x - s).val < m) (h2 : ¬ (x - 1 - s).val < m) : x = s := by
  by_contra h
  have h3 : (x - s).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; exact h
  apply h2
  have h4 : x - 1 - s = (((x - s).val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), cast_val]; push_cast; ring
  rw [h4, val_nat (by have := (x - s).val_lt; omega)]
  omega

end arcs

/-! ### Words with one local maximum -/

section peaks

variable {n : ℕ} [NeZero (2 * n)] {w : ZMod (2 * n) → ℕ}

/-- From a place where `w` goes up, one can walk to a local maximum without going below the start. -/
private lemma climb {M : ℕ} (hM : ∀ i, w i ≤ M) (d : ℕ) : ∀ x, M - w x ≤ d → w (x - 1) < w x →
    ∃ j : ℕ, LocalMaxAt w (x + j) ∧ ∀ t ≤ j, w x ≤ w (x + t) := by
  classical
  induction d with
  | zero =>
    intro x hd hx
    have hex : ∃ r : ℕ, w (x + r) ≠ w x := ⟨2 * n - 1, by rw [pred_cast, ← sub_eq_add_neg]; omega⟩
    have h1 := Nat.find_spec hex
    have h2 : ∀ j < Nat.find hex, w (x + j) = w x := fun j hj => not_not.mp (Nat.find_min hex hj)
    have h3 : 0 < Nat.find hex := by
      rw [Nat.find_pos]; simp
    have h4 := hM (x + (Nat.find hex : ℕ))
    have h5 := hM x
    refine ⟨0, ⟨Nat.find hex, h3, ?_, ?_, ?_⟩, ?_⟩
    · simpa using h2
    · simpa using hx
    · simp only [Nat.cast_zero, add_zero]; omega
    · intro t ht; rw [show t = 0 by omega]; simp
  | succ d ih =>
    intro x hd hx
    have hex : ∃ r : ℕ, w (x + r) ≠ w x := ⟨2 * n - 1, by rw [pred_cast, ← sub_eq_add_neg]; omega⟩
    have h1 := Nat.find_spec hex
    have h2 : ∀ j < Nat.find hex, w (x + j) = w x := fun j hj => not_not.mp (Nat.find_min hex hj)
    have h3 : 0 < Nat.find hex := by
      rw [Nat.find_pos]; simp
    generalize Nat.find hex = r at h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h4 | h4
    · refine ⟨0, ⟨r, h3, ?_, ?_, ?_⟩, ?_⟩
      · simpa using h2
      · simpa using hx
      · simpa using h4
      · intro t ht; rw [show t = 0 by omega]; simp
    · have h5 : w (x + r - 1) = w x := by
        have := h2 (r - 1) (by omega)
        rwa [Nat.cast_sub h3, Nat.cast_one, ← add_sub_assoc] at this
      obtain ⟨j, hj, hj2⟩ := ih (x + r) (by have := hM (x + r); omega) (by omega)
      refine ⟨r + j, by rwa [Nat.cast_add, ← add_assoc], fun t ht => ?_⟩
      rcases Nat.lt_or_ge t r with h6 | h6
      · rw [h2 t h6]
      · have := hj2 (t - r) (by omega)
        rw [Nat.cast_sub h6, show x + (r : ZMod (2 * n)) + ((t : ZMod (2 * n)) - r) = x + t by ring] at this
        omega

omit [NeZero (2 * n)] in
private lemma one_start_aux {k : ℕ} {x y : ZMod (2 * n)} {j j' : ℕ} (h : x + (j : ZMod (2 * n)) = y + j') (hj : j ≤ j')
    (hx : w (x - 1) < k) (hy : ∀ t ≤ j', k ≤ w (y + t)) : x = y := by
  have h1 : x = y + ((j' - j : ℕ) : ZMod (2 * n)) := by rw [Nat.cast_sub hj]; linear_combination h
  rcases Nat.eq_zero_or_pos (j' - j) with h2 | h2
  · rw [h1, h2]; simp
  · exfalso
    have h3 : x - 1 = y + ((j' - j - 1 : ℕ) : ZMod (2 * n)) := by rw [Nat.cast_sub h2, h1]; push_cast; ring
    have := hy (j' - j - 1) (by omega)
    rw [← h3] at this
    omega

private lemma one_start {M : ℕ} (hM : ∀ i, w i ≤ M) (h : ∀ x y, LocalMaxAt w x → LocalMaxAt w y → x = y) {k : ℕ}
    {x y : ZMod (2 * n)} (hx : w (x - 1) < k) (hx' : k ≤ w x) (hy : w (y - 1) < k) (hy' : k ≤ w y) : x = y := by
  obtain ⟨j, p1, q1⟩ := climb hM _ x le_rfl (by omega)
  obtain ⟨j', p2, q2⟩ := climb hM _ y le_rfl (by omega)
  have h1 := h _ _ p1 p2
  rcases le_total j j' with h2 | h2
  · exact one_start_aux h1 h2 hx fun t ht => hy'.trans (q2 t ht)
  · exact (one_start_aux h1.symm h2 hy fun t ht => hx'.trans (q1 t ht)).symm

/-- If the numbers `≥ k` have only one start, they form an arc. -/
private lemma is_arc {k : ℕ} (h1 : ∀ x y, w (x - 1) < k → k ≤ w x → w (y - 1) < k → k ≤ w y → x = y)
    {z z' : ZMod (2 * n)} (hz : w z < k) (hz' : k ≤ w z') :
    ∃ s, ∀ y, k ≤ w y ↔ (y - s).val < (univ.filter fun y => k ≤ w y).card := by
  classical
  have back : ∀ y, k ≤ w y → ∃ j : ℕ, w (y - j - 1) < k ∧ ∀ t ≤ j, k ≤ w (y - t) := by
    intro y hy
    have hex : ∃ j : ℕ, w (y - j - 1) < k := by
      refine ⟨(y - z).val - 1, ?_⟩
      have h3 : (y - z).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; rintro rfl; omega
      rw [Nat.cast_sub (by omega), cast_val]
      rwa [show y - (y - z - ((1 : ℕ) : ZMod (2 * n))) - 1 = z by push_cast; ring]
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => ?_⟩
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; simpa using hy
    · have := Nat.find_min hex (show t - 1 < Nat.find hex by omega)
      rw [Nat.cast_sub h] at this
      rw [show y - ((t : ZMod (2 * n)) - ((1 : ℕ) : ZMod (2 * n))) - 1 = y - t by push_cast; ring] at this
      omega
  obtain ⟨j0, hj0, hj0'⟩ := back z' hz'
  set s := z' - (j0 : ZMod (2 * n)) with hs
  have hs1 : k ≤ w s := hj0' j0 le_rfl
  have hex : ∃ r : ℕ, w (s + r) < k := ⟨(z - s).val, by rw [cast_val]; simpa using hz⟩
  have hr := Nat.find_spec hex
  have hr' : ∀ v < Nat.find hex, k ≤ w (s + v) := fun v hv => not_lt.mp (Nat.find_min hex hv)
  generalize Nat.find hex = r at hr hr'
  have key : ∀ y, k ≤ w y ↔ (y - s).val < r := by
    intro y
    constructor
    · intro hy
      obtain ⟨j, hj, hj'⟩ := back y hy
      have h2 : y - j = s := h1 _ _ hj (hj' j le_rfl) hj0 hs1
      by_contra hc
      have h3 : (y - s).val ≤ j := by
        rw [← h2, sub_sub_cancel, ZMod.val_natCast]; exact Nat.mod_le _ _
      have := hj' (j - r) (by omega)
      rw [Nat.cast_sub (by omega), show y - ((j : ZMod (2 * n)) - r) = y - j + r by ring, h2] at this
      omega
    · intro hy
      have := hr' _ hy
      rwa [cast_val, add_sub_cancel] at this
  refine ⟨s, fun y => ?_⟩
  have h4 : r ≤ 2 * n := by
    by_contra hc
    have := hr' (z - s).val (by have := (z - s).val_lt; omega)
    rw [cast_val, add_sub_cancel] at this
    omega
  rw [key, filter_congr fun y _ => key y, arc_card s h4]

end peaks

/-! ### Chains of arcs -/

section chains

variable {m : ℕ}

private instance (m : ℕ) : NeZero (2 * (m + 2)) := ⟨by omega⟩

/-- The place `i` lies in the arc of length `2(j+1)` that starts at `σ j`. -/
private def InArc (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (j : Fin (m + 1)) (i : ZMod (2 * (m + 2))) : Prop :=
  (i - σ j).val < 2 * ((j : ℕ) + 1)

private instance (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (j : Fin (m + 1)) (i : ZMod (2 * (m + 2))) :
    Decidable (InArc σ j i) := inferInstanceAs (Decidable (_ < _))

/-- Each arc lies in the next one. -/
private def Chain (σ : Fin (m + 1) → ZMod (2 * (m + 2))) : Prop :=
  ∀ j : Fin m, (σ j.castSucc - σ j.succ).val < 3

/-- The arrangement of a chain: the number of arcs that contain a place, plus one. -/
private def psi (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (i : ZMod (2 * (m + 2))) : ℕ :=
  1 + (univ.filter fun j => InArc σ j i).card

private lemma arc_step {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) (j : Fin m) {i : ZMod (2 * (m + 2))}
    (hi : InArc σ j.castSucc i) : InArc σ j.succ i := by
  unfold InArc at *
  have h1 := ZMod.val_add_le (i - σ j.castSucc) (σ j.castSucc - σ j.succ)
  have h2 := h j
  rw [sub_add_sub_cancel] at h1
  rw [Fin.val_castSucc] at hi
  rw [Fin.val_succ]
  omega

private lemma arc_mono {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) {i : ZMod (2 * (m + 2))} (d : ℕ) :
    ∀ j j' : Fin (m + 1), (j' : ℕ) = j + d → InArc σ j i → InArc σ j' i := by
  induction d with
  | zero => intro j j' hj hi; rwa [show j' = j from Fin.ext (by omega)]
  | succ d ih =>
    intro j j' hj hi
    have h1 := j'.isLt
    have h2 := ih j (⟨j + d, by omega⟩ : Fin m).castSucc rfl hi
    have h3 := arc_step h _ h2
    rwa [show j' = (⟨j + d, by omega⟩ : Fin m).succ from Fin.ext (by rw [Fin.val_succ]; exact hj)]

private lemma level {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) (j : Fin (m + 1)) (i : ZMod (2 * (m + 2))) :
    m + 2 - j ≤ psi σ i ↔ InArc σ j i := by
  have hj := j.isLt
  constructor
  · intro h1
    by_contra h2
    have h3 : (univ.filter fun j => InArc σ j i) ⊆ Finset.Ioi j := by
      intro j' hj'
      rw [mem_filter] at hj'
      rw [Finset.mem_Ioi]
      by_contra h4
      exact h2 (arc_mono h (j - j') j' j (by have := not_lt.mp h4; have : (j' : ℕ) ≤ j := this; omega) hj'.2)
    have h4 := card_le_card h3
    rw [Fin.card_Ioi] at h4
    unfold psi at h1
    omega
  · intro h1
    have h3 : Finset.Ici j ⊆ univ.filter fun j => InArc σ j i := by
      intro j' hj'
      rw [Finset.mem_Ici] at hj'
      rw [mem_filter]
      exact ⟨mem_univ _, arc_mono h (j' - j) j j' (by have : (j : ℕ) ≤ j' := hj'; omega) h1⟩
    have h4 := card_le_card h3
    rw [Fin.card_Ici] at h4
    unfold psi
    omega

private lemma psi_range (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (i : ZMod (2 * (m + 2))) :
    1 ≤ psi σ i ∧ psi σ i ≤ m + 2 := by
  have h := card_le_univ (univ.filter fun j => InArc σ j i)
  rw [Fintype.card_fin] at h
  unfold psi
  omega

private lemma psi_ge_card {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ m + 3) :
    (univ.filter fun i => k ≤ psi σ i).card = 2 * (m + 3 - k) := by
  rcases Nat.lt_or_ge k 2 with h3 | h3
  · rw [filter_true_of_mem fun i _ => by have := (psi_range σ i).1; omega, card_univ, ZMod.card]
    omega
  rcases Nat.lt_or_ge (m + 2) k with h4 | h4
  · rw [filter_false_of_mem fun i _ => by have := (psi_range σ i).2; omega, card_empty]
    omega
  · have h5 : ∀ i, k ≤ psi σ i ↔ (i - σ ⟨m + 2 - k, by omega⟩).val < 2 * (m + 3 - k) := by
      intro i
      have := level h ⟨m + 2 - k, by omega⟩ i
      unfold InArc at this
      simp only at this
      rwa [show m + 2 - (m + 2 - k) = k by omega, show m + 2 - k + 1 = m + 3 - k by omega] at this
    rw [filter_congr fun i _ => h5 i, arc_card _ (by omega)]

private lemma eq_card (w : ZMod (2 * (m + 2)) → ℕ) (k : ℕ) :
    {i | w i = k}.ncard + (univ.filter fun i => k + 1 ≤ w i).card = (univ.filter fun i => k ≤ w i).card := by
  rw [show {i | w i = k} = ((univ.filter fun i => w i = k : Finset _) : Set _) by ext; simp, Set.ncard_coe_finset,
    ← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  · rw [disjoint_filter]; intro i _ h; omega

private lemma psi_arr {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) : IsArrangement (m + 2) (psi σ) := by
  refine ⟨psi_range σ, fun k h1 h2 => ?_⟩
  have h3 := eq_card (psi σ) k
  rw [psi_ge_card h k h1 (by omega), psi_ge_card h (k + 1) (by omega) (by omega)] at h3
  omega

private lemma arr_ge_card {w : ZMod (2 * (m + 2)) → ℕ} (h : IsArrangement (m + 2) w) (d : ℕ) (hd : d ≤ m + 2) :
    (univ.filter fun i => m + 3 - d ≤ w i).card = 2 * d := by
  induction d with
  | zero => rw [filter_false_of_mem fun i _ => by have := (h.1 i).2; omega, card_empty]
  | succ d ih =>
    have h1 := eq_card w (m + 3 - (d + 1))
    rw [h.2 _ (by omega) (by omega), show m + 3 - (d + 1) + 1 = m + 3 - d by omega, ih (by omega)] at h1
    omega

private lemma self_in (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (j : Fin (m + 1)) : InArc σ j (σ j) := by
  unfold InArc; rw [sub_self, ZMod.val_zero]; omega

private lemma pred_out (σ : Fin (m + 1) → ZMod (2 * (m + 2))) (j : Fin (m + 1)) : ¬ InArc σ j (σ j - 1) := by
  have := j.isLt
  unfold InArc
  rw [show σ j - 1 - σ j = -1 by ring, ← pred_cast, val_nat (by omega)]
  omega

private lemma peak_iff {σ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) (i : ZMod (2 * (m + 2))) :
    LocalMaxAt (psi σ) i ↔ i = σ 0 := by
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    have h4 := (psi_range σ i).2
    have h5 := (psi_range σ (i - 1)).1
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), psi σ i = m + 2 - j := ⟨⟨m + 2 - psi σ i, by omega⟩, by simp only; omega⟩
    have h6 : InArc σ j i := (level h j i).mp hj.ge
    have h7 : ¬ InArc σ j (i - 1) := fun hc => by have := (level h j _).mpr hc; omega
    have h8 : i = σ j := start_unique h6 h7
    have h9 : ¬ InArc σ j (i + r) := fun hc => by have := (level h j _).mpr hc; omega
    have hjl := j.isLt
    have h10 : ∀ y, InArc σ j y → psi σ y = m + 2 - j := by
      intro y hy
      have h11 : (y - σ j).val < r := by
        by_contra hc
        apply h9
        unfold InArc at hy ⊢
        rw [h8, add_sub_cancel_left, val_nat (by omega)]
        omega
      have := h1 _ h11
      rwa [cast_val, h8, add_sub_cancel, ← h8, hj] at this
    have h12 := h10 (σ 0) (arc_mono h j 0 j (by simp) (self_in σ 0))
    have h13 := (level h 0 (σ 0)).mpr (self_in σ 0)
    rw [h8]; congr 1
    apply Fin.ext
    simp only [Fin.val_zero] at h13 ⊢
    omega
  · rintro rfl
    have top : ∀ y, InArc σ 0 y ↔ psi σ y = m + 2 := by
      intro y
      have h1 := level h 0 y
      have h2 := (psi_range σ y).2
      simp only [Fin.val_zero] at h1
      rw [← h1]; omega
    have h0 := (top _).mp (self_in σ 0)
    refine ⟨2, by norm_num, fun j hj => ?_, ?_, ?_⟩
    · rw [h0, ← top]
      unfold InArc
      rw [add_sub_cancel_left, val_nat (by omega)]
      simpa using hj
    · have h1 := (top (σ 0 - 1)).not.mp (pred_out σ 0)
      have h2 := (psi_range σ (σ 0 - 1)).2
      omega
    · have h1 : ¬ InArc σ 0 (σ 0 + (2 : ℕ)) := by
        unfold InArc
        rw [add_sub_cancel_left, val_nat (by omega)]
        simp
      have h1 := (top _).not.mp h1
      have h2 := (psi_range σ (σ 0 + (2 : ℕ))).2
      omega

private lemma psi_inj {σ τ : Fin (m + 1) → ZMod (2 * (m + 2))} (h : Chain σ) (h' : Chain τ) (e : psi σ = psi τ) :
    σ = τ := by
  funext j
  refine start_unique (m := 2 * ((j : ℕ) + 1)) ?_ ?_
  · have := (level h j (σ j)).mpr (self_in σ j)
    rw [e] at this
    exact (level h' j _).mp this
  · intro hc
    have := (level h' j _).mpr hc
    rw [← e] at this
    exact pred_out σ j ((level h j _).mp this)

private lemma psi_surj {w : ZMod (2 * (m + 2)) → ℕ} (h : IsArrangement (m + 2) w)
    (h1 : {i | LocalMaxAt w i}.ncard = 1) : ∃ σ, Chain σ ∧ psi σ = w := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp h1
  have hu : ∀ x y, LocalMaxAt w x → LocalMaxAt w y → x = y := by
    intro x y hx hy
    have hx : x ∈ {i | LocalMaxAt w i} := hx
    have hy : y ∈ {i | LocalMaxAt w i} := hy
    rw [hp, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  have hex : ∀ k, 1 ≤ k → k ≤ m + 2 → ∃ z, w z = k := by
    intro k h2 h3
    have h4 := h.2 k h2 h3
    have h5 : {i | w i = k}.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    exact h5
  have harc : ∀ j : Fin (m + 1), ∃ s, ∀ y, m + 2 - j ≤ w y ↔ (y - s).val < 2 * ((j : ℕ) + 1) := by
    intro j
    have hj := j.isLt
    obtain ⟨z, hz⟩ := hex 1 le_rfl (by omega)
    obtain ⟨z', hz'⟩ := hex (m + 2) (by omega) le_rfl
    obtain ⟨s, hs⟩ := is_arc (w := w) (k := m + 2 - j)
      (fun x y a1 a2 a3 a4 => one_start (fun i => (h.1 i).2) hu a1 a2 a3 a4) (z := z) (z' := z') (by omega) (by omega)
    refine ⟨s, fun y => ?_⟩
    rw [hs y, show m + 2 - (j : ℕ) = m + 3 - (j + 1) by omega, arr_ge_card h (j + 1) (by omega)]
  choose σ hσ using harc
  have hc : Chain σ := by
    intro j
    have hj := j.isLt
    by_contra hc
    have h2 := (hσ j.castSucc (σ j.castSucc)).mpr (by rw [sub_self, ZMod.val_zero]; omega)
    have h3 := (hσ j.succ (σ j.castSucc)).mp (by rw [Fin.val_succ]; rw [Fin.val_castSucc] at h2; omega)
    rw [Fin.val_succ] at h3
    set c := (σ j.castSucc - σ j.succ).val with hcd
    have h4 := (hσ j.castSucc (σ j.castSucc + ((2 * (j + 2) - c : ℕ) : ZMod (2 * (m + 2))))).mpr (by
      rw [add_sub_cancel_left, val_nat (by omega), Fin.val_castSucc]; omega)
    have h5 := (hσ j.succ _).mp (le_trans (by rw [Fin.val_succ, Fin.val_castSucc]; omega) h4)
    rw [show σ j.castSucc + ((2 * (j + 2) - c : ℕ) : ZMod (2 * (m + 2))) - σ j.succ =
      ((2 * (j + 2) : ℕ) : ZMod (2 * (m + 2))) by
        rw [Nat.cast_sub (by omega), hcd, cast_val]; ring, val_nat (by omega), Fin.val_succ] at h5
    omega
  refine ⟨σ, hc, funext fun i => ?_⟩
  have h2 := psi_range σ i
  have h3 := h.1 i
  have h4 : ∀ k, 2 ≤ k → k ≤ m + 2 → (k ≤ psi σ i ↔ k ≤ w i) := by
    intro k h5 h6
    have h7 := level hc ⟨m + 2 - k, by omega⟩ i
    have h8 := hσ ⟨m + 2 - k, by omega⟩ i
    unfold InArc at h7
    rw [← h7] at h8
    simp only [show m + 2 - (m + 2 - k) = k by omega] at h8
    exact h8.symm
  rcases lt_trichotomy (psi σ i) (w i) with h5 | h5 | h5
  · have := (h4 (w i) (by omega) (by omega)).mpr le_rfl; omega
  · exact h5
  · have := (h4 (psi σ i) (by omega) (by omega)).mp le_rfl; omega

open Classical in
private lemma chain_card_gen (N : ℕ) [NeZero N] (hN : 3 ≤ N) (m : ℕ) : (univ.filter fun σ : Fin (m + 1) → ZMod N =>
    ∀ j : Fin m, (σ j.castSucc - σ j.succ).val < 3).card = N * 3 ^ m := by
  induction m with
  | zero => rw [filter_true_of_mem fun σ _ j => j.elim0, card_univ]; simp [ZMod.card]
  | succ m ih =>
    rw [card_filter, ← (Fin.consEquiv fun _ : Fin (m + 2) => ZMod N).sum_comp, Fintype.sum_prod_type_right]
    have h1 : ∀ σ : Fin (m + 1) → ZMod N, (∑ x : ZMod N, if ∀ j : Fin (m + 1),
        ((Fin.consEquiv fun _ : Fin (m + 2) => ZMod N) (x, σ) j.castSucc -
          (Fin.consEquiv fun _ : Fin (m + 2) => ZMod N) (x, σ) j.succ).val < 3 then 1 else 0) =
        if ∀ j : Fin m, (σ j.castSucc - σ j.succ).val < 3 then 3 else 0 := by
      intro σ
      have h2 : ∀ x : ZMod N, (∀ j : Fin (m + 1), ((Fin.consEquiv fun _ : Fin (m + 2) => ZMod N) (x, σ) j.castSucc -
          (Fin.consEquiv fun _ : Fin (m + 2) => ZMod N) (x, σ) j.succ).val < 3) ↔
          (x - σ 0).val < 3 ∧ ∀ j : Fin m, (σ j.castSucc - σ j.succ).val < 3 := by
        intro x
        rw [Fin.forall_fin_succ]
        exact Iff.rfl
      simp only [h2]
      split_ifs with h3
      · simp only [h3, implies_true, and_true]
        rw [← card_filter, arc_card _ hN]
      · simp [h3]
    rw [sum_congr rfl fun σ _ => h1 σ, ← sum_filter, sum_const, ih, smul_eq_mul, pow_succ]
    ring

private lemma count (m : ℕ) : a (m + 2) = 2 * (m + 2) * 3 ^ m := by
  classical
  rw [← chain_card_gen (2 * (m + 2)) (by omega) m, a, ← Set.ncard_coe_finset]
  change Set.ncard {w : ZMod (2 * (m + 2)) → ℕ | IsArrangement (m + 2) w ∧ {i | LocalMaxAt w i}.ncard = 1} = _
  have hinj : Set.InjOn psi ((univ.filter fun σ : Fin (m + 1) → ZMod (2 * (m + 2)) =>
      ∀ j : Fin m, (σ j.castSucc - σ j.succ).val < 3 : Finset _) : Set (Fin (m + 1) → ZMod (2 * (m + 2)))) := by
    intro σ h1 τ h2 e
    exact psi_inj (mem_filter.mp (mem_coe.mp h1)).2 (mem_filter.mp (mem_coe.mp h2)).2 e
  refine Eq.trans ?_ hinj.ncard_image
  · congr 1
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, h3, h4⟩ := psi_surj h1 h2
      exact ⟨σ, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h3⟩), h4⟩
    · rintro ⟨σ, h3, rfl⟩
      have h3 : Chain σ := (mem_filter.mp (mem_coe.mp h3)).2
      refine ⟨psi_arr h3, ?_⟩
      rw [show {i | LocalMaxAt (psi σ) i} = {σ 0} by ext i; exact peak_iff h3 i, Set.ncard_singleton]

end chains

private lemma a_zero : a 0 = 0 := by
  have h : IsEmpty {w : ZMod (2 * 0) → ℕ // IsArrangement 0 w ∧ {i | LocalMaxAt w i}.ncard = 1} :=
    ⟨fun w => by have := w.2.1.1 0; omega⟩
  rw [a]; exact Nat.card_of_isEmpty

private lemma a_one : a 1 = 0 := by
  have h : IsEmpty {w : ZMod (2 * 1) → ℕ // IsArrangement 1 w ∧ {i | LocalMaxAt w i}.ncard = 1} := by
    refine ⟨fun w => ?_⟩
    obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp w.2.2
    have h1 : LocalMaxAt w.1 i := by
      have : i ∈ {i | LocalMaxAt w.1 i} := by rw [hi]; exact Set.mem_singleton i
      exact this
    obtain ⟨r, _, _, h2, _⟩ := h1
    have h3 := w.2.1.1 i
    have h4 := w.2.1.1 (i - 1)
    omega
  rw [a]; exact Nat.card_of_isEmpty

private lemma gf : PowerSeries.mk (fun n => (a n : ℚ)) =
    2 * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X) * ((1 - 3 * PowerSeries.X) ^ 2)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have e1 : (PowerSeries.mk fun n => (a n : ℚ)) * (1 - 3 * PowerSeries.X) ^ 2 = PowerSeries.mk (fun n => (a n : ℚ)) -
      PowerSeries.C 6 * (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X) +
      PowerSeries.C 9 * (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 2) := by
    rw [show (PowerSeries.C (6 : ℚ)) = 6 from rfl, show (PowerSeries.C (9 : ℚ)) = 9 from rfl]; ring
  have e2 : (2 : PowerSeries ℚ) * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X) =
      PowerSeries.C 4 * PowerSeries.X ^ 2 - PowerSeries.C 6 * PowerSeries.X ^ 3 := by
    rw [show (PowerSeries.C (6 : ℚ)) = 6 from rfl, show (PowerSeries.C (4 : ℚ)) = 4 from rfl]; ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [a_zero, PowerSeries.coeff_mul_X_pow']
  | 1 => simp [a_one, a_zero, PowerSeries.coeff_mul_X_pow']
  | 2 => rw [PowerSeries.coeff_mul_X_pow', show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_mul_X]
         simp [a_one, a_zero, count 0]
  | 3 => rw [PowerSeries.coeff_mul_X_pow', show (3 : ℕ) = 2 + 1 from rfl, PowerSeries.coeff_succ_mul_X]
         have h1 := count 0
         have h2 := count 1
         simp only [zero_add] at h1
         norm_num [a_one, h1, h2]
  | k + 4 =>
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_succ_mul_X, if_pos (by omega), if_neg (by omega), if_neg (by omega),
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, count (k + 2), show k + 3 = k + 1 + 2 by ring, count (k + 1),
      show k + 1 + 2 + 1 - 2 = k + 2 by omega, count k]
    push_cast
    ring

private lemma all_parts :
    (∀ n, 1 < n → a n = 2 * 3 ^ (n - 2) * n) ∧
    (∀ n, 3 < n → (a n : ℤ) = 6 * a (n - 1) - 9 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) =
      2 * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X) * ((1 - 3 * PowerSeries.X) ^ 2)⁻¹ ∧
    (List.range 12).map (fun i => a (i + 2)) =
      [4, 18, 72, 270, 972, 3402, 11664, 39366, 131220, 433026, 1417176, 4605822] := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, gf, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [count, Nat.add_sub_cancel]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 1 + 2 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 = m + 2 + 2 by ring, count, count,
      count]
    push_cast
    ring
  · rw [show (fun i => a (i + 2)) = fun i => 2 * (i + 2) * 3 ^ i from funext count]
    decide

end OMA.S_oeis_a159715_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a159715_c2.main :=
  OMA.S_oeis_a159715_c2.all_parts
