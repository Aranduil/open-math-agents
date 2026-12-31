import OMAStatements.S_arxiv_2501_10112_c2
import Mathlib

namespace OMA.CB
open OMA.S_arxiv_2501_10112_c2


section words
variable {V : Type} [DecidableEq V]

/-- In every prefix, `x` occurs as often as `y` or once more. -/
def Lead (x y : V) (w : List V) : Prop := ∀ p, (w.take p).count y ≤ (w.take p).count x ∧ (w.take p).count x ≤ (w.take p).count y + 1

lemma lead_cons (x y a : V) (w : List V) (h : x ≠ y) :
    Lead x y (a :: w) ↔ (a = x ∧ Lead y x w) ∨ (a ≠ x ∧ a ≠ y ∧ Lead x y w) := by
  have key : Lead x y (a :: w) ↔ ∀ p, (a :: w.take p).count y ≤ (a :: w.take p).count x ∧
      (a :: w.take p).count x ≤ (a :: w.take p).count y + 1 := by
    constructor
    · intro H p; simpa using H (p + 1)
    · rintro H (_ | p)
      · simp
      · simpa using H p
  rw [key]
  by_cases hx : a = x
  · subst hx
    have : ∀ l : List V, (a :: l).count y = l.count y := fun l => List.count_cons_of_ne h
    simp only [this, List.count_cons_self, Lead]
    constructor
    · intro H; exact Or.inl ⟨trivial, fun p => by have := H p; omega⟩
    · rintro (⟨-, H⟩ | ⟨h1, -⟩) p
      · have := H p; omega
      · exact absurd rfl h1
  · by_cases hy : a = y
    · subst hy
      constructor
      · intro H
        have := (H 0).1
        rw [List.count_cons_self, List.count_cons_of_ne (Ne.symm h)] at this
        simp at this
      · rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
        · exact absurd h1 hx
        · exact absurd rfl h1
    · have h1 : ∀ l : List V, (a :: l).count y = l.count y := fun l => List.count_cons_of_ne hy
      have h2 : ∀ l : List V, (a :: l).count x = l.count x := fun l => List.count_cons_of_ne hx
      simp only [h1, h2, Lead, hx, hy, false_and, false_or, ne_eq, not_false_eq_true, true_and]

lemma lead_iff : ∀ (w : List V) (x y : V), x ≠ y →
    (Lead x y w ↔ Alternate w x y ∧ (w.filter (fun z => z = x ∨ z = y)).head? ≠ some y) := by
  intro w
  induction w with
  | nil => intro x y _; simp [Lead, Alternate]
  | cons a w ih =>
    intro x y h
    have hsw : (fun z => decide (z = y ∨ z = x)) = fun z => decide (z = x ∨ z = y) := by
      funext z; simp only [or_comm]
    rw [lead_cons x y a w h, ih x y h, ih y x h.symm, Alternate, Alternate, Alternate, hsw]
    by_cases hx : a = x
    · subst hx
      rw [List.filter_cons_of_pos (by simp), List.isChain_cons]
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, List.head?_cons, Option.some.injEq, h, not_false_eq_true, and_true]
      rw [and_comm]
      refine and_congr_left fun _ => ⟨fun H b hb e => H (e ▸ hb), fun H hb => H a hb rfl⟩
    · by_cases hy : a = y
      · subst hy
        rw [List.filter_cons_of_pos (by simp)]
        simp [hx]
      · rw [List.filter_cons_of_neg (by simp [hx, hy])]
        simp [hx, hy]

lemma alt_iff (w : List V) (x y : V) (h : x ≠ y) : Alternate w x y ↔ Lead x y w ∨ Lead y x w := by
  have hsw : (fun z => decide (z = y ∨ z = x)) = fun z => decide (z = x ∨ z = y) := by
    funext z; simp only [or_comm]
  rw [lead_iff w x y h, lead_iff w y x h.symm]
  simp only [Alternate, hsw]
  constructor
  · intro H
    by_cases h1 : (w.filter (fun z => decide (z = x ∨ z = y))).head? = some y
    · exact Or.inr ⟨H, by rw [h1]; exact fun e => h (Option.some.inj e).symm⟩
    · exact Or.inl ⟨H, h1⟩
  · rintro (H | H) <;> exact H.1

end words

section forward
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {X : Set V} {w : List V}

/-- Occurrences in the prefix of length `p`. -/
def oc (w : List V) (p : ℕ) (v : V) : ℕ := (w.take p).count v

lemma clique_lead (hw : Represents w G) {C : Set V} (hC : G.IsClique C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    (∀ p, oc w p y ≤ oc w p x ∧ oc w p x ≤ oc w p y + 1) ∨ (∀ p, oc w p x ≤ oc w p y ∧ oc w p y ≤ oc w p x + 1) := by
  by_cases h : x = y
  · subst h; exact Or.inl fun p => ⟨le_rfl, Nat.le_succ _⟩
  · exact (alt_iff w x y h).mp ((hw.2 x y h).mp (hC hx hy h))

lemma oc_ne (hw : Represents w G) {x y : V} (h : x ≠ y) : ∃ p ≤ w.length, oc w p x ≠ oc w p y := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (hw.1 x)
  by_contra! H
  have h1 := H k hk.le
  have h2 := H (k + 1) hk
  simp only [oc, List.take_succ, List.count_append, List.getElem?_eq_getElem hk, e] at h1 h2
  simp [h] at h2
  omega

/-- The clique `Y` can be numbered in the order of first occurrence. -/
lemma numbering (hw : Represents w G) {C : Set V} (hC : G.IsClique C) : ∃ e : C ≃ Fin (Nat.card C),
    ∀ y y' : C, e y ≤ e y' → ∀ p, oc w p y' ≤ oc w p y ∧ oc w p y ≤ oc w p y' + 1 := by
  classical
  let f : C → ℕᵒᵈ := fun y => OrderDual.toDual (∑ p ∈ Finset.range (w.length + 1), oc w p y)
  have hf : Function.Injective f := by
    intro y y' h
    by_contra hn
    have hn' : (y : V) ≠ y' := fun e => hn (Subtype.ext e)
    have h' : ∑ p ∈ Finset.range (w.length + 1), oc w p y = ∑ p ∈ Finset.range (w.length + 1), oc w p y' := h
    obtain ⟨p, hp, hne⟩ := oc_ne hw hn'
    have hp' : p ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (by omega)
    rcases clique_lead hw hC y.2 y'.2 with H | H
    · exact hne ((Finset.sum_eq_sum_iff_of_le (fun p _ => (H p).1)).mp h'.symm p hp').symm
    · exact hne ((Finset.sum_eq_sum_iff_of_le (fun p _ => (H p).1)).mp h' p hp')
  letI : LinearOrder C := LinearOrder.lift' f hf
  let e : C ≃o Fin (Nat.card C) := (Fintype.orderIsoFinOfCardEq C Nat.card_eq_fintype_card.symm).symm
  refine ⟨e.toEquiv, fun y y' h => ?_⟩
  have h1 : y ≤ y' := e.le_iff_le.mp h
  have h2 : ∑ p ∈ Finset.range (w.length + 1), oc w p y' ≤ ∑ p ∈ Finset.range (w.length + 1), oc w p y := h1
  rcases clique_lead hw hC y.2 y'.2 with H | H
  · exact H
  · have h4 : ∑ p ∈ Finset.range (w.length + 1), oc w p y ≤ ∑ p ∈ Finset.range (w.length + 1), oc w p y' :=
      Finset.sum_le_sum fun p _ => (H p).1
    have h3 : y = y' := hf (congrArg OrderDual.toDual (le_antisymm h4 h2))
    subst h3
    exact fun p => ⟨le_rfl, Nat.le_succ _⟩

/-- Letters of `Y` in the prefix. -/
noncomputable def tot (w : List V) (X : Set V) (p : ℕ) : ℕ := by classical exact ∑ y : ↥Xᶜ, oc w p y

lemma tot_iff {n : ℕ} (e : ↥Xᶜ ≃ Fin n)
    (he : ∀ y y' : ↥Xᶜ, e y ≤ e y' → ∀ p, oc w p y' ≤ oc w p y ∧ oc w p y ≤ oc w p y' + 1) (p : ℕ) (y : ↥Xᶜ) (a : ℕ) :
    oc w p y ≤ a ↔ tot w X p ≤ (e y : ℕ) + n * a := by
  classical
  have h1 : tot w X p = ∑ i : Fin n, oc w p (e.symm i) := by
    rw [tot]; exact (Equiv.sum_comp e.symm (fun y : ↥Xᶜ => oc w p y)).symm
  have h2 : ∑ i : Fin n, (a + if i < e y then 1 else 0) = (e y : ℕ) + n * a := by
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    have : (Finset.univ.filter fun i : Fin n => i < e y) = Finset.Iio (e y) := by ext; simp
    rw [this, Fin.card_Iio]; simp [add_comm]
  have h3 : ∑ i : Fin n, (a + if i ≤ e y then 1 else 0) = (e y : ℕ) + 1 + n * a := by
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    have : (Finset.univ.filter fun i : Fin n => i ≤ e y) = Finset.Iic (e y) := by ext; simp
    rw [this, Fin.card_Iic]; simp [add_comm]
  rw [h1]
  constructor
  · intro h
    rw [← h2]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have := (he (e.symm i) y (by simpa using hi.le) p).2; omega
    · have := (he y (e.symm i) (by simpa using hi) p).1; omega
  · intro h
    by_contra! hn
    have : ∑ i : Fin n, (a + if i ≤ e y then 1 else 0) ≤ ∑ i : Fin n, oc w p (e.symm i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · have := (he (e.symm i) y (by simpa using hi) p).1; omega
      · have := (he y (e.symm i) (by simpa using (not_le.mp hi).le) p).2; omega
    omega

lemma attain (f : ℕ → ℤ) (L : ℕ) (h : ∀ p, L ≤ p → f p = f L) : (∃ q, ∀ p, f p ≤ f q) ∧ ∃ q, ∀ p, f q ≤ f p := by
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image (Finset.range (L + 1)) f ⟨0, by simp⟩
  obtain ⟨q', -, hq'⟩ := Finset.exists_min_image (Finset.range (L + 1)) f ⟨0, by simp⟩
  have key : ∀ p, ∃ r ∈ Finset.range (L + 1), f p = f r := fun p => by
    by_cases hp : L ≤ p
    · exact ⟨L, by simp, h p hp⟩
    · exact ⟨p, by simp; omega, rfl⟩
  refine ⟨⟨q, fun p => ?_⟩, q', fun p => ?_⟩
  · obtain ⟨r, hr, e⟩ := key p; rw [e]; exact hq r hr
  · obtain ⟨r, hr, e⟩ := key p; rw [e]; exact hq' r hr

/-- From a word to arcs on the line. -/
lemma lifts (hw : Represents w G) (hX : G.IsClique X) (hY : G.IsClique Xᶜ) :
    ∃ (e : ↥Xᶜ ≃ Fin (Nat.card ↥Xᶜ)) (U E : X → ℤ), (∀ x, 0 ≤ U x ∧ E x ≤ 0) ∧
      (∀ x x', (U x ≤ U x' ∧ U x' ≤ U x + Nat.card ↥Xᶜ ∧ E x ≤ E x' ∧ E x' ≤ E x + Nat.card ↥Xᶜ) ∨
        (U x' ≤ U x ∧ U x ≤ U x' + Nat.card ↥Xᶜ ∧ E x' ≤ E x ∧ E x ≤ E x' + Nat.card ↥Xᶜ)) ∧
      ∀ (x : X) (y : ↥Xᶜ), G.Adj x y ↔ (U x ≤ (e y : ℕ) ∧ ((e y : ℕ) : ℤ) < E x + 2 * Nat.card ↥Xᶜ) ∨
        (U x ≤ (e y : ℕ) + (Nat.card ↥Xᶜ : ℤ) ∧ ((e y : ℕ) : ℤ) < E x + Nat.card ↥Xᶜ) := by
  classical
  obtain ⟨e, he⟩ := numbering hw hY
  generalize hn : Nat.card ↥Xᶜ = n at e he ⊢
  let f : X → ℕ → ℤ := fun x p => (tot w X p : ℤ) - n * oc w p x
  have hf : ∀ x p, w.length ≤ p → f x p = f x w.length := fun x p hp => by
    simp only [f, tot, oc, List.take_of_length_le hp, List.take_length]
  choose U hU using fun x => (attain (f x) _ (hf x)).1
  choose E hE using fun x => (attain (f x) _ (hf x)).2
  have h0 : ∀ x, f x 0 = 0 := fun x => by simp [f, tot, oc]
  refine ⟨e, fun x => f x (U x), fun x => f x (E x), fun x => ⟨by rw [← h0 x]; exact hU x 0, by rw [← h0 x]; exact hE x 0⟩,
    fun x x' => ?_, fun x y => ?_⟩
  · have key : ∀ x x' : X, (∀ p, oc w p x' ≤ oc w p x ∧ oc w p x ≤ oc w p x' + 1) →
        ∀ p, f x p ≤ f x' p ∧ f x' p ≤ f x p + n := fun x x' H p => by
      obtain ⟨h1, h2⟩ := H p
      simp only [f]
      have h1' : (n : ℤ) * oc w p x' ≤ n * oc w p x := by exact_mod_cast Nat.mul_le_mul_left n h1
      have h2' : (n : ℤ) * oc w p x ≤ n * oc w p x' + n := by
        have := Nat.mul_le_mul_left n h2; rw [mul_add, mul_one] at this; exact_mod_cast this
      constructor <;> linarith
    rcases clique_lead hw hX x.2 x'.2 with H | H
    · have K := key x x' H
      have a1 := (K (U x)).1.trans (hU x' (U x)); have a2 := (K (U x')).2; have a3 := hU x (U x')
      have a4 := (hE x (E x')).trans (K (E x')).1; have a5 := (hE x' (E x)).trans (K (E x)).2
      exact Or.inl ⟨a1, by linarith, a4, a5⟩
    · have K := key x' x H
      have a1 := (K (U x')).1.trans (hU x (U x')); have a2 := (K (U x)).2; have a3 := hU x' (U x)
      have a4 := (hE x' (E x)).trans (K (E x)).1; have a5 := (hE x (E x')).trans (K (E x')).2
      exact Or.inr ⟨a1, by linarith, a4, a5⟩
  · have hne : (x : V) ≠ y := fun h => y.2 (h ▸ x.2)
    rw [hw.2 x y hne, alt_iff w x y hne]
    have hy : ((e y : ℕ) : ℤ) < n := by exact_mod_cast (e y).2
    have ht := tot_iff e he
    have k1 : ∀ p, (oc w p y ≤ oc w p x ↔ f x p ≤ (e y : ℕ)) := fun p => by
      rw [ht p y]; simp only [f]; zify; constructor <;> intro h <;> linarith
    have k2 : ∀ p, (oc w p y ≤ oc w p x + 1 ↔ f x p ≤ (e y : ℕ) + (n : ℤ)) := fun p => by
      rw [ht p y, mul_add]; simp only [f]; zify; constructor <;> intro h <;> linarith
    have k3 : ∀ p, (oc w p x ≤ oc w p y ↔ ((e y : ℕ) : ℤ) < f x p + n) := fun p => by
      simp only [f]
      rcases h : oc w p x with _ | a
      · simp; omega
      · rw [Nat.succ_le_iff, ← not_le, ht p y]; push_cast; zify; constructor <;> intro h <;> linarith
    have k4 : ∀ p, (oc w p x ≤ oc w p y + 1 ↔ ((e y : ℕ) : ℤ) < f x p + 2 * n) := fun p => by
      simp only [f]
      rcases h : oc w p x with _ | _ | a
      · simp; omega
      · simp; omega
      · rw [show (a + 1 + 1 ≤ oc w p y + 1) ↔ ¬ (oc w p y ≤ a) by omega, ht p y]
        push_cast; zify; constructor <;> intro h <;> linarith
    refine or_congr ?_ ?_
    · constructor
      · intro H; exact ⟨(k1 _).mp (H _).1, (k4 _).mp (H _).2⟩
      · rintro ⟨h1, h2⟩ p
        exact ⟨(k1 p).mpr ((hU x p).trans h1), (k4 p).mpr (h2.trans_le (by linarith [hE x p]))⟩
    · constructor
      · intro H; exact ⟨(k2 _).mp (H _).2, (k3 _).mp (H _).1⟩
      · rintro ⟨h1, h2⟩ p
        exact ⟨(k3 p).mpr (h2.trans_le (by linarith [hE x p])), (k2 p).mpr ((hU x p).trans h1)⟩
end forward


section arcs

lemma arc_iff (n : ℤ) (hn : 0 < n) (D F t : ℤ) : (∃ k : ℤ, D ≤ t + k * n ∧ t + k * n < F) ↔ D + (t - D) % n < F := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have h3 : (t - D + k * n) % n = (t - D) % n := Int.add_mul_emod_self_right ..
    have h4 : (t - D + k * n) % n ≤ t - D + k * n := by
      have h5 := Int.emod_add_mul_ediv (t - D + k * n) n
      have h6 := mul_nonneg hn.le (Int.ediv_nonneg (a := t - D + k * n) (by linarith) hn.le)
      linarith
    rw [h3] at h4; linarith
  · intro h
    have h3 := Int.emod_add_mul_ediv (t - D) n
    have h4 := Int.emod_nonneg (t - D) hn.ne'
    refine ⟨-((t - D) / n), ?_, ?_⟩ <;> nlinarith

lemma two_turns (n : ℤ) (hn : 0 < n) (U F j : ℤ) (h0 : 0 ≤ U) (hF : F ≤ 2 * n) (hj : 0 ≤ j) (hj' : j < n) :
    ((U ≤ j ∧ j < F) ∨ (U ≤ j + n ∧ j + n < F)) ↔ U + (j - U) % n < F := by
  rw [← arc_iff n hn]
  constructor
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · rintro ⟨k, h1, h2⟩
    have k0 : 0 ≤ k := by by_contra! hk; nlinarith
    have k1 : k < 2 := by by_contra! hk; nlinarith
    interval_cases k
    · left; simpa using And.intro h1 h2
    · right; simpa using And.intro h1 h2

lemma one_turn (n : ℤ) (hn : 0 < n) (D F j : ℤ) (h0 : 0 ≤ D) (h1 : D ≤ n) (hF : F ≤ D + n) (hj : 0 ≤ j) (hj' : j < n) :
    ((D ≤ j ∧ j < F) ∨ j + n < F) ↔ D + (j - D) % n < F := by
  by_cases h : D ≤ j
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · have : (j - D) % n = j - D + n := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {X : Set V} {w : List V}

theorem to_arcs (hw : Represents w G) (hX : G.IsClique X) (hY : G.IsClique Xᶜ) : HasArcModel G X (Nat.card ↥Xᶜ) := by
  classical
  obtain ⟨e, U, E, h0, hstep, hadj⟩ := lifts hw hX hY
  generalize Nat.card ↥Xᶜ = n at *
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨e, fun _ => 0, fun _ => 0, by simp, by simp, fun x y => (e y).elim0⟩
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℕ, 0 ≤ c ∧ (∀ x, (c : ℤ) ≤ U x) ∧ ∀ x, U x ≤ c + n := by
    rcases isEmpty_or_nonempty X with hE | hE
    · exact ⟨0, le_rfl, fun x => hE.elim x, fun x => hE.elim x⟩
    · obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image Finset.univ U Finset.univ_nonempty
      refine ⟨(U x0).toNat, Nat.zero_le _, fun x => ?_, fun x => ?_⟩
      · have := hx0 x (Finset.mem_univ _); have := (h0 x0).1; omega
      · have := hx0 x (Finset.mem_univ _); have := (h0 x0).1; have := hstep x0 x; omega
  haveI : NeZero n := ⟨hn.ne'⟩
  let r : Fin n ≃ Fin n := Equiv.subRight (Fin.ofNat n c)
  have hr : ∀ j : Fin n, ∃ m : ℤ, ((r j : ℕ) : ℤ) = j - c + m * n := by
    intro j
    have h1 : (r j : ℕ) = (n - c % n + j) % n := by simp [r, Fin.sub_def, Fin.ofNat]
    have h2 := Nat.div_add_mod (n - c % n + j) n
    have h3 := Nat.div_add_mod c n
    have h4 := Nat.mod_lt c hn
    refine ⟨1 + (c / n : ℕ) - ((n - c % n + j) / n : ℕ), ?_⟩
    rw [h1]
    generalize (n - c % n + j) / n = q at *
    generalize (n - c % n + j) % n = s at *
    generalize hq : c / n = q' at *
    generalize c % n = s' at *
    have h5 : (n : ℤ) * q + s = n - s' + j := by
      have : n * q + s + s' = n + j := by omega
      have : ((n * q + s + s' : ℕ) : ℤ) = ((n + j : ℕ) : ℤ) := by rw [this]
      push_cast at this; linarith
    have h6 : (n : ℤ) * q' + s' = c := by exact_mod_cast h3
    push_cast; linear_combination h5 - h6
  let F : X → ℤ := fun x => E x + 2 * n
  refine ⟨e.trans r, fun x => (U x - c).toNat, fun x => (min (max (F x) (U x)) (U x + n) - c).toNat, fun x => ?_, fun x x' => ?_,
    fun x y => ?_⟩
  · have := hc1 x; have := hc2 x
    dsimp only; omega
  · have := hc1 x; have := hc2 x; have := hc1 x'; have := hc2 x'; have := hstep x x'
    simp only [F]; omega
  · rw [hadj x y]
    have hj : ((e y : ℕ) : ℤ) < n := by exact_mod_cast (e y).2
    have hj' : ((r (e y) : ℕ) : ℤ) < n := by exact_mod_cast (r (e y)).2
    have hc1 := hc1 x; have hc2 := hc2 x
    have a1 := two_turns n hnz (U x) (F x) (e y : ℕ) (h0 x).1 (by have := (h0 x).2; simp only [F]; linarith) (by positivity) hj
    have e1 : (U x ≤ (e y : ℕ) + (n : ℤ) ∧ ((e y : ℕ) : ℤ) < E x + n) ↔ (U x ≤ (e y : ℕ) + (n : ℤ) ∧ ((e y : ℕ) : ℤ) + n < F x) := by
      simp only [F]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [e1, a1]
    have a2 := one_turn n hnz (U x - c) (min (max (F x) (U x)) (U x + n) - c) (r (e y) : ℕ) (by linarith) (by linarith)
      (by have := min_le_right (max (F x) (U x)) (U x + n); linarith) (by positivity) hj'
    have e2 : (((r (e y) : ℕ) : ℤ) - (U x - c)) % n = ((e y : ℕ) - U x) % n := by
      obtain ⟨m, hm⟩ := hr (e y)
      rw [hm, show ((e y : ℕ) : ℤ) - c + m * n - (U x - c) = (e y : ℕ) - U x + m * n by ring, Int.add_mul_emod_self_right]
    rw [e2] at a2
    have b1 := Int.emod_nonneg ((e y : ℕ) - U x) hnz.ne'
    have b2 := Int.emod_lt_of_pos ((e y : ℕ) - U x) hnz
    generalize ((e y : ℕ) - U x) % (n : ℤ) = z at *
    simp only [Equiv.trans_apply]
    constructor
    · intro h
      have := a2.mpr (by omega)
      omega
    · intro h
      have := a2.mp (by omega)
      omega
end arcs


section backward
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The six keys of two letters interleave, those of `x` first. -/
def Inter {L : Type} [LinearOrder L] (k : V × Fin 3 → L) (x y : V) : Prop :=
  k (x, 0) < k (y, 0) ∧ k (y, 0) < k (x, 1) ∧ k (x, 1) < k (y, 1) ∧ k (y, 1) < k (x, 2) ∧ k (x, 2) < k (y, 2)

lemma count_fst (T : List (V × Fin 3)) (hT : T.Nodup) (v : V) :
    (T.map Prod.fst).count v = (if (v, 0) ∈ T then 1 else 0) + (if (v, 1) ∈ T then 1 else 0) + (if (v, 2) ∈ T then 1 else 0) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    obtain ⟨u, i⟩ := a
    rw [List.nodup_cons] at hT
    rw [List.map_cons, List.count_cons, ih hT.2]
    by_cases h : u = v
    · subst h
      have := hT.1
      fin_cases i <;> simp_all <;> omega
    · simp [h, Ne.symm h]

lemma ladder {a0 b0 a1 b1 a2 b2 : Prop} [Decidable a0] [Decidable b0] [Decidable a1] [Decidable b1] [Decidable a2] [Decidable b2]
    (h1 : b0 → a0) (h2 : a1 → b0) (h3 : b1 → a1) (h4 : a2 → b1) (h5 : b2 → a2) :
    ((if b0 then 1 else 0) + (if b1 then 1 else 0) + if b2 then 1 else 0) ≤
        ((if a0 then 1 else 0) + (if a1 then 1 else 0) + if a2 then 1 else 0) ∧
      ((if a0 then 1 else 0) + (if a1 then 1 else 0) + if a2 then 1 else 0) ≤
        ((if b0 then 1 else 0) + (if b1 then 1 else 0) + if b2 then 1 else 0) + 1 := by
  by_cases c0 : a0 <;> by_cases d0 : b0 <;> by_cases c1 : a1 <;> by_cases d1 : b1 <;> by_cases c2 : a2 <;> by_cases d2 : b2 <;>
    simp_all

lemma word_of_keys {L : Type} [LinearOrder L] (k : V × Fin 3 → L) (hk : Function.Injective k)
    (hm : ∀ v, k (v, 0) < k (v, 1) ∧ k (v, 1) < k (v, 2)) :
    ∃ w : List V, (∀ v, w.count v = 3) ∧ ∀ x y, x ≠ y → (Alternate w x y ↔ Inter k x y ∨ Inter k y x) := by
  classical
  obtain ⟨S, hS, hmem⟩ : ∃ S : List (V × Fin 3), S.Pairwise (fun a b => k a < k b) ∧ ∀ a, a ∈ S := by
    letI : LinearOrder (V × Fin 3) := LinearOrder.lift' k hk
    refine ⟨Finset.univ.sort (· ≤ ·), ?_, fun a => by simp⟩
    exact (Finset.sortedLT_sort (Finset.univ : Finset (V × Fin 3))).pairwise
  have hnd : S.Nodup := hS.imp fun h e => (h.ne (congrArg k e))
  have hc : ∀ p v, ((S.map Prod.fst).take p).count v = (if (v, 0) ∈ S.take p then 1 else 0) +
      (if (v, 1) ∈ S.take p then 1 else 0) + (if (v, 2) ∈ S.take p then 1 else 0) := fun p v => by
    rw [← List.map_take]; exact count_fst _ (hnd.sublist (List.take_sublist _ _)) v
  -- prefixes are closed downwards
  have hlow : ∀ p a b, a ∈ S.take p → k b ≤ k a → b ∈ S.take p := fun p a b ha hb => by
    have h1 := hmem b
    rw [← List.take_append_drop p S, List.mem_append] at h1
    rcases h1 with h1 | h1
    · exact h1
    · rw [← List.take_append_drop p S, List.pairwise_append] at hS
      exact absurd (hS.2.2 a ha b h1) (not_lt.mpr hb)
  -- every key bounds a prefix
  have hcut : ∀ a, ∃ p, ∀ b, b ∈ S.take p ↔ k b ≤ k a := fun a => by
    obtain ⟨S1, S2, e⟩ := List.append_of_mem (hmem a)
    refine ⟨S1.length + 1, fun b => ⟨fun hb => ?_, fun hb => hlow _ a b ?_ hb⟩⟩
    · rw [e, List.pairwise_append] at hS
      rw [e, List.take_append, List.take_of_length_le (by omega)] at hb
      simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact (hS.2.2 b hb a (by simp)).le
      · exact le_rfl
    · rw [e, List.take_append]; simp
  have hlead : ∀ x y, x ≠ y → (Lead x y (S.map Prod.fst) ↔ Inter k x y) := by
    intro x y hxy
    have hne : ∀ i j, k (x, i) ≠ k (y, j) := fun i j e => hxy (congrArg Prod.fst (hk e))
    obtain ⟨x1, x2⟩ := hm x
    obtain ⟨y1, y2⟩ := hm y
    constructor
    · intro H
      choose p hp using hcut
      have H' := fun a => H (p a)
      simp only [hc, hp] at H'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have := (H' (y, 0)).1
        refine lt_of_le_of_ne ?_ (hne _ _)
        by_contra! h
        rw [if_pos le_rfl, if_neg (not_le.mpr h), if_neg (not_le.mpr (h.trans x1)), if_neg (not_le.mpr (h.trans (x1.trans x2)))] at this
        omega
      · have := (H' (x, 1)).2
        refine lt_of_le_of_ne ?_ (hne _ _).symm
        by_contra! h
        rw [if_pos le_rfl, if_pos x1.le, if_neg (not_le.mpr h), if_neg (not_le.mpr (h.trans y1)), if_neg (not_le.mpr (h.trans (y1.trans y2)))] at this
        omega
      · have := (H' (y, 1)).1
        refine lt_of_le_of_ne ?_ (hne _ _)
        by_contra! h
        rw [if_pos y1.le, if_pos le_rfl, if_neg (not_le.mpr h), if_neg (not_le.mpr (h.trans x2))] at this
        split_ifs at this <;> omega
      · have := (H' (x, 2)).2
        refine lt_of_le_of_ne ?_ (hne _ _).symm
        by_contra! h
        rw [if_pos le_rfl, if_pos x2.le, if_pos (x1.trans x2).le, if_neg (not_le.mpr h), if_neg (not_le.mpr (h.trans y2))] at this
        split_ifs at this <;> omega
      · have := (H' (y, 2)).1
        refine lt_of_le_of_ne ?_ (hne _ _)
        by_contra! h
        rw [if_pos (y1.trans y2).le, if_pos y2.le, if_pos le_rfl, if_neg (not_le.mpr h)] at this
        split_ifs at this <;> omega
    · rintro ⟨h1, h2, h3, h4, h5⟩ p
      rw [hc, hc]
      exact ladder (fun h => hlow p _ _ h h1.le) (fun h => hlow p _ _ h h2.le) (fun h => hlow p _ _ h h3.le)
        (fun h => hlow p _ _ h h4.le) (fun h => hlow p _ _ h h5.le)
  refine ⟨S.map Prod.fst, fun v => ?_, fun x y h => ?_⟩
  · rw [count_fst S hnd]; simp [hmem]
  · rw [alt_iff _ x y h, hlead x y h, hlead y x h.symm]

variable {G : SimpleGraph V} {X : Set V}

theorem from_arcs (hX : G.IsClique X) (hY : G.IsClique Xᶜ) {n : ℕ} (h : HasArcModel G X n) :
    ∃ w : List V, Represents w G ∧ ∀ v, w.count v = 3 := by
  classical
  obtain ⟨e, D, F, hb, hs, ha⟩ := h
  let ν : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hν : ∀ u v, ν u = ν v → u = v := fun u v h => (Fintype.equivFin V).injective (Fin.ext h)
  let g : V × Fin 3 → ℕ := fun a => if h : a.1 ∈ X then ![D ⟨a.1, h⟩, max (F ⟨a.1, h⟩) n, F ⟨a.1, h⟩ + n] a.2
    else e ⟨a.1, h⟩ + a.2 * n
  let cl : V × Fin 3 → ℕ := fun a => if a.1 ∈ X then a.2 else 3
  let d : V → ℕ := fun v => if h : v ∈ X then D ⟨v, h⟩ else 0
  let f : V → ℕ := fun v => if h : v ∈ X then F ⟨v, h⟩ else 0
  let k : V × Fin 3 → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := fun a =>
    toLex (g a, toLex (cl a, toLex (d a.1, toLex (f a.1, ν a.1))))
  have hlt : ∀ a b, k a < k b ↔ g a < g b ∨ g a = g b ∧ (cl a < cl b ∨ cl a = cl b ∧ (d a.1 < d b.1 ∨ d a.1 = d b.1 ∧
      (f a.1 < f b.1 ∨ f a.1 = f b.1 ∧ ν a.1 < ν b.1))) := fun a b => by
    simp only [k, Prod.Lex.toLex_lt_toLex]
  have kx : ∀ (x : V) (h : x ∈ X), g (x, 0) = D ⟨x, h⟩ ∧ g (x, 1) = max (F ⟨x, h⟩) n ∧ g (x, 2) = F ⟨x, h⟩ + n ∧
      cl (x, 0) = 0 ∧ cl (x, 1) = 1 ∧ cl (x, 2) = 2 ∧ d x = D ⟨x, h⟩ ∧ f x = F ⟨x, h⟩ := fun x h => by
    simp [g, cl, d, f, h]
  have ky : ∀ (y : V) (h : y ∉ X), g (y, 0) = e ⟨y, h⟩ ∧ g (y, 1) = e ⟨y, h⟩ + n ∧ g (y, 2) = e ⟨y, h⟩ + 2 * n ∧
      cl (y, 0) = 3 ∧ cl (y, 1) = 3 ∧ cl (y, 2) = 3 ∧ d y = 0 ∧ f y = 0 := fun y h => by
    simp [g, cl, d, f, h]
  have hm : ∀ v, k (v, 0) < k (v, 1) ∧ k (v, 1) < k (v, 2) := fun v => by
    simp only [hlt]
    by_cases h : v ∈ X
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := kx v h
      have := hb ⟨v, h⟩
      rw [a1, a2, a3, a4, a5, a6]; omega
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ky v h
      have := (e ⟨v, h⟩).2
      rw [a1, a2, a3, a4, a5, a6]; omega
  have hk : Function.Injective k := by
    intro a b h
    have h1 : ν a.1 = ν b.1 := by
      have := congrArg (fun z => (ofLex (ofLex (ofLex (ofLex z).2).2).2).2) h
      simpa [k] using this
    obtain ⟨u, i⟩ := a
    obtain ⟨v, j⟩ := b
    obtain rfl : u = v := hν _ _ h1
    have hu : ∀ i j : Fin 3, i < j → k (u, i) < k (u, j) := by
      have h12 := (hm u).1.trans (hm u).2
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact (hm u).1
        | exact (hm u).2
        | exact h12
        | exact absurd hij (by decide)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h (hu i j hij).ne
    · rfl
    · exact absurd h.symm (hu j i hij).ne
  obtain ⟨w, hw3, hw⟩ := word_of_keys k hk hm
  have mixed : ∀ (x : V) (hx : x ∈ X) (y : V) (hy : y ∉ X), (G.Adj x y ↔ Inter k x y ∨ Inter k y x) := fun x hx y hy => by
    have h0 := ha ⟨x, hx⟩ ⟨y, hy⟩
    simp only at h0
    rw [h0]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := kx x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ky y hy
    have h1 := hb ⟨x, hx⟩
    have h2 := (e ⟨y, hy⟩).2
    simp only [Inter, hlt, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    omega
  refine ⟨w, ⟨fun v => List.count_pos_iff.mp (by rw [hw3 v]; norm_num), fun x y hxy => ?_⟩, hw3⟩
  rw [hw x y hxy]
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · refine iff_of_true (hX hx hy hxy) ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := kx x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := kx y hy
    have h1 := hb ⟨x, hx⟩
    have h2 := hb ⟨y, hy⟩
    have h3 := hs ⟨x, hx⟩ ⟨y, hy⟩
    have h4 : ν x ≠ ν y := fun h => hxy (hν _ _ h)
    simp only [Inter, hlt, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, true_and]
    omega
  · exact mixed x hx y hy
  · rw [G.adj_comm, or_comm]; exact mixed y hy x hx
  · refine iff_of_true (hY hx hy hxy) ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ky x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ky y hy
    have h1 := (e ⟨x, hx⟩).2
    have h2 := (e ⟨y, hy⟩).2
    have h4 : (e ⟨x, hx⟩ : ℕ) ≠ e ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val (e.injective (Fin.ext h)))
    simp only [Inter, hlt, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, true_and]
    omega

theorem final (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Set V) (hX : G.IsClique X) (hY : G.IsClique Xᶜ) :
    (IsWordRepresentable G ↔ HasArcModel G X (Nat.card ↥Xᶜ)) ∧
      (IsWordRepresentable G → ∃ w : List V, Represents w G ∧ ∀ v, w.count v = 3) := by
  have h1 : IsWordRepresentable G → HasArcModel G X (Nat.card ↥Xᶜ) := fun ⟨_, hw⟩ => to_arcs hw hX hY
  exact ⟨⟨h1, fun h => let ⟨w, hw, _⟩ := from_arcs hX hY h; ⟨w, hw⟩⟩, fun h => from_arcs hX hY (h1 h)⟩
end backward


section example7

/-- Triangle `0, 1, 2`, complete graph `3, 4, 5, 6`, and the edges `03, 04, 14, 15, 25, 23`. -/
def G7 : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ ((i.val < 3 ↔ j.val < 3) ∨ (i.val, j.val) ∈ [(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3)] ∨
    (j.val, i.val) ∈ [(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (2, 3)])
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel G7.Adj := fun i j => by unfold G7; infer_instance

lemma seven : ∃ G : SimpleGraph (Fin 7), G.IsClique {0, 1, 2} ∧ G.IsClique {0, 1, 2}ᶜ ∧ ¬ IsWordRepresentable G := by
  have h1 : G7.IsClique {0, 1, 2} := by
    intro i hi j hj h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    revert i j; decide
  have h2 : G7.IsClique {0, 1, 2}ᶜ := by
    intro i hi j hj h
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    revert i j; decide
  refine ⟨G7, h1, h2, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨p, D, F, hb, -, ha⟩ := to_arcs hw h1 h2
  have hn : Nat.card ↥({0, 1, 2}ᶜ : Set (Fin 7)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]; simp
  generalize Nat.card ↥({0, 1, 2}ᶜ : Set (Fin 7)) = n at *
  subst hn
  let x : Fin 3 → ↥({0, 1, 2} : Set (Fin 7)) := ![⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]
  let y : Fin 4 → ↥({0, 1, 2}ᶜ : Set (Fin 7)) := ![⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨6, by simp⟩]
  have hy : ∀ i j, i ≠ j → (p (y i) : ℕ) ≠ p (y j) := by
    intro i j hij h
    have h3 : (y i : Fin 7) = y j := congrArg Subtype.val (p.injective (Fin.ext h))
    clear h; revert h3 hij; revert i j; decide
  have d01 := hy 0 1 (by decide)
  have d02 := hy 0 2 (by decide)
  have d03 := hy 0 3 (by decide)
  have d12 := hy 1 2 (by decide)
  have d13 := hy 1 3 (by decide)
  have d23 := hy 2 3 (by decide)
  have b0 := (p (y 0)).2
  have b1 := (p (y 1)).2
  have b2 := (p (y 2)).2
  have b3 := (p (y 3)).2
  have a00 := (ha (x 0) (y 0)).mp (by decide)
  have a01 := (ha (x 0) (y 1)).mp (by decide)
  have a02 := (not_congr (ha (x 0) (y 2))).mp (by decide)
  have a03 := (not_congr (ha (x 0) (y 3))).mp (by decide)
  have a10 := (not_congr (ha (x 1) (y 0))).mp (by decide)
  have a11 := (ha (x 1) (y 1)).mp (by decide)
  have a12 := (ha (x 1) (y 2)).mp (by decide)
  have a13 := (not_congr (ha (x 1) (y 3))).mp (by decide)
  have a20 := (ha (x 2) (y 0)).mp (by decide)
  have a21 := (not_congr (ha (x 2) (y 1))).mp (by decide)
  have a22 := (ha (x 2) (y 2)).mp (by decide)
  have a23 := (not_congr (ha (x 2) (y 3))).mp (by decide)
  have c0 := hb (x 0)
  have c1 := hb (x 1)
  have c2 := hb (x 2)
  generalize (p (y 0) : ℕ) = q0 at *
  generalize (p (y 1) : ℕ) = q1 at *
  generalize (p (y 2) : ℕ) = q2 at *
  generalize (p (y 3) : ℕ) = q3 at *
  clear hy ha hb
  interval_cases q0 <;> interval_cases q1 <;> first | omega | (interval_cases q2 <;> first | omega | (interval_cases q3 <;> omega))

theorem all_parts :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Set V), G.IsClique X → G.IsClique Xᶜ →
      (IsWordRepresentable G ↔ HasArcModel G X (Nat.card ↥Xᶜ)) ∧
      (IsWordRepresentable G → ∃ w : List V, Represents w G ∧ ∀ v, w.count v = 3)) ∧
    (∃ G : SimpleGraph (Fin 7), G.IsClique {0, 1, 2} ∧ G.IsClique {0, 1, 2}ᶜ ∧ ¬ IsWordRepresentable G) :=
  ⟨fun V _ _ G X hX hY => final V G X hX hY, seven⟩
end example7

end OMA.CB


theorem OMA.solution : type_of% @OMA.S_arxiv_2501_10112_c2.main :=
  OMA.CB.all_parts
