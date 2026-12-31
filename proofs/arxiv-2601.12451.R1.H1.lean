import OMAReductions.R_arxiv_2601_12451_R1
-- Credit: @Qwert-ly
-- Even sets in finite projective spaces, after Sam Adriaensen, arXiv:2601.12451.

open Module Submodule Finset
open scoped Classical
open OMA.S_arxiv_2601_12451

noncomputable section
namespace Hyperoval

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

section

/-
Dimensions here are vector dimensions. The finite set S consists of rank-one submodules.
We write wt S X for the number of its points in X. Most of the argument uses only the
absence of tangents, a consequence of line orthogonality over the binary alphabet.

First find a plane with q + 2 points. The pencil through it reduces the geometric
classification to vector dimension four. The missing points on the q-secants of the
resulting sections act by translations on the homogeneous support. A complement to the
plane inside the common space of periods gives the required vertex.

The coordinate construction and conversion to words come at the end of the proof.
-/

/- Linear algebra over the finite ground field. -/

abbrev q (F : Type) [Fintype F] := Fintype.card F
abbrev dim (A : Submodule K V) := finrank K A
abbrev ray (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x : V) :=
  K ∙ x

lemma q_gt (K : Type) [Field K] [Fintype K] : 1 < q K := Fintype.one_lt_card

lemma space_card (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Finite V] : Nat.card V = q K ^ finrank K V := by
  obtain ⟨s, -, hs, hi⟩ := exists_linearIndependent K (Set.univ : Set V)
  let b : Basis s K V := Basis.mk hi (by rw [Subtype.range_coe, hs, span_univ])
  let fts := Fintype.ofFinite s
  rw [finrank_eq_card_basis b, Nat.card_congr (b.repr.toEquiv.trans Finsupp.equivFunOnFinite),
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

lemma binary_one {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  apply ZMod.val_injective
  rw [ZMod.val_one]
  have := a.val_lt
  have := (ZMod.val_ne_zero a).mpr ha
  omega

lemma order_pow [CharP K 2] : ∃ t : ℕ, q K = 2 ^ t := by
  let f2 : Field (ZMod 2) :=
    { mul_inv_cancel := fun a ha => by rw [binary_one ha, ZMod.inv_one, one_mul]
      inv_zero := ZMod.inv_zero 2
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  let m2 : Module (ZMod 2) K := Module.compHom K (ZMod.castHom (dvd_refl 2) K)
  refine ⟨finrank (ZMod 2) K, ?_⟩
  have h := space_card (ZMod 2) K
  simpa only [q, Nat.card_eq_fintype_card, ZMod.card] using h

lemma q_even [CharP K 2] : 2 ∣ q K := by
  obtain ⟨t, ht⟩ := order_pow (K := K)
  have := q_gt K
  cases t with
  | zero => simp only [pow_zero] at ht; omega
  | succ t => rw [ht, pow_succ]; exact dvd_mul_left _ _

lemma div_gap [CharP K 2] {a b : ℕ} (ha : a ∣ q K) (hb : b ∣ q K) (hab : a < b) :
    2 * a ≤ b := by
  obtain ⟨t, ht⟩ := order_pow (K := K)
  rw [ht] at ha hb
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hij : i < j := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).lt_iff_lt.mp hab
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hij

variable {A B P Q L M W : Submodule K V} {x : V}

lemma dc (A : Submodule K V) : Nat.card A = q K ^ dim A := space_card K A

lemma dstrict (h : A < B) : dim A < dim B := by
  have hlt : Nat.card A < Nat.card B := by
    let ftA := Fintype.ofFinite A
    let ftB := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective (Submodule.inclusion h.le)
      (Submodule.inclusion_injective _)
    intro hh
    apply h.not_ge
    intro y hy
    obtain ⟨z, hz⟩ := hh ⟨y, hy⟩
    have hzy : (z : V) = y := congrArg Subtype.val hz
    exact hzy ▸ z.property
  rw [dc, dc] at hlt
  exact (pow_right_strictMono₀ (q_gt K)).lt_iff_lt.mp hlt

omit [Fintype K] in
lemma dm (h : A ≤ B) : dim A ≤ dim B := Submodule.finrank_mono h

lemma deq (h : A ≤ B) (he : dim B ≤ dim A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (dstrict hlt).not_ge he

lemma djoin (A B : Submodule K V) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  have h₁ := Submodule.card_eq_card_quotient_mul_card ((A ⊓ B).comap A.subtype)
  have h₂ := Submodule.card_eq_card_quotient_mul_card (B.comap (A ⊔ B).subtype)
  rw [Nat.card_congr (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : A ⊓ B ≤ A)).toEquiv, comap_inf,
    Nat.card_congr (LinearMap.quotientInfEquivSupQuotient A B).toEquiv] at h₁
  rw [Nat.card_congr (Submodule.comapSubtypeEquivOfLe
    (le_sup_right : B ≤ A ⊔ B)).toEquiv] at h₂
  apply (pow_right_strictMono₀ (q_gt K)).injective
  change q K ^ (_ + _) = q K ^ (_ + _)
  rw [pow_add, pow_add, ← dc, ← dc, ← dc, ← dc, h₂, h₁]
  ac_rfl

omit [Fintype K] [Finite V] in
lemma dbot : dim (⊥ : Submodule K V) = 0 := finrank_bot K V

omit [Fintype K] in
lemma dz : dim A = 0 ↔ A = ⊥ := Submodule.finrank_eq_zero

lemma dray (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] [Finite V]
    {x : V} (hx : x ≠ 0) : dim (ray K x) = 1 := by
  have hn : dim (ray K x) ≠ 0 := by
    intro h
    have hm : x ∈ ray K x := mem_span_singleton_self _
    rw [dz.mp h, mem_bot] at hm
    exact hx hm
  have hl := finrank_span_finset_le_card (R := K) ({x} : Finset V)
  simp only [coe_singleton, card_singleton] at hl
  exact le_antisymm hl (Nat.one_le_iff_ne_zero.mpr hn)

omit [Fintype K] [Finite V] in
lemma ray_le : ray K x ≤ A ↔ x ∈ A := span_singleton_le_iff_mem _ _

lemma point_eq (hP : dim P = 1) (hx : x ∈ P) (hn : x ≠ 0) : ray K x = P :=
  deq (ray_le.mpr hx) (by rw [dray K hn, hP])

omit [Fintype K] [Finite V] in
lemma point_vec (hP : dim P = 1) : ∃ x ∈ P, x ≠ (0 : V) :=
  P.ne_bot_iff.mp (fun e => by rw [e, dbot] at hP; contradiction)

lemma point_disj (hP : dim P = 1) (hna : ¬P ≤ A) : A ⊓ P = ⊥ := by
  apply dz.mp
  have hlt : A ⊓ P < P := lt_of_le_of_ne inf_le_right fun he =>
    hna (he ▸ (inf_le_left : A ⊓ P ≤ A))
  have := dstrict hlt
  omega

lemma dstep (hP : dim P = 1) (hna : ¬P ≤ A) : dim (A ⊔ P) = dim A + 1 := by
  have h := djoin A P
  rw [point_disj hP hna, dbot, hP, Nat.add_zero] at h
  exact h

lemma point_le_eq (hP : dim P = 1) (hQ : dim Q = 1) (h : P ≤ Q) : P = Q :=
  deq h (by omega)

lemma dline (hP : dim P = 1) (hQ : dim Q = 1) (hne : P ≠ Q) : dim (P ⊔ Q) = 2 := by
  rw [dstep hQ (fun h => hne (point_le_eq hQ hP h).symm), hP]

lemma line_eq (hP : dim P = 1) (hQ : dim Q = 1) (hne : P ≠ Q)
    (hL : dim L = 2) (hp : P ≤ L) (hq : Q ≤ L) : P ⊔ Q = L :=
  deq (sup_le hp hq) (by rw [dline hP hQ hne, hL])

omit [Fintype K] in
lemma outside (h : ¬A ≤ B) : ∃ P : Submodule K V, dim P = 1 ∧ P ≤ A ∧ ¬P ≤ B := by
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ A, x ∉ B := by
    by_contra! hh
    exact h (fun x hxa => hh x hxa)
  exact ⟨ray K x, dray K (by rintro rfl; exact hxb B.zero_mem), ray_le.mpr hx,
    fun he => hxb (ray_le.mp he)⟩

lemma finite_spaces (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Submodule K V) :=
  Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective

def spaces (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finset (Submodule K V) :=
  letI := finite_spaces K V
  letI := Fintype.ofFinite (Submodule K V)
  univ

omit [Fintype K] in
@[simp] lemma mem_spaces (A : Submodule K V) : A ∈ spaces K V := by
  let fs := finite_spaces K V
  let ft := Fintype.ofFinite (Submodule K V)
  exact mem_univ _

end

section

/- Counting one-step extensions of a subspace. -/

variable {A B P Q X Y W : Submodule K V} {S : Finset (Submodule K V)}

def flats (A B : Submodule K V) (r : ℕ) : Finset (Submodule K V) :=
  (spaces K V).filter fun X => A ≤ X ∧ X ≤ B ∧ dim X = r

abbrev pencil (A B : Submodule K V) := flats A B (dim A + 1)
abbrev pts (W : Submodule K V) := flats ⊥ W 1
abbrev lines (W : Submodule K V) := flats ⊥ W 2
abbrev planes (W : Submodule K V) := flats ⊥ W 3

omit [Fintype K] in
lemma flat {r : ℕ} : X ∈ flats A B r ↔ A ≤ X ∧ X ≤ B ∧ dim X = r := by
  simp only [flats, mem_filter, mem_spaces, true_and]

omit [Fintype K] in
lemma pt : P ∈ pts W ↔ P ≤ W ∧ dim P = 1 := by
  rw [flat, and_iff_right bot_le]

omit [Fintype K] in
lemma ln : X ∈ lines W ↔ X ≤ W ∧ dim X = 2 := by
  rw [flat, and_iff_right bot_le]

omit [Fintype K] in
lemma pl : X ∈ planes W ↔ X ≤ W ∧ dim X = 3 := by
  rw [flat, and_iff_right bot_le]

omit [Fintype K] in
lemma pen : X ∈ pencil A B ↔ A ≤ X ∧ X ≤ B ∧ dim X = dim A + 1 := flat

lemma pen_join (h : A ≤ B) (hP : dim P = 1) (hp : P ≤ B) (hn : ¬P ≤ A) :
    A ⊔ P ∈ pencil A B :=
  pen.mpr ⟨le_sup_left, sup_le h hp, dstep hP hn⟩

lemma pen_eq (hP : dim P = 1) (hn : ¬P ≤ A) (hx : X ∈ pencil A B) (hp : P ≤ X) :
    A ⊔ P = X :=
  deq (sup_le (pen.mp hx).1 hp) (by rw [(pen.mp hx).2.2, dstep hP hn])

lemma pen_filter (h : A ≤ B) (hP : dim P = 1) (hp : P ≤ B) (hn : ¬P ≤ A) :
    ((pencil A B).filter fun X => P ≤ X) = {A ⊔ P} := by
  ext X
  rw [mem_filter, mem_singleton]
  exact ⟨fun hx => (pen_eq hP hn hx.1 hx.2).symm, by
    rintro rfl
    exact ⟨pen_join h hP hp hn, le_sup_right⟩⟩

lemma pen_sum_aux (h : A ≤ B) (P : Submodule K V) (hP : ¬P ≤ A → dim P = 1) :
    (∑ X ∈ pencil A B, if P ≤ X then 1 else 0 : ℕ) + (if P ≤ A then 1 else 0) =
      (if P ≤ B then 1 else 0) + (pencil A B).card * (if P ≤ A then 1 else 0) := by
  by_cases ha : P ≤ A
  · have hb := ha.trans h
    rw [sum_const_nat (m := 1) (fun X hx => if_pos (ha.trans (pen.mp hx).1))]
    simp only [ha, hb, if_true, mul_one, add_comm]
  rw [← card_filter]
  by_cases hb : P ≤ B
  · rw [pen_filter h (hP ha) hb ha]
    simp [ha, hb]
  · have he : ((pencil A B).filter fun X => P ≤ X) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      have hX := mem_filter.mp hx
      exact hb (hX.2.trans (pen.mp hX.1).2.1)
    simp [he, ha, hb]

lemma pen_sum_raw {α : Type} (s : Finset α) (r : α → Submodule K V) (h : A ≤ B)
    (hr : ∀ x ∈ s, ¬r x ≤ A → dim (r x) = 1) :
    (∑ X ∈ pencil A B, (s.filter fun x => r x ≤ X).card) +
      (s.filter fun x => r x ≤ A).card =
    (s.filter fun x => r x ≤ B).card +
      (pencil A B).card * (s.filter fun x => r x ≤ A).card := by
  simp only [card_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x hx => pen_sum_aux h _ (hr x hx)

lemma pencil_pow (h : A ≤ B) :
    (pencil A B).card * q K ^ (dim A + 1) + q K ^ dim A =
      q K ^ dim B + (pencil A B).card * q K ^ dim A := by
  let ft := Fintype.ofFinite V
  have he (X : Submodule K V) :
      (univ.filter fun x : V => ray K x ≤ X).card = q K ^ dim X := by
    simp only [ray_le]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact dc X
  have hs := pen_sum_raw (A := A) univ (ray K) h (fun x _ hn =>
    dray K (by rintro rfl; exact hn (ray_le.mpr A.zero_mem)))
  simp only [he] at hs
  rw [sum_const_nat (m := q K ^ (dim A + 1))
    (fun X hx => by rw [(pen.mp hx).2.2])] at hs
  exact hs

lemma pencil_num (h : A ≤ B) {k : ℕ} (hd : dim B = dim A + k) :
    (pencil A B).card * (q K - 1) + 1 = q K ^ k := by
  have he := pencil_pow h
  rw [hd, pow_add, pow_add, pow_one] at he
  have hq := q_gt K
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q K ^ dim A by positivity)
  rw [mul_add, mul_one, ← mul_assoc, Nat.mul_sub, mul_one]
  have hh : q K ^ dim A * (pencil A B).card ≤
      q K ^ dim A * (pencil A B).card * q K := Nat.le_mul_of_pos_right _ (by omega)
  have hlin : q K ^ dim A * (pencil A B).card * q K + q K ^ dim A =
      q K ^ dim A * q K ^ k + q K ^ dim A * (pencil A B).card := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  omega

lemma pencil_two (h : A ≤ B) (hd : dim B = dim A + 2) :
    (pencil A B).card = q K + 1 := by
  have he := pencil_num h hd
  have hq := q_gt K
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q K - 1 by omega)
  rw [show (q K + 1) * (q K - 1) = q K ^ 2 - 1 by
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]; omega]
  omega

lemma pencil_three (h : A ≤ B) (hd : dim B = dim A + 3) :
    (pencil A B).card = q K ^ 2 + q K + 1 := by
  have he := pencil_num h hd
  have hq := q_gt K
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q K - 1 by omega)
  rw [show (q K ^ 2 + q K + 1) * (q K - 1) = q K ^ 3 - 1 by
    rw [Nat.mul_sub, mul_one, add_mul, add_mul, one_mul,
      ← pow_succ, ← sq, show (2 : ℕ) + 1 = 3 by decide]; omega]
  omega

lemma pts_num (W : Submodule K V) :
    (pts W).card * (q K - 1) + 1 = q K ^ dim W := by
  have h := pencil_num (bot_le : (⊥ : Submodule K V) ≤ W)
    (k := dim W) (by rw [dbot, zero_add])
  simpa only [pencil, dbot, zero_add] using h

lemma pts_line (h : dim X = 2) : (pts X).card = q K + 1 := by
  have he := pencil_two (bot_le : (⊥ : Submodule K V) ≤ X) (by rw [dbot, h])
  simpa only [pencil, dbot, zero_add] using he

/- Point sets and their sections. -/

def cut (S : Finset (Submodule K V)) (A : Submodule K V) := S.filter (· ≤ A)
abbrev wt (S : Finset (Submodule K V)) (A : Submodule K V) := (cut S A).card
def Points (S : Finset (Submodule K V)) : Prop := ∀ P ∈ S, dim P = 1

omit [Fintype K] [Finite V] in
lemma mem_cut : P ∈ cut S A ↔ P ∈ S ∧ P ≤ A := mem_filter

omit [Fintype K] [Finite V] in
lemma cut_mono (S : Finset (Submodule K V)) (h : A ≤ B) : cut S A ⊆ cut S B :=
  fun _ hp => mem_cut.mpr ⟨(mem_cut.mp hp).1, (mem_cut.mp hp).2.trans h⟩

omit [Fintype K] [Finite V] in
lemma wt_mono (S : Finset (Submodule K V)) (h : A ≤ B) : wt S A ≤ wt S B :=
  card_le_card (cut_mono S h)

omit [Fintype K] [Finite V] in
lemma wt_pos (hp : P ∈ S) (ha : P ≤ A) : 0 < wt S A :=
  card_pos.mpr ⟨P, mem_cut.mpr ⟨hp, ha⟩⟩

omit [Fintype K] [Finite V] in
lemma wt_get (h : 0 < wt S A) : ∃ P ∈ S, P ≤ A := by
  obtain ⟨P, hp⟩ := card_pos.mp h
  exact ⟨P, mem_cut.mp hp⟩

omit [Fintype K] [Finite V] in
lemma wt_sum (S : Finset (Submodule K V)) (A : Submodule K V) :
    wt S A = ∑ P ∈ S, if P ≤ A then 1 else 0 := card_filter _ _

lemma wt_point (hs : Points S) (hp : P ∈ S) : wt S P = 1 := by
  apply card_eq_one.mpr
  refine ⟨P, ?_⟩
  ext Q
  rw [mem_cut, mem_singleton]
  exact ⟨fun h => point_le_eq (hs Q h.1) (hs P hp) h.2, by rintro rfl; exact ⟨hp, le_rfl⟩⟩

lemma wt_pen (hs : Points S) (h : A ≤ B) :
    (∑ X ∈ pencil A B, wt S X) + wt S A = wt S B + (pencil A B).card * wt S A :=
  pen_sum_raw S id h (fun x hx _ => hs x hx)

omit [Fintype K] in
lemma cut_pts (hs : Points S) (A : Submodule K V) : cut S A ⊆ pts A :=
  fun P hp => pt.mpr ⟨(mem_cut.mp hp).2, hs P (mem_cut.mp hp).1⟩

lemma more_on_line (hL : dim X = 2) (hw : wt S X = q K) :
    ∃ Z : Submodule K V, dim Z = 1 ∧ Z ≤ X ∧ Z ∉ S := by
  by_contra! h
  have hsub : pts X ⊆ cut S X := fun Z hz =>
    mem_cut.mpr ⟨h Z (pt.mp hz).2 (pt.mp hz).1, (pt.mp hz).1⟩
  have hk : (pts X).card ≤ wt S X := card_le_card hsub
  rw [pts_line hL, hw] at hk
  omega

end

section

/- Reversing incidences. -/

variable {A B P Q X H U W : Submodule K V}
variable {S T : Finset (Submodule K V)}

lemma flip_sum {α β : Type} (s : Finset α) (t : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ y ∈ t, (s.filter fun x => p x y).card) =
      ∑ x ∈ s, (t.filter fun y => p x y).card := by
  simp only [card_filter]
  exact sum_comm

omit [Fintype K] [Finite V] in
lemma cut_cut (S : Finset (Submodule K V)) (h : A ≤ B) : cut (cut S B) A = cut S A := by
  ext P
  simp only [mem_cut]
  exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, t.2.trans h⟩, t.2⟩⟩

omit [Fintype K] [Finite V] in
lemma reverse_inc (S T : Finset (Submodule K V)) (hT : ∀ X ∈ T, X ≤ W) :
    (∑ X ∈ T, wt S X) = ∑ P ∈ cut S W, (T.filter fun X => P ≤ X).card := by
  rw [← flip_sum (cut S W) T (· ≤ ·)]
  exact sum_congr rfl fun X hx => congrArg card (cut_cut S (hT X hx)).symm

omit [Fintype K] [Finite V] in
lemma reverse_weight (S T : Finset (Submodule K V)) (hT : ∀ X ∈ T, X ≤ W)
    (f : Submodule K V → ℕ) :
    (∑ X ∈ T, wt S X * f X) =
      ∑ P ∈ cut S W, ∑ X ∈ T with P ≤ X, f X := by
  have h (X) (hx : X ∈ T) : wt S X =
      ∑ P ∈ cut S W, if P ≤ X then 1 else 0 := by
    rw [← wt_sum]
    exact (congrArg card (cut_cut S (hT X hx))).symm
  calc
    _ = ∑ X ∈ T, ∑ P ∈ cut S W, if P ≤ X then f X else 0 := by
        refine sum_congr rfl fun X hx => ?_
        rw [h X hx, sum_mul]
        exact sum_congr rfl fun P _ => by split <;> simp
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

omit [Fintype K] in
lemma flats_above (h : A ≤ P) (B : Submodule K V) (r : ℕ) :
    ((flats A B r).filter fun X => P ≤ X) = flats P B r := by
  ext X
  simp only [mem_filter, flat]
  exact ⟨fun x => ⟨x.2, x.1.2⟩, fun x => ⟨⟨h.trans x.1, x.2⟩, x.1⟩⟩

omit [Fintype K] in
lemma flats_below (h : X ≤ B) (A : Submodule K V) (r : ℕ) :
    ((flats A B r).filter fun P => P ≤ X) = flats A X r := by
  ext P
  simp only [mem_filter, flat]
  exact ⟨fun x => ⟨x.1.1, x.2, x.1.2.2⟩, fun x => ⟨⟨x.1, x.2.1.trans h, x.2.2⟩, x.2.1⟩⟩

omit [Fintype K] in
lemma flat_pen (A B : Submodule K V) {r : ℕ} (h : dim A + 1 = r) :
    flats A B r = pencil A B := by rw [← h]

lemma rank_two_num (h : A ≤ B) (hd : dim B = dim A + 3) :
    (flats A B (dim A + 2)).card = q K ^ 2 + q K + 1 := by
  have he := flip_sum (pencil A B) (flats A B (dim A + 2)) (· ≤ ·)
  have ha : ∀ X ∈ flats A B (dim A + 2),
      ((pencil A B).filter fun P => P ≤ X).card = q K + 1 := by
    intro X hx
    obtain ⟨h₁, h₂, h₃⟩ := flat.mp hx
    rw [pencil, flats_below h₂]
    exact pencil_two h₁ h₃
  have hb : ∀ P ∈ pencil A B,
      ((flats A B (dim A + 2)).filter fun X => P ≤ X).card = q K + 1 := by
    intro P hp
    obtain ⟨h₁, h₂, h₃⟩ := pen.mp hp
    rw [flats_above h₁, flat_pen P B (by omega : dim P + 1 = dim A + 2)]
    exact pencil_two h₂ (by omega)
  rw [sum_const_nat ha, sum_const_nat hb, pencil_three h hd] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) he

lemma lines_num (hh : dim H = 3) : (lines H).card = q K ^ 2 + q K + 1 := by
  have he := rank_two_num (bot_le : (⊥ : Submodule K V) ≤ H) (by rw [dbot, hh])
  simpa only [dbot, zero_add] using he

lemma lines_at (hh : dim H = 3) (hp : P ≤ H) (hd : dim P = 1) :
    ((lines H).filter fun L => P ≤ L).card = q K + 1 := by
  rw [lines, flats_above bot_le, flat_pen P H (by omega : dim P + 1 = 2)]
  exact pencil_two hp (by omega)

lemma planes_at (hu : dim U = 4) (hp : P ≤ U) (hd : dim P = 1) :
    ((planes U).filter fun H => P ≤ H).card = q K ^ 2 + q K + 1 := by
  rw [planes, flats_above bot_le]
  simpa only [hd] using rank_two_num hp (by omega)

lemma planes_pair (hu : dim U = 4) (hp : P ≤ U) (hd : dim P = 1)
    (hq : Q ≤ U) (he : dim Q = 1) (hn : P ≠ Q) :
    (((planes U).filter fun H => P ≤ H).filter fun H => Q ≤ H).card = q K + 1 := by
  have h : (((planes U).filter fun H => P ≤ H).filter fun H => Q ≤ H) =
      pencil (P ⊔ Q) U := by
    ext H
    simp only [mem_filter, pl, pen, sup_le_iff, dline hd he hn]
    tauto
  rw [h]
  exact pencil_two (sup_le hp hq) (by rw [hu, dline hd he hn])

lemma sum_lines (hs : Points S) (hh : dim H = 3) :
    (∑ L ∈ lines H, wt S L) = wt S H * (q K + 1) := by
  rw [reverse_inc S _ (W := H) (fun _ hx => (ln.mp hx).1)]
  exact sum_const_nat fun P hp => lines_at hh (mem_cut.mp hp).2 (hs P (mem_cut.mp hp).1)

lemma sum_planes (hs : Points S) (hu : dim U = 4) :
    (∑ H ∈ planes U, wt S H) = wt S U * (q K ^ 2 + q K + 1) := by
  rw [reverse_inc S _ (W := U) (fun _ hx => (pl.mp hx).1)]
  exact sum_const_nat fun P hp => planes_at hu (mem_cut.mp hp).2 (hs P (mem_cut.mp hp).1)

lemma sum_planes_at (hs : Points S) (hu : dim U = 4) (hp : P ∈ cut S U) :
    (∑ H ∈ planes U with P ≤ H, wt S H) = q K ^ 2 + (q K + 1) * wt S U := by
  have hP := hs P (mem_cut.mp hp).1
  have hpu := (mem_cut.mp hp).2
  rw [reverse_inc S _ (W := U) (fun _ hx => (pl.mp (mem_filter.mp hx).1).1)]
  calc
    _ = ∑ Q ∈ cut S U, ((if P = Q then q K ^ 2 else 0) + (q K + 1)) := by
      refine sum_congr rfl fun Q hq => ?_
      by_cases he : P = Q
      · subst Q
        rw [if_pos rfl, filter_filter]
        simp only [and_self, planes_at hu hpu hP, add_assoc]
      · rw [if_neg he, zero_add]
        exact planes_pair hu hpu hP (mem_cut.mp hq).2 (hs Q (mem_cut.mp hq).1) he
    _ = _ := by
      rw [sum_add_distrib, Finset.sum_ite_eq_of_mem _ _ (fun _ => q K ^ 2) hp, sum_const, smul_eq_mul]
      rw [mul_comm (cut S U).card]

lemma sum_planes_sq (hs : Points S) (hu : dim U = 4) :
    (∑ H ∈ planes U, wt S H * wt S H) =
      wt S U * (q K ^ 2 + (q K + 1) * wt S U) := by
  rw [reverse_weight S _ (W := U) (fun _ hx => (pl.mp hx).1) (wt S)]
  exact sum_const_nat fun _ hp => sum_planes_at hs hu hp

end

section

/- A nonzero binary line sum excludes tangent lines. -/

variable {A B P Q L M X H U W : Submodule K V}
variable {S : Finset (Submodule K V)}

def NoTangents (S : Finset (Submodule K V)) (W : Submodule K V) : Prop :=
  Points S ∧ ∀ L : Submodule K V, dim L = 2 → L ≤ W → 0 < wt S L → 2 ≤ wt S L

omit [Fintype K] [Finite V] in
lemma NoTangents.down (h : NoTangents S W) (ha : A ≤ W) : NoTangents S A :=
  ⟨h.1, fun L hd hl => h.2 L hd (hl.trans ha)⟩

omit [Fintype K] in
lemma pencil_point (hp : dim P = 1) :
    L ∈ pencil P W ↔ P ≤ L ∧ L ≤ W ∧ dim L = 2 := by rw [pen, hp]

omit [Fintype K] in
lemma pencil_line (hl : dim L = 2) :
    H ∈ pencil L W ↔ L ≤ H ∧ H ≤ W ∧ dim H = 3 := by rw [pen, hl]

omit [Fintype K] in
lemma NoTangents.at_point (h : NoTangents S W) (hp : P ∈ S) (hl : L ∈ pencil P W) :
    2 ≤ wt S L := by
  obtain ⟨h₁, h₂, h₃⟩ := (pencil_point (h.1 P hp)).mp hl
  exact h.2 L h₃ h₂ (wt_pos hp h₁)

lemma total_lower {α : Type} {s : Finset α} {f : α → ℕ} {a : ℕ}
    (h : ∀ x ∈ s, a ≤ f x) : s.card * a ≤ ∑ x ∈ s, f x := by
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

lemma total_upper {α : Type} {s : Finset α} {f : α → ℕ} {a : ℕ}
    (h : ∀ x ∈ s, f x ≤ a) : ∑ x ∈ s, f x ≤ s.card * a := by
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

lemma total_eq {α : Type} {s : Finset α} {f : α → ℕ} {a : ℕ}
    (h : ∀ x ∈ s, a ≤ f x) (h' : ∑ x ∈ s, f x ≤ s.card * a) :
    ∀ x ∈ s, f x = a := by
  intro x hx
  by_contra hn
  have ht := sum_lt_sum h ⟨x, hx, lt_of_le_of_ne (h x hx) (Ne.symm hn)⟩
  simpa only [sum_const, smul_eq_mul] using ht.not_ge (by simpa only [sum_const, smul_eq_mul] using h')

lemma pen_lower (hs : Points S) (h : A ≤ B) {a : ℕ}
    (hb : ∀ X ∈ pencil A B, wt S A + a ≤ wt S X) :
    wt S A + (pencil A B).card * a ≤ wt S B := by
  have he := wt_pen hs h
  have ht := total_lower hb
  rw [mul_add] at ht
  omega

lemma pen_rigid (hs : Points S) (h : A ≤ B) {a : ℕ}
    (hb : ∀ X ∈ pencil A B, wt S A + a ≤ wt S X)
    (hle : wt S B ≤ wt S A + (pencil A B).card * a) :
    ∀ X ∈ pencil A B, wt S X = wt S A + a := by
  apply total_eq hb
  have he := wt_pen hs h
  rw [mul_add]
  omega

def excess (S : Finset (Submodule K V)) (L : Submodule K V) : ℕ := wt S L - 2

lemma point_count (h : NoTangents S W) (hp : P ∈ S) (hw : P ≤ W) :
    (∑ L ∈ pencil P W, excess S L) + (pencil P W).card + 1 = wt S W := by
  have he := wt_pen h.1 hw
  rw [wt_point h.1 hp, mul_one] at he
  have hh : (∑ L ∈ pencil P W, wt S L) =
      (∑ L ∈ pencil P W, excess S L) + (pencil P W).card * 2 := by
    conv_rhs => rhs; rw [← sum_const_nat (s := pencil P W) (f := fun _ => 2) (m := 2)
      (fun _ _ => rfl)]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun L hL => (Nat.sub_add_cancel (h.at_point hp hL)).symm
  omega

lemma plane_count (h : NoTangents S H) (hh : dim H = 3) (hp : P ∈ S) (hw : P ≤ H) :
    (∑ L ∈ pencil P H, excess S L) + (q K + 2) = wt S H := by
  have he := point_count h hp hw
  rw [pencil_two hw (by rw [hh, h.1 P hp])] at he
  omega

lemma space_count (h : NoTangents S U) (hu : dim U = 4) (hp : P ∈ S) (hw : P ≤ U) :
    (∑ L ∈ pencil P U, excess S L) + (q K ^ 2 + q K + 2) = wt S U := by
  have he := point_count h hp hw
  rw [pencil_three hw (by rw [hu, h.1 P hp])] at he
  omega

lemma plane_min (h : NoTangents S H) (hh : dim H = 3) (hw : 0 < wt S H) :
    q K + 2 ≤ wt S H := by
  obtain ⟨P, hp, hpH⟩ := wt_get hw
  have := plane_count h hh hp hpH
  omega

lemma space_min (h : NoTangents S U) (hu : dim U = 4) (hw : 0 < wt S U) :
    q K ^ 2 + q K + 2 ≤ wt S U := by
  obtain ⟨P, hp, hpU⟩ := wt_get hw
  have := space_count h hu hp hpU
  omega

omit [Fintype K] in
lemma excess_le (S : Finset (Submodule K V)) (hl : L ∈ pencil P W) :
    wt S L ≤ (∑ M ∈ pencil P W, excess S M) + 2 := by
  have he := single_le_sum (f := excess S) (fun _ _ => Nat.zero_le _) hl
  have ht : excess S L = wt S L - 2 := rfl
  omega

lemma plane_line (h : NoTangents S H) (hh : dim H = 3)
    (hl : dim L = 2) (hL : L ≤ H) (hw : 0 < wt S L) :
    q K + wt S L ≤ wt S H := by
  obtain ⟨P, hp, hpL⟩ := wt_get hw
  have ha := plane_count h hh hp (hpL.trans hL)
  have hb := excess_le S ((pencil_point (h.1 P hp)).mpr ⟨hpL, hL, hl⟩)
  omega

lemma space_line (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U ≤ q K * (q K + 2)) (hl : dim L = 2) (hL : L ≤ U) :
    wt S L ≤ q K := by
  by_cases hw : 0 < wt S L
  · obtain ⟨P, hp, hpL⟩ := wt_get hw
    have ha := space_count h hu hp (hpL.trans hL)
    have hb := excess_le S ((pencil_point (h.1 P hp)).mpr ⟨hpL, hL, hl⟩)
    nlinarith only [ha, hb, hs]
  omega

lemma small_plane (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U ≤ q K * (q K + 2)) (hl : dim L = 2) (hL : L ≤ U)
    (hw : 0 < wt S L) :
    ∃ H ∈ pencil L U, wt S H = q K + wt S L := by
  by_contra! hn
  have he := pen_lower h.1 hL (a := q K + 1) (by
    intro H hm
    obtain ⟨h₁, h₂, h₃⟩ := (pencil_line hl).mp hm
    have := plane_line (h.down h₂) h₃ hl h₁ hw
    have := hn H hm
    omega)
  rw [pencil_two hL (by rw [hu, hl])] at he
  nlinarith only [he, hs, hw]

lemma space_tight (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U ≤ q K * (q K + 2)) (hl : dim L = 2) (hL : L ≤ U)
    (hw : wt S L = q K) :
    ∀ H ∈ pencil L U, wt S H = q K + q K := by
  have hq := q_gt K
  have he := pen_rigid h.1 hL (a := q K) (by
    intro H hm
    obtain ⟨h₁, h₂, h₃⟩ := (pencil_line hl).mp hm
    rw [add_comm]
    exact plane_line (h.down h₂) h₃ hl h₁ (by omega)) (by
      rw [pencil_two hL (by rw [hu, hl]), hw]
      nlinarith only [hs])
  rwa [hw] at he

lemma two_exist_arith {q k m : ℕ} (hq : 1 < q) (hm : m * (q - 1) + 1 = q ^ (k + 2)) :
    q ^ k * (q + 2) < 1 + m * 2 := by
  have hn := Nat.sub_add_cancel (show 1 ≤ q by omega)
  have hpos : 0 < q ^ k := by positivity
  have ht : q ^ k * (q + 2) * (q - 1) < (1 + m * 2) * (q - 1) := by
    rw [pow_add] at hm
    have h₃ : q ^ k * (q + 2) * (q - 1) + q ^ k * 2 ≤ q ^ k * (2 * q ^ 2) := by
      have h₄ : (q + 2) * (q - 1) + 2 ≤ 2 * q ^ 2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_left (q ^ k) h₄]
    nlinarith only [hm, h₃, hpos, hn, hq]
  exact Nat.lt_of_mul_lt_mul_right ht

lemma plane_exist_arith {q k m : ℕ} (hq : 1 < q) (hm : m * (q - 1) + 1 = q ^ (k + 1)) :
    q ^ k * (q + 2) < 2 + m * (q + 1) := by
  have hn := Nat.sub_add_cancel (show 1 ≤ q by omega)
  have hpos : 0 < q ^ k := by positivity
  rw [pow_succ] at hm
  have ht : q ^ k * (q + 2) * (q - 1) < (2 + m * (q + 1)) * (q - 1) := by
    have h₁ : (q + 2) * (q - 1) + 2 = q * (q + 1) := by nlinarith
    nlinarith only [congrArg (fun t => q ^ k * t) h₁, congrArg (fun t => (q + 1) * t) hm,
      hpos, hn, hq]
  exact Nat.lt_of_mul_lt_mul_right ht

lemma small_base (h : NoTangents S W) {k : ℕ} (hd : dim W = k + 3)
    (hs : wt S W ≤ q K ^ k * (q K + 2)) (hp : 0 < wt S W) :
    ∃ H : Submodule K V, H ≤ W ∧ dim H = 3 ∧ wt S H = q K + 2 := by
  obtain ⟨P, ha, hb⟩ := wt_get hp
  obtain ⟨L, hL, hl⟩ : ∃ L ∈ pencil P W, wt S L = 2 := by
    by_contra! hn
    have he := pen_lower h.1 hb (a := 2) (by
      intro L hm
      rw [wt_point h.1 ha]
      have := h.at_point ha hm
      have := hn L hm
      omega)
    rw [wt_point h.1 ha] at he
    exact (two_exist_arith (q_gt K) (pencil_num hb (k := k + 2)
      (by rw [hd, h.1 P ha]; omega))).not_ge (he.trans hs)
  obtain ⟨-, hw, h₂⟩ := (pencil_point (h.1 P ha)).mp hL
  by_contra! hn
  have he := pen_lower h.1 hw (a := q K + 1) (by
    intro H hm
    obtain ⟨h₁, h₂, h₃⟩ := (pencil_line h₂).mp hm
    have := plane_min (h.down h₂) h₃ (lt_of_lt_of_le (by omega : 0 < wt S L) (wt_mono S h₁))
    have := hn H h₂ h₃
    omega)
  rw [hl] at he
  exact (plane_exist_arith (q_gt K) (pencil_num hw (k := k + 1)
    (by rw [hd, h₂]; omega))).not_ge (he.trans hs)

end

section

/-
Suppose a plane H has q + m points, including m on one line. Count the other nonempty
planes by their intersections with H. Under the strict size inequality in block_pencil,
each empty line of H lies on at most q - 2 of them. The m-secant accounts for the
correction term in block_bound, giving at most q³ + mq + 1 nonempty planes in total.
-/

variable {P L M H Y U : Submodule K V} {S : Finset (Submodule K V)}

def blocks (S : Finset (Submodule K V)) (U : Submodule K V) :=
  (planes U).filter fun H => 0 < wt S H

omit [Fintype K] in
lemma block : H ∈ blocks S U ↔ H ≤ U ∧ dim H = 3 ∧ 0 < wt S H := by
  rw [blocks, mem_filter, pl, and_assoc]

lemma plane_inter (hu : dim U = 4) (hh : dim H = 3) (hy : dim Y = 3)
    (hhU : H ≤ U) (hyU : Y ≤ U) (hne : Y ≠ H) : dim (H ⊓ Y) = 2 := by
  have hj := djoin H Y
  have h₁ := dm (sup_le hhU hyU)
  have h₂ : H < H ⊔ Y := lt_of_le_of_ne le_sup_left fun he =>
    hne (deq (he.symm ▸ (le_sup_right : Y ≤ H ⊔ Y)) (by omega))
  have := dstrict h₂
  omega

lemma other_count (hu : dim U = 4) (hh : dim H = 3) (hhU : H ≤ U)
    (hH : H ∈ blocks S U) :
    (blocks S U).card ≤
      (∑ X ∈ lines H, (((blocks S U).erase H).filter fun Y => X ≤ Y).card) + 1 := by
  let T := (blocks S U).erase H
  have hmap : (T : Set (Submodule K V)).MapsTo (fun Y => H ⊓ Y) (lines H) := by
    intro Y hY
    obtain ⟨hne, hm⟩ := mem_erase.mp hY
    obtain ⟨hyU, hy, -⟩ := block.mp hm
    exact ln.mpr ⟨inf_le_left, plane_inter hu hh hy hhU hyU hne⟩
  calc
    (blocks S U).card = T.card + 1 := (card_erase_add_one hH).symm
    _ = (∑ X ∈ lines H, (T.filter fun Y => H ⊓ Y = X).card) + 1 := by
      rw [card_eq_sum_card_fiberwise hmap]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      apply sum_le_sum
      intro X _
      apply card_le_card
      intro Y hY
      obtain ⟨hyt, he⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨hyt, he ▸ (inf_le_right : H ⊓ Y ≤ Y)⟩

lemma block_pencil (h : NoTangents S U) (hu : dim U = 4)
    (hh : dim H = 3) (hhU : H ≤ U) (hbig : wt S U < wt S H + (q K - 1) * (q K + 2))
    (hm : M ∈ lines H) :
    let b := (((blocks S U).erase H).filter fun Y => M ≤ Y).card
    b ≤ q K ∧ (wt S M = 0 → b + 2 ≤ q K) := by
  obtain ⟨hmH, hd⟩ := ln.mp hm
  have hmU := hmH.trans hhU
  let T := ((blocks S U).erase H).filter fun Y => M ≤ Y
  have hH : H ∈ pencil M U := (pencil_line hd).mpr ⟨hmH, hhU, hh⟩
  have ht : T ⊆ (pencil M U).erase H := by
    intro Y hy
    obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
    obtain ⟨hne, hy₃⟩ := mem_erase.mp hy₁
    obtain ⟨hyU, hdy, -⟩ := block.mp hy₃
    exact mem_erase.mpr ⟨hne, (pencil_line hd).mpr ⟨hy₂, hyU, hdy⟩⟩
  constructor
  · have he := card_erase_add_one hH
    rw [pencil_two hmU (by rw [hu, hd])] at he
    have := card_le_card ht
    change T.card ≤ q K
    omega
  · intro he
    have hsum : T.card * (q K + 2) ≤ ∑ Y ∈ (pencil M U).erase H, wt S Y := by
      refine le_trans (b := ∑ Y ∈ T, wt S Y) (total_lower ?_) (sum_le_sum_of_subset ht)
      intro Y hy
      obtain ⟨hyU, hy₁, hy₂⟩ := block.mp (mem_erase.mp (mem_filter.mp hy).1).2
      exact plane_min (h.down hyU) hy₁ hy₂
    have hw := wt_pen h.1 hmU
    rw [he, mul_zero, add_zero, add_zero, ← add_sum_erase _ _ hH] at hw
    change T.card + 2 ≤ q K
    by_contra! hn
    have ht' := Nat.mul_le_mul_right (q K + 2) (show q K - 1 ≤ T.card by omega)
    omega

lemma block_bound (h : NoTangents S U) (hu : dim U = 4)
    (hh : dim H = 3) (hhU : H ≤ U) (hbig : wt S U < wt S H + (q K - 1) * (q K + 2))
    (hl : dim L = 2) (hlH : L ≤ H) (hlp : 2 ≤ wt S L) (hw : wt S H = q K + wt S L) :
    (blocks S U).card ≤ q K ^ 3 + wt S L * q K + 1 := by
  have hH : H ∈ blocks S U := block.mpr ⟨hhU, hh, by omega⟩
  have hL : L ∈ lines H := ln.mpr ⟨hlH, hl⟩
  let b := fun M : Submodule K V => (((blocks S U).erase H).filter fun Y => M ≤ Y).card
  have hb : ∀ M ∈ lines H, b M + (if M = L then wt S L - 2 else 0) + 2 ≤ q K + wt S M := by
    intro M hm
    have ha : b M ≤ q K ∧ (wt S M = 0 → b M + 2 ≤ q K) :=
      block_pencil h hu hh hhU hbig hm
    split
    · subst M; omega
    · by_cases hz : wt S M = 0
      · have := ha.2 hz
        omega
      have := h.2 M (ln.mp hm).2 ((ln.mp hm).1.trans hhU) (by omega)
      omega
  have he := sum_le_sum hb
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_lines h.1 hh, lines_num hh,
    Finset.sum_ite_eq' _ L (fun _ => wt S L - 2), if_pos hL, hw] at he
  have hc : (blocks S U).card ≤ (∑ M ∈ lines H, b M) + 1 := other_count hu hh hhU hH
  have hsub := Nat.sub_add_cancel hlp
  nlinarith only [he, hc, hsub]

omit [Fintype K] in
lemma blocks_sum (S : Finset (Submodule K V)) (U : Submodule K V)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ H ∈ blocks S U, f (wt S H)) = ∑ H ∈ planes U, f (wt S H) := by
  rw [blocks, sum_filter]
  refine sum_congr rfl fun H _ => ?_
  split
  · rfl
  · next he => rw [Nat.eq_zero_of_not_pos he, hf]

lemma blocks_first (h : Points S) (hu : dim U = 4) :
    (∑ H ∈ blocks S U, wt S H) = wt S U * (q K ^ 2 + q K + 1) := by
  exact (blocks_sum S U id rfl).trans (sum_planes h hu)

lemma blocks_second (h : Points S) (hu : dim U = 4) :
    (∑ H ∈ blocks S U, wt S H * wt S H) =
      wt S U * (q K ^ 2 + (q K + 1) * wt S U) := by
  exact (blocks_sum S U (fun n => n * n) rfl).trans (sum_planes_sq h hu)

end

section

/-
Sum (i - q - 2)(i - q - m) over nonempty planes with i points. The section gap
makes each product nonnegative. The first two moments express this sum in terms of
the number of nonempty planes and the total weight. Taking m = 2 first rules out a
weight below q(q + 2). For the smallest secant size m above two, the same estimate
forces 2q < m².
-/

def cost (q m i : ℕ) := (i - (q + 2)) * (i - (q + m))

lemma cost_id {q m i : ℕ} (hm : 2 ≤ m) (hi : i = q + 2 ∨ q + m ≤ i) :
    cost q m i + (2 * q + m + 2) * i = i * i + (q + 2) * (q + m) := by
  unfold cost
  rcases hi with rfl | hi
  · rw [Nat.sub_self, zero_mul]
    ring
  · have h₁ := Nat.sub_add_cancel hi
    have h₂ := Nat.sub_add_cancel (show q + 2 ≤ i by omega)
    nlinarith only [congrArg (fun t => t * (i - (q + m))) h₂,
      congrArg (fun t => i * t) h₁, congrArg (fun t => (q + 2) * t) h₁]

lemma variance_small {q w k d : ℕ} (hq : 1 < q) (hl : q ^ 2 + q + 2 ≤ w)
    (hw : w ≤ q * (q + 2)) (hk : k ≤ q ^ 3 + 2 * q + 1)
    (he : d + (2 * q + 2 + 2) * (w * (q ^ 2 + q + 1)) =
      w * (q ^ 2 + (q + 1) * w) + k * ((q + 2) * (q + 2))) : False := by
  have ht : w * w + (q ^ 2 + q + 2) * (q * (q + 2)) ≤
      (q ^ 2 + q + 2 + q * (q + 2)) * w := by nlinarith only [hl, hw]
  have hb : d + 2 * (q + 2) * (q ^ 2) ≤ 2 * (q + 2) * q := by
    linarith only [he, Nat.mul_le_mul_left (q + 1) ht, Nat.mul_le_mul_left (q + 2) hl,
      Nat.mul_le_mul_right ((q + 2) * (q + 2)) hk]
  have hq' : q < q ^ 2 := by nlinarith
  linarith only [Nat.zero_le d, hb, Nat.mul_lt_mul_of_pos_left hq'
    (by omega : 0 < 2 * (q + 2))]

lemma variance_bound {q m k d : ℕ} (hk : k ≤ q ^ 3 + m * q + 1)
    (he : d + (2 * q + m + 2) * (q * (q + 2) * (q ^ 2 + q + 1)) =
      q * (q + 2) * (q ^ 2 + (q + 1) * (q * (q + 2))) + k * ((q + 2) * (q + m))) :
    d + (q + 2) * (m * q + 2 * q ^ 2 + q) ≤ (q + 2) * (q * m ^ 2 + m) := by
  linarith only [he, Nat.mul_le_mul_right ((q + 2) * (q + m)) hk]

lemma large_square {q m d : ℕ} (hq : 1 < q)
    (hb : d + (q + 2) * (m * q + 2 * q ^ 2 + q) ≤ (q + 2) * (q * m ^ 2 + m)) :
    2 * q < m ^ 2 := by
  by_contra! hn
  have h : m * q + 2 * q ^ 2 + q ≤ q * m ^ 2 + m :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans hb) (by omega)
  nlinarith only [h, hq, Nat.mul_le_mul_left q hn, Nat.mul_le_mul_left m (le_of_lt hq)]

lemma heavy_contra {q m d : ℕ} (hm : 2 < m) (hq : 2 * m ≤ q)
    (hb : d + (q + 2) * (m * q + 2 * q ^ 2 + q) ≤ (q + 2) * (q * m ^ 2 + m))
    (hd : q * (q + 2) * (m - 2) ^ 2 ≤ d) : False := by
  have hs : q * (m - 2) ^ 2 + (m * q + 2 * q ^ 2 + q) ≤ q * m ^ 2 + m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q + 2 by omega)
    linarith only [hb, hd]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [ht, Nat.add_sub_cancel_left] at hs
  rw [ht] at hm hq
  nlinarith only [hs, hm, hq, Nat.mul_le_mul_left q hq]

lemma cost_heavy {q m i : ℕ} (hm : 2 < m) (hq : 2 * m ≤ q) (hi : q + 2 * m ≤ i + 2) :
    i * (m - 2) ^ 2 ≤ q * cost q m i := by
  have ha : m - 2 ≤ i - (q + m) := by omega
  have hb : i * (m - 2) ≤ q * (i - (q + 2)) := by
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (by omega : q + 2 ≤ i)
    rw [hx, Nat.add_sub_cancel_left]
    rw [hx] at hi
    have hc : 2 * (m - 2) ≤ x := by omega
    have hl : 2 * (m - 2) + 2 ≤ q := by omega
    nlinarith only [Nat.mul_le_mul_right x hl, Nat.mul_le_mul_left (q + 2) hc]
  rw [cost, sq, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul hb ha

variable {U : Submodule K V} {S : Finset (Submodule K V)}

def deviation (S : Finset (Submodule K V)) (U : Submodule K V) (m : ℕ) :=
  ∑ H ∈ blocks S U, cost (q K) m (wt S H)

lemma moments (h : Points S) (hu : dim U = 4) {m : ℕ} (hm : 2 ≤ m)
    (gap : ∀ H ∈ blocks S U, wt S H = q K + 2 ∨ q K + m ≤ wt S H) :
    deviation S U m + (2 * q K + m + 2) * (wt S U * (q K ^ 2 + q K + 1)) =
      wt S U * (q K ^ 2 + (q K + 1) * wt S U) +
        (blocks S U).card * ((q K + 2) * (q K + m)) := by
  have he := sum_congr (s₁ := blocks S U) rfl (fun H hH => cost_id hm (gap H hH))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, blocks_first h hu, blocks_second h hu,
    sum_const, smul_eq_mul] at he
  exact he

lemma full_size (h : NoTangents S U) (hu : dim U = 4)
    (hw : 0 < wt S U) (hs : wt S U ≤ q K * (q K + 2)) :
    wt S U = q K * (q K + 2) := by
  have hq := q_gt K
  by_contra hn
  obtain ⟨H, hhU, hh, hH⟩ := small_base h (k := 1) hu (by simpa using hs) hw
  have hwH : 0 < wt S H := by omega
  obtain ⟨P, hp, hpH⟩ := wt_get hwH
  have ht := pencil_two hpH (by rw [hh, h.1 P hp])
  obtain ⟨L, hL⟩ := card_pos.mp (show 0 < (pencil P H).card by omega)
  obtain ⟨-, hlH, hl⟩ := (pencil_point (h.1 P hp)).mp hL
  have hlp := (h.down hhU).at_point hp hL
  have he := plane_line (h.down hhU) hh hl hlH (by omega)
  have hlw : wt S L = 2 := by omega
  have hbig : wt S U < wt S H + (q K - 1) * (q K + 2) := by
    rw [hH, Nat.sub_mul, one_mul, Nat.add_sub_of_le
      (Nat.le_mul_of_pos_left _ (by omega : 0 < q K))]
    omega
  have hk := block_bound h hu hh hhU hbig hl hlH hlp (by omega)
  rw [hlw] at hk
  refine variance_small (d := deviation S U 2) hq (space_min h hu hw) hs hk ?_
  exact moments h.1 hu (m := 2) (by decide) (by
    intro Y hy
    obtain ⟨hyU, hd, hp'⟩ := block.mp hy
    exact Or.inr (plane_min (h.down hyU) hd hp'))

end

section

/- The least large secant controls all the other large secants. -/

lemma positive_term {α : Type} {s : Finset α} {f : α → ℕ}
    (hp : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra! hn
  have ht := total_upper hn
  rw [mul_zero] at ht
  omega

lemma two_terms {α : Type} {s : Finset α} (f : α → ℕ) {x y : α} (hx : x ∈ s)
    (hy : y ∈ s) (hne : x ≠ y) : f x + f y ≤ ∑ z ∈ s, f z := by
  rw [← add_sum_erase _ f hx]
  exact Nat.add_le_add_left (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne.symm, hy⟩)) _

lemma separating_divisors {m q : ℕ} (hm : 2 < m) (hq : m < q) (hd : m ∣ q)
    (ht : 2 * q < m ^ 2) (hc : m - 2 ∣ q - 2) : False := by
  obtain ⟨d, rfl⟩ := hd
  have h₂ : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left m (show d ≤ 1 by omega)
    omega
  have he : m * d - 2 = (m - 2) * d + (2 * d - 2) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right d (show 2 ≤ m by omega)
    omega
  rw [he] at hc
  have ha : m - 2 ∣ 2 * d - 2 :=
    (Nat.dvd_add_iff_right (dvd_mul_right (m - 2) d)).mpr hc
  have hb := Nat.le_of_dvd (by omega : 0 < 2 * d - 2) ha
  have := Nat.mul_le_mul_left m (show m ≤ 2 * d by omega)
  nlinarith only [this, ht]

variable {P L M H U : Submodule K V} {S : Finset (Submodule K V)} {m r : ℕ}

def SecantBound (S : Finset (Submodule K V)) (U : Submodule K V) (m : ℕ) : Prop :=
  ∀ L : Submodule K V, dim L = 2 → L ≤ U → 2 < wt S L → m ≤ wt S L

omit [Fintype K] [Finite V] in
lemma SecantBound.down (b : SecantBound S U m) (he : H ≤ U) : SecantBound S H m :=
  fun L hl hL => b L hl (hL.trans he)

lemma large_at (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hq : 2 < q K) (hp : P ∈ S) (hpU : P ≤ U) :
    ∃ L ∈ pencil P U, 2 < wt S L := by
  have he := space_count h hu hp hpU
  have ht : 0 < ∑ L ∈ pencil P U, excess S L := by nlinarith only [he, hs, hq]
  obtain ⟨L, hL, hl⟩ := positive_term ht
  unfold excess at hl
  exact ⟨L, hL, by omega⟩

lemma section_gap (h : NoTangents S U) (b : SecantBound S U m) (hH : H ∈ blocks S U) :
    wt S H = q K + 2 ∨ q K + m ≤ wt S H := by
  obtain ⟨hhU, hh, hw⟩ := block.mp hH
  have h' := h.down hhU
  obtain ⟨P, hp, hpH⟩ := wt_get hw
  have he := plane_count h' hh hp hpH
  rcases Nat.eq_zero_or_pos (∑ L ∈ pencil P H, excess S L) with hz | hz
  · exact Or.inl (by omega)
  obtain ⟨L, hL, hl⟩ := positive_term hz
  obtain ⟨-, hlH, hd⟩ := (pencil_point (h.1 P hp)).mp hL
  unfold excess at hl
  have hb := b L hd (hlH.trans hhU) (by omega)
  have ha := plane_line h' hh hd hlH (by omega)
  exact Or.inr (by omega)

def bigLines (S : Finset (Submodule K V)) (H : Submodule K V) :=
  (lines H).filter fun M => 2 < wt S M

omit [Fintype K] in
lemma big_line : L ∈ bigLines S H ↔ L ≤ H ∧ dim L = 2 ∧ 2 < wt S L := by
  rw [bigLines, mem_filter, ln, and_assoc]

lemma one_big (h : NoTangents S H) (hh : dim H = 3) (b : SecantBound S H m)
    (hr : 2 < r) (hw : wt S H = q K + r) (hl : r + 2 < 2 * m) (hp : P ∈ cut S H) :
    ∃ L, ((bigLines S H).filter fun M => P ≤ M) = {L} ∧ wt S L = r := by
  obtain ⟨hpS, hpH⟩ := mem_cut.mp hp
  have hP := h.1 P hpS
  have he := plane_count h hh hpS hpH
  obtain ⟨L, hL, hlp⟩ := positive_term
    (show 0 < ∑ L ∈ pencil P H, excess S L by omega)
  obtain ⟨hpL, hlH, hld⟩ := (pencil_point hP).mp hL
  unfold excess at hlp
  have hml := b L hld hlH (by omega)
  have unique : ∀ M ∈ pencil P H, 2 < wt S M → M = L := by
    intro M hm ht
    by_contra hn
    obtain ⟨-, hmH, hmd⟩ := (pencil_point hP).mp hm
    have hmm := b M hmd hmH ht
    have ha := two_terms (excess S) hm hL hn
    have hb : excess S M = wt S M - 2 := rfl
    have hc : excess S L = wt S L - 2 := rfl
    omega
  refine ⟨L, ?_, ?_⟩
  · ext M
    rw [mem_filter, big_line, mem_singleton]
    exact ⟨fun hM => unique M ((pencil_point hP).mpr ⟨hM.2, hM.1.1, hM.1.2.1⟩) hM.1.2.2,
      by rintro rfl; exact ⟨⟨hlH, hld, by omega⟩, hpL⟩⟩
  · have hs : (∑ M ∈ pencil P H, excess S M) = excess S L := by
      apply sum_eq_single_of_mem L hL
      intro M hm hn
      unfold excess
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun ht => hn (unique M hm ht))
    rw [hs, excess] at he
    omega

lemma plane_divides (h : NoTangents S H) (hh : dim H = 3) (b : SecantBound S H m)
    (hr : 2 < r) (hw : wt S H = q K + r) (hl : r + 2 < 2 * m) :
    r ∣ q K := by
  have ho := fun P hp => one_big h hh b hr hw hl (P := P) hp
  have hc : ∀ P ∈ cut S H, ((bigLines S H).filter fun L => P ≤ L).card = 1 := by
    intro P hp
    obtain ⟨L, hL, -⟩ := ho P hp
    rw [hL, card_singleton]
  have ht : ∀ L ∈ bigLines S H, wt S L = r := by
    intro L hL
    obtain ⟨hlH, -, hp⟩ := big_line.mp hL
    obtain ⟨P, hpS, hpL⟩ := wt_get (show 0 < wt S L by omega)
    obtain ⟨M, hM, hm⟩ := ho P (mem_cut.mpr ⟨hpS, hpL.trans hlH⟩)
    have he : L ∈ (bigLines S H).filter fun L => P ≤ L := mem_filter.mpr ⟨hL, hpL⟩
    rw [hM, mem_singleton] at he
    exact he ▸ hm
  have he := reverse_inc S (bigLines S H) (W := H) (fun _ hx => (big_line.mp hx).1)
  rw [sum_const_nat ht, sum_const_nat hc, mul_one] at he
  have hf : r ∣ wt S H := by rw [wt, ← he]; exact dvd_mul_left _ _
  rw [hw] at hf
  exact (Nat.dvd_add_iff_left (dvd_refl r)).mpr hf

lemma secant_divides (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U ≤ q K * (q K + 2)) (b : SecantBound S U m)
    (hl : dim L = 2) (hL : L ≤ U) (hr : 2 < wt S L) (hw : wt S L + 2 < 2 * m) :
    wt S L ∣ q K := by
  obtain ⟨H, hH, ha⟩ := small_plane h hu hs hl hL (by omega)
  obtain ⟨-, hhU, hh⟩ := (pencil_line hl).mp hH
  exact plane_divides (h.down hhU) hh (b.down hhU) hr ha hw

lemma heavy_at [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (b : SecantBound S U m)
    (hm : 2 < m) (hq : m < q K) (hd : m ∣ q K) (ht : 2 * q K < m ^ 2)
    (hp : P ∈ cut S U) :
    ∃ L ∈ pencil P U, 2 * m ≤ wt S L + 2 := by
  obtain ⟨hpS, hpU⟩ := mem_cut.mp hp
  by_contra! hn
  apply separating_divisors hm hq hd ht
  have he := space_count h hu hpS hpU
  have he' : q K - 2 = ∑ L ∈ pencil P U, excess S L := by
    rw [hs, mul_add, ← sq] at he
    omega
  rw [he']
  refine dvd_sum fun L hL => ?_
  obtain ⟨-, hlU, hld⟩ := (pencil_point (h.1 P hpS)).mp hL
  by_cases hbig : 2 < wt S L
  · have hd' := secant_divides h hu hs.le b hld hlU hbig (hn L hL)
    have hv := b L hld hlU hbig
    have ht' := hn L hL
    have hm' : wt S L = m := by
      by_contra hne
      have := div_gap hd hd' (show m < wt S L by omega)
      omega
    rw [excess, hm']
  · rw [excess, Nat.sub_eq_zero_of_le (le_of_not_gt hbig)]
    exact dvd_zero _

end

section

/-
If m < q, the divisibility argument gives a secant of size at least 2m - 2 through
each support point. All q + 1 planes on that secant are heavy. Counting their
incidences with points forces more deviation than the moment bound allows.
-/

variable {P Q L M H U : Submodule K V} {S : Finset (Submodule K V)} {m : ℕ}

def heavy (S : Finset (Submodule K V)) (U : Submodule K V) (m : ℕ) :=
  (blocks S U).filter fun H => q K + 2 * m ≤ wt S H + 2

lemma heavy_planes (h : NoTangents S U) (hu : dim U = 4)
    (hp : P ∈ S) (hL : L ∈ pencil P U) (ht : 2 * m ≤ wt S L + 2) :
    q K ≤ ((heavy S U m).filter fun H => P ≤ H).card := by
  obtain ⟨hpL, hlU, hld⟩ := (pencil_point (h.1 P hp)).mp hL
  have he := pencil_two hlU (by rw [hu, hld])
  have hs : pencil L U ⊆ (heavy S U m).filter fun H => P ≤ H := by
    intro H hH
    obtain ⟨hlH, hhU, hh⟩ := (pencil_line hld).mp hH
    have hw := plane_line (h.down hhU) hh hld hlH (wt_pos hp hpL)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨block.mpr ⟨hhU, hh, wt_pos hp (hpL.trans hlH)⟩,
      by omega⟩, hpL.trans hlH⟩
  exact le_trans (by omega : q K ≤ (pencil L U).card) (card_le_card hs)

lemma heavy_mass [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (b : SecantBound S U m)
    (hm : 2 < m) (hq : m < q K) (hd : m ∣ q K) (ht : 2 * q K < m ^ 2) :
    wt S U * q K ≤ ∑ H ∈ heavy S U m, wt S H := by
  rw [reverse_inc S (heavy S U m) (W := U) (fun _ hx => (block.mp (mem_filter.mp hx).1).1)]
  apply total_lower
  intro P hp
  obtain ⟨L, hL, hl⟩ := heavy_at h hu hs b hm hq hd ht hp
  exact heavy_planes h hu (mem_cut.mp hp).1 hL hl

lemma heavy_deviation [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (b : SecantBound S U m)
    (hm : 2 < m) (hq : m < q K) (hd : m ∣ q K) (ht : 2 * q K < m ^ 2)
    (hj : 2 * m ≤ q K) : q K * (q K + 2) * (m - 2) ^ 2 ≤ deviation S U m := by
  have hb := heavy_mass h hu hs b hm hq hd ht
  have hq' := q_gt K
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q K by omega)
  calc
    _ = wt S U * q K * (m - 2) ^ 2 := by rw [hs]; ring
    _ ≤ (∑ H ∈ heavy S U m, wt S H) * (m - 2) ^ 2 := Nat.mul_le_mul_right _ hb
    _ = ∑ H ∈ heavy S U m, wt S H * (m - 2) ^ 2 := sum_mul _ _ _
    _ ≤ ∑ H ∈ heavy S U m, q K * cost (q K) m (wt S H) :=
      sum_le_sum fun _ hH => cost_heavy hm hj (mem_filter.mp hH).2
    _ ≤ ∑ H ∈ blocks S U, q K * cost (q K) m (wt S H) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (mul_sum _ _ _).symm

lemma least_large [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (b : SecantBound S U (wt S L))
    (hl : dim L = 2) (hlU : L ≤ U) (hm : 2 < wt S L) : q K ≤ wt S L := by
  by_contra! hq
  have hd := secant_divides h hu hs.le b hl hlU hm (by omega)
  have hj := div_gap hd (dvd_refl (q K)) hq
  obtain ⟨H, hH, ha⟩ := small_plane h hu hs.le hl hlU (by omega)
  obtain ⟨hlH, hhU, hh⟩ := (pencil_line hl).mp hH
  have hbig : wt S U < wt S H + (q K - 1) * (q K + 2) := by
    have h' : (q K - 1) * (q K + 2) + (q K + 2) = q K * (q K + 2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q K)]
    omega
  have hk := block_bound h hu hh hhU hbig hl hlH hm.le ha
  have he := moments h.1 hu hm.le (fun _ hx => section_gap h b hx)
  rw [hs] at he
  have hv := variance_bound hk he
  have ht := large_square (q_gt K) hv
  exact heavy_contra hm hj hv (heavy_deviation h hu hs b hm hq hd ht hj)

lemma secants [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) : SecantBound S U (q K) := by
  intro M hm hmU ht
  have hn : (bigLines S U).Nonempty := ⟨M, big_line.mpr ⟨hmU, hm, ht⟩⟩
  obtain ⟨L, hL, hb⟩ := exists_min_image (bigLines S U) (wt S) hn
  obtain ⟨hlU, hl, ha⟩ := big_line.mp hL
  have b : SecantBound S U (wt S L) := fun X hx hxU hy =>
    hb X (big_line.mpr ⟨hxU, hx, hy⟩)
  exact le_trans (least_large h hu hs b hl hlU ha) (b M hm hmU ht)

lemma long_at [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hp : P ∈ S) (hpU : P ≤ U) :
    ∃ L ∈ pencil P U, wt S L = q K := by
  by_cases hq : 2 < q K
  · obtain ⟨L, hL, hl⟩ := large_at h hu hs hq hp hpU
    obtain ⟨-, hlU, hd⟩ := (pencil_point (h.1 P hp)).mp hL
    exact ⟨L, hL, le_antisymm (space_line h hu hs.le hd hlU)
      (secants h hu hs L hd hlU hl)⟩
  have ht := pencil_three hpU (by rw [hu, h.1 P hp])
  obtain ⟨L, hL⟩ := card_pos.mp (show 0 < (pencil P U).card by omega)
  obtain ⟨-, hlU, hd⟩ := (pencil_point (h.1 P hp)).mp hL
  exact ⟨L, hL, le_antisymm (space_line h hu hs.le hd hlU)
    (le_trans (le_of_not_gt hq) (h.at_point hp hL))⟩

lemma other_two (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hp : P ∈ S)
    (hL : L ∈ pencil P U) (hw : wt S L = q K)
    (hM : M ∈ pencil P U) (hne : L ≠ M) : wt S M = 2 := by
  have he := space_count h hu hp ((pen.mp hL).1.trans (pen.mp hL).2.1)
  rw [hs, mul_add, ← sq] at he
  have ht := two_terms (excess S) hL hM hne
  have hm := h.at_point hp hM
  have hl : excess S L = wt S L - 2 := rfl
  have hn : excess S M = wt S M - 2 := rfl
  omega

end

section

/- The missing point of a q-secant in a three-space is a vertex. -/

variable {P Q Z L M H U W : Submodule K V} {S : Finset (Submodule K V)}

lemma all_except (hs : Points S) (hl : dim L = 2) (hw : wt S L = q K)
    (hz : dim Z = 1) (hzL : Z ≤ L) (hzs : Z ∉ S)
    (hp : dim P = 1) (hpL : P ≤ L) (hne : P ≠ Z) : P ∈ S := by
  have he : cut S L = (pts L).erase Z := by
    apply eq_of_subset_of_card_le
    · intro X hx
      exact mem_erase.mpr ⟨fun he => hzs (he ▸ (mem_cut.mp hx).1), cut_pts hs L hx⟩
    · have ht := card_erase_add_one (s := pts L) (a := Z) (pt.mpr ⟨hzL, hz⟩)
      rw [pts_line hl] at ht
      change _ ≤ wt S L
      omega
  have hP : P ∈ cut S L := he.symm ▸ mem_erase.mpr ⟨hne, pt.mpr ⟨hpL, hp⟩⟩
  exact (mem_cut.mp hP).1

lemma line_meet (hh : dim H = 3) (hl : dim L = 2) (hm : dim M = 2)
    (hlH : L ≤ H) (hmH : M ≤ H) (hne : L ≠ M) : dim (L ⊓ M) = 1 := by
  have hj := djoin L M
  have h₁ := dm (sup_le hlH hmH)
  have h₂ : L < L ⊔ M := lt_of_le_of_ne le_sup_left fun he =>
    hne (deq (show M ≤ L by rw [he]; exact le_sup_right) (by omega)).symm
  have := dstrict h₂
  omega

lemma large_in_plane (h : NoTangents S H) (hh : dim H = 3) (hw : q K + 2 < wt S H)
    (hp : P ∈ S) (hpH : P ≤ H) : ∃ M ∈ pencil P H, 2 < wt S M := by
  have he := plane_count h hh hp hpH
  obtain ⟨M, hM, hm⟩ := positive_term
    (show 0 < ∑ M ∈ pencil P H, excess S M by omega)
  unfold excess at hm
  exact ⟨M, hM, by omega⟩

lemma vertex_plane (h : NoTangents S U) (hu : dim U = 4) (hs : wt S U = q K * (q K + 2))
    (hl : dim L = 2) (hlU : L ≤ U) (hw : wt S L = q K)
    (hz : dim Z = 1) (hzL : Z ≤ L) (hzs : Z ∉ S)
    (hh : dim H = 3) (hlH : L ≤ H) (hhU : H ≤ U)
    (hm : dim M = 2) (hmH : M ≤ H) (hml : L ≠ M) (hwm : 2 < wt S M) : Z ≤ M := by
  have ht := line_meet hh hl hm hlH hmH hml
  have he : L ⊓ M = Z := by
    by_contra hn
    have hx := all_except h.1 hl hw hz hzL hzs ht inf_le_left hn
    have hy := other_two h hu hs hx
      ((pencil_point ht).mpr ⟨inf_le_left, hlU, hl⟩) hw
      ((pencil_point ht).mpr ⟨inf_le_right, hmH.trans hhU, hm⟩) hml
    omega
  rw [← he]
  exact inf_le_right

def Vertex (S : Finset (Submodule K V)) (W Z : Submodule K V) : Prop :=
  dim Z = 1 ∧ Z ∉ S ∧ ∀ P ∈ S, P ≤ W → wt S (Z ⊔ P) = q K

lemma vertex_three [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hl : dim L = 2) (hlU : L ≤ U)
    (hw : wt S L = q K) (hz : dim Z = 1) (hzL : Z ≤ L) (hzs : Z ∉ S) :
    Vertex S U Z := by
  refine ⟨hz, hzs, ?_⟩
  intro P hp hpU
  have hd := h.1 P hp
  have hne : Z ≠ P := fun he => hzs (he.symm ▸ hp)
  by_cases hpL : P ≤ L
  · rwa [line_eq hz hd hne hl hzL hpL]
  have hH := pen_join hlU hd hpU hpL
  obtain ⟨hlH, hhU, hh⟩ := (pencil_line hl).mp hH
  by_cases hq : 2 < q K
  · have hwH := space_tight h hu hs.le hl hlU hw _ hH
    obtain ⟨M, hM, hwm⟩ := large_in_plane (h.down hhU) hh (by omega) hp le_sup_right
    obtain ⟨hpM, hmH, hm⟩ := (pencil_point hd).mp hM
    have hml : L ≠ M := fun he => hpL (he.symm ▸ hpM)
    have hzM := vertex_plane h hu hs hl hlU hw hz hzL hzs hh hlH hhU hm hmH hml hwm
    rw [line_eq hz hd hne hm hzM hpM]
    exact le_antisymm (space_line h hu hs.le hm (hmH.trans hhU))
      (secants h hu hs M hm (hmH.trans hhU) hwm)
  have hzu := (hzL.trans hlU)
  have hdu := dline hz hd hne
  have hsu := sup_le hzu hpU
  have hmin := h.2 _ hdu hsu (wt_pos hp le_sup_right)
  exact le_antisymm (space_line h hu hs.le hdu hsu) (by omega)

/- All three-spaces through a section of size q + 2 are tight. -/

lemma all_three (h : NoTangents S W) {k : ℕ} (hw : dim W = k + 3)
    (hs : wt S W ≤ q K ^ k * (q K + 2)) (hh : dim H = 3)
    (hhW : H ≤ W) (hbase : wt S H = q K + 2) (hU : U ∈ pencil H W) :
    wt S U = q K * (q K + 2) := by
  have hq := q_gt K
  let a := (q K - 1) * (q K + 2)
  have ha : wt S H + a = q K * (q K + 2) := by
    unfold a
    rw [hbase, add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ q K)]
  have hmin : ∀ X ∈ pencil H W, wt S H + a ≤ wt S X := by
    intro X hx
    obtain ⟨hhX, hxW, hdx⟩ := pen.mp hx
    rw [hh] at hdx
    have hp := wt_mono S hhX
    have hxpos : 0 < wt S X := by omega
    rw [ha]
    exact le_of_not_gt fun he =>
      he.ne (full_size (h.down hxW) hdx hxpos he.le)
  have he := pencil_num hhW (k := k) (by omega)
  have hb : wt S W ≤ wt S H + (pencil H W).card * a := by
    rw [hbase, add_comm]
    unfold a
    rw [← mul_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, he]
    exact hs
  exact (pen_rigid h.1 hhW hmin hb U hU).trans ha

lemma base_line (h : NoTangents S H) (hh : dim H = 3) (hb : wt S H = q K + 2)
    (hl : dim L = 2) (hlH : L ≤ H) (hp : 0 < wt S L) : wt S L = 2 := by
  have := plane_line h hh hl hlH hp
  have := h.2 L hl hlH hp
  omega

lemma vertex_off [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hh : dim H = 3) (hhU : H ≤ U)
    (hb : wt S H = q K + 2) (hq : 2 < q K) :
    ∃ Z : Submodule K V, Z ≤ U ∧ ¬Z ≤ H ∧ Vertex S H Z := by
  obtain ⟨P, hp, hpH⟩ := wt_get (show 0 < wt S H by omega)
  obtain ⟨L, hL, hlw⟩ := long_at h hu hs hp (hpH.trans hhU)
  obtain ⟨hpL, hlU, hl⟩ := (pencil_point (h.1 P hp)).mp hL
  obtain ⟨Z, hz, hzL, hzs⟩ := more_on_line hl hlw
  have hv := vertex_three h hu hs hl hlU hlw hz hzL hzs
  refine ⟨Z, hzL.trans hlU, ?_, hz, hzs, fun Q hQ hQH => hv.2.2 Q hQ (hQH.trans hhU)⟩
  intro hzH
  have he := line_eq hz (h.1 P hp) (fun e => hzs (e.symm ▸ hp)) hl hzL hpL
  have hlH : L ≤ H := he ▸ sup_le hzH hpH
  have := base_line (h.down hhU) hh hb hl hlH (wt_pos hp hpL)
  omega

end

section

/- Projection along a complement and counting its fibers. -/

variable {R H X Y P L : Submodule K V} {S : Finset (Submodule K V)}

def proj (R H X : Submodule K V) := (R ⊔ X) ⊓ H

omit [Fintype K] [Finite V] in
lemma proj_le (R H X : Submodule K V) : proj R H X ≤ H := inf_le_right

omit [Fintype K] [Finite V] in
lemma proj_mono (R H : Submodule K V) (h : X ≤ Y) : proj R H X ≤ proj R H Y :=
  inf_le_inf_right H (sup_le_sup_left h R)

omit [Fintype K] [Finite V] in
lemma proj_top (R H : Submodule K V) : proj R H ⊤ = H := by simp [proj]

omit [Fintype K] [Finite V] in
lemma proj_join (hc : IsCompl R H) (X : Submodule K V) :
    R ⊔ proj R H X = R ⊔ X := by
  rw [proj, inf_comm, ← sup_inf_assoc_of_le H (le_sup_left : R ≤ R ⊔ X), hc.sup_eq_top, top_inf_eq]

lemma proj_dim (hc : IsCompl R H) (X : Submodule K V) :
    dim (proj R H X) + dim (X ⊓ R) = dim X := by
  have h₁ := djoin R (proj R H X)
  have h₂ := djoin R X
  have hd : R ⊓ proj R H X = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left R (proj_le R H X)).trans hc.inf_eq_bot.le)
  rw [proj_join hc, hd, dbot] at h₁
  rw [inf_comm X R]
  omega

lemma proj_point (hc : IsCompl R H) (hp : dim P = 1) (hn : ¬P ≤ R) :
    dim (proj R H P) = 1 := by
  have ht := proj_dim hc P
  rw [inf_comm, point_disj hp hn, dbot, add_zero, hp] at ht
  exact ht

lemma proj_eq (hc : IsCompl R H) (hp : dim P = 1) (hn : ¬P ≤ R)
    (hy : dim Y = 1) (hyH : Y ≤ H) :
    proj R H P = Y ↔ P ≤ R ⊔ Y := by
  constructor
  · intro he
    rw [← he, proj_join hc]
    exact le_sup_right
  · intro he
    apply point_le_eq (proj_point hc hp hn) hy
    have he' : R ⊔ P ≤ R ⊔ Y := sup_le le_sup_left he
    have he'' : (R ⊔ Y) ⊓ H = Y := by
      rw [sup_comm R Y, sup_inf_assoc_of_le _ hyH, hc.inf_eq_bot, sup_bot_eq]
    exact le_trans (inf_le_inf_right H he') he''.le

lemma complement_of_span (T H : Submodule K V) (ht : T ⊔ H = ⊤) :
    ∃ R : Submodule K V, R ≤ T ∧ IsCompl R H := by
  let C := (spaces K V).filter fun R => R ≤ T ∧ R ⊓ H = ⊥
  have hn : C.Nonempty := ⟨⊥, mem_filter.mpr ⟨mem_spaces _, bot_le, bot_inf_eq H⟩⟩
  obtain ⟨R, hr, hmax⟩ := exists_max_image C dim hn
  obtain ⟨hrt, hrh⟩ := (mem_filter.mp hr).2
  refine ⟨R, hrt, isCompl_iff.mpr ⟨disjoint_iff.mpr hrh, codisjoint_iff.mpr ?_⟩⟩
  by_contra he
  have hnt : ¬T ≤ R ⊔ H := fun h =>
    he (top_unique (ht ▸ sup_le h (le_sup_right : H ≤ R ⊔ H)))
  obtain ⟨P, hp, hpT, hpR⟩ := outside hnt
  have h₁ := dstep hp (fun he : P ≤ R => hpR (he.trans le_sup_left))
  have h₂ := dstep hp hpR
  have h₃ := djoin R H
  rw [hrh, dbot] at h₃
  have h₄ := djoin (R ⊔ P) H
  rw [sup_right_comm] at h₄
  have hmem : R ⊔ P ∈ C :=
    mem_filter.mpr ⟨mem_spaces _, sup_le hrt hpT, dz.mp (by omega)⟩
  have := hmax _ hmem
  omega

omit [Fintype K] in
lemma points_sub (h : X ≤ Y) : pts X ⊆ pts Y := by
  intro A ha
  exact pt.mpr ⟨(pt.mp ha).1.trans h, (pt.mp ha).2⟩

lemma pts_gap (h : X ≤ Y) (hd : dim Y = dim X + 1) :
    (pts Y \ pts X).card = q K ^ dim X := by
  have hq := q_gt K
  have hx := pts_num X
  have hy := pts_num Y
  have hsum := card_sdiff_add_card_eq_card (points_sub h)
  rw [hd, pow_succ] at hy
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q K - 1 by omega)
  have ht := congrArg (fun i => i * (q K - 1)) hsum
  rw [add_mul] at ht
  rw [Nat.mul_sub (q K ^ dim X), mul_one]
  omega

def cone (R H : Submodule K V) (S : Finset (Submodule K V)) :=
  (pts (⊤ : Submodule K V)).filter fun P => ¬P ≤ R ∧ proj R H P ∈ S

omit [Fintype K] in
lemma in_cone : P ∈ cone R H S ↔ dim P = 1 ∧ ¬P ≤ R ∧ proj R H P ∈ S := by
  simp only [cone, mem_filter, pt, le_top, true_and]

omit [Fintype K] in
lemma cone_points (R H : Submodule K V) (S : Finset (Submodule K V)) :
    Points (cone R H S) := fun _ hp => (in_cone.mp hp).1

lemma fiber_dim (hc : IsCompl R H) (hy : dim Y = 1) (hyL : Y ≤ proj R H L) :
    dim (L ⊓ (R ⊔ Y)) = dim (L ⊓ R) + 1 := by
  have hyn : ¬Y ≤ R := by
    intro h
    have he : Y ≤ R ⊓ H := le_inf h (hyL.trans inf_le_right)
    rw [hc.inf_eq_bot] at he
    rw [le_bot_iff.mp he, dbot] at hy
    contradiction
  have h₁ := dstep hy hyn
  have h₂ := djoin L (R ⊔ Y)
  have h₃ := djoin L R
  have he : L ⊔ (R ⊔ Y) = L ⊔ R := by
    rw [← sup_assoc, sup_eq_left.mpr]
    rw [sup_comm]
    exact hyL.trans inf_le_left
  rw [he] at h₂
  omega

lemma fiber_eq (hc : IsCompl R H) (hs : Points S) (hy : Y ∈ cut S (proj R H L)) :
    ((cut (cone R H S) L).filter fun P => proj R H P = Y) =
      pts (L ⊓ (R ⊔ Y)) \ pts (L ⊓ R) := by
  obtain ⟨hyS, hyL⟩ := mem_cut.mp hy
  have hd := hs Y hyS
  have hyH := hyL.trans (proj_le R H L)
  ext P
  rw [mem_filter, mem_cut, in_cone, mem_sdiff, pt, pt, le_inf_iff, le_inf_iff]
  constructor
  · rintro ⟨⟨⟨hp, hn, -⟩, hpL⟩, he⟩
    exact ⟨⟨⟨hpL, (proj_eq hc hp hn hd hyH).mp he⟩, hp⟩, fun h => hn h.1.2⟩
  · rintro ⟨⟨⟨hpL, hpy⟩, hp⟩, hn⟩
    have hnr : ¬P ≤ R := fun hf => hn ⟨⟨hpL, hf⟩, hp⟩
    have he := (proj_eq hc hp hnr hd hyH).mpr hpy
    exact ⟨⟨⟨hp, hnr, he.symm ▸ hyS⟩, hpL⟩, he⟩

lemma cone_count (hc : IsCompl R H) (hs : Points S) (L : Submodule K V) :
    wt (cone R H S) L = wt S (proj R H L) * q K ^ dim (L ⊓ R) := by
  have hmap : (↑(cut (cone R H S) L) : Set (Submodule K V)).MapsTo
      (proj R H) (cut S (proj R H L)) := by
    intro P hp
    obtain ⟨hpS, hpL⟩ := mem_cut.mp hp
    exact mem_cut.mpr ⟨(in_cone.mp hpS).2.2, proj_mono _ _ hpL⟩
  unfold wt
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_const_nat
  intro Y hy
  rw [fiber_eq hc hs hy]
  obtain ⟨hyS, hyL⟩ := mem_cut.mp hy
  exact pts_gap (inf_le_inf_left L le_sup_left) (fiber_dim hc (hs Y hyS) hyL)

def EvenOn (S : Finset (Submodule K V)) (W : Submodule K V) : Prop :=
  Points S ∧ ∀ L : Submodule K V, dim L = 2 → L ≤ W → 2 ∣ wt S L

omit [Fintype K] [Finite V] in
lemma EvenOn.no_tangents (he : EvenOn S H) : NoTangents S H :=
  ⟨he.1, fun L hl hh hp => Nat.le_of_dvd hp (he.2 L hl hh)⟩

lemma cone_even [CharP K 2] (hc : IsCompl R H) (he : EvenOn S H) :
    EvenOn (cone R H S) ⊤ := by
  refine ⟨cone_points _ _ _, ?_⟩
  intro L hl _
  rw [cone_count hc he.1]
  by_cases hd : dim (L ⊓ R) = 0
  · have ht := proj_dim hc L
    exact dvd_mul_of_dvd_left (he.2 _ (by omega) (proj_le R H L)) _
  · exact dvd_mul_of_dvd_right (dvd_pow (q_even (K := K)) hd) _

end

section

/- Extending vertices across intersecting sections. -/

variable {P Q Z L H U W : Submodule K V} {S : Finset (Submodule K V)}

omit [Fintype K] [Finite V] in
lemma wt_diff (h : wt S L < wt S H) : ∃ A ∈ S, A ≤ H ∧ ¬A ≤ L := by
  by_contra! hn
  apply h.not_ge
  apply card_le_card
  intro A ha
  obtain ⟨haS, haH⟩ := mem_cut.mp ha
  exact mem_cut.mpr ⟨haS, hn A haS haH⟩

lemma common_base [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hhU : H ≤ U) (hb : wt S H = q K + 2)
    (hp : P ∈ S) (hpU : P ≤ U) :
    ∃ J : Submodule K V, J ≤ U ∧ dim J = 3 ∧ wt S J = q K + 2 ∧ P ≤ J ∧
      ∃ A ∈ S, A ≤ J ∧ A ≤ H := by
  obtain ⟨L, hL, hlw⟩ := long_at h hu hs hp hpU
  obtain ⟨A, ha, haH, han⟩ := wt_diff (by omega : wt S L < wt S H)
  have hpL := (pen.mp hL).1
  have hna : ¬A ≤ P := fun hap => han (hap.trans hpL)
  have hM := pen_join hpU (h.1 A ha) (haH.trans hhU) hna
  have hne : L ≠ P ⊔ A := fun he => han (he.symm ▸ (le_sup_right : A ≤ P ⊔ A))
  have hmw := other_two h hu hs hp hL hlw hM hne
  obtain ⟨-, hmU, hm⟩ := (pencil_point (h.1 P hp)).mp hM
  obtain ⟨J, hJ, hw⟩ := small_plane h hu hs.le hm hmU (by omega)
  obtain ⟨hmJ, hjU, hj⟩ := (pencil_line hm).mp hJ
  exact ⟨J, hjU, hj, by omega, le_sup_left.trans hmJ, A, ha, le_sup_right.trans hmJ, haH⟩

lemma off_base [CharP K 2] (h : NoTangents S U) (hu : dim U = 4)
    (hs : wt S U = q K * (q K + 2)) (hh : dim H = 3) (hhU : H ≤ U)
    (hb : wt S H = q K + 2) :
    ∃ Z : Submodule K V, Z ≤ U ∧ ¬Z ≤ H ∧ Vertex S H Z := by
  by_cases hq : 2 < q K
  · exact vertex_off h hu hs hh hhU hb hq
  have hnu : ¬U ≤ H := fun he => by have := dm he; omega
  obtain ⟨X, hx, hxU, hxn⟩ := outside hnu
  obtain ⟨P, hp, hpH⟩ := wt_get (show 0 < wt S H by omega)
  have hd := h.1 P hp
  have hn : P ≠ X := fun he => hxn (he ▸ hpH)
  have hl := dline hd hx hn
  have hlU := sup_le (hpH.trans hhU) hxU
  have hw : wt S (P ⊔ X) = q K := le_antisymm (space_line h hu hs.le hl hlU)
    (le_trans (le_of_not_gt hq) (h.2 _ hl hlU (wt_pos hp le_sup_left)))
  obtain ⟨Z, hz, hzL, hzs⟩ := more_on_line hl hw
  have hv := vertex_three h hu hs hl hlU hw hz hzL hzs
  refine ⟨Z, hzL.trans hlU, ?_, hz, hzs, fun A ha haH => hv.2.2 A ha (haH.trans hhU)⟩
  intro hzH
  have he := line_eq hd hz (fun e => hzs (e ▸ hp)) hl le_sup_left hzL
  exact hxn (le_sup_right.trans (show P ⊔ X ≤ H by rw [← he]; exact sup_le hpH hzH))

lemma across_base [CharP K 2] (h : NoTangents S W) {k : ℕ} (hw : dim W = k + 3)
    (hs : wt S W ≤ q K ^ k * (q K + 2)) (hh : dim H = 3)
    (hhW : H ≤ W) (hb : wt S H = q K + 2)
    (hz : dim Z = 1) (hzW : Z ≤ W) (hzs : Z ∉ S)
    (hp : P ∈ S) (hpH : P ≤ H) (hpl : wt S (Z ⊔ P) = q K) : Vertex S H Z := by
  have hl := dline hz (h.1 P hp) (fun he => hzs (he.symm ▸ hp))
  by_cases hzH : Z ≤ H
  · have hq := base_line (h.down hhW) hh hb hl (sup_le hzH hpH) (wt_pos hp le_sup_right)
    refine ⟨hz, hzs, ?_⟩
    intro Q hQ hQH
    have hm := dline hz (h.1 Q hQ) (fun he => hzs (he.symm ▸ hQ))
    have := base_line (h.down hhW) hh hb hm (sup_le hzH hQH) (wt_pos hQ le_sup_right)
    omega
  have hu := pen_join hhW hz hzW hzH
  have hsize := all_three h hw hs hh hhW hb hu
  obtain ⟨hhU, huW, hdu⟩ := pen.mp hu
  rw [hh] at hdu
  have hv := vertex_three (h.down huW) hdu hsize hl
    (sup_le le_sup_right (hpH.trans hhU)) hpl hz le_sup_left hzs
  exact ⟨hz, hzs, fun Q hQ hQH => hv.2.2 Q hQ (hQH.trans hhU)⟩

lemma global_vertex [CharP K 2] (h : NoTangents S W) {k : ℕ} (hw : dim W = k + 3)
    (hs : wt S W ≤ q K ^ k * (q K + 2)) (hh : dim H = 3)
    (hhW : H ≤ W) (hb : wt S H = q K + 2)
    (hzW : Z ≤ W) (hv : Vertex S H Z) : Vertex S W Z := by
  refine ⟨hv.1, hv.2.1, ?_⟩
  intro P hp hpW
  by_cases hpH : P ≤ H
  · exact hv.2.2 P hp hpH
  have hu := pen_join hhW (h.1 P hp) hpW hpH
  have hsize := all_three h hw hs hh hhW hb hu
  obtain ⟨hhU, huW, hdu⟩ := pen.mp hu
  rw [hh] at hdu
  obtain ⟨J, hjU, hj, hwJ, hpJ, A, ha, haJ, haH⟩ :=
    common_base (h.down huW) hdu hsize hhU hb hp le_sup_right
  have hvJ := across_base h hw hs hj (hjU.trans huW) hwJ hv.1 hzW hv.2.1
    ha haJ (hv.2.2 A ha haH)
  exact hvJ.2.2 P hp hpJ

end

section

/- Periods of the homogeneous support form a linear subspace. -/

variable {R H P Z : Submodule K V} {S : Finset (Submodule K V)} {x : V}

omit [Fintype K] [Finite V] in
lemma zero_misses (hs : Points S) : ray K (0 : V) ∉ S := by
  intro he
  have hd := hs _ he
  rw [ray, span_zero_singleton, dbot] at hd
  contradiction

omit [Fintype K] [Finite V] in
lemma ray_smul {c : K} (hc : c ≠ 0) (x : V) : ray K (c • x) = ray K x :=
  span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) x

def periods (S : Finset (Submodule K V)) : Submodule K V where
  carrier := {r | ∀ x : V, ray K x ∈ S → ray K (x + r) ∈ S}
  zero_mem' := by
    intro x hx
    rwa [add_zero]
  add_mem' := by
    intro a b ha hb x hx
    rw [← add_assoc]
    exact hb _ (ha x hx)
  smul_mem' := by
    intro c a ha x hx
    by_cases hc : c = 0
    · rwa [hc, zero_smul, add_zero]
    have he : ray K (c⁻¹ • x) ∈ S := by rwa [ray_smul (inv_ne_zero hc)]
    have hy := ha _ he
    rw [← ray_smul hc (c⁻¹ • x + a), smul_add, smul_inv_smul₀ hc] at hy
    exact hy

lemma vertex_period (hs : Points S) (hv : Vertex S ⊤ Z) : Z ≤ periods S := by
  intro z hz x hx
  have hp := hs _ hx
  have hne : Z ≠ ray K x := fun he => hv.2.1 (he.symm ▸ hx)
  have hl := dline hv.1 hp hne
  have hw := hv.2.2 _ hx le_top
  have hxn : x ∉ Z := fun h => hne (point_le_eq hp hv.1 (ray_le.mpr h)).symm
  have hn : x + z ∉ Z := by
    intro he
    exact hxn (by simpa using Z.sub_mem he hz)
  have hnz : x + z ≠ 0 := fun he => hn (he.symm ▸ Z.zero_mem)
  have hxl : ray K (x + z) ≤ Z ⊔ ray K x := by
    apply ray_le.mpr
    exact add_mem (show x ∈ Z ⊔ ray K x from
      (le_sup_right : ray K x ≤ Z ⊔ ray K x) (mem_span_singleton_self _))
      ((le_sup_left : Z ≤ Z ⊔ ray K x) hz)
  exact all_except hs hl hw hv.1 le_sup_left hv.2.1 (dray K hnz) hxl
    (fun he => hn (ray_le.mp he.le))

lemma periods_span [CharP K 2] (h : NoTangents S ⊤) {k : ℕ}
    (hw : dim (⊤ : Submodule K V) = k + 3) (hs : wt S ⊤ ≤ q K ^ k * (q K + 2))
    (hh : dim H = 3) (hb : wt S H = q K + 2) : periods S ⊔ H = ⊤ := by
  apply top_unique
  by_contra hn
  obtain ⟨P, hp, hpT, hnp⟩ := outside hn
  have hnh : ¬P ≤ H := fun he => hnp (he.trans le_sup_right)
  have hU := pen_join (show H ≤ ⊤ from le_top) hp hpT hnh
  have hsize := all_three h hw hs hh le_top hb hU
  have hu : dim (H ⊔ P) = 4 := by rw [dstep hp hnh, hh]
  obtain ⟨Z, hzU, hzn, hv⟩ :=
    off_base (h.down le_top) hu hsize hh le_sup_left hb
  have hzT := vertex_period h.1 (global_vertex h hw hs hh le_top hb le_top hv)
  have he := pen_eq hv.1 hzn hU hzU
  apply hnp
  exact le_sup_right.trans (show H ⊔ P ≤ periods S ⊔ H by
    rw [← he]
    exact sup_le le_sup_right (hzT.trans le_sup_left))

lemma period_zero (hs : Points S) (hr : R ≤ periods S) (hp : dim P = 1)
    (hpR : P ≤ R) : P ∉ S := by
  intro hps
  obtain ⟨x, hx, hn⟩ := point_vec hp
  have hxS : ray K x ∈ S := by rwa [point_eq hp hx hn]
  have hneg : -x ∈ periods S := hr (R.neg_mem (hpR hx))
  have he := hneg x hxS
  rw [add_neg_cancel] at he
  exact zero_misses hs he

lemma translate_point (hr : R ≤ periods S) (hp : dim P = 1)
    (hn : ¬P ≤ R) (hc : IsCompl R H) : P ∈ S ↔ proj R H P ∈ S := by
  obtain ⟨x, hx, hnx⟩ := point_vec hp
  have hxx := point_eq hp hx hnx
  have ht : x ∈ R ⊔ H := by rw [hc.sup_eq_top]; exact mem_top
  obtain ⟨r, hrR, y, hyH, he⟩ := mem_sup.mp ht
  have hny : y ≠ 0 := by
    intro hz
    rw [hz, add_zero] at he
    apply hn
    rw [← hxx]
    exact ray_le.mpr (he ▸ hrR)
  have hyl : y ∈ R ⊔ P := by
    rw [show y = x - r by rw [← he, add_comm, add_sub_cancel_right]]
    exact sub_mem ((le_sup_right : P ≤ R ⊔ P) hx) ((le_sup_left : R ≤ R ⊔ P) hrR)
  have hyy := point_eq (proj_point hc hp hn) (show y ∈ proj R H P from ⟨hyl, hyH⟩) hny
  rw [← hyy]
  constructor
  · intro hps
    have hxS : ray K x ∈ S := by rwa [hxx]
    have hneg : -r ∈ periods S := hr (R.neg_mem hrR)
    have hv := hneg x hxS
    rwa [← he, add_comm r y, add_assoc, add_neg_cancel, add_zero] at hv
  · intro hyS
    have hr' : r ∈ periods S := hr hrR
    have hv := hr' y hyS
    rwa [add_comm, he, hxx] at hv

end

section

/- A (q + 2)-arc in a plane is an even set. -/

variable {H L : Submodule K V} {S : Finset (Submodule K V)}

lemma arc_even (hs : Points S) (hh : dim H = 3) (hw : wt S H = q K + 2)
    (hb : ∀ L : Submodule K V, dim L = 2 → L ≤ H → wt S L ≤ 2) : EvenOn S H := by
  refine ⟨hs, ?_⟩
  intro L hl hlH
  rcases Nat.eq_zero_or_pos (wt S L) with he | he
  · rw [he]; exact dvd_zero _
  obtain ⟨P, hp, hpL⟩ := wt_get he
  have hpH := hpL.trans hlH
  have hP := hs P hp
  have hn := pencil_two hpH (by rw [hh, hP])
  have ht := wt_pen hs hpH
  rw [wt_point hs hp, mul_one, hn, hw] at ht
  suffices wt S L = 2 by rw [this]
  by_contra hne
  have h₁ : ∀ M ∈ pencil P H, wt S M ≤ 2 := fun M hM =>
    hb M ((pencil_point hP).mp hM).2.2 ((pencil_point hP).mp hM).2.1
  have h₂ := sum_lt_sum h₁ ⟨L, (pencil_point hP).mpr ⟨hpL, hlH, hl⟩,
    lt_of_le_of_ne (hb L hl hlH) hne⟩
  rw [sum_const, smul_eq_mul, hn] at h₂
  omega

/- Use homogeneous coordinates (1,t,t²), together with the two points at infinity. -/

abbrev Triple (K : Type) := K × K × K

def para (e : Triple K →ₗ[K] V) (t : K) := ray K (e (1, t, t * t))
def nucleus (e : Triple K →ₗ[K] V) := ray K (e (0, 1, 0))
def infinityPt (e : Triple K →ₗ[K] V) := ray K (e (0, 0, 1))
def oval (e : Triple K →ₗ[K] V) :=
  insert (nucleus e) (insert (infinityPt e) (univ.image (para e)))

variable {e : Triple K →ₗ[K] V} {x y z : Triple K} {s t : K}

omit [Finite V] in
lemma oval_mem {P : Submodule K V} :
    P ∈ oval e ↔ P = nucleus e ∨ P = infinityPt e ∨ ∃ t, para e t = P := by
  simp only [oval, mem_insert, mem_image, mem_univ, true_and]

omit [Fintype K] [Finite V] in
lemma coords_eq (he : Function.Injective e) (h : ray K (e x) = ray K (e y)) :
    ∃ a : K, a • y = x := by
  have hm : e x ∈ ray K (e y) := ray_le.mp h.le
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hm
  exact ⟨a, he (by rw [map_smul, ha])⟩

omit [Fintype K] [Finite V] in
lemma coords_line (he : Function.Injective e)
    (h : ray K (e x) ≤ ray K (e y) ⊔ ray K (e z)) :
    ∃ a b : K, a • y + b • z = x := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp (ray_le.mp h)
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hv
  exact ⟨a, b, he (by rw [map_add, map_smul, map_smul, huv])⟩

omit [Fintype K] in
lemma coord_dim (he : Function.Injective e) (hn : x ≠ 0) : dim (ray K (e x)) = 1 :=
  dray K fun hz => hn (he (hz.trans (map_zero e).symm))

omit [Fintype K] in
lemma dnucleus (he : Function.Injective e) : dim (nucleus e) = 1 :=
  coord_dim he (by intro h; exact one_ne_zero (congrArg (fun p : Triple K => p.2.1) h))

omit [Fintype K] in
lemma dinf (he : Function.Injective e) : dim (infinityPt e) = 1 :=
  coord_dim he (by intro h; exact one_ne_zero (congrArg (fun p : Triple K => p.2.2) h))

omit [Fintype K] in
lemma dpara (he : Function.Injective e) (t : K) : dim (para e t) = 1 :=
  coord_dim he (by intro h; exact one_ne_zero (congrArg Prod.fst h))

omit [Fintype K] [Finite V] in
lemma para_inj (he : Function.Injective e) : Function.Injective (para e) := by
  intro a b hab
  obtain ⟨r, hr⟩ := coords_eq he hab
  have hr₁ : r * 1 = 1 := congrArg Prod.fst hr
  have hr₂ : r * b = a := congrArg (fun p : Triple K => p.2.1) hr
  rw [mul_one] at hr₁
  rw [hr₁, one_mul] at hr₂
  exact hr₂.symm

omit [Fintype K] [Finite V] in
lemma n_ne_i (he : Function.Injective e) : nucleus e ≠ infinityPt e := by
  intro heq
  obtain ⟨r, hr⟩ := coords_eq he heq
  have ht : r * 0 = (1 : K) := congrArg (fun p : Triple K => p.2.1) hr
  exact zero_ne_one ((mul_zero r).symm.trans ht)

omit [Fintype K] [Finite V] in
lemma p_ne_n (he : Function.Injective e) (t : K) : para e t ≠ nucleus e := by
  intro heq
  obtain ⟨r, hr⟩ := coords_eq he heq
  have ht : r * 0 = (1 : K) := congrArg Prod.fst hr
  exact zero_ne_one ((mul_zero r).symm.trans ht)

omit [Fintype K] [Finite V] in
lemma p_ne_i (he : Function.Injective e) (t : K) : para e t ≠ infinityPt e := by
  intro heq
  obtain ⟨r, hr⟩ := coords_eq he heq
  have ht : r * 0 = (1 : K) := congrArg Prod.fst hr
  exact zero_ne_one ((mul_zero r).symm.trans ht)

omit [Finite V] in
lemma oval_card (he : Function.Injective e) : (oval e).card = q K + 2 := by
  have hi : infinityPt e ∉ univ.image (para e) := by
    intro h
    obtain ⟨t, -, ht⟩ := mem_image.mp h
    exact p_ne_i he t ht
  have hn : nucleus e ∉ insert (infinityPt e) (univ.image (para e)) := by
    intro h
    rcases mem_insert.mp h with hh | hh
    · exact n_ne_i he hh
    obtain ⟨t, -, ht⟩ := mem_image.mp hh
    exact p_ne_n he t ht
  rw [oval, card_insert_of_notMem hn, card_insert_of_notMem hi,
    card_image_of_injective _ (para_inj he), card_univ]

lemma oval_points (he : Function.Injective e) : Points (oval e) := by
  intro P hp
  rcases oval_mem.mp hp with rfl | rfl | ⟨t, rfl⟩
  · exact dnucleus he
  · exact dinf he
  · exact dpara he t

omit [Finite V] in
lemma oval_weight (he : Function.Injective e) : wt (oval e) (LinearMap.range e) = q K + 2 := by
  have ht : cut (oval e) (LinearMap.range e) = oval e := by
    apply filter_true_of_mem
    intro P hp
    rcases oval_mem.mp hp with rfl | rfl | ⟨t, rfl⟩
    · exact ray_le.mpr ⟨_, rfl⟩
    · exact ray_le.mpr ⟨_, rfl⟩
    · exact ray_le.mpr ⟨_, rfl⟩
  rw [wt, ht, oval_card he]

omit [Fintype K] [Finite V] in
lemma chord (he : Function.Injective e)
    (h : ray K (e x) ≤ para e s ⊔ para e t) :
    x.2.2 + s * t * x.1 = (s + t) * x.2.1 := by
  obtain ⟨a, b, rfl⟩ := coords_line he h
  change a * (s * s) + b * (t * t) + s * t * (a * 1 + b * 1) = (s + t) * (a * s + b * t)
  ring

omit [Finite V] in
lemma on_chord [CharP K 2] (he : Function.Injective e) (hne : s ≠ t) :
    cut (oval e) (para e s ⊔ para e t) ⊆ {para e s, para e t} := by
  intro P hp
  obtain ⟨hpO, hpL⟩ := mem_cut.mp hp
  rw [mem_insert, mem_singleton]
  rcases oval_mem.mp hpO with rfl | rfl | ⟨u, rfl⟩
  · have hc : (0 : K) + s * t * 0 = (s + t) * 1 := chord he hpL
    rw [mul_zero, zero_add, mul_one] at hc
    exact False.elim (hne (add_right_cancel (hc.symm.trans (CharTwo.add_self_eq_zero t).symm)))
  · have hc : (1 : K) + s * t * 0 = (s + t) * 0 := chord he hpL
    rw [mul_zero, mul_zero, add_zero] at hc
    exact False.elim (one_ne_zero hc)
  · have hc : u * u + s * t * 1 = (s + t) * u := chord he hpL
    have hz : (u - s) * (u - t) = 0 := by
      rw [show (u - s) * (u - t) = u * u + s * t * 1 - (s + t) * u by ring, hc, sub_self]
    rcases mul_eq_zero.mp hz with hs | ht
    · exact Or.inl (congrArg (para e) (sub_eq_zero.mp hs))
    · exact Or.inr (congrArg (para e) (sub_eq_zero.mp ht))

omit [Fintype K] [Finite V] in
lemma no_affine_inf (he : Function.Injective e) (t : K) :
    ¬para e t ≤ nucleus e ⊔ infinityPt e := by
  intro ht
  obtain ⟨a, b, hab⟩ := coords_line he ht
  have hz : a * 0 + b * 0 = (1 : K) := congrArg Prod.fst hab
  simp at hz

lemma oval_line [CharP K 2] (he : Function.Injective e) (hl : dim L = 2) :
    wt (oval e) L ≤ 2 := by
  by_cases ht : ∃ s t, para e s ≤ L ∧ para e t ≤ L ∧ s ≠ t
  · obtain ⟨s, t, hs, ht, hne⟩ := ht
    have heq := line_eq (dpara he s) (dpara he t) (fun h => hne (para_inj he h)) hl hs ht
    rw [← heq]
    exact le_trans (card_le_card (on_chord he hne)) card_le_two
  by_cases hp : ∃ t, para e t ≤ L
  · obtain ⟨t, hpt⟩ := hp
    have hlin : ∀ u, para e u ≤ L → u = t := fun u hu =>
      Classical.byContradiction fun hn => ht ⟨u, t, hu, hpt, hn⟩
    have hni : ¬(nucleus e ≤ L ∧ infinityPt e ≤ L) := by
      rintro ⟨hn, hi⟩
      have heq := line_eq (dnucleus he) (dinf he) (n_ne_i he) hl hn hi
      exact no_affine_inf he t (by rwa [heq])
    by_cases hn : nucleus e ≤ L
    · refine le_trans (card_le_card (t := {nucleus e, para e t}) ?_) card_le_two
      intro P hP
      obtain ⟨hP, hPL⟩ := mem_cut.mp hP
      rcases oval_mem.mp hP with rfl | rfl | ⟨u, rfl⟩
      · simp
      · exact False.elim (hni ⟨hn, hPL⟩)
      · simp [hlin u hPL]
    · refine le_trans (card_le_card (t := {infinityPt e, para e t}) ?_) card_le_two
      intro P hP
      obtain ⟨hP, hPL⟩ := mem_cut.mp hP
      rcases oval_mem.mp hP with rfl | rfl | ⟨u, rfl⟩
      · exact False.elim (hn hPL)
      · simp
      · simp [hlin u hPL]
  · refine le_trans (card_le_card (t := {nucleus e, infinityPt e}) ?_) card_le_two
    intro P hP
    obtain ⟨hP, hPL⟩ := mem_cut.mp hP
    rcases oval_mem.mp hP with rfl | rfl | ⟨u, rfl⟩
    · simp
    · simp
    · exact False.elim (hp ⟨u, hPL⟩)

end

section

/- An explicit copy of the coordinate plane and its cylinder. -/

def coordEmbed (K : Type) [Field K] (n : ℕ) : Triple K →ₗ[K] (Fin (n + 1) → K) where
  toFun x i := if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> first | rfl | split <;> rfl
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> first | rfl | split <;> rfl

omit [Fintype K] in
lemma coord_inj {n : ℕ} (hn : 2 < n) : Function.Injective (coordEmbed K n) := by
  rintro ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩ h
  have h₁ : x₁ = y₁ := congrFun h ⟨0, by omega⟩
  have h₂ : x₂ = y₂ := congrFun h ⟨1, by omega⟩
  have h₃ : x₃ = y₃ := congrFun h ⟨2, by omega⟩
  rw [h₁, h₂, h₃]

omit [Fintype K] [Finite V] in
lemma range_three {e : Triple K →ₗ[K] V} (he : Function.Injective e) :
    dim (LinearMap.range e) = 3 := by
  rw [dim, LinearMap.finrank_range_of_inj he]
  simp [Triple]

lemma complement_dim {H R : Submodule K V} {k : ℕ} (hc : IsCompl R H)
    (hw : dim (⊤ : Submodule K V) = k + 3) (hh : dim H = 3) : dim R = k := by
  have he := djoin R H
  rw [hc.sup_eq_top, hc.inf_eq_bot, dbot, hw, hh] at he
  omega

lemma small_example [CharP K 2] {k : ℕ} (hw : dim (⊤ : Submodule K V) = k + 3)
    (e : Triple K →ₗ[K] V) (he : Function.Injective e) :
    ∃ S : Finset (Submodule K V), EvenOn S ⊤ ∧ wt S ⊤ = q K ^ k * (q K + 2) := by
  have hh := range_three he
  have ho := arc_even (oval_points he) hh (oval_weight he) (fun _ hl _ => oval_line he hl)
  obtain ⟨R, -, hc⟩ := complement_of_span ⊤ (LinearMap.range e) (by simp)
  refine ⟨cone R (LinearMap.range e) (oval e), cone_even hc ho, ?_⟩
  rw [cone_count hc ho.1, proj_top, top_inf_eq, oval_weight he, complement_dim hc hw hh, mul_comm]

end

section

/- From the upstream words and finite sums to projective point sets. -/

variable {W H L : Submodule K V} {S : Finset (Submodule K V)}

def wordSet {W : Submodule K V} (f : PointIn W → ZMod 2) :=
  (pts W).filter fun X => ∃ P : PointIn W, P.val = X ∧ f P ≠ 0

def word (S : Finset (Submodule K V)) (W : Submodule K V) (P : PointIn W) : ZMod 2 :=
  if P.val ∈ S then 1 else 0

variable {f : PointIn W → ZMod 2}

omit [Fintype K] in
lemma word_mem {P : PointIn W} : P.val ∈ wordSet f ↔ f P ≠ 0 := by
  constructor
  · intro hp
    obtain ⟨Q, he, hq⟩ := (mem_filter.mp hp).2
    have : Q = P := Subtype.ext he
    exact this ▸ hq
  · exact fun hp => mem_filter.mpr
      ⟨pt.mpr ⟨P.property.2, P.property.1⟩, P, rfl, hp⟩

omit [Fintype K] in
lemma word_points (f : PointIn W → ZMod 2) : Points (wordSet f) :=
  fun _ hp => (pt.mp (mem_filter.mp hp).1).2

omit [Fintype K] in
lemma word_cut (hs : Points S) (W : Submodule K V) : wordSet (word S W) = cut S W := by
  ext X
  constructor
  · intro hx
    obtain ⟨P, rfl, hp⟩ := (mem_filter.mp hx).2
    have hm : P.val ∈ S := by
      by_contra hn
      exact hp (if_neg hn)
    exact mem_cut.mpr ⟨hm, P.property.2⟩
  · intro hx
    obtain ⟨hxs, hxw⟩ := mem_cut.mp hx
    let P : PointIn W := ⟨X, hs X hxs, hxw⟩
    have hp : P.val ∈ S := hxs
    have hi : word S W P ≠ 0 := by
      rw [word, if_pos hp]
      exact one_ne_zero
    exact word_mem.mpr hi

omit [Fintype K] in
lemma word_src {X : Submodule K V} (hx : X ∈ wordSet f) :
    ∃ P : PointIn W, P.val = X ∧ f P ≠ 0 := (mem_filter.mp hx).2

omit [Fintype K] in
lemma entry_count [Fintype (PointIn W)] (f : PointIn W → ZMod 2) (L : Submodule K V) :
    (univ.filter fun P : PointIn W => P.val ≤ L ∧ f P ≠ 0).card = wt (wordSet f) L := by
  refine card_bij (fun P _ => P.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
  · intro P hp
    obtain ⟨hl, hn⟩ := (mem_filter.mp hp).2
    exact mem_cut.mpr ⟨word_mem.mpr hn, hl⟩
  · intro X hx
    obtain ⟨hxS, hxL⟩ := mem_cut.mp hx
    obtain ⟨P, rfl, hp⟩ := word_src hxS
    exact ⟨P, mem_filter.mpr ⟨mem_univ _, hxL, hp⟩, rfl⟩

omit [Fintype K] in
lemma weight_eq (f : PointIn W → ZMod 2) : weight f = wt (wordSet f) W := by
  let fs := finite_spaces K V
  let ft := Fintype.ofFinite (PointIn W)
  have hw : ∀ P : PointIn W, P.val ≤ W := fun P => P.property.2
  rw [weight, Nat.card_eq_fintype_card, Fintype.card_subtype, ← entry_count]
  simp only [hw, true_and]

omit [Fintype K] in
lemma line_sum (f : PointIn W → ZMod 2) (L : Submodule K V) :
    (∑ᶠ P : PointIn W, if P.val ≤ L then f P else 0) = (wt (wordSet f) L : ZMod 2) := by
  let fs := finite_spaces K V
  let ft := Fintype.ofFinite (PointIn W)
  rw [finsum_eq_sum_of_fintype, ← entry_count, ← Finset.sum_boole]
  apply sum_congr rfl
  intro P _
  by_cases hf : f P = 0
  · simp [hf]
  · simp [binary_one hf]

omit [Fintype K] in
lemma nonzero_iff (f : PointIn W → ZMod 2) :
    (∃ P, f P ≠ 0) ↔ 0 < wt (wordSet f) W := by
  constructor
  · rintro ⟨P, hp⟩
    exact wt_pos (word_mem.mpr hp) P.property.2
  · intro hh
    obtain ⟨X, hx, -⟩ := wt_get hh
    obtain ⟨P, -, hp⟩ := (mem_filter.mp hx).2
    exact ⟨P, hp⟩

omit [Fintype K] in
lemma even_iff (f : PointIn W → ZMod 2) : IsLineOrthogonal W f ↔ EvenOn (wordSet f) W := by
  constructor
  · intro hf
    refine ⟨word_points f, ?_⟩
    intro L hl hw
    have he := hf L hl hw
    rwa [line_sum, ZMod.natCast_eq_zero_iff] at he
  · intro he L hl hw
    rw [line_sum, ZMod.natCast_eq_zero_iff]
    exact he.2 L hl hw

omit [Fintype K] in
lemma indicator_code (he : EvenOn S W) : IsLineOrthogonal W (word S W) := by
  rw [even_iff, word_cut he.1]
  refine ⟨fun X hx => he.1 X (mem_cut.mp hx).1, ?_⟩
  intro L hl hw
  rw [wt, cut_cut S hw]
  exact he.2 L hl hw

omit [Fintype K] in
lemma indicator_nonzero (hs : Points S) (hw : 0 < wt S W) : ∃ P, word S W P ≠ 0 := by
  rw [nonzero_iff, word_cut hs, wt, cut_cut S le_rfl]
  exact hw

omit [Fintype K] in
lemma indicator_weight (hs : Points S) (W : Submodule K V) : weight (word S W) = wt S W := by
  rw [weight_eq, word_cut hs, wt, cut_cut S le_rfl]

lemma indicator_min (he : EvenOn S (⊤ : Submodule K V)) (hh : dim H = 3)
    (hw : wt S H = q K + 2) : IsMinimumWord H (word S H) := by
  have he' : EvenOn S H := ⟨he.1, fun L hl _ => he.2 L hl le_top⟩
  refine ⟨indicator_code he', indicator_nonzero he.1 (by omega), ?_⟩
  intro g hg hgp
  rw [indicator_weight he.1, hw, weight_eq]
  exact plane_min ((even_iff g).mp hg).no_tangents hh ((nonzero_iff g).mp hgp)

omit [Fintype K] in
lemma compare_word (hf : IsMinimumWord W f) (he : EvenOn S W) (hw : 0 < wt S W) :
    wt (wordSet f) W ≤ wt S W := by
  rw [← weight_eq, ← indicator_weight he.1 W]
  exact hf.2.2 _ (indicator_code he) (indicator_nonzero he.1 hw)

end

section

/- A minimum word has the same value at each point and its projection. -/

lemma cylinder [CharP K 2] {k : ℕ} (hw : dim (⊤ : Submodule K V) = k + 3)
    (e : Triple K →ₗ[K] V) (he : Function.Injective e)
    {f : PointIn (⊤ : Submodule K V) → ZMod 2} (hf : IsMinimumWord ⊤ f) :
    ∃ R H : Submodule K V, dim R = k ∧ dim H = 3 ∧ IsCompl R H ∧
      ∃ g : PointIn H → ZMod 2, IsMinimumWord H g ∧
        ∀ P : PointIn (⊤ : Submodule K V),
          (P.val ≤ R → f P = 0) ∧
          (¬P.val ≤ R → ∃ Q : PointIn H, Q.val = (R ⊔ P.val) ⊓ H ∧ f P = g Q) := by
  obtain ⟨T, ht, hwt⟩ := small_example hw e he
  have hq := q_gt K
  have htp : 0 < wt T ⊤ := by rw [hwt]; positivity
  have hb := compare_word hf ht htp
  rw [hwt] at hb
  have hS := (even_iff f).mp hf.1
  have hn := hS.no_tangents
  have hp := (nonzero_iff f).mp hf.2.1
  obtain ⟨H, -, hh, hwH⟩ := small_base hn hw hb hp
  obtain ⟨R, hr, hc⟩ := complement_of_span _ _ (periods_span hn hw hb hh hwH)
  refine ⟨R, H, complement_dim hc hw hh, hh, hc, word (wordSet f) H,
    indicator_min hS hh hwH, ?_⟩
  intro P
  constructor
  · intro hP
    by_contra hne
    exact period_zero hS.1 hr P.property.1 hP (word_mem.mpr hne)
  · intro hP
    let Q : PointIn H := ⟨proj R H P.val, proj_point hc P.property.1 hP, proj_le _ _ _⟩
    refine ⟨Q, rfl, ?_⟩
    have heq : Q.val ∈ wordSet f ↔ f P ≠ 0 :=
      (translate_point hr P.property.1 hP hc).symm.trans word_mem
    by_cases hz : f P = 0
    · exact hz.trans (if_neg (mt heq.mp (not_not.mpr hz))).symm
    · exact (binary_one hz).trans (if_pos (heq.mpr hz)).symm

end

end Hyperoval
end

open Hyperoval

theorem OMA.solution : OMA.R_arxiv_2601_12451_R1.H1 := by
  intro p hev hp
  have hp2 : 2 = p := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hev)).resolve_left
    (by decide)
  subst p
  intro K _ _ _ n hn
  dsimp only
  intro f hf
  have hw : dim (⊤ : Submodule K (Fin (n + 1) → K)) = n - 2 + 3 := by
    rw [dim, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  exact cylinder hw (coordEmbed K n) (coord_inj hn) hf
