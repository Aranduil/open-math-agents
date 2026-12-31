import OMAStatements.S_two_connected_polyominoes_translations
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

-- Reduction two-connected-polyominoes-translations.R1
-- Credit: @winsid96
-- Source: Demaine and Langerman, https://arxiv.org/abs/2612.35666, p. 4

/-!
# Boundary gaps for two translational tiles

A finite request S specifies cells that must each be covered exactly once.
Copies may protrude, and cells outside S are unconstrained. Count a cell of S
once if its east or north neighbor is missing.

If n² times this boundary count is less than the area, S contains an n by n
square. Conversely a square of side 2k+1 beats the factor k. Thus arbitrarily
good ratios are equivalent to a tiling by compactness. No periodic tiling is
required.

H1 concerns the coding of integer arithmetic. H2 asks for a computable threshold above
which the ratios of feasible requests are unbounded. Under H1 the latter is also
necessary, by a search for a finite obstruction on rejected inputs.
-/

namespace OMA.R_two_connected_polyominoes_translations_R1

open OMA.S_two_connected_polyominoes_translations

variable (P Q : List Cell)

lemma area (n : ℕ) : ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).card = n * n := by
  simp [Finset.card_product, Int.card_Ico]

/-- Each boundary cell spoils at most n² candidate origins. From a remaining
origin, induction along east and north steps fills the whole square. -/
lemma square_in_patch (S : Finset Cell) (n : ℕ)
    (h : n * n * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card) :
    ∃ o : Cell, ∀ z ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)), o + z ∈ S := by
  let B := (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S)
  let D := ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n))
  let bad := (D ×ˢ B).image (fun p => p.2 - p.1)
  have few : bad.card < S.card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_product, show D.card = n * n from area n]
    exact h
  obtain ⟨o, ho, safe⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  have extend (z : Cell) (hz : z ∈ D) (hs : o + z ∈ S) :
      o + z + (1, 0) ∈ S ∧ o + z + (0, 1) ∈ S := by
    by_contra fail
    have edge : o + z ∈ B := by
      apply Finset.mem_filter.mpr
      exact ⟨hs, or_iff_not_imp_left.mpr (fun hh he => fail ⟨not_not.mp hh, he⟩)⟩
    exact safe (Finset.mem_image.mpr ⟨(z, o + z), Finset.mem_product.mpr ⟨hz, edge⟩,
      add_sub_cancel_right o z⟩)
  have fill (x y : ℕ) (hx : x < n) (hy : y < n) : o + ((x : ℤ), (y : ℤ)) ∈ S := by
    induction y with
    | zero =>
      induction x with
      | zero =>
        change o + (0 : Cell) ∈ S
        rw [add_zero]
        exact ho
      | succ x ih =>
        have hz : ((x : ℤ), ((0 : ℕ) : ℤ)) ∈ D := by
          simp only [D, Finset.mem_product, Finset.mem_Ico]
          omega
        have e := (extend _ hz (ih (by omega))).1
        simpa [add_assoc, Prod.mk_add_mk] using e
    | succ y ih =>
      have hz : ((x : ℤ), (y : ℤ)) ∈ D := by
        simp only [D, Finset.mem_product, Finset.mem_Ico]
        omega
      have e := (extend _ hz (ih (by omega))).2
      simpa [add_assoc, Prod.mk_add_mk] using e
  refine ⟨o, ?_⟩
  rintro ⟨x, y⟩ hz
  simp only [Finset.mem_product, Finset.mem_Ico] at hz
  simpa only [Int.toNat_of_nonneg hz.1.1, Int.toNat_of_nonneg hz.2.1] using
    fill x.toNat y.toNat (by omega) (by omega)

/-- Only the top row and the right column can contribute. -/
lemma perimeter (n : ℕ) :
    let S := ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n))
    (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card ≤ 2 * n := by
  intro S
  let I := Finset.Ico (0 : ℤ) n
  let row := I.image fun x => (x, (n : ℤ) - 1)
  let col := I.image fun y => ((n : ℤ) - 1, y)
  have small : I.card = n := by simp [I, Int.card_Ico]
  have inc : (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S) ⊆ row ∪ col := by
    rintro ⟨x, y⟩ h
    obtain ⟨hxy, edge⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    apply Finset.mem_union.mpr
    rcases edge with miss | miss
    · right
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      simp only [S, Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico] at miss
      simp only [Finset.mem_Ico] at hx hy
      exact Prod.ext (by dsimp; omega) rfl
    · left
      refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
      simp only [S, Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico] at miss
      simp only [Finset.mem_Ico] at hx hy
      exact Prod.ext rfl (by dsimp; omega)
  have hr : row.card ≤ n := Finset.card_image_le.trans small.le
  have hc : col.card ≤ n := Finset.card_image_le.trans small.le
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le row col).trans
    (by omega))

lemma good_square (k : ℕ) :
    let n := 2 * k + 1
    let S := ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n))
    k * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card := by
  intro n S
  have hp := perimeter n
  change (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card ≤ 2 * n at hp
  calc
    _ ≤ k * (2 * n) := Nat.mul_le_mul_left _ hp
    _ = (2 * k) * n := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
    _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = S.card := (area n).symm

/-- For a placement and a requested cell the local tile coordinate is forced. -/
lemma origin_iff :
    Tiles2 P Q ↔ ∃ T : Bool × Cell → Prop, ∀ c : Cell,
      ∃! t : Bool × Cell, T t ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  constructor
  · rintro ⟨T, all⟩
    refine ⟨T, fun c => ?_⟩
    obtain ⟨t, p, ht, hp, e, unique⟩ := all c
    have diff : c - t.2 = p := sub_eq_iff_eq_add.mpr e.symm
    refine ⟨t, ⟨ht, by rw [diff]; exact hp⟩, ?_⟩
    rintro u ⟨hu, h⟩
    exact unique u _ hu h (sub_add_cancel c u.2)
  · rintro ⟨T, all⟩
    refine ⟨T, fun c => ?_⟩
    obtain ⟨t, ⟨ht, hp⟩, unique⟩ := all c
    refine ⟨t, c - t.2, ht, hp, sub_add_cancel c t.2, ?_⟩
    intro u p hu h e
    have diff : c - u.2 = p := sub_eq_iff_eq_add.mpr e.symm
    exact unique u ⟨hu, by rw [diff]; exact h⟩

/-- Only finitely many placements can cover one cell, even with negative
coordinates or when the lists are equal. -/
lemma choices (c : Cell) :
    ∃ s : Finset (Bool × Cell), ∀ t : Bool × Cell,
      t ∈ s ↔ c - t.2 ∈ (bif t.1 then P else Q) := by
  let build (b : Bool) (p : Cell) := (b, c - p)
  refine ⟨P.toFinset.image (build true) ∪ Q.toFinset.image (build false), ?_⟩
  rintro ⟨b, a⟩
  have iv (p : Cell) : c - p = a ↔ p = c - a := by
    constructor
    · intro h
      rw [← h, sub_sub_cancel]
    · intro h
      rw [h, sub_sub_cancel]
  cases b <;> simp [Finset.mem_image, build, iv]

lemma closed_choice (s : Finset (Bool × Cell)) :
    IsClosed {f : (Bool × Cell) → Bool | ∃! t, f t = true ∧ t ∈ s} := by
  let E (t : Bool × Cell) := ⋂ u ∈ s, {f : (Bool × Cell) → Bool | f u = decide (u = t)}
  have iff' (f : (Bool × Cell) → Bool) :
      (∃! t, f t = true ∧ t ∈ s) ↔ ∃ t ∈ s, ∀ u ∈ s, f u = decide (u = t) := by
    constructor
    · rintro ⟨t, ⟨ht, hs⟩, uniq⟩
      refine ⟨t, hs, fun u hu => ?_⟩
      by_cases eq : u = t
      · simp [eq, ht]
      have neg : f u ≠ true := fun h => eq (uniq u ⟨h, hu⟩)
      simp [eq, Bool.eq_false_iff.mpr neg]
    · rintro ⟨t, ht, h⟩
      refine ⟨t, ⟨by simpa using h t ht, ht⟩, ?_⟩
      rintro u ⟨hu, hs⟩
      simpa [h u hs] using hu
  have same : {f : (Bool × Cell) → Bool | ∃! t, f t = true ∧ t ∈ s} = ⋃ t ∈ s, E t := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, E, exists_prop]
    exact iff' f
  rw [same]
  exact s.finite_toSet.isClosed_biUnion (fun t _ => isClosed_iInter fun u =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const)

/-- Compactness applies to the coordinates of the placement indicators.
A placement not needed by a request can be discarded. -/
lemma all_patches :
    Tiles2 P Q ↔ ∀ S : Finset Cell, ∃ T : Finset (Bool × Cell), ∀ c ∈ S,
      ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  classical
  rw [origin_iff]
  choose opts lookup using choices P Q
  constructor
  · rintro ⟨T, ok⟩ S
    refine ⟨(S.biUnion opts).filter T, fun c hc => ?_⟩
    obtain ⟨t, ⟨ht, ht'⟩, unique⟩ := ok c
    refine ⟨t, ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨c, hc, (lookup c t).mpr ht'⟩, ht⟩, ht'⟩, ?_⟩
    rintro u ⟨hu, hu'⟩
    exact unique u ⟨(Finset.mem_filter.mp hu).2, hu'⟩
  intro patch
  let E (c : Cell) := {f : (Bool × Cell) → Bool | ∃! t, f t = true ∧ t ∈ opts c}
  have finite (S : Finset Cell) : (⋂ c ∈ S, E c).Nonempty := by
    obtain ⟨T, ht⟩ := patch S
    refine ⟨fun u => decide (u ∈ T), ?_⟩
    simp only [Set.mem_iInter, E, Set.mem_ofPred_eq, decide_eq_true_eq, lookup]
    exact ht
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty (t := E)
    (fun c => closed_choice (opts c)) finite
  refine ⟨fun u => f u = true, fun c => ?_⟩
  have h := Set.mem_iInter.mp hf c
  simpa only [E, Set.mem_ofPred_eq, lookup] using h

/-- Pull an assignment back along an inclusion up to translation. -/
lemma pull (S R : Finset Cell) (o : Cell) (inc : ∀ z ∈ S, z + o ∈ R)
    (h : ∃ T : Finset (Bool × Cell), ∀ c ∈ R,
      ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q)) :
    ∃ T : Finset (Bool × Cell), ∀ c ∈ S,
      ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  obtain ⟨T, ht⟩ := h
  let move (t : Bool × Cell) := (t.1, t.2 - o)
  refine ⟨T.image move, fun c hc => ?_⟩
  obtain ⟨t, ⟨ht, hp⟩, uniq⟩ := ht _ (inc c hc)
  refine ⟨move t, ⟨Finset.mem_image_of_mem move ht, ?_⟩, ?_⟩
  · simpa only [move, sub_sub_eq_add_sub] using hp
  rintro u ⟨hu, hc'⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact congrArg move (uniq v ⟨hv, by simpa only [move, sub_sub_eq_add_sub] using hc'⟩)

lemma squares_iff :
    Tiles2 P Q ↔ ∀ n : ℕ,
      ∃ T : Finset (Bool × Cell), ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
        ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  rw [all_patches]
  constructor
  · exact fun patches _ => patches _
  intro sq S
  obtain ⟨m, bound⟩ := (S.image fun z => z.1.natAbs + z.2.natAbs).exists_le
  refine pull P Q S _ ((m : ℤ), (m : ℤ)) ?_ (sq (2 * m + 1))
  rintro ⟨x, y⟩ h
  have le : x.natAbs + y.natAbs ≤ m := bound _ (Finset.mem_image_of_mem _ h)
  simp only [Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico]
  omega

lemma extract_square (n : ℕ)
    (h : ∃ S : Finset Cell,
        n * n * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card ∧
      ∃ T : Finset (Bool × Cell), ∀ c ∈ S,
        ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q)) :
    ∃ T : Finset (Bool × Cell), ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
      ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  obtain ⟨S, hs, ht⟩ := h
  obtain ⟨o, ho⟩ := square_in_patch S n hs
  exact pull P Q _ S o (fun z hz => by rw [add_comm]; exact ho z hz) ht

lemma unbounded_iff :
    Tiles2 P Q ↔ ∀ k : ℕ,
      ∃ S : Finset Cell, k * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card ∧
        ∃ T : Finset (Bool × Cell), ∀ c ∈ S,
          ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then P else Q) := by
  constructor
  · intro tile k
    let n := 2 * k + 1
    exact ⟨((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
      good_square k, (squares_iff P Q).mp tile n⟩
  · intro unbounded
    exact (squares_iff P Q).mpr (fun n => extract_square P Q n (unbounded (n * n)))

section FiniteSearch

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- List-based power set, including the empty candidate. -/
lemma enumerate : Primrec (@List.sublists' α) := by
  have h : Primrec (fun l : List α =>
      l.foldr (fun a r => r ++ (r : List (List α)).map (List.cons a)) [[]]) := by
    refine Primrec.list_foldr (f := @id (List α))
      (g := fun _ => ([[]] : List (List α)))
      (h := fun _ (p : α × List (List α)) => p.2 ++ p.2.map (List.cons p.1))
      Primrec.id (Primrec.const _) ?_
    exact Primrec.to₂ (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (g := fun (p : List α × α × List (List α)) x => p.2.1 :: x)
        (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd).to₂))
  apply h.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, List.sublists'_cons, ih]

lemma bounded_ex {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun a => ∃ b ∈ f a, p a b := by
  have h : PrimrecRel (fun b a => p a b) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact h.exists_mem_list.comp hf Primrec.id

lemma bounded_all {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun a => ∀ b ∈ f a, p a b := by
  have h : PrimrecRel (fun b a => p a b) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact h.forall_mem_list.comp hf Primrec.id

lemma member {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ∈ g a := by
  have h := bounded_ex (p := fun a b => b = f a) hg
    (Primrec.eq.comp Primrec.snd (hf.comp Primrec.fst))
  exact h.of_eq (by simp)

/-- A list of clauses is feasible if one can choose labels so each clause
contains exactly one chosen label. Repetitions do not change the answer. -/
lemma exact_cover :
    PrimrecPred (fun rows : List (List α) =>
      ∃ T : Finset α, ∀ R ∈ rows, ∃! t, t ∈ T ∧ t ∈ R) := by
  classical
  have h : PrimrecPred (fun rows : List (List α) =>
      ∃ L ∈ rows.flatten.sublists', ∀ R ∈ rows, ∃ x ∈ R,
        x ∈ L ∧ ∀ y ∈ R, ¬ y ∈ L ∨ y = x) := by
    refine bounded_ex (enumerate.comp Primrec.list_flatten) ?_
    refine bounded_all Primrec.fst ?_
    refine bounded_ex Primrec.snd ?_
    refine PrimrecPred.and (member Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) ?_
    refine bounded_all (Primrec.snd.comp Primrec.fst) ?_
    exact PrimrecPred.or (PrimrecPred.not (member Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  apply h.of_eq
  intro rows
  constructor
  · rintro ⟨L, _, good⟩
    refine ⟨L.toFinset, fun R hR => ?_⟩
    obtain ⟨t, ht, hl, unique⟩ := good R hR
    refine ⟨t, ⟨List.mem_toFinset.mpr hl, ht⟩, ?_⟩
    rintro u ⟨hu, h⟩
    exact (unique u h).resolve_left (by exact not_not.mpr (List.mem_toFinset.mp hu))
  · rintro ⟨T, good⟩
    let L := rows.flatten.filter (fun t => decide (t ∈ T))
    refine ⟨L, List.mem_sublists'.mpr (List.filter_sublist), fun R hR => ?_⟩
    obtain ⟨t, ⟨ht, hr⟩, unique⟩ := good R hR
    refine ⟨t, hr, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨R, hR, hr⟩,
      decide_eq_true ht⟩, ?_⟩
    intro u hu
    exact or_iff_not_imp_left.mpr fun h =>
      unique u ⟨of_decide_eq_true (List.mem_filter.mp (not_not.mp h)).2, hu⟩

end FiniteSearch

/-- Coding the signed grid coordinates used by the finite search. -/
def H1 : Prop :=
  Primrec (fun n : ℕ => (n : ℤ)) ∧ Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) ∧
    Primrec Int.natAbs

lemma finite_search (ops : H1) :
    PrimrecPred (fun x : (List Cell × List Cell) × ℕ =>
      let n := x.2
      ∃ T : Finset (Bool × Cell), ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
        ∃! t : Bool × Cell, t ∈ T ∧ c - t.2 ∈ (bif t.1 then x.1.1 else x.1.2)) := by
  obtain ⟨cast, sub, _⟩ := ops
  have diff : Primrec₂ ((· - ·) : Cell → Cell → Cell) := by
    exact (sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  let box (n : ℕ) := (List.range n).flatMap fun (i : ℕ) =>
    (List.range n).map fun (j : ℕ) => ((i : ℤ), (j : ℤ))
  have make : Primrec box := by
    refine Primrec.list_flatMap (f := List.range)
      (g := fun n (i : ℕ) => (List.range n).map fun (j : ℕ) => ((i : ℤ), (j : ℤ)))
      Primrec.list_range ?_
    exact Primrec.list_map (g := fun (p : ℕ × ℕ) (j : ℕ) => ((p.2 : ℤ), (j : ℤ)))
      (Primrec.list_range.comp Primrec.fst)
      ((cast.comp (Primrec.snd.comp Primrec.fst)).pair (cast.comp Primrec.snd))
  have in_box (n : ℕ) (c : Cell) :
      c ∈ box n ↔ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)) := by
    simp only [box, List.mem_flatMap, List.mem_range, List.mem_map,
      Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      dsimp
      omega
    · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
      exact ⟨c.1.toNat, by omega, c.2.toNat, by omega, Prod.ext
        (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)⟩
  let row (G : List Cell × List Cell) (c : Cell) :=
    G.1.map (fun p => (true, c - p)) ++ G.2.map (fun p => (false, c - p))
  have covers (G : List Cell × List Cell) (c : Cell) (t : Bool × Cell) :
      t ∈ row G c ↔ c - t.2 ∈ (bif t.1 then G.1 else G.2) := by
    obtain ⟨b, a⟩ := t
    have iv (p : Cell) : c - p = a ↔ p = c - a := by
      constructor
      · intro h
        rw [← h, sub_sub_cancel]
      · intro h
        rw [h, sub_sub_cancel]
    cases b <;> simp [row, iv]
  have mkrow : Primrec₂ row := by
    have side (b : Bool) (f : List Cell × List Cell → List Cell) (hf : Primrec f) :
        Primrec (fun x : (List Cell × List Cell) × Cell =>
          (f x.1).map fun p => (b, x.2 - p)) := by
      exact Primrec.list_map (g := fun x p => (b, x.2 - p)) (hf.comp Primrec.fst)
        ((Primrec.const b).pair (diff.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    exact Primrec.list_append.comp (side true _ Primrec.fst) (side false _ Primrec.snd)
  have rows : Primrec (fun x : (List Cell × List Cell) × ℕ => (box x.2).map (row x.1)) :=
    Primrec.list_map (g := fun x c => row x.1 c) (make.comp Primrec.snd)
      (mkrow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine (exact_cover.comp rows).of_eq ?_
  intro x
  simp only [List.forall_mem_map, in_box, covers]

/-- Connectivity can be tested by ruling out a nonempty proper subset of
the list closed under the four neighbor steps. -/
lemma cut_test :
    Connected P ↔ P ≠ [] ∧ ∀ L ∈ P.sublists', L = [] ∨
      (∀ q ∈ P, q ∈ L) ∨ ∃ x ∈ L, ∃ y ∈ P, adj x y ∧ y ∉ L := by
  classical
  constructor
  · rintro ⟨ne, path⟩
    refine ⟨ne, fun L sub => ?_⟩
    by_cases empty : L = []
    · exact Or.inl empty
    right
    by_cases exits : ∃ x ∈ L, ∃ y ∈ P, adj x y ∧ y ∉ L
    · exact Or.inr exits
    left
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L empty
    have closed (u v : Cell) (h : Reach P u v) : u ∈ L → v ∈ L := by
      induction h with
      | refl => exact id
      | @tail q v _ e hv ih =>
        intro hu
        by_contra miss
        exact exits ⟨q, ih hu, v, hv, e, miss⟩
    exact fun q hq => closed _ _ (path p ((List.mem_sublists'.mp sub).subset hp) q hq) hp
  · rintro ⟨ne, test⟩
    refine ⟨ne, fun p hp q hq => ?_⟩
    let L := P.filter (fun y => decide (Reach P p y))
    have hl : p ∈ L := List.mem_filter.mpr ⟨hp, decide_eq_true (Reach.refl hp)⟩
    rcases test L (List.mem_sublists'.mpr List.filter_sublist) with emp | full | edge
    · simp [emp] at hl
    · exact of_decide_eq_true (List.mem_filter.mp (full q hq)).2
    · obtain ⟨x, hx, y, hy, e, miss⟩ := edge
      have h : Reach P p x := of_decide_eq_true (List.mem_filter.mp hx).2
      exact (miss (List.mem_filter.mpr ⟨hy, decide_eq_true (Reach.tail h e hy)⟩)).elim

lemma connected_test (ops : H1) : PrimrecPred Connected := by
  obtain ⟨_, sub, abs⟩ := ops
  have near : PrimrecRel adj := by
    exact Primrec.eq.comp (Primrec.nat_add.comp
      (abs.comp (sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
      (abs.comp (sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
      (Primrec.const 1)
  have p : PrimrecPred (fun X : List Cell => X ≠ [] ∧ ∀ L ∈ X.sublists', L = [] ∨
      (∀ q ∈ X, q ∈ L) ∨ ∃ x ∈ L, ∃ y ∈ X, adj x y ∧ y ∉ L) := by
    refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp Primrec.id (Primrec.const []))) ?_
    refine bounded_all enumerate ?_
    refine PrimrecPred.or (Primrec.eq.comp Primrec.snd (Primrec.const [])) ?_
    refine PrimrecPred.or (bounded_all Primrec.fst ?_) ?_
    · exact member Primrec.snd (Primrec.snd.comp Primrec.fst)
    · refine bounded_ex Primrec.snd ?_
      refine bounded_ex (Primrec.fst.comp Primrec.fst) ?_
      exact PrimrecPred.and (near.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (PrimrecPred.not (member Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  exact p.of_eq (fun X => (cut_test X).symm)

lemma nodup_test : PrimrecPred (@List.Nodup Cell) := by
  let check (l : List Cell) := List.recOn (motive := fun _ => Bool) l true
    (fun x xs b => decide (x ∉ xs) && b)
  have run : Primrec check := by
    refine Primrec.list_rec (f := @id (List Cell)) (g := fun _ => true)
      (h := fun _ (p : Cell × List Cell × Bool) => decide (p.1 ∉ p.2.1) && p.2.2)
      Primrec.id (Primrec.const true) ?_
    have fresh : PrimrecPred (fun p : List Cell × Cell × List Cell × Bool =>
        p.2.1 ∉ p.2.2.1) :=
      (member (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).not
    exact Primrec.and.comp fresh.decide (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.eq.comp run (Primrec.const true)).of_eq ?_
  intro l
  induction l with
  | nil => simp [check]
  | cons a l ih =>
    change (decide (a ∉ l) && check l) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih, List.nodup_cons]

/-- Effective gap for finite requests. Among connected inputs, beating the
computed factor just once forces the ability to beat every factor. -/
def H2 : Prop :=
  ∃ f : List Cell × List Cell → ℕ, Computable f ∧
    ∀ c : List Cell × List Cell,
      c.1.Nodup → c.2.Nodup → Connected c.1 → Connected c.2 →
      (∃ S : Finset Cell,
        f c * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card ∧
        ∃ T : Finset (Bool × Cell), ∀ z ∈ S,
          ∃! t : Bool × Cell, t ∈ T ∧ z - t.2 ∈ (bif t.1 then c.1 else c.2)) →
      ∀ k : ℕ, ∃ S : Finset Cell,
        k * (S.filter fun c => c + (1, 0) ∉ S ∨ c + (0, 1) ∉ S).card < S.card ∧
        ∃ T : Finset (Bool × Cell), ∀ z ∈ S,
          ∃! t : Bool × Cell, t ∈ T ∧ z - t.2 ∈ (bif t.1 then c.1 else c.2)

lemma valid_test (ops : H1) :
    PrimrecPred (fun c : List Cell × List Cell =>
      c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2) := by
  have conn := connected_test ops
  exact (nodup_test.comp Primrec.fst).and ((nodup_test.comp Primrec.snd).and
    ((conn.comp Primrec.fst).and (conn.comp Primrec.snd)))

lemma test_at (ops : H1) (f : List Cell × List Cell → ℕ) (hf : Computable f) :
    ComputablePred (fun c : List Cell × List Cell =>
      (c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2) ∧
      (let n := f c
       ∃ T : Finset (Bool × Cell), ∀ z ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
         ∃! t : Bool × Cell, t ∈ T ∧ z - t.2 ∈ (bif t.1 then c.1 else c.2))) := by
  have checks := ((valid_test ops).comp Primrec.fst).and (finite_search ops)
  obtain ⟨g, hg, e⟩ := ComputablePred.computable_iff.mp checks.computablePred
  exact ComputablePred.computable_iff.mpr
    ⟨_, hg.comp (Computable.id.pair hf),
      funext fun c => congrFun e (c, f c)⟩

/-- Conversely, if tileability is decidable then a computable threshold
exists. On a negative input find a failing square of side n. Its area n²
is an upper bound for the feasible area-to-boundary ratios. -/
lemma necessary (ops : H1)
    (dec : (ComputablePred fun c : List Cell × List Cell =>
      c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2 ∧ Tiles2 c.1 c.2)) : H2 := by
  classical
  let yes (c : List Cell × List Cell) :=
    c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2 ∧ Tiles2 c.1 c.2
  let test (c : List Cell × List Cell) (n : ℕ) :=
    (c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2) ∧
    (∃ T : Finset (Bool × Cell), ∀ z ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
       ∃! t : Bool × Cell, t ∈ T ∧ z - t.2 ∈ (bif t.1 then c.1 else c.2))
  let stop (c : List Cell × List Cell) (n : ℕ) := yes c ∨ ¬ test c n
  have ct : ComputablePred (fun x : (List Cell × List Cell) × ℕ => test x.1 x.2) :=
    (((valid_test ops).comp Primrec.fst).and (finite_search ops)).computablePred
  have check : ComputablePred (fun x : (List Cell × List Cell) × ℕ => stop x.1 x.2) := by
    have pos : ComputablePred yes := dec
    obtain ⟨g, hg, eg⟩ := ComputablePred.computable_iff.mp pos
    obtain ⟨h, hh, eh⟩ := ComputablePred.computable_iff.mp ct.not
    refine ComputablePred.computable_iff.mpr
      ⟨_, Primrec.or.to_comp.comp (hg.comp Computable.fst) hh, ?_⟩
    funext x
    apply propext
    change (yes x.1 ∨ ¬ test x.1 x.2) ↔ (g x.1 || h x) = true
    rw [congrFun eg x.1, show (¬ test x.1 x.2) = (h x = true) from congrFun eh x]
    simp only [Bool.or_eq_true]
  have total (c : List Cell × List Cell) : ∃ n, stop c n := by
    by_contra bad
    have pass (n : ℕ) : test c n :=
      Classical.byContradiction fun fail => bad ⟨n, Or.inr fail⟩
    obtain ⟨hp, hq, cp, cq⟩ := (pass 0).1
    have tile := (squares_iff c.1 c.2).mpr (fun n => (pass n).2)
    exact bad ⟨0, Or.inl ⟨hp, hq, cp, cq, tile⟩⟩
  let side (c : List Cell × List Cell) := Nat.find (total c)
  have hc : Computable side := Computable.find (P := stop) check total
  refine ⟨fun c => side c * side c, Primrec.nat_mul.to_comp.comp hc hc, ?_⟩
  intro c hp hq cp cq good
  have pass : test c (side c) :=
    ⟨⟨hp, hq, cp, cq⟩, extract_square c.1 c.2 _ good⟩
  have hit : stop c (side c) := Nat.find_spec (total c)
  have hy : yes c := Or.resolve_right hit (not_not.mpr pass)
  exact (unbounded_iff c.1 c.2).mp hy.2.2.2.2

theorem main : H1 → H2 → type_of% @OMA.S_two_connected_polyominoes_translations.main := by
  rintro ops ⟨f, hf, gap⟩
  have side : Computable (fun c => 2 * f c + 1) :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hf)
  refine (test_at ops _ side).of_eq ?_
  intro c
  constructor
  · rintro ⟨⟨hp, hq, cp, cq⟩, square⟩
    refine ⟨hp, hq, cp, cq, (unbounded_iff c.1 c.2).mpr ?_⟩
    exact gap c hp hq cp cq ⟨_, good_square (f c), square⟩
  · rintro ⟨hp, hq, cp, cq, tile⟩
    exact ⟨⟨hp, hq, cp, cq⟩, (squares_iff c.1 c.2).mp tile _⟩

end OMA.R_two_connected_polyominoes_translations_R1
