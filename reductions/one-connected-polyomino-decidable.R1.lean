import OMAStatements.S_one_connected_polyomino_decidable
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Ring

-- Reduction one-connected-polyomino-decidable.R1
-- Credit: @winsid96
-- Source: Demaine and Langerman, https://arxiv.org/abs/2612.35666, p. 4
-- Placement compactness, sublist search and cuts adapted from @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420710

/-!
# From finite packings to a tiling with all eight grid symmetries

A local test covers a square exactly once and ignores everything outside.
A packing uses only disjoint whole tiles inside its box. It may leave holes.
At scale k we ask for a packing in a box of side m+k with k² times the number
of uncovered cells strictly below m², for some m. Each hole can spoil at most
k² origins of a k-square. Conversely cropping a local test costs only a strip.

H1 is a finite obstruction for tiles enclosing a pocket. H2 asks for an
effective scale beyond which a packing can always be improved by one scale
on tiles without pockets. The latter is necessary for decidability as well.
-/

namespace OMA.R_one_connected_polyomino_decidable_R1

open OMA.S_one_connected_polyomino_decidable

variable (P : List Cell)

/-! ## Local covers and compactness -/

lemma area (n : ℕ) : ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).card = n * n := by
  simp [Finset.card_product, Int.card_Ico]

/-- Exclude every origin that could put a hole at a local coordinate. -/
lemma avoid_holes (H : Finset Cell) (k m : ℕ) (few : k * k * H.card < m * m) :
    ∃ o ∈ ((Finset.Ico (0 : ℤ) m) ×ˢ (Finset.Ico (0 : ℤ) m)),
      ∀ z ∈ ((Finset.Ico (0 : ℤ) k) ×ˢ (Finset.Ico (0 : ℤ) k)), o + z ∉ H := by
  let D := ((Finset.Ico (0 : ℤ) k) ×ˢ (Finset.Ico (0 : ℤ) k))
  let bad := (D ×ˢ H).image (fun p => p.2 - p.1)
  have lt : bad.card < ((Finset.Ico (0 : ℤ) m) ×ˢ (Finset.Ico (0 : ℤ) m)).card := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_product, show D.card = k * k from area k, area m]
    exact few
  obtain ⟨o, ho, good⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨o, ho, fun z hz h => good ?_⟩
  exact Finset.mem_image.mpr ⟨(z, o + z), Finset.mem_product.mpr ⟨hz, h⟩,
    add_sub_cancel_right o z⟩

lemma origin_iff :
    Tiles P ↔ ∃ T : Fin 8 × Cell → Prop, ∀ c : Cell,
      ∃! t : Fin 8 × Cell, T t ∧ c - t.2 ∈ P.map (sym t.1) := by
  constructor
  · rintro ⟨T, all⟩
    refine ⟨T, fun c => ?_⟩
    obtain ⟨t, p, ht, hp, e, unique⟩ := all c
    have diff : c - t.2 = sym t.1 p := sub_eq_iff_eq_add.mpr e.symm
    refine ⟨t, ⟨ht, List.mem_map.mpr ⟨p, hp, diff.symm⟩⟩, ?_⟩
    rintro u ⟨hu, h⟩
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
    exact unique u q hu hq (sub_eq_iff_eq_add.mp eq.symm).symm
  · rintro ⟨T, all⟩
    refine ⟨T, fun c => ?_⟩
    obtain ⟨t, ⟨ht, hp⟩, unique⟩ := all c
    obtain ⟨p, h, e⟩ := List.mem_map.mp hp
    refine ⟨t, p, ht, h, (sub_eq_iff_eq_add.mp e.symm).symm, ?_⟩
    intro u q hu hq eq
    have diff : c - u.2 = sym u.1 q := sub_eq_iff_eq_add.mpr eq.symm
    exact unique u ⟨hu, List.mem_map.mpr ⟨q, hq, diff.symm⟩⟩

lemma offset (c p a : Cell) : c - p = a ↔ p = c - a := by
  constructor
  · intro h
    rw [← h, sub_sub_cancel]
  · intro h
    rw [h, sub_sub_cancel]

lemma choices (c : Cell) :
    ∃ s : Finset (Fin 8 × Cell), ∀ t : Fin 8 × Cell,
      t ∈ s ↔ c - t.2 ∈ P.map (sym t.1) := by
  let row (b : Fin 8) := P.toFinset.image (fun p => (b, c - sym b p))
  refine ⟨Finset.univ.biUnion row, ?_⟩
  rintro ⟨b, a⟩
  simp [row, Finset.mem_image, offset]

lemma closed_choice (s : Finset (Fin 8 × Cell)) :
    IsClosed {f : (Fin 8 × Cell) → Bool | ∃! t, f t = true ∧ t ∈ s} := by
  let E (t : Fin 8 × Cell) := ⋂ u ∈ s, {f : (Fin 8 × Cell) → Bool | f u = decide (u = t)}
  have iff' (f : (Fin 8 × Cell) → Bool) :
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
  have same : {f : (Fin 8 × Cell) → Bool | ∃! t, f t = true ∧ t ∈ s} = ⋃ t ∈ s, E t := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, E, exists_prop]
    exact iff' f
  rw [same]
  exact s.finite_toSet.isClosed_biUnion (fun t _ => isClosed_iInter fun u =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const)

/-- Compactness applies to the coordinates of the placement indicators.
A placement not needed by a request can be discarded. -/
lemma all_patches :
    Tiles P ↔ ∀ S : Finset Cell, ∃ T : Finset (Fin 8 × Cell), ∀ c ∈ S,
      ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1) := by
  classical
  rw [origin_iff]
  choose opts lookup using choices P
  constructor
  · rintro ⟨T, ok⟩ S
    refine ⟨(S.biUnion opts).filter T, fun c hc => ?_⟩
    obtain ⟨t, ⟨ht, ht'⟩, unique⟩ := ok c
    refine ⟨t, ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨c, hc, (lookup c t).mpr ht'⟩, ht⟩, ht'⟩, ?_⟩
    rintro u ⟨hu, hu'⟩
    exact unique u ⟨(Finset.mem_filter.mp hu).2, hu'⟩
  intro patch
  let E (c : Cell) := {f : (Fin 8 × Cell) → Bool | ∃! t, f t = true ∧ t ∈ opts c}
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
    (h : ∃ T : Finset (Fin 8 × Cell), ∀ c ∈ R,
      ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) :
    ∃ T : Finset (Fin 8 × Cell), ∀ c ∈ S,
      ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1) := by
  obtain ⟨T, ht⟩ := h
  let move (t : Fin 8 × Cell) := (t.1, t.2 - o)
  refine ⟨T.image move, fun c hc => ?_⟩
  obtain ⟨t, ⟨ht, hp⟩, uniq⟩ := ht _ (inc c hc)
  refine ⟨move t, ⟨Finset.mem_image_of_mem move ht, ?_⟩, ?_⟩
  · simpa only [move, sub_sub_eq_add_sub] using hp
  rintro u ⟨hu, hc'⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact congrArg move (uniq v ⟨hv, by simpa only [move, sub_sub_eq_add_sub] using hc'⟩)

lemma squares_iff :
    Tiles P ↔ ∀ n : ℕ,
      ∃ T : Finset (Fin 8 × Cell), ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
        ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1) := by
  rw [all_patches]
  constructor
  · exact fun patches _ => patches _
  intro sq S
  obtain ⟨m, bound⟩ := (S.image fun z => z.1.natAbs + z.2.natAbs).exists_le
  refine pull P S _ ((m : ℤ), (m : ℤ)) ?_ (sq (2 * m + 1))
  rintro ⟨x, y⟩ h
  have le : x.natAbs + y.natAbs ≤ m := bound _ (Finset.mem_image_of_mem _ h)
  simp only [Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico]
  omega

lemma smaller (a b : ℕ) (le : a ≤ b)
    (h : ∃ T : Finset (Fin 8 × Cell),
       ∀ c ∈ ((Finset.Ico (0 : ℤ) b) ×ˢ (Finset.Ico (0 : ℤ) b)),
         ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) :
    ∃ T : Finset (Fin 8 × Cell),
      ∀ c ∈ ((Finset.Ico (0 : ℤ) a) ×ˢ (Finset.Ico (0 : ℤ) a)),
        ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1) := by
  obtain ⟨T, ok⟩ := h
  refine ⟨T, fun c hc => ok c ?_⟩
  simp only [Finset.mem_product, Finset.mem_Ico] at hc ⊢
  omega

/-! ## Extracting exact squares and cropping to whole tiles -/

lemma extract (k : ℕ)
    (good : ∃ m : ℕ, ∃ H : Finset Cell, ∃ T : Finset (Fin 8 × Cell),
          k * k * H.card < m * m ∧
          (∀ t ∈ T, ∀ p ∈ P.map (sym t.1),
            p + t.2 ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ)))) ∧
          ∀ c ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ))),
            (∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) ∨
            (c ∈ H ∧ ∀ t ∈ T, c - t.2 ∉ P.map (sym t.1))) :
    ∃ T : Finset (Fin 8 × Cell),
      ∀ c ∈ ((Finset.Ico (0 : ℤ) k) ×ˢ (Finset.Ico (0 : ℤ) k)),
        ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1) := by
  obtain ⟨m, H, T, few, _, cover⟩ := good
  obtain ⟨o, ho, clean⟩ := avoid_holes H k m few
  let S := ((Finset.Ico (0 : ℤ) k) ×ˢ (Finset.Ico (0 : ℤ) k))
  refine pull P S (S.image (fun z => o + z)) o ?_ ⟨T, ?_⟩
  · intro z hz
    rw [add_comm]
    exact Finset.mem_image_of_mem _ hz
  intro c hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  refine (cover _ ?_).resolve_right (fun h => clean z hz h.1)
  rcases o with ⟨a, b⟩
  rcases z with ⟨x, y⟩
  simp only [S, Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico] at ho hz ⊢
  omega

/-- At most n by d on each of two sides, plus a corner of side d. -/
lemma strip_budget (k d n m h : ℕ)
    (hn : n = k * k * (3 * d) + d + 1) (hm : n ≤ m)
    (count : h + n * n = (n + d) * (n + d)) : k * k * h < m * m := by
  have hd : d ≤ n := by omega
  have border : h ≤ 3 * d * n := by
    have e : (n + d) * (n + d) = n * n + 2 * d * n + d * d := by ring
    have r : 3 * d * n = 2 * d * n + d * n := by ring
    have hs := Nat.mul_le_mul_left d hd
    omega
  calc
    _ ≤ k * k * (3 * d * n) := Nat.mul_le_mul_left _ border
    _ = k * k * (3 * d) * n := by rw [Nat.mul_assoc (k * k)]
    _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ m * m := Nat.mul_le_mul hm hm

/-- Coordinate bound valid for every orientation, including reflections. -/
lemma radius_bound (s : Fin 8) (z : Cell) (hz : z ∈ P.map (sym s)) :
    z.1.natAbs + z.2.natAbs ≤ P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  have eq : (sym s p).1.natAbs + (sym s p).2.natAbs = p.1.natAbs + p.2.natAbs := by
    simp only [sym]
    split_ifs <;> simp [Nat.add_comm]
  rw [eq]
  clear hz
  induction P with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- Discard protruding copies. Every cell at distance at least 2r from
each edge keeps its covering tile. H is an upper bound on the uncovered set. -/
lemma crop (k r d n : ℕ)
    (hr : r = P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0)
    (hd : d = 4 * r + k) (hn : n = k * k * (3 * d) + d + 1)
    (full : ∃ T : Finset (Fin 8 × Cell),
          ∀ c ∈ ((Finset.Ico (0 : ℤ) (n + d : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (n + d : ℕ))),
            ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) :
    ∃ m : ℕ, ∃ H : Finset Cell, ∃ T : Finset (Fin 8 × Cell),
      k * k * H.card < m * m ∧
      (∀ t ∈ T, ∀ p ∈ P.map (sym t.1),
        p + t.2 ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ)))) ∧
      ∀ c ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ))),
        (∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) ∨
        (c ∈ H ∧ ∀ t ∈ T, c - t.2 ∉ P.map (sym t.1)) := by
  classical
  obtain ⟨T, exactOn⟩ := full
  let m := n + 4 * r
  let B := ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ)))
  let I := ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n))
  let shift (z : Cell) := z + (((2 * r : ℕ) : ℤ), ((2 * r : ℕ) : ℤ))
  let inner := I.image shift
  have shift_inj : Function.Injective shift := fun _ _ eq => add_right_cancel eq
  have sub : inner ⊆ B := by
    intro c hc
    obtain ⟨⟨x, y⟩, h, rfl⟩ := Finset.mem_image.mp hc
    simp only [I, B, shift, Prod.mk_add_mk, Finset.mem_product, Finset.mem_Ico] at h ⊢
    dsimp [m]
    omega
  have count : (B \ inner).card + n * n = (n + d) * (n + d) := by
    have s := Finset.card_sdiff_add_card_eq_card sub
    have a : inner.card = n * n :=
      (Finset.card_image_of_injective I shift_inj).trans (area n)
    have b : B.card = (n + d) * (n + d) := by
      rw [show B.card = (m + k) * (m + k) from area (m + k),
        show m + k = n + d by dsimp [m]; omega]
    rwa [a, b] at s
  let fits (t : Fin 8 × Cell) := ∀ p ∈ P.map (sym t.1), p + t.2 ∈ B
  let U := T.filter fits
  have same : n + d = m + k := by dsimp [m]; omega
  rw [same] at exactOn
  have bound (s : Fin 8) (p : Cell) (hp : p ∈ P.map (sym s)) :
      p.1.natAbs + p.2.natAbs ≤ r := (radius_bound P s p hp).trans hr.ge
  have keep (z : Cell) (hz : z ∈ I) (t : Fin 8 × Cell)
      (h : shift z - t.2 ∈ P.map (sym t.1)) : fits t := by
    intro p hp
    have a := bound _ _ h
    have b := bound _ _ hp
    rcases z with ⟨x, y⟩
    rcases t with ⟨s, u, v⟩
    rcases p with ⟨w, l⟩
    simp only [I, B, m, shift, Prod.mk_add_mk, Prod.mk_sub_mk, Finset.mem_product,
      Finset.mem_Ico] at a b hz ⊢
    omega
  refine ⟨m, B \ inner, U, strip_budget k d n m _ hn (Nat.le_add_right _ _) count,
    fun t ht => (Finset.mem_filter.mp ht).2, ?_⟩
  intro c hc
  obtain ⟨t, ⟨ht, hits⟩, uniq⟩ := exactOn c hc
  by_cases ok : fits t
  · exact Or.inl ⟨t, ⟨Finset.mem_filter.mpr ⟨ht, ok⟩, hits⟩, fun u hu =>
      uniq u ⟨(Finset.mem_filter.mp hu.1).1, hu.2⟩⟩
  right
  refine ⟨Finset.mem_sdiff.mpr ⟨hc, ?_⟩, ?_⟩
  · intro hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    exact ok (keep z hz t hits)
  · intro u hu h
    obtain ⟨ut, fit⟩ := Finset.mem_filter.mp hu
    exact ok (uniq u ⟨ut, h⟩ ▸ fit)

/-- These certificates concern only whole copies in finite boxes.
Arbitrarily dense packings suffice even if the packings are incompatible. -/
lemma packing_iff :
    Tiles P ↔ ∀ k : ℕ,
      ∃ m : ℕ, ∃ H : Finset Cell, ∃ T : Finset (Fin 8 × Cell),
        k * k * H.card < m * m ∧
        (∀ t ∈ T, ∀ p ∈ P.map (sym t.1),
          p + t.2 ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ)))) ∧
        ∀ c ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ))),
          (∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) ∨
          (c ∈ H ∧ ∀ t ∈ T, c - t.2 ∉ P.map (sym t.1)) := by
  constructor
  · intro tile k
    let r := P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0
    let d := 4 * r + k
    let n := k * k * (3 * d) + d + 1
    exact crop P k r d n rfl rfl rfl ((squares_iff P).mp tile _)
  · intro pack
    exact (squares_iff P).mpr (fun k => extract P k (pack k))

/-! ## Computability of the finite search -/

-- Credit: @GusEllerm and @longvvy for the following three integer-coding lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4214bf9e9f73859b260fa4236e7d70f20c16e266/proofs/wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2.H2.lean#L49-L58 (via LTS Wiki)
lemma encode_int_eq (z : ℤ) : Encodable.encode z =
    (if z ≥ 0 then 2 * z.toNat else 2 * (-z - 1).toNat + 1) := by
  rcases z with n | n
  · have : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [this]; simp
  · have : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [this]
    have h : ¬ (Int.negSucc n ≥ 0) := by omega
    rw [if_neg h]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4214bf9e9f73859b260fa4236e7d70f20c16e266/proofs/wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2.H2.lean#L60-L78 (via LTS Wiki)
lemma primrec_int_split : Primrec (fun z : ℤ => (z.toNat, (-z).toNat)) := by
  have h : Primrec (fun n : ℕ => if n % 2 = 0 then (n / 2, 0) else (0, n / 2 + 1)) := by
    refine Primrec.ite ?_ ?_ ?_
    · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    · exact (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).pair (Primrec.const 0)
    · exact (Primrec.const 0).pair
        (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  have := h.comp (Primrec.encode (α := ℤ))
  refine this.of_eq fun z => ?_
  rw [encode_int_eq]
  by_cases hz : z ≥ 0
  · rw [if_pos hz]
    have : (2 * z.toNat) % 2 = 0 := by omega
    rw [if_pos this]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · rw [if_neg hz]
    have : ¬ ((2 * (-z - 1).toNat + 1) % 2 = 0) := by omega
    rw [if_neg this]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4214bf9e9f73859b260fa4236e7d70f20c16e266/proofs/wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2.H2.lean#L80-L93 (via LTS Wiki)
lemma primrec_int_sub : Primrec (fun a : ℕ × ℕ => (a.1 : ℤ) - (a.2 : ℤ)) := by
  rw [← Primrec.encode_iff]
  have h : Primrec (fun a : ℕ × ℕ =>
      if a.2 ≤ a.1 then 2 * (a.1 - a.2) else 2 * (a.2 - a.1 - 1) + 1) := by
    refine Primrec.ite ?_ ?_ ?_
    · exact Primrec.nat_le.comp Primrec.snd Primrec.fst
    · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    · exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  rw [encode_int_eq]
  by_cases hq : a.2 ≤ a.1
  · rw [if_pos hq, if_pos (by omega)]; omega
  · rw [if_neg hq, if_neg (by omega)]; omega

lemma int_ops :
    Primrec (fun n : ℕ => (n : ℤ)) ∧ Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) ∧
      Primrec Int.natAbs := by
  have pos := Primrec.fst.comp primrec_int_split
  have neg := Primrec.snd.comp primrec_int_split
  refine ⟨?_, ?_, ?_⟩
  · exact (primrec_int_sub.comp (Primrec.id.pair (Primrec.const 0))).of_eq fun n => by
      simp
  · have a := Primrec.nat_add.comp (pos.comp Primrec.fst) (neg.comp Primrec.snd)
    have b := Primrec.nat_add.comp (neg.comp Primrec.fst) (pos.comp Primrec.snd)
    refine (primrec_int_sub.comp (a.pair b)).of_eq ?_
    rintro ⟨x, y⟩
    dsimp
    omega
  · refine (Primrec.nat_add.comp pos neg).of_eq ?_
    intro z
    dsimp
    omega

lemma orient : Primrec₂ sym := by
  have neg : Primrec (fun x : ℤ => -x) :=
    (int_ops.2.1.comp (Primrec.const 0) Primrec.id).of_eq fun x => by simp
  refine Primrec.fin_curry₁.mpr fun i => ?_
  have swap : Primrec (fun p : Cell => if i.val / 4 = 1 then (p.2, p.1) else p) := by
    by_cases h : i.val / 4 = 1
    · simp only [if_pos h]
      exact Primrec.snd.pair Primrec.fst
    · simp only [if_neg h]
      exact Primrec.id
  have sign (b : Prop) [Decidable b] : Primrec (fun x : ℤ => if b then -x else x) := by
    by_cases h : b
    · simp only [if_pos h]
      exact neg
    · simp only [if_neg h]
      exact Primrec.id
  exact ((sign (i.val % 2 = 1)).comp (Primrec.fst.comp swap)).pair
    ((sign (i.val / 2 % 2 = 1)).comp (Primrec.snd.comp swap))

/-- Compute an upper bound for the radius by adding the Manhattan norms. -/
lemma radius_test : Primrec (fun P : List Cell =>
    P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0) := by
  refine Primrec.list_foldr (f := @id (List Cell)) (g := fun _ => (0 : ℕ))
    (h := fun _ (u : Cell × ℕ) => u.1.1.natAbs + u.1.2.natAbs + u.2)
    Primrec.id (Primrec.const _) ?_
  have abs := int_ops.2.2
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (abs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (abs.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
    (Primrec.snd.comp Primrec.snd)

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

lemma connected_test : PrimrecPred Connected := by
  obtain ⟨_, sub, abs⟩ := int_ops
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

/-- For each requested cell enumerate each orientation and each tile cell.
Their difference gives the only possible translation. -/
lemma finite_search :
    PrimrecPred (fun x : List Cell × ℕ =>
      let n := x.2
      ∃ T : Finset (Fin 8 × Cell),
        ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
          ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ x.1.map (sym t.1)) := by
  obtain ⟨cast, sub, _⟩ := int_ops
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
  let row (G : List Cell) (c : Cell) :=
    (List.finRange 8).flatMap fun b => G.map fun p => (b, c - sym b p)
  have covers (G : List Cell) (c : Cell) (t : Fin 8 × Cell) :
      t ∈ row G c ↔ c - t.2 ∈ G.map (sym t.1) := by
    obtain ⟨b, a⟩ := t
    simp [row, List.mem_flatMap, List.mem_finRange, offset]
  have mkrow : Primrec₂ row := by
    refine Primrec.list_flatMap (f := fun _ => List.finRange 8)
      (g := fun (x : List Cell × Cell) b => x.1.map fun p => (b, x.2 - sym b p))
      (Primrec.const _) ?_
    refine Primrec.list_map
      (g := fun (u : (List Cell × Cell) × Fin 8) p => (u.2, u.1.2 - sym u.2 p))
      (Primrec.fst.comp Primrec.fst) ?_
    have b : Primrec (fun u : ((List Cell × Cell) × Fin 8) × Cell => u.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact b.pair (diff.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (orient.comp b Primrec.snd))
  have rows : Primrec (fun x : List Cell × ℕ => (box x.2).map (row x.1)) :=
    Primrec.list_map (g := fun x c => row x.1 c) (make.comp Primrec.snd)
      (mkrow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine (exact_cover.comp rows).of_eq ?_
  intro x
  simp only [List.forall_mem_map, in_box, covers]

lemma valid_test :
    PrimrecPred (fun P : List Cell => P.Nodup ∧ Connected P) :=
  nodup_test.and connected_test

lemma test_at (f : List Cell → ℕ) (hf : Computable f) :
    ComputablePred (fun P : List Cell =>
      (P.Nodup ∧ Connected P) ∧
      (let n := f P
       ∃ T : Finset (Fin 8 × Cell),
         ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
           ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1))) := by
  have checks := (valid_test.comp Primrec.fst).and finite_search
  obtain ⟨g, hg, e⟩ := ComputablePred.computable_iff.mp checks.computablePred
  exact ComputablePred.computable_iff.mpr
    ⟨_, hg.comp (Computable.id.pair hf),
      funext fun P => congrFun e (P, f P)⟩

lemma side_test (f : List Cell → ℕ) (hf : Computable f) :
    Computable (fun P : List Cell =>
      let r := P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0
      let k := f P
      let d := 4 * r + k
      k * k * (3 * d) + d + 1 + d) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hd := add.comp (mul.comp (Computable.const 4) radius_test.to_comp) hf
  exact add.comp (Computable.succ.comp (add.comp
    (mul.comp (mul.comp hf hf) (mul.comp (Computable.const 3) hd)) hd)) hd

/-! ## The two remaining geometric steps -/

/-- An enclosed pocket is a finite nonempty region outside the tile
with no edge leading out except into the tile. A local obstruction suffices:
a copy covering the center would trap another congruent copy in its pocket. -/
def H1 : Prop :=
  ∀ P : List Cell, P.Nodup → Connected P →
    ∀ N : ℕ, 4 * (P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0) < N →
    (∃ T : Finset (Fin 8 × Cell),
      ∀ c ∈ ((Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N)),
        ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) →
    ¬ (∃ A : Finset Cell, A.Nonempty ∧ ∀ a ∈ A,
        a ∉ P ∧ ∀ b : Cell, adj a b → b ∈ A ∨ b ∈ P)

/-- Improvement at every scale past a computable threshold, for shapes
without enclosed pockets. The new packing may use a different box. -/
def H2 : Prop :=
  ∃ f : List Cell → ℕ, Computable f ∧
    ∀ P : List Cell, P.Nodup → Connected P →
      ¬ (∃ A : Finset Cell, A.Nonempty ∧ ∀ a ∈ A,
        a ∉ P ∧ ∀ b : Cell, adj a b → b ∈ A ∨ b ∈ P) →
      let dense (k : ℕ) :=
        ∃ m : ℕ, ∃ H : Finset Cell, ∃ T : Finset (Fin 8 × Cell),
          k * k * H.card < m * m ∧
          (∀ t ∈ T, ∀ p ∈ P.map (sym t.1),
            p + t.2 ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ)))) ∧
          ∀ c ∈ ((Finset.Ico (0 : ℤ) (m + k : ℕ)) ×ˢ (Finset.Ico (0 : ℤ) (m + k : ℕ))),
            (∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1)) ∨
            (c ∈ H ∧ ∀ t ∈ T, c - t.2 ∉ P.map (sym t.1))
      ∀ k ≥ f P, dense k → dense (k + 1)

/-- A decider would give an improvement threshold even on shapes with
pockets. Stop at once on yes instances or find a failed local test.
Above that failure scale, extraction rules out any packing certificate. -/
lemma necessary
    (dec : ComputablePred fun P : List Cell => P.Nodup ∧ Connected P ∧ Tiles P) : H2 := by
  classical
  let yes (P : List Cell) := P.Nodup ∧ Connected P ∧ Tiles P
  let test (P : List Cell) (n : ℕ) :=
    (P.Nodup ∧ Connected P) ∧
    (∃ T : Finset (Fin 8 × Cell),
      ∀ c ∈ ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)),
        ∃! t : Fin 8 × Cell, t ∈ T ∧ c - t.2 ∈ P.map (sym t.1))
  let stop (P : List Cell) (n : ℕ) := yes P ∨ ¬ test P n
  have ct : ComputablePred (fun x : List Cell × ℕ => test x.1 x.2) :=
    ((valid_test.comp Primrec.fst).and finite_search).computablePred
  have check : ComputablePred (fun x : List Cell × ℕ => stop x.1 x.2) := by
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
  have total (P : List Cell) : ∃ n, stop P n := by
    by_contra bad
    have pass (n : ℕ) : test P n :=
      Classical.byContradiction fun fail => bad ⟨n, Or.inr fail⟩
    have tile := (squares_iff P).mpr fun n => (pass n).2
    exact bad ⟨0, Or.inl ⟨(pass 0).1.1, (pass 0).1.2, tile⟩⟩
  let side (P : List Cell) := Nat.find (total P)
  refine ⟨side, Computable.find (P := stop) check total, ?_⟩
  intro P hp cp _
  dsimp only
  intro k le good
  have pass : test P (side P) :=
    ⟨⟨hp, cp⟩, smaller P _ k le (extract P k good)⟩
  have hit : stop P (side P) := Nat.find_spec (total P)
  have hy : yes P := Or.resolve_right hit (not_not.mpr pass)
  exact (packing_iff P).mp hy.2.2 _

theorem main : H1 → H2 → type_of% @OMA.S_one_connected_polyomino_decidable.main := by
  rintro pocket ⟨f, hf, improve⟩
  refine (test_at _ (side_test f hf)).of_eq ?_
  intro P
  let r := P.foldr (fun p r => p.1.natAbs + p.2.natAbs + r) 0
  let d := 4 * r + f P
  let n := f P * f P * (3 * d) + d + 1
  constructor
  · rintro ⟨⟨hp, cp⟩, full⟩
    have big : 4 * r < n + d := by dsimp [n, d]; omega
    have step := improve P hp cp (pocket P hp cp (n + d) big full)
    have grow {D : ℕ → Prop} (advance : ∀ k ≥ f P, D k → D (k + 1)) (seed : D (f P))
        (i : ℕ) : D (f P + i) := by
      induction i with
      | zero => exact seed
      | succ i ih => exact advance (f P + i) (Nat.le_add_right _ _) ih
    have packs := grow step (crop P (f P) r d n rfl rfl rfl full)
    refine ⟨hp, cp, (squares_iff P).mpr ?_⟩
    exact fun i => smaller P i (f P + i) (Nat.le_add_left _ _) (extract P _ (packs i))
  · rintro ⟨hp, cp, tile⟩
    exact ⟨⟨hp, cp⟩, (squares_iff P).mp tile _⟩

end OMA.R_one_connected_polyomino_decidable_R1
