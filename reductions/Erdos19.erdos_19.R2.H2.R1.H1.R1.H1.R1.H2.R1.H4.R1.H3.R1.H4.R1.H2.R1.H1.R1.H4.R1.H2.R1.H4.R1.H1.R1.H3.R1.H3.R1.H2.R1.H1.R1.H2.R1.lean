import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-! Split the finite checks for the positive-quad H1 case. -/

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00NormalizedCertificate

private structure Block where
  vertices : Nat
  edges : Nat
  deriving DecidableEq

private def edge (a b : Nat) : Nat := 1 <<< (12 * min a b + max a b)

private def pairMasks (vs : List Nat) : List Nat :=
  vs.flatMap fun u => vs.filterMap fun v => if u < v then some (edge u v) else none

private def block (vs : List Nat) : Block where
  vertices := vs.foldl (fun s v => s ||| (1 <<< v)) 0
  edges := (pairMasks vs).foldl (· ||| ·) 0

private abbrev Raw := List (List Nat) × List (List Nat)

private def W : List Nat := List.range 5
private def W012 : List Nat := List.range 3

private def W34 : List Nat := [3, 4]
private def positivePartners : List Nat := [1, 2, 3, 4]
private def shifts : List Nat := [1, 2]

private def allPairs (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a < b then some [a, b] else none

private def triplesFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if a < b && b < c then some [a, b, c] else none

private def quadsFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => (triplesFrom xs).filterMap fun bs =>
    if a < bs.head! then some (a :: bs) else none

private def disjoint (a b : Nat) : Bool := a &&& b == 0

private theorem fold_or_test (xs : List Nat) (acc i : Nat) :
    (xs.foldl (· ||| ·) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ n ∈ xs, n.testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tail ih =>
    simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    grind

private theorem edge_test (vs : List Nat) (i : Nat) :
    (block vs).edges.testBit i = true ↔
      ∃ u ∈ vs, ∃ v ∈ vs, u < v ∧ 12 * u + v = i := by
  change ((pairMasks vs).foldl (· ||| ·) 0).testBit i = true ↔ _
  rw [fold_or_test]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, pairMasks, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨n, ⟨u, hu, v, hv, he⟩, ht⟩
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      simp [edge, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h),
        Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
      exact ⟨u, hu, v, hv, h, ht⟩
    · contradiction
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨edge u v, ⟨u, hu, v, hv, by simp [huv]⟩, ?_⟩
    simp [edge, Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv),
      Nat.one_shiftLeft]

private theorem linear_masks {a b : List Nat}
    (ha : ∀ v ∈ a, v < 12) (hb : ∀ v ∈ b, v < 12)
    (hlinear : ∀ u ∈ a, ∀ v ∈ a, u ∈ b → v ∈ b → u = v) :
    (block a).edges &&& (block b).edges = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hh : ((block a).edges.testBit i && (block b).edges.testBit i) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨ha', hb'⟩ := hh
    obtain ⟨u, hu, v, hv, huv, he⟩ := (edge_test a i).mp ha'
    obtain ⟨w, hw, z, hz, _, hz'⟩ := (edge_test b i).mp hb'
    have hv12 := ha v hv
    have hz12 := hb z hz
    have hu' : u = w := by omega
    have hv' : v = z := by omega
    have hEq := hlinear u hu v hv (hu'.symm ▸ hw) (hv'.symm ▸ hz)
    omega
  · exact Bool.eq_false_iff.mpr hh

private theorem fold_vertices_test (vs : List Nat) (acc n : Nat) :
    (vs.foldl (fun s v => s ||| (1 <<< v)) acc).testBit n =
      (acc.testBit n || vs.contains n) := by
  induction vs generalizing acc with
  | nil => simp
  | cons v tail ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, List.contains_cons]
    by_cases hv : v = n
    · subst v
      simp
    · have hn : n ≠ v := fun he => hv he.symm
      rw [Nat.testBit_two_pow_of_ne hv]
      have hbeq : (n == v) = false := by simp [hn]
      rw [hbeq, Bool.or_false, Bool.false_or]

private theorem block_disjoint_sound {a b : List Nat}
    (h : ((block a).vertices &&& (block b).vertices) = 0) :
    ∀ v ∈ a, v ∉ b := by
  intro v ha hb
  have ha' : (block a).vertices.testBit v = true := by
    simp [block, fold_vertices_test, ha]
  have hb' : (block b).vertices.testBit v = true := by
    simp [block, fold_vertices_test, hb]
  have hh := congrArg (fun z : Nat => z.testBit v) h
  simp [Nat.testBit_and, ha', hb'] at hh

end C00NormalizedCertificate
end


section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (block edge_test fold_vertices_test)

namespace C00MaskBridge

theorem block_eq_of_mem {a b : List Nat} (h : ∀ v, v ∈ a ↔ v ∈ b) :
    block a = block b := by
  have hv : (block a).vertices = (block b).vertices := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i ∈ a
    · simp [block, fold_vertices_test, hi, (h i).mp hi]
    · have hj : i ∉ b := fun hj => hi ((h i).mpr hj)
      simp [block, fold_vertices_test, hi, hj]
  have he : (block a).edges = (block b).edges := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit : (block a).edges.testBit i = true ↔ (block b).edges.testBit i = true := by
      rw [edge_test, edge_test]
      simp only [h]
    cases hleft : (block a).edges.testBit i <;>
      cases hright : (block b).edges.testBit i <;>
      simp_all
  cases hl : block a
  cases hr : block b
  simp_all

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

end C00MaskBridge
end


section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00NormalizedCertificate C00MaskBridge
open C00NormalizedCertificate (block linear_masks)

namespace C00EncodedFamily

variable {V : Type} [DecidableEq V]

private def Encodes (label : V ↪ Fin 12) (points : List Nat) (s : Finset V) : Prop :=
  ∀ n : Nat, n ∈ points ↔ ∃ v ∈ s, (label v).val = n

private noncomputable def enumerate (label : V ↪ Fin 12) (s : Finset V) : List Nat :=
  s.toList.map fun v => (label v).val

theorem enumerate_encodes (label : V ↪ Fin 12) (s : Finset V) :
    Encodes label (enumerate label s) s := by
  intro n
  simp [enumerate]

theorem block_eq_of_encoding {label : V ↪ Fin 12} {points : List Nat} {s : Finset V}
    (h : Encodes label points s) : block points = block (enumerate label s) :=
  block_eq_of_mem fun n => (h n).trans ((enumerate_encodes label s) n).symm

theorem masks_eq_of_family_encoding {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (h : List.Forall₂ (Encodes label) points blocks) :
    points.map block = blocks.map (fun s => block (enumerate label s)) := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [block_eq_of_encoding he, ih]

theorem mask_linear {label : V ↪ Fin 12} {xs ys : List Nat} {s t : Finset V}
    (hx : Encodes label xs s) (hy : Encodes label ys t) (hlin : (s ∩ t).card ≤ 1) :
    (block xs).edges &&& (block ys).edges = 0 := by
  apply linear_masks
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hx n).mp hn
    exact (label v).isLt
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hy n).mp hn
    exact (label v).isLt
  · intro n hn m hm hn' hm'
    obtain ⟨a, ha, hr⟩ := (hx n).mp hn
    obtain ⟨b, hb, hs⟩ := (hx m).mp hm
    obtain ⟨a', ha', hr'⟩ := (hy n).mp hn'
    obtain ⟨b', hb', hs'⟩ := (hy m).mp hm'
    have ea : a = a' := label.injective (Fin.ext (hr.trans hr'.symm))
    have eb : b = b' := label.injective (Fin.ext (hs.trans hs'.symm))
    have e := card_le_one.mp hlin a (mem_inter.mpr ⟨ha, ea.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, eb.symm ▸ hb'⟩)
    exact hr.symm.trans ((congrArg (fun v => (label v).val) e).trans hs)

theorem family_mask_linear {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (he : List.Forall₂ (Encodes label) points blocks)
    (hl : blocks.Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    (points.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  rw [masks_eq_of_family_encoding he, List.pairwise_map]
  exact hl.imp fun h => mask_linear (enumerate_encodes label _) (enumerate_encodes label _) h

private def embedIndex (label : V ↪ Fin 12) : V ↪ Nat :=
  ⟨fun v => (label v).val, fun _ _ he => label.injective (Fin.ext he)⟩

end C00EncodedFamily
end


section
/- A list of the twelve points gives canonical consecutive labels to
each consecutive segment of the list. -/

open Finset C00EncodedFamily
open scoped Classical

namespace C00OrderedPointLabels

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def label (L : List V) (hN : L.Nodup)
    (hL : L.length = 12) (hV : Fintype.card V = 12) : V ≃ Fin 12 :=
  (Equiv.ofBijective
    (fun i : Fin 12 => L.get (Fin.cast hL.symm i))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he => Fin.ext (congrArg (fun k : Fin L.length => k.val) (hN.injective_get he)), by simpa using hV.symm⟩)).symm

theorem label_get (L : List V) (hN : L.Nodup) (hL : L.length = 12)
    (hV : Fintype.card V = 12) (i : Fin L.length) :
    (label L hN hL hV (L.get i)).val = i.val := by
  have h := (label L hN hL hV).apply_symm_apply (Fin.cast hL i)
  exact congrArg Fin.val h

set_option maxHeartbeats 800000 in
theorem segment (A B C : List V) (hN : (A ++ B ++ C).Nodup)
    (hL : (A ++ B ++ C).length = 12) (hV : Fintype.card V = 12) :
    Encodes (label (A ++ B ++ C) hN hL hV).toEmbedding
      (List.range' A.length B.length) B.toFinset := by
  let E := label (A ++ B ++ C) hN hL hV
  have indexed (i : Nat) (hi : i < B.length) : i + A.length < (A ++ B ++ C).length := by
    simp only [List.length_append]
    omega
  have lookup (i : Nat) (hi : i < B.length) :
      (A ++ B ++ C)[i + A.length]'(indexed i hi) = B[i] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have lab (i : Nat) (hi : i < B.length) : (E B[i]).val = i + A.length := by
    have h := label_get (A ++ B ++ C) hN hL hV ⟨i + A.length, indexed i hi⟩
    change (E ((A ++ B ++ C)[i + A.length]'(indexed i hi))).val = i + A.length at h
    rw [lookup] at h
    exact h
  intro n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hn
    have hi' : i < B.length := hi
    refine ⟨B[i], List.mem_toFinset.mpr (List.getElem_mem hi'), ?_⟩
    simp only [Nat.one_mul]
    change (E B[i]).val = A.length + i
    rw [lab i hi', Nat.add_comm]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    change (E B[i]).val ∈ List.range' A.length B.length
    rw [lab i hi, Nat.add_comm]
    exact List.mem_range'.mpr ⟨i, hi, by simp⟩

end C00OrderedPointLabels
end


section
/- Large-block shapes of the three free color classes in C00 H4. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_sum_I_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.nonemptyColors
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00NormalizeGeometry

private lemma proper_disjoint (D : Circumstances) {i : I}
    {P Q : ↑(Triples (Circumstances.M D))}
    (hp : P ∈ cblk (Circumstances.c D) i) (hq : Q ∈ cblk (Circumstances.c D) i)
    (hne : P ≠ Q) : Disjoint P.1 Q.1 := by
  rw [disjoint_iff_inter_eq_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact Circumstances.proper D P Q hne h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private lemma classUpper (D : Circumstances) {f : I} (hf : f ≠ SubA2Frame.i3 (Circumstances.labels D)) :
    csz (Circumstances.c D) f ≤ 3 := by
  let C := cblk (Circumstances.c D) f
  let U := (univ : Finset V).erase (Circumstances.x D)
  have hU : U.card = 11 := by simp [U]
  have hb := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f C
    (fun T ht => (mem_filter.mp ht).2) ∅ (by simp) U
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hb
  have hle : (C.biUnion fun T => T.1 ∩ U).card ≤ 11 := by
    rw [← hU]
    apply card_le_card
    intro v hv
    obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hv).2
  rw [hb] at hle
  have hsum : 3 * csz (Circumstances.c D) f ≤ ∑ T ∈ C, (T.1 ∩ U).card := by
    calc
      _ = ∑ _T ∈ C, 3 := by simp [C, csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T ht
        have hx := SubA2Frame.hx_not (Circumstances.labels D) f hf T ht
        have hsub : T.1 ⊆ U := fun v hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv), mem_univ _⟩
        rw [inter_eq_left.mpr hsub]
        exact (mem_filter.mp T.2).2
  omega

end C00NormalizeGeometry
end


section
/- With eight large blocks, either two disjoint pairs of blocks or a
disjoint triple of blocks extends to a proper six-coloring. -/

open Finset
open scoped Classical
open private V B Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00EightColoring

private abbrev Large (D : Circumstances) := ↑(Triples (Circumstances.M D))

private theorem contradiction_of_partial (D : Circumstances)
    (P : Finset (Large D)) (n : Nat) (g : Large D → Fin n)
    (hcard : (Triples (Circumstances.M D)).card + n = P.card + 6)
    (hproper : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → g a = g b → Disjoint a.1 b.1) : False := by
  let R : Finset (Large D) := univ \ P
  have hP : P.card ≤ (Triples (Circumstances.M D)).card := by
    have h := card_le_card (subset_univ P)
    simpa using h
  have hR : R.card = (Triples (Circumstances.M D)).card - P.card := by
    rw [show R = univ \ P by rfl, card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_coe]
  have hsize : n + R.card = 6 := by omega
  let e : R ≃ Fin R.card := Finset.equivFinOfCardEq rfl
  let c : Paint (Circumstances.M D) 6 := fun block =>
    if hb : block ∈ P then ⟨(g block).val, by have := (g block).isLt; omega⟩
    else ⟨n + (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val,
      by have := (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).isLt; omega⟩
  apply Circumstances.noSix D
  refine ⟨c, ?_⟩
  intro a b hab hmeet hsame
  have hsame := congrArg Fin.val hsame
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · have he : (g a).val = (g b).val := by simpa [c, ha, hb] using hsame
    obtain ⟨v, hv⟩ := hmeet
    exact disjoint_left.mp (hproper a ha b hb hab (Fin.ext he)) (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · have he : (g a).val = n + (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    have := (g a).isLt
    omega
  · have he : n + (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val = (g b).val := by
      simpa [c, ha, hb] using hsame
    have := (g b).isLt
    omega
  · have he : (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val =
        (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    exact hab (congrArg Subtype.val (e.injective (Fin.ext he)))

end C00EightColoring
end


section
/- A seven-block intersection clique in the eight-block case omits Tx. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples td csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hx_not
  SubA2Frame.hTx_eq SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizeGeometry (proper_disjoint)

namespace C00EightCliques

private theorem linear (D : Circumstances) {a b : Large D} (hne : a ≠ b) :
    (a.1 ∩ b.1).card ≤ 1 :=
  QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp a.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
    (fun he => hne (Subtype.ext he))

private theorem large_max (D : Circumstances) (T : Large D) : T.1.card ≤ 4 :=
  QuadFrame.maxSize (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)

private theorem same_point_capacity (D : Circumstances) {S : Finset (Large D)} {v : V}
    (hv : ∀ T ∈ S, v ∈ T.1) : 2 * S.card ≤ 11 := by
  let f (T : Large D) := T.1.erase v
  have hsep : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact (mem_erase.mp hwa).1 (card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩) _
      (mem_inter.mpr ⟨hv a ha, hv b hb⟩))
  have hsub : S.biUnion f ⊆ (univ : Finset V).erase v := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, mem_univ w⟩
  calc
    2 * S.card = ∑ _a ∈ S, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ S, (f a).card := sum_le_sum fun a ha => by
      have h3 := (mem_filter.mp a.2).2
      rw [show (f a).card = a.1.card - 1 by exact card_erase_of_mem (hv a ha)]
      omega
    _ = (S.biUnion f).card := (card_biUnion hsep).symm
    _ ≤ ((univ : Finset V).erase v).card := card_le_card hsub
    _ = 11 := by simp

private theorem opposite_capacity (D : Circumstances) {S : Finset (Large D)} (P : Large D)
    {u v : V} (huP : u ∈ P.1) (hvP : v ∉ P.1)
    (hsep : ∀ T ∈ S, u ∉ T.1 ∧ v ∈ T.1)
    (hmeet : ∀ T ∈ S, (P.1 ∩ T.1).Nonempty) : S.card ≤ P.1.card - 1 := by
  let f (T : Large D) := P.1 ∩ T.1
  have hdisj : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact hvP ((card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_inter.mp hwa).2, (mem_inter.mp hwb).2⟩) _
      (mem_inter.mpr ⟨(hsep a ha).2, (hsep b hb).2⟩)) ▸ (mem_inter.mp hwa).1)
  have hsub : S.biUnion f ⊆ P.1.erase u := by
    intro w hw
    obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨fun he => (hsep T hT).1 (he ▸ (mem_inter.mp hwT).2), (mem_inter.mp hwT).1⟩
  calc
    _ ≤ (S.biUnion f).card := card_le_card_biUnion hdisj hmeet
    _ ≤ (P.1.erase u).card := card_le_card hsub
    _ = _ := card_erase_of_mem huP

set_option maxHeartbeats 1100000 in
private theorem no_clique_through_Tx (D : Circumstances) (S : Finset (Large D))
    (hS : S.card = 6) (hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S)
    (havoidsX : ∀ T ∈ S, Circumstances.x D ∉ T.1)
    (hintersects : ∀ T ∈ S, ((SubA2Frame.Tx (Circumstances.labels D)).1 ∩ T.1).Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) : False := by
  let L := Circumstances.labels D
  let u := SubA2Frame.w3 L
  let v := SubA2Frame.w4 L
  let A := S.filter fun T => u ∈ T.1
  let B' := S.filter fun T => v ∈ T.1
  have huTx : u ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [u]
  have hvTx : v ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [v]
  have hne : u ≠ v := SubA2Frame.hw34 L
  have hor (T : Large D) (ht : T ∈ S) : u ∈ T.1 ∨ v ∈ T.1 := by
    obtain ⟨p, hp⟩ := hintersects T ht
    have hmem := (mem_inter.mp hp).1
    rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact (havoidsX T ht (he ▸ (mem_inter.mp hp).2)).elim
    · change p = u at he
      exact Or.inl (he ▸ (mem_inter.mp hp).2)
    · change p = v at he
      exact Or.inr (he ▸ (mem_inter.mp hp).2)
  have hnotBoth (T : Large D) (ht : T ∈ S) (hu : u ∈ T.1) (hv : v ∈ T.1) : False := by
    have hd := linear D (show SubA2Frame.Tx L ≠ T from fun he => hTx (he.symm ▸ ht))
    exact hne (card_le_one.mp hd _ (mem_inter.mpr ⟨huTx, hu⟩) _ (mem_inter.mpr ⟨hvTx, hv⟩))
  have hA (T : Large D) (ht : T ∈ A) : u ∈ T.1 ∧ v ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, hnotBoth T (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩
  have hB (T : Large D) (ht : T ∈ B') : v ∈ T.1 ∧ u ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, fun hu => hnotBoth T (mem_filter.mp ht).1 hu (mem_filter.mp ht).2⟩
  have hcover : A ∪ B' = S := by
    ext T
    simp only [A, B', mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hor T h).imp (And.intro h) (And.intro h)⟩
  have hDisj : Disjoint A B' := disjoint_left.mpr fun T ha hb => (hA T ha).2 (hB T hb).1
  have hsum : A.card + B'.card = 6 := by rw [← card_union_of_disjoint hDisj, hcover, hS]
  have hApos : A.Nonempty := by
    by_contra hn
    have hz : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := B') (fun T ht => (hB T ht).1)
    omega
  have hBpos : B'.Nonempty := by
    by_contra hn
    have hz : B'.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := A) (fun T ht => (hA T ht).1)
    omega
  have hA_cap (P : Large D) (hp : P ∈ B') : A.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hB P hp).1 (hB P hp).2 (fun T ht => (hA T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj ht (he ▸ hp))
  have hB_cap (P : Large D) (hp : P ∈ A) : B'.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hA P hp).1 (hA P hp).2 (fun T ht => (hB T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj hp (he.symm ▸ ht))
  obtain ⟨a, ha⟩ := hApos
  obtain ⟨b, hb⟩ := hBpos
  have hAC := hA_cap b hb
  have hBC := hB_cap a ha
  have hamax := large_max D a
  have hbmax := large_max D b
  have hAllQuad (T : Large D) (ht : T ∈ S) : T.1.card = 4 := by
    have hTmax := large_max D T
    have htu : T ∈ A ∪ B' := hcover.symm ▸ ht
    rcases mem_union.mp htu with h | h
    · have := hB_cap T h
      omega
    · have := hA_cap T h
      omega
  have hsub : S.image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := by
    intro T ht
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨U.2, hAllQuad U hU⟩
  have hle := (card_le_card hsub).trans hq
  rw [card_image_of_injective S Subtype.val_injective, hS] at hle
  omega

end C00EightCliques
end


section
/- Normalize the three distinguished blocks and one singleton triple.
The remaining vertex labels are arbitrary. -/

open Finset C00EncodedFamily C00OrderedPointLabels
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.x colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hTx_eq
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hx_not suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizeGeometry (proper_disjoint)
open C00EightCliques (large_max)

namespace C00H1NormalizedBase

private noncomputable def orderFirst (s : Finset V) (u : V) : List V :=
  u :: (s.erase u).toList

private theorem orderFirst_set {s : Finset V} {u : V} (hu : u ∈ s) :
    (orderFirst s u).toFinset = s := by
  simp [orderFirst, insert_erase hu]

private theorem orderFirst_nodup (s : Finset V) (u : V) : (orderFirst s u).Nodup := by
  simp [orderFirst, (s.erase u).nodup_toList]

private theorem nodup_union {a b : List V} (ha : a.Nodup) (hb : b.Nodup)
    (hd : Disjoint a.toFinset b.toFinset) : (a ++ b).Nodup := by
  exact List.nodup_append.mpr ⟨ha, hb, fun u hu v hv he =>
    disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (he.symm ▸ hv))⟩

private theorem orderFirst_len {s : Finset V} {u : V} (hu : u ∈ s) :
    (orderFirst s u).length = s.card := by
  rw [← (List.toFinset_card_of_nodup (orderFirst_nodup s u)), orderFirst_set hu]

private structure Base (D : Circumstances) (S : Large D) where
  label : V ≃ Fin 12
  left : Large D
  right : Large D
  leftQuad : Bool
  rightQuad : Bool
  classEq : cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) =
    {SubA2Frame.Tx (Circumstances.labels D), left, right}
  distinct : left ≠ right
  leftTx : left ≠ SubA2Frame.Tx (Circumstances.labels D)
  rightTx : right ≠ SubA2Frame.Tx (Circumstances.labels D)
  leftSize : left.1.card = if leftQuad then 4 else 3
  rightSize : right.1.card = if rightQuad then 4 else 3
  label_x : (label (Circumstances.x D)).val = 0
  tx : Encodes label.toEmbedding [0, 1, 2] (SubA2Frame.Tx (Circumstances.labels D)).1
  encLeft : Encodes label.toEmbedding (List.range' 3 (if leftQuad then 4 else 3)) left.1
  encRight : Encodes label.toEmbedding (List.range' (if leftQuad then 7 else 6) (if rightQuad then 4 else 3)) right.1
  singleton : Encodes label.toEmbedding [1, 3, if leftQuad then 7 else 6] S.1

set_option maxHeartbeats 1500000 in
theorem normalize (D : Circumstances) (hc : colorSize D = 3) (S : Large D)
    (hs : csz (Circumstances.c D) (Circumstances.c D S) = 1) (hs3 : S.1.card = 3) :
    Nonempty (Base D S) := by
  let c := Circumstances.c D
  let L := Circumstances.labels D
  let x := Circumstances.x D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk c f
  have hc' : csz c f = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hC : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, show C.card = 3 from hc]
  obtain ⟨A, B, hAB, he⟩ := card_eq_two.mp hC
  have hA' : A ∈ C.erase Tx := by rw [he]; simp
  have hB' : B ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨hAT, hA⟩ := mem_erase.mp hA'
  obtain ⟨hBT, hB⟩ := mem_erase.mp hB'
  have classEq : C = {Tx, A, B} := by rw [← insert_erase hTx, he]
  have dTA := proper_disjoint D hTx hA hAT.symm
  have dTB := proper_disjoint D hTx hB hBT.symm
  have dAB := proper_disjoint D hA hB hAB
  have meet (T : Large D) (hT : T ∈ C) : (T.1 ∩ S.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc hs hT
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  obtain ⟨p, hp⟩ := meet Tx hTx
  obtain ⟨u, hu⟩ := meet A hA
  obtain ⟨v, hv⟩ := meet B hB
  have hSf : c S ≠ f := by
    intro h
    have ht := hs
    change csz c (c S) = 1 at ht
    rw [h, hc'] at ht
    omega
  have hpx : p ≠ x := by
    intro h
    have hxS : x ∈ S.1 := h ▸ (mem_inter.mp hp).2
    exact SubA2Frame.hx_not L (c S) hSf S
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩) hxS
  have hxT : x ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [x]
  have hT3 : Tx.1.card = 3 := by
    rw [SubA2Frame.hTx_eq L]
    simp [Ne.symm (SubA2Frame.hw3x L), Ne.symm (SubA2Frame.hw4x L), SubA2Frame.hw34 L]
  let a := decide (A.1.card = 4)
  let b := decide (B.1.card = 4)
  have hA3 : A.1.card = if a then 4 else 3 := by
    have hmin := (mem_filter.mp A.2).2
    have hmax := large_max D A
    simp only [a, decide_eq_true_eq]
    split <;> omega
  have hB3 : B.1.card = if b then 4 else 3 := by
    have hmin := (mem_filter.mp B.2).2
    have hmax := large_max D B
    simp only [b, decide_eq_true_eq]
    split <;> omega
  have hpT : p ∈ Tx.1.erase x := mem_erase.mpr ⟨hpx, (mem_inter.mp hp).1⟩
  let segT := x :: orderFirst (Tx.1.erase x) p
  let segA := orderFirst A.1 u
  let segB := orderFirst B.1 v
  let spare := ((univ : Finset V) \ (Tx.1 ∪ A.1 ∪ B.1)).toList
  have hsegT : segT.toFinset = Tx.1 := by
    rw [show segT = x :: orderFirst (Tx.1.erase x) p by rfl, List.toFinset_cons,
      orderFirst_set hpT, insert_erase hxT]
  have hsegA : segA.toFinset = A.1 := orderFirst_set (mem_inter.mp hu).1
  have hsegB : segB.toFinset = B.1 := orderFirst_set (mem_inter.mp hv).1
  have hNT : segT.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, orderFirst_nodup _ _⟩
    intro h
    have hx := List.mem_toFinset.mpr h
    rw [orderFirst_set hpT] at hx
    exact (mem_erase.mp hx).1 rfl
  have hNA : segA.Nodup := orderFirst_nodup _ _
  have hNB : segB.Nodup := orderFirst_nodup _ _
  have hNTA : (segT ++ segA).Nodup := nodup_union hNT hNA (by rwa [hsegT, hsegA])
  have hNTAB : (segT ++ segA ++ segB).Nodup := nodup_union hNTA hNB
    (by simpa only [List.toFinset_append, hsegT, hsegA, hsegB, disjoint_union_left] using And.intro dTB dAB)
  have hNs : spare.Nodup := nodup_toList _
  let points := segT ++ segA ++ segB ++ spare
  have hprefix : (segT ++ segA ++ segB).toFinset = Tx.1 ∪ A.1 ∪ B.1 := by
    rw [List.toFinset_append, List.toFinset_append, hsegT, hsegA, hsegB]
  have hspare : spare.toFinset = (univ : Finset V) \ (Tx.1 ∪ A.1 ∪ B.1) := toList_toFinset _
  have hpN : points.Nodup := by
    apply nodup_union hNTAB hNs
    rw [hprefix, hspare]
    exact disjoint_left.mpr fun v hv hw => (mem_sdiff.mp hw).2 hv
  have hpSet : points.toFinset = (univ : Finset V) := by
    change ((segT ++ segA ++ segB) ++ spare).toFinset = _
    rw [List.toFinset_append, hprefix, hspare, union_comm, sdiff_union_of_subset (subset_univ _)]
  have hpL : points.length = 12 := by
    rw [← List.toFinset_card_of_nodup hpN, hpSet, card_univ]
    decide
  let lab := label points hpN hpL (by decide)
  have lT : segT.length = 3 := by rw [← List.toFinset_card_of_nodup hNT, hsegT, hT3]
  have lA : segA.length = if a then 4 else 3 := (orderFirst_len (mem_inter.mp hu).1).trans hA3
  have lB : segB.length = if b then 4 else 3 := (orderFirst_len (mem_inter.mp hv).1).trans hB3
  have hx0 : (lab x).val = 0 := by
    simpa [points, segT, lab] using label_get points hpN hpL (by decide) ⟨0, by omega⟩
  have hp1 : (lab p).val = 1 := by
    simpa [points, segT, orderFirst, lab] using label_get points hpN hpL (by decide) ⟨1, by omega⟩
  have hAidx : (lab u).val = 3 := by
    have hidx : segT.length < points.length := by omega
    have h := label_get points hpN hpL (by decide) ⟨segT.length, hidx⟩
    change (lab points[segT.length]).val = segT.length at h
    have hv : points[segT.length] = u := by
      simp [points, segA, List.append_assoc, List.getElem_append_right, orderFirst]
    rwa [hv, lT] at h
  have hBidx : (lab v).val = if a then 7 else 6 := by
    have hidx : (segT ++ segA).length < points.length := by simp [points, segB, orderFirst]
    have h := label_get points hpN hpL (by decide) ⟨(segT ++ segA).length, hidx⟩
    change (lab points[(segT ++ segA).length]).val = (segT ++ segA).length at h
    have hv : points[(segT ++ segA).length] = v := by
      simp [points, segB, List.append_assoc, List.getElem_append_right, orderFirst]
    rw [hv, List.length_append, lT, lA] at h
    by_cases ha : a = true <;> simpa [ha] using h
  have hTS : S.1 = {p, u, v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mp hp).2 (insert_subset (mem_inter.mp hu).2
        (singleton_subset_iff.mpr (mem_inter.mp hv).2))
    · have hpu : p ≠ u := fun he => disjoint_left.mp dTA (mem_inter.mp hp).1 (he.symm ▸ (mem_inter.mp hu).1)
      have hpv : p ≠ v := fun he => disjoint_left.mp dTB (mem_inter.mp hp).1 (he.symm ▸ (mem_inter.mp hv).1)
      have huv : u ≠ v := fun he => disjoint_left.mp dAB (mem_inter.mp hu).1 (he.symm ▸ (mem_inter.mp hv).1)
      simp [hs3, hpu, hpv, huv]
  have eT : Encodes lab.toEmbedding [0, 1, 2] Tx.1 := by
    have e := segment [] segT (segA ++ segB ++ spare) (by simpa [points, List.append_assoc] using hpN)
      (by simpa [points, List.append_assoc] using hpL) (by decide)
    simpa [lab, points, List.append_assoc, lT, hsegT, List.range'] using e
  have eA : Encodes lab.toEmbedding (List.range' 3 (if a then 4 else 3)) A.1 := by
    have e := segment segT segA (segB ++ spare) (by simpa [points, List.append_assoc] using hpN)
      (by simpa [points, List.append_assoc] using hpL) (by decide)
    simpa [lab, points, List.append_assoc, lT, lA, hsegA] using e
  have eB : Encodes lab.toEmbedding (List.range' (if a then 7 else 6) (if b then 4 else 3)) B.1 := by
    have e := segment (segT ++ segA) segB spare hpN hpL (by decide)
    by_cases ha : a = true <;> simpa [lab, points, lT, lA, lB, hsegB, ha] using e
  have eS : Encodes lab.toEmbedding [1, 3, if a then 7 else 6] S.1 := by
    intro n
    simp only [hTS, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨p, Or.inl rfl, hp1⟩
      · exact ⟨u, Or.inr (Or.inl rfl), hAidx⟩
      · exact ⟨v, Or.inr (Or.inr rfl), hBidx⟩
    · rintro ⟨w, (rfl | rfl | rfl), hw⟩
      · exact Or.inl (hw.symm.trans hp1)
      · exact Or.inr (Or.inl (hw.symm.trans hAidx))
      · exact Or.inr (Or.inr (hw.symm.trans hBidx))
  exact ⟨⟨lab, A, B, a, b, classEq, hAB, hAT, hBT, hA3, hB3, hx0, eT, eA, eB, eS⟩⟩

end C00H1NormalizedBase
end


section
/- Search for disjoint pairs and return a partition certificate.
Unmatched rows become singleton classes. -/

namespace C00FinitePairings

private def disjoint (a b : Nat) : Bool := a &&& b == 0

private def check : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, need + 1, a :: tail =>
    decide (2 * (need + 1) ≤ (a :: tail).length) &&
      ((tail.any fun b => disjoint a b && check fuel need (tail.erase b)) ||
        check fuel (need + 1) tail)

private def Group : List Nat → Prop
  | [a, b] => disjoint a b = true
  | [_] => True
  | _ => False

private theorem singletons (rows : List Nat) :
    ∃ groups : List (List Nat), groups.flatten.Perm rows ∧
      (∀ g ∈ groups, Group g) ∧ groups.length = rows.length := by
  refine ⟨rows.map (fun a => [a]), ?_, ?_, by simp⟩
  · have he (xs : List Nat) : (xs.map (fun a => [a])).flatten = xs := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [he]
  · intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    trivial

set_option maxHeartbeats 800000 in
theorem partition {fuel need : Nat} {rows : List Nat} (h : check fuel need rows = true) :
    ∃ groups : List (List Nat), groups.flatten.Perm rows ∧
      (∀ g ∈ groups, Group g) ∧ groups.length + need = rows.length := by
  induction fuel generalizing need rows with
  | zero =>
    cases need with
    | zero => simpa using singletons rows
    | succ n => simp [check] at h
  | succ fuel ih =>
    cases need with
    | zero => simpa using singletons rows
    | succ need =>
      cases rows with
      | nil => simp [check] at h
      | cons a tail =>
        simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.2 with hc | hs
        · obtain ⟨b, hb, hm⟩ := List.any_eq_true.mp hc
          obtain ⟨hd, hr⟩ := Bool.and_eq_true_iff.mp hm
          obtain ⟨gs, hPerm, hGroup, hlen⟩ := ih hr
          refine ⟨[a, b] :: gs, ?_, ?_, ?_⟩
          · change (a :: b :: gs.flatten).Perm (a :: tail)
            exact (List.Perm.cons a (List.Perm.cons b hPerm)).trans
              (List.Perm.cons a (List.perm_cons_erase hb).symm)
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hd
            · exact hGroup g hg
          · rw [List.length_erase_of_mem hb] at hlen
            simp only [List.length_cons]
            have := List.length_pos_of_mem hb
            omega
        · obtain ⟨gs, hPerm, hGroup, hlen⟩ := ih hs
          refine ⟨[a] :: gs, List.Perm.cons a hPerm, ?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · trivial
            · exact hGroup g hg
          · simp only [List.length_cons]
            omega

end C00FinitePairings
end


section
/- Geometry check for the positive-quad C00 cases with a three-block
distinguished color. The distinguished block containing x occupies
labels 0, 1, 2. A selected singleton triple uses the first available
label in each of the three distinguished blocks. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (block disjoint triplesFrom quadsFrom)

namespace C00H1QuadGeometryCheck

private abbrev Row := Block × Nat
private abbrev Family := List Row

private def candidateRows : Family :=
  ((triplesFrom (List.range' 1 11)).map fun r => (block r, 0)) ++
    ((quadsFrom (List.range' 1 11)).map fun r => (block r, 1))

private def c0Rows (a b : Bool) : Family :=
  let length := if a then 4 else 3
  [(block [0, 1, 2], 0), (block (List.range' 3 length), if a then 1 else 0),
    (block (List.range' (3 + length) (if b then 4 else 3)), if b then 1 else 0)]

private def firstSingleton (a : Bool) : Row :=
  (block [1, 3, if a then 7 else 6], 0)

private def vertices (r : Row) : Nat := r.1.vertices
private def rowEdges (r : Row) : Nat := r.1.edges
private def quadCount (rows : Family) : Nat := (rows.map Prod.snd).sum

private def meets (a b : Row) : Bool := !disjoint (vertices a) (vertices b)

private def compatible (a b : Row) : Bool :=
  disjoint (rowEdges a) (rowEdges b)

private def missed (S : Family) (a : Row) : Bool := !S.all (meets a)

private def additions : (Row → Row → Bool) → Nat → Family → List Family
  | _, 0, _ => [[]]
  | fit, n + 1, available =>
    available.flatMap fun a =>
      (additions fit n (available.filter fun b => decide (vertices a < vertices b) && fit a b)).map (a :: ·)

private def singletonCandidates (C : Family) (first : Row) : Family :=
  candidateRows.filter fun a => C.all (meets a) && (first :: C).all (compatible a) && meets a first

private def singletonCliques (a b : Bool) (n : Nat) : List Family :=
  let first := firstSingleton a
  let C := c0Rows a b
  (additions (fun a b => meets a b && compatible a b) (n - 1)
    (singletonCandidates C first)).map (first :: ·)

private def pairsOK (C S : Family) (p : Family) : Bool :=
  match p with
  | [a, b] => (!missed S a || C.all (meets b)) && (!missed S b || C.all (meets a))
  | _ => true

private def colorGroups (C S : Family) (q n : Nat) : List Family :=
  let candidates := candidateRows.filter fun a =>
    decide (a.2 ≤ q) && (C ++ S).all (compatible a)
  (additions (fun a b => !meets a b) n candidates).filter fun p =>
    decide (quadCount p ≤ q) && p.any (fun a => !missed S a) && pairsOK C S p

private def compatibleWith (rows : Family) (forbidden : Nat) : Bool :=
  rows.all fun a => disjoint (rowEdges a) forbidden

private def combinedEdges (rows : Family) (used : Nat) : Nat :=
  rows.foldl (fun acc row => acc ||| rowEdges row) used

private def groupKey (p : Family) : Nat :=
  match p with
  | [] => 0
  | a :: _ => vertices a

private def orderedAfter (prev : Option (Nat × Nat)) (n : Nat) (p : Family) : Bool :=
  match prev with
  | none => true
  | some (size, k) => size != n || decide (k < groupKey p)

private def combine (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → List Family
  | [], q, _, _ => if q = 0 then [[]] else []
  | n :: ns, q, used, previous =>
    (colorGroups C S q n).flatMap fun group =>
      if orderedAfter previous n group && compatibleWith group used then
        (combine C S ns (q - quadCount group) (combinedEdges group used)
          (some (n, groupKey group))).map (group ++ ·)
      else []

private def layouts (a b : Bool) (q s : Nat) (sizes : List Nat) : List Family :=
  let C := c0Rows a b
  if quadCount C ≤ q then
    (singletonCliques a b s).flatMap fun S =>
      if quadCount (C ++ S) ≤ q then
        (combine C S sizes (q - quadCount (C ++ S)) (combinedEdges (C ++ S) 0) none).map
          (fun rest => C ++ S ++ rest)
      else []
  else []

private def checkLayout (rows : Family) : Bool :=
  C00FinitePairings.check rows.length (rows.length - 7) (rows.map vertices)

private def checkCase (a b : Bool) (q s : Nat) (sizes : List Nat) : Bool :=
  (layouts a b q s sizes).all checkLayout

private theorem additions_complete {fit : Row → Row → Bool} {rows available : Family} {n : Nat}
    (hlen : rows.length = n) (hmem : ∀ a ∈ rows, a ∈ available)
    (hpair : rows.Pairwise (fun a b => vertices a < vertices b ∧ fit a b = true)) :
    rows ∈ additions fit n available := by
  induction rows generalizing n available with
  | nil =>
    simp only [List.length_nil] at hlen
    subst n
    simp [additions]
  | cons a tail ih =>
    subst n
    rw [List.length_cons, additions]
    refine List.mem_flatMap.mpr ⟨a, hmem a (by simp), List.mem_map.mpr ⟨tail, ?_, rfl⟩⟩
    refine ih rfl (fun b hb => List.mem_filter.mpr ⟨hmem b (by simp [hb]), ?_⟩)
      (List.pairwise_cons.mp hpair).2
    obtain ⟨hkey, hfit⟩ := (List.pairwise_cons.mp hpair).1 b hb
    simp [hkey, hfit]

theorem singletonCliques_complete {a b : Bool} {n : Nat} {tail : Family}
    (hn : tail.length + 1 = n) (hrow : ∀ r ∈ tail, r ∈ singletonCandidates (c0Rows a b) (firstSingleton a))
    (hgood : tail.Pairwise (fun a b => vertices a < vertices b ∧ (meets a b && compatible a b) = true)) :
    firstSingleton a :: tail ∈ singletonCliques a b n := by
  unfold singletonCliques
  exact List.mem_map.mpr ⟨tail, additions_complete (show tail.length = n - 1 by omega) hrow hgood, rfl⟩

theorem colorGroups_complete {C S group : Family} {q n : Nat}
    (hn : group.length = n)
    (hrows : ∀ a ∈ group, a ∈ candidateRows ∧ a.2 ≤ q ∧ (C ++ S).all (compatible a) = true)
    (hpair : group.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true))
    (hquads : quadCount group ≤ q) (hhit : group.any (fun a => !missed S a) = true)
    (hOK : pairsOK C S group = true) : group ∈ colorGroups C S q n := by
  apply List.mem_filter.mpr
  refine ⟨additions_complete hn (fun a ha => List.mem_filter.mpr ?_) hpair, by simp [hquads, hhit, hOK]⟩
  obtain ⟨hm, hq, hc⟩ := hrows a ha
  exact ⟨hm, by simp [hq, hc]⟩

private def ValidCombination (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → List Family → Prop
  | [], q, _, _, gs => q = 0 ∧ gs = []
  | _ :: _, _, _, _, [] => False
  | n :: ns, q, used, previous, g :: gs =>
    g ∈ colorGroups C S q n ∧ orderedAfter previous n g = true ∧ compatibleWith g used = true ∧
      ValidCombination C S ns (q - quadCount g) (combinedEdges g used) (some (n, groupKey g)) gs

theorem combine_complete {C S : Family} {sizes : List Nat} {q used : Nat}
    {previous : Option (Nat × Nat)} {gs : List Family}
    (h : ValidCombination C S sizes q used previous gs) :
    gs.flatten ∈ combine C S sizes q used previous := by
  induction sizes generalizing gs q used previous with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    simp [combine]
  | cons n ns ih =>
    cases gs with
    | nil => exact h.elim
    | cons g gs =>
      obtain ⟨hm, ho, hl, hv⟩ := h
      rw [combine]
      refine List.mem_flatMap.mpr ⟨g, hm, ?_⟩
      simp only [ho, hl, Bool.and_self, if_true, List.flatten_cons]
      exact List.mem_map.mpr ⟨gs.flatten, ih hv, rfl⟩

theorem layouts_complete {a b : Bool} {q n : Nat} {sizes : List Nat} {S : Family} {gs : List Family}
    (hS : S ∈ singletonCliques a b n) (hq : quadCount (c0Rows a b ++ S) ≤ q)
    (hgs : ValidCombination (c0Rows a b) S sizes (q - quadCount (c0Rows a b ++ S))
      (combinedEdges (c0Rows a b ++ S) 0) none gs) :
    c0Rows a b ++ S ++ gs.flatten ∈ layouts a b q n sizes := by
  have hC : quadCount (c0Rows a b) ≤ q := by
    unfold quadCount at hq ⊢
    rw [List.map_append, List.sum_append] at hq
    omega
  simp only [layouts, if_pos hC, List.mem_flatMap]
  refine ⟨S, hS, ?_⟩
  rw [if_pos hq]
  exact List.mem_map.mpr ⟨gs.flatten, combine_complete hgs, rfl⟩

end C00H1QuadGeometryCheck
end


section
/- The packed rows preserve linearity, intersections, and quad counts. -/

open Finset C00EncodedFamily C00NormalizedCertificate
open scoped Classical
open private V Triples td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels Circumstances.oneLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (linear large_max)
open C00NormalizedCertificate (block block_disjoint_sound triplesFrom quadsFrom disjoint)
open C00MaskBridge (vertex_mask_bit)
open C00EncodedFamily (embedIndex)
open C00H1QuadGeometryCheck (vertices meets compatible)

namespace C00H1PackedRows

private noncomputable def encode (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) : Block × Nat :=
  (block (enumerate l T.1), if T.1.card = 4 then 1 else 0)

theorem x_only_tx (D : Circumstances) {T : Large D} (hx : Circumstances.x D ∈ T.1) :
    T = SubA2Frame.Tx (Circumstances.labels D) := by
  let K := SubA2Frame.Tx (Circumstances.labels D)
  let U := (Triples (Circumstances.M D)).filter fun A => Circumstances.x D ∈ A
  have hU : U.card = 1 := Circumstances.oneLarge D
  have hTx : Circumstances.x D ∈ K.1 := by rw [SubA2Frame.hTx_eq]; simp [K]
  apply Subtype.ext
  exact card_le_one.mp hU.le T.1 (mem_filter.mpr ⟨T.2, hx⟩) K.1 (mem_filter.mpr ⟨K.2, hTx⟩)

private theorem list_range' {n : Nat} (h0 : 0 < n) (h12 : n < 12) :
    n ∈ List.range' 1 11 :=
  List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩

private theorem triple_from {allowed : List Nat} {a b c : Nat} (ha : a ∈ allowed) (hb : b ∈ allowed)
    (hc : c ∈ allowed) (hab : a < b) (hbc : b < c) :
    [a, b, c] ∈ triplesFrom (allowed) := by
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr
    ⟨b, hb, List.mem_filterMap.mpr ⟨c, hc, by simp [hab, hbc]⟩⟩⟩

set_option maxHeartbeats 900000 in
theorem candidate_in {D : Circumstances} (l : V ↪ Fin 12)
    (T : Large D) (allowed : List Nat) (hdom : ∀ j ∈ enumerate l T.1, j ∈ allowed) :
    encode l T ∈ ((triplesFrom allowed).map fun r => (block r,0)) ++
      ((quadsFrom allowed).map fun r => (block r,1)) := by
  let ns := T.1.map (embedIndex l)
  have e (j : Nat) : j ∈ ns.sort ↔ j ∈ enumerate l T.1 := by
    rw [mem_sort, enumerate_encodes l T.1 j, mem_map]
    rfl
  have domain {j : Nat} (hj : j ∈ ns.sort) : j ∈ allowed := hdom j ((e j).mp hj)
  have hp := ns.sortedLT_sort.pairwise
  by_cases h4 : T.1.card = 4
  · have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, h4]
    rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e', tail⟩⟩⟩⟩⟩
    all_goals try simp [hsort] at hlen
    rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hq : [a, b, c, d] ∈ quadsFrom (allowed) := by
      apply List.mem_flatMap.mpr
      refine ⟨a, domain (by rw [hsort]; simp), List.mem_filterMap.mpr ⟨[b, c, d], ?_, by simp [hab]⟩⟩
      exact triple_from (domain (by rw [hsort]; simp)) (domain (by rw [hsort]; simp))
        (domain (by rw [hsort]; simp)) hbc hcd
    have hsame : block (enumerate l T.1) = block [a, b, c, d] := by
      apply C00MaskBridge.block_eq_of_mem
      intro n
      rw [← hsort]
      exact (e n).symm
    rw [encode, if_pos h4, hsame]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
  · have hmin := (mem_filter.mp T.2).2
    have hmax := large_max D T
    have h3 : T.1.card = 3 := by omega
    have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, h3]
    rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals try simp [hsort] at hlen
    rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have ht := triple_from (domain (by rw [hsort]; simp)) (domain (by rw [hsort]; simp))
      (domain (by rw [hsort]; simp)) hab hbc
    have hsame : block (enumerate l T.1) = block [a, b, c] := by
      apply C00MaskBridge.block_eq_of_mem
      intro n
      rw [← hsort]
      exact (e n).symm
    rw [encode, if_neg h4, hsame]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩)

theorem candidate (D : Circumstances) (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 0)
    (T : Large D) (hn : T ≠ SubA2Frame.Tx (Circumstances.labels D)) :
    encode l T ∈ C00H1QuadGeometryCheck.candidateRows := by
  apply candidate_in l T
  intro j hj
  obtain ⟨v,hv,rfl⟩ := (enumerate_encodes l T.1 j).mp hj
  apply list_range' _ (l v).isLt
  by_contra h
  have he := l.injective (Fin.ext (show (l v).val = (l (Circumstances.x D)).val by omega))
  exact hn (x_only_tx D (he ▸ hv))

theorem vertices_bound (l : V ↪ Fin 12) {D : Circumstances} (A : Large D) :
    vertices (encode l A) < 4096 := by
  change (block (enumerate l A.1)).vertices < 2 ^ 12
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases he : (block (enumerate l A.1)).vertices.testBit i
  · rfl
  · obtain ⟨v, _, hv⟩ := (enumerate_encodes l A.1 i).mp ((vertex_mask_bit _ _).mp he)
    exact (show False from (Nat.not_lt_of_ge hi) (hv ▸ (l v).isLt)).elim

theorem vertices_injective (l : V ↪ Fin 12) (D : Circumstances) :
    Function.Injective (fun A : Large D => vertices (encode l A)) := by
  intro A B h
  apply Subtype.ext
  ext v
  have hv (T : Large D) : (vertices (encode l T)).testBit (l v).val = true ↔ v ∈ T.1 := by
    change (block (enumerate l T.1)).vertices.testBit (l v).val = true ↔ _
    rw [vertex_mask_bit, enumerate_encodes]
    constructor
    · rintro ⟨z, hz, he⟩
      exact l.injective (Fin.ext he) ▸ hz
    · intro h
      exact ⟨v, h, rfl⟩
  change vertices (encode l A) = vertices (encode l B) at h
  rw [← hv A, ← hv B, h]

theorem linear_encodes (D : Circumstances) (l : V ↪ Fin 12) {A B : Large D} (hAB : A ≠ B) :
    compatible (encode l A) (encode l B) = true :=
  beq_iff_eq.mpr (mask_linear (enumerate_encodes l A.1) (enumerate_encodes l B.1) (linear D hAB))

theorem meets_encodes (l : V ↪ Fin 12) {D : Circumstances} (A B : Large D) :
    meets (encode l A) (encode l B) = true ↔ (A.1 ∩ B.1).Nonempty := by
  unfold meets vertices encode disjoint
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hbit : ((block (enumerate l A.1)).vertices.testBit i &&
        (block (enumerate l B.1)).vertices.testBit i) with
    | false => rfl
    | true =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hbit
      obtain ⟨a, haA, hai⟩ := (enumerate_encodes l A.1 i).mp ((vertex_mask_bit _ _).mp ha)
      obtain ⟨b, hbB, hbi⟩ := (enumerate_encodes l B.1 i).mp ((vertex_mask_bit _ _).mp hb)
      have he : a = b := l.injective (Fin.ext (hai.trans hbi.symm))
      exact (hn ⟨a, mem_inter.mpr ⟨haA, he.symm ▸ hbB⟩⟩).elim
  · rintro ⟨v, hv⟩ hz
    exact block_disjoint_sound hz (l v).val
      ((enumerate_encodes l A.1 _).mpr ⟨v, (mem_inter.mp hv).1, rfl⟩)
      ((enumerate_encodes l B.1 _).mpr ⟨v, (mem_inter.mp hv).2, rfl⟩)

end C00H1PackedRows
end


section
/- Remove a two-block color by assigning its blocks to two distinct
singleton colors when each new pair is disjoint. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)

namespace C00DoubleIntoSingletons

private theorem singleton_unique (D : Circumstances) (s : Large D)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1) :
    ∀ t : Large D, Circumstances.c D t = Circumstances.c D s → t = s := by
  let C := cblk (Circumstances.c D) (Circumstances.c D s)
  have hsC : s ∈ C := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC : C = {s} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hsC) (by rw [card_singleton]; exact hs.le)
  intro t ht
  have htC : t ∈ C := mem_filter.mpr ⟨mem_attach _ _, ht⟩
  rw [hC, mem_singleton] at htC
  exact htC

private theorem disjoint_contradiction {D : Circumstances} {u v : Large D}
    (h : Disjoint u.1 v.1) (hm : (u.1 ∩ v.1).Nonempty) : False := by
  obtain ⟨p, hp⟩ := hm
  exact disjoint_left.mp h (mem_inter.mp hp).1 (mem_inter.mp hp).2

set_option maxHeartbeats 650000 in
theorem merge_singletons (D : Circumstances) (a b : Large D) (hab : a ≠ b)
    (ha : csz (Circumstances.c D) (Circumstances.c D a) = 1)
    (hb : csz (Circumstances.c D) (Circumstances.c D b) = 1)
    (hd : Disjoint a.1 b.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c b else c u
  have hc : c b ≠ c a := fun h => hab (singleton_unique D a ha b h).symm
  have hp : Proper p := by
    intro u v huv hmeet he
    by_cases h : u = a
    · subst u
      have hcol : c v = c b := by simpa [p, huv.symm] using he.symm
      have hv := singleton_unique D b hb v hcol
      exact disjoint_contradiction hd (hv ▸ hmeet)
    by_cases hv : v = a
    · subst v
      have hcol : c u = c b := by simpa [p, h] using he
      have hu := singleton_unique D b hb u hcol
      exact disjoint_contradiction hd.symm (hu ▸ hmeet)
    exact Circumstances.proper D u v huv hmeet (by simpa [p, h, hv] using he)
  have havoid (u : Large D) : p u ≠ c a := by
    by_cases h : u = a
    · simpa [p, h] using hc
    · simpa [p, h] using (fun he => h (singleton_unique D a ha u he) : c u ≠ c a)
  have hpos := csz_pos_of_no6 hp (Circumstances.noSix D) (c a)
  have he : cblk p (c a) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p (c a)).card at hpos
  rw [he, card_empty] at hpos
  omega

set_option maxHeartbeats 850000 in
theorem contradiction (D : Circumstances) (g : I) (a b s t : Large D)
    (hab : a ≠ b) (hst : s ≠ t) (hg : cblk (Circumstances.c D) g = {a, b})
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (ht : csz (Circumstances.c D) (Circumstances.c D t) = 1)
    (has : Disjoint a.1 s.1) (hbt : Disjoint b.1 t.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c s else if u = b then c t else c u
  have hsize : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hsg : c s ≠ g := fun he => by
    have hn : csz c (c s) = 1 := hs
    rw [he] at hn
    omega
  have htg : c t ≠ g := fun he => by
    have hn : csz c (c t) = 1 := ht
    rw [he] at hn
    omega
  have hcols : c s ≠ c t := fun he => hst (singleton_unique D t ht s he)
  have hp_a : p a = c s := by simp [p]
  have hp_b : p b = c t := by simp [p, hab.symm]
  have hp_other {u : Large D} (hua : u ≠ a) (hub : u ≠ b) : p u = c u := by simp [p, hua, hub]
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hua : u = a
    · subst u
      have hva : v ≠ a := huv.symm
      by_cases hvb : v = b
      · exact hcols (by simpa [hvb, hp_a, hp_b] using he)
      · rw [hp_a, hp_other hva hvb] at he
        have eq := singleton_unique D s hs v he.symm
        exact disjoint_contradiction has (eq ▸ hmeet)
    by_cases hub : u = b
    · subst u
      have hvb : v ≠ b := huv.symm
      by_cases hva : v = a
      · exact hcols (by simpa [hva, hp_a, hp_b] using he.symm)
      · rw [hp_b, hp_other hva hvb] at he
        have eq := singleton_unique D t ht v he.symm
        exact disjoint_contradiction hbt (eq ▸ hmeet)
    by_cases hva : v = a
    · subst v
      rw [hp_other hua hub, hp_a] at he
      have eq := singleton_unique D s hs u he
      exact disjoint_contradiction has.symm (eq ▸ hmeet)
    by_cases hvb : v = b
    · subst v
      rw [hp_other hua hub, hp_b] at he
      have eq := singleton_unique D t ht u he
      exact disjoint_contradiction hbt.symm (eq ▸ hmeet)
    rw [hp_other hua hub, hp_other hva hvb] at he
    exact Circumstances.proper D u v huv hmeet he
  have havoid (u : Large D) : p u ≠ g := by
    by_cases hua : u = a
    · rwa [hua, hp_a]
    by_cases hub : u = b
    · rwa [hub, hp_b]
    rw [hp_other hua hub]
    intro he
    have hu : u ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _, he⟩
    rw [hg, mem_insert, mem_singleton] at hu
    exact hu.elim hua hub
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have he : cblk p g = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p g).card at hpos
  rw [he, card_empty] at hpos
  omega

end C00DoubleIntoSingletons
end


section
/- Remove a color when each of its blocks can move to a singleton
color whose block is disjoint from it. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)

namespace C00IntoSingletons

set_option maxHeartbeats 800000 in
theorem contradiction (D : Circumstances) (g : I)
    (pick : {a : Large D // Circumstances.c D a = g} → Large D)
    (hs : ∀ a, csz (Circumstances.c D) (Circumstances.c D (pick a)) = 1)
    (hgo : ∀ a, Circumstances.c D (pick a) ≠ g)
    (hd : ∀ a, Disjoint a.val.val (pick a).val) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u =>
    if h : c u = g then c (pick ⟨u, h⟩) else c u
  have hmove {u : Large D} (hu : c u = g) : p u = c (pick ⟨u, hu⟩) :=
    dif_pos hu
  have hstay {u : Large D} (hu : c u ≠ g) : p u = c u := dif_neg hu
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hu : c u = g
    · rw [hmove hu] at he
      by_cases hv : c v = g
      · exact Circumstances.proper D u v huv hmeet (hu.trans hv.symm)
      · rw [hstay hv] at he
        have hp := singleton_unique D (pick ⟨u, hu⟩) (hs ⟨u, hu⟩) v he.symm
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨u, hu⟩) (mem_inter.mp hz).1 (hp ▸ (mem_inter.mp hz).2)
    · rw [hstay hu] at he
      by_cases hv : c v = g
      · rw [hmove hv] at he
        have hp := singleton_unique D (pick ⟨v, hv⟩) (hs ⟨v, hv⟩) u he
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨v, hv⟩) (mem_inter.mp hz).2 (hp ▸ (mem_inter.mp hz).1)
      · rw [hstay hv] at he
        exact Circumstances.proper D u v huv hmeet he
  have havoid (a : Large D) : p a ≠ g := by
    by_cases h : c a = g
    · exact (hmove h).symm ▸ hgo ⟨a, h⟩
    · rw [hstay h]
      exact h
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have hempty : cblk p g = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => havoid a (mem_filter.mp ha).2
  change 1 ≤ (cblk p g).card at hpos
  rw [hempty, card_empty] at hpos
  omega

end C00IntoSingletons
end


section
/- A balanced coloring cannot replace classes of sizes three, two,
and one by three compatible pairs. -/

open Finset
open scoped Classical
open private I Paint Proper cblk csz balScore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.balanced
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)

namespace C00BalanceExchange

set_option maxHeartbeats 1300000 in
theorem contradiction (D : Circumstances) (f g : I) (a b w s : Large D)
    (hf : csz (Circumstances.c D) f = 3)
    (hg : cblk (Circumstances.c D) g = {a, b}) (hab : a ≠ b)
    (hw : Circumstances.c D w = f)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hfg : f ≠ g) (has : Disjoint a.1 s.1) (hwb : Disjoint w.1 b.1) : False := by
  let c := Circumstances.c D
  let k := c s
  change c w = f at hw
  change csz c f = 3 at hf
  change csz c k = 1 at hs
  have hszG : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hkf : k ≠ f := by
    intro h
    change csz c k = 1 at hs
    rw [h, hf] at hs
    omega
  have hkg : k ≠ g := by
    intro h
    change csz c k = 1 at hs
    rw [h, hszG] at hs
    omega
  have ha : c a = g := (mem_filter.mp (show a ∈ cblk c g by rw [hg]; simp)).2
  have hb : c b = g := (mem_filter.mp (show b ∈ cblk c g by rw [hg]; simp)).2
  have haw : a ≠ w := fun h => hfg (hw.symm.trans (h ▸ ha))
  have hbw : b ≠ w := fun h => hfg (hw.symm.trans (h ▸ hb))
  have has' : a ≠ s := fun h => hkg ((congrArg c h).symm.trans ha)
  have hws' : w ≠ s := fun h => hkf ((congrArg c h).symm.trans hw)
  let p : Paint (Circumstances.M D) 7 := fun T =>
    if T = a then k else if T = w then g else c T
  have pa : p a = k := by simp [p]
  have pw : p w = g := by simp [p, haw.symm]
  have pcopy {T : Large D} (hTa : T ≠ a) (hTw : T ≠ w) : p T = c T := by simp [p, hTa, hTw]
  have pk_only {T : Large D} (hne : T ≠ a) (h : p T = k) : T = s := by
    have hn : T ≠ w := fun he => hkg (((he ▸ h).symm).trans pw)
    exact singleton_unique D s hs T ((pcopy hne hn).symm.trans h)
  have pg_only {T : Large D} (hne : T ≠ w) (h : p T = g) : T = b := by
    have hn : T ≠ a := fun he => hkg (pa.symm.trans (he ▸ h))
    have hm : T ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _, (pcopy hn hne).symm.trans h⟩
    rw [hg, mem_insert, mem_singleton] at hm
    exact hm.resolve_left hn
  have hp : Proper p := by
    intro T U hTU hmeet he
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvT, hvU⟩ := mem_inter.mp hv
    by_cases hTa : T = a
    · subst T
      have he' := pk_only hTU.symm (he.symm.trans pa)
      exact disjoint_left.mp has hvT (he' ▸ hvU)
    by_cases hTw : T = w
    · subst T
      have he' := pg_only hTU.symm (he.symm.trans pw)
      exact disjoint_left.mp hwb hvT (he' ▸ hvU)
    by_cases hUa : U = a
    · subst U
      have he' := pk_only hTa (he.trans pa)
      exact disjoint_left.mp has hvU (he' ▸ hvT)
    by_cases hUw : U = w
    · subst U
      have he' := pg_only hTw (he.trans pw)
      exact disjoint_left.mp hwb hvU (he' ▸ hvT)
    exact Circumstances.proper D T U hTU ⟨v, hv⟩
      ((pcopy hTa hTw).symm.trans (he.trans (pcopy hUa hUw)))
  have hwm : w ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hw⟩
  have hfSize : csz p f = 2 := by
    have he : cblk p f = (cblk c f).erase w := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_erase]
      by_cases hTa : T = a
      · subst T
        simp [pa, hkf, ha, hfg.symm]
      · by_cases hTw : T = w
        · subst T
          simp [pw, hfg.symm]
        · simp [pcopy hTa hTw, hTw]
    change (cblk p f).card = 2
    rw [he, card_erase_of_mem hwm]
    change csz c f - 1 = 2
    rw [hf]
  have hgSize : csz p g = 2 := by
    have he : cblk p g = {w, b} := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases hT : T = w
        · exact Or.inl hT
        · exact Or.inr (pg_only hT h)
      · rintro (rfl | rfl)
        · exact pw
        · exact (pcopy hab.symm hbw).trans hb
    change (cblk p g).card = 2
    rw [he, card_pair hbw.symm]
  have hkSize : csz p k = 2 := by
    have he : cblk p k = {a, s} := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases hT : T = a
        · exact Or.inl hT
        · exact Or.inr (pk_only hT h)
      · rintro (rfl | rfl)
        · exact pa
        · exact pcopy has'.symm hws'.symm
    change (cblk p k).card = 2
    rw [he, card_pair has']
  have hOther (i : I) (hif : i ≠ f) (hig : i ≠ g) (hik : i ≠ k) : csz p i = csz c i := by
    have he : cblk p i = cblk c i := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and]
      by_cases hTa : T = a
      · subst T
        simp [pa, ha, hig.symm, hik.symm]
      · by_cases hTw : T = w
        · subst T
          simp [pw, hw, hig.symm, hif.symm]
        · rw [pcopy hTa hTw]
    change (cblk p i).card = (cblk c i).card
    rw [he]
  have term (i : I) : csz p i * csz p i + (if i = f then 5 else 0) =
      csz c i * csz c i + (if i = k then 3 else 0) := by
    by_cases hif : i = f
    · subst i
      simp [hfSize, hf, hkf.symm]
    by_cases hig : i = g
    · subst i
      simp [hgSize, hszG, hfg.symm, hkg.symm]
    by_cases hik : i = k
    · subst i
      simp [hkSize, hs, k, hkf]
    simp [hOther i hif hig hik, hif, hik]
  have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => term i)
  rw [sum_add_distrib, sum_add_distrib] at sum
  have htotal : balScore p + 5 = balScore c + 3 := by
    simpa [balScore] using sum
  have h : balScore c ≤ balScore p := Circumstances.balanced D p hp
  omega

end C00BalanceExchange
end


section
/- The two color checks used in the finite positive-quad search. -/

open Finset
open scoped Classical
open private I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)

namespace C00H1ColorCuts

theorem all_singletons (D : Circumstances) (g : I) (hs : 1 < csz (Circumstances.c D) g)
    (S : List (Large D))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    ∃ a ∈ cblk (Circumstances.c D) g, ∀ b ∈ S, (a.1 ∩ b.1).Nonempty := by
  by_contra h
  have miss (a : {a : Large D // Circumstances.c D a = g}) :
      ∃ b ∈ S, ¬ (a.val.val ∩ b.1).Nonempty := by
    have hnot : ¬ ∀ b ∈ S, (a.val.val ∩ b.1).Nonempty :=
      fun hall => h ⟨a.val, mem_filter.mpr ⟨mem_attach _ _, a.2⟩, hall⟩
    obtain ⟨b, hb⟩ := not_forall.mp hnot
    exact ⟨b, (_root_.not_imp.mp hb).1, (_root_.not_imp.mp hb).2⟩
  let pick := fun a => Classical.choose (miss a)
  have hmem (a) : pick a ∈ S := (Classical.choose_spec (miss a)).1
  refine C00IntoSingletons.contradiction D g pick (fun a => hS _ (hmem a)) ?_ ?_
  · intro a he
    have ha := hS _ (hmem a)
    rw [he] at ha
    omega
  · intro a
    exact disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp (Classical.choose_spec (miss a)).2)

theorem double (D : Circumstances) (hc : colorSize D = 3) (g : I)
    (a b s : Large D) (hg : cblk (Circumstances.c D) g = {a, b}) (hab : a ≠ b)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (has : Disjoint a.1 s.1)
    (w : Large D) (hw : w ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D))) :
    (b.1 ∩ w.1).Nonempty := by
  by_contra h
  have hf : csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 3 := hc
  have hgs : csz (Circumstances.c D) g = 2 := by
    change (cblk (Circumstances.c D) g).card = 2
    rw [hg, card_pair hab]
  have hfg : SubA2Frame.i3 (Circumstances.labels D) ≠ g := by
    intro he
    rw [he] at hf
    omega
  apply C00BalanceExchange.contradiction D _ g a b w s hc hg hab (mem_filter.mp hw).2 hs hfg has
  rw [disjoint_comm, disjoint_iff_inter_eq_empty]
  exact not_nonempty_iff_eq_empty.mp h

theorem meets_distinguished (D : Circumstances) (hc : colorSize D = 3)
    (s w : Large D) (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hw : w ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D))) :
    (s.1 ∩ w.1).Nonempty := by
  rw [inter_comm]
  exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc hs hw
    (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)

end C00H1ColorCuts
end


section
/- A partition into ordered groups gives an enumerated combination
when its groups pass the local tests and have disjoint edge masks. -/

open C00NormalizedCertificate
open C00NormalizedCertificate (disjoint)
open C00H1QuadGeometryCheck (Row Family meets vertices rowEdges quadCount compatible compatibleWith combinedEdges groupKey orderedAfter pairsOK colorGroups missed)
open C00H1QuadGeometryCheck

namespace C00H1GroupedRows

private def validGroup (C S : Family) (rows : Family) : Prop :=
  (∀ a ∈ rows, a ∈ candidateRows ∧ (C ++ S).all (compatible a) = true) ∧
  rows.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true) ∧
  rows.any (fun a => !missed S a) = true ∧ pairsOK C S rows = true

private theorem disjoint_join (a b c : Nat) (hb : disjoint a b = true)
    (hc : disjoint a c = true) : disjoint a (b ||| c) = true := by
  unfold disjoint at *
  rw [beq_iff_eq] at hb hc ⊢
  rw [Nat.and_or_distrib_left, hb, hc]
  decide

private theorem disjoint_prefix {a : Row} {L : Family} {m : Nat}
    (h : ∀ b ∈ L, compatible a b = true) (hm : disjoint (rowEdges a) m = true) :
    disjoint (rowEdges a) (combinedEdges L m) = true := by
  induction L generalizing m with
  | nil => exact hm
  | cons b rest ih =>
    exact ih (fun c hc => h c (by simp [hc]))
      (disjoint_join _ _ _ hm (h b (by simp)))

private theorem quad_nonneg {r : Row} {rows : Family} (h : r ∈ rows) : r.2 ≤ quadCount rows := by
  induction rows with
  | nil => simp at h
  | cons a rest ih =>
    change r.2 ≤ a.2 + quadCount rest
    obtain rfl | h := List.mem_cons.mp h
    · omega
    · have hh := ih h
      omega

private theorem quad_append (xs ys : Family) :
    quadCount (xs ++ ys) = quadCount xs + quadCount ys := by
  simp [quadCount, List.sum_append]

private def follows (g h : Family) : Prop := orderedAfter (some (g.length, groupKey g)) h.length h = true

set_option maxHeartbeats 1200000 in
theorem valid_combination (C S : Family) (groups : List Family) (used : Nat)
    (previous : Option (Nat × Nat))
    (hhead : ∀ g, groups.head? = some g → orderedAfter previous g.length g = true)
    (horder : groups.Pairwise follows)
    (hgroups : ∀ g ∈ groups, validGroup C S g)
    (hcross : groups.Pairwise (fun g h => ∀ b ∈ g, ∀ a ∈ h, compatible a b = true))
    (hused : ∀ a ∈ groups.flatten, disjoint (rowEdges a) used = true) :
    ValidCombination C S (groups.map List.length) (quadCount groups.flatten) used previous groups := by
  induction groups generalizing used previous with
  | nil => simp [ValidCombination, quadCount]
  | cons g gs ih =>
    obtain ⟨ha, hrows, hhit, hp⟩ := hgroups g (by simp)
    simp only [List.map_cons, ValidCombination, List.flatten_cons, quad_append]
    refine ⟨colorGroups_complete rfl ?_ hrows (Nat.le_add_right _ _) hhit hp,
      hhead _ rfl, ?_, ?_⟩
    · intro a ha'
      have hq := quad_nonneg ha'
      exact ⟨(ha _ ha').1, by omega, (ha _ ha').2⟩
    · apply List.all_eq_true.mpr
      intro a ha
      exact hused a (by simp [ha])
    · rw [Nat.add_sub_cancel_left]
      refine ih (combinedEdges g used) _ ?_ (List.pairwise_cons.mp horder).2
        (fun a ha => hgroups _ (by simp [ha])) (List.pairwise_cons.mp hcross).2 ?_
      · intro a h
        exact (List.pairwise_cons.mp horder).1 a (List.mem_of_head? h)
      · intro a ha'
        obtain ⟨j, hj, hA⟩ := List.mem_flatten.mp ha'
        exact disjoint_prefix (fun b hb => (List.pairwise_cons.mp hcross).1 j hj b hb a hA)
          (hused a (by simp [ha']))

theorem disjoint_combined (g h : Family)
    (hsep : ∀ a ∈ g, ∀ b ∈ h, compatible a b = true) :
    ∀ a ∈ g, disjoint (rowEdges a) (combinedEdges h 0) = true := by
  intro a ha
  apply disjoint_prefix (hsep a ha)
  simp [disjoint]

end C00H1GroupedRows
end


section
/- A deterministic sort with a strict key order for lists of distinct
objects whose keys are injective on the list. -/

namespace C00H1SortKeys

variable {α : Type}

private def sorted (key : α → Nat) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (key a ≤ key b)

theorem perm (key : α → Nat) (xs : List α) : (sorted key xs).Perm xs :=
  List.mergeSort_perm _ _

theorem keys_nondec (key : α → Nat) (xs : List α) :
    (sorted key xs).Pairwise (fun a b => key a ≤ key b) := by
  simpa [sorted] using (List.pairwise_mergeSort
    (le := fun a b : α => decide (key a ≤ key b))
    (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact Nat.le_total (key a) (key b)) xs)

theorem keys_strict (key : α → Nat) (xs : List α)
    (hn : xs.Nodup) (hi : ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b) :
    (sorted key xs).Pairwise (fun a b => key a < key b) := by
  have hle := keys_nondec key xs
  have hd := (perm key xs).nodup_iff.mpr hn
  have hm : ∀ a ∈ sorted key xs, ∀ b ∈ sorted key xs, key a = key b → a = b :=
    fun a ha b hb => hi a ((perm key xs).mem_iff.mp ha) b ((perm key xs).mem_iff.mp hb)
  generalize sorted key xs = ys at hle hd hm ⊢
  induction ys with
  | nil => simp
  | cons a ys ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hle).2 (List.nodup_cons.mp hd).2
      (fun b hb c hc => hm b (by simp [hb]) c (by simp [hc]))⟩
    intro b hb
    have he : key a ≠ key b := fun e => (List.nodup_cons.mp hd).1
      (hm a (by simp) b (by simp [hb]) e ▸ hb)
    exact lt_of_le_of_ne ((List.pairwise_cons.mp hle).1 b hb) he

end C00H1SortKeys
end


section
/- The size distribution of the six colors other than a three-block
distinguished color. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NormalizeGeometry (classUpper)

namespace C00H1Palettes

private def otherColors (D : Circumstances) : Finset I :=
  univ.erase (SubA2Frame.i3 (Circumstances.labels D))

private def ofSize (D : Circumstances) (n : Nat) : Finset I :=
  (otherColors D).filter fun i => csz (Circumstances.c D) i = n

set_option maxHeartbeats 800000 in
theorem count (D : Circumstances) (hc : colorSize D = 3) :
    (ofSize D 1).card + (ofSize D 2).card + (ofSize D 3).card = 6 ∧
    (ofSize D 1).card + 2 * (ofSize D 2).card + 3 * (ofSize D 3).card + 3 =
      (Triples (Circumstances.M D)).card := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let A := ofSize D 1
  let B := ofSize D 2
  let C := ofSize D 3
  let R := otherColors D
  have hR : R.card = 6 := by simp [R, otherColors]
  have hfilter (n : Nat) (i : I) : i ∈ ofSize D n ↔ i ∈ R ∧ csz c i = n := mem_filter
  have hre : A ∪ B ∪ C = R := by
    ext i
    simp only [A, B, C, mem_union, hfilter]
    constructor
    · rintro ((ha | hb) | hc)
      · exact ha.1
      · exact hb.1
      · exact hc.1
    · intro hi
      have hp := Circumstances.nonemptyColors D i
      have hiF : i ≠ f := (mem_erase.mp hi).1
      have hle := classUpper D hiF
      change 1 ≤ csz c i at hp
      change csz c i ≤ 3 at hle
      by_cases h1 : csz c i = 1
      · exact Or.inl (Or.inl ⟨hi, h1⟩)
      by_cases h2 : csz c i = 2
      · exact Or.inl (Or.inr ⟨hi, h2⟩)
      · exact Or.inr ⟨hi, show csz c i = 3 by omega⟩
  have hdAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    have h1 := ((hfilter 1 i).mp hi).2
    have h2 := ((hfilter 2 i).mp hj).2
    omega
  have hdC : Disjoint (A ∪ B) C := disjoint_left.mpr fun i hi hj => by
    have h3 := ((hfilter 3 i).mp hj).2
    rcases mem_union.mp hi with h | h
    · have h1 := ((hfilter 1 i).mp h).2
      omega
    · have h2 := ((hfilter 2 i).mp h).2
      omega
  have hcards : A.card + B.card + C.card = 6 := by
    rw [← card_union_of_disjoint hdAB, ← card_union_of_disjoint hdC, hre, hR]
  have hsum (n : Nat) : (∑ i ∈ ofSize D n, csz c i) = n * (ofSize D n).card := by
    rw [sum_congr rfl (fun i hi => ((hfilter n i).mp hi).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hcard : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), show csz c f = 3 from hc] at hcard
  change 3 + (∑ i ∈ R, csz c i) = (Triples (Circumstances.M D)).card at hcard
  rw [← hre, sum_union hdC, sum_union hdAB] at hcard
  change 3 + (((∑ i ∈ ofSize D 1, csz c i) + ∑ i ∈ ofSize D 2, csz c i) +
    (∑ i ∈ ofSize D 3, csz c i)) = (Triples (Circumstances.M D)).card at hcard
  rw [hsum 1, hsum 2, hsum 3] at hcard
  exact ⟨hcards, by omega⟩

end C00H1Palettes
end


section
/- Sort the blocks of each color and the colors of each size. -/

open Finset C00H1PackedRows C00H1Palettes
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00H1QuadGeometryCheck (Row Family vertices meets compatible missed pairsOK groupKey orderedAfter)
open C00NormalizeGeometry (proper_disjoint)

namespace C00H1ActualGroups

private noncomputable def key (l : V ↪ Fin 12) {D : Circumstances} (A : Large D) : Nat :=
  vertices (encode l A)

private noncomputable def blocks (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) : List (Large D) :=
  C00H1SortKeys.sorted (key l) U.toList

theorem blocks_mem (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) (A : Large D) :
    A ∈ blocks D l U ↔ A ∈ U :=
  (C00H1SortKeys.perm _ _).mem_iff.trans mem_toList

theorem blocks_length (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).length = U.card :=
  (C00H1SortKeys.perm _ _).length_eq.trans (length_toList U)

theorem blocks_sorted (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).Pairwise (fun a b => key l a < key l b) :=
  C00H1SortKeys.keys_strict (key l) U.toList (nodup_toList _) (fun _ _ _ _ h => vertices_injective l D h)

theorem blocks_nodup (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).Nodup :=
  (C00H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _)

private noncomputable def group (D : Circumstances) (l : V ↪ Fin 12) (i : I) :=
  blocks D l (cblk (Circumstances.c D) i)

private noncomputable def groupStart (D : Circumstances) (l : V ↪ Fin 12) (i : I) : Nat :=
  groupKey ((group D l i).map (encode l))

theorem group_mem (D : Circumstances) (l : V ↪ Fin 12) (i : I) (A : Large D) :
    A ∈ group D l i ↔ Circumstances.c D A = i := by
  simp [group, blocks_mem, cblk]

theorem group_length (D : Circumstances) (l : V ↪ Fin 12) (i : I) :
    (group D l i).length = csz (Circumstances.c D) i :=
  blocks_length D l _

theorem group_key_inj (D : Circumstances) (l : V ↪ Fin 12)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    Function.Injective (groupStart D l) := by
  intro i j h
  have hi : (group D l i).length ≠ 0 := by rw [group_length]; exact ne_of_gt (positive i)
  have hj : (group D l j).length ≠ 0 := by rw [group_length]; exact ne_of_gt (positive j)
  obtain ⟨A, as, hi'⟩ := List.exists_cons_of_ne_nil (l := group D l i) (fun he => hi (by simp [he]))
  obtain ⟨B, bs, hj'⟩ := List.exists_cons_of_ne_nil (l := group D l j) (fun he => hj (by simp [he]))
  have hAi := (group_mem D l i A).mp (by rw [hi']; simp)
  have hBj := (group_mem D l j B).mp (by rw [hj']; simp)
  unfold groupStart at h
  rw [hi', hj'] at h
  have he := vertices_injective l D (show vertices (encode l A) = vertices (encode l B) from h)
  exact hAi.symm.trans ((congrArg (Circumstances.c D) he).trans hBj)

private noncomputable def colors (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) : List I :=
  C00H1SortKeys.sorted (groupStart D l) (ofSize D n).toList

theorem colors_mem (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) (i : I) :
    i ∈ colors D l n ↔ i ∈ ofSize D n :=
  (C00H1SortKeys.perm _ _).mem_iff.trans mem_toList

theorem colors_sorted (D : Circumstances) (l : V ↪ Fin 12) (n : Nat)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    (colors D l n).Pairwise (fun i j => groupStart D l i < groupStart D l j) :=
  C00H1SortKeys.keys_strict _ _ (nodup_toList _) (fun _ _ _ _ h => group_key_inj D l positive h)

theorem colors_nodup (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) :
    (colors D l n).Nodup :=
  (C00H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _)

theorem group_sizes (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) :
    ((colors D l n).map fun i => ((group D l i).map (encode l)).length) =
      List.replicate (ofSize D n).card n := by
  rw [← length_toList, ← (C00H1SortKeys.perm (groupStart D l) (ofSize D n).toList).length_eq,
    ← List.map_const']
  apply List.map_congr_left
  intro i hi
  rw [List.length_map, group_length]
  exact (mem_filter.mp ((colors_mem D l n i).mp hi)).2

theorem ordered (D : Circumstances) (l : V ↪ Fin 12)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    ((colors D l 2 ++ colors D l 3).map fun i => (group D l i).map (encode l)).Pairwise
      C00H1GroupedRows.follows := by
  rw [List.pairwise_map, List.pairwise_append]
  have lens {n i} (h : i ∈ colors D l n) : ((group D l i).map (encode l)).length = n := by
    rw [List.length_map, group_length]
    exact (mem_filter.mp ((colors_mem D l n i).mp h)).2
  refine ⟨?_, ?_, ?_⟩
  · apply List.Pairwise.imp_of_mem _ (colors_sorted D l 2 positive)
    intro i j hi hj h
    simp [C00H1GroupedRows.follows, orderedAfter, lens hi, lens hj, groupStart] at *
    exact h
  · apply List.Pairwise.imp_of_mem _ (colors_sorted D l 3 positive)
    intro i j hi hj h
    simp [C00H1GroupedRows.follows, orderedAfter, lens hi, lens hj, groupStart] at *
    exact h
  · intro i hi j hj
    simp [C00H1GroupedRows.follows, orderedAfter, lens hi, lens hj]

theorem colors_pairwise_ne (D : Circumstances) (l : V ↪ Fin 12) :
    (colors D l 2 ++ colors D l 3).Pairwise (· ≠ ·) := by
  rw [List.pairwise_append]
  exact ⟨colors_nodup D l 2, colors_nodup D l 3, fun i hi j hj he => by
    have h2 := (mem_filter.mp ((colors_mem D l 2 i).mp hi)).2
    have h3 := (mem_filter.mp ((colors_mem D l 3 j).mp hj)).2
    rw [he] at h2
    omega⟩

end C00H1ActualGroups
end


section
/- Relate each of the packed color-group tests to the original coloring. -/

open Finset C00H1PackedRows C00H1ActualGroups
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels Circumstances.x colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00H1QuadGeometryCheck (Family vertices meets compatible missed pairsOK)
open C00NormalizeGeometry (proper_disjoint)

namespace C00H1ValidGroups

private theorem disjoint_iff_not_meets (D : Circumstances) (l : V ↪ Fin 12) (a b : Large D) :
    Disjoint a.1 b.1 ↔ (!meets (encode l a) (encode l b)) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, meets_encodes, disjoint_iff_inter_eq_empty,
    not_nonempty_iff_eq_empty]

private theorem encoded_meets_all (D : Circumstances) (l : V ↪ Fin 12) (a : Large D)
    (xs : List (Large D)) :
    (xs.map (encode l)).all (meets (encode l a)) = true ↔ ∀ b ∈ xs, (a.1 ∩ b.1).Nonempty := by
  simp only [List.all_map, List.all_eq_true, Function.comp_apply, meets_encodes]

private theorem missed_pick (D : Circumstances) (l : V ↪ Fin 12) (a : Large D)
    (xs : List (Large D)) (h : missed (xs.map (encode l)) (encode l a) = true) :
    ∃ s ∈ xs, Disjoint a.1 s.1 := by
  unfold missed at h
  rw [Bool.not_eq_true', ← Bool.not_eq_true, encoded_meets_all] at h
  obtain ⟨s, hnot⟩ := not_forall.mp h
  obtain ⟨hs, hd⟩ := _root_.not_imp.mp hnot
  exact ⟨s, hs, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)⟩

private theorem pair_check (D : Circumstances) (hc : colorSize D = 3) (l : V ↪ Fin 12)
    (C S : List (Large D)) (g : I)
    (hC : ∀ a ∈ C, a ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    pairsOK (C.map (encode l)) (S.map (encode l)) ((group D l g).map (encode l)) = true := by
  have aux (a b : Large D) (hab : a ≠ b) (hg : cblk (Circumstances.c D) g = {a, b}) :
      (!missed (S.map (encode l)) (encode l a) ||
      (C.map (encode l)).all (meets (encode l b))) = true := by
    cases h : missed (S.map (encode l)) (encode l a)
    · simp [h]
    · obtain ⟨s, hsm, hd⟩ := missed_pick D l a S h
      simp only [h, Bool.not_true, Bool.false_or, encoded_meets_all]
      exact fun w hw => C00H1ColorCuts.double D hc g a b s hg hab (hS s hsm) hd w (hC w hw)
  rcases hg : group D l g with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  all_goals try rfl
  have hab : a ≠ b := by
    have hn := blocks_nodup D l (cblk (Circumstances.c D) g)
    change (group D l g).Nodup at hn
    rw [hg] at hn
    exact fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have hG : cblk (Circumstances.c D) g = {a, b} := by
    ext w
    rw [← blocks_mem D l]
    change w ∈ group D l g ↔ w ∈ ({a, b} : Finset (Large D))
    rw [hg]
    simp
  have hG' : cblk (Circumstances.c D) g = {b, a} := hG.trans (pair_comm _ _)
  change (_ && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨aux a b hab hG, aux b a hab.symm hG'⟩

set_option maxHeartbeats 1200000 in
theorem local_tests (D : Circumstances) (hc : colorSize D = 3) (l : V ↪ Fin 12)
    (hx : (l (Circumstances.x D)).val = 0) (C S : List (Large D)) (g : I)
    (hg : g ≠ SubA2Frame.i3 (Circumstances.labels D)) (hg2 : 1 < csz (Circumstances.c D) g)
    (hC : ∀ a ∈ C, a ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    C00H1GroupedRows.validGroup (C.map (encode l)) (S.map (encode l))
      ((group D l g).map (encode l)) := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  have to_color (a) (ha : a ∈ group D l g) : c a = g := (group_mem D l g a).mp ha
  have hCcolor (a) (ha : a ∈ C) : c a = f := (mem_filter.mp (hC a ha)).2
  refine ⟨?_, ?_, ?_, pair_check D hc l C S g hC hS⟩
  · intro row hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have hne : a ≠ SubA2Frame.Tx (Circumstances.labels D) := by
      intro he
      exact hg ((to_color a ha).symm.trans (he.symm ▸ SubA2Frame.hTxc (Circumstances.labels D)))
    refine ⟨candidate D l hx a hne, ?_⟩
    rw [← List.map_append]
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    apply linear_encodes D l
    intro he
    rcases List.mem_append.mp hb with hb | hb
    · exact hg ((to_color a ha).symm.trans (he.symm ▸ hCcolor b hb))
    · have hs := hS b hb
      change csz c (c b) = 1 at hs
      rw [← he, to_color a ha] at hs
      exact (Nat.ne_of_gt hg2 hs).elim
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (blocks_sorted D l (cblk c g))
    intro a b ha hb hab
    exact ⟨hab, (disjoint_iff_not_meets D l a b).mp (proper_disjoint D
      ((blocks_mem D l _ _).mp ha) ((blocks_mem D l _ _).mp hb)
      (fun he => (Nat.ne_of_lt hab) (congrArg (key l) he)))⟩
  · obtain ⟨a, ha, hh⟩ := C00H1ColorCuts.all_singletons D g hg2 S hS
    apply List.any_eq_true.mpr
    refine ⟨encode l a, List.mem_map.mpr ⟨a, (blocks_mem D l _ _).mpr ha, rfl⟩, ?_⟩
    simp only [missed, Bool.not_not, encoded_meets_all]
    exact hh

end C00H1ValidGroups
end


section
/- A three-block distinguished color and three singleton triples
force one of two other double colors to be removable. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)
open C00NormalizeGeometry (proper_disjoint)

namespace C00ThreeSingletonColors

private def singles (D : Circumstances) : Finset (Large D) :=
  univ.filter fun s => csz (Circumstances.c D) (Circumstances.c D s) = 1

end C00ThreeSingletonColors
end


section
/- Partition the actual blocks into the distinguished class, the
singletons with the root first, and the remaining sorted colors. -/

open Finset C00H1PackedRows C00H1ActualGroups C00H1Palettes
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels colorSize Circumstances.nonemptyColors
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizeGeometry (classUpper)
open C00DoubleIntoSingletons (singleton_unique)
open C00ThreeSingletonColors (singles)
open C00H1QuadGeometryCheck (quadCount)

namespace C00H1Partition

theorem singleton_count (D : Circumstances) (hc : colorSize D = 3) :
    (singles D).card = (ofSize D 1).card := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  have hf : csz c f = 3 := hc
  have hImage : (singles D).image c = ofSize D 1 := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
      have h1 : csz c (c a) = 1 := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => by rw [show c a = f from he, hf] at h1; omega,
        mem_univ _⟩, h1⟩
    · intro hg
      have h1 : csz c g = 1 := (mem_filter.mp hg).2
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (cblk c g).card by
        change 0 < csz c g
        rw [h1]
        decide)
      have he : c a = g := (mem_filter.mp ha).2
      have hsize : csz (Circumstances.c D) (Circumstances.c D a) = 1 := by
        change csz c (c a) = 1
        rwa [he]
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hsize⟩, he⟩
  rw [← hImage, card_image_of_injOn]
  intro a ha b _ he
  exact (singleton_unique D a (mem_filter.mp ha).2 b he.symm).symm

private noncomputable def distinguished (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s) :
    List (Large D) :=
  [SubA2Frame.Tx (Circumstances.labels D), base.left, base.right]

private noncomputable def singletonRows (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s) :
    List (Large D) :=
  s :: blocks D base.label.toEmbedding ((singles D).erase s)

private noncomputable def otherGroups (D : Circumstances) (l : V ↪ Fin 12) : List (List (Large D)) :=
  (colors D l 2 ++ colors D l 3).map (group D l)

theorem distinguished_mem (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s) (A : Large D) :
    A ∈ distinguished D s base ↔ Circumstances.c D A = SubA2Frame.i3 (Circumstances.labels D) := by
  have h : A ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) ↔
      Circumstances.c D A = SubA2Frame.i3 (Circumstances.labels D) := by simp [cblk]
  rw [← h, base.classEq]
  simp [distinguished]

theorem singleton_mem (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s)
    (hs : s ∈ singles D) (A : Large D) :
    A ∈ singletonRows D s base ↔ csz (Circumstances.c D) (Circumstances.c D A) = 1 := by
  rw [singletonRows, List.mem_cons, blocks_mem, ← mem_insert, insert_erase hs]
  simp [singles]

theorem other_mem (D : Circumstances) (l : V ↪ Fin 12) (A : Large D) :
    A ∈ (otherGroups D l).flatten ↔
      Circumstances.c D A ≠ SubA2Frame.i3 (Circumstances.labels D) ∧
      1 < csz (Circumstances.c D) (Circumstances.c D A) := by
  have hc1 := Circumstances.nonemptyColors D (Circumstances.c D A)
  rw [otherGroups, List.mem_flatten]
  constructor
  · rintro ⟨g, hg, hA⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [(group_mem D l _ _).mp hA]
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨hR, hn⟩ := mem_filter.mp ((colors_mem D l 2 i).mp h)
      exact ⟨(mem_erase.mp hR).1, by omega⟩
    · obtain ⟨hR, hn⟩ := mem_filter.mp ((colors_mem D l 3 i).mp h)
      exact ⟨(mem_erase.mp hR).1, by omega⟩
  · intro ⟨hf, h2⟩
    let i := Circumstances.c D A
    change 1 < csz (Circumstances.c D) i at h2
    have hi : csz (Circumstances.c D) i ≤ 3 := classUpper D hf
    refine ⟨group D l i, List.mem_map.mpr ⟨i, ?_, rfl⟩, (group_mem D l i A).mpr rfl⟩
    have hR : i ∈ otherColors D := mem_erase.mpr ⟨hf, mem_univ i⟩
    by_cases he : csz (Circumstances.c D) i = 2
    · exact List.mem_append_left _ ((colors_mem D l 2 i).mpr (mem_filter.mpr ⟨hR, he⟩))
    · exact List.mem_append_right _ ((colors_mem D l 3 i).mpr (mem_filter.mpr ⟨hR, by omega⟩))

theorem partitions (D : Circumstances) (hc : colorSize D = 3) (s : Large D)
    (base : C00H1NormalizedBase.Base D s) (hs : s ∈ singles D) :
    (distinguished D s base ++ singletonRows D s base ++ (otherGroups D base.label.toEmbedding).flatten).Perm
      (univ : Finset (Large D)).toList := by
  let l := base.label.toEmbedding
  let C := distinguished D s base
  let S := singletonRows D s base
  let rest := (otherGroups D l).flatten
  have hC : C.Nodup := by
    simp [C, distinguished, base.leftTx.symm, base.rightTx.symm, base.distinct]
  have hS : S.Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun h => (mem_erase.mp ((blocks_mem D l _ _).mp h)).1 rfl, blocks_nodup D l _⟩
  have hR : rest.Nodup := by
    apply List.nodup_flatten.mpr
    rw [otherGroups]
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      exact blocks_nodup D l _
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ (colors_pairwise_ne D l)
      intro i j hne a hai haj
      exact hne (((group_mem D l i a).mp hai).symm.trans ((group_mem D l j a).mp haj))
  have hcs : (C ++ S).Nodup := List.nodup_append'.mpr ⟨hC, hS, fun a ha hb => by
    have he := (distinguished_mem D s base a).mp ha
    have h1 := (singleton_mem D s base hs a).mp hb
    rw [he, show csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 3 from hc] at h1
    omega⟩
  have hCR : List.Disjoint (C ++ S) rest := by
    intro a ha hb
    obtain ⟨hf, h2⟩ := (other_mem D l a).mp hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hf ((distinguished_mem D s base a).mp ha)
    · have h1 := (singleton_mem D s base hs a).mp ha
      omega
  apply (List.perm_ext_iff_of_nodup (List.nodup_append'.mpr ⟨hcs, hR, hCR⟩) (nodup_toList _)).mpr
  intro a
  change a ∈ ((distinguished D s base ++ singletonRows D s base) ++
    (otherGroups D l).flatten) ↔ a ∈ (univ : Finset (Large D)).toList
  simp only [List.mem_append, distinguished_mem, singleton_mem D s base hs, other_mem, mem_toList, mem_univ, iff_true]
  have hpos := Circumstances.nonemptyColors D (Circumstances.c D a)
  by_cases hf : Circumstances.c D a = SubA2Frame.i3 (Circumstances.labels D)
  · exact Or.inl (Or.inl hf)
  by_cases h1 : csz (Circumstances.c D) (Circumstances.c D a) = 1
  · exact Or.inl (Or.inr h1)
  · exact Or.inr ⟨hf, by omega⟩

end C00H1Partition
end


section
/- The base and singleton clique appear in the enumeration under the
normalization with the selected singleton triple first. -/

open Finset C00EncodedFamily C00H1PackedRows C00H1ActualGroups C00H1Partition
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hw3x SubA2Frame.hw4x
  SubA2Frame.hw34 SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizedCertificate (block)
open C00ThreeSingletonColors (singles)
open C00H1QuadGeometryCheck (Family vertices c0Rows firstSingleton singletonCandidates singletonCliques meets compatible)

namespace C00H1PackedBase

private theorem row_eq {D : Circumstances} (l : V ↪ Fin 12) (A : Large D)
    (vs : List Nat) (h : Encodes l vs A.1) :
    (encode l A).1 = block vs :=
  C00MaskBridge.block_eq_of_mem (fun i => (enumerate_encodes l A.1 i).trans (h i).symm)

theorem distinguished_eq (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s) :
    (distinguished D s base).map (encode base.label.toEmbedding) = c0Rows base.leftQuad base.rightQuad := by
  let L := Circumstances.labels D
  have hTx : (SubA2Frame.Tx L).1.card ≠ 4 := by
    rw [SubA2Frame.hTx_eq L]
    simp [Ne.symm (SubA2Frame.hw3x L), Ne.symm (SubA2Frame.hw4x L), SubA2Frame.hw34 L]
  have hA : encode base.label.toEmbedding base.left =
      (block (List.range' 3 (if base.leftQuad then 4 else 3)), if base.leftQuad then 1 else 0) := by
    apply Prod.ext
    · exact row_eq _ _ _ base.encLeft
    · cases ha : base.leftQuad <;> simp [encode, base.leftSize, ha]
  have hB : encode base.label.toEmbedding base.right =
      (block (List.range' (if base.leftQuad then 7 else 6) (if base.rightQuad then 4 else 3)),
        if base.rightQuad then 1 else 0) := by
    apply Prod.ext
    · exact row_eq _ _ _ base.encRight
    · cases hb : base.rightQuad <;> simp [encode, base.rightSize, hb]
  have hT : encode base.label.toEmbedding (SubA2Frame.Tx L) = (block [0, 1, 2], 0) := by
    apply Prod.ext
    · exact row_eq _ _ _ base.tx
    · simp [encode, hTx]
  simp only [distinguished, List.map_cons, List.map_nil]
  change encode base.label.toEmbedding (SubA2Frame.Tx L) :: _ = _
  rw [hT, hA, hB]
  cases base.leftQuad <;> cases base.rightQuad <;> rfl

theorem singleton_eq (D : Circumstances) (s : Large D) (base : C00H1NormalizedBase.Base D s)
    (h3 : s.1.card = 3) :
    encode base.label.toEmbedding s = firstSingleton base.leftQuad := by
  have h := row_eq _ _ _ base.singleton
  apply Prod.ext
  · exact h
  · simp [encode, firstSingleton, h3]

set_option maxHeartbeats 1600000 in
theorem singleton_certificate (D : Circumstances) (hc : colorSize D = 3) (s : Large D)
    (base : C00H1NormalizedBase.Base D s) (hs : s ∈ singles D) (h3 : s.1.card = 3) :
    (singletonRows D s base).map (encode base.label.toEmbedding) ∈
      singletonCliques base.leftQuad base.rightQuad (singles D).card := by
  let l := base.label.toEmbedding
  let U := (singles D).erase s
  let C := distinguished D s base
  let tail := blocks D l U
  have hf : csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 3 := hc
  have sc (A : Large D) (ha : A ∈ singles D) :
      csz (Circumstances.c D) (Circumstances.c D A) = 1 := (mem_filter.mp ha).2
  have hS (A : Large D) (ha : A ∈ tail) : A ≠ s ∧ A ∈ singles D :=
    mem_erase.mp ((blocks_mem D l U A).mp ha)
  have hC (A : Large D) (ha : A ∈ C) :
      A ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) :=
    mem_filter.mpr ⟨mem_attach _ _, (distinguished_mem D s base A).mp ha⟩
  have separated (A B : Large D) (ha : A ∈ singles D) (hB : B ∈ C) : A ≠ B := by
    intro he
    have h1 := sc A ha
    rw [he, (distinguished_mem D s base B).mp hB, hf] at h1
    omega
  have clique (A B : Large D) (ha : A ∈ singles D) (hb : B ∈ singles D) (hne : A ≠ B) :
      meets (encode l A) (encode l B) = true := by
    apply (meets_encodes l A B).mpr
    by_contra h
    exact C00DoubleIntoSingletons.merge_singletons D A B hne (sc A ha) (sc B hb)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
  change encode l s :: tail.map (encode l) ∈ _
  rw [singleton_eq D s base h3]
  apply C00H1QuadGeometryCheck.singletonCliques_complete
  · rw [List.length_map, blocks_length, card_erase_of_mem hs]
    have hpos := card_pos.mpr ⟨s, hs⟩
    omega
  · intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    have ⟨has, has'⟩ := hS a ha
    have hTxC : SubA2Frame.Tx (Circumstances.labels D) ∈ C := by simp [C, distinguished]
    have hCandidate := candidate D l base.label_x a (separated a _ has' hTxC)
    apply List.mem_filter.mpr
    refine ⟨hCandidate, ?_⟩
    rw [← distinguished_eq D s base, ← singleton_eq D s base h3]
    simp only [Bool.and_eq_true, List.all_cons]
    refine ⟨⟨?_, linear_encodes D l has, ?_⟩, clique a s has' hs has⟩
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact (meets_encodes l a b).mpr (C00H1ColorCuts.meets_distinguished D hc a b (sc a has') (hC b hb))
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact linear_encodes D l (separated a b has' hb)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (blocks_sorted D l U)
    intro a b ha hb hab
    have hne : a ≠ b := fun he => (Nat.ne_of_lt hab) (congrArg (key l) he)
    exact ⟨hab, Bool.and_eq_true_iff.mpr ⟨clique a b (hS a ha).2 (hS b hb).2 hne,
      linear_encodes D l hne⟩⟩

end C00H1PackedBase
end


section
/- A balanced seven-coloring with a three-block color cannot coexist
with a proper seven-coloring whose colors have at most two blocks. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Triples Paint Proper cblk csz balScore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.balanced Circumstances.nonemptyColors Circumstances.noSix colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00BalancedPairs

private theorem size_sum (D : Circumstances) (p : Paint (Circumstances.M D) 7) :
    ∑ i : I, csz p i = (Triples (Circumstances.M D)).card := by
  simpa only [csz, cblk, card_attach] using
    (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
      (t := (univ : Finset I)) (f := p) (fun _ _ => mem_univ _)).symm

private theorem square_lower {n : Nat} (hn : 1 ≤ n) : 3 * n ≤ n * n + 2 := by
  by_cases h1 : n = 1
  · simp [h1]
  by_cases h2 : n = 2
  · simp [h2]
  have h3 : 3 ≤ n := by omega
  have h := Nat.mul_le_mul_right n h3
  omega

private theorem square_small {n : Nat} (hpos : 1 ≤ n) (hn : n ≤ 2) : 3 * n = n * n + 2 := by
  interval_cases n <;> decide

set_option maxHeartbeats 700000 in
theorem contradiction_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (p : Paint (Circumstances.M D) 7) (hp : Proper p) (hsize : ∀ i, csz p i ≤ 2) : False := by
  let c := Circumstances.c D
  let n := (Triples (Circumstances.M D)).card
  have hpPos (i : I) : 1 ≤ csz p i := csz_pos_of_no6 hp (Circumstances.noSix D) i
  have hCscore : (∑ i : I, 3 * csz c i) < ∑ i : I, (csz c i * csz c i + 2) := by
    apply sum_lt_sum (fun i _ => square_lower (Circumstances.nonemptyColors D i))
    have hf : 3 ≤ csz c f := hc
    refine ⟨f, mem_univ f, ?_⟩
    change 3 * csz c f < csz c f * csz c f + 2
    exact (Nat.mul_le_mul_right (csz c f) hf).trans_lt (Nat.lt_add_of_pos_right (by decide))
  have hPscore : (∑ i : I, 3 * csz p i) = ∑ i : I, (csz p i * csz p i + 2) :=
    sum_congr rfl fun i _ => square_small (hpPos i) (hsize i)
  rw [← mul_sum, size_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin] at hCscore hPscore
  change 3 * n < balScore c + 7 * 2 at hCscore
  change 3 * n = balScore p + 7 * 2 at hPscore
  have hb := Circumstances.balanced D p hp
  change balScore c ≤ balScore p at hb
  omega

theorem contradiction (D : Circumstances) (hc : 3 ≤ colorSize D)
    (p : Paint (Circumstances.M D) 7) (hp : Proper p) (hsize : ∀ i, csz p i ≤ 2) : False :=
  contradiction_at D (SubA2Frame.i3 (Circumstances.labels D)) hc p hp hsize

set_option maxHeartbeats 900000 in
/- Each group becomes one color. Singleton groups carry no disjointness premise. -/
theorem of_groups_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (groups : List (List (Large D))) (hlen : groups.length = 7)
    (hcover : ∀ a : Large D, a ∈ groups.flatten)
    (hsize : ∀ g ∈ groups, g.length ≤ 2)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1)) : False := by
  have located (a : Large D) : ∃ i : Fin groups.length, a ∈ groups[i] := by
    obtain ⟨g, hg, ha⟩ := List.mem_flatten.mp (hcover a)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i, hi⟩, he.symm ▸ ha⟩
  let pos (a : Large D) : Fin groups.length := (located a).choose
  let c : Paint (Circumstances.M D) 7 := fun a => Fin.cast hlen (pos a)
  have loc (a : Large D) : a ∈ groups[pos a] := (located a).choose_spec
  have proper : Proper c := by
    intro a b hab hmeet he
    have he' : pos a = pos b := Fin.ext (congrArg (fun i : I => i.val) he)
    let row := groups.get (pos a)
    have ha : a ∈ row := loc a
    have hb : b ∈ row :=
      Eq.mp (congrArg (fun k : Fin groups.length => b ∈ groups.get k) he'.symm) (loc b)
    have h : row.Pairwise (fun p q => Disjoint p.1 q.1) :=
      hdisj _ (List.getElem_mem (pos a).isLt)
    obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
    have hne : i ≠ j := fun h => by
      subst j
      exact hab (hai.symm.trans hbj)
    obtain ⟨v, hv⟩ := hmeet
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn : Disjoint a.1 b.1 := by
        simpa only [hai,hbj] using List.pairwise_iff_getElem.mp h i j hi hj hlt
      exact disjoint_left.mp hn (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · have hn : Disjoint b.1 a.1 := by
        simpa only [hai,hbj] using List.pairwise_iff_getElem.mp h j i hj hi hgt
      exact disjoint_left.mp hn (mem_inter.mp hv).2 (mem_inter.mp hv).1
  refine contradiction_at D f hc c proper ?_
  intro i
  let j : Fin groups.length := Fin.cast hlen.symm i
  have hsub : cblk c i ⊆ groups[j].toFinset := by
    intro a ha
    have he := (mem_filter.mp ha).2
    have hp : pos a = j := Fin.ext (congrArg (fun i : I => i.val) he)
    have hm : a ∈ groups.get j :=
      Eq.mp (congrArg (fun k : Fin groups.length => a ∈ groups.get k) hp) (loc a)
    exact List.mem_toFinset.mpr hm
  exact ((card_le_card hsub).trans (List.toFinset_card_le _)).trans
    (hsize _ (List.getElem_mem j.isLt))

theorem of_groups (D : Circumstances) (hc : 3 ≤ colorSize D)
    (groups : List (List (Large D))) (hlen : groups.length = 7)
    (hcover : ∀ a : Large D, a ∈ groups.flatten)
    (hsize : ∀ g ∈ groups, g.length ≤ 2)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1)) : False :=
  of_groups_at D (SubA2Frame.i3 (Circumstances.labels D)) hc groups hlen hcover hsize hdisj

end C00BalancedPairs
end


section
/- Transport a checked numerical pairing partition back to the blocks
of the original C00 configuration. -/

open Finset C00EncodedFamily
open scoped Classical
open private V I csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00NormalizedCertificate (block block_disjoint_sound)
open C00MaskBridge (vertex_mask_bit)

namespace C00PairedGeometryTransport

private noncomputable def encode (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) : Nat :=
  (block (enumerate l T.1)).vertices

private theorem encode_injective (l : V ↪ Fin 12) (D : Circumstances) :
    Function.Injective (encode l : Large D → Nat) := by
  intro A B he
  apply Subtype.ext
  apply Finset.ext
  intro v
  have hn (T : Large D) : (encode l T).testBit (l v).val = true ↔ v ∈ T.1 := by
    rw [encode, vertex_mask_bit]
    constructor
    · intro h
      obtain ⟨u, hu, heu⟩ := (enumerate_encodes l T.1 _).mp h
      exact l.injective (Fin.ext heu) ▸ hu
    · intro h
      exact (enumerate_encodes l T.1 _).mpr ⟨v, h, rfl⟩
  rw [← hn A, ← hn B, he]

private theorem disjoint_of_mask (l : V ↪ Fin 12) {D : Circumstances} {A B : Large D}
    (h : C00FinitePairings.disjoint (encode l A) (encode l B) = true) : Disjoint A.1 B.1 := by
  apply disjoint_left.mpr
  intro v hvA hvB
  have ha := (enumerate_encodes l A.1 (l v).val).mpr ⟨v, hvA, rfl⟩
  have hb := (enumerate_encodes l B.1 (l v).val).mpr ⟨v, hvB, rfl⟩
  exact block_disjoint_sound (beq_iff_eq.mp h) _ ha hb

set_option maxHeartbeats 1000000 in
theorem contradiction_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) :
    False := by
  obtain ⟨groups, hPerm, hGroup, hNum⟩ := C00FinitePairings.partition check
  obtain ⟨B, _⟩ := List.length_pos_iff_exists_mem.mp (show 0 < actual.length by omega)
  letI : Nonempty (Large D) := ⟨B⟩
  let decode : Nat → Large D := Function.invFun (encode l)
  have hLeft : Function.LeftInverse decode (encode l) :=
    Function.leftInverse_invFun (encode_injective l D)
  have mask_decode (m : Nat) (hm : m ∈ groups.flatten) : encode l (decode m) = m := by
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mp hm)
    exact congrArg (encode l) (hLeft A)
  let parts := groups.map (List.map decode)
  have hlen' : parts.length = 7 := by
    rw [show parts.length = groups.length by simp [parts]]
    rw [List.length_map] at hNum
    omega
  have hflat : parts.flatten.Perm actual := by
    rw [show parts.flatten = groups.flatten.map decode by symm; exact List.map_flatten]
    have h := hPerm.map decode
    simpa only [List.map_map, hLeft.comp_eq_id, List.map_id] using h
  refine C00BalancedPairs.of_groups_at D f hc parts hlen'
    (fun a => (hflat.mem_iff).mpr (hcover a)) ?_ ?_
  · intro g hg
    obtain ⟨nums, hn, rfl⟩ := List.mem_map.mp hg
    have hf := hGroup nums hn
    cases nums with
    | nil => exact (show False from hf).elim
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons b rest =>
        cases rest with
        | nil => simp
        | cons c more => exact (show False from hf).elim
  · intro g hg
    obtain ⟨nums, hn, rfl⟩ := List.mem_map.mp hg
    have hf := hGroup nums hn
    cases nums with
    | nil => exact (show False from hf).elim
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons b rest =>
        cases rest with
        | cons c more => exact (show False from hf).elim
        | nil =>
          have ha := mask_decode a (List.mem_flatten.mpr ⟨[a, b], hn, by simp⟩)
          have hb := mask_decode b (List.mem_flatten.mpr ⟨[a, b], hn, by simp⟩)
          have hd : C00FinitePairings.disjoint a b = true := hf
          have hm : C00FinitePairings.disjoint (encode l (decode a)) (encode l (decode b)) = true := by
            rw [ha, hb]
            exact hd
          have h := disjoint_of_mask l hm
          exact List.pairwise_cons.mpr
            ⟨fun z hz => (List.mem_singleton.mp hz).symm ▸ h, by simp⟩

theorem contradiction (D : Circumstances) (hc : 3 ≤ colorSize D)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) : False :=
  contradiction_at D (SubA2Frame.i3 (Circumstances.labels D)) hc l actual hlen hcover check

end C00PairedGeometryTransport
end


section
/- Count the quad flags in an encoding of all large blocks. -/

open Finset
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightColoring (Large)
open C00H1QuadGeometryCheck (quadCount)

namespace C00PackedQuadCount

private def quads (D : Circumstances) := (Triples (Circumstances.M D)).filter fun A => A.card = 4

theorem count_quads (D : Circumstances) (l : V ↪ Fin 12) (actual : List (Large D))
    (hAll : actual.Perm (univ : Finset (Large D)).toList) :
    quadCount (actual.map (C00H1PackedRows.encode l)) = (quads D).card := by
  have count (L : List (Large D)) :
      quadCount (L.map (C00H1PackedRows.encode l)) = L.countP (fun a => decide (a.1.card = 4)) := by
    induction L with
    | nil => rfl
    | cons a as ih =>
      change (if a.1.card = 4 then 1 else 0) + quadCount (as.map (C00H1PackedRows.encode l)) =
        (a :: as).countP _
      rw [List.countP_cons, ih, Nat.add_comm]
      simp
  rw [count, hAll.countP_eq, List.countP_eq_length_filter]
  let T := (univ : Finset (Large D)).filter fun A => A.1.card = 4
  have hTl : ((univ : Finset (Large D)).toList.filter fun a => decide (a.1.card = 4)).Perm T.toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
    intro a
    simp [T]
  rw [hTl.length_eq, length_toList]
  apply Finset.card_bij (fun a _ => a.1)
  · intro a ha
    exact mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro b hb
    obtain ⟨hb', h4⟩ := mem_filter.mp hb
    exact ⟨⟨b, hb'⟩, by simp [T, h4], rfl⟩

end C00PackedQuadCount
end


section
/- Transfer the actual positive-quad configuration to its checked
pairing case, then transfer the resulting pairs back. -/

open Finset C00H1ActualGroups C00H1Partition C00H1Palettes
open C00H1PackedRows (linear_encodes)
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00ThreeSingletonColors (singles)
open C00H1QuadGeometryCheck (Family c0Rows compatible quadCount orderedAfter combinedEdges vertices)
open C00PairedGeometryTransport (encode)

namespace C00H1ExactTransport

private def quads (D : Circumstances) := C00PackedQuadCount.quads D

private theorem count_quads (D : Circumstances) (l : V ↪ Fin 12) (actual : List (Large D))
    (hAll : actual.Perm (univ : Finset (Large D)).toList) :
    quadCount (actual.map (C00H1PackedRows.encode l)) = (quads D).card :=
  C00PackedQuadCount.count_quads D l actual hAll

set_option maxHeartbeats 2400000 in
theorem of_palettes (D : Circumstances) (hc : colorSize D = 3) (s : Large D)
    (hs : s ∈ singles D) (hs3 : s.1.card = 3)
    (checked : ∀ a b, C00H1QuadGeometryCheck.checkCase a b (quads D).card (singles D).card
      (List.replicate (ofSize D 2).card 2 ++ List.replicate (ofSize D 3).card 3) = true) : False := by
  obtain ⟨base⟩ := C00H1NormalizedBase.normalize D hc s (mem_filter.mp hs).2 hs3
  let l := base.label.toEmbedding
  let C := distinguished D s base
  let S := singletonRows D s base
  let rest := otherGroups D l
  let actual := C ++ S ++ rest.flatten
  let packed := C00H1PackedRows.encode l (D := D)
  let packedC := C.map packed
  let packedS := S.map packed
  let gs := rest.map (List.map packed)
  have hAll : actual.Perm (univ : Finset (Large D)).toList := partitions D hc s base hs
  have heC : packedC = c0Rows base.leftQuad base.rightQuad := C00H1PackedBase.distinguished_eq D s base
  have hS := C00H1PackedBase.singleton_certificate D hc s base hs hs3
  change packedS ∈ _ at hS
  have hpos (i : I) : 0 < csz (Circumstances.c D) i := Circumstances.nonemptyColors D i
  have hdiff : gs.Pairwise (fun a b => ∀ br ∈ a, ∀ ar ∈ b, compatible ar br = true) := by
    change ((colors D l 2 ++ colors D l 3).map (group D l) |>.map (List.map packed)).Pairwise _
    rw [List.pairwise_map, List.pairwise_map]
    apply List.Pairwise.imp _ (colors_pairwise_ne D l)
    intro i j hij br hb ar ha
    obtain ⟨b, hb0, hbe⟩ := List.mem_map.mp hb
    obtain ⟨a, ha0, hae⟩ := List.mem_map.mp ha
    rw [← hbe, ← hae]
    apply linear_encodes D l
    intro he
    exact hij (((group_mem D l i b).mp hb0).symm.trans (he.symm ▸ (group_mem D l j a).mp ha0))
  have hlocal : ∀ g ∈ gs, C00H1GroupedRows.validGroup packedC packedS g := by
    intro g hg
    obtain ⟨ag, hag, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hag
    have hi' : i ∈ otherColors D ∧ 1 < csz (Circumstances.c D) i := by
      rcases List.mem_append.mp hi with h | h
      · obtain ⟨hr, h2⟩ := mem_filter.mp ((colors_mem D l 2 i).mp h)
        exact ⟨hr, by omega⟩
      · obtain ⟨hr, h3⟩ := mem_filter.mp ((colors_mem D l 3 i).mp h)
        exact ⟨hr, by omega⟩
    exact C00H1ValidGroups.local_tests D hc l base.label_x C S i (mem_erase.mp hi'.1).1 hi'.2
      (fun a ha => mem_filter.mpr ⟨mem_attach _ _, (distinguished_mem D s base a).mp ha⟩)
      (fun a ha => (singleton_mem D s base hs a).mp ha)
  have hdisj : ∀ a ∈ gs.flatten, ∀ b ∈ packedC ++ packedS, compatible a b = true := by
    rw [show gs.flatten = rest.flatten.map packed by symm; exact List.map_flatten]
    rw [← List.map_append]
    intro ar ha br hb
    obtain ⟨a, ha0, hae⟩ := List.mem_map.mp ha
    obtain ⟨b, hb0, hbe⟩ := List.mem_map.mp hb
    rw [← hae, ← hbe]
    obtain ⟨hne, hge⟩ := (other_mem D l a).mp ha0
    apply linear_encodes D l
    intro he
    rcases List.mem_append.mp hb0 with h | h
    · exact hne (he.symm ▸ (distinguished_mem D s base b).mp h)
    · have h1 := (singleton_mem D s base hs b).mp h
      rw [← he] at h1
      omega
  have hOrder : gs.Pairwise C00H1GroupedRows.follows := by
    simpa only [gs, rest, otherGroups, List.map_map, Function.comp_def, packed] using ordered D l hpos
  have hValid := C00H1GroupedRows.valid_combination packedC packedS gs
    (combinedEdges (packedC ++ packedS) 0) none (fun _ _ => rfl) hOrder hlocal hdiff
    (C00H1GroupedRows.disjoint_combined _ _ hdisj)
  have hMapped : actual.map packed = packedC ++ packedS ++ gs.flatten := by
    simp only [actual, List.map_append, List.map_flatten, gs, packedC, packedS]
  have hq := count_quads D l actual hAll
  rw [hMapped, quadCount, List.map_append, List.sum_append] at hq
  change quadCount (packedC ++ packedS) + quadCount gs.flatten = (quads D).card at hq
  have hqs : (quads D).card - quadCount (packedC ++ packedS) = quadCount gs.flatten := by omega
  have hqle : quadCount (packedC ++ packedS) ≤ (quads D).card := by omega
  have hsz : gs.map List.length = List.replicate (ofSize D 2).card 2 ++ List.replicate (ofSize D 3).card 3 := by
    have size (n : Nat) : ((colors D l n).map fun i => (group D l i).length) =
        List.replicate (ofSize D n).card n := by
      simpa only [List.length_map] using group_sizes D l n
    simp only [gs, rest, otherGroups, List.map_map, List.map_append, Function.comp_def, List.length_map,
      size]
  rw [← hqs, hsz, heC] at hValid
  rw [heC] at hqle hMapped
  have hmem := C00H1QuadGeometryCheck.layouts_complete hS hqle hValid
  rw [← hMapped] at hmem
  have hcheck := List.all_eq_true.mp (checked base.leftQuad base.rightQuad) _ hmem
  have hlen : 7 ≤ actual.length := by
    obtain ⟨hcolors, hblocks⟩ := C00H1Palettes.count D hc
    rw [hAll.length_eq, length_toList, card_univ, Fintype.card_coe]
    change 7 ≤ (Triples (Circumstances.M D)).card
    omega
  apply C00PairedGeometryTransport.contradiction D (by omega) l actual hlen
    (fun a => hAll.mem_iff.mpr (mem_toList.mpr (mem_univ a)))
  have hproject : (actual.map packed).map vertices = actual.map (encode l) := by
    rw [List.map_map]
    rfl
  simpa only [C00H1QuadGeometryCheck.checkLayout, List.length_map, hproject] using hcheck

end C00H1ExactTransport
end


section
/- A three-block color and six singleton colors force a clique through
Tx in the nine-block case. The clique requires six quads. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hx_not SubA2Frame.hTxc suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large contradiction_of_partial)
open C00EightCliques (no_clique_through_Tx)
open C00NormalizeGeometry (proper_disjoint)

namespace C00NineThreeClass

set_option maxHeartbeats 1100000 in
theorem no_nine_with_three_class (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 9)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) : False := by
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk (Circumstances.c D) f
  let S := (univ : Finset (Large D)) \ C
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hS : S.card = 6 := by
    rw [show S = univ \ C by rfl, card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_coe, hm, hC]
  have hcard : ∑ i : I, csz (Circumstances.c D) i = 9 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hcolors : ∀ j : I, j ≠ f → csz (Circumstances.c D) j = 1 := by
    have hcf : csz (Circumstances.c D) f = 3 := hc
    rw [← add_sum_erase univ _ (mem_univ f), hcf] at hcard
    intro j hj
    let K := (univ : Finset I).erase f
    have hjK : j ∈ K := mem_erase.mpr ⟨hj, mem_univ _⟩
    have hK : (K.erase j).card = 5 := by
      rw [card_erase_of_mem hjK, show K = univ.erase f by rfl, card_erase_of_mem (mem_univ f)]
      simp
    have hmin : 5 ≤ ∑ k ∈ K.erase j, csz (Circumstances.c D) k := by
      calc
        5 = ∑ _k ∈ K.erase j, 1 := by rw [sum_const, smul_eq_mul, mul_one, hK]
        _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
    change 3 + (∑ i ∈ K, csz (Circumstances.c D) i) = 9 at hcard
    rw [← add_sum_erase K _ hjK] at hcard
    have hp := Circumstances.nonemptyColors D j
    omega
  have hcol (T : Large D) (hT : T ∈ S) : Circumstances.c D T ≠ f := fun he =>
    (mem_sdiff.mp hT).2 (mem_filter.mpr ⟨mem_attach _ _, he⟩)
  have hCclique (a : Large D) (ha : a ∈ S) (b : Large D) (hb : b ∈ S) (hab : a ≠ b) :
      (a.1 ∩ b.1).Nonempty := by
    by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    let R : Finset (Large D) := {a, b}
    let P := C ∪ R
    have hCR : Disjoint C R := by
      apply disjoint_left.mpr
      intro T ht hr
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact (mem_sdiff.mp ha).2 ht
      · exact (mem_sdiff.mp hb).2 ht
    have hp : P.card = 5 := by rw [card_union_of_disjoint hCR, hC, show R.card = 2 by exact card_pair hab]
    let g : Large D → Fin 2 := fun T => if T ∈ C then 0 else 1
    apply contradiction_of_partial D P 2 g (by rw [hm, hp])
    intro U hU T hT hUT hcolor
    rcases mem_union.mp hU with hU | hU <;> rcases mem_union.mp hT with hT | hT
    · exact proper_disjoint D hU hT hUT
    · have hnot : T ∉ C := fun ht => disjoint_left.mp hCR ht hT
      simp [g, hU, hnot] at hcolor
    · have hnot : U ∉ C := fun hu => disjoint_left.mp hCR hu hU
      simp [g, hnot, hT] at hcolor
    · simp only [R, mem_insert, mem_singleton] at hU hT
      rcases hU with rfl | rfl <;> rcases hT with rfl | rfl <;>
        first | exact (hUT rfl).elim | exact hd | exact hd.symm
  apply no_clique_through_Tx D S hS (fun h => (mem_sdiff.mp h).2 hTx) ?_ ?_ hCclique hq
  · intro T hT
    exact SubA2Frame.hx_not L _ (hcol T hT) T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hcolors _ (hcol T hT)) hTx (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)

end C00NineThreeClass
end


section
/- Five singleton colors adjacent to the three blocks of one color
cannot form a clique when the entire family has at most three quads. -/

open Finset
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (same_point_capacity opposite_capacity linear large_max)

namespace C00FiveSingletons

set_option maxHeartbeats 1200000 in
private theorem no_two_by_three (D : Circumstances) (A B' : Finset (Large D))
    (hA : A.card = 2) (hB : B'.card = 3) {u v : V}
    (ha : ∀ P ∈ A, u ∈ P.1 ∧ v ∉ P.1) (hb : ∀ Q ∈ B', v ∈ Q.1 ∧ u ∉ Q.1)
    (hcross : ∀ P ∈ A, ∀ Q ∈ B', (P.1 ∩ Q.1).Nonempty)
    (U Z : Large D) (hUZ : Disjoint U.1 Z.1) (hvU : v ∉ U.1) (hvZ : v ∉ Z.1)
    (hmeet : ∀ T ∈ A ∪ B', T ≠ U ∧ T ≠ Z ∧ (T.1 ∩ U.1).Nonempty ∧ (T.1 ∩ Z.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 3) : False := by
  let W := U.1 ∪ Z.1
  have hvW : v ∉ W := fun h => (mem_union.mp h).elim hvU hvZ
  have hdisj : Disjoint A B' := disjoint_left.mpr fun T hTa hTb => (ha T hTa).2 (hb T hTb).1
  have hquads (T : Large D) (hT : T ∈ A) : T.1.card = 4 := by
    have cap := opposite_capacity D T (ha T hT).1 (ha T hT).2
      (fun S hS => (hb S hS).symm) (hcross T hT)
    have mx := large_max D T
    omega
  let Qs := B'.filter fun T => T.1.card = 4
  have hsub : (A ∪ Qs).image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun T => T.card = 4) := by
    intro T hT
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hT
    rcases mem_union.mp hP with hp | hp
    · exact mem_filter.mpr ⟨P.2, hquads P hp⟩
    · exact mem_filter.mpr ⟨P.2, (mem_filter.mp hp).2⟩
  have hle := (card_le_card hsub).trans hq
  rw [card_image_of_injective _ Subtype.val_injective,
    card_union_of_disjoint (hdisj.mono_right (filter_subset _ _)), hA] at hle
  let Ts := B' \ Qs
  have hTs : 2 ≤ Ts.card := by
    rw [show Ts = B' \ Qs by rfl, card_sdiff_of_subset (filter_subset _ _), hB]
    omega
  have hTsize (T : Large D) (ht : T ∈ Ts) : T.1.card = 3 := by
    have h4 := large_max D T
    have h3 := (mem_filter.mp T.2).2
    have hn : T.1.card ≠ 4 := fun he => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, he⟩)
    omega
  obtain ⟨T₁, hT₁⟩ := card_pos.mp (by omega : 0 < Ts.card)
  have hT₂pos : 0 < (Ts.erase T₁).card := by rw [card_erase_of_mem hT₁]; omega
  obtain ⟨T₂, hT₂⟩ := card_pos.mp hT₂pos
  obtain ⟨hT₂₁, hT₂Ts⟩ := mem_erase.mp hT₂
  have h₁ : T₁ ∈ B' := (mem_sdiff.mp hT₁).1
  have h₂ : T₂ ∈ B' := (mem_sdiff.mp hT₂Ts).1
  have hpos : 0 < ((B'.erase T₁).erase T₂).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hT₂₁, h₂⟩), card_erase_of_mem h₁, hB] <;> decide
  obtain ⟨T₃, hT₃⟩ := card_pos.mp hpos
  have h₃ : T₃ ∈ B' := (mem_erase.mp (mem_erase.mp hT₃).2).2
  have h₃₁ : T₃ ≠ T₁ := (mem_erase.mp (mem_erase.mp hT₃).2).1
  have h₃₂ : T₃ ≠ T₂ := (mem_erase.mp hT₃).1
  have hWcap (T : Large D) (ht : T ∈ A ∪ B') : (T.1 ∩ W).card = 2 := by
    obtain ⟨hTU, hTZ, hUhit, hZhit⟩ := hmeet T ht
    have hUone := linear D hTU
    have hZone := linear D hTZ
    have hUp := card_pos.mpr hUhit
    have hZp := card_pos.mpr hZhit
    rw [show W = U.1 ∪ Z.1 by rfl, inter_union_distrib_left,
      card_union_of_disjoint (hUZ.mono inter_subset_right inter_subset_right)]
    omega
  have hTriple (T : Large D) (ht : T ∈ Ts) (p : V) (hp : p ∈ T.1) (hne : p ≠ v) : p ∈ W := by
    have hTB := (mem_sdiff.mp ht).1
    have hvT := (hb T hTB).1
    have hn : v ∉ T.1 ∩ W := fun he => hvW (mem_inter.mp he).2
    have heq : insert v (T.1 ∩ W) = T.1 := by
      apply eq_of_subset_of_card_le (insert_subset hvT inter_subset_left)
      rw [card_insert_of_notMem hn, hWcap T (mem_union_right _ hTB), hTsize T ht]
    rw [← heq, mem_insert] at hp
    exact (mem_inter.mp (hp.resolve_left hne)).2
  have houtside (P : Large D) (hp : P ∈ A) {w : V} (hwP : w ∈ P.1) (hwT : w ∈ T₃.1) : w ∉ W := by
    obtain ⟨s, hs⟩ := hcross P hp T₁ h₁
    obtain ⟨t, ht⟩ := hcross P hp T₂ h₂
    have hsv : s ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp hs).1)
    have htv : t ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp ht).1)
    have hsW := hTriple T₁ hT₁ s (mem_inter.mp hs).2 hsv
    have htW := hTriple T₂ hT₂Ts t (mem_inter.mp ht).2 htv
    have hst : s ≠ t := fun he => hsv (card_le_one.mp (linear D hT₂₁.symm) _
      (mem_inter.mpr ⟨(mem_inter.mp hs).2, he.symm ▸ (mem_inter.mp ht).2⟩) _
      (mem_inter.mpr ⟨(hb T₁ h₁).1, (hb T₂ h₂).1⟩))
    have htwo : ({s, t} : Finset V) = P.1 ∩ W := by
      apply eq_of_subset_of_card_le
        (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hs).1, hsW⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp ht).1, htW⟩)))
      rw [card_pair hst, hWcap P (mem_union_left _ hp)]
    intro hw
    have hwt : w ∈ ({s, t} : Finset V) := htwo.symm ▸ mem_inter.mpr ⟨hwP, hw⟩
    rw [mem_insert, mem_singleton] at hwt
    rcases hwt with rfl | rfl
    · exact hsv (card_le_one.mp (linear D h₃₁) _
        (mem_inter.mpr ⟨hwT, (mem_inter.mp hs).2⟩) _ (mem_inter.mpr ⟨(hb T₃ h₃).1, (hb T₁ h₁).1⟩))
    · exact htv (card_le_one.mp (linear D h₃₂) _
        (mem_inter.mpr ⟨hwT, (mem_inter.mp ht).2⟩) _ (mem_inter.mpr ⟨(hb T₃ h₃).1, (hb T₂ h₂).1⟩))
  obtain ⟨P, R, hPR, hAR⟩ := card_eq_two.mp hA
  have hp : P ∈ A := by rw [hAR]; simp
  have hr : R ∈ A := by rw [hAR]; simp
  obtain ⟨s, hs⟩ := hcross P hp T₃ h₃
  obtain ⟨t, ht⟩ := hcross R hr T₃ h₃
  have hsv : s ≠ v := fun he => (ha P hp).2 (he ▸ (mem_inter.mp hs).1)
  have htv : t ≠ v := fun he => (ha R hr).2 (he ▸ (mem_inter.mp ht).1)
  have hst : s ≠ t := by
    intro he
    have hsu := card_le_one.mp (linear D hPR) _
      (mem_inter.mpr ⟨(mem_inter.mp hs).1, he.symm ▸ (mem_inter.mp ht).1⟩) _
      (mem_inter.mpr ⟨(ha P hp).1, (ha R hr).1⟩)
    exact (hb T₃ h₃).2 (hsu ▸ (mem_inter.mp hs).2)
  have hsW := houtside P hp (mem_inter.mp hs).1 (mem_inter.mp hs).2
  have htW := houtside R hr (mem_inter.mp ht).1 (mem_inter.mp ht).2
  have hsub : insert s (insert t (insert v (T₃.1 ∩ W))) ⊆ T₃.1 :=
    insert_subset (mem_inter.mp hs).2 (insert_subset (mem_inter.mp ht).2
      (insert_subset (hb T₃ h₃).1 inter_subset_left))
  have hsz := card_le_card hsub
  have hmax := large_max D T₃
  have hvs : v ∉ T₃.1 ∩ W := fun he => hvW (mem_inter.mp he).2
  have hss : s ∉ T₃.1 ∩ W := fun he => hsW (mem_inter.mp he).2
  have hts : t ∉ T₃.1 ∩ W := fun he => htW (mem_inter.mp he).2
  rw [card_insert_of_notMem (by simp [hst, hsv, hss]),
    card_insert_of_notMem (by simp [htv, hts]),
    card_insert_of_notMem hvs, hWcap T₃ (mem_union_right _ h₃)] at hsz
  omega

set_option maxHeartbeats 1200000 in
theorem no_five_through_Tx (D : Circumstances) (S : Finset (Large D))
    (hS : S.card = 5) (hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S)
    (havoidsX : ∀ T ∈ S, Circumstances.x D ∉ T.1)
    (hintersects : ∀ T ∈ S, ((SubA2Frame.Tx (Circumstances.labels D)).1 ∩ T.1).Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty)
    (U Z : Large D) (hUZ : Disjoint U.1 Z.1)
    (hUTx : Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 U.1)
    (hZTx : Disjoint (SubA2Frame.Tx (Circumstances.labels D)).1 Z.1)
    (hmeet : ∀ T ∈ S, T ≠ U ∧ T ≠ Z ∧ (T.1 ∩ U.1).Nonempty ∧ (T.1 ∩ Z.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 3) : False := by
  let L := Circumstances.labels D
  let Tx := SubA2Frame.Tx L
  let u := SubA2Frame.w3 L
  let v := SubA2Frame.w4 L
  let A := S.filter fun T => u ∈ T.1
  let B' := S.filter fun T => v ∈ T.1
  have huTx : u ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [u]
  have hvTx : v ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [v]
  have hne : u ≠ v := SubA2Frame.hw34 L
  have hor (T : Large D) (ht : T ∈ S) : u ∈ T.1 ∨ v ∈ T.1 := by
    obtain ⟨p, hp⟩ := hintersects T ht
    have hmem := (mem_inter.mp hp).1
    rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact (havoidsX T ht (he ▸ (mem_inter.mp hp).2)).elim
    · change p = u at he
      exact Or.inl (he ▸ (mem_inter.mp hp).2)
    · change p = v at he
      exact Or.inr (he ▸ (mem_inter.mp hp).2)
  have hnotBoth (T : Large D) (ht : T ∈ S) (hu : u ∈ T.1) (hv : v ∈ T.1) : False := by
    have hneTx : Tx ≠ T := by
      intro he
      apply hTx
      change Tx ∈ S
      rw [he]
      exact ht
    have hd := linear D hneTx
    exact hne (card_le_one.mp hd _ (mem_inter.mpr ⟨huTx, hu⟩) _ (mem_inter.mpr ⟨hvTx, hv⟩))
  have hA (T : Large D) (ht : T ∈ A) : u ∈ T.1 ∧ v ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, hnotBoth T (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩
  have hB (T : Large D) (ht : T ∈ B') : v ∈ T.1 ∧ u ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, fun hu => hnotBoth T (mem_filter.mp ht).1 hu (mem_filter.mp ht).2⟩
  have hcover : A ∪ B' = S := by
    ext T
    simp only [A, B', mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hor T h).imp (And.intro h) (And.intro h)⟩
  have hDisj : Disjoint A B' := disjoint_left.mpr fun T ha hb => (hA T ha).2 (hB T hb).1
  have hsum : A.card + B'.card = 5 := by rw [← card_union_of_disjoint hDisj, hcover, hS]
  have hlimit (Z' : Finset (Large D)) (w : V) (hw : w ∈ Tx.1) (hZ' : Tx ∉ Z')
      (hZ'w : ∀ T ∈ Z', w ∈ T.1) : Z'.card ≤ 4 := by
    have hcap := same_point_capacity D (S := insert Tx Z') (v := w) (by
      intro T ht
      rcases mem_insert.mp ht with rfl | he
      · exact hw
      · exact hZ'w T he)
    rw [card_insert_of_notMem hZ'] at hcap
    omega
  have hlimA := hlimit A u huTx (fun he => hTx (mem_filter.mp he).1) (fun T ht => (hA T ht).1)
  have hlimB := hlimit B' v hvTx (fun he => hTx (mem_filter.mp he).1) (fun T ht => (hB T ht).1)
  have hApos : A.Nonempty := card_pos.mp (by omega)
  have hBpos : B'.Nonempty := card_pos.mp (by omega)
  have hcross (P : Large D) (hp : P ∈ A) (Q : Large D) (hq' : Q ∈ B') : (P.1 ∩ Q.1).Nonempty :=
    hclique P (mem_filter.mp hp).1 Q (mem_filter.mp hq').1
      (fun he => disjoint_left.mp hDisj hp (he.symm ▸ hq'))
  obtain ⟨a, ha⟩ := hApos
  obtain ⟨b, hb⟩ := hBpos
  have hA_cap := opposite_capacity D b (hB b hb).1 (hB b hb).2
    (fun T ht => (hA T ht).symm) (fun T ht => by simpa [inter_comm] using hcross T ht b hb)
  have hB_cap := opposite_capacity D a (hA a ha).1 (hA a ha).2
    (fun T ht => (hB T ht).symm) (hcross a ha)
  have ha4 := large_max D a
  have hb4 := large_max D b
  by_cases h2 : A.card = 2
  · exact no_two_by_three D A B' h2 (by omega) hA hB hcross U Z hUZ
      (disjoint_left.mp hUTx hvTx) (disjoint_left.mp hZTx hvTx) (by rw [hcover]; exact hmeet) hq
  · exact no_two_by_three D B' A (by omega) (by omega) hB hA
      (fun P hP Q hQ => by simpa [inter_comm] using hcross Q hQ P hP) U Z hUZ
      (disjoint_left.mp hUTx huTx) (disjoint_left.mp hZTx huTx)
      (by rw [union_comm, hcover]; exact hmeet) hq

end C00FiveSingletons
end


section
/- With ten large blocks a three-block color leaves one two-block
color and five singleton colors. Merging any disjoint singletons would
give six colors, so the singleton blocks meet pairwise. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hx_not SubA2Frame.hTxc suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large contradiction_of_partial)
open C00NormalizeGeometry (proper_disjoint)

namespace C00TenThreeClass

set_option maxHeartbeats 1000000 in
private theorem class_sizes (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 10) :
    let f := SubA2Frame.i3 (Circumstances.labels D)
    ∃ g : I, g ≠ f ∧ csz (Circumstances.c D) g = 2 ∧
      ∀ j : I, j ≠ f → j ≠ g → csz (Circumstances.c D) j = 1 := by
  intro f
  let R := (univ : Finset I).erase f
  have hR : R.card = 6 := by simp [R]
  have hcard : ∑ i : I, csz (Circumstances.c D) i = 10 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), show csz (Circumstances.c D) f = 3 from hc] at hcard
  change 3 + (∑ i ∈ R, csz (Circumstances.c D) i) = 10 at hcard
  have hsome : ∃ g ∈ R, 2 ≤ csz (Circumstances.c D) g := by
    by_contra hn
    have h1 (g) (hg : g ∈ R) : csz (Circumstances.c D) g = 1 := by
      have hl := Circumstances.nonemptyColors D g
      have hu : ¬ 2 ≤ csz (Circumstances.c D) g := fun he => hn ⟨g, hg, he⟩
      omega
    have he : ∑ i ∈ R, csz (Circumstances.c D) i = 6 := by
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, hR]
    omega
  obtain ⟨g, hg, hg2⟩ := hsome
  let K := R.erase g
  have hK : K.card = 5 := by rw [show K = R.erase g by rfl, card_erase_of_mem hg, hR]
  have hmin : 5 ≤ ∑ k ∈ K, csz (Circumstances.c D) k := by
    calc
      5 = ∑ _k ∈ K, 1 := by rw [sum_const, smul_eq_mul, mul_one, hK]
      _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
  rw [← add_sum_erase R _ hg] at hcard
  change 3 + (csz (Circumstances.c D) g + ∑ k ∈ K, csz (Circumstances.c D) k) = 10 at hcard
  refine ⟨g, (mem_erase.mp hg).1, by omega, ?_⟩
  intro j hjf hjg
  have hj : j ∈ K := mem_erase.mpr ⟨hjg, mem_erase.mpr ⟨hjf, mem_univ _⟩⟩
  have hrest : 4 ≤ ∑ k ∈ K.erase j, csz (Circumstances.c D) k := by
    calc
      4 = ∑ _k ∈ K.erase j, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj, hK]
      _ ≤ _ := sum_le_sum fun k _ => Circumstances.nonemptyColors D k
  rw [← add_sum_erase K _ hj] at hcard
  have := Circumstances.nonemptyColors D j
  omega

set_option maxHeartbeats 1600000 in
theorem no_ten_with_three_class (D : Circumstances) (hc : colorSize D = 3)
    (hm : (Triples (Circumstances.M D)).card = 10)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 3) : False := by
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk (Circumstances.c D) f
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  obtain ⟨g, hgf, hg, hsingle⟩ := class_sizes D hc hm
  let E := cblk (Circumstances.c D) g
  let S := (univ : Finset (Large D)) \ (C ∪ E)
  have hE : E.card = 2 := hg
  have hCE : Disjoint C E := disjoint_left.mpr fun T hTC hTE =>
    hgf ((mem_filter.mp hTE).2.symm.trans (mem_filter.mp hTC).2)
  have hS : S.card = 5 := by
    rw [show S = univ \ (C ∪ E) by rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_coe, hm, card_union_of_disjoint hCE, hC, hE]
  have hcol (T : Large D) (hT : T ∈ S) : Circumstances.c D T ≠ f ∧ Circumstances.c D T ≠ g := by
    constructor
    · exact fun he => (mem_sdiff.mp hT).2 (mem_union_left E (mem_filter.mpr ⟨mem_attach _ _, he⟩))
    · exact fun he => (mem_sdiff.mp hT).2 (mem_union_right C (mem_filter.mpr ⟨mem_attach _ _, he⟩))
  have hsize (T : Large D) (hT : T ∈ S) : csz (Circumstances.c D) (Circumstances.c D T) = 1 :=
    hsingle _ (hcol T hT).1 (hcol T hT).2
  have meet (A : Large D) (ha : A ∈ C) (T : Large D) (ht : T ∈ S) : (A.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
      hc (hsize T ht) ha (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  have hclique (a : Large D) (ha : a ∈ S) (b : Large D) (hb : b ∈ S) (hab : a ≠ b) :
      (a.1 ∩ b.1).Nonempty := by
    by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    let R : Finset (Large D) := {a, b}
    let P := (C ∪ E) ∪ R
    have hCR : Disjoint (C ∪ E) R := by
      apply disjoint_left.mpr
      intro T ht hr
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact (mem_sdiff.mp ha).2 ht
      · exact (mem_sdiff.mp hb).2 ht
    have hp : P.card = 7 := by
      rw [card_union_of_disjoint hCR, card_union_of_disjoint hCE, hC, hE, show R.card = 2 by exact card_pair hab]
    let paint : Large D → Fin 3 := fun T => if T ∈ C then 0 else if T ∈ E then 1 else 2
    apply contradiction_of_partial D P 3 paint (by rw [hm, hp])
    have notC {T : Large D} (ht : T ∈ R) : T ∉ C := fun he => disjoint_left.mp hCR (mem_union_left E he) ht
    have notE {T : Large D} (ht : T ∈ R) : T ∉ E := fun he => disjoint_left.mp hCR (mem_union_right C he) ht
    have eNotC {T : Large D} (ht : T ∈ E) : T ∉ C :=
      fun he => disjoint_left.mp hCE he ht
    intro U hU T hT hUT hpaint
    have hU' : U ∈ C ∨ U ∈ E ∨ U ∈ R := by simpa only [P, mem_union, or_assoc] using hU
    have hT' : T ∈ C ∨ T ∈ E ∨ T ∈ R := by simpa only [P, mem_union, or_assoc] using hT
    rcases hU' with hU | hU | hU <;> rcases hT' with hT | hT | hT
    · exact proper_disjoint D hU hT hUT
    · simp [paint, hU, hT, eNotC hT] at hpaint
    · simp [paint, hU, notC hT, notE hT] at hpaint
    · simp [paint, hU, hT, eNotC hU] at hpaint
    · exact proper_disjoint D hU hT hUT
    · simp [paint, hU, eNotC hU, notC hT, notE hT] at hpaint
    · simp [paint, hT, notC hU, notE hU] at hpaint
    · simp [paint, hT, eNotC hT, notC hU, notE hU] at hpaint
    · simp only [R, mem_insert, mem_singleton] at hU hT
      rcases hU with rfl | rfl <;> rcases hT with rfl | rfl <;>
        first | exact (hUT rfl).elim | exact hd | exact hd.symm
  have htwo : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, hC]
  obtain ⟨U, Z, hUZ, he⟩ := card_eq_two.mp htwo
  have huE : U ∈ C.erase Tx := by rw [he]; simp
  have hzE : Z ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨huTx, huC⟩ := mem_erase.mp huE
  obtain ⟨hzTx, hzC⟩ := mem_erase.mp hzE
  refine C00FiveSingletons.no_five_through_Tx D S hS
    (fun h => (mem_sdiff.mp h).2 (mem_union_left E hTx)) ?_ (meet Tx hTx) hclique U Z
    (proper_disjoint D huC hzC hUZ) (proper_disjoint D hTx huC huTx.symm)
    (proper_disjoint D hTx hzC hzTx.symm) ?_ hq
  · intro T hT
    exact SubA2Frame.hx_not L _ (hcol T hT).1 T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact ⟨fun he => (mem_sdiff.mp hT).2 (mem_union_left E (he.symm ▸ huC)),
      fun he => (mem_sdiff.mp hT).2 (mem_union_left E (he.symm ▸ hzC)),
      by simpa only [inter_comm] using meet U huC T hT,
      by simpa only [inter_comm] using meet Z hzC T hT⟩

end C00TenThreeClass
end


section
/- Two perfect matchings on a three-by-three set cannot meet each
other in one edge and both meet a third matching of size at least
two in one edge each. -/

open Finset

namespace C00H3MatchingObstruction

private abbrev Edge := Fin 3 × Fin 3

private def Matching (s : Finset Edge) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (a.1 = b.1 ∨ a.2 = b.2) → a = b

private def full : List (Finset Edge) :=
  [{(0,0),(1,1),(2,2)}, {(0,0),(1,2),(2,1)}, {(0,1),(1,0),(2,2)},
    {(0,1),(1,2),(2,0)}, {(0,2),(1,0),(2,1)}, {(0,2),(1,1),(2,0)}]

private def points : List Edge :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => (a,b)

private def partialMatchings : List (Finset Edge) :=
  full ++ points.flatMap fun a =>
    ((points.filter fun b => a.1 != b.1 && a.2 != b.2).map fun b => {a,b})

private theorem full_cases :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ({(0,a),(1,b),(2,c)} : Finset Edge) ∈ full := by
  decide +kernel

private theorem first_injective {s : Finset Edge} (hm : Matching s) :
    Set.InjOn Prod.fst (s : Set Edge) :=
  fun _ ha _ hb he => hm _ ha _ hb (Or.inl he)

private theorem maximum {s : Finset Edge} (hm : Matching s) : s.card ≤ 3 := by
  rw [← card_image_of_injOn (first_injective hm)]
  exact (card_le_card (subset_univ _)).trans (by decide)

private theorem full_mem {s : Finset Edge} (hm : Matching s) (hs : s.card = 3) : s ∈ full := by
  have him : s.image Prod.fst = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (first_injective hm), hs]
    decide
  have get (i : Fin 3) : ∃ j : Fin 3, (i,j) ∈ s := by
    have hi : i ∈ s.image Prod.fst := him.symm ▸ mem_univ i
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp hi
    change a = i at he
    exact ⟨b,he ▸ hp⟩
  obtain ⟨a,ha⟩ := get 0
  obtain ⟨b,hb⟩ := get 1
  obtain ⟨c,hc⟩ := get 2
  have distinct (i j : Fin 3) (hij : i ≠ j) (u v : Fin 3) (hu : (i,u) ∈ s) (hv : (j,v) ∈ s) :
      u ≠ v := fun he => hij (congrArg Prod.fst (hm _ hu _ hv (Or.inr he)))
  have hset : ({(0,a),(1,b),(2,c)} : Finset Edge) = s := by
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · rw [hs]
      simp
  rw [← hset]
  exact full_cases _ _ _ (distinct 0 1 (by decide) _ _ ha hb)
    (distinct 0 2 (by decide) _ _ ha hc) (distinct 1 2 (by decide) _ _ hb hc)

private theorem in_points (a : Edge) : a ∈ points := by
  exact List.mem_flatMap.mpr ⟨a.1, List.mem_finRange _, List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩

private theorem partial_mem {s : Finset Edge} (hm : Matching s) (hs : 2 ≤ s.card) :
    s ∈ partialMatchings := by
  have hmax := maximum hm
  by_cases h : s.card = 3
  · exact List.mem_append_left _ (full_mem hm h)
  have h2 : s.card = 2 := by omega
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  have ha : a ∈ ({a,b} : Finset Edge) := by simp
  have hb : b ∈ ({a,b} : Finset Edge) := by simp
  have hf : a.1 ≠ b.1 := fun e => hab (hm a ha b hb (Or.inl e))
  have hs : a.2 ≠ b.2 := fun e => hab (hm a ha b hb (Or.inr e))
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨a,in_points a,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨in_points b,by simp [hf,hs]⟩,rfl⟩⟩

private def misses (a b c : Finset Edge) : Bool :=
  (a ∩ b).card != 1 || (a ∩ c).card != 1 || (b ∩ c).card != 1

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2000000 in
private theorem finite : full.all (fun a => full.all (fun b => partialMatchings.all (misses a b))) = true := by
  decide +kernel

theorem impossible {a b c : Finset Edge}
    (ha : Matching a) (hb : Matching b) (hc : Matching c)
    (ha3 : a.card = 3) (hb3 : b.card = 3) (hc2 : 2 ≤ c.card)
    (hab : (a ∩ b).card = 1) (hac : (a ∩ c).card = 1) (hbc : (b ∩ c).card = 1) : False := by
  have ha' := List.all_eq_true.mp finite a (full_mem ha ha3)
  have hb' := List.all_eq_true.mp ha' b (full_mem hb hb3)
  have hc' := List.all_eq_true.mp hb' c (partial_mem hc hc2)
  simp [misses, hab, hac, hbc] at hc'

end C00H3MatchingObstruction
end


section
/- Intersections of two linear color classes encode partial matchings.
A triple meeting all six rows encodes a perfect matching. -/

open Finset
open scoped Classical
open C00H3MatchingObstruction

namespace C00H3TwoColorGrid

private structure Grid (X : Type) [DecidableEq X] where
  left : Fin 3 → Finset X
  right : Fin 3 → Finset X
  sepLeft : ∀ i j, i ≠ j → Disjoint (left i) (left j)
  sepRight : ∀ i j, i ≠ j → Disjoint (right i) (right j)
  linear : ∀ i j, (left i ∩ right j).card ≤ 1

variable {X : Type} [DecidableEq X]

private def union (rows : Fin 3 → Finset X) : Finset X := univ.biUnion rows

private def common (G : Grid X) : Finset X := union G.left ∩ union G.right

private theorem left_exists (G : Grid X) (v : common G) :
    ∃ i, v.1 ∈ G.left i := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp v.2).1
  exact ⟨i,hi⟩

private theorem right_exists (G : Grid X) (v : common G) :
    ∃ i, v.1 ∈ G.right i := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp v.2).2
  exact ⟨i,hi⟩

private noncomputable def code (G : Grid X) (v : common G) : Edge :=
  ⟨(left_exists G v).choose,(right_exists G v).choose⟩

private theorem code_left (G : Grid X) (v : common G) : v.1 ∈ G.left (code G v).1 :=
  (left_exists G v).choose_spec

private theorem code_right (G : Grid X) (v : common G) : v.1 ∈ G.right (code G v).2 :=
  (right_exists G v).choose_spec

private theorem code_injective (G : Grid X) : Function.Injective (code G) := by
  intro u v he
  apply Subtype.ext
  have hvl := code_left G v
  have hvr := code_right G v
  rw [← he] at hvl hvr
  exact card_le_one.mp (G.linear (code G u).1 (code G u).2) _ (mem_inter.mpr ⟨code_left G u,code_right G u⟩)
    _ (mem_inter.mpr ⟨hvl,hvr⟩)

private noncomputable def pattern (G : Grid X) (T : Finset X) : Finset Edge :=
  (T ∩ common G).attach.image fun v => code G ⟨v.1,(mem_inter.mp v.2).2⟩

private theorem mem_pattern (G : Grid X) (T : Finset X) (p : Edge) :
    p ∈ pattern G T ↔ ∃ v : common G, v.1 ∈ T ∧ code G v = p := by
  rw [pattern,mem_image]
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨⟨v.1,(mem_inter.mp v.2).2⟩,(mem_inter.mp v.2).1,hv⟩
  · rintro ⟨v,hm,hp⟩
    exact ⟨⟨v.1,mem_inter.mpr ⟨hm,v.2⟩⟩,mem_attach _ _,hp⟩

private theorem pattern_card (G : Grid X) (T : Finset X) :
    (pattern G T).card = (T ∩ common G).card := by
  unfold pattern
  rw [card_image_of_injective,card_attach]
  intro v w he
  exact Subtype.ext (congrArg (fun p : common G => p.1) (code_injective G he))

private theorem pattern_inter (G : Grid X) (T U : Finset X) :
    pattern G T ∩ pattern G U = pattern G (T ∩ U) := by
  ext p
  rw [mem_inter,mem_pattern,mem_pattern,mem_pattern]
  constructor
  · rintro ⟨⟨v,hv,he⟩,⟨w,hw,he'⟩⟩
    have same := code_injective G (he.trans he'.symm)
    exact ⟨v,mem_inter.mpr ⟨hv,same.symm ▸ hw⟩,he⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨v,(mem_inter.mp hv).1,he⟩,⟨v,(mem_inter.mp hv).2,he⟩⟩

private def Meets (G : Grid X) (T : Finset X) : Prop :=
  (∀ i, (T ∩ G.left i).card = 1) ∧ (∀ i, (T ∩ G.right i).card = 1)

private theorem is_matching (G : Grid X) (T : Finset X) (hT : Meets G T) :
    Matching (pattern G T) := by
  intro p hp q hq he
  obtain ⟨u,hu,rfl⟩ := (mem_pattern G T p).mp hp
  obtain ⟨v,hv,rfl⟩ := (mem_pattern G T q).mp hq
  rcases he with he | he
  · have hvl := code_left G v
    rw [← he] at hvl
    have he' := card_le_one.mp (hT.1 (code G u).1).le _
      (mem_inter.mpr ⟨hu,code_left G u⟩) _ (mem_inter.mpr ⟨hv,hvl⟩)
    exact congrArg (code G) (Subtype.ext he')
  · have hvr := code_right G v
    rw [← he] at hvr
    have he' := card_le_one.mp (hT.2 (code G u).2).le _
      (mem_inter.mpr ⟨hu,code_right G u⟩) _ (mem_inter.mpr ⟨hv,hvr⟩)
    exact congrArg (code G) (Subtype.ext he')

private theorem cover_card (rows : Fin 3 → Finset X) (T : Finset X)
    (hSep : ∀ i j, i ≠ j → Disjoint (rows i) (rows j))
    (hMeet : ∀ i, (T ∩ rows i).card = 1) : (T ∩ union rows).card = 3 := by
  have he : T ∩ union rows = univ.biUnion (fun i => T ∩ rows i) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨hvT,hvU⟩ := mem_inter.mp hv
      obtain ⟨i,hi,hvI⟩ := mem_biUnion.mp hvU
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hvT,hvI⟩⟩
    · intro hv
      obtain ⟨i,hi,hvI⟩ := mem_biUnion.mp hv
      exact mem_inter.mpr ⟨(mem_inter.mp hvI).1,mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hvI).2⟩⟩
  rw [he,card_biUnion (fun i _ j _ hij => (hSep i j hij).mono inter_subset_right inter_subset_right),
    sum_const_nat (fun i _ => hMeet i),mul_one,card_univ,Fintype.card_fin]

private theorem triple_cover (G : Grid X) (T : Finset X) (hT : Meets G T)
    (hcard : T.card = 3) : T ⊆ common G := by
  have left : T ∩ union G.left = T := eq_of_subset_of_card_le inter_subset_left (by
    rw [cover_card G.left T G.sepLeft hT.1,hcard])
  have right : T ∩ union G.right = T := eq_of_subset_of_card_le inter_subset_left (by
    rw [cover_card G.right T G.sepRight hT.2,hcard])
  intro v hv
  exact mem_inter.mpr ⟨(mem_inter.mp (left.symm ▸ hv)).2,(mem_inter.mp (right.symm ▸ hv)).2⟩

private theorem quad_cover (G : Grid X) (T : Finset X) (hT : Meets G T)
    (hc : T.card ≤ 4) : 2 ≤ (T ∩ common G).card := by
  have h := card_union_add_card_inter (T ∩ union G.left) (T ∩ union G.right)
  have hle := card_le_card (union_subset inter_subset_left inter_subset_left :
    (T ∩ union G.left) ∪ (T ∩ union G.right) ⊆ T)
  have hi : (T ∩ union G.left) ∩ (T ∩ union G.right) = T ∩ common G := by
    ext v
    simp only [mem_inter,common]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  rw [cover_card G.left T G.sepLeft hT.1,cover_card G.right T G.sepRight hT.2,hi] at h
  omega

set_option maxHeartbeats 1200000 in
theorem impossible (G : Grid X) (A B C : Finset X)
    (ha : Meets G A) (hb : Meets G B) (hc : Meets G C)
    (ha3 : A.card = 3) (hb3 : B.card = 3) (hc4 : C.card ≤ 4)
    (hab : (A ∩ B).card = 1) (hac : (A ∩ C).card = 1) (hbc : (B ∩ C).card = 1) : False := by
  have hA := triple_cover G A ha ha3
  have hB := triple_cover G B hb hb3
  apply C00H3MatchingObstruction.impossible
    (is_matching G A ha) (is_matching G B hb) (is_matching G C hc)
  · rw [pattern_card,inter_eq_left.mpr hA,ha3]
  · rw [pattern_card,inter_eq_left.mpr hB,hb3]
  · rw [pattern_card]
    exact quad_cover G C hc hc4
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hA),hab]
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hA),hac]
  · rw [pattern_inter,pattern_card,inter_eq_left.mpr (inter_subset_left.trans hB),hbc]

end C00H3TwoColorGrid
end


section
/- Two three-block colors exclude three singleton colors when two
of the singleton blocks are triples. -/

open Finset
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.balanced
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00EightCliques (linear large_max)
open C00NormalizeGeometry (proper_disjoint)

namespace C00ThreeSingletonGrid

set_option maxHeartbeats 1400000 in
theorem impossible (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (A B C : Large D) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : csz (Circumstances.c D) (Circumstances.c D A) = 1)
    (hB : csz (Circumstances.c D) (Circumstances.c D B) = 1)
    (hC : csz (Circumstances.c D) (Circumstances.c D C) = 1)
    (hA3 : A.1.card = 3) (hB3 : B.1.card = 3) : False := by
  let c := Circumstances.c D
  let G : Fin 3 ≃ ↥(cblk c g) := (equivFinOfCardEq hg3).symm
  let H : Fin 3 ≃ ↥(cblk c j) := (equivFinOfCardEq hj3).symm
  have color (f : I) (T : Large D) (hT : T ∈ cblk c f) : c T = f := (mem_filter.mp hT).2
  have different (a b : Fin 3) : (G a).1 ≠ (H b).1 := by
    intro he
    exact hgj ((color g _ (G a).2).symm.trans ((congrArg c he).trans (color j _ (H b).2)))
  let grid : C00H3TwoColorGrid.Grid V :=
    ⟨fun i => (G i).1.1, fun i => (H i).1.1,
      fun a b h => proper_disjoint D (G a).2 (G b).2 (fun he => h (G.injective (Subtype.ext he))),
      fun a b h => proper_disjoint D (H a).2 (H b).2 (fun he => h (H.injective (Subtype.ext he))),
      fun a b => linear D (different a b)⟩
  have each (f : I) (hf : csz c f = 3) (T S : Large D) (hT : T ∈ cblk c f)
      (hS : csz c (c S) = 1) : (S.1 ∩ T.1).card = 1 := by
    have hne : S ≠ T := by
      intro he
      have e : c S = f := he.symm ▸ color f T hT
      rw [e, hf] at hS
      omega
    have hle := linear D hne
    have hpos : 0 < (S.1 ∩ T.1).card := card_pos.mpr (by
      rw [inter_comm]
      exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D)
        hf hS hT (mem_filter.mpr ⟨mem_attach _ _,rfl⟩))
    omega
  have meets (S : Large D) (hs : csz c (c S) = 1) : C00H3TwoColorGrid.Meets grid S.1 :=
    ⟨fun i => each g hg3 (G i).1 S (G i).2 hs, fun i => each j hj3 (H i).1 S (H i).2 hs⟩
  have meetSingleton (S T : Large D) (hne : S ≠ T)
      (hs : csz c (c S) = 1) (ht : csz c (c T) = 1) : (S.1 ∩ T.1).card = 1 := by
    have hle := linear D hne
    have hpos : 0 < (S.1 ∩ T.1).card := by
      apply card_pos.mpr
      by_contra he
      exact C00DoubleIntoSingletons.merge_singletons D S T hne hs ht
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he))
    omega
  exact C00H3TwoColorGrid.impossible grid A.1 B.1 C.1 (meets A hA) (meets B hB) (meets C hC)
    hA3 hB3 (large_max D C) (meetSingleton A B hAB hA hB)
    (meetSingleton A C hAC hA hC) (meetSingleton B C hBC hB hC)

theorem at_most_one_quad (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (hQ : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 1)
    (A B C : Large D) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : csz (Circumstances.c D) (Circumstances.c D A) = 1)
    (hB : csz (Circumstances.c D) (Circumstances.c D B) = 1)
    (hC : csz (Circumstances.c D) (Circumstances.c D C) = 1) : False := by
  have sizes (T : Large D) : T.1.card = 3 ∨ T.1.card = 4 := by
    have hmin := (mem_filter.mp T.2).2
    have hmax := large_max D T
    omega
  have twoQuad (S T : Large D) (hne : S ≠ T) (hs : S.1.card = 4) (ht : T.1.card = 4) : False :=
    hne (Subtype.ext (card_le_one.mp hQ _ (mem_filter.mpr ⟨S.2,hs⟩) _
      (mem_filter.mpr ⟨T.2,ht⟩)))
  rcases sizes A with ha | ha
  · rcases sizes B with hb | hb
    · exact impossible D hgj hg3 hj3 A B C hAB hAC hBC hA hB hC ha hb
    · rcases sizes C with hc | hc
      · exact impossible D hgj hg3 hj3 A C B hAC hAB hBC.symm hA hC hB ha hc
      · exact twoQuad B C hBC hb hc
  · rcases sizes B with hb | hb
    · rcases sizes C with hc | hc
      · exact impossible D hgj hg3 hj3 B C A hBC hAB.symm hAC.symm hB hC hA hb hc
      · exact twoQuad A C hAC ha hc
    · exact twoQuad A B hAB ha hb

set_option maxHeartbeats 1000000 in
theorem enough_singletons (D : Circumstances) {g j : I} (hgj : g ≠ j)
    (hg3 : csz (Circumstances.c D) g = 3) (hj3 : csz (Circumstances.c D) j = 3)
    (S : Finset (Large D)) (hS : 3 ≤ S.card)
    (hQ : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card + 2 ≤ S.card)
    (hsingle : ∀ T ∈ S, csz (Circumstances.c D) (Circumstances.c D T) = 1) : False := by
  let Q := (Triples (Circumstances.M D)).filter fun T => T.card = 4
  let U := S.filter fun T => T.1.card = 4
  let R := S.filter fun T => T.1.card ≠ 4
  have hsub : U.image Subtype.val ⊆ Q := by
    intro T hT
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩
  have hU : U.card ≤ Q.card := by
    rw [← card_image_of_injective U Subtype.val_injective]
    exact card_le_card hsub
  have htotal : U.card + R.card = S.card := card_filter_add_card_filter_not (s := S) (fun T : Large D => T.1.card = 4)
  change Q.card + 2 ≤ S.card at hQ
  have hR : 2 ≤ R.card := by omega
  obtain ⟨Aset,hSubset,h2⟩ := exists_subset_card_eq hR
  obtain ⟨A,B,hab,hPair⟩ := card_eq_two.mp h2
  have ha : A ∈ R := hSubset (hPair.symm ▸ mem_insert_self _ _)
  have hb : B ∈ R := hSubset (hPair.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have haS : A ∈ S := (mem_filter.mp ha).1
  have hbS : B ∈ S := (mem_filter.mp hb).1
  have hcPos : 0 < (S \ {A,B}).card := by
    rw [card_sdiff_of_subset (insert_subset haS (singleton_subset_iff.mpr hbS)),card_pair hab]
    omega
  obtain ⟨C,hc⟩ := card_pos.mp hcPos
  have hneA : A ≠ C := fun e => (mem_sdiff.mp hc).2 (e ▸ mem_insert_self _ _)
  have hneB : B ≠ C := fun e => (mem_sdiff.mp hc).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have triple (T : Large D) (hT : T ∈ R) : T.1.card = 3 := by
    have hmin := (mem_filter.mp T.2).2
    have hmax := large_max D T
    have hn := (mem_filter.mp hT).2
    omega
  exact impossible D hgj hg3 hj3 A B C hab hneA hneB
    (hsingle A haS) (hsingle B hbS) (hsingle C (mem_sdiff.mp hc).1) (triple A ha) (triple B hb)

end C00ThreeSingletonGrid
end


section
/- A second three-block color would create the forbidden grid in
the positive-quad H1 cases. -/

open Finset C00H1Palettes
open scoped Classical
open private I Triples csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00ThreeSingletonColors (singles)

namespace C00H1ExtraThreeGrid

set_option maxHeartbeats 950000 in
theorem none (D : Circumstances) (hc : colorSize D = 3)
    (hQ : 0 < ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card) :
    (ofSize D 3).card = 0 := by
  by_contra hn
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (ofSize D 3).card by omega)
  have hg3 : csz (Circumstances.c D) g = 3 := (mem_filter.mp hg).2
  have hne : g ≠ SubA2Frame.i3 (Circumstances.labels D) := (mem_erase.mp (mem_filter.mp hg).1).1
  obtain ⟨hCount,hBlocks⟩ := C00H1Palettes.count D hc
  rw [← C00H1Partition.singleton_count D hc] at hCount hBlocks
  obtain ⟨hBound,hBudget,_⟩ := suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)
  apply C00ThreeSingletonGrid.enough_singletons D hne hg3 hc (singles D)
  · omega
  · omega
  · exact fun T hT => (mem_filter.mp hT).2

end C00H1ExtraThreeGrid
end


section
/- Palette restrictions for the positive-quad H1 subcases. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors
  Circumstances.proper Circumstances.balanced Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hx_not
  suba2_bal_31_hit suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightColoring (Large)
open C00DoubleIntoSingletons (singleton_unique)
open C00NormalizeGeometry (proper_disjoint)
open C00EightCliques (large_max)
open C00ThreeSingletonColors (singles)


open C00H1Palettes C00H1ExactTransport

namespace C00H1PositiveQuads

set_option maxHeartbeats 1400000 in
private theorem five_impossible (D : Circumstances) (hc : colorSize D = 3)
    (hq : ((Triples (Circumstances.M D)).filter fun T => T.card = 4).card ≤ 3)
    (hs : 5 ≤ (singles D).card) : False := by
  obtain ⟨S, hsub, hS⟩ := exists_subset_card_eq hs
  let L := Circumstances.labels D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let c := Circumstances.c D
  let C := cblk c f
  have hC : C.card = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hsz (T : Large D) (hT : T ∈ S) : csz c (c T) = 1 := (mem_filter.mp (hsub hT)).2
  have hnot (T : Large D) (hT : T ∈ S) : c T ≠ f := by
    intro he
    have h := hsz T hT
    rw [he, show csz c f = 3 from hc] at h
    omega
  have hclique (T : Large D) (hT : T ∈ S) (U : Large D) (hU : U ∈ S)
      (hu : T ≠ U) : (T.1 ∩ U.1).Nonempty := by
    by_contra hn
    exact C00DoubleIntoSingletons.merge_singletons D T U hu (hsz T hT) (hsz U hU)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  have meet (A : Large D) (ha : A ∈ C) (T : Large D) (ht : T ∈ S) : (A.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc (hsz T ht) ha
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  have htwo : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, hC]
  obtain ⟨U, Z, hUZ, he⟩ := card_eq_two.mp htwo
  have huE : U ∈ C.erase Tx := by rw [he]; simp
  have hzE : Z ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨huTx, huC⟩ := mem_erase.mp huE
  obtain ⟨hzTx, hzC⟩ := mem_erase.mp hzE
  refine C00FiveSingletons.no_five_through_Tx D S hS
    (fun h => hnot Tx h (SubA2Frame.hTxc L)) ?_ (meet Tx hTx) hclique U Z
    (proper_disjoint D huC hzC hUZ) (proper_disjoint D hTx huC huTx.symm)
    (proper_disjoint D hTx hzC hzTx.symm) ?_ (by omega)
  · intro T hT
    exact SubA2Frame.hx_not L _ (hnot T hT) T (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  · intro T hT
    exact ⟨fun e => hnot T hT (e.symm ▸ (mem_filter.mp huC).2),
      fun e => hnot T hT (e.symm ▸ (mem_filter.mp hzC).2),
      by simpa only [inter_comm] using meet U huC T hT,
      by simpa only [inter_comm] using meet Z hzC T hT⟩

private theorem choose_triple (D : Circumstances) (hs : (quads D).card < (singles D).card) :
    ∃ s ∈ singles D, s.1.card = 3 := by
  by_contra! h
  have h4 (a : Large D) (ha : a ∈ singles D) : a.1.card = 4 := by
    have hmin := (mem_filter.mp a.2).2
    have hmax := large_max D a
    have hn := h a ha
    omega
  have hsub : (singles D).image Subtype.val ⊆ quads D := by
    intro a ha
    obtain ⟨T, hT, rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨T.2, h4 T hT⟩
  have hle := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at hle
  omega

set_option maxHeartbeats 1200000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 3) (hp : 0 < (quads D).card)
    (verify : ∀ m q s b : Nat, q = (quads D).card → 11 ≤ m → m ≤ 13 →
      0 < q → q ≤ 2 → s < 5 → 2 * m + 3 * q ≤ 30 →
      s + b = 6 → s + 2 * b + 3 = m →
      ∀ a z, C00H1QuadGeometryCheck.checkCase a z q s
        (List.replicate b 2) = true) : False := by
  let m := (Triples (Circumstances.M D)).card
  let q := (quads D).card
  let s := (singles D).card
  let b := (ofSize D 2).card
  have ht := C00H1ExtraThreeGrid.none D hc hp
  obtain ⟨hm, hq, _⟩ := suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)
  change m ≤ 13 at hm
  change 2 * m + 3 * q ≤ 30 at hq
  change 0 < q at hp
  obtain ⟨hsum, htotal⟩ := C00H1Palettes.count D hc
  rw [← C00H1Partition.singleton_count D hc] at hsum htotal
  rw [ht] at hsum htotal
  simp only [add_zero,mul_zero] at hsum htotal
  change s + b = 6 at hsum
  change s + 2 * b + 3 = m at htotal
  by_cases h9 : m = 9
  · exact C00NineThreeClass.no_nine_with_three_class D hc h9 (by change q ≤ 4; omega)
  by_cases h10 : m = 10
  · exact C00TenThreeClass.no_ten_with_three_class D hc h10 (by change q ≤ 3; omega)
  have hq2 : q ≤ 2 := by omega
  by_cases h5 : 5 ≤ s
  · exact five_impossible D hc (by change q ≤ 3; omega) h5
  have hlt : q < s := by omega
  obtain ⟨root, hr, hr3⟩ := choose_triple D hlt
  apply C00H1ExactTransport.of_palettes D hc root hr hr3
  simp only [ht,List.replicate_zero,List.append_nil]
  exact verify m q s b rfl (by omega) hm hp hq2 (by omega) hq hsum htotal

end C00H1PositiveQuads
end


section
/- Prune rows by all reserved pairs before forming each color class. -/

open C00NormalizedCertificate C00H1QuadGeometryCheck
open C00NormalizedCertificate (block disjoint)
open C00H1QuadGeometryCheck (Row Family vertices additions compatible meets rowEdges quadCount missed pairsOK orderedAfter groupKey c0Rows singletonCliques combinedEdges colorGroups compatibleWith combine)

namespace C00H1FastGeometry

private def candidateTable : Family := [
  (⟨0xe, 0x800c000⟩, 0),
  (⟨0x16, 0x10014000⟩, 0),
  (⟨0x26, 0x20024000⟩, 0),
  (⟨0x46, 0x40044000⟩, 0),
  (⟨0x86, 0x80084000⟩, 0),
  (⟨0x106, 0x100104000⟩, 0),
  (⟨0x206, 0x200204000⟩, 0),
  (⟨0x406, 0x400404000⟩, 0),
  (⟨0x806, 0x800804000⟩, 0),
  (⟨0x1a, 0x10000018000⟩, 0),
  (⟨0x2a, 0x20000028000⟩, 0),
  (⟨0x4a, 0x40000048000⟩, 0),
  (⟨0x8a, 0x80000088000⟩, 0),
  (⟨0x10a, 0x100000108000⟩, 0),
  (⟨0x20a, 0x200000208000⟩, 0),
  (⟨0x40a, 0x400000408000⟩, 0),
  (⟨0x80a, 0x800000808000⟩, 0),
  (⟨0x32, 0x20000000030000⟩, 0),
  (⟨0x52, 0x40000000050000⟩, 0),
  (⟨0x92, 0x80000000090000⟩, 0),
  (⟨0x112, 0x100000000110000⟩, 0),
  (⟨0x212, 0x200000000210000⟩, 0),
  (⟨0x412, 0x400000000410000⟩, 0),
  (⟨0x812, 0x800000000810000⟩, 0),
  (⟨0x62, 0x40000000000060000⟩, 0),
  (⟨0xa2, 0x800000000000a0000⟩, 0),
  (⟨0x122, 0x100000000000120000⟩, 0),
  (⟨0x222, 0x200000000000220000⟩, 0),
  (⟨0x422, 0x400000000000420000⟩, 0),
  (⟨0x822, 0x800000000000820000⟩, 0),
  (⟨0xc2, 0x800000000000000c0000⟩, 0),
  (⟨0x142, 0x100000000000000140000⟩, 0),
  (⟨0x242, 0x200000000000000240000⟩, 0),
  (⟨0x442, 0x400000000000000440000⟩, 0),
  (⟨0x842, 0x800000000000000840000⟩, 0),
  (⟨0x182, 0x100000000000000000180000⟩, 0),
  (⟨0x282, 0x200000000000000000280000⟩, 0),
  (⟨0x482, 0x400000000000000000480000⟩, 0),
  (⟨0x882, 0x800000000000000000880000⟩, 0),
  (⟨0x302, 0x200000000000000000000300000⟩, 0),
  (⟨0x502, 0x400000000000000000000500000⟩, 0),
  (⟨0x902, 0x800000000000000000000900000⟩, 0),
  (⟨0x602, 0x400000000000000000000000600000⟩, 0),
  (⟨0xa02, 0x800000000000000000000000a00000⟩, 0),
  (⟨0xc02, 0x800000000000000000000000000c00000⟩, 0),
  (⟨0x1c, 0x10018000000⟩, 0),
  (⟨0x2c, 0x20028000000⟩, 0),
  (⟨0x4c, 0x40048000000⟩, 0),
  (⟨0x8c, 0x80088000000⟩, 0),
  (⟨0x10c, 0x100108000000⟩, 0),
  (⟨0x20c, 0x200208000000⟩, 0),
  (⟨0x40c, 0x400408000000⟩, 0),
  (⟨0x80c, 0x800808000000⟩, 0),
  (⟨0x34, 0x20000030000000⟩, 0),
  (⟨0x54, 0x40000050000000⟩, 0),
  (⟨0x94, 0x80000090000000⟩, 0),
  (⟨0x114, 0x100000110000000⟩, 0),
  (⟨0x214, 0x200000210000000⟩, 0),
  (⟨0x414, 0x400000410000000⟩, 0),
  (⟨0x814, 0x800000810000000⟩, 0),
  (⟨0x64, 0x40000000060000000⟩, 0),
  (⟨0xa4, 0x800000000a0000000⟩, 0),
  (⟨0x124, 0x100000000120000000⟩, 0),
  (⟨0x224, 0x200000000220000000⟩, 0),
  (⟨0x424, 0x400000000420000000⟩, 0),
  (⟨0x824, 0x800000000820000000⟩, 0),
  (⟨0xc4, 0x800000000000c0000000⟩, 0),
  (⟨0x144, 0x100000000000140000000⟩, 0),
  (⟨0x244, 0x200000000000240000000⟩, 0),
  (⟨0x444, 0x400000000000440000000⟩, 0),
  (⟨0x844, 0x800000000000840000000⟩, 0),
  (⟨0x184, 0x100000000000000180000000⟩, 0),
  (⟨0x284, 0x200000000000000280000000⟩, 0),
  (⟨0x484, 0x400000000000000480000000⟩, 0),
  (⟨0x884, 0x800000000000000880000000⟩, 0),
  (⟨0x304, 0x200000000000000000300000000⟩, 0),
  (⟨0x504, 0x400000000000000000500000000⟩, 0),
  (⟨0x904, 0x800000000000000000900000000⟩, 0),
  (⟨0x604, 0x400000000000000000000600000000⟩, 0),
  (⟨0xa04, 0x800000000000000000000a00000000⟩, 0),
  (⟨0xc04, 0x800000000000000000000000c00000000⟩, 0),
  (⟨0x38, 0x20030000000000⟩, 0),
  (⟨0x58, 0x40050000000000⟩, 0),
  (⟨0x98, 0x80090000000000⟩, 0),
  (⟨0x118, 0x100110000000000⟩, 0),
  (⟨0x218, 0x200210000000000⟩, 0),
  (⟨0x418, 0x400410000000000⟩, 0),
  (⟨0x818, 0x800810000000000⟩, 0),
  (⟨0x68, 0x40000060000000000⟩, 0),
  (⟨0xa8, 0x800000a0000000000⟩, 0),
  (⟨0x128, 0x100000120000000000⟩, 0),
  (⟨0x228, 0x200000220000000000⟩, 0),
  (⟨0x428, 0x400000420000000000⟩, 0),
  (⟨0x828, 0x800000820000000000⟩, 0),
  (⟨0xc8, 0x800000000c0000000000⟩, 0),
  (⟨0x148, 0x100000000140000000000⟩, 0),
  (⟨0x248, 0x200000000240000000000⟩, 0),
  (⟨0x448, 0x400000000440000000000⟩, 0),
  (⟨0x848, 0x800000000840000000000⟩, 0),
  (⟨0x188, 0x100000000000180000000000⟩, 0),
  (⟨0x288, 0x200000000000280000000000⟩, 0),
  (⟨0x488, 0x400000000000480000000000⟩, 0),
  (⟨0x888, 0x800000000000880000000000⟩, 0),
  (⟨0x308, 0x200000000000000300000000000⟩, 0),
  (⟨0x508, 0x400000000000000500000000000⟩, 0),
  (⟨0x908, 0x800000000000000900000000000⟩, 0),
  (⟨0x608, 0x400000000000000000600000000000⟩, 0),
  (⟨0xa08, 0x800000000000000000a00000000000⟩, 0),
  (⟨0xc08, 0x800000000000000000000c00000000000⟩, 0),
  (⟨0x70, 0x40060000000000000⟩, 0),
  (⟨0xb0, 0x800a0000000000000⟩, 0),
  (⟨0x130, 0x100120000000000000⟩, 0),
  (⟨0x230, 0x200220000000000000⟩, 0),
  (⟨0x430, 0x400420000000000000⟩, 0),
  (⟨0x830, 0x800820000000000000⟩, 0),
  (⟨0xd0, 0x800000c0000000000000⟩, 0),
  (⟨0x150, 0x100000140000000000000⟩, 0),
  (⟨0x250, 0x200000240000000000000⟩, 0),
  (⟨0x450, 0x400000440000000000000⟩, 0),
  (⟨0x850, 0x800000840000000000000⟩, 0),
  (⟨0x190, 0x100000000180000000000000⟩, 0),
  (⟨0x290, 0x200000000280000000000000⟩, 0),
  (⟨0x490, 0x400000000480000000000000⟩, 0),
  (⟨0x890, 0x800000000880000000000000⟩, 0),
  (⟨0x310, 0x200000000000300000000000000⟩, 0),
  (⟨0x510, 0x400000000000500000000000000⟩, 0),
  (⟨0x910, 0x800000000000900000000000000⟩, 0),
  (⟨0x610, 0x400000000000000600000000000000⟩, 0),
  (⟨0xa10, 0x800000000000000a00000000000000⟩, 0),
  (⟨0xc10, 0x800000000000000000c00000000000000⟩, 0),
  (⟨0xe0, 0x800c0000000000000000⟩, 0),
  (⟨0x160, 0x100140000000000000000⟩, 0),
  (⟨0x260, 0x200240000000000000000⟩, 0),
  (⟨0x460, 0x400440000000000000000⟩, 0),
  (⟨0x860, 0x800840000000000000000⟩, 0),
  (⟨0x1a0, 0x100000180000000000000000⟩, 0),
  (⟨0x2a0, 0x200000280000000000000000⟩, 0),
  (⟨0x4a0, 0x400000480000000000000000⟩, 0),
  (⟨0x8a0, 0x800000880000000000000000⟩, 0),
  (⟨0x320, 0x200000000300000000000000000⟩, 0),
  (⟨0x520, 0x400000000500000000000000000⟩, 0),
  (⟨0x920, 0x800000000900000000000000000⟩, 0),
  (⟨0x620, 0x400000000000600000000000000000⟩, 0),
  (⟨0xa20, 0x800000000000a00000000000000000⟩, 0),
  (⟨0xc20, 0x800000000000000c00000000000000000⟩, 0),
  (⟨0x1c0, 0x100180000000000000000000⟩, 0),
  (⟨0x2c0, 0x200280000000000000000000⟩, 0),
  (⟨0x4c0, 0x400480000000000000000000⟩, 0),
  (⟨0x8c0, 0x800880000000000000000000⟩, 0),
  (⟨0x340, 0x200000300000000000000000000⟩, 0),
  (⟨0x540, 0x400000500000000000000000000⟩, 0),
  (⟨0x940, 0x800000900000000000000000000⟩, 0),
  (⟨0x640, 0x400000000600000000000000000000⟩, 0),
  (⟨0xa40, 0x800000000a00000000000000000000⟩, 0),
  (⟨0xc40, 0x800000000000c00000000000000000000⟩, 0),
  (⟨0x380, 0x200300000000000000000000000⟩, 0),
  (⟨0x580, 0x400500000000000000000000000⟩, 0),
  (⟨0x980, 0x800900000000000000000000000⟩, 0),
  (⟨0x680, 0x400000600000000000000000000000⟩, 0),
  (⟨0xa80, 0x800000a00000000000000000000000⟩, 0),
  (⟨0xc80, 0x800000000c00000000000000000000000⟩, 0),
  (⟨0x700, 0x400600000000000000000000000000⟩, 0),
  (⟨0xb00, 0x800a00000000000000000000000000⟩, 0),
  (⟨0xd00, 0x800000c00000000000000000000000000⟩, 0),
  (⟨0xe00, 0x800c00000000000000000000000000000⟩, 0),
  (⟨0x1e, 0x1001801c000⟩, 1),
  (⟨0x2e, 0x2002802c000⟩, 1),
  (⟨0x4e, 0x4004804c000⟩, 1),
  (⟨0x8e, 0x8008808c000⟩, 1),
  (⟨0x10e, 0x10010810c000⟩, 1),
  (⟨0x20e, 0x20020820c000⟩, 1),
  (⟨0x40e, 0x40040840c000⟩, 1),
  (⟨0x80e, 0x80080880c000⟩, 1),
  (⟨0x36, 0x20000030034000⟩, 1),
  (⟨0x56, 0x40000050054000⟩, 1),
  (⟨0x96, 0x80000090094000⟩, 1),
  (⟨0x116, 0x100000110114000⟩, 1),
  (⟨0x216, 0x200000210214000⟩, 1),
  (⟨0x416, 0x400000410414000⟩, 1),
  (⟨0x816, 0x800000810814000⟩, 1),
  (⟨0x66, 0x40000000060064000⟩, 1),
  (⟨0xa6, 0x800000000a00a4000⟩, 1),
  (⟨0x126, 0x100000000120124000⟩, 1),
  (⟨0x226, 0x200000000220224000⟩, 1),
  (⟨0x426, 0x400000000420424000⟩, 1),
  (⟨0x826, 0x800000000820824000⟩, 1),
  (⟨0xc6, 0x800000000000c00c4000⟩, 1),
  (⟨0x146, 0x100000000000140144000⟩, 1),
  (⟨0x246, 0x200000000000240244000⟩, 1),
  (⟨0x446, 0x400000000000440444000⟩, 1),
  (⟨0x846, 0x800000000000840844000⟩, 1),
  (⟨0x186, 0x100000000000000180184000⟩, 1),
  (⟨0x286, 0x200000000000000280284000⟩, 1),
  (⟨0x486, 0x400000000000000480484000⟩, 1),
  (⟨0x886, 0x800000000000000880884000⟩, 1),
  (⟨0x306, 0x200000000000000000300304000⟩, 1),
  (⟨0x506, 0x400000000000000000500504000⟩, 1),
  (⟨0x906, 0x800000000000000000900904000⟩, 1),
  (⟨0x606, 0x400000000000000000000600604000⟩, 1),
  (⟨0xa06, 0x800000000000000000000a00a04000⟩, 1),
  (⟨0xc06, 0x800000000000000000000000c00c04000⟩, 1),
  (⟨0x3a, 0x20030000038000⟩, 1),
  (⟨0x5a, 0x40050000058000⟩, 1),
  (⟨0x9a, 0x80090000098000⟩, 1),
  (⟨0x11a, 0x100110000118000⟩, 1),
  (⟨0x21a, 0x200210000218000⟩, 1),
  (⟨0x41a, 0x400410000418000⟩, 1),
  (⟨0x81a, 0x800810000818000⟩, 1),
  (⟨0x6a, 0x40000060000068000⟩, 1),
  (⟨0xaa, 0x800000a00000a8000⟩, 1),
  (⟨0x12a, 0x100000120000128000⟩, 1),
  (⟨0x22a, 0x200000220000228000⟩, 1),
  (⟨0x42a, 0x400000420000428000⟩, 1),
  (⟨0x82a, 0x800000820000828000⟩, 1),
  (⟨0xca, 0x800000000c00000c8000⟩, 1),
  (⟨0x14a, 0x100000000140000148000⟩, 1),
  (⟨0x24a, 0x200000000240000248000⟩, 1),
  (⟨0x44a, 0x400000000440000448000⟩, 1),
  (⟨0x84a, 0x800000000840000848000⟩, 1),
  (⟨0x18a, 0x100000000000180000188000⟩, 1),
  (⟨0x28a, 0x200000000000280000288000⟩, 1),
  (⟨0x48a, 0x400000000000480000488000⟩, 1),
  (⟨0x88a, 0x800000000000880000888000⟩, 1),
  (⟨0x30a, 0x200000000000000300000308000⟩, 1),
  (⟨0x50a, 0x400000000000000500000508000⟩, 1),
  (⟨0x90a, 0x800000000000000900000908000⟩, 1),
  (⟨0x60a, 0x400000000000000000600000608000⟩, 1),
  (⟨0xa0a, 0x800000000000000000a00000a08000⟩, 1),
  (⟨0xc0a, 0x800000000000000000000c00000c08000⟩, 1),
  (⟨0x72, 0x40060000000070000⟩, 1),
  (⟨0xb2, 0x800a00000000b0000⟩, 1),
  (⟨0x132, 0x100120000000130000⟩, 1),
  (⟨0x232, 0x200220000000230000⟩, 1),
  (⟨0x432, 0x400420000000430000⟩, 1),
  (⟨0x832, 0x800820000000830000⟩, 1),
  (⟨0xd2, 0x800000c00000000d0000⟩, 1),
  (⟨0x152, 0x100000140000000150000⟩, 1),
  (⟨0x252, 0x200000240000000250000⟩, 1),
  (⟨0x452, 0x400000440000000450000⟩, 1),
  (⟨0x852, 0x800000840000000850000⟩, 1),
  (⟨0x192, 0x100000000180000000190000⟩, 1),
  (⟨0x292, 0x200000000280000000290000⟩, 1),
  (⟨0x492, 0x400000000480000000490000⟩, 1),
  (⟨0x892, 0x800000000880000000890000⟩, 1),
  (⟨0x312, 0x200000000000300000000310000⟩, 1),
  (⟨0x512, 0x400000000000500000000510000⟩, 1),
  (⟨0x912, 0x800000000000900000000910000⟩, 1),
  (⟨0x612, 0x400000000000000600000000610000⟩, 1),
  (⟨0xa12, 0x800000000000000a00000000a10000⟩, 1),
  (⟨0xc12, 0x800000000000000000c00000000c10000⟩, 1),
  (⟨0xe2, 0x800c00000000000e0000⟩, 1),
  (⟨0x162, 0x100140000000000160000⟩, 1),
  (⟨0x262, 0x200240000000000260000⟩, 1),
  (⟨0x462, 0x400440000000000460000⟩, 1),
  (⟨0x862, 0x800840000000000860000⟩, 1),
  (⟨0x1a2, 0x1000001800000000001a0000⟩, 1),
  (⟨0x2a2, 0x2000002800000000002a0000⟩, 1),
  (⟨0x4a2, 0x4000004800000000004a0000⟩, 1),
  (⟨0x8a2, 0x8000008800000000008a0000⟩, 1),
  (⟨0x322, 0x200000000300000000000320000⟩, 1),
  (⟨0x522, 0x400000000500000000000520000⟩, 1),
  (⟨0x922, 0x800000000900000000000920000⟩, 1),
  (⟨0x622, 0x400000000000600000000000620000⟩, 1),
  (⟨0xa22, 0x800000000000a00000000000a20000⟩, 1),
  (⟨0xc22, 0x800000000000000c00000000000c20000⟩, 1),
  (⟨0x1c2, 0x1001800000000000001c0000⟩, 1),
  (⟨0x2c2, 0x2002800000000000002c0000⟩, 1),
  (⟨0x4c2, 0x4004800000000000004c0000⟩, 1),
  (⟨0x8c2, 0x8008800000000000008c0000⟩, 1),
  (⟨0x342, 0x200000300000000000000340000⟩, 1),
  (⟨0x542, 0x400000500000000000000540000⟩, 1),
  (⟨0x942, 0x800000900000000000000940000⟩, 1),
  (⟨0x642, 0x400000000600000000000000640000⟩, 1),
  (⟨0xa42, 0x800000000a00000000000000a40000⟩, 1),
  (⟨0xc42, 0x800000000000c00000000000000c40000⟩, 1),
  (⟨0x382, 0x200300000000000000000380000⟩, 1),
  (⟨0x582, 0x400500000000000000000580000⟩, 1),
  (⟨0x982, 0x800900000000000000000980000⟩, 1),
  (⟨0x682, 0x400000600000000000000000680000⟩, 1),
  (⟨0xa82, 0x800000a00000000000000000a80000⟩, 1),
  (⟨0xc82, 0x800000000c00000000000000000c80000⟩, 1),
  (⟨0x702, 0x400600000000000000000000700000⟩, 1),
  (⟨0xb02, 0x800a00000000000000000000b00000⟩, 1),
  (⟨0xd02, 0x800000c00000000000000000000d00000⟩, 1),
  (⟨0xe02, 0x800c00000000000000000000000e00000⟩, 1),
  (⟨0x3c, 0x20030038000000⟩, 1),
  (⟨0x5c, 0x40050058000000⟩, 1),
  (⟨0x9c, 0x80090098000000⟩, 1),
  (⟨0x11c, 0x100110118000000⟩, 1),
  (⟨0x21c, 0x200210218000000⟩, 1),
  (⟨0x41c, 0x400410418000000⟩, 1),
  (⟨0x81c, 0x800810818000000⟩, 1),
  (⟨0x6c, 0x40000060068000000⟩, 1),
  (⟨0xac, 0x800000a00a8000000⟩, 1),
  (⟨0x12c, 0x100000120128000000⟩, 1),
  (⟨0x22c, 0x200000220228000000⟩, 1),
  (⟨0x42c, 0x400000420428000000⟩, 1),
  (⟨0x82c, 0x800000820828000000⟩, 1),
  (⟨0xcc, 0x800000000c00c8000000⟩, 1),
  (⟨0x14c, 0x100000000140148000000⟩, 1),
  (⟨0x24c, 0x200000000240248000000⟩, 1),
  (⟨0x44c, 0x400000000440448000000⟩, 1),
  (⟨0x84c, 0x800000000840848000000⟩, 1),
  (⟨0x18c, 0x100000000000180188000000⟩, 1),
  (⟨0x28c, 0x200000000000280288000000⟩, 1),
  (⟨0x48c, 0x400000000000480488000000⟩, 1),
  (⟨0x88c, 0x800000000000880888000000⟩, 1),
  (⟨0x30c, 0x200000000000000300308000000⟩, 1),
  (⟨0x50c, 0x400000000000000500508000000⟩, 1),
  (⟨0x90c, 0x800000000000000900908000000⟩, 1),
  (⟨0x60c, 0x400000000000000000600608000000⟩, 1),
  (⟨0xa0c, 0x800000000000000000a00a08000000⟩, 1),
  (⟨0xc0c, 0x800000000000000000000c00c08000000⟩, 1),
  (⟨0x74, 0x40060000070000000⟩, 1),
  (⟨0xb4, 0x800a00000b0000000⟩, 1),
  (⟨0x134, 0x100120000130000000⟩, 1),
  (⟨0x234, 0x200220000230000000⟩, 1),
  (⟨0x434, 0x400420000430000000⟩, 1),
  (⟨0x834, 0x800820000830000000⟩, 1),
  (⟨0xd4, 0x800000c00000d0000000⟩, 1),
  (⟨0x154, 0x100000140000150000000⟩, 1),
  (⟨0x254, 0x200000240000250000000⟩, 1),
  (⟨0x454, 0x400000440000450000000⟩, 1),
  (⟨0x854, 0x800000840000850000000⟩, 1),
  (⟨0x194, 0x100000000180000190000000⟩, 1),
  (⟨0x294, 0x200000000280000290000000⟩, 1),
  (⟨0x494, 0x400000000480000490000000⟩, 1),
  (⟨0x894, 0x800000000880000890000000⟩, 1),
  (⟨0x314, 0x200000000000300000310000000⟩, 1),
  (⟨0x514, 0x400000000000500000510000000⟩, 1),
  (⟨0x914, 0x800000000000900000910000000⟩, 1),
  (⟨0x614, 0x400000000000000600000610000000⟩, 1),
  (⟨0xa14, 0x800000000000000a00000a10000000⟩, 1),
  (⟨0xc14, 0x800000000000000000c00000c10000000⟩, 1),
  (⟨0xe4, 0x800c00000000e0000000⟩, 1),
  (⟨0x164, 0x100140000000160000000⟩, 1),
  (⟨0x264, 0x200240000000260000000⟩, 1),
  (⟨0x464, 0x400440000000460000000⟩, 1),
  (⟨0x864, 0x800840000000860000000⟩, 1),
  (⟨0x1a4, 0x1000001800000001a0000000⟩, 1),
  (⟨0x2a4, 0x2000002800000002a0000000⟩, 1),
  (⟨0x4a4, 0x4000004800000004a0000000⟩, 1),
  (⟨0x8a4, 0x8000008800000008a0000000⟩, 1),
  (⟨0x324, 0x200000000300000000320000000⟩, 1),
  (⟨0x524, 0x400000000500000000520000000⟩, 1),
  (⟨0x924, 0x800000000900000000920000000⟩, 1),
  (⟨0x624, 0x400000000000600000000620000000⟩, 1),
  (⟨0xa24, 0x800000000000a00000000a20000000⟩, 1),
  (⟨0xc24, 0x800000000000000c00000000c20000000⟩, 1),
  (⟨0x1c4, 0x1001800000000001c0000000⟩, 1),
  (⟨0x2c4, 0x2002800000000002c0000000⟩, 1),
  (⟨0x4c4, 0x4004800000000004c0000000⟩, 1),
  (⟨0x8c4, 0x8008800000000008c0000000⟩, 1),
  (⟨0x344, 0x200000300000000000340000000⟩, 1),
  (⟨0x544, 0x400000500000000000540000000⟩, 1),
  (⟨0x944, 0x800000900000000000940000000⟩, 1),
  (⟨0x644, 0x400000000600000000000640000000⟩, 1),
  (⟨0xa44, 0x800000000a00000000000a40000000⟩, 1),
  (⟨0xc44, 0x800000000000c00000000000c40000000⟩, 1),
  (⟨0x384, 0x200300000000000000380000000⟩, 1),
  (⟨0x584, 0x400500000000000000580000000⟩, 1),
  (⟨0x984, 0x800900000000000000980000000⟩, 1),
  (⟨0x684, 0x400000600000000000000680000000⟩, 1),
  (⟨0xa84, 0x800000a00000000000000a80000000⟩, 1),
  (⟨0xc84, 0x800000000c00000000000000c80000000⟩, 1),
  (⟨0x704, 0x400600000000000000000700000000⟩, 1),
  (⟨0xb04, 0x800a00000000000000000b00000000⟩, 1),
  (⟨0xd04, 0x800000c00000000000000000d00000000⟩, 1),
  (⟨0xe04, 0x800c00000000000000000000e00000000⟩, 1),
  (⟨0x78, 0x40060070000000000⟩, 1),
  (⟨0xb8, 0x800a00b0000000000⟩, 1),
  (⟨0x138, 0x100120130000000000⟩, 1),
  (⟨0x238, 0x200220230000000000⟩, 1),
  (⟨0x438, 0x400420430000000000⟩, 1),
  (⟨0x838, 0x800820830000000000⟩, 1),
  (⟨0xd8, 0x800000c00d0000000000⟩, 1),
  (⟨0x158, 0x100000140150000000000⟩, 1),
  (⟨0x258, 0x200000240250000000000⟩, 1),
  (⟨0x458, 0x400000440450000000000⟩, 1),
  (⟨0x858, 0x800000840850000000000⟩, 1),
  (⟨0x198, 0x100000000180190000000000⟩, 1),
  (⟨0x298, 0x200000000280290000000000⟩, 1),
  (⟨0x498, 0x400000000480490000000000⟩, 1),
  (⟨0x898, 0x800000000880890000000000⟩, 1),
  (⟨0x318, 0x200000000000300310000000000⟩, 1),
  (⟨0x518, 0x400000000000500510000000000⟩, 1),
  (⟨0x918, 0x800000000000900910000000000⟩, 1),
  (⟨0x618, 0x400000000000000600610000000000⟩, 1),
  (⟨0xa18, 0x800000000000000a00a10000000000⟩, 1),
  (⟨0xc18, 0x800000000000000000c00c10000000000⟩, 1),
  (⟨0xe8, 0x800c00000e0000000000⟩, 1),
  (⟨0x168, 0x100140000160000000000⟩, 1),
  (⟨0x268, 0x200240000260000000000⟩, 1),
  (⟨0x468, 0x400440000460000000000⟩, 1),
  (⟨0x868, 0x800840000860000000000⟩, 1),
  (⟨0x1a8, 0x1000001800001a0000000000⟩, 1),
  (⟨0x2a8, 0x2000002800002a0000000000⟩, 1),
  (⟨0x4a8, 0x4000004800004a0000000000⟩, 1),
  (⟨0x8a8, 0x8000008800008a0000000000⟩, 1),
  (⟨0x328, 0x200000000300000320000000000⟩, 1),
  (⟨0x528, 0x400000000500000520000000000⟩, 1),
  (⟨0x928, 0x800000000900000920000000000⟩, 1),
  (⟨0x628, 0x400000000000600000620000000000⟩, 1),
  (⟨0xa28, 0x800000000000a00000a20000000000⟩, 1),
  (⟨0xc28, 0x800000000000000c00000c20000000000⟩, 1),
  (⟨0x1c8, 0x1001800000001c0000000000⟩, 1),
  (⟨0x2c8, 0x2002800000002c0000000000⟩, 1),
  (⟨0x4c8, 0x4004800000004c0000000000⟩, 1),
  (⟨0x8c8, 0x8008800000008c0000000000⟩, 1),
  (⟨0x348, 0x200000300000000340000000000⟩, 1),
  (⟨0x548, 0x400000500000000540000000000⟩, 1),
  (⟨0x948, 0x800000900000000940000000000⟩, 1),
  (⟨0x648, 0x400000000600000000640000000000⟩, 1),
  (⟨0xa48, 0x800000000a00000000a40000000000⟩, 1),
  (⟨0xc48, 0x800000000000c00000000c40000000000⟩, 1),
  (⟨0x388, 0x200300000000000380000000000⟩, 1),
  (⟨0x588, 0x400500000000000580000000000⟩, 1),
  (⟨0x988, 0x800900000000000980000000000⟩, 1),
  (⟨0x688, 0x400000600000000000680000000000⟩, 1),
  (⟨0xa88, 0x800000a00000000000a80000000000⟩, 1),
  (⟨0xc88, 0x800000000c00000000000c80000000000⟩, 1),
  (⟨0x708, 0x400600000000000000700000000000⟩, 1),
  (⟨0xb08, 0x800a00000000000000b00000000000⟩, 1),
  (⟨0xd08, 0x800000c00000000000000d00000000000⟩, 1),
  (⟨0xe08, 0x800c00000000000000000e00000000000⟩, 1),
  (⟨0xf0, 0x800c00e0000000000000⟩, 1),
  (⟨0x170, 0x100140160000000000000⟩, 1),
  (⟨0x270, 0x200240260000000000000⟩, 1),
  (⟨0x470, 0x400440460000000000000⟩, 1),
  (⟨0x870, 0x800840860000000000000⟩, 1),
  (⟨0x1b0, 0x1000001801a0000000000000⟩, 1),
  (⟨0x2b0, 0x2000002802a0000000000000⟩, 1),
  (⟨0x4b0, 0x4000004804a0000000000000⟩, 1),
  (⟨0x8b0, 0x8000008808a0000000000000⟩, 1),
  (⟨0x330, 0x200000000300320000000000000⟩, 1),
  (⟨0x530, 0x400000000500520000000000000⟩, 1),
  (⟨0x930, 0x800000000900920000000000000⟩, 1),
  (⟨0x630, 0x400000000000600620000000000000⟩, 1),
  (⟨0xa30, 0x800000000000a00a20000000000000⟩, 1),
  (⟨0xc30, 0x800000000000000c00c20000000000000⟩, 1),
  (⟨0x1d0, 0x1001800001c0000000000000⟩, 1),
  (⟨0x2d0, 0x2002800002c0000000000000⟩, 1),
  (⟨0x4d0, 0x4004800004c0000000000000⟩, 1),
  (⟨0x8d0, 0x8008800008c0000000000000⟩, 1),
  (⟨0x350, 0x200000300000340000000000000⟩, 1),
  (⟨0x550, 0x400000500000540000000000000⟩, 1),
  (⟨0x950, 0x800000900000940000000000000⟩, 1),
  (⟨0x650, 0x400000000600000640000000000000⟩, 1),
  (⟨0xa50, 0x800000000a00000a40000000000000⟩, 1),
  (⟨0xc50, 0x800000000000c00000c40000000000000⟩, 1),
  (⟨0x390, 0x200300000000380000000000000⟩, 1),
  (⟨0x590, 0x400500000000580000000000000⟩, 1),
  (⟨0x990, 0x800900000000980000000000000⟩, 1),
  (⟨0x690, 0x400000600000000680000000000000⟩, 1),
  (⟨0xa90, 0x800000a00000000a80000000000000⟩, 1),
  (⟨0xc90, 0x800000000c00000000c80000000000000⟩, 1),
  (⟨0x710, 0x400600000000000700000000000000⟩, 1),
  (⟨0xb10, 0x800a00000000000b00000000000000⟩, 1),
  (⟨0xd10, 0x800000c00000000000d00000000000000⟩, 1),
  (⟨0xe10, 0x800c00000000000000e00000000000000⟩, 1),
  (⟨0x1e0, 0x1001801c0000000000000000⟩, 1),
  (⟨0x2e0, 0x2002802c0000000000000000⟩, 1),
  (⟨0x4e0, 0x4004804c0000000000000000⟩, 1),
  (⟨0x8e0, 0x8008808c0000000000000000⟩, 1),
  (⟨0x360, 0x200000300340000000000000000⟩, 1),
  (⟨0x560, 0x400000500540000000000000000⟩, 1),
  (⟨0x960, 0x800000900940000000000000000⟩, 1),
  (⟨0x660, 0x400000000600640000000000000000⟩, 1),
  (⟨0xa60, 0x800000000a00a40000000000000000⟩, 1),
  (⟨0xc60, 0x800000000000c00c40000000000000000⟩, 1),
  (⟨0x3a0, 0x200300000380000000000000000⟩, 1),
  (⟨0x5a0, 0x400500000580000000000000000⟩, 1),
  (⟨0x9a0, 0x800900000980000000000000000⟩, 1),
  (⟨0x6a0, 0x400000600000680000000000000000⟩, 1),
  (⟨0xaa0, 0x800000a00000a80000000000000000⟩, 1),
  (⟨0xca0, 0x800000000c00000c80000000000000000⟩, 1),
  (⟨0x720, 0x400600000000700000000000000000⟩, 1),
  (⟨0xb20, 0x800a00000000b00000000000000000⟩, 1),
  (⟨0xd20, 0x800000c00000000d00000000000000000⟩, 1),
  (⟨0xe20, 0x800c00000000000e00000000000000000⟩, 1),
  (⟨0x3c0, 0x200300380000000000000000000⟩, 1),
  (⟨0x5c0, 0x400500580000000000000000000⟩, 1),
  (⟨0x9c0, 0x800900980000000000000000000⟩, 1),
  (⟨0x6c0, 0x400000600680000000000000000000⟩, 1),
  (⟨0xac0, 0x800000a00a80000000000000000000⟩, 1),
  (⟨0xcc0, 0x800000000c00c80000000000000000000⟩, 1),
  (⟨0x740, 0x400600000700000000000000000000⟩, 1),
  (⟨0xb40, 0x800a00000b00000000000000000000⟩, 1),
  (⟨0xd40, 0x800000c00000d00000000000000000000⟩, 1),
  (⟨0xe40, 0x800c00000000e00000000000000000000⟩, 1),
  (⟨0x780, 0x400600700000000000000000000000⟩, 1),
  (⟨0xb80, 0x800a00b00000000000000000000000⟩, 1),
  (⟨0xd80, 0x800000c00d00000000000000000000000⟩, 1),
  (⟨0xe80, 0x800c00000e00000000000000000000000⟩, 1),
  (⟨0xf00, 0x800c00e00000000000000000000000000⟩, 1)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem candidate_eq : candidateTable = candidateRows := by decide +kernel

private def grouped (C S : Family) (q n used : Nat) : List Family :=
  let available := (candidateTable.filter fun a =>
    decide (a.2 ≤ q) && (C ++ S).all (compatible a)).filter
    (fun a => disjoint (rowEdges a) used)
  (additions (fun a b => !meets a b) n available).filter fun p =>
    decide (quadCount p ≤ q) && p.any (fun a => !missed S a) && pairsOK C S p

private def fastCombine (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → List Family
  | [], q, _, _ => if q = 0 then [[]] else []
  | n :: ns, q, used, previous =>
    (grouped C S q n used).flatMap fun group =>
      if orderedAfter previous n group then
        (fastCombine C S ns (q - quadCount group) (combinedEdges group used)
          (some (n, groupKey group))).map (group ++ ·)
      else []

private def fastLayouts (a b : Bool) (q s : Nat) (sizes : List Nat) : List Family :=
  let C := c0Rows a b
  if quadCount C ≤ q then
    (singletonCliques a b s).flatMap fun S =>
      if quadCount (C ++ S) ≤ q then
        (fastCombine C S sizes (q - quadCount (C ++ S)) (combinedEdges (C ++ S) 0) none).map
          (fun rest => C ++ S ++ rest)
      else []
  else []

private def fastCheck (a b : Bool) (q s : Nat) (sizes : List Nat) : Bool :=
  (fastLayouts a b q s sizes).all checkLayout

private def eligibleSingletons (a b : Bool) (q s : Nat) : List Family :=
  (singletonCliques a b s).filter fun S => quadCount (c0Rows a b ++ S) ≤ q

private def checkFrom (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → Family → Bool
  | [], q, _, _, current => if q = 0 then checkLayout current else true
  | n :: ns, q, used, previous, current =>
    (grouped C S q n used).all fun group =>
      if orderedAfter previous n group then
        checkFrom C S ns (q - quadCount group) (combinedEdges group used)
          (some (n, groupKey group)) (current ++ group)
      else true

private theorem subset_checkFrom (C S : Family) (sizes : List Nat)
    {q used : Nat} {previous : Option (Nat × Nat)} {current rest : Family}
    (hCheck : checkFrom C S sizes q used previous current = true)
    (hRest : rest ∈ fastCombine C S sizes q used previous) : checkLayout (current ++ rest) = true := by
  induction sizes generalizing q used previous current rest with
  | nil =>
    unfold fastCombine at hRest
    split at hRest
    next h =>
      have he : rest = [] := List.mem_singleton.mp hRest
      subst rest
      simpa [checkFrom, h] using hCheck
    next => simp at hRest
  | cons n ns ih =>
    unfold fastCombine at hRest
    obtain ⟨g, hg, hRest⟩ := List.mem_flatMap.mp hRest
    split at hRest
    next hAfter =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hRest
      unfold checkFrom at hCheck
      have hgCheck := List.all_eq_true.mp hCheck g hg
      rw [if_pos hAfter] at hgCheck
      simpa only [List.append_assoc] using ih hgCheck hr
    next => simp at hRest

private def fastAt (a b : Bool) (q : Nat) (sizes : List Nat) (singletons : Family) : Bool :=
  let current := c0Rows a b ++ singletons
  checkFrom (c0Rows a b) singletons sizes (q - quadCount current) (combinedEdges current 0) none current

private def fastWindow (a b : Bool) (q s : Nat) (sizes : List Nat) (start count : Nat) : Bool :=
  let eligible := eligibleSingletons a b q s
  (List.range' start count).all fun i =>
    (eligible[i]?).elim true (fastAt a b q sizes)

theorem appendWindows {a b : Bool} {q s : Nat} {sizes : List Nat} {start n m : Nat}
    (ha : fastWindow a b q s sizes start n = true)
    (hb : fastWindow a b q s sizes (start + n) m = true) :
    fastWindow a b q s sizes start (n + m) = true := by
  unfold fastWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

theorem repeatWindows {a b : Bool} {q s : Nat} {sizes : List Nat} (start count : Nat)
    (h : ∀ i : Fin count, fastWindow a b q s sizes (start + i.val) 1 = true) :
    fastWindow a b q s sizes start count = true := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have hprev : fastWindow a b q s sizes start n = true :=
      ih (fun i => h ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩)
    exact appendWindows hprev (h ⟨n, Nat.lt_succ_self n⟩)

private theorem additions_prune (fit : Row → Row → Bool) (keep : Row → Bool) (n : Nat)
    {available result : Family} (hs : result ∈ additions fit n available) (hk : result.all keep = true) :
    result ∈ additions fit n (available.filter keep) := by
  induction n generalizing available result with
  | zero => simpa [additions] using hs
  | succ n ih =>
    unfold additions at hs ⊢
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hs
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have hkeep : keep a = true ∧ m.all keep = true := by
      simpa [List.all_cons, Bool.and_eq_true_iff] using hk
    let f := fun b => decide (vertices a < vertices b) && fit a b
    have htail := ih hm hkeep.2
    have he : (available.filter f).filter keep = (available.filter keep).filter f := by
      simp only [List.filter_filter]
      congr 1
      funext b
      exact Bool.and_comm _ _
    rw [he] at htail
    exact List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨ha, hkeep.1⟩,
      List.mem_map.mpr ⟨m, htail, rfl⟩⟩

private theorem grouped_complete {C S p : Family} {q n used : Nat}
    (hm : p ∈ colorGroups C S q n) (hc : compatibleWith p used = true) :
    p ∈ grouped C S q n used := by
  unfold colorGroups at hm
  unfold grouped
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hm
  rw [candidate_eq]
  exact List.mem_filter.mpr ⟨additions_prune _ _ _ hm hc, hp⟩

private theorem fastCombine_complete (C S : Family) (ns : List Nat)
    {q used : Nat} {prev : Option (Nat × Nat)} {rows : Family}
    (hm : rows ∈ combine C S ns q used prev) :
    rows ∈ fastCombine C S ns q used prev := by
  induction ns generalizing q used prev rows with
  | nil => simpa [combine, fastCombine] using hm
  | cons n ns ih =>
    unfold combine at hm
    obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hm
    split at hr
    next he =>
      have h := Bool.and_eq_true_iff.mp he
      unfold fastCombine
      refine List.mem_flatMap.mpr ⟨g, grouped_complete hg h.2, ?_⟩
      rw [if_pos h.1]
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨t, ih ht, rfl⟩
    next => simp at hr

private theorem fastLayouts_complete {a b : Bool} {q s : Nat} {sizes : List Nat} {rows : Family}
    (hm : rows ∈ layouts a b q s sizes) : rows ∈ fastLayouts a b q s sizes := by
  simp only [layouts] at hm
  simp only [fastLayouts]
  split at hm
  next h =>
    rw [if_pos h]
    obtain ⟨S, hS, hr⟩ := List.mem_flatMap.mp hm
    refine List.mem_flatMap.mpr ⟨S, hS, ?_⟩
    split at hr
    next he =>
      rw [if_pos he]
      obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨rest, fastCombine_complete _ _ _ hrest, rfl⟩
    next => simp at hr
  next => simp at hm

theorem sound {a b : Bool} {q s : Nat} {sizes : List Nat}
    (h : fastCheck a b q s sizes = true) : checkCase a b q s sizes = true :=
  List.all_eq_true.mpr fun row hm => List.all_eq_true.mp h row (fastLayouts_complete hm)

theorem sound_window {a b : Bool} {q s limit : Nat} {sizes : List Nat}
    (hCount : (eligibleSingletons a b q s).length ≤ limit)
    (hCheck : fastWindow a b q s sizes 0 limit = true) : checkCase a b q s sizes = true := by
  apply sound
  apply List.all_eq_true.mpr
  intro row hMem
  simp only [fastLayouts] at hMem
  split at hMem
  next _ =>
    obtain ⟨S, hs, hh⟩ := List.mem_flatMap.mp hMem
    split at hh
    next hBudget =>
      obtain ⟨rest, hRest, rfl⟩ := List.mem_map.mp hh
      have hS : S ∈ eligibleSingletons a b q s :=
        List.mem_filter.mpr ⟨hs, decide_eq_true hBudget⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hS
      have hR : i ∈ List.range' 0 limit := List.mem_range'.mpr
        ⟨i, hi.trans_le hCount, by simp⟩
      have h := List.all_eq_true.mp hCheck i hR
      change ((eligibleSingletons a b q s)[i]?).elim true (fastAt a b q sizes) = true at h
      have he' : (eligibleSingletons a b q s)[i]? = some S := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
      rw [he'] at h
      exact subset_checkFrom _ _ _ h hRest
    next => simp at hh
  next => simp at hMem

end C00H1FastGeometry
end


section
/- Compute a group edge mask once and check it against the occupied edges. -/

open C00H1QuadGeometryCheck (Family rowEdges combinedEdges compatibleWith)
open C00NormalizedCertificate (disjoint)

namespace C00PackedGroupEdges

theorem combine_or (rows : Family) (used : Nat) :
    combinedEdges rows used = used ||| combinedEdges rows 0 := by
  induction rows generalizing used with
  | nil => simp [combinedEdges]
  | cons r tail ih =>
    simp only [combinedEdges, List.foldl_cons] at *
    rw [ih (used ||| rowEdges r), show 0 ||| rowEdges r = rowEdges r by simp, ih (rowEdges r),
      Nat.or_assoc]

theorem aggregate_compatibility (rows : Family) (used : Nat)
    (h : compatibleWith rows used = true) :
    disjoint (combinedEdges rows 0) used = true := by
  induction rows with
  | nil => simp [combinedEdges,disjoint]
  | cons r tail ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp h
    have hw := ih ht
    change disjoint (combinedEdges tail (0 ||| rowEdges r)) used = true
    rw [combine_or, Nat.zero_or]
    unfold disjoint at hr hw ⊢
    rw [beq_iff_eq] at hr hw ⊢
    rw [Nat.and_or_distrib_right, hr, hw]
    decide

end C00PackedGroupEdges
end


section
/- Cache available color groups before checking combinations of
groups with the same distinguished and singleton blocks. -/

open C00H1QuadGeometryCheck C00PackedGroupEdges
open C00H1QuadGeometryCheck (Family Row c0Rows rowEdges compatible missed pairsOK groupKey quadCount colorGroups compatibleWith additions combinedEdges orderedAfter combine)
open C00H1FastGeometry (eligibleSingletons grouped grouped_complete)
open C00NormalizedCertificate (disjoint)

namespace C00H1CachedGeometry

private theorem adds_mono (fit : Row → Row → Bool) (n : Nat) {P Q : Family}
    (h : P ⊆ Q) {rows : Family} (hm : rows ∈ additions fit n P) : rows ∈ additions fit n Q := by
  induction n generalizing P Q rows with
  | zero => simpa [additions] using hm
  | succ n ih =>
    rw [additions] at hm ⊢
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hm
    refine List.mem_flatMap.mpr ⟨r, h hr, List.mem_map.mpr ⟨tail, ih ?_ ht, rfl⟩⟩
    intro b hb
    exact List.mem_filter.mpr ⟨h (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩

private theorem color_groups_mono (C S : Family) {q maxq n : Nat} {rows : Family}
    (hq : q ≤ maxq) (h : rows ∈ colorGroups C S q n) : rows ∈ colorGroups C S maxq n := by
  unfold colorGroups at h ⊢
  obtain ⟨hr, hp⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hp
  apply List.mem_filter.mpr
  refine ⟨adds_mono _ _ ?_ hr, ?_⟩
  · intro r hm
    obtain ⟨hr, hh⟩ := List.mem_filter.mp hm
    have hk := Bool.and_eq_true_iff.mp hh
    exact List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ((of_decide_eq_true hk.1).trans hq),hk.2⟩⟩
  · simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨⟨hp.1.1.trans hq, hp.1.2⟩,hp.2⟩

private structure Entry where
  rows : Family
  edges : Nat
  quads : Nat

private def entry (rows : Family) : Entry := ⟨rows, combinedEdges rows 0, quadCount rows⟩

private def prepare (C S : Family) (q n : Nat) : List Entry :=
  (grouped C S q n 0).map entry

private def checkCached (cache : Nat → List Entry) :
    List Nat → Nat → Nat → Option (Nat × Nat) → Family → Bool
  | [], q, _, _, current => if q = 0 then checkLayout current else true
  | n :: ns, q, used, prev, current =>
    (cache n).all fun item =>
      if decide (item.quads ≤ q) && orderedAfter prev n item.rows && disjoint item.edges used then
        checkCached cache ns (q - item.quads) (used ||| item.edges)
          (some (n, groupKey item.rows)) (current ++ item.rows)
      else true

set_option maxHeartbeats 1100000 in
private theorem check_mem (C S : Family) (cache : Nat → List Entry) (maxq : Nat)
    (complete : ∀ n g, g ∈ colorGroups C S maxq n → entry g ∈ cache n)
    (sizes : List Nat) {q used : Nat} {prev : Option (Nat × Nat)} {current extra : Family}
    (hq : q ≤ maxq)
    (checked : checkCached cache sizes q used prev current = true)
    (hm : extra ∈ combine C S sizes q used prev) : checkLayout (current ++ extra) = true := by
  induction sizes generalizing q used prev current extra with
  | nil =>
    unfold combine at hm
    split at hm
    next h =>
      obtain rfl : extra = [] := List.mem_singleton.mp hm
      simpa [checkCached, h] using checked
    next => simp at hm
  | cons n ns ih =>
    unfold combine at hm
    obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp hm
    split at ht
    next hOk =>
      obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp ht
      have hh := Bool.and_eq_true_iff.mp hOk
      have hCount := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2).1
      have hqg : quadCount g ≤ q := by
        exact of_decide_eq_true ((Bool.and_eq_true_iff.mp hCount).1)
      have hMask := aggregate_compatibility g used hh.2
      have hEntry := complete n g (color_groups_mono C S hq hg)
      have hc := List.all_eq_true.mp checked (entry g) hEntry
      have passes : (decide ((entry g).quads ≤ q) && orderedAfter prev n (entry g).rows &&
          disjoint (entry g).edges used) = true := by
        change (decide (quadCount g ≤ q) && orderedAfter prev n g &&
          disjoint (combinedEdges g 0) used) = true
        simp [hqg, hh.1, hMask]
      rw [if_pos passes] at hc
      simp only [entry] at hc
      rw [← combine_or] at hc
      simpa only [List.append_assoc] using ih ((Nat.sub_le q (quadCount g)).trans hq) hc hrest
    next => simp at ht

private def cacheAt (C S : Family) (remaining : Nat) : Nat → List Entry :=
  let twos := prepare C S remaining 2
  let threes := prepare C S remaining 3
  fun n => if n = 2 then twos else if n = 3 then threes else prepare C S remaining n

private theorem cache_complete (C S : Family) (q n : Nat) (g : Family)
    (h : g ∈ colorGroups C S q n) : entry g ∈ cacheAt C S q n := by
  have hm : g ∈ grouped C S q n 0 := grouped_complete h (by
    exact List.all_eq_true.mpr (fun _ _ => by simp [disjoint]))
  by_cases h2 : n = 2
  · subst n
    simp only [cacheAt, if_pos rfl, prepare]
    exact List.mem_map.mpr ⟨g,hm,rfl⟩
  · by_cases h3 : n = 3
    · subst n
      simp only [cacheAt, if_neg h2, if_pos rfl, prepare]
      exact List.mem_map.mpr ⟨g,hm,rfl⟩
    · simp only [cacheAt, if_neg h2, if_neg h3, prepare]
      exact List.mem_map.mpr ⟨g,hm,rfl⟩

private def fastAt (a b : Bool) (q : Nat) (sizes : List Nat) (S : Family) : Bool :=
  let C := c0Rows a b
  let current := C ++ S
  let remaining := q - quadCount current
  checkCached (cacheAt C S remaining) sizes remaining (combinedEdges current 0) none current

private def fastWindow (a b : Bool) (q s : Nat) (sizes : List Nat) (start count : Nat) : Bool :=
  let eligible := eligibleSingletons a b q s
  (List.range' start count).all fun i =>
    (eligible[i]?).elim true (fastAt a b q sizes)

theorem appendWindows {a b : Bool} {q s : Nat} {sizes : List Nat} {start n m : Nat}
    (ha : fastWindow a b q s sizes start n = true)
    (hb : fastWindow a b q s sizes (start + n) m = true) :
    fastWindow a b q s sizes start (n + m) = true := by
  unfold fastWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

theorem repeatWindows {a b : Bool} {q s : Nat} {sizes : List Nat} (start count : Nat)
    (h : ∀ i : Fin count, fastWindow a b q s sizes (start + i.val) 1 = true) :
    fastWindow a b q s sizes start count = true := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have hprev : fastWindow a b q s sizes start n = true :=
      ih (fun i => h ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩)
    exact appendWindows hprev (h ⟨n, Nat.lt_succ_self n⟩)

theorem sound_window {a b : Bool} {q s limit : Nat} {sizes : List Nat}
    (hCount : (eligibleSingletons a b q s).length ≤ limit)
    (hCheck : fastWindow a b q s sizes 0 limit = true) : checkCase a b q s sizes = true := by
  apply List.all_eq_true.mpr
  intro row hMem
  simp only [layouts] at hMem
  split at hMem
  next _ =>
    obtain ⟨S, hs, hh⟩ := List.mem_flatMap.mp hMem
    split at hh
    next hBudget =>
      obtain ⟨rest, hRest, rfl⟩ := List.mem_map.mp hh
      have hS : S ∈ eligibleSingletons a b q s := List.mem_filter.mpr ⟨hs, decide_eq_true hBudget⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hS
      have hR : i ∈ List.range' 0 limit := List.mem_range'.mpr ⟨i, hi.trans_le hCount, by simp⟩
      have h := List.all_eq_true.mp hCheck i hR
      change ((eligibleSingletons a b q s)[i]?).elim true (fastAt a b q sizes) = true at h
      have he' : (eligibleSingletons a b q s)[i]? = some S := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
      rw [he'] at h
      exact check_mem _ _ _ _ (cache_complete _ _ _) _ le_rfl h hRest
    next => simp at hh
  next => simp at hMem

end C00H1CachedGeometry
end


open C00H1QuadGeometryCheck (checkCase)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := ∀ a b : Bool, checkCase a b 1 4 [2, 2] = true
def H2 : Prop := ∀ a b : Bool, checkCase a b 1 3 [2, 2, 2] = true
def H3 : Prop := ∀ a b : Bool, checkCase a b 1 2 [2, 2, 2, 2] = true

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro step1 step2 step3 D hc hGoal
  change (C00H1ExactTransport.quads D).card = 1 at hGoal
  apply C00H1PositiveQuads.impossible D hc (by omega)
  intro m q s b hqD hm11 hm13 hqPos hqTwo hsFive hBudget hSum hCount a z
  have hq : q = 1 := by omega
  by_cases h11 : m = 11
  · have hs : s = 4 := by omega
    have hb : b = 2 := by omega
    simpa [hq,hs,hb] using step1 a z
  by_cases h12 : m = 12
  · have hs : s = 3 := by omega
    have hb : b = 3 := by omega
    simpa [hq,hs,hb] using step2 a z
  have hs : s = 2 := by omega
  have hb : b = 4 := by omega
  simpa [hq,hs,hb] using step3 a z

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
