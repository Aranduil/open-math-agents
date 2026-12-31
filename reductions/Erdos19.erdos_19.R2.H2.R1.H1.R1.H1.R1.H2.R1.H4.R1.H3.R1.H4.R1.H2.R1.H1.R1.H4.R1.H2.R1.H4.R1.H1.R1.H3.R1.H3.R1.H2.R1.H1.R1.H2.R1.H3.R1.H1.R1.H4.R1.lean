import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-! Split the first color group search into four lists. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)

open private C00H1CachedGeometry.Entry C00H1CachedGeometry.cacheAt
  C00H1CachedGeometry.Entry.quads C00H1CachedGeometry.Entry.rows C00H1CachedGeometry.Entry.edges
  C00H1CachedGeometry.checkCached C00H1CachedGeometry.fastAt
  C00H1QuadGeometryCheck.c0Rows C00H1QuadGeometryCheck.quadCount
  C00H1QuadGeometryCheck.combinedEdges C00H1QuadGeometryCheck.orderedAfter
  C00H1QuadGeometryCheck.groupKey C00NormalizedCertificate.disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1CachedGeometry (Entry cacheAt checkCached fastAt)
open C00H1CachedGeometry.Entry (quads rows edges)
open C00H1QuadGeometryCheck (c0Rows quadCount combinedEdges orderedAfter groupKey)
open C00NormalizedCertificate (disjoint)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1

private def quarter {α : Type} (part : Nat) (xs : List α) : List α :=
  let k := (xs.length + 3) / 4
  let ys := xs.drop k
  let zs := ys.drop k
  match part with
  | 0 => xs.take k
  | 1 => ys.take k
  | 2 => zs.take k
  | _ => zs.drop k

private theorem all_quarters {α : Type} (f : α → Bool) (xs : List α)
    (h0 : (quarter 0 xs).all f = true) (h1 : (quarter 1 xs).all f = true)
    (h2 : (quarter 2 xs).all f = true) (h3 : (quarter 3 xs).all f = true) :
    xs.all f = true := by
  let k := (xs.length + 3) / 4
  change (xs.take k).all f = true at h0
  change ((xs.drop k).take k).all f = true at h1
  change (((xs.drop k).drop k).take k).all f = true at h2
  change (((xs.drop k).drop k).drop k).all f = true at h3
  have join {ys : List α} (front : (ys.take k).all f = true)
      (back : (ys.drop k).all f = true) : ys.all f = true := by
    rw [← List.take_append_drop k ys, List.all_append, front, back]
    rfl
  exact join h0 (join h1 (join h2 h3))

private def checkQuarter (part i : Nat) : Bool :=
  match (eligibleSingletons false false 1 2)[24 + i]? with
  | none => true
  | some S =>
    let C := c0Rows false false
    let current := C ++ S
    let q := 1 - quadCount current
    let used := combinedEdges current 0
    let cache := cacheAt C S q
    (quarter part (cache 2)).all fun item =>
      if decide ((quads item) ≤ q) && orderedAfter none 2 (rows item) && disjoint (edges item) used then
        checkCached cache [2, 2, 2] (q - (quads item)) (used ||| (edges item))
          (some (2, groupKey (rows item))) (current ++ (rows item))
      else true

def H1 : Prop := ∀ i : Fin 8, checkQuarter 0 i.val = true
def H2 : Prop := ∀ i : Fin 8, checkQuarter 1 i.val = true
def H3 : Prop := ∀ i : Fin 8, checkQuarter 2 i.val = true
def H4 : Prop := ∀ i : Fin 8, checkQuarter 3 i.val = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro h0 h1 h2 h3
  change fastWindow false false 1 2 [2, 2, 2, 2] 24 8 = true
  apply repeatWindows 24 8
  intro i
  have r0 := h0 i
  have r1 := h1 i
  have r2 := h2 i
  have r3 := h3 i
  simp only [fastWindow, List.range'_one, List.all_cons, List.all_nil, Bool.and_true]
  change ((eligibleSingletons false false 1 2)[24 + i.val]?).elim true
      (fastAt false false 1 [2, 2, 2, 2]) = true
  cases hS : (eligibleSingletons false false 1 2)[24 + i.val]? with
  | none => rfl
  | some S =>
      simp only [checkQuarter, hS] at r0 r1 r2 r3
      exact all_quarters _ _ r0 r1 r2 r3

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
