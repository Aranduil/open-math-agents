import OMAStatements.S_mo_474314

/-!
# Disproof of mo-474314 (Five-colorability of 1-planar graphs with minimum degree 7)

We construct a 48-vertex 1-planar graph `G` with `G.minDegree = 7` containing `K_6`
(so `¬ G.Colorable 5`). Geometrically, `G` consists of two nested 1-planar
rhombicuboctahedron drawings (each with all 18 square faces convex and both diagonals
added) connected across an empty inner triangle of the outer drawing and the outer
triangle of the inner drawing by the 9 edges of `K_{3,3}` (3 convex trapezoids with
crossed diagonals), forming `K_6`.
-/

namespace OMA.P_mo_474314

open OMA.S_mo_474314

-- Scale the original drawing by 3 and add (i²+i) mod 8 to ordinate i.
-- This separates collinearities so that orientation alone certifies separation.
def pxVal (n : Nat) : Int :=
  [6945,2106,2106,1635,-1377,-705,-705,-324,
   -3474,255,687,792,-2361,-816,-87,162,
   -3474,687,255,792,-2361,-87,-816,162,
   -141,-51,-36,-33,27,12,18,6,
   39,-18,-9,-15,42,9,6,-3,
   102,-21,9,-18,54,-3,24,-6].getD n 0

def pyVal (n : Nat) : Int :=
  [0,-1510,1518,4,4,-501,509,0,
   -6015,-2578,1197,361,-1064,-1410,866,282,
   6015,-1189,2586,-353,1072,-858,1418,-282,
   -36,23,-36,-5,10,21,-4,3,
   141,53,-21,-8,37,39,-16,-6,
   -105,23,-48,7,-5,24,-22,6].getD n 0

def pt (v : Fin 48) : Int × Int := (pxVal v.1, pyVal v.1)

def adjMaskVal (n : Nat) : Nat :=
  [328462,656141,330763,658439,5255392,10498256,5292208,1103833907312,
   1126915,2240771,4507660,8963084,1123120,2233136,4492480,1103832304832,
   5509381,11018762,5325829,10651658,4526416,9052832,1393744,1103826159776,
   5510686343296,11008219283456,5549282295808,11046773325824,88170846748672,176131508535296,88788516732928,176748373213184,
   18906504790144,37593899073536,75625985474560,150375596294144,18842826833920,37465805029376,75371307335680,149863220117504,
   92432083484800,184864150126592,89352583512064,178705167024128,75940658937856,151881317875712,23383144136704,46766288273408].getD n 0

def adjBool (u v : Fin 48) : Bool := ((adjMaskVal u.1 >>> v.1) &&& 1) == 1

abbrev Edge := Fin 48 × Fin 48

def edgeList : List Edge :=
  (List.finRange 48).flatMap fun i =>
    ((List.finRange 48).filter fun j => i < j && adjBool i j).map (i, ·)

def iorient (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def sameSide (a b c d : Int × Int) : Bool :=
  let o1 := iorient a b c
  let o2 := iorient a b d
  (o1 > 0 && o2 >= 0) || (o1 >= 0 && o2 > 0) || (o1 < 0 && o2 <= 0) || (o1 <= 0 && o2 < 0)

def disjointOpenSeg (a b c d : Int × Int) : Bool := sameSide a b c d || sameSide c d a b

def crossDet (a b c d : Int × Int) : Int :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

def possible (e : Edge) : List Edge := edgeList.filter fun f =>
  e != f && !disjointOpenSeg (pt e.1) (pt e.2) (pt f.1) (pt f.2)

theorem pairCheck (e : Edge) (he : e ∈ edgeList) :
    (possible e).length ≤ 1 ∧ ∀ f ∈ possible e, crossDet (pt e.1) (pt e.2) (pt f.1) (pt f.2) ≠ 0 := by
  have h : (edgeList.all fun e => decide ((possible e).length ≤ 1) &&
      (possible e).all fun f => crossDet (pt e.1) (pt e.2) (pt f.1) (pt f.2) != 0) = true := by
    decide +kernel
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  exact h e he

theorem avoids (e : Edge) (he : e ∈ edgeList) (v : Fin 48)
    (h : iorient (pt e.1) (pt e.2) (pt v) = 0) : v = e.1 ∨ v = e.2 := by
  have ok : (edgeList.all fun e => (List.finRange 48).all fun v =>
      v == e.1 || v == e.2 || iorient (pt e.1) (pt e.2) (pt v) != 0) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  exact (ok e he v).resolve_right (not_not.mpr h)

theorem adjBool_symm : ∀ u v : Fin 48, adjBool u v = true → adjBool v u = true := by decide
theorem adjBool_irrefl : ∀ v : Fin 48, adjBool v v ≠ true := by decide

def G : SimpleGraph (Fin 48) where
  Adj u v := adjBool u v = true
  symm := ⟨adjBool_symm⟩
  loopless := ⟨adjBool_irrefl⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjBool u v = true))

def k6Verts : Fin 6 → Fin 48 := ![7, 15, 23, 24, 32, 40]

theorem k6_adj : ∀ i j : Fin 6, i ≠ j → G.Adj (k6Verts i) (k6Verts j) := by decide

theorem not_colorable_5 : ¬ G.Colorable 5 := by
  intro ⟨c⟩
  have hlt : Fintype.card (Fin 5) < Fintype.card (Fin 6) := by decide
  obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (k6Verts i)) hlt
  exact c.valid (k6_adj i j hij) hceq

theorem deg_ge_7 : ∀ v : Fin 48, 7 ≤ G.degree v := by decide
theorem deg_0_eq_7 : G.degree 0 = 7 := by decide

theorem minDeg_eq_7 : G.minDegree = 7 := by
  apply le_antisymm
  · exact (G.minDegree_le_degree 0).trans_eq deg_0_eq_7
  · exact G.le_minDegree_of_forall_le_degree 7 deg_ge_7

noncomputable def pos (v : Fin 48) : Plane :=
  WithLp.toLp 2 ![(pxVal v.1 : ℝ), (pyVal v.1 : ℝ)]

theorem pos_coord0 (v : Fin 48) : pos v 0 = (pxVal v.1 : ℝ) := rfl
theorem pos_coord1 (v : Fin 48) : pos v 1 = (pyVal v.1 : ℝ) := rfl

theorem pos_injective : Function.Injective pos := by
  intro u v huv
  have h0 : (pxVal u.1 : ℝ) = (pxVal v.1 : ℝ) := by
    have := congrArg (fun p : Plane => p 0) huv
    simpa [pos_coord0] using this
  have h1 : (pyVal u.1 : ℝ) = (pyVal v.1 : ℝ) := by
    have := congrArg (fun p : Plane => p 1) huv
    simpa [pos_coord1] using this
  have hpx : pxVal u.1 = pxVal v.1 := by exact_mod_cast h0
  have hpy : pyVal u.1 = pyVal v.1 := by exact_mod_cast h1
  have ok : ∀ i j : Fin 48, pt i = pt j → i=j := by decide +kernel
  exact ok u v (Prod.ext hpx hpy)

noncomputable def seg (p q : Plane) : C(unitInterval, Plane) :=
  ⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩

def orderedPair (s : Sym2 (Fin 48)) : Fin 48 × Fin 48 :=
  Sym2.lift ⟨fun u v => if u ≤ v then (u, v) else (v, u), by
    intro u v
    dsimp
    split_ifs with h1 h2 h2
    · have : u = v := le_antisymm h1 h2
      subst this; rfl
    · rfl
    · rfl
    · exact absurd (le_total u v) (by simp [h1, h2])⟩ s

theorem orderedPair_mk (u v : Fin 48) :
    orderedPair s(u, v) = if u ≤ v then (u, v) else (v, u) := rfl

theorem orderedPair_in_edgeList (e : G.edgeSet) : orderedPair e.1 ∈ edgeList := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := hs
    have hne : u ≠ v := G.ne_of_adj hadj
    have hlt : ∀ a b : Fin 48, a < b → adjBool a b = true → (a, b) ∈ edgeList := by
      intro a b hab hbool
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨b,?_,rfl⟩⟩
      simp [hab,hbool]
    rw [orderedPair_mk]
    split_ifs with huv
    · exact hlt u v (lt_of_le_of_ne huv hne) hadj
    · exact hlt v u (lt_of_not_ge huv) (adjBool_symm u v hadj)

theorem orderedPair_inj {e1 e2 : G.edgeSet} (h : orderedPair e1.1 = orderedPair e2.1) :
    e1 = e2 := by
  apply Subtype.ext
  rcases e1 with ⟨s1, _⟩
  rcases e2 with ⟨s2, _⟩
  induction s1 using Sym2.ind with
  | _ u1 v1 =>
    induction s2 using Sym2.ind with
    | _ u2 v2 =>
      dsimp only at h
      rw [orderedPair_mk, orderedPair_mk] at h
      split_ifs at h with h1 h2 h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Sym2.eq_swap
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

noncomputable def arc (e : G.edgeSet) : C(unitInterval, Plane) :=
  let p := orderedPair e.1
  seg (pos p.1) (pos p.2)

theorem seg_inj {p q : Plane} (hpq : p ≠ q) : Function.Injective (seg p q) := by
  intro t1 t2 ht
  dsimp [seg] at ht
  have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (q - p) = 0 := by
    have h0 : (1 - (t1 : ℝ)) • p + (t1 : ℝ) • q - ((1 - (t2 : ℝ)) • p + (t2 : ℝ) • q) = 0 :=
      sub_eq_zero.mpr ht
    calc ((t1 : ℝ) - (t2 : ℝ)) • (q - p)
        = (1 - (t1 : ℝ)) • p + (t1 : ℝ) • q - ((1 - (t2 : ℝ)) • p + (t2 : ℝ) • q) := by
          module
      _ = 0 := h0
  rcases smul_eq_zero.mp hsub with hdt | hqp
  · exact Subtype.ext (sub_eq_zero.mp hdt)
  · exact absurd (sub_eq_zero.mp hqp).symm hpq

theorem arc_inj (e : G.edgeSet) : Function.Injective (arc e) := by
  apply seg_inj
  apply pos_injective.ne
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := G.ne_of_adj hs
    dsimp [orderedPair_mk]
    split_ifs
    · exact hne
    · exact hne.symm

theorem arc_endpoints (e : G.edgeSet) : Sym2.map pos e.1 = s(arc e 0, arc e 1) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have h0 : ∀ p q : Plane, seg p q 0 = p := fun p q => by simp [seg]
    have h1 : ∀ p q : Plane, seg p q 1 = q := fun p q => by simp [seg]
    dsimp [arc, orderedPair_mk]
    split_ifs <;> simp [h0, h1, Sym2.eq_swap]

def rorient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem rorient_pos (a b c : Fin 48) :
    rorient (pos a) (pos b) (pos c) = (iorient (pt a) (pt b) (pt c) : ℝ) := by
  simp [rorient, iorient, pt, pos_coord0, pos_coord1]

theorem rorient_seg (a b c d : Plane) (t : ℝ) :
    rorient a b ((1 - t) • c + t • d) = (1 - t) * rorient a b c + t * rorient a b d := by
  simp [rorient]; ring

theorem seg_coord0 (a b : Plane) (t : ℝ) :
    ((1 - t) • a + t • b) 0 = (1 - t) * a 0 + t * b 0 := by
  simp

theorem seg_coord1 (a b : Plane) (t : ℝ) :
    ((1 - t) • a + t • b) 1 = (1 - t) * a 1 + t * b 1 := by
  simp

theorem arc_avoids_vertices (e : G.edgeSet) (v : Fin 48) : pos v ∉ edgeInterior (arc e) := by
  rintro ⟨t, ht, htv⟩
  let a := (orderedPair e.1).1
  let b := (orderedPair e.1).2
  have hor : rorient (pos a) (pos b) (pos v) = 0 := by
    have eq : pos v = (1 - (t : ℝ)) • pos a + (t : ℝ) • pos b := htv.symm
    rw [eq,rorient_seg]
    unfold rorient; ring
  rw [rorient_pos] at hor
  have h : iorient (pt a) (pt b) (pt v) = 0 := by exact_mod_cast hor
  rcases avoids _ (orderedPair_in_edgeList e) v h with rfl|rfl
  · have hz : t = 0 := arc_inj e (htv.trans (by simp [arc,seg]))
    exact ht.1.ne' (by rw [hz];rfl)
  · have ho : t = 1 := arc_inj e (htv.trans (by simp [arc,seg]))
    exact ht.2.ne (by rw [ho];rfl)

theorem disjointOpenSeg_sound {a b c d : Fin 48}
    (hdisj : disjointOpenSeg (pt a) (pt b) (pt c) (pt d) = true)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (heq : (1 - t) • pos a + t • pos b = (1 - s) • pos c + s • pos d) : False := by
  have hor_ab : rorient (pos a) (pos b) ((1 - s) • pos c + s • pos d) = 0 := by
    rw [← heq, rorient_seg]; unfold rorient; ring
  have hor_cd : rorient (pos c) (pos d) ((1 - t) • pos a + t • pos b) = 0 := by
    rw [heq, rorient_seg]; unfold rorient; ring
  rw [rorient_seg, rorient_pos, rorient_pos] at hor_ab hor_cd
  have sep {u v : Int} {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
      (he : (1-r)*(u:ℝ)+r*(v:ℝ)=0)
      (h : (u > 0 ∧ v ≥ 0) ∨ (u ≥ 0 ∧ v > 0) ∨ (u < 0 ∧ v ≤ 0) ∨ (u ≤ 0 ∧ v < 0)) : False := by
    have h0 := hr.1
    have h1 : 0 < 1-r := sub_pos.mpr hr.2
    rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> rify at x y <;> nlinarith only [he,h0,h1,x,y]
  rcases (Bool.or_eq_true _ _).mp hdisj with h|h
  · apply sep hs hor_ab
    simpa only [sameSide,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] using h
  · apply sep ht hor_cd
    simpa only [sameSide,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] using h

theorem unique_seg_intersection {a b c d : Fin 48}
    (hdet : crossDet (pt a) (pt b) (pt c) (pt d) ≠ 0)
    {t1 s1 t2 s2 : ℝ}
    (h1 : (1 - t1) • pos a + t1 • pos b = (1 - s1) • pos c + s1 • pos d)
    (h2 : (1 - t2) • pos a + t2 • pos b = (1 - s2) • pos c + s2 • pos d) :
    (1 - t1) • pos a + t1 • pos b = (1 - t2) • pos a + t2 • pos b := by
  have hx1 := congrArg (fun p : Plane => p 0) h1
  have hy1 := congrArg (fun p : Plane => p 1) h1
  have hx2 := congrArg (fun p : Plane => p 0) h2
  have hy2 := congrArg (fun p : Plane => p 1) h2
  simp only [seg_coord0, seg_coord1, pos_coord0, pos_coord1] at hx1 hy1 hx2 hy2
  have hdetR : ((crossDet (pt a) (pt b) (pt c) (pt d) : Int) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  have hmul : (t1 - t2) * ((crossDet (pt a) (pt b) (pt c) (pt d) : Int) : ℝ) = 0 := by
    simp only [crossDet, pt]
    push_cast
    linear_combination (pyVal d.1 - pyVal c.1 : ℝ) * (hx1 - hx2) -
      (pxVal d.1 - pxVal c.1 : ℝ) * (hy1 - hy2)
  have ht : t1 = t2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdetR)
  rw [ht]

theorem at_most_one_crossing (e : G.edgeSet) :
    Set.Subsingleton {fp : G.edgeSet × Plane |
      fp.1 ≠ e ∧ fp.2 ∈ edgeInterior (arc e) ∩ edgeInterior (arc fp.1)} := by
  rintro ⟨e1, p1⟩ ⟨hne1, ⟨t1, ht1, rfl⟩, ⟨s1, hs1, h1p⟩⟩ ⟨e2, p2⟩ ⟨hne2, ⟨t2, ht2, rfl⟩, ⟨s2, hs2, h2p⟩⟩
  have hit {f : G.edgeSet} {t s : unitInterval} (hne : f ≠ e)
      (ht : (t:ℝ) ∈ Set.Ioo (0:ℝ) 1) (hs : (s:ℝ) ∈ Set.Ioo (0:ℝ) 1)
      (hp : arc f s = arc e t) : orderedPair f.1 ∈ possible (orderedPair e.1) := by
    refine List.mem_filter.mpr ⟨orderedPair_in_edgeList f,?_⟩
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff]
    exact ⟨fun h => hne (orderedPair_inj h).symm,fun h => disjointOpenSeg_sound h ht hs hp.symm⟩
  obtain ⟨hl,hd⟩ := pairCheck _ (orderedPair_in_edgeList e)
  have h1 := hit hne1 ht1 hs1 h1p
  have h2 := hit hne2 ht2 hs2 h2p
  have hdet := hd _ h1
  have he : e1 = e2 := by
    apply orderedPair_inj
    generalize possible (orderedPair e.1) = l at h1 h2 hl
    rcases l with _|⟨x,_|⟨y,ys⟩⟩ <;> simp at h1 h2 hl
    exact h1.trans h2.symm
  subst e2
  exact Prod.ext rfl (unique_seg_intersection hdet h1p.symm h2p.symm)

theorem isOnePlanar_G : IsOnePlanar G := by
  refine ⟨pos, arc, pos_injective, arc_inj, arc_endpoints, arc_avoids_vertices, ?_⟩
  exact at_most_one_crossing

end OMA.P_mo_474314

open OMA.P_mo_474314 OMA.S_mo_474314 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474314.main) := by
  intro h
  exact not_colorable_5 (h (Fin 48) G isOnePlanar_G (Or.inr minDeg_eq_7))
