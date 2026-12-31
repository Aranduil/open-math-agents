import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! Reduce the two-block color classes case to finite normalized windows via fast bitwise kernel. -/


section
open Finset E19H4Absorb7Pd9
open scoped Classical
open private V B I Triples csz cblk pd remaining nb used ac td rdeg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3 SubA2Frame.Tx
  uFOf from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00TwoOnlyBundle_HelperDefs

private abbrev w0 (D : Circumstances) := SubA2Frame.w0 (Circumstances.labels D)
private abbrev w1 (D : Circumstances) := SubA2Frame.w1 (Circumstances.labels D)
private abbrev w2 (D : Circumstances) := SubA2Frame.w2 (Circumstances.labels D)
private abbrev i0 (D : Circumstances) := SubA2Frame.i0 (Circumstances.labels D)
private abbrev i1 (D : Circumstances) := SubA2Frame.i1 (Circumstances.labels D)
private abbrev i2 (D : Circumstances) := SubA2Frame.i2 (Circumstances.labels D)
private abbrev i3 (D : Circumstances) := SubA2Frame.i3 (Circumstances.labels D)

private abbrev W (D : Circumstances) : B := {w0 D, w1 D, w2 D}
private abbrev Y (D : Circumstances) : B := nb (remaining (Circumstances.M D) (Circumstances.A D)) (Circumstances.x D)
private abbrev O (D : Circumstances) : Finset I := {i0 D, i1 D, i2 D}
private abbrev F (D : Circumstances) : Finset I := univ \ insert (i3 D) (O D)
private abbrev use0 (D : Circumstances) (v : V) : Prop :=
  i3 D ∈ used (Circumstances.c D) (Circumstances.A D) v
private def wCount (D : Circumstances) := ((W D).filter (use0 D)).card
private def yCount (D : Circumstances) := ((Y D).filter (use0 D)).card
private abbrev W34 (D : Circumstances) : B :=
  {SubA2Frame.w3 (Circumstances.labels D), SubA2Frame.w4 (Circumstances.labels D)}

private abbrev low (D : Circumstances) : Prop :=
  (∀ y ∈ Y D, rdeg (Circumstances.M D) (Circumstances.A D) y < 5) ∧
    (∀ w ∈ W D, ¬ (5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) w ∧
      2 ≤ ac (Circumstances.A D) w ∧
      ¬ (rdeg (Circumstances.M D) (Circumstances.A D) w = 6 ∧
        ac (Circumstances.A D) w = 4 ∧ td (Circumstances.M D) w = 0) ∧
      (rdeg (Circumstances.M D) (Circumstances.A D) w ≠ 5 ∨ use0 D w ∨
        6 ≤ 2 + wCount D + yCount D))) ∧
    (∀ w ∈ W34 D, ¬ (5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) w ∧
      1 ≤ ac (Circumstances.A D) w ∧
      1 ≤ uFOf (F D) (Circumstances.c D) (Circumstances.A D) w))

theorem proper_disjoint (D : Circumstances) {a b : ↑(Triples (Circumstances.M D))} {i : I}
    (ha : a ∈ cblk (Circumstances.c D) i) (hb : b ∈ cblk (Circumstances.c D) i) (hne : a ≠ b) :
    Disjoint a.1 b.1 :=
  disjoint_iff_inter_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
    Circumstances.proper D a b hne ⟨v, hv⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

end C00TwoOnlyBundle_HelperDefs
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

namespace C00TwoOnlyBundle_EightColoring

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

theorem no_disjoint_triple (D : Circumstances) (hm : (Triples (Circumstances.M D)).card = 8)
    {a b c : Large D} (hab : Disjoint a.1 b.1) (hac : Disjoint a.1 c.1)
    (hbc : Disjoint b.1 c.1) : False := by
  have hne {p q : Large D} (h : Disjoint p.1 q.1) : p ≠ q := by
    intro he
    subst q
    rw [disjoint_self] at h
    have hp := (mem_filter.mp p.2).2
    simpa [h] using hp
  let P : Finset (Large D) := {a, b, c}
  have hP : P.card = 3 := by simp [P, hne hab, hne hac, hne hbc]
  apply contradiction_of_partial D P 1 (fun _ => 0) (by rw [hP, hm])
  intro p hp q hq hpq _
  simp only [P, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact (hpq rfl).elim | exact hab | exact hac | exact hbc |
      exact hab.symm | exact hac.symm | exact hbc.symm

theorem no_disjoint_matching (D : Circumstances) (hm : (Triples (Circumstances.M D)).card = 8)
    {a b c d : Large D} (hab : Disjoint a.1 b.1) (hcd : Disjoint c.1 d.1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hne {p q : Large D} (h : Disjoint p.1 q.1) : p ≠ q := by
    intro he
    subst q
    rw [disjoint_self] at h
    have hp := (mem_filter.mp p.2).2
    simpa [h] using hp
  let P : Finset (Large D) := {a, b, c, d}
  have hP : P.card = 4 := by simp [P, hne hab, hne hcd, hac, had, hbc, hbd]
  let g : Large D → Fin 2 := fun p => if p = a ∨ p = b then 0 else 1
  apply contradiction_of_partial D P 2 g (by rw [hP, hm])
  intro p hp q hq hpq he
  simp only [P, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact (hpq rfl).elim | exact hab | exact hab.symm | exact hcd | exact hcd.symm |
      simp [g, hac.symm, had.symm, hbc.symm, hbd.symm] at he

end C00TwoOnlyBundle_EightColoring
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
open C00TwoOnlyBundle_EightColoring (Large)

namespace C00TwoOnlyBundle_DoubleIntoSingletons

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

end C00TwoOnlyBundle_DoubleIntoSingletons
end

section
/- In a seven-color painting, a two-block color has a block that
meets every singleton block. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_DoubleIntoSingletons (singleton_unique)

namespace C00TwoOnlyBundle_TwoOnlyAnchors

private theorem cannot_merge_into_double (D : Circumstances) (g : I) (a b s : Large D)
    (hab : a ≠ b) (hg : cblk (Circumstances.c D) g = {a,b})
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hsa : Disjoint s.1 a.1) (hsb : Disjoint s.1 b.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = s then g else c u
  have hsize : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hsg : c s ≠ g := by
    intro h
    change csz c (c s) = 1 at hs
    rw [h,hsize] at hs
    contradiction
  have noMeet {u : Large D} (hu : c u = g) : ¬ (s.1 ∩ u.1).Nonempty := by
    have hmem : u ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _,hu⟩
    rw [hg,mem_insert,mem_singleton] at hmem
    rintro ⟨v,hv⟩
    obtain ⟨hvS,hvU⟩ := mem_inter.mp hv
    rcases hmem with rfl | rfl
    · exact disjoint_left.mp hsa hvS hvU
    · exact disjoint_left.mp hsb hvS hvU
  have hp : Proper p := by
    intro u v huv hmeet he
    by_cases hu : u = s
    · subst u
      have hcol : c v = g := by simpa [p,huv.symm] using he.symm
      exact noMeet hcol hmeet
    by_cases hv : v = s
    · subst v
      have hcol : c u = g := by simpa [p,hu] using he
      exact noMeet hcol (by simpa only [inter_comm] using hmeet)
    exact Circumstances.proper D u v huv hmeet (by simpa [p,hu,hv] using he)
  have avoid (u : Large D) : p u ≠ c s := by
    by_cases hu : u = s
    · simpa [p,hu] using hsg.symm
    · simpa [p,hu] using (fun h => hu (singleton_unique D s hs u h) : c u ≠ c s)
  have hpos := csz_pos_of_no6 hp (Circumstances.noSix D) (c s)
  have hnone : cblk p (c s) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun u hu => avoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p (c s)).card at hpos
  rw [hnone,card_empty] at hpos
  omega

theorem anchor (D : Circumstances) (g : I) (a b : Large D) (hab : a ≠ b)
    (hg : cblk (Circumstances.c D) g = {a,b}) :
    ∃ t ∈ ({a,b} : Finset (Large D)), ∀ s : Large D,
      csz (Circumstances.c D) (Circumstances.c D s) = 1 → (t.1 ∩ s.1).Nonempty := by
  let singleton (s : Large D) := csz (Circumstances.c D) (Circumstances.c D s) = 1
  by_cases ha : ∀ s, singleton s → (a.1 ∩ s.1).Nonempty
  · exact ⟨a,by simp,ha⟩
  by_cases hb : ∀ s, singleton s → (b.1 ∩ s.1).Nonempty
  · exact ⟨b,by simp,hb⟩
  push Not at ha hb
  obtain ⟨s,hs,has⟩ := ha
  obtain ⟨t,ht,hbt⟩ := hb
  have hsa : Disjoint a.1 s.1 := disjoint_iff_inter_eq_empty.mpr has
  have htb : Disjoint b.1 t.1 := disjoint_iff_inter_eq_empty.mpr hbt
  by_cases hst : s = t
  · subst t
    exact (cannot_merge_into_double D g a b s hab hg hs hsa.symm htb.symm).elim
  · exact (C00TwoOnlyBundle_DoubleIntoSingletons.contradiction D g a b s t hab hst hg hs ht hsa htb).elim

end C00TwoOnlyBundle_TwoOnlyAnchors
end

section
/- Count the singleton and double colors of a normalized C00 layout. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)

namespace C00TwoOnlyBundle_TwoOnlyPalette

private def singles (D : Circumstances) : Finset I :=
  univ.filter fun i => csz (Circumstances.c D) i = 1

private def doubles (D : Circumstances) : Finset I :=
  univ.filter fun i => csz (Circumstances.c D) i = 2

set_option maxHeartbeats 750000 in
theorem count (D : Circumstances) (hc : colorSize D = 2)
    (hmax : ∀ i, csz (Circumstances.c D) i ≤ 2) :
    let m := (Triples (Circumstances.M D)).card
    (singles D).card + m = 14 ∧
      ((doubles D).erase (SubA2Frame.i3 (Circumstances.labels D))).card + 8 = m := by
  let c := Circumstances.c D
  let g := SubA2Frame.i3 (Circumstances.labels D)
  let m := (Triples (Circumstances.M D)).card
  let S := singles D
  let P := doubles D
  have hg : g ∈ P := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hdisj : Disjoint S P := disjoint_left.mpr fun i hs hp => by
    have h1 := (mem_filter.mp hs).2
    have h2 := (mem_filter.mp hp).2
    omega
  have hunion : S ∪ P = univ := by
    ext i
    have hmin := Circumstances.nonemptyColors D i
    have hmax := hmax i
    simp only [S,P,singles,doubles,mem_union,mem_filter,mem_univ,true_and,iff_true]
    omega
  have hcard : S.card + P.card = 7 := by
    rw [← card_union_of_disjoint hdisj,hunion,card_univ,Fintype.card_fin]
  have hsum : ∑ i : I, csz c i = m := by
    simpa only [csz,cblk,card_attach,m] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := c) (fun _ _ => mem_univ _)).symm
  have hs : (∑ i ∈ S, csz c i) = ∑ _i ∈ S, 1 := sum_congr rfl fun _ hi => (mem_filter.mp hi).2
  have hp : (∑ i ∈ P, csz c i) = ∑ _i ∈ P, 2 := sum_congr rfl fun _ hi => (mem_filter.mp hi).2
  rw [← hunion,sum_union hdisj,hs,hp,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hsum
  have herase := card_erase_add_one hg
  change S.card + m = 14 ∧ (P.erase g).card + 8 = m
  omega

theorem distinguished_partner (D : Circumstances) (hc : colorSize D = 2) :
    ∃ b : Large D, SubA2Frame.Tx (Circumstances.labels D) ≠ b ∧
      cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) =
        {SubA2Frame.Tx (Circumstances.labels D),b} := by
  let L := Circumstances.labels D
  let T := SubA2Frame.Tx L
  let P := cblk (Circumstances.c D) (SubA2Frame.i3 L)
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show P.card = 2 from hc)
  have hm : T ∈ P := mem_filter.mpr ⟨mem_attach _ _,SubA2Frame.hTxc L⟩
  change ∃ b, T ≠ b ∧ P = {T,b}
  rw [he,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨b,hab,he⟩
  · exact ⟨a,hab.symm,he.trans (pair_comm _ _)⟩

theorem anchored_double (D : Circumstances) {i : I} (hi : i ∈ doubles D) :
    ∃ a b : Large D, a ≠ b ∧ cblk (Circumstances.c D) i = {a,b} ∧
      ∀ s : Large D, csz (Circumstances.c D) (Circumstances.c D s) = 1 →
        (a.1 ∩ s.1).Nonempty := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (mem_filter.mp hi).2
  obtain ⟨t,ht,hcover⟩ := C00TwoOnlyBundle_TwoOnlyAnchors.anchor D i a b hab he
  rcases (show t = a ∨ t = b by simpa using ht) with htA | htB
  · exact ⟨a,b,hab,he,fun s hs => htA ▸ hcover s hs⟩
  · exact ⟨b,a,hab.symm,he.trans (pair_comm _ _),fun s hs => htB ▸ hcover s hs⟩

end C00TwoOnlyBundle_TwoOnlyPalette
end

section
/- List the singleton colors, the distinguished double,
and the other doubles with an anchor first. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_TwoOnlyPalette (singles doubles)

namespace C00TwoOnlyBundle_TwoOnlyLayout

private structure Order (D : Circumstances) where
  single : List (Large D)
  partner : Large D
  double : List (Large D × Large D)

private def Order.rows {D : Circumstances} (p : Order D) : List (Large D) :=
  p.single ++ [SubA2Frame.Tx (Circumstances.labels D),p.partner] ++
    p.double.flatMap fun (a,b) => [a,b]

private def Order.valid {D : Circumstances} (p : Order D) : Prop :=
  let c := Circumstances.c D
  let i := SubA2Frame.i3 (Circumstances.labels D)
  p.single.length + (Triples (Circumstances.M D)).card = 14 ∧
  p.double.length + 8 = (Triples (Circumstances.M D)).card ∧
  (∀ a ∈ p.single, csz c (c a) = 1) ∧
  (SubA2Frame.Tx (Circumstances.labels D) ≠ p.partner ∧
    cblk c i = {SubA2Frame.Tx (Circumstances.labels D),p.partner}) ∧
  (∀ ab ∈ p.double, ab.1 ≠ ab.2 ∧ c ab.1 ≠ i ∧ cblk c (c ab.1) = {ab.1,ab.2} ∧
    ∀ s ∈ p.single, (ab.1.1 ∩ s.1).Nonempty) ∧
  ∀ a : Large D, a ∈ p.rows

theorem rows_nodup {D : Circumstances} {p : Order D} (h : p.valid) : p.rows.Nodup := by
  have hn : p.rows.toFinset = (univ : Finset (Large D)) := by
    ext v
    exact ⟨fun _ => mem_univ _,fun _ => List.mem_toFinset.mpr (h.2.2.2.2.2 v)⟩
  have hm (l : List (Large D × Large D)) :
      (l.flatMap fun ab => [ab.1,ab.2]).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have hlen : p.rows.length = (Triples (Circumstances.M D)).card := by
    have hs := h.1
    have hd := h.2.1
    simp only [Order.rows,List.length_append,List.length_cons,List.length_nil,hm]
    omega
  have hc : p.rows.toFinset.card = p.rows.length := by
    rw [hn,card_univ,Fintype.card_coe,hlen]
  rw [List.card_toFinset] at hc
  exact List.dedup_eq_self.mp ((List.dedup_sublist p.rows).eq_of_length hc)

set_option maxHeartbeats 1500000 in
theorem some_order (D : Circumstances) (hc : colorSize D = 2)
    (hlim : ∀ i, csz (Circumstances.c D) i ≤ 2) : ∃ p : Order D, p.valid := by
  let c := Circumstances.c D
  let g := SubA2Frame.i3 (Circumstances.labels D)
  let S := singles D
  let P := (doubles D).erase g
  have hSingle (i : S) : ∃ a : Large D, cblk c i.1 = {a} :=
    card_eq_one.mp (mem_filter.mp i.2).2
  choose t hT using hSingle
  have hPair (i : P) : ∃ a b : Large D, a ≠ b ∧ cblk c i.1 = {a,b} ∧
      ∀ s : Large D, csz c (c s) = 1 → (a.1 ∩ s.1).Nonempty :=
    C00TwoOnlyBundle_TwoOnlyPalette.anchored_double D (mem_erase.mp i.2).2
  choose a b hab using hPair
  obtain ⟨partner,hne,hpartner⟩ := C00TwoOnlyBundle_TwoOnlyPalette.distinguished_partner D hc
  let sList := S.attach.toList.map t
  let pList := P.attach.toList.map fun i => (a i,b i)
  let ord : Order D := ⟨sList,partner,pList⟩
  obtain ⟨hs,hp⟩ := C00TwoOnlyBundle_TwoOnlyPalette.count D hc hlim
  have hsz (v : Large D) (hv : v ∈ sList) : csz c (c v) = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have hc' : c (t i) = i.1 := (mem_filter.mp
      (show t i ∈ cblk c i.1 by rw [hT i]; simp)).2
    rw [hc']
    exact (mem_filter.mp i.2).2
  refine ⟨ord,?_,?_,hsz,⟨hne,hpartner⟩,?_,?_⟩
  · simpa only [ord,sList,List.length_map,length_toList,card_attach,S] using hs
  · simpa only [ord,pList,List.length_map,length_toList,card_attach,P,g] using hp
  · rintro ⟨a',b'⟩ hmem
    obtain ⟨i,_,he⟩ := List.mem_map.mp hmem
    have hai : a i = a' := congrArg Prod.fst he
    have hbi : b i = b' := congrArg Prod.snd he
    subst a'
    subst b'
    have haColor : c (a i) = i.1 := (mem_filter.mp
      (show a i ∈ cblk c i.1 by rw [(hab i).2.1]; simp)).2
    refine ⟨(hab i).1,?_,?_,fun v hv => (hab i).2.2 v (hsz v hv)⟩
    · change c (a i) ≠ g; rw [haColor]
      exact (mem_erase.mp i.2).1
    · change cblk c (c (a i)) = _; rw [haColor]
      exact (hab i).2.1
  · intro v
    have hv : v ∈ cblk c (c v) := mem_filter.mpr ⟨mem_attach _ _,rfl⟩
    simp only [Order.rows,ord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap]
    by_cases he : c v = g
    · rw [he,hpartner,mem_insert,mem_singleton] at hv
      exact Or.inl (Or.inr hv)
    have hlo : 1 ≤ csz c (c v) := Circumstances.nonemptyColors D (c v)
    have hup : csz c (c v) ≤ 2 := hlim (c v)
    by_cases h1 : csz c (c v) = 1
    · have hi : c v ∈ S := mem_filter.mpr ⟨mem_univ _,h1⟩
      let j : S := ⟨c v,hi⟩
      have ht : v = t j := mem_singleton.mp ((hT j) ▸ hv)
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨j,mem_toList.mpr (mem_attach _ _),ht.symm⟩))
    · have h2 : csz c (c v) = 2 := by omega
      have hi : c v ∈ P := mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
      let j : P := ⟨c v,hi⟩
      have ht : v ∈ ({a j,b j} : Finset (Large D)) := (hab j).2.1 ▸ hv
      exact Or.inr ⟨(a j,b j),List.mem_map.mpr ⟨j,mem_toList.mpr (mem_attach _ _),rfl⟩,
        by simpa using ht⟩

end C00TwoOnlyBundle_TwoOnlyLayout
end

section
/- Enumerate the shared vertices of seven pairwise intersecting rows.
Each column contributes the pairs of rows that meet at that vertex. -/

open Finset

namespace C00TwoOnlyBundle_CliqueColumns

private abbrev Row := Fin 7
private abbrev Column := Finset Row
private abbrev Edge := Row × Row

private def edges (c : Column) : Finset Edge :=
  (c ×ˢ c).filter fun p => p.1 < p.2

private def allEdges : Finset Edge := edges univ

private def countRow (i : Row) (chosen : List Column) : Nat :=
  (chosen.filter fun c => i ∈ c).length

private def rowList : List Row := List.finRange 7

private def edgeList : List Edge :=
  rowList.flatMap fun i => (rowList.filter fun j => i < j).map (fun j => (i, j))

private def candidates (d : Nat) (e : Edge) : List Column :=
  (rowList.sublists.map List.toFinset).filter fun c => c.card ≤ d ∧ e ∈ edges c

private def withinRowBounds (chosen : List Column) : Bool :=
  (List.finRange 7).all fun i => decide (countRow i chosen ≤ 4)

private def layouts (d : Nat) : Nat → List Column → List Edge → List (List Column)
  | _, chosen, [] => [chosen]
  | 0, _, _ :: _ => []
  | n + 1, chosen, e :: rest =>
    (candidates d e).flatMap fun c =>
      if edges c ⊆ (e :: rest).toFinset ∧ withinRowBounds (c :: chosen) = true then
        layouts d n (c :: chosen) ((e :: rest).filter fun a => a ∉ edges c)
      else []

private def missingPrivatePoints (chosen : List Column) : Nat :=
  ((List.finRange 7).map fun i => 3 - countRow i chosen).sum

private def root (d : Nat) : Column := univ.filter fun i => i.val < d

private def sharedQuadCount (chosen : List Column) : Nat :=
  ((univ : Finset Row).filter fun i => countRow i chosen = 4).card

private def sharedLayouts (d : Nat) : List (List Column) :=
  let first := root d
  (layouts d 10 [first] (edgeList.filter fun e => e ∉ edges first)).filter fun cols =>
    cols.length + missingPrivatePoints cols ≤ 11 ∧ sharedQuadCount cols ≤ 4

private theorem row_count_le_of_subset {p q : List Column}
    (hp : p.Nodup) (hs : ∀ c ∈ p, c ∈ q) (i : Row) :
    countRow i p ≤ countRow i q := by
  have hN := hp.filter (fun c => decide (i ∈ c))
  apply List.Nodup.length_le_of_subset hN
  intro c hc
  obtain ⟨hm, hi⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨hs c hm, hi⟩

private def witnesses (rows : List Column) (e : Edge) : List Column :=
  rows.filter fun c => e ∈ edges c

private def realizes (rows : List Column) (rem : Finset Edge) : Prop :=
  (∀ e ∈ rem, ∃ c, witnesses rows e = [c]) ∧
    ∀ c ∈ rows, (edges c).Nonempty ∧ edges c ⊆ rem

private theorem candidates_complete {c : Column} {e : Edge} {d : Nat}
    (hc : c.card ≤ d) (he : e ∈ edges c) : c ∈ candidates d e := by
  let l := rowList.filter fun i => i ∈ c
  have hm : l ∈ rowList.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl : l.toFinset = c := by
    ext i
    simp [l, rowList]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hm, hl⟩, by simp [hc, he]⟩

private theorem witnesses_erase (rows : List Column) (c : Column) (e : Edge)
    (h : e ∉ edges c) : witnesses (rows.erase c) e = witnesses rows e := by
  unfold witnesses
  rw [← List.erase_filter]
  exact List.erase_of_not_mem fun hc => h (of_decide_eq_true (List.mem_filter.mp hc).2)

-- The realized edge partition selects the next column uniquely.
private theorem peel {rows : List Column} {rem : Finset Edge} {e : Edge}
    (hN : rows.Nodup) (hr : realizes rows rem) (he : e ∈ rem) :
    ∃ c ∈ rows, e ∈ edges c ∧ edges c ⊆ rem ∧ realizes (rows.erase c) (rem \ edges c) := by
  obtain ⟨c, hc⟩ := hr.1 _ he
  have hce : c ∈ witnesses rows e := by rw [hc]; simp
  obtain ⟨hcr, hce⟩ := List.mem_filter.mp hce
  have hes := (hr.2 c hcr).2
  refine ⟨c, hcr, of_decide_eq_true hce, hes, ?_⟩
  constructor
  · intro f hf
    obtain ⟨hf, hf'⟩ := mem_sdiff.mp hf
    obtain ⟨b, hb⟩ := hr.1 _ hf
    exact ⟨b, (witnesses_erase rows c f hf').trans hb⟩
  · intro b hb
    have hb' : b ∈ rows := List.mem_of_mem_erase hb
    obtain ⟨hpos, hsub⟩ := hr.2 b hb'
    refine ⟨hpos, fun f hf => mem_sdiff.mpr ⟨hsub hf, ?_⟩⟩
    intro hfc
    obtain ⟨k, hk⟩ := hr.1 f (hsub hf)
    have hbmem : b ∈ witnesses rows f := List.mem_filter.mpr ⟨hb', by simp [hf]⟩
    have hcmem : c ∈ witnesses rows f := List.mem_filter.mpr ⟨hcr, by simp [hfc]⟩
    rw [hk, List.mem_singleton] at hbmem hcmem
    exact hN.not_mem_erase ((hbmem.trans hcmem.symm) ▸ hb)

private theorem row_count_perm {a b : List Column} (h : a.Perm b) (i : Row) :
    countRow i a = countRow i b :=
  (h.filter _).length_eq

private theorem remainder_empty {todo : List Column} (h : realizes todo ∅) : todo = [] := by
  cases todo with
  | nil => rfl
  | cons a tail =>
    obtain ⟨⟨e, he⟩, hs⟩ := h.2 a (by simp)
    exact (notMem_empty e (hs he)).elim

set_option maxHeartbeats 900000 in
private theorem complete {d n : Nat} {chosen todo : List Column} {rem : List Edge}
    (hN : todo.Nodup) (hlen : todo.length ≤ n) (hr : realizes todo rem.toFinset)
    (hsize : ∀ c ∈ todo, c.card ≤ d)
    (hb : ∀ i, countRow i (todo ++ chosen) ≤ 4) :
    ∃ result ∈ layouts d n chosen rem, result.Perm (todo ++ chosen) := by
  induction n generalizing chosen todo rem with
  | zero =>
    have hnil : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    cases rem with
    | nil => exact ⟨chosen, by simp [layouts], by simp⟩
    | cons e tail =>
      obtain ⟨c, hc⟩ := hr.1 e (by simp)
      simp [witnesses] at hc
  | succ n ih =>
    cases rem with
    | nil =>
      have hnil := remainder_empty (by simpa using hr)
      subst todo
      exact ⟨chosen, by simp [layouts], by simp⟩
    | cons e tail =>
      obtain ⟨c, hct, hce, hsub, hrs⟩ := peel hN hr (show e ∈ (e :: tail).toFinset by simp)
      let newer := (e :: tail).filter fun a => a ∉ edges c
      have hrem : newer.toFinset = (e :: tail).toFinset \ edges c := by
        ext a
        simp only [newer, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_sdiff]
      have hperm : (todo.erase c ++ c :: chosen).Perm (todo ++ chosen) :=
        List.perm_middle.trans ((List.perm_cons_erase hct).symm.append_right chosen)
      have hbound (i : Row) : countRow i (todo.erase c ++ c :: chosen) ≤ 4 :=
        (row_count_perm hperm i).symm ▸ hb i
      have hN' := (List.erase_sublist (a := c) (l := todo)).nodup hN
      have hlen' : (todo.erase c).length ≤ n := by rw [List.length_erase_of_mem hct]; omega
      obtain ⟨result, hm, hresult⟩ := ih hN' hlen' (hrem.symm ▸ hrs)
        (fun a ha => hsize a (List.mem_of_mem_erase ha)) hbound
      have hprefix : withinRowBounds (c :: chosen) = true := by
        apply List.all_eq_true.mpr
        intro i _
        apply decide_eq_true
        have hle : countRow i (c :: chosen) ≤ countRow i (todo.erase c ++ c :: chosen) := by
          unfold countRow
          rw [List.filter_append, List.length_append]
          omega
        exact hle.trans (hbound i)
      refine ⟨result, ?_, hresult.trans hperm⟩
      rw [layouts]
      apply List.mem_flatMap.mpr
      have hon : edges c ⊆ (e :: tail).toFinset ∧ withinRowBounds (c :: chosen) = true :=
        ⟨hsub, hprefix⟩
      exact ⟨c, candidates_complete (hsize c hct) hce, by simpa only [if_pos hon] using hm⟩

private theorem initial_edges (d : Nat) :
    (edgeList.filter fun e => e ∉ edges (root d)).toFinset = allEdges \ edges (root d) := by
  ext a
  obtain ⟨i, j⟩ := a
  simp [edgeList, rowList, allEdges, edges, and_comm]
  intro hij
  have hn := not_le_of_gt hij
  tauto

theorem sharedLayouts_complete {d : Nat} {todo : List Column}
    (hN : todo.Nodup) (hlen : todo.length ≤ 10)
    (hr : realizes todo (allEdges \ edges (root d)))
    (hsize : ∀ c ∈ todo, c.card ≤ d)
    (hb : ∀ i, countRow i (todo ++ [root d]) ≤ 4)
    (hpoints : (todo ++ [root d]).length + missingPrivatePoints (todo ++ [root d]) ≤ 11)
    (hquads : sharedQuadCount (todo ++ [root d]) ≤ 4) :
    ∃ result ∈ sharedLayouts d, result.Perm (todo ++ [root d]) := by
  obtain ⟨result, hm, hperm⟩ := complete hN hlen ((initial_edges d).symm ▸ hr) hsize hb
  refine ⟨result, List.mem_filter.mpr ⟨hm, ?_⟩, hperm⟩
  have hmissing : missingPrivatePoints result = missingPrivatePoints (todo ++ [root d]) := by
    unfold missingPrivatePoints
    simp only [row_count_perm hperm]
  have hq : sharedQuadCount result = sharedQuadCount (todo ++ [root d]) := by
    unfold sharedQuadCount
    simp only [row_count_perm hperm]
  exact decide_eq_true (by rw [hperm.length_eq, hmissing, hq]; exact ⟨hpoints, hquads⟩)

end C00TwoOnlyBundle_CliqueColumns
end

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00TwoOnlyBundle_NormalizedCertificate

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

private def triples : List Block := [
  ⟨7, 0x4006⟩,
  ⟨11, 0x800a⟩,
  ⟨19, 0x10012⟩,
  ⟨35, 0x20022⟩,
  ⟨67, 0x40042⟩,
  ⟨131, 0x80082⟩,
  ⟨259, 0x100102⟩,
  ⟨515, 0x200202⟩,
  ⟨1027, 0x400402⟩,
  ⟨13, 0x800000c⟩,
  ⟨21, 0x10000014⟩,
  ⟨37, 0x20000024⟩,
  ⟨69, 0x40000044⟩,
  ⟨133, 0x80000084⟩,
  ⟨261, 0x100000104⟩,
  ⟨517, 0x200000204⟩,
  ⟨1029, 0x400000404⟩,
  ⟨25, 0x10000000018⟩,
  ⟨41, 0x20000000028⟩,
  ⟨73, 0x40000000048⟩,
  ⟨137, 0x80000000088⟩,
  ⟨265, 0x100000000108⟩,
  ⟨521, 0x200000000208⟩,
  ⟨1033, 0x400000000408⟩,
  ⟨49, 0x20000000000030⟩,
  ⟨81, 0x40000000000050⟩,
  ⟨145, 0x80000000000090⟩,
  ⟨273, 0x100000000000110⟩,
  ⟨529, 0x200000000000210⟩,
  ⟨1041, 0x400000000000410⟩,
  ⟨97, 0x40000000000000060⟩,
  ⟨161, 0x800000000000000a0⟩,
  ⟨289, 0x100000000000000120⟩,
  ⟨545, 0x200000000000000220⟩,
  ⟨1057, 0x400000000000000420⟩,
  ⟨193, 0x800000000000000000c0⟩,
  ⟨321, 0x100000000000000000140⟩,
  ⟨577, 0x200000000000000000240⟩,
  ⟨1089, 0x400000000000000000440⟩,
  ⟨385, 0x100000000000000000000180⟩,
  ⟨641, 0x200000000000000000000280⟩,
  ⟨1153, 0x400000000000000000000480⟩,
  ⟨769, 0x200000000000000000000000300⟩,
  ⟨1281, 0x400000000000000000000000500⟩,
  ⟨1537, 0x400000000000000000000000000600⟩,
  ⟨14, 0x800c000⟩,
  ⟨22, 0x10014000⟩,
  ⟨38, 0x20024000⟩,
  ⟨70, 0x40044000⟩,
  ⟨134, 0x80084000⟩,
  ⟨262, 0x100104000⟩,
  ⟨518, 0x200204000⟩,
  ⟨1030, 0x400404000⟩,
  ⟨26, 0x10000018000⟩,
  ⟨42, 0x20000028000⟩,
  ⟨74, 0x40000048000⟩,
  ⟨138, 0x80000088000⟩,
  ⟨266, 0x100000108000⟩,
  ⟨522, 0x200000208000⟩,
  ⟨1034, 0x400000408000⟩,
  ⟨50, 0x20000000030000⟩,
  ⟨82, 0x40000000050000⟩,
  ⟨146, 0x80000000090000⟩,
  ⟨274, 0x100000000110000⟩,
  ⟨530, 0x200000000210000⟩,
  ⟨1042, 0x400000000410000⟩,
  ⟨98, 0x40000000000060000⟩,
  ⟨162, 0x800000000000a0000⟩,
  ⟨290, 0x100000000000120000⟩,
  ⟨546, 0x200000000000220000⟩,
  ⟨1058, 0x400000000000420000⟩,
  ⟨194, 0x800000000000000c0000⟩,
  ⟨322, 0x100000000000000140000⟩,
  ⟨578, 0x200000000000000240000⟩,
  ⟨1090, 0x400000000000000440000⟩,
  ⟨386, 0x100000000000000000180000⟩,
  ⟨642, 0x200000000000000000280000⟩,
  ⟨1154, 0x400000000000000000480000⟩,
  ⟨770, 0x200000000000000000000300000⟩,
  ⟨1282, 0x400000000000000000000500000⟩,
  ⟨1538, 0x400000000000000000000000600000⟩,
  ⟨28, 0x10018000000⟩,
  ⟨44, 0x20028000000⟩,
  ⟨76, 0x40048000000⟩,
  ⟨140, 0x80088000000⟩,
  ⟨268, 0x100108000000⟩,
  ⟨524, 0x200208000000⟩,
  ⟨1036, 0x400408000000⟩,
  ⟨52, 0x20000030000000⟩,
  ⟨84, 0x40000050000000⟩,
  ⟨148, 0x80000090000000⟩,
  ⟨276, 0x100000110000000⟩,
  ⟨532, 0x200000210000000⟩,
  ⟨1044, 0x400000410000000⟩,
  ⟨100, 0x40000000060000000⟩,
  ⟨164, 0x800000000a0000000⟩,
  ⟨292, 0x100000000120000000⟩,
  ⟨548, 0x200000000220000000⟩,
  ⟨1060, 0x400000000420000000⟩,
  ⟨196, 0x800000000000c0000000⟩,
  ⟨324, 0x100000000000140000000⟩,
  ⟨580, 0x200000000000240000000⟩,
  ⟨1092, 0x400000000000440000000⟩,
  ⟨388, 0x100000000000000180000000⟩,
  ⟨644, 0x200000000000000280000000⟩,
  ⟨1156, 0x400000000000000480000000⟩,
  ⟨772, 0x200000000000000000300000000⟩,
  ⟨1284, 0x400000000000000000500000000⟩,
  ⟨1540, 0x400000000000000000000600000000⟩,
  ⟨56, 0x20030000000000⟩,
  ⟨88, 0x40050000000000⟩,
  ⟨152, 0x80090000000000⟩,
  ⟨280, 0x100110000000000⟩,
  ⟨536, 0x200210000000000⟩,
  ⟨1048, 0x400410000000000⟩,
  ⟨104, 0x40000060000000000⟩,
  ⟨168, 0x800000a0000000000⟩,
  ⟨296, 0x100000120000000000⟩,
  ⟨552, 0x200000220000000000⟩,
  ⟨1064, 0x400000420000000000⟩,
  ⟨200, 0x800000000c0000000000⟩,
  ⟨328, 0x100000000140000000000⟩,
  ⟨584, 0x200000000240000000000⟩,
  ⟨1096, 0x400000000440000000000⟩,
  ⟨392, 0x100000000000180000000000⟩,
  ⟨648, 0x200000000000280000000000⟩,
  ⟨1160, 0x400000000000480000000000⟩,
  ⟨776, 0x200000000000000300000000000⟩,
  ⟨1288, 0x400000000000000500000000000⟩,
  ⟨1544, 0x400000000000000000600000000000⟩,
  ⟨112, 0x40060000000000000⟩,
  ⟨176, 0x800a0000000000000⟩,
  ⟨304, 0x100120000000000000⟩,
  ⟨560, 0x200220000000000000⟩,
  ⟨1072, 0x400420000000000000⟩,
  ⟨208, 0x800000c0000000000000⟩,
  ⟨336, 0x100000140000000000000⟩,
  ⟨592, 0x200000240000000000000⟩,
  ⟨1104, 0x400000440000000000000⟩,
  ⟨400, 0x100000000180000000000000⟩,
  ⟨656, 0x200000000280000000000000⟩,
  ⟨1168, 0x400000000480000000000000⟩,
  ⟨784, 0x200000000000300000000000000⟩,
  ⟨1296, 0x400000000000500000000000000⟩,
  ⟨1552, 0x400000000000000600000000000000⟩,
  ⟨224, 0x800c0000000000000000⟩,
  ⟨352, 0x100140000000000000000⟩,
  ⟨608, 0x200240000000000000000⟩,
  ⟨1120, 0x400440000000000000000⟩,
  ⟨416, 0x100000180000000000000000⟩,
  ⟨672, 0x200000280000000000000000⟩,
  ⟨1184, 0x400000480000000000000000⟩,
  ⟨800, 0x200000000300000000000000000⟩,
  ⟨1312, 0x400000000500000000000000000⟩,
  ⟨1568, 0x400000000000600000000000000000⟩,
  ⟨448, 0x100180000000000000000000⟩,
  ⟨704, 0x200280000000000000000000⟩,
  ⟨1216, 0x400480000000000000000000⟩,
  ⟨832, 0x200000300000000000000000000⟩,
  ⟨1344, 0x400000500000000000000000000⟩,
  ⟨1600, 0x400000000600000000000000000000⟩,
  ⟨896, 0x200300000000000000000000000⟩,
  ⟨1408, 0x400500000000000000000000000⟩,
  ⟨1664, 0x400000600000000000000000000000⟩,
  ⟨1792, 0x400600000000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := by
  decide +kernel
private def quads : List Block := [
  ⟨15, 0x800c00e⟩,
  ⟨23, 0x10014016⟩,
  ⟨39, 0x20024026⟩,
  ⟨71, 0x40044046⟩,
  ⟨135, 0x80084086⟩,
  ⟨263, 0x100104106⟩,
  ⟨519, 0x200204206⟩,
  ⟨1031, 0x400404406⟩,
  ⟨27, 0x1000001801a⟩,
  ⟨43, 0x2000002802a⟩,
  ⟨75, 0x4000004804a⟩,
  ⟨139, 0x8000008808a⟩,
  ⟨267, 0x10000010810a⟩,
  ⟨523, 0x20000020820a⟩,
  ⟨1035, 0x40000040840a⟩,
  ⟨51, 0x20000000030032⟩,
  ⟨83, 0x40000000050052⟩,
  ⟨147, 0x80000000090092⟩,
  ⟨275, 0x100000000110112⟩,
  ⟨531, 0x200000000210212⟩,
  ⟨1043, 0x400000000410412⟩,
  ⟨99, 0x40000000000060062⟩,
  ⟨163, 0x800000000000a00a2⟩,
  ⟨291, 0x100000000000120122⟩,
  ⟨547, 0x200000000000220222⟩,
  ⟨1059, 0x400000000000420422⟩,
  ⟨195, 0x800000000000000c00c2⟩,
  ⟨323, 0x100000000000000140142⟩,
  ⟨579, 0x200000000000000240242⟩,
  ⟨1091, 0x400000000000000440442⟩,
  ⟨387, 0x100000000000000000180182⟩,
  ⟨643, 0x200000000000000000280282⟩,
  ⟨1155, 0x400000000000000000480482⟩,
  ⟨771, 0x200000000000000000000300302⟩,
  ⟨1283, 0x400000000000000000000500502⟩,
  ⟨1539, 0x400000000000000000000000600602⟩,
  ⟨29, 0x1001800001c⟩,
  ⟨45, 0x2002800002c⟩,
  ⟨77, 0x4004800004c⟩,
  ⟨141, 0x8008800008c⟩,
  ⟨269, 0x10010800010c⟩,
  ⟨525, 0x20020800020c⟩,
  ⟨1037, 0x40040800040c⟩,
  ⟨53, 0x20000030000034⟩,
  ⟨85, 0x40000050000054⟩,
  ⟨149, 0x80000090000094⟩,
  ⟨277, 0x100000110000114⟩,
  ⟨533, 0x200000210000214⟩,
  ⟨1045, 0x400000410000414⟩,
  ⟨101, 0x40000000060000064⟩,
  ⟨165, 0x800000000a00000a4⟩,
  ⟨293, 0x100000000120000124⟩,
  ⟨549, 0x200000000220000224⟩,
  ⟨1061, 0x400000000420000424⟩,
  ⟨197, 0x800000000000c00000c4⟩,
  ⟨325, 0x100000000000140000144⟩,
  ⟨581, 0x200000000000240000244⟩,
  ⟨1093, 0x400000000000440000444⟩,
  ⟨389, 0x100000000000000180000184⟩,
  ⟨645, 0x200000000000000280000284⟩,
  ⟨1157, 0x400000000000000480000484⟩,
  ⟨773, 0x200000000000000000300000304⟩,
  ⟨1285, 0x400000000000000000500000504⟩,
  ⟨1541, 0x400000000000000000000600000604⟩,
  ⟨57, 0x20030000000038⟩,
  ⟨89, 0x40050000000058⟩,
  ⟨153, 0x80090000000098⟩,
  ⟨281, 0x100110000000118⟩,
  ⟨537, 0x200210000000218⟩,
  ⟨1049, 0x400410000000418⟩,
  ⟨105, 0x40000060000000068⟩,
  ⟨169, 0x800000a00000000a8⟩,
  ⟨297, 0x100000120000000128⟩,
  ⟨553, 0x200000220000000228⟩,
  ⟨1065, 0x400000420000000428⟩,
  ⟨201, 0x800000000c00000000c8⟩,
  ⟨329, 0x100000000140000000148⟩,
  ⟨585, 0x200000000240000000248⟩,
  ⟨1097, 0x400000000440000000448⟩,
  ⟨393, 0x100000000000180000000188⟩,
  ⟨649, 0x200000000000280000000288⟩,
  ⟨1161, 0x400000000000480000000488⟩,
  ⟨777, 0x200000000000000300000000308⟩,
  ⟨1289, 0x400000000000000500000000508⟩,
  ⟨1545, 0x400000000000000000600000000608⟩,
  ⟨113, 0x40060000000000070⟩,
  ⟨177, 0x800a00000000000b0⟩,
  ⟨305, 0x100120000000000130⟩,
  ⟨561, 0x200220000000000230⟩,
  ⟨1073, 0x400420000000000430⟩,
  ⟨209, 0x800000c00000000000d0⟩,
  ⟨337, 0x100000140000000000150⟩,
  ⟨593, 0x200000240000000000250⟩,
  ⟨1105, 0x400000440000000000450⟩,
  ⟨401, 0x100000000180000000000190⟩,
  ⟨657, 0x200000000280000000000290⟩,
  ⟨1169, 0x400000000480000000000490⟩,
  ⟨785, 0x200000000000300000000000310⟩,
  ⟨1297, 0x400000000000500000000000510⟩,
  ⟨1553, 0x400000000000000600000000000610⟩,
  ⟨225, 0x800c00000000000000e0⟩,
  ⟨353, 0x100140000000000000160⟩,
  ⟨609, 0x200240000000000000260⟩,
  ⟨1121, 0x400440000000000000460⟩,
  ⟨417, 0x1000001800000000000001a0⟩,
  ⟨673, 0x2000002800000000000002a0⟩,
  ⟨1185, 0x4000004800000000000004a0⟩,
  ⟨801, 0x200000000300000000000000320⟩,
  ⟨1313, 0x400000000500000000000000520⟩,
  ⟨1569, 0x400000000000600000000000000620⟩,
  ⟨449, 0x1001800000000000000001c0⟩,
  ⟨705, 0x2002800000000000000002c0⟩,
  ⟨1217, 0x4004800000000000000004c0⟩,
  ⟨833, 0x200000300000000000000000340⟩,
  ⟨1345, 0x400000500000000000000000540⟩,
  ⟨1601, 0x400000000600000000000000000640⟩,
  ⟨897, 0x200300000000000000000000380⟩,
  ⟨1409, 0x400500000000000000000000580⟩,
  ⟨1665, 0x400000600000000000000000000680⟩,
  ⟨1793, 0x400600000000000000000000000700⟩,
  ⟨30, 0x1001801c000⟩,
  ⟨46, 0x2002802c000⟩,
  ⟨78, 0x4004804c000⟩,
  ⟨142, 0x8008808c000⟩,
  ⟨270, 0x10010810c000⟩,
  ⟨526, 0x20020820c000⟩,
  ⟨1038, 0x40040840c000⟩,
  ⟨54, 0x20000030034000⟩,
  ⟨86, 0x40000050054000⟩,
  ⟨150, 0x80000090094000⟩,
  ⟨278, 0x100000110114000⟩,
  ⟨534, 0x200000210214000⟩,
  ⟨1046, 0x400000410414000⟩,
  ⟨102, 0x40000000060064000⟩,
  ⟨166, 0x800000000a00a4000⟩,
  ⟨294, 0x100000000120124000⟩,
  ⟨550, 0x200000000220224000⟩,
  ⟨1062, 0x400000000420424000⟩,
  ⟨198, 0x800000000000c00c4000⟩,
  ⟨326, 0x100000000000140144000⟩,
  ⟨582, 0x200000000000240244000⟩,
  ⟨1094, 0x400000000000440444000⟩,
  ⟨390, 0x100000000000000180184000⟩,
  ⟨646, 0x200000000000000280284000⟩,
  ⟨1158, 0x400000000000000480484000⟩,
  ⟨774, 0x200000000000000000300304000⟩,
  ⟨1286, 0x400000000000000000500504000⟩,
  ⟨1542, 0x400000000000000000000600604000⟩,
  ⟨58, 0x20030000038000⟩,
  ⟨90, 0x40050000058000⟩,
  ⟨154, 0x80090000098000⟩,
  ⟨282, 0x100110000118000⟩,
  ⟨538, 0x200210000218000⟩,
  ⟨1050, 0x400410000418000⟩,
  ⟨106, 0x40000060000068000⟩,
  ⟨170, 0x800000a00000a8000⟩,
  ⟨298, 0x100000120000128000⟩,
  ⟨554, 0x200000220000228000⟩,
  ⟨1066, 0x400000420000428000⟩,
  ⟨202, 0x800000000c00000c8000⟩,
  ⟨330, 0x100000000140000148000⟩,
  ⟨586, 0x200000000240000248000⟩,
  ⟨1098, 0x400000000440000448000⟩,
  ⟨394, 0x100000000000180000188000⟩,
  ⟨650, 0x200000000000280000288000⟩,
  ⟨1162, 0x400000000000480000488000⟩,
  ⟨778, 0x200000000000000300000308000⟩,
  ⟨1290, 0x400000000000000500000508000⟩,
  ⟨1546, 0x400000000000000000600000608000⟩,
  ⟨114, 0x40060000000070000⟩,
  ⟨178, 0x800a00000000b0000⟩,
  ⟨306, 0x100120000000130000⟩,
  ⟨562, 0x200220000000230000⟩,
  ⟨1074, 0x400420000000430000⟩,
  ⟨210, 0x800000c00000000d0000⟩,
  ⟨338, 0x100000140000000150000⟩,
  ⟨594, 0x200000240000000250000⟩,
  ⟨1106, 0x400000440000000450000⟩,
  ⟨402, 0x100000000180000000190000⟩,
  ⟨658, 0x200000000280000000290000⟩,
  ⟨1170, 0x400000000480000000490000⟩,
  ⟨786, 0x200000000000300000000310000⟩,
  ⟨1298, 0x400000000000500000000510000⟩,
  ⟨1554, 0x400000000000000600000000610000⟩,
  ⟨226, 0x800c00000000000e0000⟩,
  ⟨354, 0x100140000000000160000⟩,
  ⟨610, 0x200240000000000260000⟩,
  ⟨1122, 0x400440000000000460000⟩,
  ⟨418, 0x1000001800000000001a0000⟩,
  ⟨674, 0x2000002800000000002a0000⟩,
  ⟨1186, 0x4000004800000000004a0000⟩,
  ⟨802, 0x200000000300000000000320000⟩,
  ⟨1314, 0x400000000500000000000520000⟩,
  ⟨1570, 0x400000000000600000000000620000⟩,
  ⟨450, 0x1001800000000000001c0000⟩,
  ⟨706, 0x2002800000000000002c0000⟩,
  ⟨1218, 0x4004800000000000004c0000⟩,
  ⟨834, 0x200000300000000000000340000⟩,
  ⟨1346, 0x400000500000000000000540000⟩,
  ⟨1602, 0x400000000600000000000000640000⟩,
  ⟨898, 0x200300000000000000000380000⟩,
  ⟨1410, 0x400500000000000000000580000⟩,
  ⟨1666, 0x400000600000000000000000680000⟩,
  ⟨1794, 0x400600000000000000000000700000⟩,
  ⟨60, 0x20030038000000⟩,
  ⟨92, 0x40050058000000⟩,
  ⟨156, 0x80090098000000⟩,
  ⟨284, 0x100110118000000⟩,
  ⟨540, 0x200210218000000⟩,
  ⟨1052, 0x400410418000000⟩,
  ⟨108, 0x40000060068000000⟩,
  ⟨172, 0x800000a00a8000000⟩,
  ⟨300, 0x100000120128000000⟩,
  ⟨556, 0x200000220228000000⟩,
  ⟨1068, 0x400000420428000000⟩,
  ⟨204, 0x800000000c00c8000000⟩,
  ⟨332, 0x100000000140148000000⟩,
  ⟨588, 0x200000000240248000000⟩,
  ⟨1100, 0x400000000440448000000⟩,
  ⟨396, 0x100000000000180188000000⟩,
  ⟨652, 0x200000000000280288000000⟩,
  ⟨1164, 0x400000000000480488000000⟩,
  ⟨780, 0x200000000000000300308000000⟩,
  ⟨1292, 0x400000000000000500508000000⟩,
  ⟨1548, 0x400000000000000000600608000000⟩,
  ⟨116, 0x40060000070000000⟩,
  ⟨180, 0x800a00000b0000000⟩,
  ⟨308, 0x100120000130000000⟩,
  ⟨564, 0x200220000230000000⟩,
  ⟨1076, 0x400420000430000000⟩,
  ⟨212, 0x800000c00000d0000000⟩,
  ⟨340, 0x100000140000150000000⟩,
  ⟨596, 0x200000240000250000000⟩,
  ⟨1108, 0x400000440000450000000⟩,
  ⟨404, 0x100000000180000190000000⟩,
  ⟨660, 0x200000000280000290000000⟩,
  ⟨1172, 0x400000000480000490000000⟩,
  ⟨788, 0x200000000000300000310000000⟩,
  ⟨1300, 0x400000000000500000510000000⟩,
  ⟨1556, 0x400000000000000600000610000000⟩,
  ⟨228, 0x800c00000000e0000000⟩,
  ⟨356, 0x100140000000160000000⟩,
  ⟨612, 0x200240000000260000000⟩,
  ⟨1124, 0x400440000000460000000⟩,
  ⟨420, 0x1000001800000001a0000000⟩,
  ⟨676, 0x2000002800000002a0000000⟩,
  ⟨1188, 0x4000004800000004a0000000⟩,
  ⟨804, 0x200000000300000000320000000⟩,
  ⟨1316, 0x400000000500000000520000000⟩,
  ⟨1572, 0x400000000000600000000620000000⟩,
  ⟨452, 0x1001800000000001c0000000⟩,
  ⟨708, 0x2002800000000002c0000000⟩,
  ⟨1220, 0x4004800000000004c0000000⟩,
  ⟨836, 0x200000300000000000340000000⟩,
  ⟨1348, 0x400000500000000000540000000⟩,
  ⟨1604, 0x400000000600000000000640000000⟩,
  ⟨900, 0x200300000000000000380000000⟩,
  ⟨1412, 0x400500000000000000580000000⟩,
  ⟨1668, 0x400000600000000000000680000000⟩,
  ⟨1796, 0x400600000000000000000700000000⟩,
  ⟨120, 0x40060070000000000⟩,
  ⟨184, 0x800a00b0000000000⟩,
  ⟨312, 0x100120130000000000⟩,
  ⟨568, 0x200220230000000000⟩,
  ⟨1080, 0x400420430000000000⟩,
  ⟨216, 0x800000c00d0000000000⟩,
  ⟨344, 0x100000140150000000000⟩,
  ⟨600, 0x200000240250000000000⟩,
  ⟨1112, 0x400000440450000000000⟩,
  ⟨408, 0x100000000180190000000000⟩,
  ⟨664, 0x200000000280290000000000⟩,
  ⟨1176, 0x400000000480490000000000⟩,
  ⟨792, 0x200000000000300310000000000⟩,
  ⟨1304, 0x400000000000500510000000000⟩,
  ⟨1560, 0x400000000000000600610000000000⟩,
  ⟨232, 0x800c00000e0000000000⟩,
  ⟨360, 0x100140000160000000000⟩,
  ⟨616, 0x200240000260000000000⟩,
  ⟨1128, 0x400440000460000000000⟩,
  ⟨424, 0x1000001800001a0000000000⟩,
  ⟨680, 0x2000002800002a0000000000⟩,
  ⟨1192, 0x4000004800004a0000000000⟩,
  ⟨808, 0x200000000300000320000000000⟩,
  ⟨1320, 0x400000000500000520000000000⟩,
  ⟨1576, 0x400000000000600000620000000000⟩,
  ⟨456, 0x1001800000001c0000000000⟩,
  ⟨712, 0x2002800000002c0000000000⟩,
  ⟨1224, 0x4004800000004c0000000000⟩,
  ⟨840, 0x200000300000000340000000000⟩,
  ⟨1352, 0x400000500000000540000000000⟩,
  ⟨1608, 0x400000000600000000640000000000⟩,
  ⟨904, 0x200300000000000380000000000⟩,
  ⟨1416, 0x400500000000000580000000000⟩,
  ⟨1672, 0x400000600000000000680000000000⟩,
  ⟨1800, 0x400600000000000000700000000000⟩,
  ⟨240, 0x800c00e0000000000000⟩,
  ⟨368, 0x100140160000000000000⟩,
  ⟨624, 0x200240260000000000000⟩,
  ⟨1136, 0x400440460000000000000⟩,
  ⟨432, 0x1000001801a0000000000000⟩,
  ⟨688, 0x2000002802a0000000000000⟩,
  ⟨1200, 0x4000004804a0000000000000⟩,
  ⟨816, 0x200000000300320000000000000⟩,
  ⟨1328, 0x400000000500520000000000000⟩,
  ⟨1584, 0x400000000000600620000000000000⟩,
  ⟨464, 0x1001800001c0000000000000⟩,
  ⟨720, 0x2002800002c0000000000000⟩,
  ⟨1232, 0x4004800004c0000000000000⟩,
  ⟨848, 0x200000300000340000000000000⟩,
  ⟨1360, 0x400000500000540000000000000⟩,
  ⟨1616, 0x400000000600000640000000000000⟩,
  ⟨912, 0x200300000000380000000000000⟩,
  ⟨1424, 0x400500000000580000000000000⟩,
  ⟨1680, 0x400000600000000680000000000000⟩,
  ⟨1808, 0x400600000000000700000000000000⟩,
  ⟨480, 0x1001801c0000000000000000⟩,
  ⟨736, 0x2002802c0000000000000000⟩,
  ⟨1248, 0x4004804c0000000000000000⟩,
  ⟨864, 0x200000300340000000000000000⟩,
  ⟨1376, 0x400000500540000000000000000⟩,
  ⟨1632, 0x400000000600640000000000000000⟩,
  ⟨928, 0x200300000380000000000000000⟩,
  ⟨1440, 0x400500000580000000000000000⟩,
  ⟨1696, 0x400000600000680000000000000000⟩,
  ⟨1824, 0x400600000000700000000000000000⟩,
  ⟨960, 0x200300380000000000000000000⟩,
  ⟨1472, 0x400500580000000000000000000⟩,
  ⟨1728, 0x400000600680000000000000000000⟩,
  ⟨1856, 0x400600000700000000000000000000⟩,
  ⟨1920, 0x400600700000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := by
  decide +kernel

private def permutations3 {α : Type} : List α → List (List α)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

private def associate (slots : List (List Nat)) (shift : Nat) : List (List Nat) :=
  slots.zipIdx.map fun (ws, j) => ws ++ [5 + j, 8 + (j + shift) % 3]

private def Tx : List Nat := [3, 4, 11]
private def xEdges : List (List Nat) := (List.range 3 ++ List.range' 5 6).map fun v => [v, 11]

private def rawW012 : List Raw :=
  positivePartners.flatMap fun u =>
    (positivePartners.erase u).flatMap fun v =>
      shifts.flatMap fun shift =>
        (permutations3 ((positivePartners.erase v).map List.singleton)).map fun vs =>
          (associate ((positivePartners.erase u).map List.singleton) 0 ++
            associate vs shift ++ [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u], [0, v]])

private def rootPairs (u : Option Nat) : List (List Nat) :=
  match u with
  | none => []
  | some u => [[u, 3]]

private def slotsAt34 (u : Option Nat) : List (List Nat) :=
  (match u with
   | none => W012
   | some u => (W012.erase u) ++ [4]).map List.singleton

private def W34Partners : List (Option Nat) := none :: W012.map some

private def rawW34 : List Raw :=
  W34Partners.flatMap fun u =>
    W34Partners.flatMap fun v =>
      if u.isSome && u == v then []
      else shifts.flatMap fun shift =>
        (permutations3 (slotsAt34 v)).flatMap fun vs =>
          W012.map fun j =>
            (associate (slotsAt34 u) 0 ++ associate vs shift ++
              [[3, 5, 6, 7], [8, 9, 10], Tx],
             rootPairs u ++ rootPairs v ++ [[j, 4], W012.erase j])

private abbrev SlotChoice := List (List Nat) × List (List Nat)

private def ordinarySlots : List SlotChoice :=
  ((W012.map List.singleton), []) ::
    ((allPairs W).filter (· != W34)).map fun p =>
      ((W.filter (· ∉ p)).map List.singleton, [p])

private def quadSlots : List SlotChoice :=
  W34.flatMap fun r =>
    let points := W012 ++ [r]
    (allPairs points).map fun pair =>
      let groups := pair :: (points.filter (· ∉ pair)).map List.singleton
      (groups.mergeSort (fun a b => a.head! ≤ b.head!), [])

private def rawOutside (quadInO : Bool) : List Raw :=
  (if quadInO then ordinarySlots else quadSlots).flatMap fun (a, ea) =>
    ordinarySlots.flatMap fun (b, eb) =>
      shifts.flatMap fun shift =>
        (permutations3 b).flatMap fun vs =>
          W34.flatMap fun r =>
            W012.map fun u =>
              (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
                ea ++ eb ++ [[u, r], W012.erase u])

private def unionEdges (bs : List Block) : Option Nat :=
  bs.foldlM (fun acc b => if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) 0

private structure State where
  fixed : Array Nat
  forbidden : Nat
  quadInO : Bool
  deriving DecidableEq

private def mkState (quadInO : Bool) (r : Raw) : Option State :=
  let blocks := r.1.map block
  (unionEdges (blocks ++ (r.2 ++ xEdges).map block)).map fun pairs =>
    ⟨(blocks.map (·.vertices)).toArray, pairs, quadInO⟩

private def states : List State :=
  rawW012.filterMap (mkState false) ++ rawW34.filterMap (mkState false) ++
    (rawOutside false).filterMap (mkState false) ++ (rawOutside true).filterMap (mkState true)

private def disjoint (a b : Nat) : Bool := a &&& b == 0


private inductive Mode where
  | quadW012
  | quadW34
  | quadF3
  | quadO

private def Mode.raw : Mode → List Raw
  | .quadW012 => rawW012
  | .quadW34 => rawW34
  | .quadF3 => rawOutside false
  | .quadO => rawOutside true

private def Mode.quadInO : Mode → Bool
  | .quadO => true
  | _ => false

private theorem generated_state {mode : Mode} {raw : Raw} {state : State}
    (hr : raw ∈ mode.raw) (hstate : mkState mode.quadInO raw = some state) :
    state ∈ states := by
  have h := List.mem_filterMap.mpr ⟨raw, hr, hstate⟩
  cases mode <;> simp [states, Mode.raw, Mode.quadInO] at h ⊢ <;> grind

private theorem mergeEdgeMasks_exists (bs : List Block) (acc : Nat)
    (hdisj : bs.Pairwise fun a b => a.edges &&& b.edges = 0)
    (ha : ∀ b ∈ bs, acc &&& b.edges = 0) :
    ∃ k, bs.foldlM (m := Option) (fun acc b =>
      if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc = some k := by
  induction bs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a tail ih =>
    have hta := (List.pairwise_cons.mp hdisj).1
    have htail := (List.pairwise_cons.mp hdisj).2
    have hacc : ∀ b ∈ tail, (acc ||| a.edges) &&& b.edges = 0 := by
      intro b hb
      rw [Nat.and_or_distrib_right, ha b (by simp [hb]), hta b hb]
      rfl
    obtain ⟨k, hk⟩ := ih (acc ||| a.edges) htail hacc
    refine ⟨k, ?_⟩
    simpa [List.foldlM_cons, ha a (by simp)] using hk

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

private def eligible (state : State) (bs : List Block) : List Block :=
  bs.filter fun b => disjoint state.forbidden b.edges

private def ordinaryAt (bs : List Block) (v : Nat) : List Block :=
  bs.filter fun b => disjoint b.vertices (1 <<< v)

private def extraClass (bs : List Block) : List Block :=
  bs.filter fun b =>
    let w := b.vertices &&& 7
    disjoint b.vertices 24 && w != 0 && w != 7

private def colorings : List (Array Nat) := [
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 4, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 0, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 2, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 5, 2, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 5, 3, 4],
  #[0, 1, 1, 2, 2, 2, 3, 3, 2, 0, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 4, 2]
]

private def required (color : Array Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a => (List.range 13).filterMap fun b =>
    if a < b && color[a]! == color[b]! then some (a, b) else none

private def requirements : List (List (Nat × Nat)) := [
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (11, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 10)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 11)],
  [(0, 1), (0, 2), (0, 8), (1, 2), (1, 8), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 10), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 10), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 11), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 11), (8, 12)],
  [(0, 9), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (10, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 12), (7, 8), (7, 9), (8, 9), (10, 11)]
]

set_option maxRecDepth 4096 in
private theorem requirements_eq : requirements = colorings.map required := by
  decide +kernel

private def fitPairs (vs : Array Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i, j) => disjoint vs[i]! vs[j]!

private theorem colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((c)[i]! < 6))) = true := by decide +kernel

private def paint (c : Array Nat) (hc : c ∈ colorings) (i : Fin 13) : Fin 6 :=
  ⟨(c)[i.val]!, of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp colorsRange c hc) i.val
      (List.mem_range.mpr i.isLt))⟩

private theorem required_mem {c : Array Nat} {a b : Fin 13}
    (hab : a < b) (hc : (c)[a.val]! = (c)[b.val]!) :
    (a.val, b.val) ∈ required c := by
  apply List.mem_flatMap.mpr
  refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
  have hab' : (a.val : Nat) < b.val := hab
  simp [hab', hc]

theorem paint_sound {vs c : Array Nat} (hc : c ∈ colorings)
    (h : fitPairs vs (required c) = true) (a b : Fin 13) (hne : a ≠ b)
    (heq : paint c hc a = paint c hc b) : vs[a.val]! &&& vs[b.val]! = 0 := by
  have hEq : (c)[a.val]! = (c)[b.val]! := congrArg Fin.val heq
  have hn : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hn with hab | hba
  · exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hab hEq))
  · rw [Nat.and_comm]
    exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hba hEq.symm))

private def checkState (state : State) : Bool :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.all fun a =>
    os1.all fun b => !disjoint a.edges b.edges ||
      let ab := a.edges ||| b.edges
      os2.all fun c => !disjoint ab c.edges ||
        let abc := ab ||| c.edges
        extra.all fun d => !disjoint abc d.edges ||
          requirements.any (fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
            c.vertices).push d.vertices))

private theorem checkState_sound {state : State} {a b c d : Block}
    (h : checkState state = true)
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ∃ color ∈ colorings, fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
      c.vertices).push d.vertices) (required color) = true := by
  unfold checkState at h
  have ha' := List.all_eq_true.mp h a ha
  have hb' := List.all_eq_true.mp ha' b hb
  rw [hab, Bool.not_true, Bool.false_or] at hb'
  have hc' := List.all_eq_true.mp hb' c hc
  rw [habc, Bool.not_true, Bool.false_or] at hc'
  have hd' := List.all_eq_true.mp hc' d hd
  rw [habcd, Bool.not_true, Bool.false_or] at hd'
  obtain ⟨p, hp, hfit⟩ := List.any_eq_true.mp hd'
  rw [requirements_eq] at hp
  obtain ⟨color, hcolor, rfl⟩ := List.mem_map.mp hp
  exact ⟨color, hcolor, hfit⟩

private def checkWindow (start count : Nat) : Bool :=
  ((states.drop start).take count).all checkState

private def unpack (word : Nat) : State :=
  { fixed := ((List.range 9).map (fun j => (word >>> (1 + 12 * j)) &&& 4095)).toArray
    forbidden := word >>> 109
    quadInO := word % 2 == 1 }

private def packState (state : State) : Nat :=
  state.fixed.toList.zipIdx.foldl (fun t (vertices, j) => t ||| (vertices <<< (1 + 12 * j)))
    ((state.forbidden <<< 109) ||| (if state.quadInO then 1 else 0))

private def packedStates : Array Nat := #[
  0x1001801c01a01d01781301d61481ac11e9030e001c2320884450910488244,
  0x1001801c01a01d01781441921781ac11f1030e001c2308884460910488244,
  0x1001801c01a01d01781881d617812411e5030e001c23088a0450910488244,
  0x1001801c01a01d01781901461781ac11f1030e001c2308884450920488244,
  0x1001801c01a01d017819017a1441ac11e9030e001c2310884448920490244,
  0x1001801c01a01d017819017a1ac14411e5030e001c2310888444920490248,
  0x1001801c01a01d01781d41321481ac11d9030e001c2310884460920488244,
  0x1001801c01a01d01781d414a1301ac11d9030e001c2308884460920490244,
  0x1001801c01a01d01781d414a1ac13011d5030e001c2304888460920490248,
  0x1001801c01a01d01781d417a12418811cd030e001c2310884460920490248,
  0x1001801c01a01d01781d417a18812411cd030e001c2310888460920490244,
  0x1001801c01a01d01781d418a17812411d5030e001c2308890460920488244,
  0x1001801c01c01701b81281921cc17411f1030e001c25042a0848910488244,
  0x1001801c01c01701b81501ba1cc12411e5030e001c2520290848910488244,
  0x1001801c01c01701b81841ba14817411e9030e001c2504290860910488244,
  0x1001801c01c01701b819012a1cc17411f1030e001c2504290848920488244,
  0x1001801c01c01701b81901ce12817411e9030e001c2504288850920490244,
  0x1001801c01c01701b81901ce17412811e5030e001c2508284850920490248,
  0x1001801c01c01701b81b814a17418411d5030e001c25082a0844920490248,
  0x1001801c01c01701b81b814a18417411d9030e001c25042a0848920490244,
  0x1001801c01c01701b81b81521cc12411d5030e001c25102a0848920488244,
  0x1001801c01c01701b81b818614817411d9030e001c25042a0850920488244,
  0x1001801c01c01701b81b81ce12415011cd030e001c25042a0850920490248,
  0x1001801c01c01701b81b81ce15012411cd030e001c25082a0850920490244
]

private def checkPackedWindow (start count : Nat) : Bool :=
  (List.range' start count).all fun i => checkState (unpack packedStates[i]!)


private def witnessWords : Array (Nat × Nat) := #[
  (164, 0x11111111111111111111111111111122221111114222111111422211111122342234223400003001001004004001001000002020200000000002300000100023000003000000010000000030003000300000),
  (132, 0x130010111100202111310000300101002020000200002000003000100000000010000000000000030000010000000000004000000001010000303000030000300004),
  (210, 0x2002010000100101010000202021020020020010101000101010110020000244220010010100001004002010000100400201000010010001010100010000300300300000404040301030000020000030000001003000000300010000000000000000040000000000),
  (132, 0x100022111000113111000220001100002000021300003000000000000100030000000100000000303000010100003000030000400000100000300000000000040000),
  (164, 0x11111111111111111111111111111122221111114222111111422211111122342234223400003001001004004001001000002020200000000002300000100023000003000000010000000030003000300000),
  (164, 0x2001000010111011100020202020200111011100024422010010000104001000010400100001011101110004040400100000300000030030000020000030000003000000300010000000000000000000000),
  (164, 0x11111111111111111111111111111122221111112234223422341111422211111142221100001003001001004004000000102000002020000000000010003000300030000000000100023000230000030000),
  (210, 0x111111111111111111111100111111111220022211110011122003342200334220033400000220111143002221111114300222110000000100023000110000100100024000240000000000000300010100303003030030300004000000100023000230000020030000),
  (210, 0x1010100002020200200201000011020010101000200200101101010020000222440010010100001001000101010001000030030030000040404004002010000100400201000010301030000000000010000000004000000000000000000020300000010030000003),
  (200, 0x1110111011100000111000003440222000000000222000001110111000001110222034400000111000003440000011101110000011100000000000003440000000000000333000000030000000003000003000001000000000300000300000000000300),
  (200, 0x1110000011101110111034402220000011101110000022203440000011101110000000002220000000000000344000001110000000000000333000000000111000003440000011100030000000003000000030000000000000300000300000100000300),
  (210, 0x1010100002020200200201000011020010101000200200101101010020000222440010010100001001000101010001000030030030000040404004002010000100400201000010301030000000000010000000004000000000000000000020300000010030000003),
  (132, 0x100022111000113111000220001100002000021300003000000000000100030000000100000000303000010100003000030000400000100000300000000000040000),
  (164, 0x2001000010111011100020202020200111011100024422010010000104001000010400100001011101110004040400100000300000030030000020000030000003000000300010000000000000000000000),
  (210, 0x111111001111111111111111111111111220022211111143002221111114300222111100111220033422003342200334000002200000002300001000110002400024000010010000000000002300000100023000002003000000101000030003030030300303000040),
  (132, 0x130010111100202111310000300101002020000200002000003000100000000010000000000000030000010000000000004000000001010000303000030000300004),
  (210, 0x111111001111111111111111111111111220022211111143002221111114300222111100111220033422003342200334000002200000002300001000110002400024000010010000000000002300000100023000002003000000101000030003030030300303000040),
  (210, 0x2002010000100101010000202021020020020010101000101010110020000244220010010100001004002010000100400201000010010001010100010000300300300000404040301030000020000030000001003000000300010000000000000000040000000000),
  (164, 0x1110111000202020200100001020111020011100022244010010000101110111000404040400100001040010000100000010300000030030000000000010000000000000000000000020300000030000003),
  (164, 0x11111111111111111111111111111122221111112234223422341111422211111142221100001003001001004004000000102000002020000000000010003000300030000000000100023000230000030000),
  (164, 0x1110111000202020200100001020111020011100022244010010000101110111000404040400100001040010000100000010300000030030000000000010000000000000000000000020300000030000003),
  (210, 0x111111111111111111111100111111111220022211110011122003342200334220033400000220111143002221111114300222110000000100023000110000100100024000240000000000000300010100303003030030300004000000100023000230000020030000),
  (200, 0x1110000011101110111034402220000011101110000022203440000011101110000000002220000000000000344000001110000000000000333000000000111000003440000011100030000000003000000030000000000000300000300000100000300),
  (200, 0x1110111011100000111000003440222000000000222000001110111000001110222034400000111000003440000011101110000011100000000000003440000000000000333000000030000000003000003000001000000000300000300000000000300)
]

private def admissible (state : State) : List (Array Nat) :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.flatMap fun a => os1.flatMap fun b =>
    if disjoint a.edges b.edges then
      let ab := a.edges ||| b.edges
      os2.flatMap fun c =>
        if disjoint ab c.edges then
          let abc := ab ||| c.edges
          extra.filterMap fun d =>
            if disjoint abc d.edges then
              some ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices)
            else none
        else []
    else []

private def checkSuffixes : List (Array Nat) → Nat → Nat → Bool
  | [], n, _ => n == 0
  | x :: xs, n + 1, word =>
    match requirements[word &&& 15]? with
    | some req => fitPairs x req && checkSuffixes xs n (word >>> 4)
    | none => false
  | _ :: _, 0, _ => false

private def checkWord (i : Nat) : Bool :=
  let forms := admissible (unpack packedStates[i]!)
  let (count, word) := witnessWords[i]!
  checkSuffixes forms count word


private theorem admissible_mem {state : State} {a b c d : Block}
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices) ∈
      admissible state := by
  unfold admissible
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  simp only [hab, if_true]
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, ?_⟩
  simp only [habc, if_true]
  exact List.mem_filterMap.mpr ⟨d, hd, by simp [habcd]⟩

private theorem checked_suffix_color {forms : List (Array Nat)} {xs : Array Nat}
    {count word : Nat} (h : checkSuffixes forms count word = true) (hm : xs ∈ forms) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  induction forms generalizing count word with
  | nil => simp at hm
  | cons x tail ih =>
    cases count with
    | zero => simp [checkSuffixes] at h
    | succ n =>
      simp only [checkSuffixes] at h
      cases he : requirements[word &&& 15]? with
      | none => simp [he] at h
      | some q =>
        rw [he, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | ht
        · have hqm : q ∈ requirements := List.mem_iff_getElem?.mpr ⟨_, he⟩
          rw [requirements_eq] at hqm
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqm
          exact ⟨c, hc, h.1⟩
        · exact ih h.2 ht

private theorem checked_word_color {i : Nat} {xs : Array Nat}
    (h : checkWord i = true) (hm : xs ∈ admissible (unpack packedStates[i]!)) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_suffix_color h hm

private def checkWordWindow (start count : Nat) : Bool :=
  (List.range' start count).all checkWord

private theorem appendWindows {start a b : Nat}
    (ha : checkWordWindow start a = true) (hb : checkWordWindow (start + a) b = true) :
    checkWordWindow start (a + b) = true := by
  unfold checkWordWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

private theorem word_for_index {start count j : Nat}
    (h : checkWordWindow start count = true)
    (hj : j ∈ List.range' start count) : checkWord j = true :=
  List.all_eq_true.mp h j hj

/- The quad has three points in Y and its fourth point in W012. -/

private def w012StateIndices : List Nat := List.range' 0 24

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part1 : checkWordWindow 0 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part2 : checkWordWindow 8 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part3 : checkWordWindow 16 8 = true := by decide +kernel

private theorem checkedW012First : checkWordWindow 0 16 = true :=
  appendWindows (start := 0) (a := 8) (b := 8) checkW012Part1 checkW012Part2

theorem checkedW012 : w012StateIndices.all checkWord = true := by
  change checkWordWindow 0 24 = true
  exact appendWindows (start := 0) (a := 16) (b := 8) checkedW012First checkW012Part3

theorem checked_w012_color {i : Nat} {xs : Array Nat}
    (hi : i ∈ w012StateIndices)
    (hm : xs ∈ admissible (unpack packedStates[i]!)) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_word_color (List.all_eq_true.mp checkedW012 i hi) hm


private def w012Generated : List State := rawW012.filterMap (mkState false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_table_complete :
    w012Generated.all (fun state => packedStates.toList.contains (packState state)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_roundtrip :
    w012Generated.all (fun state => decide (unpack (packState state) = state)) = true := by
  decide +kernel

theorem normalized_w012_color {raw : Raw} {state : State} {xs : Array Nat}
    (hraw : raw ∈ rawW012) (hstate : mkState false raw = some state)
    (hm : xs ∈ admissible state) : ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  have hs : state ∈ w012Generated := List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩
  have hw : packState state ∈ packedStates.toList :=
    List.contains_iff_mem.mp (List.all_eq_true.mp w012_table_complete state hs)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
  have hie : i < packedStates.size := by simpa using hi
  have hi24 : i ∈ w012StateIndices := List.mem_range'.mpr ⟨i, hie, by simp⟩
  have hpack : packedStates[i]! = packState state := by simpa [hie] using he
  have hr : unpack (packState state) = state :=
    of_decide_eq_true (List.all_eq_true.mp w012_roundtrip state hs)
  exact checked_w012_color hi24 (by simpa [hpack, hr] using hm)

end C00TwoOnlyBundle_NormalizedCertificate
end

section
/- Check the possible pair graphs of an eight-block core with four quads.
The frame budget leaves exactly one additional large block, a triple. -/

open Finset C00TwoOnlyBundle_CliqueColumns C00TwoOnlyBundle_NormalizedCertificate
open C00TwoOnlyBundle_NormalizedCertificate (block triples allPairs disjoint unionEdges)

namespace C00TwoOnlyBundle_EightQuadFourCheck

private def rowsFromColumns (cols : List Column) : List (List Nat) :=
  (List.finRange 7).map fun i =>
    cols.zipIdx.filterMap fun (c, j) => if i ∈ c then some j else none

private def withPrivatePoints : List (List Nat) → Nat → Nat → List (List (List Nat))
  | [], _, 0 => [[]]
  | [], _, _ + 1 => []
  | r :: rs, next, q =>
    [3, 4].flatMap fun size =>
      let used := size - r.length
      let cost := size - 3
      if r.length ≤ size && next + used ≤ 11 && cost ≤ q then
        (withPrivatePoints rs (next + used) (q - cost)).map ((r ++ List.range' next used) :: ·)
      else []

private def normalizedCoreRows (cols : List Column) : List (List (List Nat)) :=
  withPrivatePoints (rowsFromColumns cols) cols.length 4

private def pairs : List (Nat × Nat) :=
  (List.range 12).flatMap fun a =>
    (List.range' (a + 1) (11 - a)).map fun b => (a, b)

private def edgeMask (e : Nat × Nat) : Nat := 1 <<< (12 * e.1 + e.2)

private def incident (v : Nat) (e : Nat × Nat) : Bool := e.1 == v || e.2 == v

private def pairDegree (ps : List (Nat × Nat)) (v : Nat) : Nat :=
  (ps.filter (incident v)).length

private def blockDegree (bs : List Block) (v : Nat) : Nat :=
  (bs.filter fun b => (b.vertices &&& (1 <<< v)) != 0).length

private def prunePairs (bs : List Block) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, ps => ps
  | n + 1, ps =>
    let degrees := (List.range 12).map (fun v => pairDegree ps v + blockDegree bs v) |>.toArray
    let retained := ps.filter fun (u, v) => 14 ≤ degrees[u]! + degrees[v]!
    if retained.length = ps.length then ps else prunePairs bs n retained

private def hasNeighbor (ps : List (Nat × Nat)) (u v : Nat) : Bool :=
  (min u v, max u v) ∈ ps

private def twoHighNeighbors (tx : Block) (ps : List (Nat × Nat)) : Bool :=
  (List.range 11).any fun y =>
    disjoint tx.vertices (1 <<< y) &&
      2 ≤ ((List.range 11).filter fun u => hasNeighbor ps y u && 5 ≤ pairDegree ps u).length

private def enoughConflict (core : List Block) (ps : List (Nat × Nat)) : Bool :=
  core.all fun b =>
    12 ≤ (((List.range 12).filter fun v => (b.vertices &&& (1 <<< v)) != 0).map
      (fun v => pairDegree ps v + blockDegree core v - 1)).sum

private def checkExtra (core : List Block) (tx : Block) (used : Nat) (extra : Block) : Bool :=
  if disjoint used extra.edges && disjoint extra.vertices (1 <<< 11) &&
      (core.foldl (fun acc b => acc ||| b.vertices) extra.vertices) == 4095 then
    let ps := pairs.filter fun e => disjoint (edgeMask e) (used ||| extra.edges)
    let remaining := prunePairs core 66 ps
    pairDegree remaining 11 == 9 && enoughConflict core remaining && twoHighNeighbors tx remaining
  else false

private def checkTx (rows : List Block) (p : List Nat) : Bool :=
  let tx := block (p ++ [11])
  let core := tx :: rows
  if rows.any (fun t => disjoint tx.vertices t.vertices) then
    match unionEdges core with
    | none => false
    | some used => triples.any (checkExtra core tx used)
  else false

private def possible (cols : List Column) : Bool :=
  (normalizedCoreRows cols).any fun rows =>
    (allPairs (List.range 11)).any (checkTx (rows.map block))

end C00TwoOnlyBundle_EightQuadFourCheck
end

section
/- Check an encoded pair assignment and its remaining degree potential. -/

open Finset C00TwoOnlyBundle_NormalizedCertificate
open C00TwoOnlyBundle_EightQuadFourCheck (pairs pairDegree)
open C00TwoOnlyBundle_NormalizedCertificate (disjoint)

namespace C00TwoOnlyBundle_EightPotentialKernel

private abbrev Edge := Nat × Nat
private abbrev Entry := Edge × Nat

private structure Case where
  rowMasks : Array Nat
  graph : List Edge
  distinguished : Nat

private def edgeIndex (e : Edge) : Nat :=
  e.1 * (23 - e.1) / 2 + (e.2 - e.1 - 1)

private def key (c : Case) : Nat :=
  let edgeWord := c.graph.foldl (fun acc e => acc ||| (1 <<< edgeIndex e)) 0
  let rowWord := c.rowMasks.toList.zipIdx.foldl (fun acc (r, i) => acc ||| (r <<< (12 * i))) 0
  (edgeWord <<< 99) ||| (rowWord <<< 3) ||| c.distinguished

private def assignment (c : Case) (word : Nat) : List Entry :=
  c.graph.filterMap fun e =>
    let color := (word >>> (3 * edgeIndex e)) &&& 7
    if color < 7 then some (e, color) else none

private def vertices (edge : Edge) : Nat := (1 <<< edge.1) ||| (1 <<< edge.2)

private def allowed (c : Case) (p : Entry) : Bool :=
  let avoid := c.rowMasks[p.2]! ||| (if p.2 == c.distinguished then c.rowMasks[7]! else 0)
  disjoint (vertices p.1) avoid

private def compatible (p q : Entry) : Prop :=
  p.1 ≠ q.1 ∧ (p.2 = q.2 → disjoint (vertices p.1) (vertices q.1) = true)

private instance (p q : Entry) : Decidable (compatible p q) :=
  inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ (p.2 = q.2 → disjoint (vertices p.1) (vertices q.1) = true)))

private def residual (c : Case) (a : List Entry) : List Edge :=
  c.graph.filter fun e => e ∉ a.map Prod.fst

private def potential (ps : List Edge) : Nat :=
  ((List.range 12).map fun v => let d := pairDegree ps v; d * d).sum

private def check (c : Case) (word : Nat) : Bool :=
  let a := assignment c word
  a.all (allowed c) && decide (a.Pairwise compatible) && decide (potential (residual c a) < 90)

private structure Witness (c : Case) where
  assignment : List Entry
  edges : ∀ p ∈ assignment, p.1 ∈ c.graph
  colors : ∀ p ∈ assignment, p.2 < 7
  allowed : ∀ p ∈ assignment, allowed c p = true
  different : assignment.Pairwise compatible
  bound : potential (residual c assignment) < 90

theorem prove_witness {c : Case} {word : Nat} (h : check c word = true) : Nonempty (Witness c) := by
  let a := assignment c word
  change ((a.all (allowed c) && decide (a.Pairwise compatible)) &&
    decide (potential (residual c a) < 90)) = true at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  refine ⟨⟨a, ?_, ?_, List.all_eq_true.mp h.1.1, h.1.2, h.2⟩⟩
  · intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · simpa only [← Option.some.inj hp] using he
    · simp at hp
  · intro p hp
    obtain ⟨e, _, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · rename_i hc
      simpa only [← Option.some.inj hp] using hc
    · simp at hp

private structure Table where
  size : Nat
  chunks : Array (Array Nat)

private def Table.word (table : Table) (index : Nat) : Nat :=
  getElem! (getElem! table.chunks (index / 32)) (index % 32)

private def find (table : Table) (needle : Nat) : Nat → Nat → Nat
  | 0, offset => offset
  | n + 1, offset =>
    let mid := offset + (1 <<< n)
    if mid < table.size && (table.word mid >>> 198) ≤ needle then find table needle n mid
    else find table needle n offset

private def checkedTable (table : Table) (c : Case) : Bool :=
  let sig := key c
  let i := find table sig 12 0
  let row := table.word i
  row >>> 198 == sig && check c (row &&& ((1 <<< 198) - 1))

theorem checked_witness {table : Table} {c : Case}
    (h : checkedTable table c = true) : Nonempty (Witness c) :=
  prove_witness (Bool.and_eq_true_iff.mp h).2

end C00TwoOnlyBundle_EightPotentialKernel
end


section
open C00TwoOnlyBundle_NormalizedCertificate (Block block disjoint triplesFrom quadsFrom)
open C00TwoOnlyBundle_EightPotentialKernel (Case Edge Entry Witness vertices allowed compatible residual potential)
open C00TwoOnlyBundle_EightQuadFourCheck (incident pairDegree)

namespace C00TwoOnlyBundle_FastKernel

private structure RowF where
  vm : Nat
  em : Nat
  q : Nat
  rise : Nat
  stay : Nat

private structure PairItem where
  avm : Nat
  bvm : Nat
  pem : Nat
  pq : Nat
  ar : Nat
  as_ : Nat
  br : Nat
  bs : Nat

private structure GEdge where
  u : Nat
  v : Nat
  vm : Nat
  eb : Nat
  dp : Nat

private def frame (mode : Nat) : Block :=
  if mode == 0 then block [] else if mode == 1 then block [2,3,4,5] else block [0,2,3,4]

private def p2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | _ => 2048

private def p16 : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576
  | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296 | 9 => 68719476736
  | 10 => 1099511627776 | _ => 17592186044416

private def p2e66 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | 39 => 549755813888
  | 40 => 1099511627776
  | 41 => 2199023255552
  | 42 => 4398046511104
  | 43 => 8796093022208
  | 44 => 17592186044416
  | 45 => 35184372088832
  | 46 => 70368744177664
  | 47 => 140737488355328
  | 48 => 281474976710656
  | 49 => 562949953421312
  | 50 => 1125899906842624
  | 51 => 2251799813685248
  | 52 => 4503599627370496
  | 53 => 9007199254740992
  | 54 => 18014398509481984
  | 55 => 36028797018963968
  | 56 => 72057594037927936
  | 57 => 144115188075855872
  | 58 => 288230376151711744
  | 59 => 576460752303423488
  | 60 => 1152921504606846976
  | 61 => 2305843009213693952
  | 62 => 4611686018427387904
  | 63 => 9223372036854775808
  | 64 => 18446744073709551616
  | 65 => 36893488147419103232
  | k => 2 ^ k

private def edgeIdx66 (u v : Nat) : Nat :=
  u * (23 - u) / 2 + (v - u - 1)

private def pairOfIdx66 : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (0, 5)
  | 5 => (0, 6)
  | 6 => (0, 7)
  | 7 => (0, 8)
  | 8 => (0, 9)
  | 9 => (0, 10)
  | 10 => (0, 11)
  | 11 => (1, 2)
  | 12 => (1, 3)
  | 13 => (1, 4)
  | 14 => (1, 5)
  | 15 => (1, 6)
  | 16 => (1, 7)
  | 17 => (1, 8)
  | 18 => (1, 9)
  | 19 => (1, 10)
  | 20 => (1, 11)
  | 21 => (2, 3)
  | 22 => (2, 4)
  | 23 => (2, 5)
  | 24 => (2, 6)
  | 25 => (2, 7)
  | 26 => (2, 8)
  | 27 => (2, 9)
  | 28 => (2, 10)
  | 29 => (2, 11)
  | 30 => (3, 4)
  | 31 => (3, 5)
  | 32 => (3, 6)
  | 33 => (3, 7)
  | 34 => (3, 8)
  | 35 => (3, 9)
  | 36 => (3, 10)
  | 37 => (3, 11)
  | 38 => (4, 5)
  | 39 => (4, 6)
  | 40 => (4, 7)
  | 41 => (4, 8)
  | 42 => (4, 9)
  | 43 => (4, 10)
  | 44 => (4, 11)
  | 45 => (5, 6)
  | 46 => (5, 7)
  | 47 => (5, 8)
  | 48 => (5, 9)
  | 49 => (5, 10)
  | 50 => (5, 11)
  | 51 => (6, 7)
  | 52 => (6, 8)
  | 53 => (6, 9)
  | 54 => (6, 10)
  | 55 => (6, 11)
  | 56 => (7, 8)
  | 57 => (7, 9)
  | 58 => (7, 10)
  | 59 => (7, 11)
  | 60 => (8, 9)
  | 61 => (8, 10)
  | 62 => (8, 11)
  | 63 => (9, 10)
  | 64 => (9, 11)
  | 65 => (10, 11)
  | _ => (0, 0)

private def edgeBit66 (u v : Nat) : Nat := p2e66 (edgeIdx66 u v)

private def allPairs66 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

private def emOfVm (vm : Nat) : Nat :=
  allPairs66.foldl (fun acc p => if vm.testBit p.1 && vm.testBit p.2 then acc ||| edgeBit66 p.1 p.2 else acc) 0

private def riseOfVm (vm : Nat) : Nat :=
  (List.range 10).foldl (fun acc i => if !vm.testBit i && vm.testBit (i + 1) then acc ||| p2 i else acc) 0

private def stayOfVm (vm : Nat) : Nat :=
  (List.range 10).foldl (fun acc i => if vm.testBit i == vm.testBit (i + 1) then acc ||| p2 i else acc) 0

private def ALL_CANDS : List RowF := [⟨7, 2051, 0, 0, 1019⟩, ⟨11, 4101, 0, 4, 1009⟩, ⟨13, 2097158, 0, 2, 1012⟩, ⟨14, 2103296, 0, 1, 1014⟩, ⟨15, 2103303, 1, 0, 1015⟩, ⟨19, 8201, 0, 8, 997⟩, ⟨21, 4194314, 0, 10, 992⟩, ⟨22, 4204544, 0, 9, 994⟩, ⟨23, 4204555, 1, 8, 995⟩, ⟨25, 1073741836, 0, 4, 1002⟩, ⟨26, 1073754112, 0, 5, 1000⟩, ⟨27, 1073754125, 1, 4, 1001⟩, ⟨28, 1080033280, 0, 2, 1005⟩, ⟨29, 1080033294, 1, 2, 1004⟩, ⟨30, 1080047616, 1, 1, 1006⟩, ⟨35, 16401, 0, 16, 973⟩, ⟨37, 8388626, 0, 18, 968⟩, ⟨38, 8407040, 0, 17, 970⟩, ⟨39, 8407059, 1, 16, 971⟩, ⟨41, 2147483668, 0, 20, 962⟩, ⟨42, 2147504128, 0, 21, 960⟩, ⟨43, 2147504149, 1, 20, 961⟩, ⟨44, 2157969408, 0, 18, 965⟩, ⟨45, 2157969430, 1, 18, 964⟩, ⟨46, 2157991936, 1, 17, 966⟩, ⟨49, 274877906968, 0, 8, 982⟩, ⟨50, 274877931520, 0, 9, 980⟩, ⟨51, 274877931545, 1, 8, 981⟩, ⟨52, 274890489856, 0, 10, 977⟩, ⟨53, 274890489882, 1, 10, 976⟩, ⟨54, 274890516480, 1, 9, 978⟩, ⟨56, 278099132416, 0, 4, 987⟩, ⟨57, 278099132444, 1, 4, 986⟩, ⟨58, 278099161088, 1, 5, 984⟩, ⟨60, 278113812480, 1, 2, 989⟩, ⟨67, 32801, 0, 32, 925⟩, ⟨69, 16777250, 0, 34, 920⟩, ⟨70, 16812032, 0, 33, 922⟩, ⟨71, 16812067, 1, 32, 923⟩, ⟨73, 4294967332, 0, 36, 914⟩, ⟨74, 4295004160, 0, 37, 912⟩, ⟨75, 4295004197, 1, 36, 913⟩, ⟨76, 4313841664, 0, 34, 917⟩, ⟨77, 4313841702, 1, 34, 916⟩, ⟨78, 4313880576, 1, 33, 918⟩, ⟨81, 549755813928, 0, 40, 902⟩, ⟨82, 549755854848, 0, 41, 900⟩, ⟨83, 549755854889, 1, 40, 901⟩, ⟨84, 549776785408, 0, 42, 897⟩, ⟨85, 549776785450, 1, 42, 896⟩, ⟨86, 549776828416, 1, 41, 898⟩, ⟨88, 555124523008, 0, 36, 907⟩, ⟨89, 555124523052, 1, 36, 906⟩, ⟨90, 555124568064, 1, 37, 904⟩, ⟨92, 555147591680, 1, 34, 909⟩, ⟨97, 35184372088880, 0, 16, 942⟩, ⟨98, 35184372137984, 0, 17, 940⟩, ⟨99, 35184372138033, 1, 16, 941⟩, ⟨100, 35184397254656, 0, 18, 937⟩, ⟨101, 35184397254706, 1, 18, 936⟩, ⟨102, 35184397305856, 1, 17, 938⟩, ⟨104, 35190814539776, 0, 20, 931⟩, ⟨105, 35190814539828, 1, 20, 930⟩, ⟨106, 35190814593024, 1, 21, 928⟩, ⟨108, 35190841802752, 1, 18, 933⟩, ⟨112, 36009005809664, 0, 8, 951⟩, ⟨113, 36009005809720, 1, 8, 950⟩, ⟨114, 36009005867008, 1, 9, 948⟩, ⟨116, 36009035169792, 1, 10, 945⟩, ⟨120, 36016522002432, 1, 4, 955⟩, ⟨131, 65601, 0, 64, 829⟩, ⟨133, 33554498, 0, 66, 824⟩, ⟨134, 33622016, 0, 65, 826⟩, ⟨135, 33622083, 1, 64, 827⟩, ⟨137, 8589934660, 0, 68, 818⟩, ⟨138, 8590004224, 0, 69, 816⟩, ⟨139, 8590004293, 1, 68, 817⟩, ⟨140, 8625586176, 0, 66, 821⟩, ⟨141, 8625586246, 1, 66, 820⟩, ⟨142, 8625657856, 1, 65, 822⟩, ⟨145, 1099511627848, 0, 72, 806⟩, ⟨146, 1099511701504, 0, 73, 804⟩, ⟨147, 1099511701577, 1, 72, 805⟩, ⟨148, 1099549376512, 0, 74, 801⟩, ⟨149, 1099549376586, 1, 74, 800⟩, ⟨150, 1099549452288, 1, 73, 802⟩, ⟨152, 1109175304192, 0, 68, 811⟩, ⟨153, 1109175304268, 1, 68, 810⟩, ⟨154, 1109175382016, 1, 69, 808⟩, ⟨156, 1109215150080, 1, 66, 813⟩, ⟨161, 70368744177744, 0, 80, 782⟩, ⟨162, 70368744259584, 0, 81, 780⟩, ⟨163, 70368744259665, 1, 80, 781⟩, ⟨164, 70368786120704, 0, 82, 777⟩, ⟨165, 70368786120786, 1, 82, 776⟩, ⟨166, 70368786204672, 1, 81, 778⟩, ⟨168, 70379481595904, 0, 84, 771⟩, ⟨169, 70379481595988, 1, 84, 770⟩, ⟨170, 70379481681920, 1, 85, 768⟩, ⟨172, 70379525636096, 1, 82, 773⟩, ⟨176, 71743133712384, 0, 72, 791⟩, ⟨177, 71743133712472, 1, 72, 790⟩, ⟨178, 71743133802496, 1, 73, 788⟩, ⟨180, 71743179849728, 1, 74, 785⟩, ⟨184, 71754944872448, 1, 68, 795⟩, ⟨193, 2251799813685344, 0, 32, 862⟩, ⟨194, 2251799813783552, 0, 33, 860⟩, ⟨195, 2251799813783649, 1, 32, 861⟩, ⟨196, 2251799864016896, 0, 34, 857⟩, ⟨197, 2251799864016994, 1, 34, 856⟩, ⟨198, 2251799864117248, 1, 33, 858⟩, ⟨200, 2251812698587136, 0, 36, 851⟩, ⟨201, 2251812698587236, 1, 36, 850⟩, ⟨202, 2251812698689536, 1, 37, 848⟩, ⟨204, 2251812751015936, 1, 34, 853⟩, ⟨208, 2253449081126912, 0, 40, 839⟩, ⟨209, 2253449081127016, 1, 40, 838⟩, ⟨210, 2253449081233408, 1, 41, 836⟩, ⟨212, 2253449135652864, 1, 42, 833⟩, ⟨216, 2253463039770624, 1, 36, 843⟩, ⟨224, 2357352929951744, 0, 16, 879⟩, ⟨225, 2357352929951856, 1, 16, 878⟩, ⟨226, 2357352930066432, 1, 17, 876⟩, ⟨228, 2357352988672000, 1, 18, 873⟩, ⟨232, 2357367962337280, 1, 20, 867⟩, ⟨240, 2359277075300352, 1, 8, 887⟩, ⟨259, 131201, 0, 128, 637⟩, ⟨261, 67108994, 0, 130, 632⟩, ⟨262, 67241984, 0, 129, 634⟩, ⟨263, 67242115, 1, 128, 635⟩, ⟨265, 17179869316, 0, 132, 626⟩, ⟨266, 17180004352, 0, 133, 624⟩, ⟨267, 17180004485, 1, 132, 625⟩, ⟨268, 17249075200, 0, 130, 629⟩, ⟨269, 17249075334, 1, 130, 628⟩, ⟨270, 17249212416, 1, 129, 630⟩, ⟨273, 2199023255688, 0, 136, 614⟩, ⟨274, 2199023394816, 0, 137, 612⟩, ⟨275, 2199023394953, 1, 136, 613⟩, ⟨276, 2199094558720, 0, 138, 609⟩, ⟨277, 2199094558858, 1, 138, 608⟩, ⟨278, 2199094700032, 1, 137, 610⟩, ⟨280, 2217276866560, 0, 132, 619⟩, ⟨281, 2217276866700, 1, 132, 618⟩, ⟨282, 2217277009920, 1, 133, 616⟩, ⟨284, 2217350266880, 1, 130, 621⟩, ⟨289, 140737488355472, 0, 144, 590⟩, ⟨290, 140737488502784, 0, 145, 588⟩, ⟨291, 140737488502929, 1, 144, 589⟩, ⟨292, 140737563852800, 0, 146, 585⟩, ⟨293, 140737563852946, 1, 146, 584⟩, ⟨294, 140737564002304, 1, 145, 586⟩, ⟨296, 140756815708160, 0, 148, 579⟩, ⟨297, 140756815708308, 1, 148, 578⟩, ⟨298, 140756815859712, 1, 149, 576⟩, ⟨300, 140756893302784, 1, 146, 581⟩, ⟨304, 143211389517824, 0, 136, 599⟩, ⟨305, 143211389517976, 1, 136, 598⟩, ⟨306, 143211389673472, 1, 137, 596⟩, ⟨308, 143211469209600, 1, 138, 593⟩, ⟨312, 143231790612480, 1, 132, 603⟩, ⟨321, 4503599627370656, 0, 160, 542⟩, ⟨322, 4503599627534336, 0, 161, 540⟩, ⟨323, 4503599627534497, 1, 160, 541⟩, ⟨324, 4503599711256576, 0, 162, 537⟩, ⟨325, 4503599711256738, 1, 162, 536⟩, ⟨326, 4503599711422464, 1, 161, 538⟩, ⟨328, 4503621102206976, 0, 164, 531⟩, ⟨329, 4503621102207140, 1, 164, 530⟩, ⟨330, 4503621102374912, 1, 165, 528⟩, ⟨332, 4503621188190208, 1, 162, 533⟩, ⟨336, 4506348406439936, 0, 168, 519⟩, ⟨337, 4506348406440104, 1, 168, 518⟩, ⟨338, 4506348406611968, 1, 169, 516⟩, ⟨340, 4506348494520320, 1, 170, 513⟩, ⟨344, 4506370955018240, 1, 164, 523⟩, ⟨352, 4679521487814656, 0, 144, 559⟩, ⟨353, 4679521487814832, 1, 144, 558⟩, ⟨354, 4679521487994880, 1, 145, 556⟩, ⟨356, 4679521580089344, 1, 146, 553⟩, ⟨360, 4679545110134784, 1, 148, 547⟩, ⟨368, 4682545144791040, 1, 136, 567⟩, ⟨385, 72057594037928128, 0, 64, 702⟩, ⟨386, 72057594038124544, 0, 65, 700⟩, ⟨387, 72057594038124737, 1, 64, 701⟩, ⟨388, 72057594138591232, 0, 66, 697⟩, ⟨389, 72057594138591426, 1, 66, 696⟩, ⟨390, 72057594138789888, 1, 65, 698⟩, ⟨392, 72057619807731712, 0, 68, 691⟩, ⟨393, 72057619807731908, 1, 68, 690⟩, ⟨394, 72057619807932416, 1, 69, 688⟩, ⟨396, 72057619910492160, 1, 66, 693⟩, ⟨400, 72060892572811264, 0, 72, 679⟩, ⟨401, 72060892572811464, 1, 72, 678⟩, ⟨402, 72060892573016064, 1, 73, 676⟩, ⟨404, 72060892677668864, 1, 74, 673⟩, ⟨408, 72060919416356864, 1, 68, 683⟩, ⟨416, 72268700270460928, 0, 80, 655⟩, ⟨417, 72268700270461136, 1, 80, 654⟩, ⟨418, 72268700270673920, 1, 81, 652⟩, ⟨420, 72268700379512832, 1, 82, 649⟩, ⟨424, 72268728187748352, 1, 84, 643⟩, ⟨432, 72272273683251200, 1, 72, 663⟩, ⟨448, 78812993478983680, 0, 32, 735⟩, ⟨449, 78812993478983904, 1, 32, 734⟩, ⟨450, 78812993479213056, 1, 33, 732⟩, ⟨452, 78812993596424192, 1, 34, 729⟩, ⟨456, 78813023543754752, 1, 36, 723⟩, ⟨464, 78816841769680896, 1, 40, 711⟩, ⟨480, 79059284083605504, 1, 16, 751⟩, ⟨515, 262401, 0, 256, 253⟩, ⟨517, 134217986, 0, 258, 248⟩, ⟨518, 134481920, 0, 257, 250⟩, ⟨519, 134482179, 1, 256, 251⟩, ⟨521, 34359738628, 0, 260, 242⟩, ⟨522, 34360004608, 0, 261, 240⟩, ⟨523, 34360004869, 1, 260, 241⟩, ⟨524, 34496053248, 0, 258, 245⟩, ⟨525, 34496053510, 1, 258, 244⟩, ⟨526, 34496321536, 1, 257, 246⟩, ⟨529, 4398046511368, 0, 264, 230⟩, ⟨530, 4398046781440, 0, 265, 228⟩, ⟨531, 4398046781705, 1, 264, 229⟩, ⟨532, 4398184923136, 0, 266, 225⟩, ⟨533, 4398184923402, 1, 266, 224⟩, ⟨534, 4398185195520, 1, 265, 226⟩, ⟨536, 4433479991296, 0, 260, 235⟩, ⟨537, 4433479991564, 1, 260, 234⟩, ⟨538, 4433480265728, 1, 261, 232⟩, ⟨540, 4433620500480, 1, 258, 237⟩, ⟨545, 281474976710928, 0, 272, 206⟩, ⟨546, 281474976989184, 0, 273, 204⟩, ⟨547, 281474976989457, 1, 272, 205⟩, ⟨548, 281475119316992, 0, 274, 201⟩, ⟨549, 281475119317266, 1, 274, 200⟩, ⟨550, 281475119597568, 1, 273, 202⟩, ⟨552, 281511483932672, 0, 276, 195⟩, ⟨553, 281511483932948, 1, 276, 194⟩, ⟨554, 281511484215296, 1, 277, 192⟩, ⟨556, 281511628636160, 1, 274, 197⟩, ⟨560, 286147901128704, 0, 264, 215⟩, ⟨561, 286147901128984, 1, 264, 214⟩, ⟨562, 286147901415424, 1, 265, 212⟩, ⟨564, 286148047929344, 1, 266, 209⟩, ⟨568, 286185482092544, 1, 260, 219⟩, ⟨577, 9007199254741280, 0, 288, 158⟩, ⟨578, 9007199255035904, 0, 289, 156⟩, ⟨579, 9007199255036193, 1, 288, 157⟩, ⟨580, 9007199405735936, 0, 290, 153⟩, ⟨581, 9007199405736226, 1, 290, 152⟩, ⟨582, 9007199406032896, 1, 289, 154⟩, ⟨584, 9007237909446656, 0, 292, 147⟩, ⟨585, 9007237909446948, 1, 292, 146⟩, ⟨586, 9007237909745664, 1, 293, 144⟩, ⟨588, 9007238062538752, 1, 290, 149⟩, ⟨592, 9012147057065984, 0, 296, 135⟩, ⟨593, 9012147057066280, 1, 296, 134⟩, ⟨594, 9012147057369088, 1, 297, 132⟩, ⟨596, 9012147212255232, 1, 298, 129⟩, ⟨600, 9012186785513472, 1, 292, 139⟩, ⟨608, 9323858603540480, 0, 272, 175⟩, ⟨609, 9323858603540784, 1, 272, 174⟩, ⟨610, 9323858603851776, 1, 273, 172⟩, ⟨612, 9323858762924032, 1, 274, 169⟩, ⟨616, 9323899405729792, 1, 276, 163⟩, ⟨624, 9329081283772416, 1, 264, 183⟩, ⟨641, 144115188075856192, 0, 320, 62⟩, ⟨642, 144115188076183552, 0, 321, 60⟩, ⟨643, 144115188076183873, 1, 320, 61⟩, ⟨644, 144115188243628032, 0, 322, 57⟩, ⟨645, 144115188243628354, 1, 322, 56⟩, ⟨646, 144115188243957760, 1, 321, 58⟩, ⟨648, 144115231025528832, 0, 324, 51⟩, ⟨649, 144115231025529156, 1, 324, 50⟩, ⟨650, 144115231025860608, 1, 325, 48⟩, ⟨652, 144115231195398144, 1, 322, 53⟩, ⟨656, 144120685633994752, 0, 328, 39⟩, ⟨657, 144120685633995080, 1, 328, 38⟩, ⟨658, 144120685634330624, 1, 329, 36⟩, ⟨660, 144120685805961216, 1, 330, 33⟩, ⟨664, 144120729657409536, 1, 324, 43⟩, ⟨672, 144467031796744192, 0, 336, 15⟩, ⟨673, 144467031796744528, 1, 336, 14⟩, ⟨674, 144467031797088256, 1, 337, 12⟩, ⟨676, 144467031972904960, 1, 338, 9⟩, ⟨680, 144467076893900800, 1, 340, 3⟩, ⟨688, 144472804232790016, 1, 328, 23⟩, ⟨704, 155374187144282112, 0, 288, 95⟩, ⟨705, 155374187144282464, 1, 288, 94⟩, ⟨706, 155374187144642560, 1, 289, 92⟩, ⟨708, 155374187328831488, 1, 290, 89⟩, ⟨712, 155374234388922368, 1, 292, 83⟩, ⟨720, 155380234458234880, 1, 296, 71⟩, ⟨736, 155761215237259264, 1, 272, 111⟩, ⟨769, 1152921504606847360, 0, 128, 382⟩, ⟨770, 1152921504607240192, 0, 129, 380⟩, ⟨771, 1152921504607240577, 1, 128, 381⟩, ⟨772, 1152921504808173568, 0, 130, 377⟩, ⟨773, 1152921504808173954, 1, 130, 376⟩, ⟨774, 1152921504808568832, 1, 129, 378⟩, ⟨776, 1152921556146454528, 0, 132, 371⟩, ⟨777, 1152921556146454916, 1, 132, 370⟩, ⟨778, 1152921556146851840, 1, 133, 368⟩, ⟨780, 1152921556349878272, 1, 130, 373⟩, ⟨784, 1152928101676613632, 0, 136, 359⟩, ⟨785, 1152928101676614024, 1, 136, 358⟩, ⟨786, 1152928101677015040, 1, 137, 356⟩, ⟨788, 1152928101882134528, 1, 138, 353⟩, ⟨792, 1152928154289963008, 1, 132, 363⟩, ⟨800, 1153343717071912960, 0, 144, 335⟩, ⟨801, 1153343717071913360, 1, 144, 334⟩, ⟨802, 1153343717072322560, 1, 145, 332⟩, ⟨804, 1153343717281628160, 1, 146, 329⟩, ⟨808, 1153343770759004160, 1, 148, 323⟩, ⟨816, 1153350589019586560, 1, 136, 343⟩, ⟨832, 1166432303488958464, 0, 160, 287⟩, ⟨833, 1166432303488958880, 1, 160, 286⟩, ⟨834, 1166432303489384448, 1, 161, 284⟩, ⟨836, 1166432303707062272, 1, 162, 281⟩, ⟨840, 1166432359323533312, 1, 164, 275⟩, ⟨848, 1166439450314539008, 1, 168, 263⟩, ⟨864, 1166889700326113280, 1, 144, 303⟩, ⟨896, 1369094286720630784, 0, 64, 447⟩, ⟨897, 1369094286720631232, 1, 64, 446⟩, ⟨898, 1369094286721089536, 1, 65, 444⟩, ⟨900, 1369094286955511808, 1, 66, 441⟩, ⟨904, 1369094346850172928, 1, 68, 435⟩, ⟨912, 1369101983302025216, 1, 72, 423⟩, ⟨928, 1369586867929874432, 1, 80, 399⟩, ⟨960, 1384856885416427520, 1, 32, 479⟩, ⟨1027, 524801, 0, 512, 509⟩, ⟨1029, 268435970, 0, 514, 504⟩, ⟨1030, 268961792, 0, 513, 506⟩, ⟨1031, 268962307, 1, 512, 507⟩, ⟨1033, 68719477252, 0, 516, 498⟩, ⟨1034, 68720005120, 0, 517, 496⟩, ⟨1035, 68720005637, 1, 516, 497⟩, ⟨1036, 68990009344, 0, 514, 501⟩, ⟨1037, 68990009862, 1, 514, 500⟩, ⟨1038, 68990539776, 1, 513, 502⟩, ⟨1041, 8796093022728, 0, 520, 486⟩, ⟨1042, 8796093554688, 0, 521, 484⟩, ⟨1043, 8796093555209, 1, 520, 485⟩, ⟨1044, 8796365651968, 0, 522, 481⟩, ⟨1045, 8796365652490, 1, 522, 480⟩, ⟨1046, 8796366186496, 1, 521, 482⟩, ⟨1048, 8865886240768, 0, 516, 491⟩, ⟨1049, 8865886241292, 1, 516, 490⟩, ⟨1050, 8865886777344, 1, 517, 488⟩, ⟨1052, 8866160967680, 1, 514, 493⟩, ⟨1057, 562949953421840, 0, 528, 462⟩, ⟨1058, 562949953961984, 0, 529, 460⟩, ⟨1059, 562949953962513, 1, 528, 461⟩, ⟨1060, 562950230245376, 0, 530, 457⟩, ⟨1061, 562950230245906, 1, 530, 456⟩, ⟨1062, 562950230788096, 1, 529, 458⟩, ⟨1064, 563020820381696, 0, 532, 451⟩, ⟨1065, 563020820382228, 1, 532, 450⟩, ⟨1066, 563020820926464, 1, 533, 448⟩, ⟨1068, 563021099302912, 1, 530, 453⟩, ⟨1072, 572020924350464, 0, 520, 471⟩, ⟨1073, 572020924351000, 1, 520, 470⟩, ⟨1074, 572020924899328, 1, 521, 468⟩, ⟨1076, 572021205368832, 1, 522, 465⟩, ⟨1080, 572092865052672, 1, 516, 475⟩, ⟨1089, 18014398509482528, 0, 544, 414⟩, ⟨1090, 18014398510039040, 0, 545, 412⟩, ⟨1091, 18014398510039585, 1, 544, 413⟩, ⟨1092, 18014398794694656, 0, 546, 409⟩, ⟨1093, 18014398794695202, 1, 546, 408⟩, ⟨1094, 18014398795253760, 1, 545, 410⟩, ⟨1096, 18014471523926016, 0, 548, 403⟩, ⟨1097, 18014471523926564, 1, 548, 402⟩, ⟨1098, 18014471524487168, 1, 549, 400⟩, ⟨1100, 18014471811235840, 1, 546, 405⟩, ⟨1104, 18023744358318080, 0, 552, 391⟩, ⟨1105, 18023744358318632, 1, 552, 390⟩, ⟨1106, 18023744358883328, 1, 553, 388⟩, ⟨1108, 18023744647725056, 1, 554, 385⟩, ⟨1112, 18023818446503936, 1, 548, 395⟩, ⟨1120, 18612532834992128, 0, 528, 431⟩, ⟨1121, 18612532834992688, 1, 528, 430⟩, ⟨1122, 18612532835565568, 1, 529, 428⟩, ⟨1124, 18612533128593408, 1, 530, 425⟩, ⟨1128, 18612607996919808, 1, 532, 419⟩, ⟨1136, 18622153561735168, 1, 520, 439⟩, ⟨1153, 288230376151712320, 0, 576, 318⟩, ⟨1154, 288230376152301568, 0, 577, 316⟩, ⟨1155, 288230376152302145, 1, 576, 317⟩, ⟨1156, 288230376453701632, 0, 578, 313⟩, ⟨1157, 288230376453702210, 1, 578, 312⟩, ⟨1158, 288230376454293504, 1, 577, 314⟩, ⟨1160, 288230453461123072, 0, 580, 307⟩, ⟨1161, 288230453461123652, 1, 580, 306⟩, ⟨1162, 288230453461716992, 1, 581, 304⟩, ⟨1164, 288230453765210112, 1, 578, 309⟩, ⟨1168, 288240271756361728, 0, 584, 295⟩, ⟨1169, 288240271756362312, 1, 584, 294⟩, ⟨1170, 288240271756959744, 1, 585, 292⟩, ⟨1172, 288240272062545920, 1, 586, 289⟩, ⟨1176, 288240350139514880, 1, 580, 299⟩, ⟨1184, 288863694849310720, 0, 592, 271⟩, ⟨1185, 288863694849311312, 1, 592, 270⟩, ⟨1186, 288863694849916928, 1, 593, 268⟩, ⟨1188, 288863695159689216, 1, 594, 265⟩, ⟨1192, 288863774306205696, 1, 596, 259⟩, ⟨1200, 288873865331867648, 1, 584, 279⟩, ⟨1216, 308496574474878976, 0, 544, 351⟩, ⟨1217, 308496574474879584, 1, 544, 350⟩, ⟨1218, 308496574475501568, 1, 545, 348⟩, ⟨1220, 308496574793646080, 1, 546, 345⟩, ⟨1224, 308496656079257600, 1, 548, 339⟩, ⟨1232, 308507019835342848, 1, 552, 327⟩, ⟨1248, 309165077544566784, 1, 528, 367⟩, ⟨1281, 2305843009213694592, 0, 640, 126⟩, ⟨1282, 2305843009214349312, 0, 641, 124⟩, ⟨1283, 2305843009214349953, 1, 640, 125⟩, ⟨1284, 2305843009549238272, 0, 642, 121⟩, ⟨1285, 2305843009549238914, 1, 642, 120⟩, ⟨1286, 2305843009549895680, 1, 641, 122⟩, ⟨1288, 2305843095113039872, 0, 644, 115⟩, ⟨1289, 2305843095113040516, 1, 644, 114⟩, ⟨1290, 2305843095113699328, 1, 645, 112⟩, ⟨1292, 2305843095450681344, 1, 642, 117⟩, ⟨1296, 2305854004329971712, 0, 648, 103⟩, ⟨1297, 2305854004329972360, 1, 648, 102⟩, ⟨1298, 2305854004330635264, 1, 649, 100⟩, ⟨1300, 2305854004669710336, 1, 650, 97⟩, ⟨1304, 2305854091303059456, 1, 644, 107⟩, ⟨1312, 2306546696655470592, 0, 656, 79⟩, ⟨1313, 2306546696655471248, 1, 656, 78⟩, ⟨1314, 2306546696656142336, 1, 657, 76⟩, ⟨1316, 2306546696999403520, 1, 658, 73⟩, ⟨1320, 2306546784702300160, 1, 660, 67⟩, ⟨1328, 2306557966649655296, 1, 648, 87⟩, ⟨1344, 2328361007350546432, 0, 672, 31⟩, ⟨1345, 2328361007350547104, 1, 672, 30⟩, ⟨1346, 2328361007351234560, 1, 673, 28⟩, ⟨1348, 2328361007702867968, 1, 674, 25⟩, ⟨1352, 2328361097544859648, 1, 676, 19⟩, ⟨1360, 2328372552222638080, 1, 680, 7⟩, ⟨1376, 2329099879164411904, 1, 656, 47⟩, ⟨1408, 2666130979403333632, 0, 576, 191⟩, ⟨1409, 2666130979403334336, 1, 576, 190⟩, ⟨1410, 2666130979404054528, 1, 577, 188⟩, ⟨1412, 2666130979772432384, 1, 578, 185⟩, ⟨1416, 2666131073892614144, 1, 580, 179⟩, ⟨1424, 2666143074031239168, 1, 584, 167⟩, ⟨1440, 2666905035589287936, 1, 592, 143⟩, ⟨1472, 2690900777353871360, 1, 544, 223⟩, ⟨1537, 9223372036854776576, 0, 256, 766⟩, ⟨1538, 9223372036855562240, 0, 257, 764⟩, ⟨1539, 9223372036855563009, 1, 256, 765⟩, ⟨1540, 9223372037257428992, 0, 258, 761⟩, ⟨1541, 9223372037257429762, 1, 258, 760⟩, ⟨1542, 9223372037258217472, 1, 257, 762⟩, ⟨1544, 9223372139933990912, 0, 260, 755⟩, ⟨1545, 9223372139933991684, 1, 260, 754⟩, ⟨1546, 9223372139934781440, 1, 261, 752⟩, ⟨1548, 9223372140338741248, 1, 258, 757⟩, ⟨1552, 9223385230994309120, 0, 264, 743⟩, ⟨1553, 9223385230994309896, 1, 264, 742⟩, ⟨1554, 9223385230995103744, 1, 265, 740⟩, ⟨1556, 9223385231401156608, 1, 266, 737⟩, ⟨1560, 9223385335147266048, 1, 260, 747⟩, ⟨1568, 9224216461784907776, 0, 272, 719⟩, ⟨1569, 9224216461784908560, 1, 272, 718⟩, ⟨1570, 9224216461785710592, 1, 273, 716⟩, ⟨1572, 9224216462195949568, 1, 274, 713⟩, ⟨1576, 9224216567011606528, 1, 276, 707⟩, ⟨1584, 9224229930802348032, 1, 264, 727⟩, ⟨1600, 9250393634618998784, 0, 288, 671⟩, ⟨1601, 9250393634618999584, 1, 288, 670⟩, ⟨1602, 9250393634619817984, 1, 289, 668⟩, ⟨1604, 9250393635038429184, 1, 290, 665⟩, ⟨1608, 9250393741993181184, 1, 292, 659⟩, ⟨1616, 9250407378514345984, 1, 296, 647⟩, ⟨1632, 9251273243921219584, 1, 272, 687⟩, ⟨1664, 9655717601082343424, 0, 320, 575⟩, ⟨1665, 9655717601082344256, 1, 320, 574⟩, ⟨1666, 9655717601083195392, 1, 321, 572⟩, ⟨1668, 9655717601518551040, 1, 322, 569⟩, ⟨1672, 9655717712751493120, 1, 324, 563⟩, ⟨1680, 9655731894733504512, 1, 328, 551⟩, ⟨1696, 9656632394756653056, 1, 336, 527⟩, ⟨1728, 9684990998660251648, 1, 288, 607⟩, ⟨1792, 12682136550675316736, 0, 128, 895⟩, ⟨1793, 12682136550675317632, 1, 128, 894⟩, ⟨1794, 12682136550676234240, 1, 129, 892⟩, ⟨1796, 12682136551145078784, 1, 130, 889⟩, ⟨1800, 12682136670934401024, 1, 132, 883⟩, ⟨1808, 12682151943838105600, 1, 136, 871⟩, ⟨1824, 12683121713093804032, 1, 144, 847⟩, ⟨1856, 12713661748066910208, 1, 160, 799⟩, ⟨1920, 13186539708940812288, 1, 64, 959⟩]
private def TRIS : List RowF := ALL_CANDS.filter fun r => Nat.beq r.q 0

private theorem p2_eq {v : Nat} (hv : v < 12) : p2 v = 2 ^ v := by
  interval_cases v <;> decide

private theorem p16_eq {v : Nat} (hv : v < 12) : p16 v = 16 ^ v := by
  interval_cases v <;> decide

private theorem p2e66_eq {k : Nat} (hk : k < 66) : p2e66 k = 2 ^ k := by
  interval_cases k <;> decide

private theorem allPairs66_nodup : allPairs66.Nodup := by decide

private theorem allPairs66_ord : ∀ p ∈ allPairs66, p.1 < p.2 ∧ p.2 < 12 := by decide

private theorem allPairs66_mem {u v : Nat} (hu : u < v) (hv : v < 12) : (u, v) ∈ allPairs66 := by
  have hu12 : u < 12 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | decide

private theorem edgeIdx66_lt {u v : Nat} (hu : u < v) (hv : v < 12) : edgeIdx66 u v < 66 := by
  have hu12 : u < 12 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | decide

private theorem pairOfIdx66_edgeIdx66 {u v : Nat} (hu : u < v) (hv : v < 12) :
    pairOfIdx66 (edgeIdx66 u v) = (u, v) := by
  have hu12 : u < 12 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | decide

private theorem edgeIdx66_pairOfIdx66 {k : Nat} (hk : k < 66) :
    let p := pairOfIdx66 k
    p.1 < p.2 ∧ p.2 < 12 ∧ edgeIdx66 p.1 p.2 = k := by
  interval_cases k <;> decide

private theorem edgeIdx66_inj {u1 v1 u2 v2 : Nat}
    (h1 : u1 < v1) (hv1 : v1 < 12) (h2 : u2 < v2) (hv2 : v2 < 12)
    (he : edgeIdx66 u1 v1 = edgeIdx66 u2 v2) : u1 = u2 ∧ v1 = v2 := by
  have hp := congrArg pairOfIdx66 he
  rw [pairOfIdx66_edgeIdx66 h1 hv1, pairOfIdx66_edgeIdx66 h2 hv2] at hp
  exact Prod.mk.inj hp

private theorem foldl_em_testBit (vm : Nat) :
    ∀ (ps : List (Nat × Nat)) (acc k : Nat),
      (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 12) →
      (ps.foldl (fun a p => if vm.testBit p.1 && vm.testBit p.2 then a ||| edgeBit66 p.1 p.2 else a) acc).testBit k =
      (acc.testBit k || ps.any (fun p => vm.testBit p.1 && vm.testBit p.2 && decide (edgeIdx66 p.1 p.2 = k))) := by
  intro ps
  induction ps with
  | nil => intro acc k _; simp
  | cons p ps ih =>
    intro acc k hp
    have hp0 := hp p (List.mem_cons_self)
    have hps : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < 12 := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, List.any_cons]
    rw [ih _ k hps]
    cases hb : (vm.testBit p.1 && vm.testBit p.2)
    · simp
    · simp only [↓reduceIte, Nat.testBit_or, edgeBit66, p2e66_eq (edgeIdx66_lt hp0.1 hp0.2),
        Nat.testBit_two_pow, Bool.true_and]
      cases acc.testBit k <;> cases decide (edgeIdx66 p.1 p.2 = k) <;> simp

private theorem emOfVm_testBit (vm : Nat) {u v : Nat} (hu : u < v) (hv : v < 12) :
    (emOfVm vm).testBit (edgeIdx66 u v) = (vm.testBit u && vm.testBit v) := by
  unfold emOfVm
  rw [foldl_em_testBit vm allPairs66 0 (edgeIdx66 u v) allPairs66_ord]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨ha, hb⟩, he⟩
    have ho := allPairs66_ord (a, b) hab
    obtain ⟨rfl, rfl⟩ := edgeIdx66_inj ho.1 ho.2 hu hv he
    exact ⟨ha, hb⟩
  · rintro ⟨hu', hv'⟩
    exact ⟨(u, v), allPairs66_mem hu hv, ⟨hu', hv'⟩, rfl⟩

private theorem emOfVm_testBit_ge (vm : Nat) {k : Nat} (hk : 66 ≤ k) :
    (emOfVm vm).testBit k = false := by
  unfold emOfVm
  rw [foldl_em_testBit vm allPairs66 0 k allPairs66_ord]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, h2⟩ := List.any_eq_true.mp h
  have ho := allPairs66_ord p hp
  have hlt := edgeIdx66_lt ho.1 ho.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  omega

private theorem foldl_bit10 (f : Nat → Bool) :
    ∀ (xs : List Nat) (acc k : Nat),
      (∀ i ∈ xs, i < 12) →
      (xs.foldl (fun a i => if f i then a ||| p2 i else a) acc).testBit k =
      (acc.testBit k || xs.any (fun i => f i && decide (i = k))) := by
  intro xs
  induction xs with
  | nil => intro acc k _; simp
  | cons x xs ih =>
    intro acc k hx
    have hx0 := hx x List.mem_cons_self
    have hxs : ∀ i ∈ xs, i < 12 := fun i hi => hx i (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons, List.any_cons]
    rw [ih _ k hxs]
    cases hf : f x
    · simp
    · simp only [↓reduceIte, Nat.testBit_or, p2_eq hx0, Nat.testBit_two_pow, Bool.true_and]
      cases acc.testBit k <;> cases decide (x = k) <;> simp

private theorem riseOfVm_testBit (vm k : Nat) :
    (riseOfVm vm).testBit k = (decide (k < 10) && !vm.testBit k && vm.testBit (k + 1)) := by
  unfold riseOfVm
  rw [foldl_bit10 (fun i => !vm.testBit i && vm.testBit (i + 1)) (List.range 10) 0 k
    (fun i hi => by have := List.mem_range.mp hi; omega)]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨hi, h1⟩, h2⟩
  · rintro ⟨⟨hk, h1⟩, h2⟩; exact ⟨k, hk, ⟨h1, h2⟩, rfl⟩

private theorem stayOfVm_testBit (vm k : Nat) :
    (stayOfVm vm).testBit k = (decide (k < 10) && (vm.testBit k == vm.testBit (k + 1))) := by
  unfold stayOfVm
  rw [foldl_bit10 (fun i => vm.testBit i == vm.testBit (i + 1)) (List.range 10) 0 k
    (fun i hi => by have := List.mem_range.mp hi; omega)]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h1, rfl⟩; exact ⟨hi, h1⟩
  · rintro ⟨hk, h1⟩; exact ⟨k, hk, h1, rfl⟩

private theorem tris_ok : TRIS.all (fun r => decide (r.vm < 2048) && (r.q == 0) &&
    (r.em == emOfVm r.vm) && (r.rise == riseOfVm r.vm) && (r.stay == stayOfVm r.vm)) = true := by
  decide +kernel

private theorem tris_sorted : TRIS.Pairwise (fun a b => a.vm < b.vm) := by
  decide +kernel

private theorem tris_has_tris : (triplesFrom (List.range 11)).all (fun vs =>
    TRIS.any fun r => (r.vm == (block vs).vertices) && (r.q == 0)) = true := by
  decide +kernel


private theorem all_cands_ok : ALL_CANDS.all (fun r => decide (r.vm < 2048 ∧ r.q ≤ 1) &&
    (r.em == emOfVm r.vm) && (r.rise == riseOfVm r.vm) && (r.stay == stayOfVm r.vm)) = true := by
  decide +kernel

private theorem all_cands_sorted : ALL_CANDS.Pairwise (fun a b => a.vm < b.vm) := by
  decide +kernel

private theorem all_cands_has_tris : (triplesFrom (List.range 11)).all (fun vs =>
    ALL_CANDS.any fun r => (r.vm == (block vs).vertices) && (r.q == 0)) = true := by
  decide +kernel

private theorem all_cands_has_quads : (quadsFrom (List.range 11)).all (fun vs =>
    ALL_CANDS.any fun r => (r.vm == (block vs).vertices) && (r.q == 1)) = true := by
  decide +kernel

private def poolF (q : Nat) : List RowF := if q == 0 then TRIS else ALL_CANDS

private theorem poolF_len (q : Nat) : (poolF q).length ≤ 495 := by
  unfold poolF; split_ifs <;> decide +kernel

private theorem poolF_ok (q : Nat) : ∀ r ∈ poolF q,
    r.vm < 2048 ∧ r.em = emOfVm r.vm ∧ r.rise = riseOfVm r.vm ∧ r.stay = stayOfVm r.vm := by
  intro r hr
  unfold poolF at hr
  split_ifs at hr
  · have h := List.all_eq_true.mp tris_ok r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · have h := List.all_eq_true.mp all_cands_ok r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem poolF_sorted (q : Nat) : (poolF q).Pairwise (fun a b => a.vm < b.vm) := by
  unfold poolF; split_ifs
  · exact tris_sorted
  · exact all_cands_sorted

private theorem poolF_has_tri (q : Nat) {vs : List Nat} (hvs : vs ∈ triplesFrom (List.range 11)) :
    ∃ r ∈ poolF q, r.vm = (block vs).vertices ∧ r.q = 0 := by
  unfold poolF; split_ifs
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tris_has_tris vs hvs)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r, hr, h.1, h.2⟩
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all_cands_has_tris vs hvs)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r, hr, h.1, h.2⟩

private theorem poolF_has_quad {q : Nat} (hq : q ≠ 0) {vs : List Nat} (hvs : vs ∈ quadsFrom (List.range 11)) :
    ∃ r ∈ poolF q, r.vm = (block vs).vertices ∧ r.q = 1 := by
  have hq0 : (q == 0) = false := beq_eq_false_iff_ne.mpr hq
  unfold poolF; rw [hq0]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp all_cands_has_quads vs hvs)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨r, hr, h.1, h.2⟩

private structure PEdge where
  su : Nat
  sv : Nat
  mm : Nat
  eb : Nat
  dp : Nat

private def conv (e : PEdge) : GEdge :=
  ⟨e.su / 13, e.sv / 13, Nat.lor (2 ^ (e.su / 13)) (2 ^ (e.sv / 13)), e.eb, e.dp⟩

private def pOk (e : PEdge) : Bool :=
  Nat.beq (e.su % 13) 0 && Nat.beq (e.sv % 13) 0 && Nat.ble (e.su / 13) 11 && Nat.ble (e.sv / 13) 11 &&
    Nat.beq e.mm (Nat.lor (2 ^ e.su) (2 ^ e.sv))

private def ORD0 : List PEdge := [⟨13, 52, 4503599627378688, 8192, 65552⟩, ⟨0, 52, 4503599627370497, 8, 65537⟩, ⟨26, 65, 36893488147486212096, 8388608, 1048832⟩, ⟨0, 104, 20282409603651670423947251286017, 128, 4294967297⟩, ⟨65, 78, 302268348391804712779776, 35184372088832, 17825792⟩, ⟨0, 117, 166153499473114484112975882535043073, 256, 68719476737⟩, ⟨39, 117, 166153499473114484112976432290856960, 34359738368, 68719480832⟩, ⟨13, 117, 166153499473114484112975882535051264, 262144, 68719476752⟩, ⟨26, 117, 166153499473114484112975882602151936, 134217728, 68719476992⟩, ⟨0, 39, 549755813889, 4, 4097⟩, ⟨52, 91, 2475880078575264149425618944, 1099511627776, 268500992⟩, ⟨91, 117, 166153501948994562683736432333291520, 144115188075855872, 68987912192⟩, ⟨65, 91, 2475880115464248697217351680, 70368744177664, 269484032⟩, ⟨0, 143, 11150372599265311570767859136324180752990209, 1024, 17592186044417⟩, ⟨78, 104, 20282409905883125327604544962560, 4503599627370496, 4311744512⟩, ⟨26, 52, 4503599694479360, 4194304, 65792⟩, ⟨65, 117, 166153499473114521006464029954146304, 281474976710656, 68720525312⟩, ⟨13, 143, 11150372599265311570767859136324180752998400, 1048576, 17592186044432⟩, ⟨52, 117, 166153499473114484117479482162413568, 4398046511104, 68719542272⟩, ⟨26, 104, 20282409603651670423947318394880, 67108864, 4294967552⟩, ⟨39, 78, 302231454904207049490432, 4294967296, 16781312⟩, ⟨91, 104, 20284885483730241184497049534464, 72057594037927936, 4563402752⟩, ⟨78, 117, 166153499473416715567879539828719616, 9007199254740992, 68736253952⟩, ⟨13, 65, 36893488147419111424, 16384, 1048592⟩, ⟨52, 78, 302231459407256921047040, 549755813888, 16842752⟩, ⟨13, 104, 20282409603651670423947251294208, 131072, 4294967312⟩, ⟨52, 104, 20282409603651674927546878656512, 2199023255552, 4295032832⟩, ⟨65, 104, 20282409603688563912094670389248, 140737488355328, 4296015872⟩, ⟨78, 91, 2476182310025664207091924992, 2251799813685248, 285212672⟩, ⟨39, 104, 20282409603651670424497007099904, 17179869184, 4294971392⟩, ⟨39, 91, 2475880078570761099554062336, 8589934592, 268439552⟩, ⟨39, 52, 4504149383184384, 1073741824, 69632⟩, ⟨39, 143, 11150372599265311570767859136324730508804096, 137438953472, 17592186048512⟩, ⟨104, 117, 166173781882718135783399829786329088, 1152921504606846976, 73014444032⟩, ⟨65, 143, 11150372599265311570767896029812328172093440, 1125899906842624, 17592187092992⟩, ⟨0, 65, 36893488147419103233, 16, 1048577⟩, ⟨117, 143, 11150372765418811043882343249300063288033280, 18446744073709551616, 17660905521152⟩, ⟨0, 91, 2475880078570760549798248449, 64, 268435457⟩, ⟨78, 143, 11150372599265311571070090591227838046666752, 36028797018963968, 17592202821632⟩, ⟨52, 143, 11150372599265311570767859140827780380360704, 17592186044416, 17592186109952⟩, ⟨26, 78, 302231454903657360785408, 16777216, 16777472⟩, ⟨26, 143, 11150372599265311570767859136324180820099072, 536870912, 17592186044672⟩, ⟨26, 91, 2475880078570760549865357312, 33554432, 268435712⟩, ⟨0, 26, 67108865, 2, 257⟩, ⟨104, 143, 11150372599285593980371510806748128004276224, 4611686018427387904, 17596481011712⟩, ⟨91, 143, 11150372599265314046647937707084730551238656, 576460752303423488, 17592454479872⟩, ⟨52, 65, 36897991747046473728, 274877906944, 1114112⟩, ⟨0, 78, 302231454903657293676545, 32, 16777217⟩, ⟨130, 143, 11151733728732995324621712634753907825836032, 36893488147419103232, 18691697672192⟩, ⟨104, 130, 1361129487966163457505168853674324131840, 2305843009213693952, 1103806595072⟩, ⟨117, 130, 1361295621183226968337611405609607888896, 9223372036854775808, 1168231104512⟩, ⟨13, 26, 67117056, 2048, 272⟩, ⟨0, 130, 1361129467683753853853498429727072845825, 512, 1099511627777⟩, ⟨52, 130, 1361129467683753853853502933326700216320, 8796093022208, 1099511693312⟩, ⟨65, 130, 1361129467683753853890391917874491949056, 562949953421312, 1099512676352⟩, ⟨78, 130, 1361129467683754156084953333384366522368, 18014398509481984, 1099528404992⟩, ⟨13, 130, 1361129467683753853853498429727072854016, 524288, 1099511627792⟩, ⟨39, 130, 1361129467683753853853498430276828659712, 68719476736, 1099511631872⟩, ⟨91, 130, 1361129467686229733932069190276871094272, 288230376151711744, 1099780063232⟩, ⟨26, 130, 1361129467683753853853498429727139954688, 268435456, 1099511628032⟩, ⟨26, 39, 549822922752, 2097152, 4352⟩, ⟨13, 78, 302231454903657293684736, 32768, 16777232⟩, ⟨13, 39, 549755822080, 4096, 4112⟩, ⟨39, 65, 36893488697174917120, 2147483648, 1052672⟩, ⟨0, 13, 8193, 1, 17⟩, ⟨13, 91, 2475880078570760549798256640, 65536, 268435472⟩]
private def ORD1 : List PEdge := [⟨52, 65, 36897991747046473728, 274877906944, 1114112⟩, ⟨65, 91, 2475880115464248697217351680, 70368744177664, 269484032⟩, ⟨65, 117, 166153499473114521006464029954146304, 281474976710656, 68720525312⟩, ⟨65, 78, 302268348391804712779776, 35184372088832, 17825792⟩, ⟨65, 143, 11150372599265311570767896029812328172093440, 1125899906842624, 17592187092992⟩, ⟨0, 78, 302231454903657293676545, 32, 16777217⟩, ⟨39, 104, 20282409603651670424497007099904, 17179869184, 4294971392⟩, ⟨39, 65, 36893488697174917120, 2147483648, 1052672⟩, ⟨39, 130, 1361129467683753853853498430276828659712, 68719476736, 1099511631872⟩, ⟨26, 78, 302231454903657360785408, 16777216, 16777472⟩, ⟨78, 91, 2476182310025664207091924992, 2251799813685248, 285212672⟩, ⟨39, 143, 11150372599265311570767859136324730508804096, 137438953472, 17592186048512⟩, ⟨26, 65, 36893488147486212096, 8388608, 1048832⟩, ⟨26, 52, 4503599694479360, 4194304, 65792⟩, ⟨26, 143, 11150372599265311570767859136324180820099072, 536870912, 17592186044672⟩, ⟨39, 52, 4504149383184384, 1073741824, 69632⟩, ⟨13, 143, 11150372599265311570767859136324180752998400, 1048576, 17592186044432⟩, ⟨26, 39, 549822922752, 2097152, 4352⟩, ⟨39, 117, 166153499473114484112976432290856960, 34359738368, 68719480832⟩, ⟨52, 104, 20282409603651674927546878656512, 2199023255552, 4295032832⟩, ⟨78, 143, 11150372599265311571070090591227838046666752, 36028797018963968, 17592202821632⟩, ⟨26, 117, 166153499473114484112975882602151936, 134217728, 68719476992⟩, ⟨52, 143, 11150372599265311570767859140827780380360704, 17592186044416, 17592186109952⟩, ⟨0, 91, 2475880078570760549798248449, 64, 268435457⟩, ⟨91, 143, 11150372599265314046647937707084730551238656, 576460752303423488, 17592454479872⟩, ⟨117, 143, 11150372765418811043882343249300063288033280, 18446744073709551616, 17660905521152⟩, ⟨39, 78, 302231454904207049490432, 4294967296, 16781312⟩, ⟨104, 143, 11150372599285593980371510806748128004276224, 4611686018427387904, 17596481011712⟩, ⟨117, 130, 1361295621183226968337611405609607888896, 9223372036854775808, 1168231104512⟩, ⟨26, 91, 2475880078570760549865357312, 33554432, 268435712⟩, ⟨0, 117, 166153499473114484112975882535043073, 256, 68719476737⟩, ⟨52, 91, 2475880078575264149425618944, 1099511627776, 268500992⟩, ⟨130, 143, 11151733728732995324621712634753907825836032, 36893488147419103232, 18691697672192⟩, ⟨26, 104, 20282409603651670423947318394880, 67108864, 4294967552⟩, ⟨0, 39, 549755813889, 4, 4097⟩, ⟨104, 117, 166173781882718135783399829786329088, 1152921504606846976, 73014444032⟩, ⟨91, 104, 20284885483730241184497049534464, 72057594037927936, 4563402752⟩, ⟨0, 104, 20282409603651670423947251286017, 128, 4294967297⟩, ⟨0, 143, 11150372599265311570767859136324180752990209, 1024, 17592186044417⟩, ⟨26, 130, 1361129467683753853853498429727139954688, 268435456, 1099511628032⟩, ⟨91, 117, 166153501948994562683736432333291520, 144115188075855872, 68987912192⟩, ⟨52, 117, 166153499473114484117479482162413568, 4398046511104, 68719542272⟩, ⟨0, 13, 8193, 1, 17⟩, ⟨39, 91, 2475880078570761099554062336, 8589934592, 268439552⟩, ⟨0, 130, 1361129467683753853853498429727072845825, 512, 1099511627777⟩, ⟨78, 117, 166153499473416715567879539828719616, 9007199254740992, 68736253952⟩, ⟨91, 130, 1361129467686229733932069190276871094272, 288230376151711744, 1099780063232⟩, ⟨52, 130, 1361129467683753853853502933326700216320, 8796093022208, 1099511693312⟩, ⟨13, 117, 166153499473114484112975882535051264, 262144, 68719476752⟩, ⟨0, 52, 4503599627370497, 8, 65537⟩, ⟨104, 130, 1361129487966163457505168853674324131840, 2305843009213693952, 1103806595072⟩, ⟨78, 104, 20282409905883125327604544962560, 4503599627370496, 4311744512⟩, ⟨78, 130, 1361129467683754156084953333384366522368, 18014398509481984, 1099528404992⟩, ⟨13, 130, 1361129467683753853853498429727072854016, 524288, 1099511627792⟩, ⟨13, 78, 302231454903657293684736, 32768, 16777232⟩, ⟨13, 26, 67117056, 2048, 272⟩, ⟨52, 78, 302231459407256921047040, 549755813888, 16842752⟩, ⟨65, 130, 1361129467683753853890391917874491949056, 562949953421312, 1099512676352⟩, ⟨13, 52, 4503599627378688, 8192, 65552⟩, ⟨13, 104, 20282409603651670423947251294208, 131072, 4294967312⟩, ⟨65, 104, 20282409603688563912094670389248, 140737488355328, 4296015872⟩, ⟨0, 26, 67108865, 2, 257⟩, ⟨0, 65, 36893488147419103233, 16, 1048577⟩, ⟨13, 91, 2475880078570760549798256640, 65536, 268435472⟩, ⟨13, 39, 549755822080, 4096, 4112⟩, ⟨13, 65, 36893488147419111424, 16384, 1048592⟩]
private def ORD2 : List PEdge := [⟨52, 65, 36897991747046473728, 274877906944, 1114112⟩, ⟨0, 143, 11150372599265311570767859136324180752990209, 1024, 17592186044417⟩, ⟨52, 78, 302231459407256921047040, 549755813888, 16842752⟩, ⟨0, 39, 549755813889, 4, 4097⟩, ⟨39, 143, 11150372599265311570767859136324730508804096, 137438953472, 17592186048512⟩, ⟨65, 78, 302268348391804712779776, 35184372088832, 17825792⟩, ⟨52, 143, 11150372599265311570767859140827780380360704, 17592186044416, 17592186109952⟩, ⟨52, 91, 2475880078575264149425618944, 1099511627776, 268500992⟩, ⟨0, 52, 4503599627370497, 8, 65537⟩, ⟨0, 78, 302231454903657293676545, 32, 16777217⟩, ⟨26, 91, 2475880078570760549865357312, 33554432, 268435712⟩, ⟨39, 78, 302231454904207049490432, 4294967296, 16781312⟩, ⟨91, 130, 1361129467686229733932069190276871094272, 288230376151711744, 1099780063232⟩, ⟨91, 143, 11150372599265314046647937707084730551238656, 576460752303423488, 17592454479872⟩, ⟨0, 65, 36893488147419103233, 16, 1048577⟩, ⟨0, 117, 166153499473114484112975882535043073, 256, 68719476737⟩, ⟨26, 143, 11150372599265311570767859136324180820099072, 536870912, 17592186044672⟩, ⟨39, 52, 4504149383184384, 1073741824, 69632⟩, ⟨104, 143, 11150372599285593980371510806748128004276224, 4611686018427387904, 17596481011712⟩, ⟨26, 117, 166153499473114484112975882602151936, 134217728, 68719476992⟩, ⟨52, 117, 166153499473114484117479482162413568, 4398046511104, 68719542272⟩, ⟨65, 117, 166153499473114521006464029954146304, 281474976710656, 68720525312⟩, ⟨78, 104, 20282409905883125327604544962560, 4503599627370496, 4311744512⟩, ⟨117, 130, 1361295621183226968337611405609607888896, 9223372036854775808, 1168231104512⟩, ⟨78, 130, 1361129467683754156084953333384366522368, 18014398509481984, 1099528404992⟩, ⟨0, 104, 20282409603651670423947251286017, 128, 4294967297⟩, ⟨65, 130, 1361129467683753853890391917874491949056, 562949953421312, 1099512676352⟩, ⟨0, 130, 1361129467683753853853498429727072845825, 512, 1099511627777⟩, ⟨130, 143, 11151733728732995324621712634753907825836032, 36893488147419103232, 18691697672192⟩, ⟨26, 78, 302231454903657360785408, 16777216, 16777472⟩, ⟨39, 65, 36893488697174917120, 2147483648, 1052672⟩, ⟨78, 143, 11150372599265311571070090591227838046666752, 36028797018963968, 17592202821632⟩, ⟨39, 117, 166153499473114484112976432290856960, 34359738368, 68719480832⟩, ⟨26, 39, 549822922752, 2097152, 4352⟩, ⟨39, 130, 1361129467683753853853498430276828659712, 68719476736, 1099511631872⟩, ⟨78, 91, 2476182310025664207091924992, 2251799813685248, 285212672⟩, ⟨26, 104, 20282409603651670423947318394880, 67108864, 4294967552⟩, ⟨39, 104, 20282409603651670424497007099904, 17179869184, 4294971392⟩, ⟨117, 143, 11150372765418811043882343249300063288033280, 18446744073709551616, 17660905521152⟩, ⟨65, 143, 11150372599265311570767896029812328172093440, 1125899906842624, 17592187092992⟩, ⟨39, 91, 2475880078570761099554062336, 8589934592, 268439552⟩, ⟨78, 117, 166153499473416715567879539828719616, 9007199254740992, 68736253952⟩, ⟨52, 104, 20282409603651674927546878656512, 2199023255552, 4295032832⟩, ⟨104, 117, 166173781882718135783399829786329088, 1152921504606846976, 73014444032⟩, ⟨104, 130, 1361129487966163457505168853674324131840, 2305843009213693952, 1103806595072⟩, ⟨26, 130, 1361129467683753853853498429727139954688, 268435456, 1099511628032⟩, ⟨26, 52, 4503599694479360, 4194304, 65792⟩, ⟨13, 130, 1361129467683753853853498429727072854016, 524288, 1099511627792⟩, ⟨91, 117, 166153501948994562683736432333291520, 144115188075855872, 68987912192⟩, ⟨91, 104, 20284885483730241184497049534464, 72057594037927936, 4563402752⟩, ⟨13, 78, 302231454903657293684736, 32768, 16777232⟩, ⟨13, 117, 166153499473114484112975882535051264, 262144, 68719476752⟩, ⟨0, 13, 8193, 1, 17⟩, ⟨13, 39, 549755822080, 4096, 4112⟩, ⟨13, 104, 20282409603651670423947251294208, 131072, 4294967312⟩, ⟨13, 26, 67117056, 2048, 272⟩, ⟨13, 91, 2475880078570760549798256640, 65536, 268435472⟩, ⟨0, 91, 2475880078570760549798248449, 64, 268435457⟩, ⟨13, 52, 4503599627378688, 8192, 65552⟩, ⟨13, 65, 36893488147419111424, 16384, 1048592⟩, ⟨26, 65, 36893488147486212096, 8388608, 1048832⟩, ⟨13, 143, 11150372599265311570767859136324180752998400, 1048576, 17592186044432⟩, ⟨0, 26, 67108865, 2, 257⟩, ⟨65, 104, 20282409603688563912094670389248, 140737488355328, 4296015872⟩, ⟨52, 130, 1361129467683753853853502933326700216320, 8796093022208, 1099511693312⟩, ⟨65, 91, 2475880115464248697217351680, 70368744177664, 269484032⟩]
private def ORD3 : List PEdge := [⟨13, 91, 2475880078570760549798256640, 65536, 268435472⟩, ⟨13, 39, 549755822080, 4096, 4112⟩, ⟨26, 117, 166153499473114484112975882602151936, 134217728, 68719476992⟩, ⟨26, 91, 2475880078570760549865357312, 33554432, 268435712⟩, ⟨65, 104, 20282409603688563912094670389248, 140737488355328, 4296015872⟩, ⟨0, 143, 11150372599265311570767859136324180752990209, 1024, 17592186044417⟩, ⟨39, 104, 20282409603651670424497007099904, 17179869184, 4294971392⟩, ⟨26, 65, 36893488147486212096, 8388608, 1048832⟩, ⟨0, 104, 20282409603651670423947251286017, 128, 4294967297⟩, ⟨117, 130, 1361295621183226968337611405609607888896, 9223372036854775808, 1168231104512⟩, ⟨104, 130, 1361129487966163457505168853674324131840, 2305843009213693952, 1103806595072⟩, ⟨52, 91, 2475880078575264149425618944, 1099511627776, 268500992⟩, ⟨39, 130, 1361129467683753853853498430276828659712, 68719476736, 1099511631872⟩, ⟨78, 117, 166153499473416715567879539828719616, 9007199254740992, 68736253952⟩, ⟨52, 78, 302231459407256921047040, 549755813888, 16842752⟩, ⟨0, 26, 67108865, 2, 257⟩, ⟨13, 78, 302231454903657293684736, 32768, 16777232⟩, ⟨13, 65, 36893488147419111424, 16384, 1048592⟩, ⟨39, 65, 36893488697174917120, 2147483648, 1052672⟩, ⟨78, 130, 1361129467683754156084953333384366522368, 18014398509481984, 1099528404992⟩, ⟨91, 104, 20284885483730241184497049534464, 72057594037927936, 4563402752⟩, ⟨26, 143, 11150372599265311570767859136324180820099072, 536870912, 17592186044672⟩, ⟨65, 130, 1361129467683753853890391917874491949056, 562949953421312, 1099512676352⟩, ⟨13, 52, 4503599627378688, 8192, 65552⟩, ⟨52, 143, 11150372599265311570767859140827780380360704, 17592186044416, 17592186109952⟩, ⟨52, 117, 166153499473114484117479482162413568, 4398046511104, 68719542272⟩, ⟨0, 65, 36893488147419103233, 16, 1048577⟩, ⟨39, 91, 2475880078570761099554062336, 8589934592, 268439552⟩, ⟨26, 78, 302231454903657360785408, 16777216, 16777472⟩, ⟨65, 143, 11150372599265311570767896029812328172093440, 1125899906842624, 17592187092992⟩, ⟨78, 104, 20282409905883125327604544962560, 4503599627370496, 4311744512⟩, ⟨13, 130, 1361129467683753853853498429727072854016, 524288, 1099511627792⟩, ⟨104, 143, 11150372599285593980371510806748128004276224, 4611686018427387904, 17596481011712⟩, ⟨26, 104, 20282409603651670423947318394880, 67108864, 4294967552⟩, ⟨13, 143, 11150372599265311570767859136324180752998400, 1048576, 17592186044432⟩, ⟨13, 117, 166153499473114484112975882535051264, 262144, 68719476752⟩, ⟨0, 117, 166153499473114484112975882535043073, 256, 68719476737⟩, ⟨39, 143, 11150372599265311570767859136324730508804096, 137438953472, 17592186048512⟩, ⟨26, 130, 1361129467683753853853498429727139954688, 268435456, 1099511628032⟩, ⟨130, 143, 11151733728732995324621712634753907825836032, 36893488147419103232, 18691697672192⟩, ⟨91, 130, 1361129467686229733932069190276871094272, 288230376151711744, 1099780063232⟩, ⟨65, 91, 2475880115464248697217351680, 70368744177664, 269484032⟩, ⟨65, 117, 166153499473114521006464029954146304, 281474976710656, 68720525312⟩, ⟨39, 52, 4504149383184384, 1073741824, 69632⟩, ⟨39, 117, 166153499473114484112976432290856960, 34359738368, 68719480832⟩, ⟨78, 143, 11150372599265311571070090591227838046666752, 36028797018963968, 17592202821632⟩, ⟨13, 104, 20282409603651670423947251294208, 131072, 4294967312⟩, ⟨52, 104, 20282409603651674927546878656512, 2199023255552, 4295032832⟩, ⟨52, 65, 36897991747046473728, 274877906944, 1114112⟩, ⟨26, 39, 549822922752, 2097152, 4352⟩, ⟨39, 78, 302231454904207049490432, 4294967296, 16781312⟩, ⟨91, 143, 11150372599265314046647937707084730551238656, 576460752303423488, 17592454479872⟩, ⟨91, 117, 166153501948994562683736432333291520, 144115188075855872, 68987912192⟩, ⟨0, 52, 4503599627370497, 8, 65537⟩, ⟨65, 78, 302268348391804712779776, 35184372088832, 17825792⟩, ⟨104, 117, 166173781882718135783399829786329088, 1152921504606846976, 73014444032⟩, ⟨78, 91, 2476182310025664207091924992, 2251799813685248, 285212672⟩, ⟨13, 26, 67117056, 2048, 272⟩, ⟨0, 91, 2475880078570760549798248449, 64, 268435457⟩, ⟨0, 130, 1361129467683753853853498429727072845825, 512, 1099511627777⟩, ⟨117, 143, 11150372765418811043882343249300063288033280, 18446744073709551616, 17660905521152⟩, ⟨0, 78, 302231454903657293676545, 32, 16777217⟩, ⟨0, 13, 8193, 1, 17⟩, ⟨26, 52, 4503599694479360, 4194304, 65792⟩, ⟨52, 130, 1361129467683753853853502933326700216320, 8796093022208, 1099511693312⟩, ⟨0, 39, 549755813889, 4, 4097⟩]
private def ORD4 : List PEdge := [⟨13, 65, 36893488147419111424, 16384, 1048592⟩, ⟨0, 91, 2475880078570760549798248449, 64, 268435457⟩, ⟨78, 91, 2476182310025664207091924992, 2251799813685248, 285212672⟩, ⟨0, 39, 549755813889, 4, 4097⟩, ⟨65, 104, 20282409603688563912094670389248, 140737488355328, 4296015872⟩, ⟨104, 130, 1361129487966163457505168853674324131840, 2305843009213693952, 1103806595072⟩, ⟨78, 104, 20282409905883125327604544962560, 4503599627370496, 4311744512⟩, ⟨0, 78, 302231454903657293676545, 32, 16777217⟩, ⟨0, 117, 166153499473114484112975882535043073, 256, 68719476737⟩, ⟨26, 104, 20282409603651670423947318394880, 67108864, 4294967552⟩, ⟨26, 52, 4503599694479360, 4194304, 65792⟩, ⟨91, 104, 20284885483730241184497049534464, 72057594037927936, 4563402752⟩, ⟨13, 39, 549755822080, 4096, 4112⟩, ⟨104, 117, 166173781882718135783399829786329088, 1152921504606846976, 73014444032⟩, ⟨0, 52, 4503599627370497, 8, 65537⟩, ⟨26, 117, 166153499473114484112975882602151936, 134217728, 68719476992⟩, ⟨26, 91, 2475880078570760549865357312, 33554432, 268435712⟩, ⟨13, 117, 166153499473114484112975882535051264, 262144, 68719476752⟩, ⟨52, 91, 2475880078575264149425618944, 1099511627776, 268500992⟩, ⟨0, 26, 67108865, 2, 257⟩, ⟨52, 65, 36897991747046473728, 274877906944, 1114112⟩, ⟨26, 65, 36893488147486212096, 8388608, 1048832⟩, ⟨52, 117, 166153499473114484117479482162413568, 4398046511104, 68719542272⟩, ⟨0, 104, 20282409603651670423947251286017, 128, 4294967297⟩, ⟨0, 143, 11150372599265311570767859136324180752990209, 1024, 17592186044417⟩, ⟨39, 52, 4504149383184384, 1073741824, 69632⟩, ⟨52, 104, 20282409603651674927546878656512, 2199023255552, 4295032832⟩, ⟨13, 143, 11150372599265311570767859136324180752998400, 1048576, 17592186044432⟩, ⟨26, 78, 302231454903657360785408, 16777216, 16777472⟩, ⟨78, 117, 166153499473416715567879539828719616, 9007199254740992, 68736253952⟩, ⟨13, 104, 20282409603651670423947251294208, 131072, 4294967312⟩, ⟨65, 78, 302268348391804712779776, 35184372088832, 17825792⟩, ⟨39, 104, 20282409603651670424497007099904, 17179869184, 4294971392⟩, ⟨39, 117, 166153499473114484112976432290856960, 34359738368, 68719480832⟩, ⟨91, 117, 166153501948994562683736432333291520, 144115188075855872, 68987912192⟩, ⟨104, 143, 11150372599285593980371510806748128004276224, 4611686018427387904, 17596481011712⟩, ⟨13, 78, 302231454903657293684736, 32768, 16777232⟩, ⟨65, 117, 166153499473114521006464029954146304, 281474976710656, 68720525312⟩, ⟨13, 91, 2475880078570760549798256640, 65536, 268435472⟩, ⟨65, 91, 2475880115464248697217351680, 70368744177664, 269484032⟩, ⟨39, 78, 302231454904207049490432, 4294967296, 16781312⟩, ⟨39, 91, 2475880078570761099554062336, 8589934592, 268439552⟩, ⟨39, 143, 11150372599265311570767859136324730508804096, 137438953472, 17592186048512⟩, ⟨0, 13, 8193, 1, 17⟩, ⟨117, 143, 11150372765418811043882343249300063288033280, 18446744073709551616, 17660905521152⟩, ⟨78, 143, 11150372599265311571070090591227838046666752, 36028797018963968, 17592202821632⟩, ⟨26, 143, 11150372599265311570767859136324180820099072, 536870912, 17592186044672⟩, ⟨65, 143, 11150372599265311570767896029812328172093440, 1125899906842624, 17592187092992⟩, ⟨52, 143, 11150372599265311570767859140827780380360704, 17592186044416, 17592186109952⟩, ⟨26, 39, 549822922752, 2097152, 4352⟩, ⟨52, 78, 302231459407256921047040, 549755813888, 16842752⟩, ⟨13, 52, 4503599627378688, 8192, 65552⟩, ⟨91, 143, 11150372599265314046647937707084730551238656, 576460752303423488, 17592454479872⟩, ⟨130, 143, 11151733728732995324621712634753907825836032, 36893488147419103232, 18691697672192⟩, ⟨13, 130, 1361129467683753853853498429727072854016, 524288, 1099511627792⟩, ⟨39, 65, 36893488697174917120, 2147483648, 1052672⟩, ⟨117, 130, 1361295621183226968337611405609607888896, 9223372036854775808, 1168231104512⟩, ⟨13, 26, 67117056, 2048, 272⟩, ⟨39, 130, 1361129467683753853853498430276828659712, 68719476736, 1099511631872⟩, ⟨26, 130, 1361129467683753853853498429727139954688, 268435456, 1099511628032⟩, ⟨78, 130, 1361129467683754156084953333384366522368, 18014398509481984, 1099528404992⟩, ⟨65, 130, 1361129467683753853890391917874491949056, 562949953421312, 1099512676352⟩, ⟨91, 130, 1361129467686229733932069190276871094272, 288230376151711744, 1099780063232⟩, ⟨52, 130, 1361129467683753853853502933326700216320, 8796093022208, 1099511693312⟩, ⟨0, 130, 1361129467683753853853498429727072845825, 512, 1099511627777⟩, ⟨0, 65, 36893488147419103233, 16, 1048577⟩]
private def ORDS : List (List PEdge) := [ORD0, ORD1, ORD2, ORD3, ORD4]

private def ordOk (es : List GEdge) : Bool :=
  decide ((es.map fun e => (e.u, e.v)).Nodup) &&
  (allPairs66.all fun p => (es.map fun e => (e.u, e.v)).contains p) &&
  es.all fun e => decide (e.u < e.v ∧ e.v < 12) &&
    (e.vm == p2 e.u + p2 e.v) && (e.eb == edgeBit66 e.u e.v) && (e.dp == p16 e.u + p16 e.v)

private theorem ords_ok : (ORDS.all fun o => ordOk (o.map conv)) = true := by decide +kernel
private theorem ords_pk : (ORDS.all fun o => o.all pOk) = true := by decide +kernel

private noncomputable def forceN (n : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun m _ => k (m + 1)) n

private theorem forceN_eq (n : Nat) (k : Nat → Bool) : forceN n k = k n := by
  cases n <;> rfl

-- Pure List.rec + Bool.rec bitwise k-coloring pruner (k <= 6)
private def maskOr : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| maskOr xs

private theorem disj_of_land_maskOr {g : List Nat} {r : Nat}
    (h : Nat.land (maskOr g) r = 0) : ∀ x ∈ g, disjoint r x = true := by
  induction g with
  | nil => intro _ hx; simp at hx
  | cons y ys ih =>
    intro x hx
    have h0 : (y ||| maskOr ys) &&& r = 0 := h
    have hy : y &&& r = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
      cases h1 : y.testBit k <;> cases h2 : (maskOr ys).testBit k <;> cases h3 : r.testBit k <;> simp_all
    have hys : maskOr ys &&& r = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
      cases h1 : y.testBit k <;> cases h2 : (maskOr ys).testBit k <;> cases h3 : r.testBit k <;> simp_all
    rcases List.mem_cons.mp hx with rfl | hx'
    · unfold disjoint; rw [Nat.and_comm]; exact beq_iff_eq.mpr hy
    · exact ih hys x hx'

private def Paintable (k : Nat) (rows : List Nat) : Prop :=
  ∃ gs : List (List Nat), gs.length ≤ k ∧ gs.flatten.Perm rows ∧
    ∀ g ∈ gs, g.Pairwise fun a b => disjoint a b = true

private def potSum16 (d : Nat) : Nat :=
  let d0 := d % 16; let d := d / 16
  let d1 := d % 16; let d := d / 16
  let d2 := d % 16; let d := d / 16
  let d3 := d % 16; let d := d / 16
  let d4 := d % 16; let d := d / 16
  let d5 := d % 16; let d := d / 16
  let d6 := d % 16; let d := d / 16
  let d7 := d % 16; let d := d / 16
  let d8 := d % 16; let d := d / 16
  let d9 := d % 16; let d := d / 16
  let d10 := d % 16; let d11 := d / 16
  d0*d0 + d1*d1 + d2*d2 + d3*d3 + d4*d4 + d5*d5 + d6*d6 + d7*d7 + d8*d8 + d9*d9 + d10*d10 + d11*d11

private def deg16 (d v : Nat) : Nat := (d / p16 v) % 16

private theorem potSum16_eq {d : Nat} (hd : d < 16 ^ 12) :
    potSum16 d = ((List.range 12).map fun v => let x := deg16 d v; x * x).sum := by
  have hr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [hr]
  simp only [potSum16, deg16, p16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hd11 : d / 17592186044416 < 16 := by omega
  have hdiv : ∀ a b c : Nat, a / b / c = a / (b * c) := Nat.div_div_eq_div_mul
  simp only [Nat.div_one, hdiv]
  have h2 : (16 * 16 : Nat) = 256 := rfl
  have h3 : (256 * 16 : Nat) = 4096 := rfl
  have h4 : (4096 * 16 : Nat) = 65536 := rfl
  have h5 : (65536 * 16 : Nat) = 1048576 := rfl
  have h6 : (1048576 * 16 : Nat) = 16777216 := rfl
  have h7 : (16777216 * 16 : Nat) = 268435456 := rfl
  have h8 : (268435456 * 16 : Nat) = 4294967296 := rfl
  have h9 : (4294967296 * 16 : Nat) = 68719476736 := rfl
  have h10 : (68719476736 * 16 : Nat) = 1099511627776 := rfl
  have h11 : (1099511627776 * 16 : Nat) = 17592186044416 := rfl
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.mod_eq_of_lt hd11]
  ac_rfl

private theorem digit_add_pow {B d u w : Nat} (hB : 1 < B) (hd : d / B ^ u % B + 1 < B) :
    (d + B ^ u) / B ^ w % B = d / B ^ w % B + if w = u then 1 else 0 := by
  have hBpos : 0 < B := by omega
  by_cases hwu : w = u
  · subst hwu
    rw [Nat.add_div_right _ (Nat.pow_pos hBpos), if_pos rfl]
    have : d / B ^ w = B * (d / B ^ w / B) + d / B ^ w % B := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [this, Nat.add_assoc, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hd
  · rw [if_neg hwu, Nat.add_zero]
    rcases lt_or_gt_of_ne hwu with hlt | hgt
    · have hexp : B ^ u = B ^ w * (B * B ^ (u - w - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hexp, Nat.add_mul_div_left _ _ (Nat.pow_pos hBpos), Nat.add_mul_mod_self_left]
    · have hrem : d % B ^ w + B ^ u < B ^ w := by
        have hAu : 0 < B ^ u := Nat.pow_pos hBpos
        have hC : B ^ (u + 1) = B * B ^ u := Nat.pow_succ'
        have hCpos : 0 < B ^ (u + 1) := Nat.pow_pos hBpos
        have hpow : B ^ w = B ^ (w - u - 1) * B ^ (u + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hdiv1 : d % B ^ (u + 1) / B ^ u = d / B ^ u % B := by
          rw [hC, Nat.mod_mul_left_div_self]
        have hmod1 : d % B ^ (u + 1) % B ^ u = d % B ^ u :=
          Nat.mod_mod_of_dvd d ⟨B, by rw [hC, Nat.mul_comm]⟩
        have h1 : d % B ^ (u + 1) = B ^ u * (d / B ^ u % B) + d % B ^ u := by
          have := (Nat.div_add_mod (d % B ^ (u + 1)) (B ^ u)).symm
          rwa [hdiv1, hmod1] at this
        have h2 : d % B ^ u < B ^ u := Nat.mod_lt _ hAu
        have h3 : d % B ^ (u + 1) + B ^ u < B ^ (u + 1) := by
          calc d % B ^ (u + 1) + B ^ u
              = B ^ u * (d / B ^ u % B) + d % B ^ u + B ^ u := by rw [h1]
            _ < B ^ u * (d / B ^ u % B) + B ^ u + B ^ u := by omega
            _ = (d / B ^ u % B + 2) * B ^ u := by ring
            _ ≤ B * B ^ u := Nat.mul_le_mul_right _ (by omega)
            _ = B ^ (u + 1) := hC.symm
        have hmod2 : d % B ^ w % B ^ (u + 1) = d % B ^ (u + 1) :=
          Nat.mod_mod_of_dvd d ⟨B ^ (w - u - 1), by rw [hpow, Nat.mul_comm]⟩
        have hsplit : d % B ^ w = B ^ (u + 1) * (d % B ^ w / B ^ (u + 1)) + d % B ^ (u + 1) := by
          have := (Nat.div_add_mod (d % B ^ w) (B ^ (u + 1))).symm
          rwa [hmod2] at this
        have h4 : d % B ^ w / B ^ (u + 1) < B ^ (w - u - 1) := by
          rw [Nat.div_lt_iff_lt_mul hCpos, ← hpow]
          exact Nat.mod_lt _ (Nat.pow_pos hBpos)
        calc d % B ^ w + B ^ u
            = B ^ (u + 1) * (d % B ^ w / B ^ (u + 1)) + (d % B ^ (u + 1) + B ^ u) := by
                conv_lhs => rw [hsplit]
                rw [Nat.add_assoc]
          _ < B ^ (u + 1) * (d % B ^ w / B ^ (u + 1)) + B ^ (u + 1) := Nat.add_lt_add_left h3 _
          _ = (d % B ^ w / B ^ (u + 1) + 1) * B ^ (u + 1) := by ring
          _ ≤ B ^ (w - u - 1) * B ^ (u + 1) := Nat.mul_le_mul_right _ h4
          _ = B ^ w := hpow.symm
      have hdiv : (d + B ^ u) / B ^ w = d / B ^ w := by
        conv_lhs => rw [← Nat.div_add_mod d (B ^ w), Nat.add_assoc,
          Nat.mul_add_div (Nat.pow_pos hBpos), Nat.div_eq_of_lt hrem, Nat.add_zero]
      rw [hdiv]

private theorem deg16_add_p16 {d u w : Nat} (hu : u < 12) (hw : w < 12) (hd : deg16 d u < 15) :
    deg16 (d + p16 u) w = deg16 d w + (if w = u then 1 else 0) := by
  unfold deg16 at hd ⊢
  rw [p16_eq hu] at hd
  rw [p16_eq hu, p16_eq hw]
  exact digit_add_pow (B := 16) (by decide) (by omega)

private theorem vertices_eq_p2 {u v : Nat} (hu : u < v) (hv : v < 12) :
    vertices (u, v) = p2 u + p2 v := by
  unfold vertices
  rw [p2_eq (by omega), p2_eq hv, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
  apply Nat.eq_of_testBit_eq; intro k
  have hdisj : 2 ^ u &&& 2 ^ v = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h1 : u = j
    · subst h1; simp [Nat.ne_of_gt hu]
    · simp [h1]
  have hor_add : ∀ n m : Nat, n &&& m = 0 → n ||| m = n + m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hnm
      by_cases hn : n = 0
      · subst hn; simp
      · have h2 : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        have hd : (n / 2) &&& (m / 2) = 0 := by
          have := congrArg (· / 2) hnm; rwa [Nat.and_div_two, Nat.zero_div] at this
        have hlo0 : ((n &&& m).testBit 0) = false := by rw [hnm]; rfl
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hlo0
        have hrec := ih (n / 2) h2 (m / 2) hd
        have hdiv : (n ||| m) / 2 = n / 2 + m / 2 := by rw [Nat.or_div_two, hrec]
        have hmod : (n ||| m) % 2 = n % 2 + m % 2 := by
          have hor0 : ((n ||| m).testBit 0) = (n.testBit 0 || m.testBit 0) := Nat.testBit_or n m 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hor0
          have h1 : n % 2 < 2 := Nat.mod_lt _ (by decide)
          have h2' : m % 2 < 2 := Nat.mod_lt _ (by decide)
          have h3 : (n ||| m) % 2 < 2 := Nat.mod_lt _ (by decide)
          interval_cases (n % 2) <;> interval_cases (m % 2) <;> interval_cases ((n ||| m) % 2) <;> simp_all
        have hre := (Nat.div_add_mod (n ||| m) 2).symm
        have hnre := (Nat.div_add_mod n 2).symm
        have hmre := (Nat.div_add_mod m 2).symm
        omega
  rw [hor_add _ _ hdisj]

private def mask7 (c0 c1 c2 c3 c4 c5 c6 : Nat) : Nat → Nat
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6

private noncomputable def greedyRun (occ : Nat) (es : List GEdge) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ _ _ _ dp => Nat.blt (potSum16 dp) 66)
    (fun e _ next c0 c1 c2 c3 c4 c5 c6 dp =>
      Bool.rec
        (next c0 c1 c2 c3 c4 c5 c6 dp)
        (Bool.rec
          (Bool.rec
            (Bool.rec
              (Bool.rec
                (Bool.rec
                  (Bool.rec
                    (Bool.rec
                      (next c0 c1 c2 c3 c4 c5 c6 (dp + e.dp))
                      (next c0 c1 c2 c3 c4 c5 (Nat.lor c6 e.vm) dp)
                      (Nat.beq (Nat.land c6 e.vm) 0))
                    (next c0 c1 c2 c3 c4 (Nat.lor c5 e.vm) c6 dp)
                    (Nat.beq (Nat.land c5 e.vm) 0))
                  (next c0 c1 c2 c3 (Nat.lor c4 e.vm) c5 c6 dp)
                  (Nat.beq (Nat.land c4 e.vm) 0))
                (next c0 c1 c2 (Nat.lor c3 e.vm) c4 c5 c6 dp)
                (Nat.beq (Nat.land c3 e.vm) 0))
              (next c0 c1 (Nat.lor c2 e.vm) c3 c4 c5 c6 dp)
              (Nat.beq (Nat.land c2 e.vm) 0))
            (next c0 (Nat.lor c1 e.vm) c2 c3 c4 c5 c6 dp)
            (Nat.beq (Nat.land c1 e.vm) 0))
          (next (Nat.lor c0 e.vm) c1 c2 c3 c4 c5 c6 dp)
          (Nat.beq (Nat.land c0 e.vm) 0))
        (Nat.beq (Nat.land occ e.eb) 0))
    es

private noncomputable def endFast (occ : Nat) (cm : List Nat) : Bool :=
  match cm with
  | [c0, c1, c2, c3, c4, c5, c6] => ORDS.any fun o => greedyRun occ (o.map conv) c0 c1 c2 c3 c4 c5 c6 0
  | _ => false

private def graph66 (occ : Nat) : List Edge :=
  allPairs66.filter fun p => Nat.beq (Nat.land occ (edgeBit66 p.1 p.2)) 0

private theorem graph66_nodup (occ : Nat) : (graph66 occ).Nodup :=
  allPairs66_nodup.filter _

private theorem graph66_ord (occ : Nat) : ∀ p ∈ graph66 occ, p.1 < p.2 ∧ p.2 < 12 :=
  fun p hp => allPairs66_ord p (List.mem_of_mem_filter hp)

private theorem land_lor_zero_of {a b c : Nat} (h1 : Nat.land a c = 0) (h2 : Nat.land b c = 0) :
    Nat.land (Nat.lor a b) c = 0 := by
  change (a ||| b) &&& c = 0
  apply Nat.eq_of_testBit_eq; intro k
  have hk1 : (a &&& c).testBit k = (0 : Nat).testBit k := congrArg (fun n => n.testBit k) h1
  have hk2 : (b &&& c).testBit k = (0 : Nat).testBit k := congrArg (fun n => n.testBit k) h2
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk1 hk2 ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

private theorem land_lor_zero_left {a b c : Nat} (h : Nat.land (Nat.lor a b) c = 0) :
    Nat.land a c = 0 ∧ Nat.land b c = 0 := by
  have h' : (a ||| b) &&& c = 0 := h
  constructor
  · change a &&& c = 0
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h'
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> cases h3 : c.testBit k <;> simp_all
  · change b &&& c = 0
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h'
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> cases h3 : c.testBit k <;> simp_all

private theorem greedyRun_sound (occ : Nat) :
    ∀ (es : List GEdge) (c0 c1 c2 c3 c4 c5 c6 dp : Nat),
      (es.map fun e => (e.u, e.v)).Nodup →
      (∀ e ∈ es, e.u < e.v ∧ e.v < 12 ∧ e.vm = p2 e.u + p2 e.v ∧ e.eb = edgeBit66 e.u e.v ∧ e.dp = p16 e.u + p16 e.v) →
      dp < 16 ^ 12 →
      (∀ w < 12, deg16 dp w + pairDegree ((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)) w ≤ 14) →
      greedyRun occ es c0 c1 c2 c3 c4 c5 c6 dp = true →
      ∃ (a : List Entry) (dpFin : Nat),
        (∀ p ∈ a, p.1 ∈ (es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)) ∧
        (∀ p ∈ a, p.2 < 7) ∧
        (∀ p ∈ a, disjoint (vertices p.1) (mask7 c0 c1 c2 c3 c4 c5 c6 p.2) = true) ∧
        a.Pairwise compatible ∧
        dpFin < 16 ^ 12 ∧
        potSum16 dpFin < 66 ∧
        (∀ w < 12, deg16 dpFin w = deg16 dp w +
          pairDegree (((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)).filter fun p => p ∉ a.map Prod.fst) w) := by
  intro es
  induction es with
  | nil =>
    intro c0 c1 c2 c3 c4 c5 c6 dp _ _ hdp _ h
    exact ⟨[], dp, by simp, by simp, by simp, by simp, hdp, Nat.blt_eq.mp h, fun w _ => by simp [pairDegree]⟩
  | cons e es ih =>
    intro c0 c1 c2 c3 c4 c5 c6 dp hnd hok hdp hdeg h
    obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
    have he := hok e List.mem_cons_self
    have hok' : ∀ e' ∈ es, e'.u < e'.v ∧ e'.v < 12 ∧ e'.vm = p2 e'.u + p2 e'.v ∧ e'.eb = edgeBit66 e'.u e'.v ∧ e'.dp = p16 e'.u + p16 e'.v :=
      fun e' he' => hok e' (List.mem_cons_of_mem _ he')
    have hevm : e.vm = vertices (e.u, e.v) := he.2.2.1.trans (vertices_eq_p2 he.1 he.2.1).symm
    have hpd_cons : ∀ l w, pairDegree ((e.u, e.v) :: l) w =
        pairDegree l w + (if w = e.u then 1 else 0) + (if w = e.v then 1 else 0) := by
      intro l w; unfold pairDegree; simp only [List.filter_cons, incident]
      by_cases hwu : w = e.u
      · subst hwu; simp [Nat.ne_of_lt he.1]
      · by_cases hwv : w = e.v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
    change Bool.rec _ _ (Nat.beq (Nat.land occ e.eb) 0) = true at h
    cases hav : Nat.beq (Nat.land occ e.eb) 0
    · rw [hav] at h; dsimp only at h
      have hf : ((e :: es).filter fun x => Nat.beq (Nat.land occ x.eb) 0) =
          (es.filter fun x => Nat.beq (Nat.land occ x.eb) 0) := by
        simp only [List.filter_cons, hav, Bool.false_eq_true, ↓reduceIte]
      rw [hf] at hdeg ⊢
      exact ih c0 c1 c2 c3 c4 c5 c6 dp hnd' hok' hdp hdeg h
    · rw [hav] at h; dsimp only at h
      have hf : ((e :: es).filter fun x => Nat.beq (Nat.land occ x.eb) 0).map (fun x => (x.u, x.v)) =
          (e.u, e.v) :: ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v)) := by
        simp only [List.filter_cons, hav, ↓reduceIte, List.map_cons]
      rw [hf] at hdeg ⊢
      have hdeg_tail : ∀ w < 12, deg16 dp w + pairDegree ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v)) w ≤ 14 := by
        intro w hw; have := hdeg w hw; rw [hpd_cons] at this; omega
      have stepC (k : Nat) (hk : k < 7) (hland : Nat.land (mask7 c0 c1 c2 c3 c4 c5 c6 k) e.vm = 0)
          (c0' c1' c2' c3' c4' c5' c6' : Nat)
          (hmk : mask7 c0' c1' c2' c3' c4' c5' c6' k = Nat.lor (mask7 c0 c1 c2 c3 c4 c5 c6 k) e.vm)
          (hmj : ∀ j < 7, j ≠ k → mask7 c0' c1' c2' c3' c4' c5' c6' j = mask7 c0 c1 c2 c3 c4 c5 c6 j)
          (hrec : greedyRun occ es c0' c1' c2' c3' c4' c5' c6' dp = true) :
          ∃ (a : List Entry) (dpFin : Nat),
            (∀ p ∈ a, p.1 ∈ (e.u, e.v) :: ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v))) ∧
            (∀ p ∈ a, p.2 < 7) ∧
            (∀ p ∈ a, disjoint (vertices p.1) (mask7 c0 c1 c2 c3 c4 c5 c6 p.2) = true) ∧
            a.Pairwise compatible ∧ dpFin < 16 ^ 12 ∧ potSum16 dpFin < 66 ∧
            (∀ w < 12, deg16 dpFin w = deg16 dp w +
              pairDegree (((e.u, e.v) :: ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v))).filter fun p => p ∉ a.map Prod.fst) w) := by
        obtain ⟨a, dpFin, ham, hac, had, hap, hdpf, hpf, hdg⟩ := ih c0' c1' c2' c3' c4' c5' c6' dp hnd' hok' hdp hdeg_tail hrec
        refine ⟨((e.u, e.v), k) :: a, dpFin, ?_, ?_, ?_, ?_, hdpf, hpf, ?_⟩
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ham p hp)
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact hk
          · exact hac p hp
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · unfold disjoint; rw [← hevm, Nat.and_comm]; exact beq_iff_eq.mpr hland
          · have hdi := had p hp
            by_cases hpk : p.2 = k
            · rw [hpk, hmk] at hdi
              unfold disjoint at hdi ⊢
              rw [Nat.and_comm] at hdi
              have hsp := land_lor_zero_left (beq_iff_eq.mp hdi)
              rw [hpk, Nat.and_comm]; exact beq_iff_eq.mpr hsp.1
            · rwa [hmj p.2 (hac p hp) hpk] at hdi
        · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hap⟩
          have hqne : (e.u, e.v) ≠ q.1 := by
            intro heq
            have hqm := ham q hq
            rw [← heq] at hqm
            obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hqm
            exact hnotmem (List.mem_map.mpr ⟨x, List.mem_of_mem_filter hx, hxe⟩)
          refine ⟨hqne, fun hcol => ?_⟩
          have hdi := had q hq
          rw [← hcol, hmk] at hdi
          unfold disjoint at hdi ⊢
          rw [Nat.and_comm] at hdi
          have hsp := land_lor_zero_left (beq_iff_eq.mp hdi)
          rw [← hevm]; exact beq_iff_eq.mpr hsp.2
        · intro w hw
          have hfilt : (((e.u, e.v) :: ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v))).filter
              fun p => p ∉ (((e.u, e.v), k) :: a).map Prod.fst) =
              (((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v)).filter fun p => p ∉ a.map Prod.fst) := by
            simp only [List.map_cons, List.filter_cons, List.mem_cons, true_or, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            apply List.filter_congr
            intro p hp
            have hne : p ≠ (e.u, e.v) := fun heq => by
              subst heq
              obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hp
              exact hnotmem (List.mem_map.mpr ⟨x, List.mem_of_mem_filter hx, hxe⟩)
            simp [hne]
          rw [hfilt]; exact hdg w hw
      -- Peel the 7 color branches + fallback
      cases h0 : Nat.beq (Nat.land c0 e.vm) 0
      · rw [h0] at h; dsimp only at h
        cases h1 : Nat.beq (Nat.land c1 e.vm) 0
        · rw [h1] at h; dsimp only at h
          cases h2 : Nat.beq (Nat.land c2 e.vm) 0
          · rw [h2] at h; dsimp only at h
            cases h3 : Nat.beq (Nat.land c3 e.vm) 0
            · rw [h3] at h; dsimp only at h
              cases h4 : Nat.beq (Nat.land c4 e.vm) 0
              · rw [h4] at h; dsimp only at h
                cases h5 : Nat.beq (Nat.land c5 e.vm) 0
                · rw [h5] at h; dsimp only at h
                  cases h6 : Nat.beq (Nat.land c6 e.vm) 0
                  · rw [h6] at h; dsimp only at h
                    have hu12 : e.u < 12 := by omega
                    have hv12 : e.v < 12 := he.2.1
                    have hdu : deg16 dp e.u < 14 := by have := hdeg e.u hu12; rw [hpd_cons] at this; simp at this; omega
                    have hdv : deg16 dp e.v < 14 := by have := hdeg e.v hv12; rw [hpd_cons] at this; simp [Nat.ne_of_gt he.1] at this; omega
                    have hdu1 : deg16 (dp + p16 e.u) e.v < 15 := by
                      rw [deg16_add_p16 hu12 hv12 (by omega)]; simp [Nat.ne_of_gt he.1]; omega
                    have hdp_eq : dp + e.dp = dp + p16 e.u + p16 e.v := by rw [he.2.2.2.2, Nat.add_assoc]
                    have hdeg' : ∀ w < 12, deg16 (dp + e.dp) w = deg16 dp w + (if w = e.u then 1 else 0) + (if w = e.v then 1 else 0) := by
                      intro w hw
                      rw [hdp_eq, deg16_add_p16 hv12 hw hdu1, deg16_add_p16 hu12 hw (by omega)]
                    have hdp_lt : dp + e.dp < 16 ^ 12 := by
                      have hle_sum : ∀ m : Nat, m < 16 ^ 12 → (∀ w < 12, deg16 m w < 15) → m + p16 e.u < 16 ^ 12 := by
                        intro m hm hdm
                        have hsub : m / 16 ^ e.u % 16 < 15 := by have := hdm e.u hu12; unfold deg16 at this; rwa [p16_eq hu12] at this
                        have h12 : 16 ^ 12 = 16 ^ (11 - e.u) * (16 * 16 ^ e.u) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                        have h1 : m % (16 * 16 ^ e.u) + 16 ^ e.u < 16 * 16 ^ e.u := by
                          have hdiv1 : m % (16 * 16 ^ e.u) / 16 ^ e.u = m / 16 ^ e.u % 16 := Nat.mod_mul_left_div_self _ _ _
                          have hmod1 := Nat.mod_lt (m % (16 * 16 ^ e.u)) (Nat.pow_pos (by decide : 0 < 16) (n := e.u))
                          have hre := (Nat.div_add_mod (m % (16 * 16 ^ e.u)) (16 ^ e.u)).symm
                          rw [hdiv1] at hre
                          have hpow_pos : 0 < 16 ^ e.u := Nat.pow_pos (by decide)
                          have hbound : 16 ^ e.u * (m / 16 ^ e.u % 16) + m % (16 * 16 ^ e.u) % 16 ^ e.u + 16 ^ e.u < 16 * 16 ^ e.u := by
                            have : 16 ^ e.u * (m / 16 ^ e.u % 16) + 16 ^ e.u + 16 ^ e.u ≤ 16 * 16 ^ e.u := by
                              calc 16 ^ e.u * (m / 16 ^ e.u % 16) + 16 ^ e.u + 16 ^ e.u
                                  = (m / 16 ^ e.u % 16 + 2) * 16 ^ e.u := by ring
                                _ ≤ 16 * 16 ^ e.u := Nat.mul_le_mul_right _ (by omega)
                            omega
                          omega
                        have hq : m / (16 * 16 ^ e.u) < 16 ^ (11 - e.u) := by
                          rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))), ← h12]; exact hm
                        have hre2 := (Nat.div_add_mod m (16 * 16 ^ e.u)).symm
                        rw [p16_eq hu12]
                        calc m + 16 ^ e.u = (16 * 16 ^ e.u) * (m / (16 * 16 ^ e.u)) + (m % (16 * 16 ^ e.u) + 16 ^ e.u) := by omega
                          _ < (16 * 16 ^ e.u) * (m / (16 * 16 ^ e.u)) + (16 * 16 ^ e.u) := Nat.add_lt_add_left h1 _
                          _ = (m / (16 * 16 ^ e.u) + 1) * (16 * 16 ^ e.u) := by ring
                          _ ≤ 16 ^ (11 - e.u) * (16 * 16 ^ e.u) := Nat.mul_le_mul_right _ hq
                          _ = 16 ^ 12 := h12.symm
                      have hdp1 : dp + p16 e.u < 16 ^ 12 := hle_sum dp hdp (fun w hw => by have := hdeg w hw; omega)
                      have hsubv : (dp + p16 e.u) / 16 ^ e.v % 16 < 15 := by
                        have := hdu1; unfold deg16 at this; rwa [p16_eq hv12] at this
                      have h12v : 16 ^ 12 = 16 ^ (11 - e.v) * (16 * 16 ^ e.v) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                      have h1v : (dp + p16 e.u) % (16 * 16 ^ e.v) + 16 ^ e.v < 16 * 16 ^ e.v := by
                        have hdiv1 : (dp + p16 e.u) % (16 * 16 ^ e.v) / 16 ^ e.v = (dp + p16 e.u) / 16 ^ e.v % 16 := Nat.mod_mul_left_div_self _ _ _
                        have hmod1 := Nat.mod_lt ((dp + p16 e.u) % (16 * 16 ^ e.v)) (Nat.pow_pos (by decide : 0 < 16) (n := e.v))
                        have hre := (Nat.div_add_mod ((dp + p16 e.u) % (16 * 16 ^ e.v)) (16 ^ e.v)).symm
                        rw [hdiv1] at hre
                        have : 16 ^ e.v * ((dp + p16 e.u) / 16 ^ e.v % 16) + 16 ^ e.v + 16 ^ e.v ≤ 16 * 16 ^ e.v := by
                          calc 16 ^ e.v * ((dp + p16 e.u) / 16 ^ e.v % 16) + 16 ^ e.v + 16 ^ e.v
                              = ((dp + p16 e.u) / 16 ^ e.v % 16 + 2) * 16 ^ e.v := by ring
                            _ ≤ 16 * 16 ^ e.v := Nat.mul_le_mul_right _ (by omega)
                        omega
                      have hqv : (dp + p16 e.u) / (16 * 16 ^ e.v) < 16 ^ (11 - e.v) := by
                        rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))), ← h12v]; exact hdp1
                      have hre2 := (Nat.div_add_mod (dp + p16 e.u) (16 * 16 ^ e.v)).symm
                      rw [hdp_eq, p16_eq hv12]
                      calc dp + p16 e.u + 16 ^ e.v
                          = (16 * 16 ^ e.v) * ((dp + p16 e.u) / (16 * 16 ^ e.v)) + ((dp + p16 e.u) % (16 * 16 ^ e.v) + 16 ^ e.v) := by omega
                        _ < (16 * 16 ^ e.v) * ((dp + p16 e.u) / (16 * 16 ^ e.v)) + (16 * 16 ^ e.v) := Nat.add_lt_add_left h1v _
                        _ = ((dp + p16 e.u) / (16 * 16 ^ e.v) + 1) * (16 * 16 ^ e.v) := by ring
                        _ ≤ 16 ^ (11 - e.v) * (16 * 16 ^ e.v) := Nat.mul_le_mul_right _ hqv
                        _ = 16 ^ 12 := h12v.symm
                    have hdeg_next : ∀ w < 12, deg16 (dp + e.dp) w + pairDegree ((es.filter fun x => Nat.beq (Nat.land occ x.eb) 0).map fun x => (x.u, x.v)) w ≤ 14 := by
                      intro w hw; rw [hdeg' w hw]; have := hdeg w hw; rw [hpd_cons] at this; omega
                    obtain ⟨a, dpFin, ham, hac, had, hap, hdpf, hpf, hdg⟩ := ih c0 c1 c2 c3 c4 c5 c6 (dp + e.dp) hnd' hok' hdp_lt hdeg_next h
                    refine ⟨a, dpFin, fun p hp => List.mem_cons_of_mem _ (ham p hp), hac, had, hap, hdpf, hpf, fun w hw => ?_⟩
                    have he_not : (e.u, e.v) ∉ a.map Prod.fst := by
                      intro hm
                      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
                      have hpm := ham p hp; rw [hpe] at hpm
                      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hpm
                      exact hnotmem (List.mem_map.mpr ⟨x, List.mem_of_mem_filter hx, hxe⟩)
                    rw [List.filter_cons_of_pos (by simp [he_not]), hpd_cons, hdg w hw, hdeg' w hw]; omega
                  · rw [h6] at h; dsimp only at h
                    exact stepC 6 (by decide) (Nat.beq_eq.mp h6) c0 c1 c2 c3 c4 c5 (Nat.lor c6 e.vm) rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
                · rw [h5] at h; dsimp only at h
                  exact stepC 5 (by decide) (Nat.beq_eq.mp h5) c0 c1 c2 c3 c4 (Nat.lor c5 e.vm) c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
              · rw [h4] at h; dsimp only at h
                exact stepC 4 (by decide) (Nat.beq_eq.mp h4) c0 c1 c2 c3 (Nat.lor c4 e.vm) c5 c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
            · rw [h3] at h; dsimp only at h
              exact stepC 3 (by decide) (Nat.beq_eq.mp h3) c0 c1 c2 (Nat.lor c3 e.vm) c4 c5 c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
          · rw [h2] at h; dsimp only at h
            exact stepC 2 (by decide) (Nat.beq_eq.mp h2) c0 c1 (Nat.lor c2 e.vm) c3 c4 c5 c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
        · rw [h1] at h; dsimp only at h
          exact stepC 1 (by decide) (Nat.beq_eq.mp h1) c0 (Nat.lor c1 e.vm) c2 c3 c4 c5 c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h
      · rw [h0] at h; dsimp only at h
        exact stepC 0 (by decide) (Nat.beq_eq.mp h0) (Nat.lor c0 e.vm) c1 c2 c3 c4 c5 c6 rfl (fun j hj hne => by interval_cases j <;> first | omega | rfl) h

private theorem pairDegree_perm {l1 l2 : List Edge} (h : l1.Perm l2) (w : Nat) :
    pairDegree l1 w = pairDegree l2 w := by
  unfold pairDegree
  exact (h.filter (incident w)).length_eq

private theorem greedyRun_witness {occ : Nat} {es : List GEdge} (hes : ordOk es = true)
    {c0 c1 c2 c3 c4 c5 c6 : Nat} {cm : List Nat} (hcm : cm.length = 7)
    (perm : Fin 7 → Fin 7) (hperm_inj : Function.Injective perm)
    (hmap : ∀ j : Fin 7, mask7 c0 c1 c2 c3 c4 c5 c6 j.val = cm[(perm j).val]!)
    (hrun : greedyRun occ es c0 c1 c2 c3 c4 c5 c6 0 = true) :
    ∃ w : Witness ⟨cm.toArray, graph66 occ, 7⟩, potential (residual ⟨cm.toArray, graph66 occ, 7⟩ w.assignment) < 66 := by
  unfold ordOk at hes
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hes
  have hnd : (es.map fun e => (e.u, e.v)).Nodup := hes.1.1
  have hmem_all : ∀ p ∈ allPairs66, p ∈ es.map (fun e => (e.u, e.v)) := hes.1.2
  have hok : ∀ e ∈ es, e.u < e.v ∧ e.v < 12 ∧ e.vm = p2 e.u + p2 e.v ∧ e.eb = edgeBit66 e.u e.v ∧ e.dp = p16 e.u + p16 e.v := by
    intro e he; have := hes.2 e he; simp only [beq_iff_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hperm_all : (es.map fun e => (e.u, e.v)).Perm allPairs66 := by
    rw [List.perm_ext_iff_of_nodup hnd allPairs66_nodup]
    intro p; constructor
    · intro hp; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have := hok e he; exact allPairs66_mem this.1 this.2.1
    · exact hmem_all p
  have hfilt_eq : ((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)) =
      (es.map fun e => (e.u, e.v)).filter fun p => Nat.beq (Nat.land occ (edgeBit66 p.1 p.2)) 0 := by
    clear hes hperm_all hmem_all hnd hrun
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he := hok e List.mem_cons_self
      have hok' : ∀ e' ∈ es, e'.u < e'.v ∧ e'.v < 12 ∧ e'.vm = p2 e'.u + p2 e'.v ∧ e'.eb = edgeBit66 e'.u e'.v ∧ e'.dp = p16 e'.u + p16 e'.v :=
        fun e' he' => hok e' (List.mem_cons_of_mem _ he')
      simp only [List.filter_cons, List.map_cons, he.2.2.2.1]
      cases hc : Nat.beq (Nat.land occ (edgeBit66 e.u e.v)) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hok'
      · simp only [↓reduceIte, List.map_cons]; exact congrArg ((e.u, e.v) :: ·) (ih hok')
  have hperm_g : ((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)).Perm (graph66 occ) := by
    rw [hfilt_eq]; exact hperm_all.filter _
  have hdeg0 : ∀ w < 12, deg16 0 w + pairDegree ((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)) w ≤ 14 := by
    intro w hw
    have hd0 : deg16 0 w = 0 := by simp [deg16]
    rw [hd0, Nat.zero_add, pairDegree_perm hperm_g]
    have hle : pairDegree (graph66 occ) w ≤ pairDegree allPairs66 w := by
      unfold pairDegree graph66
      rw [List.filter_filter]
      have hsub : List.Sublist (allPairs66.filter fun x => incident w x && Nat.beq (Nat.land occ (edgeBit66 x.1 x.2)) 0)
          (allPairs66.filter (incident w)) := by
        clear * -
        induction allPairs66 with
        | nil => exact List.Sublist.slnil
        | cons p ps ih =>
          simp only [List.filter_cons]
          cases hinc : incident w p
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
          · cases hnb : Nat.beq (Nat.land occ (edgeBit66 p.1 p.2)) 0
            · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]; exact List.Sublist.cons _ ih
            · simp only [Bool.true_and, ↓reduceIte]; exact List.Sublist.cons₂ _ ih
      exact hsub.length_le
    have hall : pairDegree allPairs66 w ≤ 11 := by interval_cases w <;> decide
    omega
  obtain ⟨a, dpFin, ham, hac, had, hap, hdpf, hpf, hdg⟩ :=
    greedyRun_sound occ es c0 c1 c2 c3 c4 c5 c6 0 hnd hok (by decide) hdeg0 hrun
  let mapCol (k : Nat) : Nat := if h : k < 7 then (perm ⟨k, h⟩).val else 0
  let b : List Entry := a.map fun p => (p.1, mapCol p.2)
  have hbfst : b.map Prod.fst = a.map Prod.fst := by simp [b, List.map_map]
  let c : Case := ⟨cm.toArray, graph66 occ, 7⟩
  have hres_perm : (C00TwoOnlyBundle_EightPotentialKernel.residual c b).Perm (((es.filter fun e => Nat.beq (Nat.land occ e.eb) 0).map fun e => (e.u, e.v)).filter fun p => p ∉ a.map Prod.fst) := by
    unfold C00TwoOnlyBundle_EightPotentialKernel.residual
    dsimp only [c]; rw [hbfst]
    exact hperm_g.symm.filter _
  have hpot : potential (C00TwoOnlyBundle_EightPotentialKernel.residual c b) = potSum16 dpFin := by
    rw [potSum16_eq hdpf]
    unfold potential
    congr 1
    apply List.map_congr_left
    intro w hw
    have hw12 : w < 12 := List.mem_range.mp hw
    have hd0 : deg16 0 w = 0 := by simp [deg16]
    have hdw := hdg w hw12
    rw [hd0, Nat.zero_add, ← pairDegree_perm hres_perm] at hdw
    rw [hdw]
  refine ⟨⟨b, ?_, ?_, ?_, ?_, by rw [hpot]; omega⟩, by rw [hpot]; omega⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hperm_g.mem_iff.mp (ham q hq)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [mapCol, dif_pos (hac q hq)]; exact (perm ⟨q.2, hac q hq⟩).isLt
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq7 := hac q hq
    have hpi : (perm ⟨q.2, hq7⟩).val < 7 := (perm ⟨q.2, hq7⟩).isLt
    have hne7 : ((perm ⟨q.2, hq7⟩).val == 7) = false := beq_eq_false_iff_ne.mpr (by omega)
    unfold allowed
    simp only [c, mapCol, dif_pos hq7, hne7, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
    have hget : cm.toArray[(perm ⟨q.2, hq7⟩).val]! = cm[(perm ⟨q.2, hq7⟩).val]! := by
      simp [Array.getElem!_eq_getD, List.getElem!_eq_getElem?_getD, hcm, hpi]
    rw [hget, ← hmap ⟨q.2, hq7⟩]
    exact had q hq
  · rw [List.pairwise_map]
    refine hap.imp_of_mem fun {p1 p2} hp1 hp2 hcp => ?_
    refine ⟨hcp.1, fun hcol => hcp.2 ?_⟩
    simp only [mapCol, dif_pos (hac p1 hp1), dif_pos (hac p2 hp2)] at hcol
    exact congrArg Fin.val (hperm_inj (Fin.ext hcol))

theorem endFast_witness {occ : Nat} {cm : List Nat} (hcm : cm.length = 7)
    (h : endFast occ cm = true) :
    ∃ w : Witness ⟨cm.toArray, graph66 occ, 7⟩, potential (residual ⟨cm.toArray, graph66 occ, 7⟩ w.assignment) < 66 := by
  match cm with
  | [c0, c1, c2, c3, c4, c5, c6] =>
    obtain ⟨o, ho, hr⟩ := List.any_eq_true.mp h
    exact greedyRun_witness (List.all_eq_true.mp ords_ok o ho) hcm (fun j => j) (fun _ _ h => h)
      (fun j => by fin_cases j <;> rfl) hr
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | _::_::_::_::_::_::_::_::_ =>
    simp at hcm

-- Fast tree search with forceN + forceList + 3-level slicing (i0, i1, p)
private def txVm : Nat := 2051
private def txEm : Nat := 1049601
private def txStay : Nat := 1021

private def frameVm (mode : Nat) : Nat :=
  if mode == 0 then 0 else if mode == 1 then 60 else 29

private def frameEm (mode : Nat) : Nat :=
  if mode == 0 then 0 else if mode == 1 then 278113812480 else 1080033294

private def frameStay (mode : Nat) : Nat :=
  if mode == 0 then 1023 else if mode == 1 then 989 else 1004

private def initEm (mode : Nat) : Nat := txEm ||| frameEm mode
private def initSm (mode : Nat) : Nat := txStay &&& frameStay mode

private theorem tx_consts_ok :
    txVm = (block [0, 1, 11]).vertices ∧ txEm = emOfVm txVm ∧ txStay = stayOfVm txVm := by
  decide

private theorem frame_consts_ok {mode : Nat} (hm : mode ≤ 2) :
    frameVm mode = (frame mode).vertices ∧
    frameEm mode = emOfVm (frameVm mode) ∧
    frameStay mode = stayOfVm (frameVm mode) := by
  interval_cases mode <;> decide

private noncomputable def forceList {α : Type} (l : List α) (k : List α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x xs _ => k (x :: xs)) l

private theorem forceList_eq {α : Type} (l : List α) (k : List α → Bool) : forceList l k = k l := by
  cases l <;> rfl

private noncomputable def allHits (vm : Nat) (ss : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun s _ next => Bool.rec next false (Nat.beq (Nat.land vm s) 0)) ss

private theorem allHits_iff (vm : Nat) (ss : List Nat) :
    allHits vm ss = true ↔ ∀ s ∈ ss, Nat.land vm s ≠ 0 := by
  induction ss with
  | nil => simp [allHits]
  | cons s ss ih =>
    change Bool.rec (allHits vm ss) false (Nat.beq (Nat.land vm s) 0) = true ↔ _
    cases h : Nat.beq (Nat.land vm s) 0
    · simp only [ih, List.mem_cons, forall_eq_or_imp]
      have hne : Nat.land vm s ≠ 0 := by intro hz; rw [hz] at h; simp at h
      exact ⟨fun hall => ⟨hne, hall⟩, fun hall => hall.2⟩
    · simp only [Bool.false_eq_true, false_iff, not_forall, List.mem_cons]
      exact ⟨s, Or.inl rfl, not_not.mpr (Nat.beq_eq.mp h)⟩

private noncomputable def filterR (remQ em : Nat) (rs : List RowF) : List RowF :=
  List.rec (motive := fun _ => List RowF) []
    (fun r _ next => Bool.rec (motive := fun _ => List RowF) next (r :: next) (Nat.ble r.q remQ && Nat.beq (Nat.land em r.em) 0)) rs

private theorem filterR_cons (remQ em : Nat) (x : RowF) (xs : List RowF) :
    filterR remQ em (x :: xs) =
      Bool.rec (motive := fun _ => List RowF) (filterR remQ em xs) (x :: filterR remQ em xs)
        (Nat.ble x.q remQ && Nat.beq (Nat.land em x.em) 0) := rfl

private theorem mem_filterR {remQ em : Nat} {rs : List RowF} {r : RowF} :
    r ∈ filterR remQ em rs ↔ r ∈ rs ∧ r.q ≤ remQ ∧ Nat.land em r.em = 0 := by
  induction rs with
  | nil => simp [filterR]
  | cons x xs ih =>
    rw [filterR_cons]
    cases h : (Nat.ble x.q remQ && Nat.beq (Nat.land em x.em) 0)
    · dsimp only
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨hx, hq, he⟩; exact ⟨Or.inr hx, hq, he⟩
      · rintro ⟨rfl | hx, hq, he⟩
        · exfalso
          have ht : (Nat.ble r.q remQ && Nat.beq (Nat.land em r.em) 0) = true := by
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]; exact ⟨hq, he⟩
          rw [ht] at h; exact Bool.noConfusion h
        · exact ⟨hx, hq, he⟩
    · dsimp only
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hq, he⟩)
        · exact ⟨Or.inl rfl, h.1, h.2⟩
        · exact ⟨Or.inr hx, hq, he⟩
      · rintro ⟨rfl | hx, hq, he⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hq, he⟩

private theorem filterR_sublist (remQ em : Nat) (rs : List RowF) : List.Sublist (filterR remQ em rs) rs := by
  induction rs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [filterR_cons]
    cases (Nat.ble x.q remQ && Nat.beq (Nat.land em x.em) 0)
    · exact .cons x ih
    · exact .cons₂ x ih

-- Packed greedy: lane w (13 bits) of F holds the free colours of vertex w, newest colour in bit 6
private noncomputable def potR (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun d acc => Nat.ble (Nat.add acc (Nat.mul d d)) 65)
    (fun _ next d acc => forceN (Nat.mod d 16) fun x => forceN (Nat.div d 16) fun d' =>
      forceN (Nat.add acc (Nat.mul x x)) fun acc' => next d' acc') n

private noncomputable def pkRun (occ : Nat) (es : List PEdge) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ dp => potR 11 dp 0)
    (fun e _ next F dp => Bool.rec (next F dp)
      (forceN (Nat.land (Nat.shiftRight F e.su) (Nat.land (Nat.shiftRight F e.sv) 127)) fun f =>
        Bool.rec (forceN (Nat.xor F (Nat.shiftLeft e.mm (Nat.log2 f))) fun F' => next F' dp)
          (forceN (Nat.add dp e.dp) fun dp' => next F dp') (Nat.beq f 0))
      (Nat.beq (Nat.land occ e.eb) 0)) es

private def LL : Nat := 11151733894906779683522195341810241573494785

private noncomputable def spr (x : Nat) : Nat :=
  Nat.land (Nat.mul (Nat.land x 4095) 5445847423328601499764522166702896582657) 11151733894906779683522195341810241573494785

private noncomputable def pkF (c1 c2 c3 c4 c5 c6 : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor (Nat.xor (Nat.xor (Nat.xor 1416270204653161019807318808409900679833837695 (Nat.shiftLeft (spr c6) 0)) (Nat.shiftLeft (spr c5) 1))
    (Nat.shiftLeft (spr c4) 2)) (Nat.shiftLeft (spr c3) 3)) (Nat.shiftLeft (spr c2) 4)) (Nat.shiftLeft (spr c1) 5)

private theorem potR_succ (n d acc : Nat) : potR (n + 1) d acc = potR n (d / 16) (acc + d % 16 * (d % 16)) := by
  change forceN (d % 16) (fun x => forceN (d / 16) fun d' => forceN (acc + x * x) fun acc' => potR n d' acc') = _
  simp only [forceN_eq]

private theorem potR_eq (d : Nat) : potR 11 d 0 = Nat.blt (potSum16 d) 66 := by
  rw [potR_succ 10, potR_succ 9, potR_succ 8, potR_succ 7, potR_succ 6, potR_succ 5, potR_succ 4, potR_succ 3,
    potR_succ 2, potR_succ 1, potR_succ 0]
  unfold potSum16
  dsimp only
  rw [Nat.zero_add]
  rfl

private def repR : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ 12 * repR n + 1

private theorem repR_bit {x : Nat} (hx : x < 2 ^ 12) (n k : Nat) (hk : k < 12 * n) :
    (x * repR n).testBit k = x.testBit (k % 12) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have h : x * repR (n + 1) = 2 ^ 12 * (x * repR n) + x := by
      simp only [repR]; ring
    rw [h, Nat.testBit_two_pow_mul_add _ hx]
    by_cases hk' : k < 12
    · rw [if_pos hk', Nat.mod_eq_of_lt hk']
    · rw [if_neg hk', ih _ (by omega)]
      congr 1; omega

private theorem LL_one : ∀ w < 12, LL.testBit (13 * w) = true := by decide +kernel
private theorem LL_zero : ∀ w < 12, ∀ j < 7, ∀ s < 7, j ≠ s → s ≤ 13 * w + j → LL.testBit (13 * w + j - s) = false := by
  decide +kernel
private theorem FF_one : ∀ w < 12, ∀ j < 7, Nat.testBit 1416270204653161019807318808409900679833837695 (13 * w + j) = true := by decide +kernel

private theorem spr_shift (x : Nat) {w j s : Nat} (hw : w < 12) (hj : j < 7) (hs : s < 7) :
    (Nat.shiftLeft (spr x) s).testBit (13 * w + j) = (decide (j = s) && x.testBit w) := by
  have h1 : spr x = (x &&& 4095) * repR 12 &&& LL := rfl
  change (spr x <<< s).testBit _ = _
  rw [Nat.testBit_shiftLeft, h1, Nat.testBit_and]
  by_cases hjs : j = s
  · subst hjs
    have h2 : 13 * w + j - j = 13 * w := by omega
    have h3 : x &&& 4095 < 2 ^ 12 := lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [h2, LL_one w hw, repR_bit h3 12 _ (by omega), Nat.testBit_and]
    have h4 : 13 * w % 12 = w := by omega
    have h5 : Nat.testBit 4095 w = true := by
      have : ∀ w < 12, Nat.testBit 4095 w = true := by decide
      exact this w hw
    rw [h4, h5]; simp
  · by_cases hle : s ≤ 13 * w + j
    · rw [LL_zero w hw j hj s hs hjs hle]; simp [hjs]
    · simp [hjs, hle]

private def PInv (F : Nat) (m : Nat → Nat) : Prop :=
  ∀ w < 12, ∀ j < 7, F.testBit (13 * w + j) = !(m (6 - j)).testBit w

private theorem PInv_init (c0 c1 c2 c3 c4 c5 c6 : Nat) :
    PInv (Nat.xor (pkF c1 c2 c3 c4 c5 c6) (Nat.shiftLeft (spr c0) 6)) (mask7 c0 c1 c2 c3 c4 c5 c6) := by
  intro w hw j hj
  unfold pkF
  have hx : ∀ a b k : Nat, (Nat.xor a b).testBit k = (a.testBit k ^^ b.testBit k) := fun a b k => Nat.testBit_xor a b k
  rw [hx, hx, hx, hx, hx, hx, hx, FF_one w hw j hj, spr_shift _ hw hj (by omega), spr_shift _ hw hj (by omega),
    spr_shift _ hw hj (by omega), spr_shift _ hw hj (by omega), spr_shift _ hw hj (by omega),
    spr_shift _ hw hj (by omega), spr_shift _ hw hj (by omega)]
  interval_cases j <;> simp [mask7]

private theorem pair_bit (a b w : Nat) : (Nat.lor (2 ^ a) (2 ^ b)).testBit w = (decide (a = w) || decide (b = w)) := by
  change (2 ^ a ||| 2 ^ b).testBit w = _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]

private theorem pair_land (m a b : Nat) :
    Nat.beq (Nat.land m (Nat.lor (2 ^ a) (2 ^ b))) 0 = (!m.testBit a && !m.testBit b) := by
  have hb : ∀ k, (Nat.land m (Nat.lor (2 ^ a) (2 ^ b))).testBit k = (m.testBit k && (decide (a = k) || decide (b = k))) := by
    intro k
    rw [← pair_bit]; exact Nat.testBit_and m _ k
  rw [Bool.eq_iff_iff, Nat.beq_eq]
  constructor
  · intro h
    have ha := hb a; have hb' := hb b
    rw [h] at ha hb'
    simp at ha hb'
    simp [ha, hb']
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    apply Nat.eq_of_testBit_eq; intro k
    rw [hb, Nat.zero_testBit]
    by_cases h1 : a = k
    · subst h1; simp [h.1]
    · by_cases h2 : b = k
      · subst h2; simp [h.2]
      · simp [h1, h2]

private theorem PInv_free {F : Nat} {m : Nat → Nat} (h : PInv F m) {u v : Nat} (hu : u < 12) (hv : v < 12) (j : Nat) :
    (Nat.land (Nat.shiftRight F (13 * u)) (Nat.land (Nat.shiftRight F (13 * v)) 127)).testBit j =
      (decide (j < 7) && Nat.beq (Nat.land (m (6 - j)) (Nat.lor (2 ^ u) (2 ^ v))) 0) := by
  change ((F >>> (13 * u)) &&& ((F >>> (13 * v)) &&& 127)).testBit j = _
  have h127 : Nat.testBit 127 j = decide (j < 7) := by
    have : (127 : Nat) = 2 ^ 7 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, h127, pair_land]
  by_cases hj : j < 7
  · rw [h u hu j hj, h v hv j hj]; simp [hj]
  · simp [hj]

private theorem PInv_step {F : Nat} {m m' : Nat → Nat} (h : PInv F m) {u v c : Nat} (hc : c < 7)
    (hfree : Nat.beq (Nat.land (m (6 - c)) (Nat.lor (2 ^ u) (2 ^ v))) 0 = true)
    (hmc : m' (6 - c) = Nat.lor (m (6 - c)) (Nat.lor (2 ^ u) (2 ^ v)))
    (hmo : ∀ j < 7, j ≠ c → m' (6 - j) = m (6 - j)) :
    PInv (Nat.xor F (Nat.shiftLeft (Nat.lor (2 ^ (13 * u)) (2 ^ (13 * v))) c)) m' := by
  intro w hw j hj
  have hx : ∀ a b k : Nat, (Nat.xor a b).testBit k = (a.testBit k ^^ b.testBit k) := fun a b k => Nat.testBit_xor a b k
  have hs : (Nat.shiftLeft (Nat.lor (2 ^ (13 * u)) (2 ^ (13 * v))) c).testBit (13 * w + j) =
      (decide (j = c) && (decide (u = w) || decide (v = w))) := by
    change (Nat.lor (2 ^ (13 * u)) (2 ^ (13 * v)) <<< c).testBit _ = _
    rw [Nat.testBit_shiftLeft, pair_bit, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [hx, hs, h w hw j hj]
  by_cases hjc : j = c
  · subst hjc
    rw [pair_land, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hfree
    have hl : (Nat.lor (m (6 - j)) (Nat.lor (2 ^ u) (2 ^ v))).testBit w =
        ((m (6 - j)).testBit w || (decide (u = w) || decide (v = w))) := by
      rw [← pair_bit]; exact Nat.testBit_or _ _ _
    rw [hmc, hl]
    by_cases h1 : u = w
    · subst h1; simp [hfree.1]
    · by_cases h2 : v = w
      · subst h2; simp [hfree.2]
      · simp [h1, h2]
  · rw [hmo j hj hjc]; simp [hjc]

private theorem pkRun_cons (occ : Nat) (e : PEdge) (es : List PEdge) (F dp : Nat) :
    pkRun occ (e :: es) F dp = Bool.rec (pkRun occ es F dp)
      (Bool.rec (pkRun occ es (Nat.xor F (Nat.shiftLeft e.mm (Nat.log2 (Nat.land (Nat.shiftRight F e.su) (Nat.land (Nat.shiftRight F e.sv) 127))))) dp)
        (pkRun occ es F (dp + e.dp)) (Nat.beq (Nat.land (Nat.shiftRight F e.su) (Nat.land (Nat.shiftRight F e.sv) 127)) 0))
      (Nat.beq (Nat.land occ e.eb) 0) := by
  change (Bool.rec (motive := fun _ => Bool) (pkRun occ es F dp)
      (forceN (Nat.land (Nat.shiftRight F e.su) (Nat.land (Nat.shiftRight F e.sv) 127)) fun f =>
        Bool.rec (motive := fun _ => Bool) (forceN (Nat.xor F (Nat.shiftLeft e.mm (Nat.log2 f))) fun F' => pkRun occ es F' dp)
          (forceN (Nat.add dp e.dp) fun dp' => pkRun occ es F dp') (Nat.beq f 0))
      (Nat.beq (Nat.land occ e.eb) 0) : Bool) = _
  simp only [forceN_eq]; rfl

private theorem pOk_spec {e : PEdge} (h : pOk e = true) : ∃ u v, u < 12 ∧ v < 12 ∧ e.su = 13 * u ∧ e.sv = 13 * v ∧
    e.mm = Nat.lor (2 ^ (13 * u)) (2 ^ (13 * v)) ∧ (conv e).vm = Nat.lor (2 ^ u) (2 ^ v) := by
  unfold pOk at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e1 : 13 * (e.su / 13) = e.su := by omega
  have e2 : 13 * (e.sv / 13) = e.sv := by omega
  exact ⟨e.su / 13, e.sv / 13, by omega, by omega, e1.symm, e2.symm, by rw [e1, e2]; exact h5, rfl⟩

private theorem pkRun_sim {occ : Nat} {es : List PEdge} (hes : es.all pOk = true) :
    ∀ (F c0 c1 c2 c3 c4 c5 c6 dp : Nat), PInv F (mask7 c0 c1 c2 c3 c4 c5 c6) →
      pkRun occ es F dp = greedyRun occ (es.map conv) c0 c1 c2 c3 c4 c5 c6 dp := by
  induction es with
  | nil => intro F c0 c1 c2 c3 c4 c5 c6 dp _; exact potR_eq dp
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at hes
    have ih := ih hes.2
    intro F c0 c1 c2 c3 c4 c5 c6 dp hI
    obtain ⟨u, v, hu, hv, h1, h2, h3, h4⟩ := pOk_spec hes.1
    rw [pkRun_cons, h1, h2, h3]
    have hfr := PInv_free hI hu hv
    generalize hf : Nat.land (Nat.shiftRight F (13 * u)) (Nat.land (Nat.shiftRight F (13 * v)) 127) = f at hfr ⊢
    rw [List.map_cons]
    unfold greedyRun
    dsimp only
    rw [h4]
    have heb : (conv e).eb = e.eb := rfl
    have hdp : (conv e).dp = e.dp := rfl
    rw [heb, hdp]
    cases Nat.beq (Nat.land occ e.eb) 0
    · exact ih _ _ _ _ _ _ _ _ _ hI
    dsimp only
    have b0 := hfr 6; have b1 := hfr 5; have b2 := hfr 4; have b3 := hfr 3
    have b4 := hfr 2; have b5 := hfr 1; have b6 := hfr 0
    simp only [show (6:Nat) < 7 by decide, show (5:Nat) < 7 by decide, show (4:Nat) < 7 by decide,
      show (3:Nat) < 7 by decide, show (2:Nat) < 7 by decide, show (1:Nat) < 7 by decide, show (0:Nat) < 7 by decide,
      decide_true, Bool.true_and, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, mask7] at b0 b1 b2 b3 b4 b5 b6
    rw [← b0, ← b1, ← b2, ← b3, ← b4, ← b5, ← b6]
    by_cases hz : f = 0
    · subst hz
      simp only [Nat.zero_testBit, Nat.beq_refl]
      exact ih _ _ _ _ _ _ _ _ _ hI
    · have hbz : Nat.beq f 0 = false := by
        cases hb : Nat.beq f 0
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) hz
      rw [hbz]; dsimp only
      have ht : f.testBit (Nat.log2 f) = true := Nat.testBit_log2 hz
      have hhi : ∀ j, Nat.log2 f < j → f.testBit j = false := fun j hj =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hj))
      have hc7 : Nat.log2 f < 7 := by
        have := hfr (Nat.log2 f); rw [ht] at this
        have h' := this.symm; rw [Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1
      have hfc := hfr (Nat.log2 f)
      rw [ht, decide_eq_true hc7, Bool.true_and] at hfc
      generalize Nat.log2 f = c at *
      interval_cases c
      · simp only [ht, hhi 1 (by decide), hhi 2 (by decide), hhi 3 (by decide), hhi 4 (by decide), hhi 5 (by decide), hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht, hhi 2 (by decide), hhi 3 (by decide), hhi 4 (by decide), hhi 5 (by decide), hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht, hhi 3 (by decide), hhi 4 (by decide), hhi 5 (by decide), hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht, hhi 4 (by decide), hhi 5 (by decide), hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht, hhi 5 (by decide), hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht, hhi 6 (by decide)]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))
      · simp only [ht]
        exact ih _ _ _ _ _ _ _ _ _ (PInv_step hI (by decide) hfc.symm rfl (by intro j hj hne; interval_cases j <;> first | rfl | exact absurd rfl hne))

-- Accumulating and nested filters that force each kept cell once
private noncomputable def andB (a b : Bool) : Bool := Bool.rec false b a

private theorem andB_eq (a b : Bool) : andB a b = (a && b) := by cases a <;> rfl

private noncomputable def filterA {α : Type} (p : α → Bool) (xs : List α) : List α → (List α → Bool) → Bool :=
  List.rec (motive := fun _ => List α → (List α → Bool) → Bool) (fun a k => k a)
    (fun x _ next a k => Bool.rec (next a k) (next (x :: a) k) (p x)) xs

private theorem filterA_eq {α : Type} (p : α → Bool) (xs a : List α) (k : List α → Bool) :
    filterA p xs a k = k ((xs.filter p).reverse ++ a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (Bool.rec (motive := fun _ => Bool) (filterA p xs a k) (filterA p xs (x :: a) k) (p x) : Bool) = _
    cases h : p x
    · simp [ih, h]
    · simp [ih, h]

private noncomputable def filterK {α : Type} (p : α → Bool) (xs : List α) : (List α → Bool) → Bool :=
  List.rec (motive := fun _ => (List α → Bool) → Bool) (fun k => k [])
    (fun x _ next k => Bool.rec (next k) (next fun l => k (x :: l)) (p x)) xs

private theorem filterK_eq {α : Type} (p : α → Bool) (xs : List α) (k : List α → Bool) :
    filterK p xs k = k (xs.filter p) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change (Bool.rec (motive := fun _ => Bool) (filterK p xs k) (filterK p xs fun l => k (x :: l)) (p x) : Bool) = _
    cases h : p x
    · simp [ih, h]
    · simp [ih, h]

private noncomputable def nonE {α : Type} (l : List α) (k : Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun _ _ _ => k) l

private theorem nonE_of_mem {α : Type} {l : List α} {k : Bool} {x : α} (hx : x ∈ l) (h : nonE l k = true) :
    k = true := by
  cases l with
  | nil => simp at hx
  | cons _ _ => exact h

-- First-fit insertion of one row mask into a list of group masks
private def insL (a : Nat) : List Nat → List Nat
  | [] => [a]
  | g :: gs => bif Nat.beq (Nat.land g a) 0 then Nat.lor g a :: gs else g :: insL a gs

private noncomputable def insK (a : Nat) (G : List Nat) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [a])
    (fun g gs next k => Bool.rec (next fun l => k (g :: l)) (forceN (Nat.lor g a) fun n => k (n :: gs))
      (Nat.beq (Nat.land g a) 0)) G

private theorem insK_eq (a : Nat) (G : List Nat) (k : List Nat → Bool) : insK a G k = k (insL a G) := by
  induction G generalizing k with
  | nil => rfl
  | cons g gs ih =>
    change (Bool.rec (motive := fun _ => Bool) (insK a gs fun l => k (g :: l)) (forceN (Nat.lor g a) fun n => k (n :: gs))
      (Nat.beq (Nat.land g a) 0) : Bool) = _
    cases h : Nat.beq (Nat.land g a) 0
    · simp only [ih, insL, h, cond_false]
    · simp only [forceN_eq, insL, h, cond_true]

private noncomputable def insAll (rows : List Nat) : List Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool) (fun G k => k G)
    (fun r _ next G k => insK r G fun G' => next G' k) rows

private theorem insAll_eq (rows G : List Nat) (k : List Nat → Bool) :
    insAll rows G k = k (rows.foldl (fun G r => insL r G) G) := by
  induction rows generalizing G with
  | nil => rfl
  | cons r rs ih =>
    change insK r G (fun G' => insAll rs G' k) = _
    rw [insK_eq, ih]; rfl

-- G is the list of group masks of some partition of rows into groups of pairwise disjoint masks
private def PM (rows G : List Nat) : Prop :=
  ∃ gs : List (List Nat), gs.map maskOr = G ∧ gs.flatten.Perm rows ∧
    ∀ g ∈ gs, g.Pairwise fun a b => disjoint a b = true

private theorem PM_nil : PM [] [] := ⟨[], rfl, List.Perm.refl _, by simp⟩

private theorem PM_perm {r1 r2 G : List Nat} (h : PM r1 G) (hp : r1.Perm r2) : PM r2 G := by
  obtain ⟨gs, h1, h2, h3⟩ := h
  exact ⟨gs, h1, h2.trans hp, h3⟩

private theorem insL_groups (a : Nat) (gs : List (List Nat))
    (hpw : ∀ g ∈ gs, g.Pairwise fun a b => disjoint a b = true) :
    ∃ gs' : List (List Nat), gs'.map maskOr = insL a (gs.map maskOr) ∧ gs'.flatten.Perm (a :: gs.flatten) ∧
      ∀ g ∈ gs', g.Pairwise fun a b => disjoint a b = true := by
  induction gs with
  | nil => exact ⟨[[a]], by simp [insL, maskOr], by simp, by simp⟩
  | cons g gs ih =>
    cases h : Nat.beq (Nat.land (maskOr g) a) 0
    · obtain ⟨gs', h1, h2, h3⟩ := ih fun x hx => hpw x (List.mem_cons_of_mem _ hx)
      refine ⟨g :: gs', by simp only [List.map_cons, insL, h, cond_false, h1], ?_, ?_⟩
      · rw [List.flatten_cons, List.flatten_cons]
        exact (h2.append_left g).trans List.perm_middle
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpw _ List.mem_cons_self
        · exact h3 x hx'
    · refine ⟨(a :: g) :: gs, ?_, by simp, ?_⟩
      · simp only [List.map_cons, insL, h, cond_true, maskOr]
        exact congrArg (· :: _) (Nat.or_comm a (maskOr g))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.pairwise_cons.mpr ⟨disj_of_land_maskOr (Nat.beq_eq.mp h), hpw _ List.mem_cons_self⟩
        · exact hpw x (List.mem_cons_of_mem _ hx')

private theorem PM_ins {rows G : List Nat} (a : Nat) (h : PM rows G) : PM (a :: rows) (insL a G) := by
  obtain ⟨gs, rfl, h2, h3⟩ := h
  obtain ⟨gs', h1', h2', h3'⟩ := insL_groups a gs h3
  exact ⟨gs', h1', h2'.trans (h2.cons a), h3'⟩

private theorem PM_foldl {rs rows G : List Nat} (h : PM rows G) :
    PM (rs.reverse ++ rows) (rs.foldl (fun G r => insL r G) G) := by
  induction rs generalizing rows G with
  | nil => exact h
  | cons r rs ih =>
    have := ih (PM_ins r h)
    simpa [List.reverse_cons, List.append_assoc] using this

private theorem insL_length_le (a : Nat) (G : List Nat) : (insL a G).length ≤ G.length + 1 := by
  induction G with
  | nil => simp [insL]
  | cons g gs ih =>
    cases h : Nat.beq (Nat.land g a) 0
    · simp only [insL, h, cond_false, List.length_cons]; omega
    · simp only [insL, h, cond_true, List.length_cons]; omega

private theorem insL2_length_le {a b : Nat} (hab : Nat.land a b = 0) (G : List Nat) :
    (insL b (insL a G)).length ≤ G.length + 1 := by
  induction G with
  | nil =>
    have h : Nat.beq (Nat.land a b) 0 = true := Nat.beq_eq.mpr hab
    have h1 : insL b (insL a []) = [Nat.lor a b] := by simp only [insL, h, cond_true]
    rw [h1]; simp
  | cons g gs ih =>
    cases h : Nat.beq (Nat.land g a) 0
    · simp only [insL, h, cond_false]
      cases h' : Nat.beq (Nat.land g b) 0
      · simp only [cond_false, List.length_cons]; omega
      · simp only [cond_true, List.length_cons]; have := insL_length_le a gs; omega
    · have h1 : insL a (g :: gs) = Nat.lor g a :: gs := by simp only [insL, h, cond_true]
      rw [h1]; exact insL_length_le b _

private theorem allHits_false_cons {b g : Nat} {gs : List Nat} :
    allHits b (g :: gs) = false ↔ Nat.land b g = 0 ∨ allHits b gs = false := by
  change (Bool.rec (motive := fun _ => Bool) (allHits b gs) false (Nat.beq (Nat.land b g) 0) : Bool) = false ↔ _
  cases h : Nat.beq (Nat.land b g) 0
  · have hne : Nat.land b g ≠ 0 := by intro hz; rw [hz] at h; simp at h
    exact ⟨Or.inr, fun h' => h'.resolve_left hne⟩
  · exact ⟨fun _ => Or.inl (Nat.beq_eq.mp h), fun _ => rfl⟩

private theorem insL_length_eq {a : Nat} {G : List Nat} (h : allHits a G = false) :
    (insL a G).length = G.length := by
  induction G with
  | nil => simp [allHits] at h
  | cons g gs ih =>
    cases hc : Nat.beq (Nat.land g a) 0
    · simp only [insL, hc, cond_false, List.length_cons]
      rcases allHits_false_cons.mp h with h0 | h1
      · exfalso
        have h0' : Nat.land g a = 0 := (Nat.and_comm g a).trans h0
        rw [h0'] at hc; simp at hc
      · rw [ih h1]
    · simp only [insL, hc, cond_true, List.length_cons]

private theorem allHits_insL {a b : Nat} (hab : Nat.land a b = 0) {G : List Nat} (h : allHits b G = false) :
    allHits b (insL a G) = false := by
  induction G with
  | nil => simp [allHits] at h
  | cons g gs ih =>
    cases hc : Nat.beq (Nat.land g a) 0
    · simp only [insL, hc, cond_false]
      rcases allHits_false_cons.mp h with h0 | h1
      · exact allHits_false_cons.mpr (Or.inl h0)
      · exact allHits_false_cons.mpr (Or.inr (ih h1))
    · simp only [insL, hc, cond_true]
      rcases allHits_false_cons.mp h with h0 | h1
      · refine allHits_false_cons.mpr (Or.inl ?_)
        have h0' : Nat.land g b = 0 := (Nat.and_comm g b).trans h0
        exact (Nat.and_comm b _).trans (land_lor_zero_of h0' hab)
      · exact allHits_false_cons.mpr (Or.inr h1)

private def flatV (ds : List (RowF × RowF)) : List Nat := ds.flatMap fun ab => [ab.1.vm, ab.2.vm]

private theorem PM_extend {rows G : List Nat} (h : PM rows G) (ds : List (RowF × RowF))
    (hd : ∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0) :
    ∃ G', PM (flatV ds ++ rows) G' ∧ G'.length ≤ G.length + ds.length := by
  induction ds with
  | nil => exact ⟨G, h, by simp⟩
  | cons ab ds ih =>
    obtain ⟨G', h1, h2⟩ := ih fun x hx => hd x (List.mem_cons_of_mem _ hx)
    have hab := hd ab List.mem_cons_self
    refine ⟨insL ab.1.vm (insL ab.2.vm G'), ?_, ?_⟩
    · simpa [flatV] using PM_ins ab.1.vm (PM_ins ab.2.vm h1)
    · have := insL2_length_le ((Nat.and_comm ab.2.vm ab.1.vm).trans hab) G'
      simp only [List.length_cons]; omega

private theorem PM_paintable {rows G : List Nat} {k : Nat} (h : PM rows G) (hk : G.length ≤ k) :
    Paintable k rows := by
  obtain ⟨gs, rfl, h2, h3⟩ := h
  exact ⟨gs, by simpa using hk, h2, h3⟩

-- A pair that fits into the present groups closes every completion that contains it
private theorem paintable_of_fit {rows G : List Nat} (h : PM rows G) {ds : List (RowF × RowF)}
    (hd : ∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0) (hlen : G.length + ds.length ≤ 7)
    {ab : RowF × RowF} (hab : ab ∈ ds) (ha : allHits ab.1.vm G = false) (hb : allHits ab.2.vm G = false) :
    Paintable 6 (flatV ds ++ rows) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hab
  have hdab := hd ab hab
  have hG1 : PM (ab.2.vm :: ab.1.vm :: rows) (insL ab.2.vm (insL ab.1.vm G)) := PM_ins _ (PM_ins _ h)
  have hL1 : (insL ab.2.vm (insL ab.1.vm G)).length = G.length := by
    rw [insL_length_eq (allHits_insL hdab hb), insL_length_eq ha]
  obtain ⟨G', h1, h2⟩ := PM_extend hG1 (l1 ++ l2) fun x hx => hd x (by
    rcases List.mem_append.mp hx with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h'))
  refine PM_paintable (PM_perm h1 ?_) (k := 6) ?_
  · simp only [flatV, List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    refine List.Perm.append_left _ ?_
    refine (List.perm_middle.trans ?_)
    refine (List.Perm.cons _ List.perm_middle).trans ?_
    exact List.Perm.swap _ _ _
  · rw [hL1] at h2
    simp only [List.length_append, List.length_cons] at h2 hlen ⊢; omega

-- Pair construction: a from the rows that hit every singleton, b from the other rows or later in the list
private def pairCond (a b : RowF) (rq : Nat) : Bool :=
  Nat.beq (Nat.land a.vm b.vm) 0 && Nat.ble (a.q + b.q) rq

private def gatS (a : RowF) (rq : Nat) : List RowF → List PairItem → List PairItem
  | [], acc => acc
  | b :: bs, acc => gatS a rq bs (bif pairCond a b rq then
      ⟨a.vm, b.vm, Nat.lor a.em b.em, a.q + b.q, a.rise, a.stay, b.rise, b.stay⟩ :: acc else acc)

private noncomputable def gatK (a : RowF) (rq : Nat) (bs : List RowF) : List PairItem → (List PairItem → Bool) → Bool :=
  List.rec (motive := fun _ => List PairItem → (List PairItem → Bool) → Bool) (fun acc k => k acc)
    (fun b _ next acc k => Bool.rec (next acc k)
      (Bool.rec (next acc k)
        (forceN (Nat.lor a.em b.em) fun pem => forceN (a.q + b.q) fun pq =>
          next (⟨a.vm, b.vm, pem, pq, a.rise, a.stay, b.rise, b.stay⟩ :: acc) k)
        (Nat.ble (a.q + b.q) rq))
      (Nat.beq (Nat.land a.vm b.vm) 0)) bs

private theorem gatK_eq (a : RowF) (rq : Nat) (bs : List RowF) (acc : List PairItem) (k : List PairItem → Bool) :
    gatK a rq bs acc k = k (gatS a rq bs acc) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    change (Bool.rec (motive := fun _ => Bool) (gatK a rq bs acc k) (Bool.rec (motive := fun _ => Bool) (gatK a rq bs acc k)
      (forceN (Nat.lor a.em b.em) fun pem => forceN (a.q + b.q) fun pq =>
          gatK a rq bs (⟨a.vm, b.vm, pem, pq, a.rise, a.stay, b.rise, b.stay⟩ :: acc) k)
        (Nat.ble (a.q + b.q) rq)) (Nat.beq (Nat.land a.vm b.vm) 0) : Bool) = _
    simp only [gatS, pairCond, forceN_eq]
    cases h1 : Nat.beq (Nat.land a.vm b.vm) 0
    · simp only [Bool.false_and, cond_false, ih]
    · cases h2 : Nat.ble (a.q + b.q) rq
      · simp only [Bool.and_false, cond_false, ih]
      · simp only [Bool.and_true, cond_true, ih]

private def buildS (NA : List RowF) (rq : Nat) : List RowF → List PairItem
  | [] => []
  | a :: as => gatS a rq as (gatS a rq NA (buildS NA rq as))

private noncomputable def buildK (NA : List RowF) (rq : Nat) (A : List RowF) : (List PairItem → Bool) → Bool :=
  List.rec (motive := fun _ => (List PairItem → Bool) → Bool) (fun k => k [])
    (fun a as next k => next fun acc => gatK a rq NA acc fun acc => gatK a rq as acc k) A

private theorem buildK_eq (NA : List RowF) (rq : Nat) (A : List RowF) (k : List PairItem → Bool) :
    buildK NA rq A k = k (buildS NA rq A) := by
  induction A generalizing k with
  | nil => rfl
  | cons a as ih =>
    change buildK NA rq as (fun acc => gatK a rq NA acc fun acc => gatK a rq as acc k) = _
    rw [ih, gatK_eq, gatK_eq]; rfl

private theorem gatS_acc {a : RowF} {rq : Nat} {bs : List RowF} {acc : List PairItem} {x : PairItem}
    (hx : x ∈ acc) : x ∈ gatS a rq bs acc := by
  induction bs generalizing acc with
  | nil => exact hx
  | cons b bs ih =>
    unfold gatS
    cases pairCond a b rq
    · exact ih hx
    · exact ih (List.mem_cons_of_mem _ hx)

private theorem gatS_mem {a b : RowF} {rq : Nat} {bs : List RowF} {acc : List PairItem} (hb : b ∈ bs)
    (hc : pairCond a b rq = true) :
    (⟨a.vm, b.vm, Nat.lor a.em b.em, a.q + b.q, a.rise, a.stay, b.rise, b.stay⟩ : PairItem) ∈ gatS a rq bs acc := by
  induction bs generalizing acc with
  | nil => simp at hb
  | cons c bs ih =>
    unfold gatS
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [hc]; exact gatS_acc List.mem_cons_self
    · exact ih hb'

private theorem gatS_pw {a : RowF} {rq : Nat} {bs : List RowF} {acc : List PairItem}
    (hge : ∀ x ∈ acc, a.vm ≤ x.avm) (hpw : acc.Pairwise fun x y => x.avm ≤ y.avm) :
    (∀ x ∈ gatS a rq bs acc, a.vm ≤ x.avm) ∧ (gatS a rq bs acc).Pairwise fun x y => x.avm ≤ y.avm := by
  induction bs generalizing acc with
  | nil => exact ⟨hge, hpw⟩
  | cons b bs ih =>
    unfold gatS
    cases pairCond a b rq
    · exact ih hge hpw
    · refine ih ?_ (List.pairwise_cons.mpr ⟨hge, hpw⟩)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact hge x hx'

private theorem gatS_from {a : RowF} {rq : Nat} {bs : List RowF} {acc : List PairItem} {x : PairItem}
    (hx : x ∈ gatS a rq bs acc) : x ∈ acc ∨ x.avm = a.vm := by
  induction bs generalizing acc with
  | nil => exact Or.inl hx
  | cons b bs ih =>
    unfold gatS at hx
    cases h : pairCond a b rq
    · rw [h] at hx; exact ih hx
    · rw [h] at hx
      rcases ih hx with h' | h'
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inr rfl
        · exact Or.inl h''
      · exact Or.inr h'

private theorem buildS_from {NA A : List RowF} {rq : Nat} {x : PairItem} (hx : x ∈ buildS NA rq A) :
    ∃ a ∈ A, x.avm = a.vm := by
  induction A with
  | nil => simp [buildS] at hx
  | cons a as ih =>
    rcases gatS_from hx with h | h
    · rcases gatS_from h with h' | h'
      · obtain ⟨c, hc, hcx⟩ := ih h'; exact ⟨c, List.mem_cons_of_mem _ hc, hcx⟩
      · exact ⟨a, List.mem_cons_self, h'⟩
    · exact ⟨a, List.mem_cons_self, h⟩

private theorem buildS_pw {NA A : List RowF} {rq : Nat} (hA : A.Pairwise fun a b => a.vm < b.vm) :
    (buildS NA rq A).Pairwise fun x y => x.avm ≤ y.avm := by
  induction A with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hA
    have hge : ∀ x ∈ buildS NA rq as, a.vm ≤ x.avm := by
      intro x hx
      obtain ⟨c, hc, hcx⟩ := buildS_from hx
      have := h1 c hc; omega
    have hg := gatS_pw (rq := rq) (bs := NA) hge (ih h2)
    exact (gatS_pw (rq := rq) (bs := as) hg.1 hg.2).2

private theorem buildS_mem {NA A : List RowF} {rq : Nat} (hA : A.Pairwise fun a b => a.vm < b.vm)
    {a b : RowF} (ha : a ∈ A) (hb : b ∈ NA ∨ (b ∈ A ∧ a.vm < b.vm)) (hc : pairCond a b rq = true) :
    (⟨a.vm, b.vm, Nat.lor a.em b.em, a.q + b.q, a.rise, a.stay, b.rise, b.stay⟩ : PairItem) ∈ buildS NA rq A := by
  induction A with
  | nil => simp at ha
  | cons c as ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hA
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases hb with hb | ⟨hb, hlt⟩
      · exact gatS_acc (gatS_mem hb hc)
      · rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · exact gatS_mem hb' hc
    · refine gatS_acc (gatS_acc (ih h2 ha' ?_))
      rcases hb with hb | ⟨hb, hlt⟩
      · exact Or.inl hb
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := h1 a ha'; omega
        · exact Or.inr ⟨hb', hlt⟩

-- Search: prune by two first-fit paintings, then recurse
private noncomputable def hitP (G : List Nat) (it : PairItem) : Bool :=
  Bool.rec (allHits it.bvm G) true (allHits it.avm G)

private theorem hitP_false {G : List Nat} {it : PairItem} (h : hitP G it = false) :
    allHits it.avm G = false ∧ allHits it.bvm G = false := by
  unfold hitP at h
  cases h1 : allHits it.avm G
  · rw [h1] at h; exact ⟨rfl, h⟩
  · rw [h1] at h; simp at h

private noncomputable def un6 (cm : List Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c1 t _ =>
  List.rec (motive := fun _ => Bool) false (fun c2 t _ =>
  List.rec (motive := fun _ => Bool) false (fun c3 t _ =>
  List.rec (motive := fun _ => Bool) false (fun c4 t _ =>
  List.rec (motive := fun _ => Bool) false (fun c5 t _ =>
  List.rec (motive := fun _ => Bool) false (fun c6 _ _ => k c1 c2 c3 c4 c5 c6) t) t) t) t) t) cm

private noncomputable def pkItem (em F : Nat) (es : List PEdge) (it : PairItem) : Bool :=
  forceN (Nat.lor em it.pem) fun em2 =>
    forceN (Nat.xor F (Nat.shiftLeft (spr (Nat.lor it.avm it.bvm)) 6)) fun F' => pkRun em2 es F' 0

private theorem un6_eq (c1 c2 c3 c4 c5 c6 : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    un6 [c1, c2, c3, c4, c5, c6] k = k c1 c2 c3 c4 c5 c6 := rfl

private noncomputable def runAll (em F : Nat) (os : List (List PEdge)) : List PairItem → Bool :=
  List.rec (motive := fun _ => List PairItem → Bool) (fun v => nonE v false)
    (fun o _ next v => nonE v (filterK (fun e => Nat.beq (Nat.land em e.eb) 0) o fun es =>
      filterA (fun it => Bool.rec true false (pkItem em F es it)) v [] next)) os

private noncomputable def smOk (sm : Nat) (it : PairItem) : Bool :=
  andB (Nat.beq (Nat.land sm it.ar) 0) (Nat.beq (Nat.land (Nat.land sm it.as_) it.br) 0)

private noncomputable def go1 (remQ em sm : Nat) (cm G1 G2 : List Nat) (items : List PairItem) : Bool :=
  filterA (fun it => andB (Nat.beq it.pq remQ) (smOk sm it)) items [] fun v =>
    filterA (hitP G1) v [] fun v => filterA (hitP G2) v [] fun v =>
      nonE v (un6 cm fun c1 c2 c3 c4 c5 c6 => forceN (pkF c1 c2 c3 c4 c5 c6) fun F => runAll em F ORDS v)

private noncomputable def goL (rec : Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool)
    (chk : PairItem → Bool) (remQ em sm : Nat) (cm G1 G2 : List Nat) (items : List PairItem) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun it rest next => Bool.rec next (Bool.rec false next
      (forceN (Nat.lor em it.pem) fun em2 => forceN (Nat.sub remQ it.pq) fun rq2 =>
        filterA (fun x => Bool.rec false (Nat.ble x.pq rq2) (Nat.beq (Nat.land em2 x.pem) 0)) rest [] fun sub =>
          nonE sub (forceN (Nat.land (Nat.land sm it.as_) it.bs) fun sm2 => forceN (Nat.lor it.avm it.bvm) fun cp =>
            insK it.avm G1 fun H => insK it.bvm H fun H1 => insK it.bvm G2 fun H => insK it.avm H fun H2 =>
              rec rq2 em2 sm2 (cp :: cm) H1 H2 sub)))
      (chk it)) items

-- sch n treats n + 1 open pairs; its item list is in descending order
private noncomputable def sch (n : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool) go1
    (fun _ ih remQ em sm cm G1 G2 items => filterA (hitP G1) items [] fun v => filterK (hitP G2) v fun v =>
      goL ih (smOk sm) remQ em sm cm G1 G2 v) n

private noncomputable def winOk (ts te sm : Nat) (it : PairItem) : Bool :=
  forceN (Nat.add (Nat.mul it.avm 4096) it.bvm) fun k => andB (Nat.ble ts k) (Bool.rec (smOk sm it) false (Nat.ble te k))

private theorem winOk_iff {ts te sm : Nat} {it : PairItem} :
    winOk ts te sm it = true ↔ ts ≤ it.avm * 4096 + it.bvm ∧ it.avm * 4096 + it.bvm < te ∧ smOk sm it = true := by
  unfold winOk
  rw [forceN_eq, andB_eq, Bool.and_eq_true, Nat.ble_eq]
  refine and_congr_right fun _ => ?_
  change (Bool.rec (motive := fun _ => Bool) (smOk sm it) false (Nat.ble te (it.avm * 4096 + it.bvm)) : Bool) = true ↔ _
  cases h : Nat.ble te (it.avm * 4096 + it.bvm)
  · have : ¬ te ≤ it.avm * 4096 + it.bvm := fun h' => by rw [Nat.ble_eq.mpr h'] at h; exact absurd h (by decide)
    exact ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩
  · have := Nat.ble_eq.mp h
    exact ⟨fun h' => absurd h' (by simp), fun h' => by omega⟩

private noncomputable def schTop (n ts te remQ em sm : Nat) (cm G1 G2 : List Nat) (items : List PairItem) : Bool :=
  filterA (hitP G1) items [] fun v => filterA (hitP G2) v [] fun v =>
    goL (sch n) (winOk ts te sm) remQ em sm cm G1 G2 v

private theorem goL_cons (rec : Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool)
    (chk : PairItem → Bool) (remQ em sm : Nat) (cm G1 G2 : List Nat) (it : PairItem) (rest : List PairItem) :
    goL rec chk remQ em sm cm G1 G2 (it :: rest) = Bool.rec (goL rec chk remQ em sm cm G1 G2 rest)
      (Bool.rec false (goL rec chk remQ em sm cm G1 G2 rest)
        (nonE ((rest.filter fun x => Bool.rec false (Nat.ble x.pq (Nat.sub remQ it.pq))
              (Nat.beq (Nat.land (Nat.lor em it.pem) x.pem) 0)).reverse ++ [])
          (rec (Nat.sub remQ it.pq) (Nat.lor em it.pem) (Nat.land (Nat.land sm it.as_) it.bs)
            (Nat.lor it.avm it.bvm :: cm) (insL it.bvm (insL it.avm G1)) (insL it.avm (insL it.bvm G2))
            ((rest.filter fun x => Bool.rec false (Nat.ble x.pq (Nat.sub remQ it.pq))
              (Nat.beq (Nat.land (Nat.lor em it.pem) x.pem) 0)).reverse ++ [])))) (chk it) := by
  change (Bool.rec (motive := fun _ => Bool) (goL rec chk remQ em sm cm G1 G2 rest) (Bool.rec (motive := fun _ => Bool) false (goL rec chk remQ em sm cm G1 G2 rest) _) (chk it) : Bool) = _
  simp only [forceN_eq, filterA_eq, insK_eq]

private theorem goL_split {rec : Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool}
    {c1 c2 chk : PairItem → Bool} {remQ em sm : Nat} {cm G1 G2 : List Nat} {items : List PairItem}
    (hc : ∀ it, chk it = true → c1 it = true ∨ c2 it = true)
    (h1 : goL rec c1 remQ em sm cm G1 G2 items = true) (h2 : goL rec c2 remQ em sm cm G1 G2 items = true) :
    goL rec chk remQ em sm cm G1 G2 items = true := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    rw [goL_cons] at h1 h2 ⊢
    generalize nonE _ _ = body at h1 h2 ⊢
    have t1 : goL rec c1 remQ em sm cm G1 G2 rest = true := by
      cases hx : c1 it <;> rw [hx] at h1 <;> cases body <;> simp_all
    have t2 : goL rec c2 remQ em sm cm G1 G2 rest = true := by
      cases hx : c2 it <;> rw [hx] at h2 <;> cases body <;> simp_all
    have t := ih t1 t2
    cases hx : chk it
    · exact t
    · rcases hc it hx with h | h
      · rw [h] at h1; cases body
        · simp at h1
        · exact t
      · rw [h] at h2; cases body
        · simp at h2
        · exact t

private theorem goL_mem {rec : Nat → Nat → Nat → List Nat → List Nat → List Nat → List PairItem → Bool}
    {chk : PairItem → Bool} {remQ em sm : Nat} {cm G1 G2 : List Nat} {items : List PairItem} {it : PairItem}
    (h : goL rec chk remQ em sm cm G1 G2 items = true) (hmem : it ∈ items)
    (hpw : items.Pairwise fun x y => x.avm ≤ y.avm) (hchk : chk it = true) :
    ∃ sub : List PairItem,
      (∀ x ∈ items, it.avm < x.avm → x.pq ≤ remQ - it.pq → Nat.land (Nat.lor em it.pem) x.pem = 0 → x ∈ sub) ∧
      sub.Pairwise (fun x y => y.avm ≤ x.avm) ∧
      nonE sub (rec (remQ - it.pq) (Nat.lor em it.pem) (Nat.land (Nat.land sm it.as_) it.bs)
        (Nat.lor it.avm it.bvm :: cm) (insL it.bvm (insL it.avm G1)) (insL it.avm (insL it.bvm G2)) sub) = true := by
  induction items with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [goL_cons] at h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hmem with rfl | hm
    · rw [hchk] at h
      refine ⟨(xs.filter fun x => Bool.rec false (Nat.ble x.pq (Nat.sub remQ it.pq))
          (Nat.beq (Nat.land (Nat.lor em it.pem) x.pem) 0)).reverse ++ [], ?_, ?_, ?_⟩
      rotate_left 2
      · generalize hb : nonE _ _ = body at h
        cases body
        · simp at h
        · rfl
      · intro y hy hlt hq he
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · rw [List.append_nil, List.mem_reverse, List.mem_filter]
          refine ⟨hy', ?_⟩
          rw [Nat.beq_eq.mpr he]; exact Nat.ble_eq.mpr hq
      · rw [List.append_nil, List.pairwise_reverse]
        exact htail.sublist List.filter_sublist
    · have t : goL rec chk remQ em sm cm G1 G2 xs = true := by
        generalize nonE _ _ = body at h
        cases hx : chk x <;> rw [hx] at h <;> cases body <;> simp_all
      obtain ⟨sub, h1, h2, h3⟩ := ih t hm htail
      refine ⟨sub, ?_, h2, h3⟩
      intro y hy hlt hq he
      rcases List.mem_cons.mp hy with rfl | hy'
      · have := hhead it hm; omega
      · exact h1 y hy' hlt hq he

private theorem greedyRun_filter {em occ : Nat} (hsub : ∀ b, Nat.land em b ≠ 0 → Nat.land occ b ≠ 0)
    (es : List GEdge) (c0 c1 c2 c3 c4 c5 c6 dp : Nat) :
    greedyRun occ (es.filter fun e => Nat.beq (Nat.land em e.eb) 0) c0 c1 c2 c3 c4 c5 c6 dp =
      greedyRun occ es c0 c1 c2 c3 c4 c5 c6 dp := by
  induction es generalizing c0 c1 c2 c3 c4 c5 c6 dp with
  | nil => rfl
  | cons e es ih =>
    cases h : Nat.beq (Nat.land em e.eb) 0
    · have hne : Nat.land em e.eb ≠ 0 := by intro hz; rw [hz] at h; simp at h
      have ho : Nat.beq (Nat.land occ e.eb) 0 = false := by
        cases hb : Nat.beq (Nat.land occ e.eb) 0
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) (hsub _ hne)
      rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), ih]
      unfold greedyRun
      dsimp only
      rw [ho]
    · rw [List.filter_cons_of_pos (p := fun e : GEdge => Nat.beq (Nat.land em e.eb) 0) h]
      unfold greedyRun at ih ⊢
      dsimp only at ih ⊢
      simp only [ih]

private theorem lor_sub {em p b : Nat} (h : Nat.land em b ≠ 0) : Nat.land (Nat.lor em p) b ≠ 0 :=
  fun h' => h (land_lor_zero_left h').1

private theorem runAll_cons (em F : Nat) (o : List PEdge) (os : List (List PEdge)) (v : List PairItem) :
    runAll em F (o :: os) v = nonE v (runAll em F os
      ((v.filter fun it => Bool.rec true false (pkItem em F (o.filter fun e => Nat.beq (Nat.land em e.eb) 0) it)).reverse)) := by
  change nonE v (filterK (fun e => Nat.beq (Nat.land em e.eb) 0) o fun es =>
      filterA (fun it => Bool.rec true false (pkItem em F es it)) v [] (runAll em F os)) = _
  simp only [filterK_eq, filterA_eq, List.append_nil]

private theorem pkItem_eq {em c1 c2 c3 c4 c5 c6 : Nat} {o : List PEdge} (ho : o.all pOk = true) (it : PairItem) :
    pkItem em (pkF c1 c2 c3 c4 c5 c6) (o.filter fun e => Nat.beq (Nat.land em e.eb) 0) it =
      greedyRun (Nat.lor em it.pem) (o.map conv) (Nat.lor it.avm it.bvm) c1 c2 c3 c4 c5 c6 0 := by
  unfold pkItem
  rw [forceN_eq, forceN_eq]
  have ho' : (o.filter fun e => Nat.beq (Nat.land em e.eb) 0).all pOk = true :=
    List.all_eq_true.mpr fun e he => List.all_eq_true.mp ho e (List.mem_of_mem_filter he)
  rw [pkRun_sim ho' _ _ _ _ _ _ _ _ _ (PInv_init (Nat.lor it.avm it.bvm) c1 c2 c3 c4 c5 c6)]
  have hm : (o.filter fun e => Nat.beq (Nat.land em e.eb) 0).map conv =
      (o.map conv).filter fun e => Nat.beq (Nat.land em e.eb) 0 := by
    rw [List.filter_map]; rfl
  rw [hm, greedyRun_filter (fun b hb => lor_sub hb)]

private theorem runAll_mem {em c1 c2 c3 c4 c5 c6 : Nat} {os : List (List PEdge)} {v : List PairItem} {it : PairItem}
    (hos : ∀ o ∈ os, o.all pOk = true) (h : runAll em (pkF c1 c2 c3 c4 c5 c6) os v = true) (hm : it ∈ v) :
    ∃ o ∈ os, greedyRun (Nat.lor em it.pem) (o.map conv) (Nat.lor it.avm it.bvm) c1 c2 c3 c4 c5 c6 0 = true := by
  induction os generalizing v with
  | nil => exact absurd (nonE_of_mem hm h) (by simp)
  | cons o os ih =>
    rw [runAll_cons] at h
    have h' := nonE_of_mem hm h
    have he := pkItem_eq (em := em) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (c5 := c5) (c6 := c6)
      (hos o List.mem_cons_self) it
    cases hr : greedyRun (Nat.lor em it.pem) (o.map conv) (Nat.lor it.avm it.bvm) c1 c2 c3 c4 c5 c6 0
    · have hmem : it ∈ (v.filter fun it => Bool.rec true false (pkItem em (pkF c1 c2 c3 c4 c5 c6)
          (o.filter fun e => Nat.beq (Nat.land em e.eb) 0) it)).reverse := by
        rw [List.mem_reverse, List.mem_filter]
        exact ⟨hm, by rw [he, hr]⟩
      obtain ⟨o', ho', hr'⟩ := ih (fun x hx => hos x (List.mem_cons_of_mem _ hx)) h' hmem
      exact ⟨o', List.mem_cons_of_mem _ ho', hr'⟩
    · exact ⟨o, List.mem_cons_self, hr⟩

private theorem go1_mem {remQ em sm : Nat} {cm G1 G2 : List Nat} {items : List PairItem} {it : PairItem}
    (hcm : cm.length = 6) (h : go1 remQ em sm cm G1 G2 items = true) (hm : it ∈ items) (hq : it.pq = remQ)
    (hs : smOk sm it = true) (h1 : hitP G1 it = true) (h2 : hitP G2 it = true) :
    endFast (Nat.lor em it.pem) (Nat.lor it.avm it.bvm :: cm) = true := by
  unfold go1 at h
  simp only [filterA_eq, List.append_nil] at h
  have h' := nonE_of_mem (x := it) (by
    simp only [List.mem_reverse, List.mem_filter]
    exact ⟨⟨⟨hm, by rw [andB_eq, hs, Nat.beq_eq.mpr hq]; rfl⟩, h1⟩, h2⟩) h
  match cm, hcm with
  | [c1, c2, c3, c4, c5, c6], _ =>
    rw [un6_eq, forceN_eq] at h'
    obtain ⟨o, ho, hr⟩ := runAll_mem (it := it) (fun o ho => List.all_eq_true.mp ords_pk o ho) h' (by
      simp only [List.mem_reverse, List.mem_filter]
      exact ⟨⟨⟨hm, by rw [andB_eq, hs, Nat.beq_eq.mpr hq]; rfl⟩, h1⟩, h2⟩)
    exact List.any_eq_true.mpr ⟨o, ho, hr⟩

private theorem schTop_split {n ts tm te remQ em sm : Nat} {cm G1 G2 : List Nat} {items : List PairItem}
    (h1 : schTop n ts tm remQ em sm cm G1 G2 items = true) (h2 : schTop n tm te remQ em sm cm G1 G2 items = true) :
    schTop n ts te remQ em sm cm G1 G2 items = true := by
  unfold schTop at h1 h2 ⊢
  simp only [filterA_eq] at h1 h2 ⊢
  refine goL_split (fun it hit => ?_) h1 h2
  rw [winOk_iff] at hit ⊢
  rw [winOk_iff]
  by_cases hx : it.avm * 4096 + it.bvm < tm
  · exact Or.inl ⟨hit.1, hx, hit.2.2⟩
  · exact Or.inr ⟨by omega, hit.2.1, hit.2.2⟩

private theorem ble_false_iff {a b : Nat} : Nat.ble b a = false ↔ a < b := by
  rw [← Bool.not_eq_true, Nat.ble_eq, Nat.not_le]

private noncomputable def runPartners (nPairs pStart pCount ts te remQ em sm : Nat)
    (srows : List Nat) (cands : List RowF) : Bool :=
  forceList (filterR remQ em cands) fun cAll =>
  let txHits := allHits txVm srows
  let pList := cAll.filter fun p =>
    Nat.beq (Nat.land p.vm txVm) 0 && Nat.beq (Nat.land sm p.rise) 0 &&
    (txHits || allHits p.vm srows)
  ((pList.drop pStart).take pCount).all fun p =>
    forceN (remQ - p.q) fun rq1 =>
    forceN (Nat.lor em p.em) fun em1 =>
    forceN (Nat.land sm p.stay) fun sm1 =>
    insAll (p.vm :: txVm :: srows) [] fun G1 =>
    insAll (p.vm :: txVm :: srows).reverse [] fun G2 =>
    forceN (G1.length + nPairs) fun n1 => forceN (G2.length + nPairs) fun n2 =>
    Bool.rec
      (Bool.rec false
        (forceN (Nat.lor txVm p.vm) fun ctp =>
          filterK (fun r => Bool.rec false (Nat.ble r.q rq1) (Nat.beq (Nat.land em1 r.em) 0)) cAll fun c2 =>
          filterK (fun r => allHits r.vm srows) c2 fun A =>
          filterK (fun r => Bool.rec true false (allHits r.vm srows)) c2 fun NA =>
          buildK NA rq1 A fun items =>
            schTop (nPairs - 2) ts te rq1 em1 sm1 (ctp :: srows) G1 G2 items)
        (Nat.ble n1 7 && Nat.ble n2 7))
      true (Nat.ble n1 6 || Nat.ble n2 6)

private noncomputable def runRemSingles (nPairs pStart pCount ts te : Nat) :
    Nat → Nat → Nat → Nat → Nat → List Nat → List RowF → Bool
  | 0, remQ, em, sm, _, srows, cands =>
    runPartners nPairs pStart pCount ts te remQ em sm srows cands
  | remS + 1, remQ, em, sm, prevVm, srows, cands =>
    let next := (filterR remQ em cands).filter fun r =>
      !Nat.ble r.vm prevVm && Nat.beq (Nat.land sm r.rise) 0 && allHits r.vm srows
    next.all fun r =>
      forceN (remQ - r.q) fun rq' =>
      forceN (Nat.lor em r.em) fun em' =>
      forceN (Nat.land sm r.stay) fun sm' =>
      runRemSingles nPairs pStart pCount ts te remS rq' em' sm' r.vm (r.vm :: srows) cands

private noncomputable def windowFast (m q mode i0Start i0Count i1Start i1Count pStart pCount ts te : Nat) : Bool :=
  let em0 := initEm mode
  let sm0 := initSm mode
  let c0 := filterR q em0 (poolF q)
  let s0List := c0.filter fun r => Nat.beq (Nat.land sm0 r.rise) 0
  ((s0List.drop i0Start).take i0Count).all fun r0 =>
    forceN (q - r0.q) fun rq0 =>
    forceN (Nat.lor em0 r0.em) fun em1 =>
    forceN (Nat.land sm0 r0.stay) fun sm1 =>
    let s1List := (filterR rq0 em1 c0).filter fun r1 =>
      !Nat.ble r1.vm r0.vm && Nat.beq (Nat.land sm1 r1.rise) 0 && !Nat.beq (Nat.land r1.vm r0.vm) 0
    ((s1List.drop i1Start).take i1Count).all fun r1 =>
      forceN (rq0 - r1.q) fun rq1 =>
      forceN (Nat.lor em1 r1.em) fun em2 =>
      forceN (Nat.land sm1 r1.stay) fun sm2 =>
      runRemSingles (m - 8) pStart pCount ts te (12 - m) rq1 em2 sm2 r1.vm [r1.vm, r0.vm] c0

private theorem all_take_drop_add {α : Type} (P : α → Bool) (xs : List α) (s a b : Nat)
    (h1 : ((xs.drop s).take a).all P = true)
    (h2 : ((xs.drop (s + a)).take b).all P = true) :
    ((xs.drop s).take (a + b)).all P = true := by
  have heq : (xs.drop s).take (a + b) = (xs.drop s).take a ++ (xs.drop (s + a)).take b := by
    rw [List.take_add, List.drop_drop]
  rw [heq, List.all_append, h1, h2]; rfl

private theorem all_take_drop_ge {α : Type} (P : α → Bool) (xs : List α) (n : Nat)
    (h1 : ((xs.drop 0).take n).all P = true) (hge : xs.length ≤ n) :
    xs.all P = true := by
  simpa [List.drop_zero, List.take_of_length_le hge] using h1

private theorem windowFast_split_i0 (m q mode s a b i1s i1c ps pc ts te : Nat)
    (h1 : windowFast m q mode s a i1s i1c ps pc ts te = true)
    (h2 : windowFast m q mode (s + a) b i1s i1c ps pc ts te = true) :
    windowFast m q mode s (a + b) i1s i1c ps pc ts te = true :=
  all_take_drop_add _ _ s a b h1 h2

private theorem windowFast_split_i1 (m q mode i0s i0c s a b ps pc ts te : Nat)
    (h1 : windowFast m q mode i0s i0c s a ps pc ts te = true)
    (h2 : windowFast m q mode i0s i0c (s + a) b ps pc ts te = true) :
    windowFast m q mode i0s i0c s (a + b) ps pc ts te = true := by
  unfold windowFast at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro r0 hr0
  have h1' := h1 r0 hr0
  have h2' := h2 r0 hr0
  simp only [forceN_eq] at h1' h2' ⊢
  exact all_take_drop_add _ _ s a b h1' h2'

private theorem runRemSingles_mono {nPairs s1 a1 s2 a2 s a t1 e1 t2 e2 t e : Nat}
    (hp : ∀ remQ em sm srows cands, runPartners nPairs s1 a1 t1 e1 remQ em sm srows cands = true →
      runPartners nPairs s2 a2 t2 e2 remQ em sm srows cands = true →
      runPartners nPairs s a t e remQ em sm srows cands = true) :
    ∀ (remS remQ em sm prevVm : Nat) (srows : List Nat) (cands : List RowF),
      runRemSingles nPairs s1 a1 t1 e1 remS remQ em sm prevVm srows cands = true →
      runRemSingles nPairs s2 a2 t2 e2 remS remQ em sm prevVm srows cands = true →
      runRemSingles nPairs s a t e remS remQ em sm prevVm srows cands = true := by
  intro remS
  induction remS with
  | zero =>
    intro remQ em sm prevVm srows cands h1 h2
    exact hp _ _ _ _ _ h1 h2
  | succ k ih =>
    intro remQ em sm prevVm srows cands h1 h2
    unfold runRemSingles at h1 h2 ⊢
    rw [List.all_eq_true] at h1 h2 ⊢
    intro r hr
    have h1' := h1 r hr; have h2' := h2 r hr
    simp only [forceN_eq] at h1' h2' ⊢
    exact ih _ _ _ _ _ _ h1' h2'

private theorem windowFast_mono {m q mode i0s i0c i1s i1c s1 a1 s2 a2 s a t1 e1 t2 e2 t e : Nat}
    (hp : ∀ remQ em sm srows cands, runPartners (m - 8) s1 a1 t1 e1 remQ em sm srows cands = true →
      runPartners (m - 8) s2 a2 t2 e2 remQ em sm srows cands = true →
      runPartners (m - 8) s a t e remQ em sm srows cands = true)
    (h1 : windowFast m q mode i0s i0c i1s i1c s1 a1 t1 e1 = true)
    (h2 : windowFast m q mode i0s i0c i1s i1c s2 a2 t2 e2 = true) :
    windowFast m q mode i0s i0c i1s i1c s a t e = true := by
  unfold windowFast at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro r0 hr0
  have h1' := h1 r0 hr0; have h2' := h2 r0 hr0
  simp only [forceN_eq] at h1' h2' ⊢
  rw [List.all_eq_true] at h1' h2' ⊢
  intro r1 hr1
  exact runRemSingles_mono hp (12 - m) _ _ _ _ _ _ (h1' r1 hr1) (h2' r1 hr1)

private theorem windowFast_split_p (m q mode i0s i0c i1s i1c s a b ts te : Nat)
    (h1 : windowFast m q mode i0s i0c i1s i1c s a ts te = true)
    (h2 : windowFast m q mode i0s i0c i1s i1c (s + a) b ts te = true) :
    windowFast m q mode i0s i0c i1s i1c s (a + b) ts te = true := by
  refine windowFast_mono (fun remQ em sm srows cands h1 h2 => ?_) h1 h2
  unfold runPartners at h1 h2 ⊢
  rw [forceList_eq] at h1 h2 ⊢
  exact all_take_drop_add _ _ s a b h1 h2

private theorem windowFast_split_t (m q mode i0s i0c i1s i1c ps pc ts tm te : Nat)
    (h1 : windowFast m q mode i0s i0c i1s i1c ps pc ts tm = true)
    (h2 : windowFast m q mode i0s i0c i1s i1c ps pc tm te = true) :
    windowFast m q mode i0s i0c i1s i1c ps pc ts te = true := by
  refine windowFast_mono (fun remQ em sm srows cands h1 h2 => ?_) h1 h2
  unfold runPartners at h1 h2 ⊢
  rw [forceList_eq] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro p hp
  have h1' := h1 p hp; have h2' := h2 p hp
  simp only [forceN_eq, filterK_eq, buildK_eq, insAll_eq] at h1' h2' ⊢
  generalize (Nat.ble _ 6 || Nat.ble _ 6) = b at h1' h2' ⊢
  cases b
  · dsimp only at h1' h2' ⊢
    generalize (Nat.ble _ 7 && Nat.ble _ 7) = c at h1' h2' ⊢
    cases c
    · exact h1'
    · exact schTop_split h1' h2'
  · rfl

-- Exact 10-bit sm canonicality invariant
private def smInv (masks : List Nat) (sm : Nat) : Prop :=
  ∀ i < 10, sm.testBit i = true → ∀ mv ∈ masks, mv.testBit i = mv.testBit (i + 1)

private theorem smInv_init {mode : Nat} (hm : mode ≤ 2) :
    smInv [txVm, frameVm mode] (initSm mode) := by
  intro i hi hbit mv hmv
  unfold initSm at hbit
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  rcases List.mem_cons.mp hmv with rfl | hmv'
  · have ht := hbit.1
    rw [tx_consts_ok.2.2, stayOfVm_testBit] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    exact ht.2
  · rw [List.mem_singleton.mp hmv']
    have hf := hbit.2
    rw [(frame_consts_ok hm).2.2, stayOfVm_testBit] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    exact hf.2

private theorem smInv_step {masks : List Nat} {sm vm : Nat}
    (h : smInv masks sm) : smInv (vm :: masks) (Nat.land sm (stayOfVm vm)) := by
  intro i hi hbit mv hmv
  change (sm &&& stayOfVm vm).testBit i = true at hbit
  rw [Nat.testBit_and, Bool.and_eq_true] at hbit
  rcases List.mem_cons.mp hmv with rfl | hmv'
  · have hs := hbit.2
    rw [stayOfVm_testBit] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact hs.2
  · exact h i hi hbit.1 mv hmv'

-- Soundness of searchPairs, runPartners, runRemSingles, windowFast
private def pairItemOf (ab : RowF × RowF) : PairItem :=
  ⟨ab.1.vm, ab.2.vm, Nat.lor ab.1.em ab.2.em, ab.1.q + ab.2.q, ab.1.rise, ab.1.stay, ab.2.rise, ab.2.stay⟩

private def pairsQ : List (RowF × RowF) → Nat
  | [] => 0
  | ab :: rest => ab.1.q + ab.2.q + pairsQ rest

private def pairsEm (init : Nat) : List (RowF × RowF) → Nat
  | [] => init
  | ab :: rest => pairsEm (Nat.lor init (Nat.lor ab.1.em ab.2.em)) rest

private def pairsCm (init : List Nat) : List (RowF × RowF) → List Nat
  | [] => init
  | ab :: rest => pairsCm (Nat.lor ab.1.vm ab.2.vm :: init) rest

private def pairsValid (em sm : Nat) : List (RowF × RowF) → Prop
  | [] => True
  | ab :: rest =>
    Nat.land em (Nat.lor ab.1.em ab.2.em) = 0 ∧
    Nat.land sm ab.1.rise = 0 ∧
    Nat.land (Nat.land sm ab.1.stay) ab.2.rise = 0 ∧
    pairsValid (Nat.lor em (Nat.lor ab.1.em ab.2.em)) (Nat.land (Nat.land sm ab.1.stay) ab.2.stay) rest

private theorem pairsValid_disj {em sm : Nat} {ds : List (RowF × RowF)}
    (hv : pairsValid em sm ds) : ∀ ab ∈ ds, Nat.land em (Nat.lor ab.1.em ab.2.em) = 0 := by
  induction ds generalizing em sm with
  | nil => intro _ h; simp at h
  | cons ab rest ih =>
    obtain ⟨h0, _, _, hrest⟩ := hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h0
    · exact (land_lor_zero_left (ih hrest x hx')).1

private theorem pairsQ_le {ds : List (RowF × RowF)} {ab : RowF × RowF} (h : ab ∈ ds) :
    ab.1.q + ab.2.q ≤ pairsQ ds := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp [pairsQ]
    · have := ih h'; simp [pairsQ]; omega

private theorem fits_all {rows G : List Nat} (h : PM rows G) {ds : List (RowF × RowF)}
    (hd : ∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0) (hlen : G.length + ds.length ≤ 7) :
    Paintable 6 (flatV ds ++ rows) ∨ ∀ ab ∈ ds, hitP G (pairItemOf ab) = true := by
  by_cases hx : ∃ ab ∈ ds, hitP G (pairItemOf ab) = false
  · obtain ⟨ab, hab, hf⟩ := hx
    obtain ⟨h1, h2⟩ := hitP_false hf
    exact Or.inl (paintable_of_fit h hd hlen hab h1 h2)
  · right; intro ab hab
    cases hb : hitP G (pairItemOf ab)
    · exact absurd ⟨ab, hab, hb⟩ hx
    · rfl

private theorem Paintable_perm {k : Nat} {r1 r2 : List Nat} (h : Paintable k r1) (hp : r1.Perm r2) : Paintable k r2 := by
  obtain ⟨gs, h1, h2, h3⟩ := h
  exact ⟨gs, h1, h2.trans hp, h3⟩

private def SchSound (n : Nat) : Prop :=
  ∀ (ds : List (RowF × RowF)) (remQ em sm : Nat) (cm G1 G2 rows : List Nat) (items : List PairItem),
    ds.length = n + 1 → cm.length + ds.length = 7 → remQ = pairsQ ds →
    items.Pairwise (fun x y => y.avm ≤ x.avm) → ds.Pairwise (fun x y => x.1.vm < y.1.vm) →
    (∀ ab ∈ ds, pairItemOf ab ∈ items) → pairsValid em sm ds →
    (∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0) → PM rows G1 → PM rows G2 →
    G1.length + ds.length ≤ 7 → G2.length + ds.length ≤ 7 →
    sch n remQ em sm cm G1 G2 items = true →
    Paintable 6 (flatV ds ++ rows) ∨ endFast (pairsEm em ds) (pairsCm cm ds) = true

private theorem smOk_of {sm : Nat} {ab : RowF × RowF} (h1 : Nat.land sm ab.1.rise = 0)
    (h2 : Nat.land (Nat.land sm ab.1.stay) ab.2.rise = 0) : smOk sm (pairItemOf ab) = true := by
  unfold smOk
  rw [andB_eq, Bool.and_eq_true]
  exact ⟨Nat.beq_eq.mpr h1, Nat.beq_eq.mpr h2⟩

private theorem goL_sound {n : Nat} (ih : SchSound n) {chk : PairItem → Bool} {ab : RowF × RowF}
    {ds : List (RowF × RowF)} {remQ em sm : Nat} {cm G1 G2 rows : List Nat} {v : List PairItem}
    (hlen : ds.length = n + 1) (hcm : cm.length + (ab :: ds).length = 7) (hq : remQ = pairsQ (ab :: ds))
    (hpw : v.Pairwise fun x y => x.avm ≤ y.avm) (hds : (ab :: ds).Pairwise fun x y => x.1.vm < y.1.vm)
    (hmem : ∀ x ∈ ab :: ds, pairItemOf x ∈ v) (hv : pairsValid em sm (ab :: ds))
    (hd : ∀ x ∈ ab :: ds, Nat.land x.1.vm x.2.vm = 0) (hP1 : PM rows G1) (hP2 : PM rows G2)
    (hl1 : G1.length + (ab :: ds).length ≤ 7) (hl2 : G2.length + (ab :: ds).length ≤ 7)
    (hchk : chk (pairItemOf ab) = true) (h : goL (sch n) chk remQ em sm cm G1 G2 v = true) :
    Paintable 6 (flatV (ab :: ds) ++ rows) ∨ endFast (pairsEm em (ab :: ds)) (pairsCm cm (ab :: ds)) = true := by
  obtain ⟨_, _, _, hvR⟩ := hv
  obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hds
  have hdab := hd ab List.mem_cons_self
  have hdba : Nat.land ab.2.vm ab.1.vm = 0 := (Nat.and_comm ab.2.vm ab.1.vm).trans hdab
  have hrq : remQ - (pairItemOf ab).pq = pairsQ ds := by
    simp only [pairItemOf, hq, pairsQ]; omega
  obtain ⟨sub, h1, h2, h3⟩ := goL_mem h (hmem ab List.mem_cons_self) hpw hchk
  have hsub : ∀ x ∈ ds, pairItemOf x ∈ sub := by
    intro x hx
    refine h1 _ (hmem x (List.mem_cons_of_mem _ hx)) (hh x hx) ?_ (pairsValid_disj hvR x hx)
    rw [hrq]; exact pairsQ_le hx
  obtain ⟨y, hy⟩ : ∃ y, y ∈ ds := List.exists_mem_of_length_pos (by omega)
  have h4 := nonE_of_mem (hsub y hy) h3
  simp only [List.length_cons] at hcm hl1 hl2
  have hr := ih ds _ _ _ _ _ _ (ab.2.vm :: ab.1.vm :: rows) sub hlen
    (by simp only [List.length_cons]; omega) hrq h2 ht hsub hvR (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    (PM_ins ab.2.vm (PM_ins ab.1.vm hP1))
    (PM_perm (PM_ins ab.1.vm (PM_ins ab.2.vm hP2)) (List.Perm.swap _ _ _))
    (by have := insL2_length_le hdab G1; omega)
    (by have := insL2_length_le hdba G2; omega) h4
  rcases hr with hp | he
  · refine Or.inl (Paintable_perm hp ?_)
    simp only [flatV, List.flatMap_cons, List.cons_append, List.nil_append]
    refine List.perm_middle.trans ?_
    refine (List.Perm.cons _ List.perm_middle).trans ?_
    exact List.Perm.swap _ _ _
  · exact Or.inr he

private theorem sch_sound (n : Nat) : SchSound n := by
  induction n with
  | zero =>
    intro ds remQ em sm cm G1 G2 rows items hlen hcm hq hpw hds hmem hv hd hP1 hP2 hl1 hl2 h
    rcases fits_all hP1 hd hl1 with hp | hf1
    · exact Or.inl hp
    rcases fits_all hP2 hd hl2 with hp | hf2
    · exact Or.inl hp
    match ds, hlen with
    | [ab], _ =>
      right
      obtain ⟨_, hr, hb, _⟩ := hv
      have hmab : ab ∈ [ab] := List.mem_cons_self
      exact go1_mem (it := pairItemOf ab) (by simpa using hcm) h (hmem ab hmab) (by simp [hq, pairItemOf, pairsQ])
        (smOk_of hr hb) (hf1 ab hmab) (hf2 ab hmab)
  | succ n ih =>
    intro ds remQ em sm cm G1 G2 rows items hlen hcm hq hpw hds hmem hv hd hP1 hP2 hl1 hl2 h
    rcases fits_all hP1 hd hl1 with hp | hf1
    · exact Or.inl hp
    rcases fits_all hP2 hd hl2 with hp | hf2
    · exact Or.inl hp
    change filterA (hitP G1) items [] (fun v => filterK (hitP G2) v fun v =>
      goL (sch n) (smOk sm) remQ em sm cm G1 G2 v) = true at h
    rw [filterA_eq, filterK_eq, List.append_nil] at h
    match ds, hlen with
    | ab :: ds', hlen =>
      refine goL_sound ih (by simpa using hlen) hcm hq ?_ hds ?_ hv hd hP1 hP2 hl1 hl2
        (smOk_of hv.2.1 hv.2.2.1) h
      · refine List.Pairwise.sublist List.filter_sublist ?_
        rw [List.pairwise_reverse]
        exact hpw.sublist List.filter_sublist
      · intro x hx
        rw [List.mem_filter, List.mem_reverse, List.mem_filter]
        exact ⟨⟨hmem x hx, hf1 x hx⟩, hf2 x hx⟩

private theorem schTop_sound {n : Nat} {ds : List (RowF × RowF)} {remQ em sm : Nat} {cm G1 G2 rows : List Nat}
    {items : List PairItem} (hlen : ds.length = n + 2) (hcm : cm.length + ds.length = 7) (hq : remQ = pairsQ ds)
    (hpw : items.Pairwise fun x y => x.avm ≤ y.avm) (hds : ds.Pairwise fun x y => x.1.vm < y.1.vm)
    (hmem : ∀ ab ∈ ds, pairItemOf ab ∈ items) (hv : pairsValid em sm ds)
    (hd : ∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0) (hlt : ∀ ab ∈ ds, ab.1.vm < 4096 ∧ ab.2.vm < 4096) (hP1 : PM rows G1) (hP2 : PM rows G2)
    (hl1 : G1.length + ds.length ≤ 7) (hl2 : G2.length + ds.length ≤ 7)
    (h : schTop n 0 16777216 remQ em sm cm G1 G2 items = true) :
    Paintable 6 (flatV ds ++ rows) ∨ endFast (pairsEm em ds) (pairsCm cm ds) = true := by
  rcases fits_all hP1 hd hl1 with hp | hf1
  · exact Or.inl hp
  rcases fits_all hP2 hd hl2 with hp | hf2
  · exact Or.inl hp
  unfold schTop at h
  simp only [filterA_eq, List.append_nil] at h
  match ds, hlen with
  | ab :: ds', hlen =>
    refine goL_sound (sch_sound n) (by simpa using hlen) hcm hq ?_ hds ?_ hv hd hP1 hP2 hl1 hl2 ?_ h
    · rw [List.pairwise_reverse]
      refine List.Pairwise.sublist List.filter_sublist ?_
      rw [List.pairwise_reverse]
      exact hpw.sublist List.filter_sublist
    · intro x hx
      simp only [List.mem_reverse, List.mem_filter]
      exact ⟨⟨hmem x hx, hf1 x hx⟩, hf2 x hx⟩
    · refine winOk_iff.mpr ⟨Nat.zero_le _, ?_, smOk_of hv.2.1 hv.2.2.1⟩
      have := hlt ab List.mem_cons_self
      change ab.1.vm * 4096 + ab.2.vm < _
      omega


private theorem runRemSingles_sound (nPairs : Nat) :
    ∀ (srest : List RowF) (remQ em sm prevVm : Nat) (srows : List Nat) (cands : List RowF),
      runRemSingles nPairs 0 999 0 16777216 srest.length remQ em sm prevVm srows cands = true →
      (∀ s ∈ srest, s ∈ cands) →
      (∀ s ∈ srest, s.q ≤ remQ) →
      (∀ s ∈ srest, Nat.land em s.em = 0) →
      (∀ i (hi : i < srest.length),
        let pre := srest.take i
        let emI := pre.foldl (fun a r => Nat.lor a r.em) em
        let smI := pre.foldl (fun a r => Nat.land a r.stay) sm
        let srowsI := pre.reverse.map RowF.vm ++ srows
        let prevI := match pre.getLast? with | none => prevVm | some r => r.vm
        prevI < srest[i].vm ∧
        Nat.land emI srest[i].em = 0 ∧
        Nat.land smI srest[i].rise = 0 ∧
        allHits srest[i].vm srowsI = true) →
      (srest.map RowF.q).sum ≤ remQ →
      runPartners nPairs 0 999 0 16777216 (remQ - (srest.map RowF.q).sum)
        (srest.foldl (fun a r => Nat.lor a r.em) em)
        (srest.foldl (fun a r => Nat.land a r.stay) sm)
        (srest.reverse.map RowF.vm ++ srows) cands = true := by
  intro srest
  induction srest with
  | nil =>
    intro remQ em sm prevVm srows cands h _ _ _ _ _
    simpa [runRemSingles] using h
  | cons s ss ih =>
    intro remQ em sm prevVm srows cands h hcands _ _ hstep hsum
    have h0 := hstep 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.reverse_nil, List.map_nil, List.nil_append,
      List.getLast?_nil, List.getElem_cons_zero] at h0
    have hq0 : s.q ≤ remQ := by simp at hsum; omega
    have hs_mem : s ∈ (filterR remQ em cands).filter fun r =>
        !Nat.ble r.vm prevVm && Nat.beq (Nat.land sm r.rise) 0 && allHits r.vm srows := by
      rw [List.mem_filter, mem_filterR]
      refine ⟨⟨hcands s List.mem_cons_self, hq0, h0.2.1⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', ble_false_iff, Nat.beq_eq]
      exact ⟨⟨h0.1, h0.2.2.1⟩, h0.2.2.2⟩
    unfold runRemSingles at h
    have h1 := List.all_eq_true.mp h s hs_mem
    simp only [forceN_eq] at h1
    have hih := ih (remQ - s.q) (Nat.lor em s.em) (Nat.land sm s.stay) s.vm (s.vm :: srows) cands h1
      (fun x hx => hcands x (List.mem_cons_of_mem _ hx))
      (fun x hx => by
        have hxle : x.q ≤ (ss.map RowF.q).sum := by
          clear * - hx
          induction ss with
          | nil => simp at hx
          | cons y ys ihy =>
            rcases List.mem_cons.mp hx with rfl | h'
            · simp
            · have := ihy h'; simp; omega
        simp at hsum; omega)
      (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hstepj := hstep (j + 1) (by simpa using hj)
        have hemj := hstepj.2.1
        clear * - hemj
        have hpre : (s :: ss).take (j + 1) = s :: ss.take j := rfl
        rw [hpre, List.foldl_cons] at hemj
        have hmono : ∀ (l : List RowF) (a b : Nat),
            Nat.land (l.foldl (fun acc r => Nat.lor acc r.em) a) b = 0 → Nat.land a b = 0 := by
          intro l; induction l with
          | nil => intro a b h; exact h
          | cons y ys ihl => intro a b h; exact (land_lor_zero_left (ihl _ _ h)).1
        exact hmono (ss.take j) (Nat.lor em s.em) ss[j].em hemj)
      (fun j hj => by
        have hstepj := hstep (j + 1) (by simpa using hj)
        have hpre : (s :: ss).take (j + 1) = s :: ss.take j := rfl
        have hlast : (match (s :: ss.take j).getLast? with | none => prevVm | some r => r.vm) =
            (match (ss.take j).getLast? with | none => s.vm | some r => r.vm) := by
          cases htl : ss.take j with
          | nil => rfl
          | cons y ys =>
            simp [List.getLast?_cons]
        simpa [hpre, List.foldl_cons, List.reverse_cons, List.map_append, List.append_assoc, hlast] using hstepj)
      (by simp at hsum; omega)
    simpa [List.map_cons, List.sum_cons, Nat.sub_sub, List.foldl_cons, List.reverse_cons, List.append_assoc] using hih

private theorem windowFast_sound {m q mode : Nat}
    (hm10 : 10 ≤ m) (hm12 : m ≤ 12)
    (hwin : windowFast m q mode 0 999 0 999 0 999 0 16777216 = true)
    (r0 r1 : RowF) (srest : List RowF) (partner : RowF) (ds : List (RowF × RowF))
    (hsrest_len : srest.length = 12 - m)
    (hds_len : ds.length = m - 8)
    (hmem_s : ∀ r ∈ r0 :: r1 :: srest, r ∈ poolF q)
    (hmem_p : partner ∈ poolF q)
    (hmem_d : ∀ ab ∈ ds, ab.1 ∈ poolF q ∧ ab.2 ∈ poolF q)
    (hq_tot : r0.q + r1.q + (srest.map RowF.q).sum + partner.q + pairsQ ds = q)
    (hdisj_init : ∀ r ∈ r0 :: r1 :: srest ++ [partner] ++ ds.flatMap (fun ab => [ab.1, ab.2]),
      Nat.land (initEm mode) r.em = 0)
    (hdisj_pair : (r0 :: r1 :: srest ++ [partner] ++ ds.flatMap (fun ab => [ab.1, ab.2])).Pairwise
      fun a b => Nat.land a.em b.em = 0)
    (hcan_r0 : Nat.land (initSm mode) r0.rise = 0)
    (hcan_r1 : Nat.land (Nat.land (initSm mode) r0.stay) r1.rise = 0)
    (hr01_lt : r0.vm < r1.vm)
    (hr01_hit : Nat.land r1.vm r0.vm ≠ 0)
    (hstep_s : ∀ i (hi : i < srest.length),
      let pre := srest.take i
      let emI := pre.foldl (fun a r => Nat.lor a r.em) (Nat.lor (Nat.lor (initEm mode) r0.em) r1.em)
      let smI := pre.foldl (fun a r => Nat.land a r.stay) (Nat.land (Nat.land (initSm mode) r0.stay) r1.stay)
      let srowsI := pre.reverse.map RowF.vm ++ [r1.vm, r0.vm]
      let prevI := match pre.getLast? with | none => r1.vm | some r => r.vm
      prevI < srest[i].vm ∧
      Nat.land emI srest[i].em = 0 ∧
      Nat.land smI srest[i].rise = 0 ∧
      allHits srest[i].vm srowsI = true)
    (hp_disj_tx : Nat.land partner.vm txVm = 0)
    (hp_can : Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode)) partner.rise = 0)
    (hp_hit : allHits txVm ((r0 :: r1 :: srest).reverse.map RowF.vm) = true ∨
              allHits partner.vm ((r0 :: r1 :: srest).reverse.map RowF.vm) = true)
    (hds_pw : ds.Pairwise fun x y => x.1.vm < y.1.vm)
    (hds_anchor : ∀ ab ∈ ds, allHits ab.1.vm ((r0 :: r1 :: srest).reverse.map RowF.vm) = true)
    (hds_disj : ∀ ab ∈ ds, Nat.land ab.1.vm ab.2.vm = 0)
    (hds_ori : ∀ ab ∈ ds, allHits ab.2.vm ((r0 :: r1 :: srest).reverse.map RowF.vm) = false ∨ ab.1.vm < ab.2.vm)
    (hds_valid : pairsValid
      (Nat.lor ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) partner.em)
      (Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode)) partner.stay)
      ds) :
    let allS := r0 :: r1 :: srest
    let srows := allS.reverse.map RowF.vm
    let emAfterP := Nat.lor (allS.foldl (fun a r => Nat.lor a r.em) (initEm mode)) partner.em
    Paintable (6 - (m - 8)) (partner.vm :: txVm :: srows) ∨
    (∃ k ≤ ds.length,
      Paintable (6 - (ds.length - k))
        (((ds.take k).reverse.flatMap fun ab => [ab.1.vm, ab.2.vm]) ++ partner.vm :: txVm :: srows)) ∨
    endFast (pairsEm emAfterP ds) (pairsCm (Nat.lor txVm partner.vm :: srows) ds) = true := by
  dsimp only
  have hdisj_fold : ∀ (l : List RowF) (a b : Nat),
      Nat.land a b = 0 → (∀ x ∈ l, Nat.land x.em b = 0) →
      Nat.land (l.foldl (fun acc r => Nat.lor acc r.em) a) b = 0 := by
    intro l
    induction l with
    | nil => intro a b h _; exact h
    | cons x xs ih =>
      intro a b ha hxs
      rw [List.foldl_cons]
      apply ih
      · exact land_lor_zero_of ha (hxs x List.mem_cons_self)
      · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
  have hlen_c0 : (filterR q (initEm mode) (poolF q)).length ≤ 495 :=
    ((filterR_sublist q (initEm mode) (poolF q)).length_le).trans (poolF_len q)
  have hwin0 := all_take_drop_ge _ _ 999 hwin (by
    have hfl := (List.filter_sublist (l := filterR q (initEm mode) (poolF q)) (p := fun r => Nat.beq (Nat.land (initSm mode) r.rise) 0)).length_le
    omega)
  have hr0_c0 : r0 ∈ filterR q (initEm mode) (poolF q) := by
    rw [mem_filterR]
    exact ⟨hmem_s r0 List.mem_cons_self, by omega, hdisj_init r0 List.mem_cons_self⟩
  have hr0_s0 : r0 ∈ (filterR q (initEm mode) (poolF q)).filter fun r => Nat.beq (Nat.land (initSm mode) r.rise) 0 := by
    rw [List.mem_filter]; exact ⟨hr0_c0, Nat.beq_eq.mpr hcan_r0⟩
  have hwin1 := List.all_eq_true.mp hwin0 r0 hr0_s0
  simp only [forceN_eq] at hwin1
  have hwin1' := all_take_drop_ge _ _ 999 hwin1 (by
    have hfl1 := (List.filter_sublist (l := filterR (q - r0.q) (Nat.lor (initEm mode) r0.em) (filterR q (initEm mode) (poolF q)))
      (p := fun r1 => !Nat.ble r1.vm r0.vm && Nat.beq (Nat.land (Nat.land (initSm mode) r0.stay) r1.rise) 0 && !Nat.beq (Nat.land r1.vm r0.vm) 0)).length_le
    have hfl2 := (filterR_sublist (q - r0.q) (Nat.lor (initEm mode) r0.em) (filterR q (initEm mode) (poolF q))).length_le
    omega)
  have h01_disj : Nat.land r0.em r1.em = 0 :=
    (List.pairwise_cons.mp hdisj_pair).1 r1 (List.mem_cons_self)
  have hr1_c0 : r1 ∈ filterR q (initEm mode) (poolF q) := by
    rw [mem_filterR]
    exact ⟨hmem_s r1 (List.mem_cons_of_mem _ List.mem_cons_self), by omega,
      hdisj_init r1 (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have hr1_s1 : r1 ∈ (filterR (q - r0.q) (Nat.lor (initEm mode) r0.em) (filterR q (initEm mode) (poolF q))).filter fun r1 =>
      !Nat.ble r1.vm r0.vm && Nat.beq (Nat.land (Nat.land (initSm mode) r0.stay) r1.rise) 0 && !Nat.beq (Nat.land r1.vm r0.vm) 0 := by
    rw [List.mem_filter, mem_filterR]
    refine ⟨⟨hr1_c0, by omega, ?_⟩, ?_⟩
    · exact hdisj_fold [r0] (initEm mode) r1.em (hdisj_init r1 (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact h01_disj)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', ble_false_iff, Nat.beq_eq]
      refine ⟨⟨hr01_lt, hcan_r1⟩, ?_⟩
      cases hb : Nat.beq (Nat.land r1.vm r0.vm) 0
      · rfl
      · exfalso; exact hr01_hit (Nat.beq_eq.mp hb)
  have hwin2 := List.all_eq_true.mp hwin1' r1 hr1_s1
  rw [← hsrest_len] at hwin2
  have hrem := runRemSingles_sound (m - 8) srest (q - r0.q - r1.q)
    (Nat.lor (Nat.lor (initEm mode) r0.em) r1.em)
    (Nat.land (Nat.land (initSm mode) r0.stay) r1.stay)
    r1.vm [r1.vm, r0.vm] (filterR q (initEm mode) (poolF q)) hwin2
    (fun s hs => by
      rw [mem_filterR]
      have hsq : s.q ≤ (srest.map RowF.q).sum := by
        clear * - hs
        induction srest with
        | nil => simp at hs
        | cons y ys ihy =>
          rcases List.mem_cons.mp hs with rfl | h'
          · simp
          · have := ihy h'; simp; omega
      exact ⟨hmem_s s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)), by omega,
        hdisj_init s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hs))))⟩)
    (fun s hs => by
      have hsq : s.q ≤ (srest.map RowF.q).sum := by
        clear * - hs
        induction srest with
        | nil => simp at hs
        | cons y ys ihy =>
          rcases List.mem_cons.mp hs with rfl | h'
          · simp
          · have := ihy h'; simp; omega
      omega)
    (fun s hs => by
      have h0s : Nat.land r0.em s.em = 0 :=
        (List.pairwise_cons.mp hdisj_pair).1 s (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hs)))
      have h1s : Nat.land r1.em s.em = 0 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pair).2).1 s (List.mem_append_left _ (List.mem_append_left _ hs))
      exact hdisj_fold [r0, r1] (initEm mode) s.em
        (hdisj_init s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hs)))))
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact h0s; rw [List.mem_singleton.mp hx']; exact h1s))
    hstep_s (by omega)
  have hrev_eq : srest.reverse.map RowF.vm ++ [r1.vm, r0.vm] = (r0 :: r1 :: srest).reverse.map RowF.vm := by
    simp [List.reverse_cons, List.map_append, List.append_assoc]
  have hem_s_eq : srest.foldl (fun a r => Nat.lor a r.em) (Nat.lor (Nat.lor (initEm mode) r0.em) r1.em) =
      (r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode) := rfl
  have hsm_s_eq : srest.foldl (fun a r => Nat.land a r.stay) (Nat.land (Nat.land (initSm mode) r0.stay) r1.stay) =
      (r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode) := rfl
  rw [hrev_eq, hem_s_eq, hsm_s_eq] at hrem
  unfold runPartners at hrem
  rw [forceList_eq] at hrem
  have hrem' := all_take_drop_ge _ _ 999 hrem (by
    have hfl1 := (List.filter_sublist (l := filterR (q - r0.q - r1.q - (srest.map RowF.q).sum)
      ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (filterR q (initEm mode) (poolF q)))
      (p := fun p => Nat.beq (Nat.land p.vm txVm) 0 &&
        Nat.beq (Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode)) p.rise) 0 &&
        (allHits txVm ((r0 :: r1 :: srest).reverse.map RowF.vm) || allHits p.vm ((r0 :: r1 :: srest).reverse.map RowF.vm)))).length_le
    have hfl2 := (filterR_sublist (q - r0.q - r1.q - (srest.map RowF.q).sum)
      ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (filterR q (initEm mode) (poolF q))).length_le
    omega)
  have hp_cAll : partner ∈ filterR (q - r0.q - r1.q - (srest.map RowF.q).sum)
      ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (filterR q (initEm mode) (poolF q)) := by
    rw [mem_filterR, mem_filterR]
    refine ⟨⟨hmem_p, by omega, hdisj_init partner (by simp)⟩, by omega, ?_⟩
    apply hdisj_fold (r0 :: r1 :: srest) (initEm mode) partner.em (hdisj_init partner (by simp))
    intro x hx
    have hpw_sp := (List.pairwise_append.mp (List.pairwise_append.mp hdisj_pair).1).2.2
    exact hpw_sp x hx partner List.mem_cons_self
  have hp_in_pList : partner ∈ (filterR (q - r0.q - r1.q - (srest.map RowF.q).sum)
      ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (filterR q (initEm mode) (poolF q))).filter
      (fun p => Nat.beq (Nat.land p.vm txVm) 0 &&
        Nat.beq (Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode)) p.rise) 0 &&
        (allHits txVm ((r0 :: r1 :: srest).reverse.map RowF.vm) || allHits p.vm ((r0 :: r1 :: srest).reverse.map RowF.vm))) := by
    rw [List.mem_filter]
    refine ⟨hp_cAll, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]
    exact ⟨⟨hp_disj_tx, hp_can⟩, hp_hit⟩
  have hpart := List.all_eq_true.mp hrem' partner hp_in_pList
  simp only [forceN_eq, filterK_eq, buildK_eq, insAll_eq] at hpart
  have hP0 : ∀ rs : List Nat, PM rs (rs.foldl (fun G r => insL r G) []) := fun rs =>
    PM_perm (PM_foldl (rs := rs) PM_nil) (by simpa using List.reverse_perm rs)
  generalize hbb : (Nat.ble _ 6 || Nat.ble _ 6) = bb at hpart
  cases bb
  · dsimp only at hpart
    right
    generalize hsr : (r0 :: r1 :: srest).reverse.map RowF.vm = srows at *
    have hsr_len : srows.length = 14 - m := by rw [← hsr]; simp [hsrest_len]; omega
    let emAfterP := Nat.lor ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) partner.em
    let smAfterP := Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.land a r.stay) (initSm mode)) partner.stay
    let rq1 := q - r0.q - r1.q - (srest.map RowF.q).sum - partner.q
    let cAll := filterR (q - r0.q - r1.q - (srest.map RowF.q).sum)
      ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (filterR q (initEm mode) (poolF q))
    let c2 := cAll.filter fun r => Bool.rec false (Nat.ble r.q rq1) (Nat.beq (Nat.land emAfterP r.em) 0)
    have hc2_sorted : c2.Pairwise fun a b => a.vm < b.vm :=
      ((poolF_sorted q).sublist (filterR_sublist _ _ _)).sublist (List.filter_sublist.trans (filterR_sublist _ _ _))
    have hc2_mem : ∀ x ∈ ds.flatMap (fun ab => [ab.1, ab.2]), x ∈ c2 := by
      intro x hx
      obtain ⟨ab, hab, hxab⟩ := List.mem_flatMap.mp hx
      have hxp : x ∈ poolF q := by
        rcases List.mem_cons.mp hxab with rfl | hx'
        · exact (hmem_d ab hab).1
        · rw [List.mem_singleton.mp hx']; exact (hmem_d ab hab).2
      have hxq : x.q ≤ rq1 := by
        have hqab := pairsQ_le hab
        have hxle : x.q ≤ ab.1.q + ab.2.q := by
          rcases List.mem_cons.mp hxab with rfl | hx'
          · omega
          · rw [List.mem_singleton.mp hx']; omega
        omega
      have hx_em0 : Nat.land (initEm mode) x.em = 0 :=
        hdisj_init x (List.mem_append_right _ hx)
      have hx_ems : Nat.land ((r0 :: r1 :: srest).foldl (fun a r => Nat.lor a r.em) (initEm mode)) x.em = 0 := by
        apply hdisj_fold (r0 :: r1 :: srest) (initEm mode) x.em hx_em0
        intro y hy
        have hpw_sd := (List.pairwise_append.mp hdisj_pair).2.2
        exact hpw_sd y (List.mem_append_left _ hy) x hx
      have hx_emp : Nat.land partner.em x.em = 0 := by
        have hpw_sd := (List.pairwise_append.mp hdisj_pair).2.2
        exact hpw_sd partner (List.mem_append_right _ List.mem_cons_self) x hx
      have hx_em1 : Nat.land emAfterP x.em = 0 := land_lor_zero_of hx_ems hx_emp
      rw [List.mem_filter, mem_filterR, mem_filterR]
      refine ⟨⟨⟨hxp, by omega, hx_em0⟩, by omega, hx_ems⟩, ?_⟩
      rw [Nat.beq_eq.mpr hx_em1]; exact Nat.ble_eq.mpr hxq
    have hds_items : ∀ ab ∈ ds, pairItemOf ab ∈ buildS
        (c2.filter fun r => Bool.rec true false (allHits r.vm srows)) rq1 (c2.filter fun r => allHits r.vm srows) := by
      intro ab hab
      have ha2 : ab.1 ∈ c2 := hc2_mem ab.1 (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)
      have hb2 : ab.2 ∈ c2 := hc2_mem ab.2 (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)
      refine buildS_mem (hc2_sorted.sublist List.filter_sublist)
        (List.mem_filter.mpr ⟨ha2, hds_anchor ab hab⟩) ?_ ?_
      · cases hh : allHits ab.2.vm srows
        · left; exact List.mem_filter.mpr ⟨hb2, by rw [hh]⟩
        · right
          refine ⟨List.mem_filter.mpr ⟨hb2, hh⟩, ?_⟩
          rcases hds_ori ab hab with h' | h'
          · rw [hh] at h'; exact absurd h' (by simp)
          · exact h'
      · unfold pairCond
        rw [Bool.and_eq_true]
        exact ⟨Nat.beq_eq.mpr (hds_disj ab hab), Nat.ble_eq.mpr (by have := pairsQ_le hab; omega)⟩
    generalize hc : (Nat.ble _ 7 && Nat.ble _ 7) = c at hpart
    cases c
    · exact absurd hpart (by simp)
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    have hres := schTop_sound (rows := partner.vm :: txVm :: srows) (n := m - 8 - 2) (ds := ds) (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
      (buildS_pw (hc2_sorted.sublist List.filter_sublist)) hds_pw hds_items hds_valid hds_disj
      (fun ab hab => by have := (poolF_ok q ab.1 (hmem_d ab hab).1).1; have := (poolF_ok q ab.2 (hmem_d ab hab).2).1; omega)
      (hP0 _) (PM_perm (hP0 _) (List.reverse_perm _)) (by omega) (by omega) hpart
    rcases hres with hp | he
    · refine Or.inl ⟨ds.length, Nat.le_refl _, ?_⟩
      rw [Nat.sub_self, List.take_length]
      exact Paintable_perm hp (List.Perm.append_right _ ((List.reverse_perm ds).symm.flatMap_right _))
    · exact Or.inr he
  · left
    rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hbb
    rcases hbb with h' | h'
    · exact PM_paintable (hP0 _) (by omega)
    · exact PM_paintable (PM_perm (hP0 _) (List.reverse_perm _)) (by omega)

end C00TwoOnlyBundle_FastKernel
end

section
/- A lexicographically minimal packing has no inverted columns
with the same incidence in all earlier rows. -/

open Finset
open scoped Classical

namespace C00TwoOnlyBundle_PackedColumns

variable {X : Type} [DecidableEq X]

private def code (e : X ≃ Fin 12) (s : Finset X) : Nat := ∑ x ∈ s, 2 ^ (e x).val

theorem bit_iff (e : X ≃ Fin 12) (s : Finset X) (i : Nat) :
    (code e s).testBit i = true ↔ ∃ x ∈ s, (e x).val = i := by
  let f : X ↪ Nat := ⟨fun x => (e x).val, fun a b h => e.injective (Fin.ext h)⟩
  have he : code e s = ∑ j ∈ s.map f, 2 ^ j := by simp [code,f] <;> rfl
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow,mem_map] <;> rfl

theorem code_injective (e : X ≃ Fin 12) : Function.Injective (code e) := by
  intro s t he
  ext v
  constructor
  · intro hv
    have hbit := (bit_iff e s (e v).val).mpr ⟨v,hv,rfl⟩
    rw [he] at hbit
    obtain ⟨w,hw,h⟩ := (bit_iff e t (e v).val).mp hbit
    exact e.injective (Fin.ext h) ▸ hw
  · intro hv
    have hbit := (bit_iff e t (e v).val).mpr ⟨v,hv,rfl⟩
    rw [← he] at hbit
    obtain ⟨w,hw,h⟩ := (bit_iff e s (e v).val).mp hbit
    exact e.injective (Fin.ext h) ▸ hw

private theorem swap_invariant (e : X ≃ Fin 12) {u v : X} {s : Finset X}
    (hs : u ∈ s ↔ v ∈ s) : code ((Equiv.swap u v).trans e) s = code e s := by
  let f := Equiv.swap u v
  have hmem (a : X) : f a ∈ s ↔ a ∈ s := by
    by_cases h : a = u
    · subst a
      simpa [f] using hs.symm
    by_cases h' : a = v
    · subst a
      simpa [f] using hs
    simp [f,Equiv.swap_apply_of_ne_of_ne h h']
  have hmap : s.map f.toEmbedding = s := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (hmem b).2 hb
    · intro ha
      exact ⟨f a,(hmem a).2 ha,by simp [f]⟩
  have hsum : (∑ a ∈ s.map f.toEmbedding, 2 ^ (e a).val) =
      ∑ a ∈ s, 2 ^ (e (f a)).val := sum_map _ _ _
  change (∑ a ∈ s, 2 ^ (e (f a)).val) = ∑ a ∈ s, 2 ^ (e a).val
  rw [← hsum,hmap]

private theorem swap_reduces (e : X ≃ Fin 12) {u v : X} {s : Finset X}
    (hu : u ∉ s) (hv : v ∈ s) (he : (e u).val < (e v).val) :
    code ((Equiv.swap u v).trans e) s < code e s := by
  let f := Equiv.swap u v
  have hsum : (∑ a ∈ s.erase v, 2 ^ (e (f a)).val) = ∑ a ∈ s.erase v, 2 ^ (e a).val := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨hav,has⟩ := mem_erase.mp ha
    have hau : a ≠ u := fun hx => hu (hx ▸ has)
    rw [show f a = a from Equiv.swap_apply_of_ne_of_ne hau hav]
  have hpow : (2 : Nat) ^ (e u).val < 2 ^ (e v).val :=
    Nat.pow_lt_pow_right (by decide) he
  change (∑ a ∈ s, 2 ^ (e (f a)).val) < ∑ a ∈ s, 2 ^ (e a).val
  rw [← add_sum_erase s (fun a => 2 ^ (e (f a)).val) hv,
    ← add_sum_erase s (fun a => 2 ^ (e a).val) hv, hsum]
  simpa [f] using Nat.add_lt_add_right hpow (∑ a ∈ s.erase v, 2 ^ (e a).val)

private def word (e : X ≃ Fin 12) (rows : List (Finset X)) : List Nat := rows.map (code e)

theorem first_difference (before : List Nat) (a b : Nat) (xs ys : List Nat) (h : a < b) :
    before ++ a :: xs < before ++ b :: ys := by
  apply (List.lt_iff_lex_lt _ _).mpr
  exact List.Lex.append_left _ (.rel h) before

set_option maxHeartbeats 900000 in
theorem no_inversion (e : X ≃ Fin 12) (before after guard : List (Finset X))
    (row : Finset X)
    (hmin : ∀ e' : X ≃ Fin 12, word e' guard = word e guard →
      word e (before ++ row :: after) ≤ word e' (before ++ row :: after))
    {u v : X} (hguard : ∀ s ∈ guard, u ∈ s ↔ v ∈ s)
    (hbefore : ∀ s ∈ before, u ∈ s ↔ v ∈ s)
    (hlt : (e u).val < (e v).val) (hv : v ∈ row) : u ∈ row := by
  by_contra hu
  let e' := (Equiv.swap u v).trans e
  have invariant (l : List (Finset X)) (h : ∀ s ∈ l, u ∈ s ↔ v ∈ s) :
      word e' l = word e l :=
    List.map_congr_left fun s hs => swap_invariant e (h s hs)
  have hsmall : word e' (before ++ row :: after) < word e (before ++ row :: after) := by
    change (before ++ row :: after).map (code e') < (before ++ row :: after).map (code e)
    simp only [List.map_append,List.map_cons]
    rw [show before.map (code e') = before.map (code e) from invariant before hbefore]
    exact first_difference _ _ _ _ _ (swap_reduces e hu hv hlt)
  exact (not_lt_of_ge (hmin e' (invariant guard hguard))) hsmall

theorem choose_minimum {T : Type} [Fintype T] [DecidableEq T]
    (allowed : T → Prop) (key : T → List Nat) (h : ∃ t, allowed t) :
    ∃ t, allowed t ∧ ∀ u, allowed u → key t ≤ key u := by
  classical
  let s := (univ : Finset T).filter allowed
  obtain ⟨t,ht⟩ := h
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s key ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  exact ⟨a,(mem_filter.mp ha).2,fun u hu => hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

end C00TwoOnlyBundle_PackedColumns
end

section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00TwoOnlyBundle_NormalizedCertificate
open C00TwoOnlyBundle_NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00TwoOnlyBundle_MaskBridge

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

private def merge (bs : List Block) (acc : Nat) : Option Nat :=
  bs.foldlM (m := Option) (fun acc b =>
    if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc

private theorem merge_value {bs : List Block} {acc k : Nat}
    (h : merge bs acc = some k) :
    (bs.map Block.edges).foldl (· ||| ·) acc = k := by
  induction bs generalizing acc with
  | nil => simpa [merge] using h
  | cons a tail ih =>
    have hf : merge (a :: tail) acc =
        if acc &&& a.edges == 0 then merge tail (acc ||| a.edges) else none := by
      simp only [merge, List.foldlM_cons]
      split <;> rfl
    rw [hf] at h
    split at h
    · exact ih h
    · contradiction

theorem merge_fixed (bs : List Block)
    (h : bs.Pairwise fun a b => a.edges &&& b.edges = 0) :
    unionEdges bs = some ((bs.map Block.edges).foldl (· ||| ·) 0) := by
  obtain ⟨k, hk⟩ := mergeEdgeMasks_exists bs 0 h (by simp)
  have hm : merge bs 0 = some k := hk
  have he := merge_value hm
  change merge bs 0 = _
  rw [he]
  exact hm

theorem fold_edges_avoids (bs : List Block) {acc : Nat} (b : Block)
    (ha : acc &&& b.edges = 0) (h : ∀ a ∈ bs, a.edges &&& b.edges = 0) :
    ((bs.map Block.edges).foldl (· ||| ·) acc) &&& b.edges = 0 := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons a tail ih =>
    change ((tail.map Block.edges).foldl (· ||| ·) (acc ||| a.edges)) &&& b.edges = 0
    apply ih
    · rw [Nat.and_or_distrib_right, ha, h a (by simp)]
      rfl
    · exact fun c hc => h c (List.mem_cons_of_mem _ hc)


private theorem triple_list_mem {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 11) :
    [a, b, c] ∈ triplesFrom (List.range 11) := by
  unfold triplesFrom
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, by simp [hab, hbc]⟩

theorem triple_block_mem {points : List Nat} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c]) : block points ∈ triples := by
  rw [block_eq_of_mem hpoints, triples_eq]
  exact List.mem_map.mpr ⟨[a, b, c], triple_list_mem hab hbc hc, rfl⟩

theorem quad_block_mem {points : List Nat} {a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c, d]) : block points ∈ quads := by
  rw [block_eq_of_mem hpoints, quads_eq]
  apply List.mem_map.mpr
  refine ⟨[a, b, c, d], ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨[b, c, d], triple_list_mem hbc hcd hd, by simp [hab]⟩

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

theorem avoids_vertex {points : List Nat} {v : Nat} (h : v ∉ points) :
    (block points).vertices &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.one_shiftLeft]
  by_cases hi : v = i
  · subst i
    have hv : (block points).vertices.testBit v = false := Bool.eq_false_iff.mpr
      (fun he => h ((vertex_mask_bit points v).mp he))
    simp [hv]
  · simp [Nat.testBit_two_pow_of_ne hi]

theorem ordinary_mem {state : State} {candidates : List Block} {points : List Nat} {v : Nat}
    (hc : block points ∈ candidates)
    (he : state.forbidden &&& (block points).edges = 0)
    (h : v ∉ points) : block points ∈ ordinaryAt (eligible state candidates) v := by
  simp [ordinaryAt, eligible, disjoint, hc, he, avoids_vertex h]

private theorem low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := by
  decide +kernel

theorem extra_mem {state : State} {points : List Nat}
    (hc : block points ∈ triples)
    (hp : state.forbidden &&& (block points).edges = 0)
    (h3 : 3 ∉ points) (h4 : 4 ∉ points)
    (present absent : Fin 3) (hyes : present.val ∈ points) (hno : absent.val ∉ points) :
    block points ∈ extraClass (eligible state triples) := by
  have h34 : (block points).vertices &&& 24 = 0 := by
    change (block points).vertices &&& ((1 <<< 3) ||| (1 <<< 4)) = 0
    rw [Nat.and_or_distrib_left, avoids_vertex h3, avoids_vertex h4]
    rfl
  have hhit : (block points).vertices &&& 7 ≠ 0 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit present.val) he
    simp only [Nat.testBit_and, Nat.zero_testBit, low_three_bit,
      (vertex_mask_bit points present.val).mpr hyes, Bool.and_self] at hb
    contradiction
  have hmiss : (block points).vertices &&& 7 ≠ 7 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit absent.val) he
    have hbit : (block points).vertices.testBit absent.val = false := Bool.eq_false_iff.mpr
      (fun h => hno ((vertex_mask_bit points absent.val).mp h))
    simp only [Nat.testBit_and, low_three_bit, hbit, Bool.and_true] at hb
    contradiction
  simp [extraClass, eligible, disjoint, hc, hp, h34, hhit, hmiss]


/- A linear list of labeled blocks and reserved pairs gives an admissible
suffix for the W012 checker. -/
theorem admissible_w012_of_linear (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState false raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, false⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState false raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  refine ⟨state, hm, admissible_mem haa hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]

end C00TwoOnlyBundle_MaskBridge
end

section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00TwoOnlyBundle_NormalizedCertificate C00TwoOnlyBundle_MaskBridge
open C00TwoOnlyBundle_NormalizedCertificate (block linear_masks triples quads)

namespace C00TwoOnlyBundle_EncodedFamily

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

theorem triple_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 3)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ triples := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcxs : c ∈ xs := (hs c).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he c).mp hcxs
    apply triple_block_mem hab hbc (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

theorem quad_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 4)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ quads := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hdxs : d ∈ xs := (hs d).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he d).mp hdxs
    apply quad_block_mem hab hbc hcd (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

end C00TwoOnlyBundle_EncodedFamily
end

section
/- A list of the twelve points gives canonical consecutive labels to
each consecutive segment of the list. -/

open Finset C00TwoOnlyBundle_EncodedFamily
open scoped Classical

namespace C00TwoOnlyBundle_OrderedPointLabels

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

end C00TwoOnlyBundle_OrderedPointLabels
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
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_HelperDefs (proper_disjoint)

namespace C00TwoOnlyBundle_EightCliques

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

end C00TwoOnlyBundle_EightCliques
end

section
/- Normalize the three distinguished blocks and one singleton triple.
The remaining vertex labels are arbitrary. -/

open Finset C00TwoOnlyBundle_EncodedFamily C00TwoOnlyBundle_OrderedPointLabels
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.x colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hTx_eq
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hx_not suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_HelperDefs (proper_disjoint)
open C00TwoOnlyBundle_EightCliques (large_max)

namespace C00TwoOnlyBundle_H1NormalizedBase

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

end C00TwoOnlyBundle_H1NormalizedBase
end

section
/- Normalize the distinguished triple and an optional enclosing quad
before ordering the other vertices by their incidence. -/

open Finset E19H4Absorb7Pd9 E19QuadTight C00TwoOnlyBundle_OrderedPointLabels C00TwoOnlyBundle_EncodedFamily
open scoped Classical
open private V B Triples Pairs PairDegree pd rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private QuadFrame.hasQuad QuadFrame.linear QuadCore.subset pairDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.x Circumstances.labels
  Circumstances.frame Circumstances.core Circumstances.A Circumstances.valid
  Circumstances.residualSix Circumstances.assignedThree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw34
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_H1NormalizedBase (nodup_union)
open C00TwoOnlyBundle_NormalizedCertificate (block block_disjoint_sound)
open C00TwoOnlyBundle_MaskBridge (vertex_mask_bit)

namespace C00TwoOnlyBundle_TwoOnlyFrame

private def Tx (D : Circumstances) : B := (SubA2Frame.Tx (Circumstances.labels D)).1

private theorem x_in_tx (D : Circumstances) : Circumstances.x D ∈ Tx D := by
  rw [Tx,SubA2Frame.hTx_eq]
  exact mem_insert_self _ _

private theorem tx3 (D : Circumstances) : (Tx D).card = 3 := by
  let L := Circumstances.labels D
  rw [Tx,SubA2Frame.hTx_eq]
  have hx3 := (SubA2Frame.hw3x L).symm
  have hx4 := (SubA2Frame.hw4x L).symm
  simp [L,hx3,hx4,SubA2Frame.hw34 L]

theorem enclosing (D : Circumstances) :
    ∃ Q ∈ Circumstances.L D, Q.card = 4 ∧ Circumstances.x D ∉ Q ∧
      (Tx D ∩ Q).card ≤ 1 := by
  let M := Circumstances.M D
  let x := Circumstances.x D
  have hpd : pd M x = 9 := by
    have hs := residual_split (Circumstances.valid D) x
    have h6 := Circumstances.residualSix D
    have h3 := Circumstances.assignedThree D
    change rdeg M (Circumstances.A D) x + ac (Circumstances.A D) x = pd M x at hs
    change rdeg M (Circumstances.A D) x = 6 at h6
    change ac (Circumstances.A D) x = 3 at h3
    omega
  have hpdx : pd M x = pairDegree M x := by simp only [pd,PairDegree,Pairs,filter_filter]
  have hxhigh : 8 ≤ pairDegree M x := by omega
  obtain ⟨_,_,_,huniq,_⟩ := unique_large_of_high (Circumstances.frame D) (Circumstances.core D) x hxhigh
  obtain ⟨Q,hQ,h4⟩ := QuadFrame.hasQuad (Circumstances.frame D)
  have hT : Tx D ∈ Circumstances.L D :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp (SubA2Frame.Tx (Circumstances.labels D)).2).1
  have hne : Tx D ≠ Q := by
    intro h
    have hc := tx3 D
    rw [h,h4] at hc
    omega
  refine ⟨Q,hQ,h4,?_,QuadFrame.linear (Circumstances.frame D) _ hT _ hQ hne⟩
  intro hx
  exact hne ((huniq _ (mem_filter.mpr ⟨hT,by rw [tx3]⟩) (x_in_tx D)).trans
    (huniq Q (mem_filter.mpr ⟨hQ,by omega⟩) hx).symm)

theorem code_of_encoded {e : V ≃ Fin 12} {xs : List Nat} {S : B}
    (h : Encodes e.toEmbedding xs S) :
    C00TwoOnlyBundle_PackedColumns.code e S = (block xs).vertices := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  exact (C00TwoOnlyBundle_PackedColumns.bit_iff e S i).trans ((vertex_mask_bit xs i).trans (h i)).symm

private theorem union_encodes {e : V ↪ Fin 12} {A B : Finset V} {as bs : List Nat}
    (ha : Encodes e as A) (hb : Encodes e bs B) : Encodes e (as ++ bs) (A ∪ B) := by
  intro i
  constructor
  · intro hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨v,hv,h⟩ := (ha i).mp hi
      exact ⟨v,mem_union_left _ hv,h⟩
    · obtain ⟨v,hv,h⟩ := (hb i).mp hi
      exact ⟨v,mem_union_right _ hv,h⟩
  · rintro ⟨v,hv,h⟩
    rcases mem_union.mp hv with hv | hv
    · exact List.mem_append_left _ ((ha i).mpr ⟨v,hv,h⟩)
    · exact List.mem_append_right _ ((hb i).mpr ⟨v,hv,h⟩)

set_option maxHeartbeats 1900000 in
theorem label_frame (D : Circumstances) (Q : B)
    (hQ : Q.card = 0 ∨ Q.card = 4) (hxQ : Circumstances.x D ∉ Q)
    (hTQ : (Tx D ∩ Q).card ≤ 1) :
    ∃ (e : V ≃ Fin 12) (mode : Nat), mode ≤ 2 ∧ (e (Circumstances.x D)).val = 11 ∧
      Encodes e.toEmbedding [0,1,11] (Tx D) ∧
      (C00TwoOnlyBundle_PackedColumns.code e Q = (C00TwoOnlyBundle_FastKernel.frame mode).vertices) ∧
      (mode = 0 ↔ Q.card = 0) := by
  let x := Circumstances.x D
  let U := (Tx D).erase x
  let A := U ∩ Q
  let B := U \ Q
  let C := Q \ U
  let R := ((univ : Finset V).erase x) \ (U ∪ Q)
  have hU : U.card = 2 := by rw [card_erase_of_mem (x_in_tx D),tx3]
  have hAQ : A = Tx D ∩ Q := by
    ext v
    simp only [A,U,mem_inter,mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨fun he => by subst he; exact hxQ h.2,h.1⟩,h.2⟩
  have hA : A.card ≤ 1 := hAQ.symm ▸ hTQ
  have hAB : A ∪ B = U := by
    ext v
    simp only [A,B,mem_union,mem_inter,mem_sdiff]
    tauto
  have hAC : A ∪ C = Q := by
    ext v
    simp only [A,C,mem_union,mem_inter,mem_sdiff]
    tauto
  have hUR : U ∪ Q ⊆ (univ : Finset V).erase x := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_univ _⟩
    · exact mem_erase.mpr ⟨fun h => by subst h; exact hxQ hv,mem_univ _⟩
  have hABC : A ∪ B ∪ C = U ∪ Q := by
    rw [hAB]
    ext v
    simp only [C,mem_union,mem_sdiff]
    tauto
  let aa := A.toList
  let bb := B.toList
  let cc := C.toList
  let rr := R.toList
  have hAa : aa.toFinset = A := toList_toFinset _
  have hBb : bb.toFinset = B := toList_toFinset _
  have hCc : cc.toFinset = C := toList_toFinset _
  have hRr : rr.toFinset = R := toList_toFinset _
  let front := aa ++ bb ++ cc ++ rr
  let whole := front ++ [x]
  have hnAB : (aa ++ bb).Nodup := by
    apply nodup_union (nodup_toList _) (nodup_toList _)
    rw [hAa,hBb]
    exact disjoint_left.mpr fun v ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
  have hnABC : (aa ++ bb ++ cc).Nodup := by
    apply nodup_union hnAB (nodup_toList _)
    rw [List.toFinset_append,hAa,hBb,hCc,hAB]
    exact disjoint_left.mpr fun v hu hc => (mem_sdiff.mp hc).2 hu
  have hfront : front.toFinset = (univ : Finset V).erase x := by
    change (aa ++ bb ++ cc ++ rr).toFinset = _
    rw [List.toFinset_append,List.toFinset_append,List.toFinset_append,hAa,hBb,hCc,hRr,hABC]
    exact union_sdiff_of_subset hUR
  have hnfront : front.Nodup := by
    apply nodup_union hnABC (nodup_toList _)
    rw [List.toFinset_append,List.toFinset_append,hAa,hBb,hCc,hRr,hABC]
    exact disjoint_left.mpr fun v hv hr => (mem_sdiff.mp hr).2 hv
  have hn : whole.Nodup := by
    apply nodup_union hnfront (by simp)
    rw [hfront]
    simpa using (show Disjoint ((univ : Finset V).erase x) {x} by simp)
  have hlenF : front.length = 11 := by
    rw [← List.toFinset_card_of_nodup hnfront,hfront,card_erase_of_mem (mem_univ x),card_univ]
    decide
  have hlen : whole.length = 12 := by simp [whole,hlenF]
  let e := label whole hn hlen (by decide)
  have hxE : (e x).val = 11 := by
    have he := label_get whole hn hlen (by decide) ⟨11,by omega⟩
    change (e whole[11]).val = 11 at he
    rwa [show whole[11] = x from by simp [whole,List.getElem_append_right,hlenF]] at he
  have hLenA : aa.length = A.card := length_toList _
  have hLenB : bb.length = B.card := length_toList _
  have hLenC : cc.length = C.card := length_toList _
  have hABCard : A.card + B.card = 2 := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp hb).2 (mem_inter.mp ha).2),hAB,hU]
  have hACCard : A.card + C.card = Q.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun _ ha hc =>
      (mem_sdiff.mp hc).2 (mem_inter.mp ha).1),hAC]
  have eA : Encodes e.toEmbedding (List.range' 0 aa.length) A := by
    have hs := segment ([] : List V) aa (bb ++ cc ++ rr ++ [x])
      (by simpa [whole,front,List.append_assoc] using hn)
      (by simpa [whole,front,List.append_assoc] using hlen) (by decide)
    simpa only [e,whole,front,List.nil_append,List.length_nil,hAa,List.append_assoc] using hs
  have eB : Encodes e.toEmbedding (List.range' aa.length bb.length) B := by
    have hs := segment aa bb (cc ++ rr ++ [x])
      (by simpa [whole,front,List.append_assoc] using hn)
      (by simpa [whole,front,List.append_assoc] using hlen) (by decide)
    simpa only [e,whole,front,hBb,List.append_assoc] using hs
  have eC : Encodes e.toEmbedding (List.range' (aa ++ bb).length cc.length) C := by
    have hs := segment (aa ++ bb) cc (rr ++ [x])
      (by simpa [whole,front,List.append_assoc] using hn)
      (by simpa [whole,front,List.append_assoc] using hlen) (by decide)
    simpa only [e,whole,front,hCc,List.append_assoc] using hs
  have eU := union_encodes eA eB
  have hmerge : List.range' 0 aa.length ++ List.range' aa.length bb.length =
      List.range' 0 (aa.length + bb.length) := by
    simpa only [Nat.zero_add] using
      (List.range'_append_1 (s:=0) (m:=aa.length) (n:=bb.length))
  rw [hAB,hmerge,hLenA,hLenB,hABCard] at eU
  have ex : Encodes e.toEmbedding [11] {x} := by
    intro i
    simp only [List.mem_singleton,mem_singleton,Equiv.toEmbedding_apply]
    constructor
    · intro he
      exact ⟨x,rfl,hxE.trans he.symm⟩
    · rintro ⟨v,rfl,h⟩
      exact h.symm.trans hxE
  have eTx := union_encodes eU ex
  have hUTx : U ∪ {x} = Tx D := by rw [union_comm,singleton_union,insert_erase (x_in_tx D)]
  rw [hUTx] at eTx
  have eQ := union_encodes eA eC
  rw [hAC,List.length_append,hLenA,hLenB,hLenC,hABCard] at eQ
  have hMode : A.card = 0 ∨ A.card = 1 := by omega
  rcases hQ with hq | hq <;> rcases hMode with ha | ha
  · have hc : C.card = 0 := by omega
    refine ⟨e,0,by decide,hxE,eTx,?_,by simp [hq]⟩
    exact code_of_encoded (by simpa [ha,hc,List.range'] using eQ)
  · omega
  · have hc : C.card = 4 := by omega
    refine ⟨e,1,by decide,hxE,eTx,?_,by simp [hq]⟩
    exact code_of_encoded (by simpa [ha,hc,List.range'] using eQ)
  · have hc : C.card = 3 := by omega
    refine ⟨e,2,by decide,hxE,eTx,?_,by simp [hq]⟩
    exact code_of_encoded (by simpa [ha,hc,List.range'] using eQ)

end C00TwoOnlyBundle_TwoOnlyFrame
end

section
/- Choose the least admissible normalized word over point labels
and changes in the order of color classes. -/

open Finset C00TwoOnlyBundle_PackedColumns C00TwoOnlyBundle_TwoOnlyLayout
open scoped Classical
open private V B Triples csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_TwoOnlyLayout (Order.rows Order.valid)
open C00TwoOnlyBundle_TwoOnlyFrame (Tx)

namespace C00TwoOnlyBundle_TwoOnlyMinimum

private def numBlocks (D : Circumstances) := (Triples (Circumstances.M D)).card

private abbrev FiniteOrder (D : Circumstances) :=
  (Fin (14-numBlocks D) → Large D) × Large D ×
    (Fin (numBlocks D-8) → Large D × Large D)

private def decode {D : Circumstances} (p : FiniteOrder D) : Order D :=
  ⟨List.ofFn p.1,p.2.1,List.ofFn p.2.2⟩

private def pack {D : Circumstances} (p : Order D)
    (hs : p.single.length = 14-numBlocks D) (hd : p.double.length = numBlocks D-8) : FiniteOrder D :=
  ⟨fun i => p.single.get (Fin.cast hs.symm i),p.partner,fun i => p.double.get (Fin.cast hd.symm i)⟩

private theorem decode_pack {D : Circumstances} (p : Order D)
    (hs : p.single.length = 14-numBlocks D) (hd : p.double.length = numBlocks D-8) :
    decode (pack p hs hd) = p := by
  cases p with
  | mk a b c =>
    simp only [decode,pack]
    congr 1
    · apply List.ext_getElem <;> simp [hs]
    · apply List.ext_getElem <;> simp [hd]

private def guard (D : Circumstances) (Q : B) : List B := [{Circumstances.x D},Tx D,Q]

private def key (D : Circumstances) (e : V ≃ V) (p : Order D) : List Nat :=
  word e (p.rows.map Subtype.val)

set_option maxHeartbeats 1000000 in
theorem least_order (D : Circumstances) (Q : B) (reference : V ≃ V)
    (hc : colorSize D = 2) (hlim : ∀ i, csz (Circumstances.c D) i ≤ 2) :
    ∃ (e : V ≃ V) (p : Order D), word e (guard D Q) = word reference (guard D Q) ∧ p.valid ∧
      ∀ (e' : V ≃ V) (p' : Order D), word e' (guard D Q) = word e (guard D Q) →
        p'.valid → key D e p ≤ key D e' p' := by
  let choices : (V ≃ V) × FiniteOrder D → Prop := fun (e,p) =>
    word e (guard D Q) = word reference (guard D Q) ∧ (decode p).valid
  obtain ⟨p,hp⟩ := some_order D hc hlim
  have sizes (a : Order D) (ha : a.valid) :
      a.single.length = 14-numBlocks D ∧ a.double.length = numBlocks D-8 := by
    have h1 : a.single.length + numBlocks D = 14 := ha.1
    have h2 : a.double.length + 8 = numBlocks D := ha.2.1
    omega
  obtain ⟨hs,hd⟩ := sizes p hp
  obtain ⟨⟨e,c⟩,hAllowed,hmin⟩ := choose_minimum choices
    (fun (e,c) => key D e (decode c)) (show ∃ t, choices t from
      ⟨(reference,pack p hs hd),rfl,(decode_pack p hs hd).symm ▸ hp⟩)
  refine ⟨e,decode c,hAllowed.1,hAllowed.2,?_⟩
  intro e' p' hb hp'
  obtain ⟨hs',hd'⟩ := sizes p' hp'
  have hmin' := hmin (e',pack p' hs' hd') ⟨hb.trans hAllowed.1,(decode_pack p' hs' hd').symm ▸ hp'⟩
  change key D e (decode c) ≤ key D e' (decode (pack p' hs' hd')) at hmin'
  rwa [decode_pack] at hmin'

private theorem word_sorted {T : Type} [DecidableEq T] (head : T → Nat) (rest : T → List Nat)
    (l : List T)
    (hmin : ∀ l' : List T, l'.Perm l →
      l.flatMap (fun t => head t :: rest t) ≤ l'.flatMap (fun t => head t :: rest t)) :
    l.Pairwise fun a b => head a ≤ head b := by
  let encode (a : T) := head a :: rest a
  induction l with
  | nil => simp
  | cons a l ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      by_contra hn
      have hp : (b :: a :: l.erase b).Perm (a :: l) :=
        (List.Perm.swap a b _).trans (List.Perm.cons a (List.perm_cons_erase hb).symm)
      have hlt : (b :: a :: l.erase b).flatMap encode < (a :: l).flatMap encode := by
        change head b :: (rest b ++ (a :: l.erase b).flatMap encode) <
          head a :: (rest a ++ l.flatMap encode)
        exact C00TwoOnlyBundle_PackedColumns.first_difference [] _ _ _ _ (lt_of_not_ge hn)
      exact (not_lt_of_ge (hmin _ hp)) hlt
    · apply ih
      intro alt hp
      by_contra hn
      have hlt : alt.flatMap encode < l.flatMap encode := lt_of_not_ge hn
      have hlex := (List.lt_iff_lex_lt _ _).mp hlt
      have hall : (a :: alt).flatMap encode < (a :: l).flatMap encode :=
        (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ hlex (encode a))
      exact (not_lt_of_ge (hmin _ (List.Perm.cons a hp))) hall

private theorem perm_singles {D : Circumstances} {p : Order D} (hp : p.valid)
    {single : List (Large D)} (he : single.Perm p.single) :
    ({p with single := single} : Order D).valid := by
  obtain ⟨hS,hP,hs,hc,hd,hn⟩ := hp
  refine ⟨by rwa [he.length_eq],hP,fun a ha => hs a (he.mem_iff.mp ha),hc,?_,?_⟩
  · intro pair hpair
    obtain ⟨hne,hc',hblk,hmeet⟩ := hd pair hpair
    exact ⟨hne,hc',hblk,fun a ha => hmeet a (he.mem_iff.mp ha)⟩
  · intro a
    exact (((he.append_right _).append_right _).mem_iff).mpr (hn a)

private theorem perm_doubles {D : Circumstances} {p : Order D} (hp : p.valid)
    {double : List (Large D × Large D)} (he : double.Perm p.double) :
    ({p with double := double} : Order D).valid := by
  obtain ⟨hS,hP,hs,hc,hd,hn⟩ := hp
  refine ⟨hS,by rwa [he.length_eq],hs,hc,fun ab hab => hd ab (he.mem_iff.mp hab),?_⟩
  intro a
  have he' := he.flatMap_right (fun ab => [ab.1,ab.2])
  exact (he'.append_left _).mem_iff.mpr (hn a)

private theorem lex_append_same {a b : List Nat} (h : List.Lex (· < ·) a b)
    (hlen : a.length = b.length) (tail : List Nat) : List.Lex (· < ·) (a ++ tail) (b ++ tail) := by
  induction h with
  | nil => simp at hlen
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (by simpa using hlen))

set_option maxHeartbeats 1300000 in
theorem minimum_orders {D : Circumstances} {e : V ≃ V} {p : Order D}
    (hp : p.valid) (hmin : ∀ p' : Order D, p'.valid → key D e p ≤ key D e p') :
    p.single.Pairwise (fun a b => code e a.1 ≤ code e b.1) ∧
      p.double.Pairwise (fun a b => code e a.1.1 ≤ code e b.1.1) := by
  constructor
  · apply word_sorted (fun a : Large D => code e a.1) (fun _ => [])
    intro alt he
    by_contra hn
    have hlt := (List.lt_iff_lex_lt _ _).mp (lt_of_not_ge hn)
    have eq (l : List (Large D)) :
        l.flatMap (fun a => code e a.1 :: []) = l.map (fun a => code e a.1) := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [eq,eq] at hlt
    have hp' := perm_singles hp he
    apply not_lt_of_ge (hmin _ hp')
    unfold key word Order.rows
    simp only [List.map_append,List.map_map]
    rw [List.append_assoc,List.append_assoc]
    exact (List.lt_iff_lex_lt _ _).mpr (lex_append_same hlt
      (by simpa only [List.length_map] using he.length_eq) _)
  · apply word_sorted (fun ab : Large D × Large D => code e ab.1.1)
      (fun ab => [code e ab.2.1])
    intro alt he
    by_contra hn
    have hlt := (List.lt_iff_lex_lt _ _).mp (lt_of_not_ge hn)
    have hp' := perm_doubles hp he
    apply not_lt_of_ge (hmin _ hp')
    unfold key word Order.rows
    simp only [List.map_append,List.map_map,List.map_flatMap,List.map_cons,List.map_nil,Function.comp_apply]
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ hlt _)

set_option maxHeartbeats 900000 in
theorem strict_orders {D : Circumstances} {e : V ≃ V} {p : Order D}
    (hp : p.valid) (hmin : ∀ p' : Order D, p'.valid → key D e p ≤ key D e p') :
    p.single.Pairwise (fun a b => code e a.1 < code e b.1) ∧
      p.double.Pairwise (fun a b => code e a.1.1 < code e b.1.1) := by
  obtain ⟨hs,hd⟩ := minimum_orders hp hmin
  have hn := rows_nodup hp
  have hsN : p.single.Nodup := by
    have hx : List.Sublist p.single p.rows := by
      unfold Order.rows
      rw [List.append_assoc]
      exact List.sublist_append_left _ _
    exact hx.nodup hn
  have hsub (l : List (Large D × Large D)) :
      List.Sublist (l.map Prod.fst) (l.flatMap (fun ab => [ab.1,ab.2])) := by
    induction l with
    | nil => exact List.Sublist.slnil
    | cons a l ih => exact List.Sublist.cons₂ a.1 (List.Sublist.cons a.2 ih)
  have hdN : (p.double.map Prod.fst).Nodup :=
    ((hsub p.double).trans (List.sublist_append_right _ _)).nodup hn
  have hdD : p.double.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hdN
  refine ⟨(hs.and hsN).imp (fun h => ?_), (hd.and hdD).imp (fun h => ?_)⟩ <;>
    exact lt_of_le_of_ne h.1 (fun he => h.2 (Subtype.ext (code_injective e he)))

set_option maxHeartbeats 1300000 in
theorem minimum_orientation {D : Circumstances} {e : V ≃ V} {p : Order D}
    (hp : p.valid) (hmin : ∀ p' : Order D, p'.valid → key D e p ≤ key D e p')
    {a b : Large D} (hab : (a,b) ∈ p.double)
    (hanchor : ∀ s ∈ p.single, (b.1 ∩ s.1).Nonempty) :
    code e a.1 < code e b.1 := by
  obtain ⟨hS,hD,hSingle,hC0,hPairs,hAll⟩ := hp
  obtain ⟨hne,hi,hblk,_⟩ := hPairs (a,b) hab
  by_contra hnot
  have hlt : code e b.1 < code e a.1 := by
    apply lt_of_le_of_ne (le_of_not_gt hnot)
    exact fun he => hne (Subtype.ext ((code_injective e he).symm))
  obtain ⟨before,after,he⟩ := List.mem_iff_append.mp hab
  let p' : Order D := { p with double := before ++ (b,a) :: after }
  have hb : Circumstances.c D b = Circumstances.c D a := (mem_filter.mp
    (show b ∈ cblk (Circumstances.c D) (Circumstances.c D a) from by rw [hblk]; simp)).2
  have hp' : p'.valid := by
    refine ⟨hS,?_,hSingle,hC0,?_,?_⟩
    · change (before ++ (b,a) :: after).length + 8 = (Triples (Circumstances.M D)).card
      rw [he] at hD
      simp only [List.length_append, List.length_cons] at hD ⊢; exact hD
    · intro pair hm
      change pair ∈ before ++ (b,a) :: after at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hPairs pair (he.symm ▸ List.mem_append_left _ hm)
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hne.symm,hb.symm ▸ hi,by rw [hb,hblk,pair_comm],hanchor⟩
      · exact hPairs pair (he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    · intro v
      have hs : p'.rows.Perm p.rows := by
        unfold Order.rows
        change (p.single ++ _ ++ (before ++ (b,a) :: after).flatMap _).Perm _
        rw [he]
        simp only [List.flatMap_append,List.flatMap_cons,List.cons_append,List.nil_append]
        exact ((List.Perm.swap a b _).append_left _).append_left _
      exact hs.mem_iff.mpr (hAll v)
  have hsmall : key D e p' < key D e p := by
    change word e (p'.rows.map Subtype.val) < word e (p.rows.map Subtype.val)
    unfold word Order.rows
    change _ < (((p.single ++ _) ++ p.double.flatMap _).map _).map _
    rw [he]
    dsimp only [p']
    simp only [List.flatMap_append,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_append,List.map_cons,List.append_assoc]
    simpa only [List.append_assoc, List.cons_append] using
      C00TwoOnlyBundle_PackedColumns.first_difference (List.map (code e) (List.map Subtype.val p.single) ++
        code e (SubA2Frame.Tx (Circumstances.labels D)).1 :: code e p.partner.1 ::
        List.map (code e) (List.map Subtype.val (before.flatMap fun x => [x.1, x.2]))) (code e b.1) (code e a.1) _ _ hlt
  exact (not_lt_of_ge (hmin p' hp')) hsmall

end C00TwoOnlyBundle_TwoOnlyMinimum
end

section
/- In the eight-block case, two distinct free-color assignments must
meet some residual neighbor of the distinguished vertex. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private V I Triples Pairs B cblk csz pc tc used rdeg remaining nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  Circumstances.labels Circumstances.proper Circumstances.valid Circumstances.minimal
  Circumstances.assignedThree Circumstances.oneLarge Circumstances.residualSix
  Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13 SubA2Frame.hi23
  suba2_full_Y suba2_used_x suba2_f_pair_rdeg_ge5
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_EightCliques (linear)

namespace C00TwoOnlyBundle_EightFreeCover

private def free (D : Circumstances) : Finset I :=
  let L := Circumstances.labels D
  univ \ {SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L, SubA2Frame.i3 L}

private def Y (D : Circumstances) : Finset V :=
  nb (remaining (Circumstances.M D) (Circumstances.A D)) (Circumstances.x D)

private theorem free_card (D : Circumstances) : (free D).card = 3 := by
  let L := Circumstances.labels D
  have h : ({SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L, SubA2Frame.i3 L} : Finset I).card = 4 :=
    by simp [SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi03 L,
      SubA2Frame.hi12 L, SubA2Frame.hi13 L, SubA2Frame.hi23 L]
  unfold free
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h]

private theorem other_singleton (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) (j : I)
    (hj : j ≠ SubA2Frame.i3 (Circumstances.labels D)) :
    csz (Circumstances.c D) j = 1 := by
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let S := (univ : Finset I).erase f
  have hjS : j ∈ S := mem_erase.mpr ⟨hj, mem_univ _⟩
  have hsum : ∑ i : I, csz (Circumstances.c D) i = 8 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f),
    show csz (Circumstances.c D) f = 2 from hc] at hsum
  change 2 + (∑ i ∈ S, csz (Circumstances.c D) i) = 8 at hsum
  rw [← add_sum_erase S _ hjS] at hsum
  have hmin : 5 ≤ ∑ i ∈ S.erase j, csz (Circumstances.c D) i := by
    calc
      5 = ∑ _i ∈ S.erase j, 1 := by
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hjS]
        simp [S]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have := Circumstances.nonemptyColors D j
  omega

set_option maxHeartbeats 1000000 in
theorem some_two_free_pairs (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) :
    ∃ y ∈ Y D, 2 ≤ (free D ∩ pc (Circumstances.A D) y).card := by
  by_contra hn
  push Not at hn
  let L := Circumstances.labels D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let T (v : V) := free D ∩ tc c v
  let P (v : V) := free D ∩ pc A v
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)
  have hT (y : Y D) : 2 ≤ (T y).card := by
    have hfull : free D ⊆ used c A y :=
      fun f hf => suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
        L y.2 (mem_sdiff.mp hf).2
    have hjoin : free D ⊆ T y ∪ P y := by
      intro f hf
      rcases mem_union.mp (hfull hf) with hf' | hf'
      · exact mem_union_left _ (mem_inter.mpr ⟨hf, hf'⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hf, hf'⟩)
    have h := (card_le_card hjoin).trans (card_union_le _ _)
    have hP : (P y).card ≤ 1 := by have := hn y y.2; exact Nat.le_of_lt_succ this
    rw [free_card] at h
    omega
  choose U hUsub hUcard using fun y : Y D => exists_subset_card_eq (hT y)
  have hUf (y : Y D) : U y ⊆ free D := (hUsub y).trans inter_subset_left
  let k (y : Y D) : (free D).powersetCard 2 := ⟨U y, mem_powersetCard.mpr ⟨hUf y, hUcard y⟩⟩
  have hk : Function.Injective k := by
    intro y z he
    have hEq : U y = U z := congrArg Subtype.val he
    obtain ⟨i, j, hij, hU⟩ := card_eq_two.mp (hUcard y)
    have hiU : i ∈ U y := by rw [hU]; simp
    have hjU : j ∈ U y := by rw [hU]; simp
    have hclass (f : I) (hf : f ∈ U y) :
        ∃ Q : Large D, c Q = f ∧ (y : V) ∈ Q.1 ∧ (z : V) ∈ Q.1 := by
      have hsize : csz c f = 1 := other_singleton D hc hm f
        (fun he => (mem_sdiff.mp (hUf y hf)).2 (by simp [L, he]))
      obtain ⟨Q, hyQ, hcolor⟩ := mem_tc.mp (mem_inter.mp (hUsub y hf)).2
      obtain ⟨R, hzR, hcolR⟩ := mem_tc.mp (mem_inter.mp (hUsub z (hEq ▸ hf))).2
      have hQ : Q ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hcolor⟩
      have hR : R ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hcolR⟩
      have hQR := card_le_one.mp hsize.le _ hQ _ hR
      exact ⟨Q, hcolor, hyQ, hQR.symm ▸ hzR⟩
    obtain ⟨Q, hi, hyQ, hzQ⟩ := hclass i hiU
    obtain ⟨R, hj, hyR, hzR⟩ := hclass j hjU
    have hQR : Q ≠ R := fun he => hij (hi.symm.trans (he.symm ▸ hj))
    exact Subtype.ext (card_le_one.mp (linear D hQR) _ (mem_inter.mpr ⟨hyQ, hyR⟩)
      _ (mem_inter.mpr ⟨hzQ, hzR⟩))
  have h := Fintype.card_le_of_injective k hk
  rw [Fintype.card_coe, Fintype.card_coe, hy, card_powersetCard, free_card] at h
  exact (by decide : ¬ 6 ≤ Nat.choose 3 2) h

set_option maxHeartbeats 1200000 in
theorem some_two_high_neighbors (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) :
    ∃ y ∈ Y D, ∃ u v : V, u ≠ v ∧ u ≠ Circumstances.x D ∧ v ≠ Circumstances.x D ∧
      ({y, u} : B) ∈ Pairs (Circumstances.M D) ∧
      ({y, v} : B) ∈ Pairs (Circumstances.M D) ∧
      5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) u ∧
      5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v := by
  let L := Circumstances.labels D
  let x := Circumstances.x D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let M := Circumstances.M D
  let hA := Circumstances.valid D
  obtain ⟨y, hy, hcard⟩ := some_two_free_pairs D hc hm
  let P := free D ∩ pc A y
  change 2 ≤ P.card at hcard
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have hpos : 0 < (P.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  obtain ⟨hqp, hqP⟩ := mem_erase.mp hq
  have pair_for (f : I) (hf : f ∈ P) :
      ∃ z : V, z ≠ x ∧ (({y, z} : B), f) ∈ A ∧ 5 ≤ rdeg M A z := by
    obtain ⟨e, he, hyE, hec⟩ := mem_pc.mp (mem_inter.mp hf).2
    have hfp := (mem_inter.mp hf).1
    have hp2 := pair2 (hA.1 e he).1
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hp2
    have hz : ∃ z : V, e.1 = ({y, z} : B) := by
      rw [heq, mem_insert, mem_singleton] at hyE
      rcases hyE with hu | hv
      · exact ⟨v, by rw [heq, hu]⟩
      · exact ⟨u, by rw [heq, hv, Finset.pair_comm]⟩
    obtain ⟨z, hpair⟩ := hz
    have hfx : f ∉ used c A x := by
      rw [suba2_used_x (Circumstances.proper D) hA (Circumstances.assignedThree D)
        (Circumstances.oneLarge D) L]
      exact (mem_sdiff.mp hfp).2
    have hePair : e = (({y, z} : B), f) := Prod.ext hpair hec
    have hzA : (({y, z} : B), f) ∈ A := hePair ▸ he
    have hzx : z ≠ x := fun h => hfx (mem_union_right _
      (mem_pc.mpr ⟨_, hzA, by simp [← h], rfl⟩))
    have hxy : ({x, y} : B) ∈ remaining M A := mem_nb.mp hy
    exact ⟨z, hzx, hzA, suba2_f_pair_rdeg_ge5 hA (Circumstances.minimal D) hzx.symm
      (Circumstances.residualSix D) hxy hzA hfx⟩
  obtain ⟨u, hux, huA, hu⟩ := pair_for p hp
  obtain ⟨v, hvx, hvA, hv⟩ := pair_for q hqP
  have heq : u ≠ v := by
    intro he
    subst v
    have hne : (({y, u} : B), p) ≠ (({y, u} : B), q) :=
      fun h => hqp (congrArg Prod.snd h).symm
    exact (hA.2 _ huA _ hvA hne).1 rfl
  exact ⟨y, hy, u, v, heq, hux, hvx, (hA.1 _ huA).1, (hA.1 _ hvA).1, hu, hv⟩

end C00TwoOnlyBundle_EightFreeCover
end

section
/- If no free-color pair touches Y, a two-block distinguished color
forces thirteen large blocks and exactly one quad. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B I Triples Pairs cblk csz used ac td rdeg pd remaining nb from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.hWeq SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12
  SubA2Frame.hi13 SubA2Frame.hi23 SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  suba2_f_pair_rdeg_ge5 suba2_used_x suba2_full_Y uFOf suba2_sum_I_split suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.core Circumstances.frame Circumstances.nonemptyColors Circumstances.valid Circumstances.residualSix
  Circumstances.A Circumstances.minimal Circumstances.proper
  Circumstances.assignedThree Circumstances.oneLarge oneQuadThirteen colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoOnlyBundle_HelperDefs (W W34 Y F O i0 i1 i2 i3 w0 w1 w2 wCount yCount use0 low)
namespace C00TwoOnlyBundle_YPairRequirement

private def noFreePairOnY (D : Circumstances) : Prop :=
  ∀ f ∈ F D, ∀ y z : V, y ∈ Y D → (({y, z} : B), f) ∈ Circumstances.A D → False

private lemma yLargeCover_any (D : Circumstances) (h : noFreePairOnY D) {f : I} (hf : f ∈ F D)
    {y : V} (hy : y ∈ Y D) :
    ∃ T ∈ cblk (Circumstances.c D) f, y ∈ T.1 := by
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hu := suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
    (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
    (Circumstances.labels D) hy hf'
  rcases mem_union.mp hu with ht | hp
  · obtain ⟨T, hyT, hc⟩ := mem_tc.mp ht
    exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hc⟩, hyT⟩
  · obtain ⟨p, hpA, hyp, hpf⟩ := mem_pc.mp hp
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (pair2 ((Circumstances.valid D).1 _ hpA).1)
    have hy' : y = a ∨ y = b := by simpa [he] using hyp
    have hp' : (({a, b} : B), f) ∈ Circumstances.A D :=
      (show p = (({a, b} : B), f) from Prod.ext he hpf) ▸ hpA
    rcases hy' with rfl | rfl
    · exact (h f hf y _ hy hp').elim
    · have hp'' : (({y, a} : B), f) ∈ Circumstances.A D := by
        rw [Finset.pair_comm y a]
        exact hp'
      exact (h f hf y _ hy hp'').elim

private lemma freeColorLower_any (D : Circumstances) (h : noFreePairOnY D) :
    ∀ f ∈ F D, 2 ≤ csz (Circumstances.c D) f := by
  intro f hf
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hsub : Y D ⊆ (cblk (Circumstances.c D) f).biUnion (fun T => T.1) := by
    intro y hy
    exact mem_biUnion.mpr (yLargeCover_any D h hf hy)
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [hy] at hcard
  have hupper : ∑ T ∈ cblk (Circumstances.c D) f, T.1.card ≤
      4 * csz (Circumstances.c D) f := by
    calc
      _ ≤ ∑ _T ∈ cblk (Circumstances.c D) f, 4 := by
        apply sum_le_sum
        intro T _
        exact QuadFrame.maxSize (Circumstances.frame D) T.1
          (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)
      _ = _ := by simp [csz, Nat.mul_comm]
  omega


private lemma not_two_free_classes_any (D : Circumstances) (h : noFreePairOnY D) {f g : I} (hf : f ∈ F D) (hg : g ∈ F D)
    (hfg : f ≠ g) (hf2 : csz (Circumstances.c D) f = 2)
    (hg2 : csz (Circumstances.c D) g = 2) : False := by
  obtain ⟨P, Q, _, hPQ⟩ := card_eq_two.mp hf2
  have hsubY : Y D ⊆ P.1 ∪ Q.1 := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := yLargeCover_any D h hf hy
    rw [hPQ, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact mem_union_left _ hyT
    · exact mem_union_right _ hyT
  have hP : Circumstances.c D P = f := (mem_filter.mp
    (show P ∈ cblk (Circumstances.c D) f by rw [hPQ]; simp)).2
  have hQ : Circumstances.c D Q = f := (mem_filter.mp
    (show Q ∈ cblk (Circumstances.c D) f by rw [hPQ]; simp)).2
  let C := cblk (Circumstances.c D) g
  have hm (T : ↑(Triples (Circumstances.M D))) :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
  have hcap (T) (ht : T ∈ C) : (T.1 ∩ Y D).card ≤ 2 := by
    have hTc : Circumstances.c D T = g := (mem_filter.mp ht).2
    have hTP : T.1 ≠ P.1 := fun he => hfg (hP.symm.trans
      ((show T = P from Subtype.ext he) ▸ hTc))
    have hTQ : T.1 ≠ Q.1 := fun he => hfg (hQ.symm.trans
      ((show T = Q from Subtype.ext he) ▸ hTc))
    calc
      _ ≤ (T.1 ∩ P.1 ∪ T.1 ∩ Q.1).card := by
        apply card_le_card
        intro v hv
        obtain ⟨hvT, hvY⟩ := mem_inter.mp hv
        rcases mem_union.mp (hsubY hvY) with hvP | hvQ
        · exact mem_union_left _ (mem_inter.mpr ⟨hvT, hvP⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hvT, hvQ⟩)
      _ ≤ (T.1 ∩ P.1).card + (T.1 ∩ Q.1).card := card_union_le _ _
      _ ≤ 2 := Nat.add_le_add
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm P) hTP)
        (QuadFrame.linear (Circumstances.frame D) _ (hm T) _ (hm Q) hTQ)
  have hcover : Y D ⊆ C.biUnion (fun T => T.1 ∩ Y D) := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := yLargeCover_any D h hg hy
    exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨hyT, hy⟩⟩
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) (Circumstances.x D)).trans
      (Circumstances.residualSix D)
  have hbound := (card_le_card hcover).trans card_biUnion_le
  have hupper : ∑ T ∈ C, (T.1 ∩ Y D).card ≤ 4 := by
    calc
      _ ≤ ∑ _T ∈ C, 2 := sum_le_sum hcap
      _ = _ := by rw [sum_const, smul_eq_mul]; change csz (Circumstances.c D) g * 2 = 4; rw [hg2]
  omega

set_option maxHeartbeats 800000 in
/- Without a free-color pair on Y, the counts are thirteen large blocks and one quad. -/
theorem one_quad_thirteen (D : Circumstances) (hc : colorSize D = 2)
    (h : noFreePairOnY D) : oneQuadThirteen D := by
  have hlo := freeColorLower_any D h
  have h01 : i0 D ≠ i1 D := SubA2Frame.hi01 (Circumstances.labels D)
  have h02 : i0 D ≠ i2 D := SubA2Frame.hi02 (Circumstances.labels D)
  have h12 : i1 D ≠ i2 D := SubA2Frame.hi12 (Circumstances.labels D)
  have h30 : i3 D ≠ i0 D := (SubA2Frame.hi03 (Circumstances.labels D)).symm
  have h31 : i3 D ≠ i1 D := (SubA2Frame.hi13 (Circumstances.labels D)).symm
  have h32 : i3 D ≠ i2 D := (SubA2Frame.hi23 (Circumstances.labels D)).symm
  have hO : (O D).card = 3 := by
    change ({i0 D, i1 D, i2 D} : Finset I).card = 3
    simp [h01, h02, h12]
  have hF : (F D).card = 3 := by
    have h4 : ({i3 D, i0 D, i1 D, i2 D} : Finset I).card = 4 := by
      simp [h01, h02, h12, h30, h31, h32]
    change (univ \ {i3 D, i0 D, i1 D, i2 D} : Finset I).card = 3
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
  let n := (Triples (Circumstances.M D)).card
  let q := ((Triples (Circumstances.M D)).filter (fun b => b.card = 4)).card
  have hsum : ∑ i : I, csz (Circumstances.c D) i = n := by
    simpa only [csz, cblk, card_attach, n] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hFset : F D = (univ \ {i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    ext i
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
      or_comm, or_left_comm]
  have hsp : n = (∑ i ∈ F D, csz (Circumstances.c D) i) +
      (∑ i ∈ O D, csz (Circumstances.c D) i) + 2 := by
    rw [hFset, ← hsum, ← show csz (Circumstances.c D) (i3 D) = 2 from hc]
    exact suba2_sum_I_split (Circumstances.labels D) (csz (Circumstances.c D))
  have hOlo : 3 ≤ ∑ i ∈ O D, csz (Circumstances.c D) i := by
    calc
      3 = ∑ _i ∈ O D, 1 := by rw [sum_const, smul_eq_mul, mul_one, hO]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have hFlo : 8 ≤ ∑ i ∈ F D, csz (Circumstances.c D) i := by
    by_cases hex : ∃ f ∈ F D, csz (Circumstances.c D) f = 2
    · obtain ⟨f, hf, hf2⟩ := hex
      let S := (F D).erase f
      have hS : S.card = 2 := by simp [S, hf, hF]
      have hl (g) (hg : g ∈ S) : 3 ≤ csz (Circumstances.c D) g := by
        obtain ⟨hgf, hgF⟩ := mem_erase.mp hg
        have hgl := hlo g hgF
        by_contra hne
        exact not_two_free_classes_any D h hf hgF hgf.symm hf2 (by omega)
      have hsumS : 6 ≤ ∑ i ∈ S, csz (Circumstances.c D) i := by
        calc
          6 = ∑ _i ∈ S, 3 := by rw [sum_const, smul_eq_mul, hS]
          _ ≤ _ := sum_le_sum hl
      rw [← add_sum_erase (F D) _ hf, hf2]
      exact Nat.add_le_add_left hsumS 2
    · have h9 : 9 ≤ ∑ i ∈ F D, csz (Circumstances.c D) i := by
        calc
          9 = ∑ _i ∈ F D, 3 := by rw [sum_const, smul_eq_mul, hF]
          _ ≤ _ := sum_le_sum fun i hi => by
            have h2 := hlo i hi
            have hne : csz (Circumstances.c D) i ≠ 2 := fun he => hex ⟨i, hi, he⟩
            omega
      omega
  obtain ⟨h13, hbudget, hzero⟩ := suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)
  change n ≤ 13 at h13
  change 2 * n + 3 * q ≤ 30 at hbudget
  change q = 0 → n ≤ 12 at hzero
  have hn : n = 13 := by omega
  have hq : q = 1 := by
    by_cases hz : q = 0
    · have := hzero hz
      omega
    · omega
  exact ⟨hq, hn⟩


theorem some_free_pair_on_Y (D : Circumstances) (hc : colorSize D = 2)
    (hn : ¬ oneQuadThirteen D) :
    ∃ f ∈ F D, ∃ y ∈ Y D, ∃ z : V, (({y, z} : B), f) ∈ Circumstances.A D := by
  by_contra! h
  exact hn (one_quad_thirteen D hc (fun f hf y z hy hp => h f hf y hy z hp))

end C00TwoOnlyBundle_YPairRequirement
end

section
/- A valid assignment on a maximal pair graph gives a potential bound
on every subgraph with the same painted large blocks. -/

open Finset E19H4Absorb7Pd9
open private V B S I Assign Triples Pairs Valid PairDegree rdeg remaining phi nb used
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  Circumstances.minimal Circumstances.residualSix Circumstances.valid Circumstances.proper
  Circumstances.labels Circumstances.assignedThree Circumstances.oneLarge colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

open private suba2_used_x suba2_f_pair_rdeg_ge5
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_HelperDefs (F O Y i0 i1 i2 i3)

namespace C00TwoOnlyBundle_EightPotentialTransport

private def upperPotential (P : S) (A : Assign) : Nat :=
  ∑ v : V, PairDegree (P \ A.image Prod.fst) v * PairDegree (P \ A.image Prod.fst) v

theorem lower (D : Circumstances) : 42 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  let M := Circumstances.M D
  let A := Circumstances.A D
  let x := Circumstances.x D
  let Y := nb (remaining M A) x
  let weight := fun v => rdeg M A v * rdeg M A v
  have hr : rdeg M A x = 6 := Circumstances.residualSix D
  have hcard : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hr
  have hx : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hweight (v : V) (hv : v ∈ Y) : 1 ≤ weight v := by
    have hpos : 0 < rdeg M A v := card_pos.mpr
      ⟨({x, v} : B), mem_filter.mpr ⟨mem_nb.mp hv, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact Nat.mul_le_mul hpos hpos
  have hy : 6 ≤ ∑ v ∈ Y, weight v := by
    calc
      6 = ∑ _v ∈ Y, 1 := by rw [sum_const, smul_eq_mul, mul_one, hcard]
      _ ≤ _ := sum_le_sum hweight
  calc
    42 = weight x + 6 := by simp [weight, hr]
    _ ≤ weight x + ∑ v ∈ Y, weight v := Nat.add_le_add_left hy _
    _ = ∑ v ∈ insert x Y, weight v := (sum_insert hx).symm
    _ ≤ phi M A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem lower_with_partner (D : Circumstances) {z : V} (hz : z ≠ Circumstances.x D)
    (hrz : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) z) :
    66 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  let M := Circumstances.M D
  let A := Circumstances.A D
  let x := Circumstances.x D
  let Y := nb (remaining M A) x
  let Y' := Y.erase z
  let weight := fun v => rdeg M A v * rdeg M A v
  have hr : rdeg M A x = 6 := Circumstances.residualSix D
  have hcard : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hr
  have hx : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have hY' : 5 ≤ Y'.card := by
    by_cases hm : z ∈ Y
    · simp [Y', card_erase_of_mem hm, hcard]
    · simp [Y', erase_eq_of_notMem hm, hcard]
  have hYweight (v : V) (hv : v ∈ Y') : 1 ≤ weight v := by
    have hpos : 0 < rdeg M A v := card_pos.mpr
      ⟨({x, v} : B), mem_filter.mpr ⟨mem_nb.mp (mem_erase.mp hv).2,
        mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact Nat.mul_le_mul hpos hpos
  have hy : 5 ≤ ∑ v ∈ Y', weight v := by
    calc
      5 ≤ ∑ _v ∈ Y', 1 := by rw [sum_const, smul_eq_mul, mul_one]; exact hY'
      _ ≤ _ := sum_le_sum hYweight
  have hzw : 25 ≤ weight z := Nat.mul_le_mul hrz hrz
  have hz' : z ∉ Y' := notMem_erase _ _
  have hx' : x ∉ insert z Y' := fun h =>
    (mem_insert.mp h).elim (fun he => hz he.symm) (fun he => hx (mem_erase.mp he).2)
  calc
    66 = weight x + (25 + 5) := by simp [weight, hr]
    _ ≤ weight x + (weight z + ∑ v ∈ Y', weight v) :=
      Nat.add_le_add_left (Nat.add_le_add hzw hy) _
    _ = ∑ v ∈ insert x (insert z Y'), weight v := by rw [sum_insert hx', sum_insert hz']
    _ ≤ phi M A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem lower_smaller (D : Circumstances) (hc : colorSize D = 2)
    (hn : ¬ oneQuadThirteen D) : 66 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  obtain ⟨f, hf, y, hy, z, hp⟩ := C00TwoOnlyBundle_YPairRequirement.some_free_pair_on_Y D hc hn
  let x := Circumstances.x D
  have hf' : f ∉ ({i0 D, i1 D, i2 D, i3 D} : Finset I) := by
    simp only [F, O, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hf ⊢
    tauto
  have hfx : f ∉ used (Circumstances.c D) (Circumstances.A D) x := by
    rw [suba2_used_x (Circumstances.proper D) (Circumstances.valid D)
      (Circumstances.assignedThree D) (Circumstances.oneLarge D) (Circumstances.labels D)]
    exact hf'
  have hzx : z ≠ x := fun he =>
    hfx (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [he], rfl⟩))
  exact lower_with_partner D hzx
    (suba2_f_pair_rdeg_ge5 (Circumstances.valid D) (Circumstances.minimal D)
      hzx.symm (Circumstances.residualSix D) (mem_nb.mp hy) hp hfx)

theorem lower_two_partners (D : Circumstances) {u v : V} (huv : u ≠ v)
    (hux : u ≠ Circumstances.x D) (hvx : v ≠ Circumstances.x D)
    (hru : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) u)
    (hrv : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v) :
    90 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  let M := Circumstances.M D
  let A := Circumstances.A D
  let x := Circumstances.x D
  let Y := nb (remaining M A) x
  let Z := (Y.erase u).erase v
  let weight := fun v => rdeg M A v * rdeg M A v
  have hr : rdeg M A x = 6 := Circumstances.residualSix D
  have hcard : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hr
  have hx : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have erase_lb (s : B) (w : V) : s.card ≤ (s.erase w).card + 1 := by
    by_cases hm : w ∈ s
    · rw [card_erase_of_mem hm]
      omega
    · simp [erase_eq_of_notMem hm]
  have hzcard : 4 ≤ Z.card := by
    have h1 := erase_lb Y u
    have h2 := erase_lb (Y.erase u) v
    change (Y.erase u).card ≤ Z.card + 1 at h2
    omega
  have hZY : Z ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
  have hZweight (w : V) (hw : w ∈ Z) : 1 ≤ weight w := by
    have hpos : 0 < rdeg M A w := card_pos.mpr
      ⟨({x, w} : B), mem_filter.mpr ⟨mem_nb.mp (hZY hw), mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact Nat.mul_le_mul hpos hpos
  have hZ : 4 ≤ ∑ w ∈ Z, weight w := by
    calc
      4 ≤ ∑ _w ∈ Z, 1 := by rw [sum_const, smul_eq_mul, mul_one]; exact hzcard
      _ ≤ _ := sum_le_sum hZweight
  have hu' : u ∉ insert v Z := by
    intro he
    exact (mem_insert.mp he).elim huv (fun hu => notMem_erase u Y (mem_erase.mp hu).2)
  have hv' : v ∉ Z := notMem_erase _ _
  have hx' : x ∉ insert u (insert v Z) := by
    simp only [mem_insert, not_or]
    exact ⟨hux.symm, hvx.symm, fun h => hx (hZY h)⟩
  calc
    90 = weight x + (25 + (25 + 4)) := by simp [weight, hr]
    _ ≤ weight x + (weight u + (weight v + ∑ w ∈ Z, weight w)) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul hru hru)
        (Nat.add_le_add (Nat.mul_le_mul hrv hrv) hZ)) _
    _ = ∑ w ∈ insert x (insert u (insert v Z)), weight w := by
      rw [sum_insert hx', sum_insert hu', sum_insert hv']
    _ ≤ phi M A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem lower_eight (D : Circumstances) (hc : colorSize D = 2)
    (h8 : (Triples (Circumstances.M D)).card = 8) :
    90 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  obtain ⟨y, hy, u, v, huv, hux, hvx, _, _, hru, hrv⟩ :=
    C00TwoOnlyBundle_EightFreeCover.some_two_high_neighbors D hc h8
  exact lower_two_partners D huv hux hvx hru hrv

theorem transfer (D : Circumstances) (P : S)
    (hsub : Pairs (Circumstances.M D) ⊆ P) (A : Assign)
    (hlarge : ∀ p ∈ A, ∀ T, Circumstances.c D T = p.2 → Disjoint T.1 p.1)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))
    {bound : Nat} (hlower : bound ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : upperPotential P A < bound) : False := by
  let K := A.filter fun p => p.1 ∈ Pairs (Circumstances.M D)
  have hv : Valid (Circumstances.c D) K := by
    refine ⟨fun p hp => ?_, fun p hp q hq he => ?_⟩
    · exact ⟨(mem_filter.mp hp).2, hlarge p (mem_filter.mp hp).1⟩
    · exact hpairs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 he
  have hremaining : remaining (Circumstances.M D) K ⊆ P \ A.image Prod.fst := by
    intro e he
    obtain ⟨heP, heK⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hsub heP, fun heA => ?_⟩
    obtain ⟨p, hp, hpEq⟩ := mem_image.mp heA
    exact heK (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpEq.symm ▸ heP⟩, hpEq⟩)
  have hdeg (v : V) : rdeg (Circumstances.M D) K v ≤ PairDegree (P \ A.image Prod.fst) v :=
    card_le_card (filter_subset_filter _ hremaining)
  have hphi : phi (Circumstances.M D) K ≤ upperPotential P A :=
    sum_le_sum fun v _ => Nat.mul_le_mul (hdeg v) (hdeg v)
  exact (not_lt_of_ge (hlower.trans ((Circumstances.minimal D K hv).trans hphi))) hbound

end C00TwoOnlyBundle_EightPotentialTransport
end

section
/- A permutation of points and colors preserves the assignment potential. -/

open Finset
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoOnlyBundle_EightPotentialTransport (upperPotential)

namespace C00TwoOnlyBundle_EightPotentialLabels

private def relabelEntry (e : V ≃ V) (c : I ≃ I) : (B × I) ≃ (B × I) :=
  Equiv.prodCongr e.finsetCongr c

private theorem first_image (e : V ≃ V) (c : I ≃ I) (A : Assign) :
    (A.map (relabelEntry e c).toEmbedding).image Prod.fst =
      (A.image Prod.fst).map e.finsetCongr.toEmbedding := by
  ext b
  constructor
  · intro h
    obtain ⟨p, hp, hpEq⟩ := mem_image.mp h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨q.1, mem_image.mpr ⟨q, hq, rfl⟩, hpEq⟩
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨relabelEntry e c p, mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩

private theorem degree_map (e : V ≃ V) (P : S) (v : V) :
    PairDegree (P.map e.finsetCongr.toEmbedding) (e v) = PairDegree P v := by
  have he : (P.map e.finsetCongr.toEmbedding).filter (e v ∈ ·) =
      (P.filter (v ∈ ·)).map e.finsetCongr.toEmbedding := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hve⟩ := mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      have hv : v ∈ a := by
        have h : e v ∈ a.map e.toEmbedding := hve
        obtain ⟨x, hx, he⟩ := mem_map.mp h
        exact e.injective he ▸ hx
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hv⟩, rfl⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      obtain ⟨haP, hva⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_map.mpr ⟨a, haP, rfl⟩, mem_map.mpr ⟨v, hva, rfl⟩⟩
  change ((P.map e.finsetCongr.toEmbedding).filter (e v ∈ ·)).card = (P.filter (v ∈ ·)).card
  rw [he, card_map]

private theorem potential_map (e : V ≃ V) (c : I ≃ I) (P : S) (A : Assign) :
    upperPotential (P.map e.finsetCongr.toEmbedding) (A.map (relabelEntry e c).toEmbedding) =
      upperPotential P A := by
  unfold upperPotential
  rw [first_image, ← Finset.map_sdiff]
  let R := P \ A.image Prod.fst
  symm
  exact Fintype.sum_equiv e (fun v => PairDegree R v * PairDegree R v)
    (fun v => PairDegree (R.map e.finsetCongr.toEmbedding) v *
      PairDegree (R.map e.finsetCongr.toEmbedding) v) (fun v => by rw [degree_map])

theorem transfer (D : Circumstances) (e : V ≃ V) (c : I ≃ I) (P : S) (A : Assign)
    (hsub : ∀ b ∈ Pairs (Circumstances.M D), b.map e.symm.toEmbedding ∈ P)
    (hlarge : ∀ p ∈ A, ∀ T, Circumstances.c D T = c p.2 → Disjoint (T.1.map e.symm.toEmbedding) p.1)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))
    {bound : Nat} (hlower : bound ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : upperPotential P A < bound) : False := by
  let Q := P.map e.finsetCongr.toEmbedding
  let mapped := A.map (relabelEntry e c).toEmbedding
  have hM : Pairs (Circumstances.M D) ⊆ Q := by
    intro b hb
    refine mem_map.mpr ⟨e.finsetCongr.symm b, hsub b hb, ?_⟩
    exact e.finsetCongr.apply_symm_apply b
  have hO (p : Finset V × I) (hp : p ∈ mapped) (T : ↑(Triples (Circumstances.M D)))
      (hT : Circumstances.c D T = p.2) : Disjoint T.1 p.1 := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hp
    have hz' := hlarge z hz T hT
    apply (disjoint_map e.symm.toEmbedding).mp
    change Disjoint (T.1.map e.symm.toEmbedding) (e.finsetCongr.symm (e.finsetCongr z.1))
    rw [e.finsetCongr.symm_apply_apply]
    exact hz'
  have hD : ∀ p ∈ mapped, ∀ q ∈ mapped, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    intro p hp q hq hne
    obtain ⟨p', hp', rfl⟩ := mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
    have hne' : p' ≠ q' := fun h => hne (congrArg (relabelEntry e c) h)
    obtain ⟨he, hd⟩ := hpairs p' hp' q' hq' hne'
    refine ⟨fun h => he (e.finsetCongr.injective h), ?_⟩
    intro h
    exact (disjoint_map e.toEmbedding).mpr (hd (c.injective h))
  have hB : upperPotential Q mapped < bound := by rwa [potential_map]
  exact C00TwoOnlyBundle_EightPotentialTransport.transfer D Q hM mapped hO hD hlower hB

end C00TwoOnlyBundle_EightPotentialLabels
end

section
/- Decode a checked numerical assignment and apply it to the actual pair graph. -/

open Finset E19H4Absorb7Pd9 C00TwoOnlyBundle_EightPotentialKernel
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoOnlyBundle_EightPotentialTransport (upperPotential)
open C00TwoOnlyBundle_EightQuadFourCheck (pairDegree incident)
open C00TwoOnlyBundle_EightPotentialKernel (vertices)
open C00TwoOnlyBundle_NormalizedCertificate (disjoint)

namespace C00TwoOnlyBundle_EightWitnessTransport

private def point (v : Nat) : V := ⟨v % 12, Nat.mod_lt _ (by decide)⟩

private def color (i : Nat) : I := ⟨i % 7, Nat.mod_lt _ (by decide)⟩

private def blockOf (p : Edge) : B := {point p.1, point p.2}

private def entryOf (p : Entry) : B × I := (blockOf p.1, color p.2)

private def graphOf (ps : List Edge) : S := (ps.map blockOf).toFinset

private def assignOf (ps : List Entry) : Assign := (ps.map entryOf).toFinset

private def ordered (p : Edge) : Prop := p.1 < p.2 ∧ p.2 < 12

private theorem point_val {v : Nat} (hv : v < 12) : (point v).val = v := Nat.mod_eq_of_lt hv

private theorem mem_blockOf {p : Edge} (hp : ordered p) (v : V) :
    v ∈ blockOf p ↔ incident v.val p = true := by
  have ha : p.1 < 12 := hp.1.trans hp.2
  simp only [blockOf, mem_insert, mem_singleton, incident, Bool.or_eq_true, beq_iff_eq]
  exact or_congr
    ⟨fun h => ((congrArg Fin.val h).trans (point_val ha)).symm, fun h => Fin.ext (h.symm.trans (point_val ha).symm)⟩
    ⟨fun h => ((congrArg Fin.val h).trans (point_val hp.2)).symm, fun h => Fin.ext (h.symm.trans (point_val hp.2).symm)⟩

private theorem block_injective {p q : Edge} (hp : ordered p) (hq : ordered q)
    (he : blockOf p = blockOf q) : p = q := by
  have hp1 : q.1 = p.1 ∨ q.2 = p.1 := by
    have hm : point p.1 ∈ blockOf q := he ▸ (mem_insert_self _ _)
    simpa only [incident, Bool.or_eq_true, beq_iff_eq, point_val (hp.1.trans hp.2)]
      using (mem_blockOf hq (point p.1)).mp hm
  have hp2 : q.1 = p.2 ∨ q.2 = p.2 := by
    have hm : point p.2 ∈ blockOf q := he ▸ (mem_insert_of_mem (mem_singleton_self _))
    simpa only [incident, Bool.or_eq_true, beq_iff_eq, point_val hp.2]
      using (mem_blockOf hq (point p.2)).mp hm
  have hp' := hp.1
  have hq' := hq.1
  exact Prod.ext (by omega) (by omega)

private theorem vertex_bit {p : Edge} (hp : ordered p) {v : V} (hv : v ∈ blockOf p) :
    (vertices p).testBit v.val = true := by
  have he := (mem_blockOf hp v).mp hv
  simp only [incident, Bool.or_eq_true, beq_iff_eq] at he
  rcases he with he | he <;>
    simp [vertices, Nat.testBit_or, he]

private theorem disjoint_blocks {p q : Edge} (hp : ordered p) (hq : ordered q)
    (h : disjoint (vertices p) (vertices q) = true) : Disjoint (blockOf p) (blockOf q) := by
  apply disjoint_left.mpr
  intro v hpv hqv
  have hzero : vertices p &&& vertices q = 0 := beq_iff_eq.mp h
  have ht := congrArg (fun n : Nat => n.testBit v.val) hzero
  simp [Nat.testBit_and, vertex_bit hp hpv, vertex_bit hq hqv] at ht

private theorem residual_eq {c : Case} (w : Witness c) (hord : ∀ e ∈ c.graph, ordered e) :
    graphOf c.graph \ (assignOf w.assignment).image Prod.fst = graphOf (residual c w.assignment) := by
  ext e
  constructor
  · intro he
    obtain ⟨hgraph, hnot⟩ := mem_sdiff.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hgraph)
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    apply decide_eq_true
    intro ha
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
    exact hnot (mem_image.mpr ⟨entryOf a, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨a, ha, rfl⟩), congrArg blockOf he⟩)
  · intro he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hpG := (List.mem_filter.mp hp).1
    refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hpG, rfl⟩), ?_⟩
    intro ha
    obtain ⟨a, ha, he⟩ := mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hB := block_injective (hord _ (w.edges _ hb)) (hord _ hpG) he
    exact (of_decide_eq_true (List.mem_filter.mp hp).2) (List.mem_map.mpr ⟨b, hb, hB⟩)

private theorem degree_eq {ps : List Edge} (hn : ps.Nodup)
    (ho : ∀ e ∈ ps, ordered e) (v : V) :
    PairDegree (graphOf ps) v = pairDegree ps v.val := by
  let selected := ps.filter (incident v.val)
  have hm : ((graphOf ps).filter (v ∈ ·)) = (selected.map blockOf).toFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨hp, hv⟩ := mem_filter.mp he
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp', (mem_blockOf (ho p hp') v).mp hv⟩, rfl⟩)
    · intro he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      obtain ⟨hp, hv⟩ := List.mem_filter.mp hp
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
        (mem_blockOf (ho p hp) v).mpr hv⟩
  have hN : (selected.map blockOf).Nodup := (hn.filter _).map_on fun p hp q hq he =>
    block_injective (ho p (List.mem_filter.mp hp).1) (ho q (List.mem_filter.mp hq).1) he
  change ((graphOf ps).filter (v ∈ ·)).card = selected.length
  rw [hm, List.toFinset_card_of_nodup hN, List.length_map]

private theorem potential_eq {c : Case} (w : Witness c) (hn : c.graph.Nodup)
    (hord : ∀ e ∈ c.graph, ordered e) :
    upperPotential (graphOf c.graph) (assignOf w.assignment) = potential (residual c w.assignment) := by
  let ps := residual c w.assignment
  have hsub : ps ⊆ c.graph := fun e he => (List.mem_filter.mp he).1
  have hN : ps.Nodup := hn.filter _
  have hde (v : V) := degree_eq hN (fun e he => hord e (hsub he)) v
  unfold upperPotential
  rw [residual_eq w hord]
  simp only [ps] at hde
  simp only [hde]
  rw [Finset.sum_fin_eq_sum_range]
  unfold potential
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact sum_congr rfl fun v hv => by simp [Finset.mem_range.mp hv]

private theorem compatible_of_ne {p q : Entry} {a : List Entry}
    (h : a.Pairwise compatible) (hp : p ∈ a) (hq : q ∈ a) (hne : p ≠ q) : compatible p q := by
  have hs {p q : Entry} (h : compatible q p) : compatible p q := by
    refine ⟨h.1.symm, fun he => ?_⟩
    simpa only [disjoint, Nat.and_comm] using h.2 he.symm
  induction a with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpx | hp'
    · subst hpx
      exact hfirst _ ((List.mem_cons.mp hq).resolve_left (fun he => hne he.symm))
    · rcases List.mem_cons.mp hq with hqx | hq'
      · subst hqx
        exact hs (hfirst _ hp')
      · exact ih htail hp' hq'

theorem contradiction_below (D : Circumstances) (e : V ≃ V) (k : I ≃ I)
    (c : Case) (w : Witness c) (hn : c.graph.Nodup) (ho : ∀ p ∈ c.graph, ordered p)
    (hsub : ∀ p ∈ Pairs (Circumstances.M D), p.map e.symm.toEmbedding ∈ graphOf c.graph)
    (hcover : ∀ T : ↑(Triples (Circumstances.M D)), ∀ v ∈ T.1.map e.symm.toEmbedding,
      let i := (k.symm (Circumstances.c D T)).val
      (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true)
    {limit : Nat} (hlower : limit ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : potential (residual c w.assignment) < limit) : False := by
  refine C00TwoOnlyBundle_EightPotentialLabels.transfer D e k (graphOf c.graph) (assignOf w.assignment)
    hsub ?_ ?_ hlower ?_
  · intro a ha T hT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have he : k.symm (Circumstances.c D T) = color p.2 := by
      change Circumstances.c D T = k (color p.2) at hT
      rw [hT, Equiv.symm_apply_apply]
    have hpCol : (color p.2).val = p.2 := Nat.mod_eq_of_lt (w.colors _ hp)
    have hAllowed := w.allowed _ hp
    have hzero : vertices p.1 &&& (c.rowMasks[p.2]! |||
        (if p.2 == c.distinguished then c.rowMasks[7]! else 0)) = 0 := beq_iff_eq.mp hAllowed
    apply disjoint_left.mpr
    intro v hv hv'
    have hbit := hcover T v hv
    rw [he, hpCol] at hbit
    dsimp only at hbit
    have hresult := congrArg (fun n : Nat => n.testBit v.val) hzero
    simp [Nat.testBit_and, vertex_bit (ho _ (w.edges _ hp)) hv'] at hresult
    simp only [Nat.testBit_or, beq_iff_eq, hresult.1, hresult.2, Bool.false_or] at hbit
    exact Bool.false_ne_true hbit
  · intro a ha b hb hne
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hpq := compatible_of_ne w.different hp hq (fun h => hne (congrArg entryOf h))
    have hop := ho _ (w.edges _ hp)
    have hoq := ho _ (w.edges _ hq)
    refine ⟨fun h => hpq.1 (block_injective hop hoq h), ?_⟩
    intro he
    have hc := congrArg Fin.val he
    change (color p.2).val = (color q.2).val at hc
    have hpc : (color p.2).val = p.2 := Nat.mod_eq_of_lt (w.colors _ hp)
    have hqc : (color q.2).val = q.2 := Nat.mod_eq_of_lt (w.colors _ hq)
    rw [hpc, hqc] at hc
    exact disjoint_blocks hop hoq (hpq.2 hc)
  · rw [potential_eq w hn ho]
    exact hbound

theorem contradiction_of_witness (D : Circumstances) (e : V ≃ V) (k : I ≃ I)
    (c : Case) (w : Witness c) (hn : c.graph.Nodup) (ho : ∀ p ∈ c.graph, ordered p)
    (hsub : ∀ p ∈ Pairs (Circumstances.M D), p.map e.symm.toEmbedding ∈ graphOf c.graph)
    (hcover : ∀ T : ↑(Triples (Circumstances.M D)), ∀ v ∈ T.1.map e.symm.toEmbedding,
      let i := (k.symm (Circumstances.c D T)).val
      (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true)
    (hlower : 90 ≤ phi (Circumstances.M D) (Circumstances.A D)) : False :=
  contradiction_below D e k c w hn ho hsub hcover hlower w.bound

end C00TwoOnlyBundle_EightWitnessTransport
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
open C00TwoOnlyBundle_EightColoring (Large)
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00TwoOnlyBundle_BalancedPairs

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

end C00TwoOnlyBundle_BalancedPairs
end

section
/- Search for disjoint pairs and return a partition certificate.
Unmatched rows become singleton classes. -/

namespace C00TwoOnlyBundle_FinitePairings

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

end C00TwoOnlyBundle_FinitePairings
end

section
/- Transport a checked numerical pairing partition back to the blocks
of the original C00 configuration. -/

open Finset C00TwoOnlyBundle_EncodedFamily
open scoped Classical
open private V I csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_NormalizedCertificate (block block_disjoint_sound)
open C00TwoOnlyBundle_MaskBridge (vertex_mask_bit)

namespace C00TwoOnlyBundle_PairedGeometryTransport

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
    (h : C00TwoOnlyBundle_FinitePairings.disjoint (encode l A) (encode l B) = true) : Disjoint A.1 B.1 := by
  apply disjoint_left.mpr
  intro v hvA hvB
  have ha := (enumerate_encodes l A.1 (l v).val).mpr ⟨v, hvA, rfl⟩
  have hb := (enumerate_encodes l B.1 (l v).val).mpr ⟨v, hvB, rfl⟩
  exact block_disjoint_sound (beq_iff_eq.mp h) _ ha hb

set_option maxHeartbeats 1000000 in
theorem contradiction_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00TwoOnlyBundle_FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) :
    False := by
  obtain ⟨groups, hPerm, hGroup, hNum⟩ := C00TwoOnlyBundle_FinitePairings.partition check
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
  refine C00TwoOnlyBundle_BalancedPairs.of_groups_at D f hc parts hlen'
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
          have hd : C00TwoOnlyBundle_FinitePairings.disjoint a b = true := hf
          have hm : C00TwoOnlyBundle_FinitePairings.disjoint (encode l (decode a)) (encode l (decode b)) = true := by
            rw [ha, hb]
            exact hd
          have h := disjoint_of_mask l hm
          exact List.pairwise_cons.mpr
            ⟨fun z hz => (List.mem_singleton.mp hz).symm ▸ h, by simp⟩

theorem contradiction (D : Circumstances) (hc : 3 ≤ colorSize D)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00TwoOnlyBundle_FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) : False :=
  contradiction_at D (SubA2Frame.i3 (Circumstances.labels D)) hc l actual hlen hcover check

end C00TwoOnlyBundle_PairedGeometryTransport
end

section
/- Transport a partition with at most six disjoint color classes. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private V Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_PairedGeometryTransport (encode encode_injective disjoint_of_mask)

namespace C00TwoOnlyBundle_SmallColoring

set_option maxHeartbeats 900000 in
theorem of_groups (D : Circumstances) (groups : List (List (Large D))) (hlen : groups.length ≤ 6)
    (hcover : ∀ a : Large D, a ∈ groups.flatten)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1)) : False := by
  have located (a : Large D) : ∃ i : Fin groups.length, a ∈ groups[i] := by
    obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp (hcover a)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i,hi⟩,he.symm ▸ ha⟩
  let index (a : Large D) : Fin groups.length := (located a).choose
  let paint : Paint (Circumstances.M D) 6 :=
    fun a => ⟨(index a).val, (index a).isLt.trans_le hlen⟩
  have loc (a : Large D) : a ∈ groups[index a] := (located a).choose_spec
  apply Circumstances.noSix D
  refine ⟨paint, ?_⟩
  intro a b hab hmeet hs
  have eq : index a = index b := Fin.ext (congrArg (fun i : Fin 6 => i.val) hs)
  have ha := loc a
  have hgrp : groups[index a] = groups[index b] := congrArg (fun k : Fin groups.length => groups[k]) eq
  have hb : b ∈ groups[index a] := hgrp.symm ▸ loc b
  obtain ⟨i,hi,hai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hbj⟩ := List.mem_iff_getElem.mp hb
  have hne : i ≠ j := by
    intro he
    subst j
    exact hab (hai.symm.trans hbj)
  have hp := List.pairwise_iff_getElem.mp (hdisj _ (List.getElem_mem (index a).isLt))
  obtain ⟨v,hv⟩ := hmeet
  obtain ⟨hvA,hvB⟩ := mem_inter.mp hv
  rcases lt_or_gt_of_ne hne with hij | hji
  · dsimp only [Fin.getElem_fin] at hai hbj; have hd := hp i j hi hj hij; rw [hai, hbj] at hd; exact disjoint_left.mp hd hvA hvB
  · dsimp only [Fin.getElem_fin] at hai hbj; have hd := hp j i hj hi hji; rw [hbj, hai] at hd; exact disjoint_left.mp hd hvB hvA

set_option maxHeartbeats 900000 in
theorem masks (D : Circumstances) (l : V ↪ Fin 12) (actual : List (Large D))
    (groups : List (List Nat)) (hlen : groups.length ≤ 6)
    (hcover : ∀ a : Large D, a ∈ actual)
    (hrows : groups.flatten.Perm (actual.map (encode l)))
    (hdisj : ∀ g ∈ groups, g.Pairwise fun a b => C00TwoOnlyBundle_FinitePairings.disjoint a b = true) : False := by
  by_cases hn : actual = []
  · subst actual
    exact of_groups D [] (by simp) (fun a => by simpa using hcover a) (by simp)
  obtain ⟨B,_⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff_ne_nil.mpr hn)
  letI : Nonempty (Large D) := ⟨B⟩
  let decode : Nat → Large D := Function.invFun (encode l)
  have hLeft : Function.LeftInverse decode (encode l) :=
    Function.leftInverse_invFun (encode_injective l D)
  let parts := groups.map (List.map decode)
  have hflat : parts.flatten.Perm actual := by
    rw [show parts.flatten = groups.flatten.map decode by symm; exact List.map_flatten]
    simpa only [List.map_map,hLeft.comp_eq_id,List.map_id] using hrows.map decode
  apply of_groups D parts (by simpa [parts] using hlen) (fun a => hflat.mem_iff.mpr (hcover a))
  intro g hg
  obtain ⟨values,hv,rfl⟩ := List.mem_map.mp hg
  have decode_right (v : Nat) (hm : v ∈ values) : encode l (decode v) = v := by
    obtain ⟨A,_,rfl⟩ := List.mem_map.mp (hrows.mem_iff.mp (List.mem_flatten.mpr ⟨values,hv,hm⟩))
    exact congrArg (encode l) (hLeft A)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < values.length := by simpa using hi
  have hj' : j < values.length := by simpa using hj
  have hd := List.pairwise_iff_getElem.mp (hdisj values hv) i j hi' hj' hij
  simp only [List.getElem_map]
  apply disjoint_of_mask l
  rw [decode_right _ (List.getElem_mem hi'),decode_right _ (List.getElem_mem hj')]
  exact hd

set_option maxHeartbeats 1200000 in
theorem extend_matching (D : Circumstances) (l : V ↪ Fin 12)
    (actual : List (Large D)) (groups : List (List (Large D))) {need : Nat}
    (hSizes : groups.length + (actual.length - need) ≤ 6)
    (hcover : ∀ a : Large D, a ∈ actual ++ groups.flatten)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1))
    (hcheck : C00TwoOnlyBundle_FinitePairings.check actual.length need (actual.map (encode l)) = true) : False := by
  classical
  obtain ⟨nums,hperm,hgroup,hnum⟩ := C00TwoOnlyBundle_FinitePairings.partition hcheck
  by_cases hn : actual = []
  · subst actual
    exact of_groups D groups (by simpa using hSizes)
      (fun a => by simpa using hcover a) hdisj
  have hpos : 0 < actual.length := List.length_pos_iff_ne_nil.mpr hn
  obtain ⟨b,_⟩ := List.length_pos_iff_exists_mem.mp hpos
  letI : Nonempty (Large D) := ⟨b⟩
  let decode : Nat → Large D := Function.invFun (encode l)
  have hLeft : Function.LeftInverse decode (encode l) :=
    Function.leftInverse_invFun (encode_injective l D)
  let parts := nums.map (List.map decode)
  have hflat : parts.flatten.Perm actual := by
    rw [show parts.flatten = nums.flatten.map decode by symm; exact List.map_flatten]
    simpa only [List.map_map,hLeft.comp_eq_id,List.map_id] using hperm.map decode
  have hlen' : (parts ++ groups).length ≤ 6 := by
    rw [List.length_map] at hnum
    simp only [parts,List.length_append,List.length_map]
    omega
  have hpcover (a : Large D) : a ∈ (parts ++ groups).flatten := by
    rw [List.flatten_append]
    rcases List.mem_append.mp (hcover a) with h | h
    · exact List.mem_append_left _ (hflat.mem_iff.mpr h)
    · exact List.mem_append_right _ h
  apply of_groups D (parts ++ groups) hlen' hpcover
  intro g hg
  rcases List.mem_append.mp hg with hp | hp
  · obtain ⟨values,hv',rfl⟩ := List.mem_map.mp hp
    have hf := hgroup values hv'
    have decode_right (v : Nat) (hv : v ∈ values) : encode l (decode v) = v := by
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_flatten.mpr ⟨values,hv',hv⟩))
      exact congrArg (encode l) (hLeft A)
    cases values with
    | nil => exact (show False from hf).elim
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t =>
        cases t with
        | cons c t => exact (show False from hf).elim
        | nil =>
          have hb : C00TwoOnlyBundle_FinitePairings.disjoint (encode l (decode a)) (encode l (decode b)) = true := by
            rw [decode_right a (by simp),decode_right b (by simp)]
            exact hf
          exact List.pairwise_cons.mpr
            ⟨fun z hz => (List.mem_singleton.mp hz).symm ▸ disjoint_of_mask l hb, by simp⟩
  · exact hdisj _ hp

end C00TwoOnlyBundle_SmallColoring
end

section
/- Geometry check for the positive-quad C00 cases with a three-block
distinguished color. The distinguished block containing x occupies
labels 0, 1, 2. A selected singleton triple uses the first available
label in each of the three distinguished blocks. -/

open C00TwoOnlyBundle_NormalizedCertificate
open C00TwoOnlyBundle_NormalizedCertificate (block disjoint triplesFrom quadsFrom)

namespace C00TwoOnlyBundle_H1QuadGeometryCheck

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
  C00TwoOnlyBundle_FinitePairings.check rows.length (rows.length - 7) (rows.map vertices)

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

end C00TwoOnlyBundle_H1QuadGeometryCheck
end

section
/- The packed rows preserve linearity, intersections, and quad counts. -/

open Finset C00TwoOnlyBundle_EncodedFamily C00TwoOnlyBundle_NormalizedCertificate
open scoped Classical
open private V Triples td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels Circumstances.oneLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_EightCliques (linear large_max)
open C00TwoOnlyBundle_NormalizedCertificate (block block_disjoint_sound triplesFrom quadsFrom disjoint)
open C00TwoOnlyBundle_MaskBridge (vertex_mask_bit)
open C00TwoOnlyBundle_EncodedFamily (embedIndex)
open C00TwoOnlyBundle_H1QuadGeometryCheck (vertices meets compatible)

namespace C00TwoOnlyBundle_H1PackedRows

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
      apply C00TwoOnlyBundle_MaskBridge.block_eq_of_mem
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
      apply C00TwoOnlyBundle_MaskBridge.block_eq_of_mem
      intro n
      rw [← hsort]
      exact (e n).symm
    rw [encode, if_neg h4, hsame]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩)

theorem candidate (D : Circumstances) (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 0)
    (T : Large D) (hn : T ≠ SubA2Frame.Tx (Circumstances.labels D)) :
    encode l T ∈ C00TwoOnlyBundle_H1QuadGeometryCheck.candidateRows := by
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

end C00TwoOnlyBundle_H1PackedRows
end

section
open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Pairs Triples Paint Proper cblk csz phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.Tx SubA2Frame.i3 SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.A Circumstances.c
  Circumstances.x Circumstances.labels Circumstances.frame Circumstances.core
  Circumstances.proper Circumstances.noSix Circumstances.nonemptyColors
  colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private smallerCase largeCount quadCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

open C00TwoOnlyBundle_HelperDefs (proper_disjoint)
open C00TwoOnlyBundle_EightColoring (Large)
open C00TwoOnlyBundle_EncodedFamily (enumerate enumerate_encodes Encodes)
open C00TwoOnlyBundle_NormalizedCertificate (Block block disjoint triplesFrom quadsFrom)
open C00TwoOnlyBundle_PackedColumns (code word bit_iff no_inversion)
open C00TwoOnlyBundle_TwoOnlyFrame (Tx x_in_tx enclosing code_of_encoded label_frame)
open C00TwoOnlyBundle_TwoOnlyLayout (Order Order.rows Order.valid rows_nodup)
open C00TwoOnlyBundle_TwoOnlyMinimum (guard key least_order strict_orders minimum_orientation)
open C00TwoOnlyBundle_EightWitnessTransport (graphOf ordered)
open C00TwoOnlyBundle_FastKernel (RowF frame emOfVm riseOfVm stayOfVm edgeIdx66 edgeBit66 pairOfIdx66
  emOfVm_testBit emOfVm_testBit_ge edgeIdx66_pairOfIdx66 riseOfVm_testBit land_lor_zero_of
  poolF poolF_ok poolF_has_tri Paintable endFast endFast_witness
  graph66 graph66_nodup graph66_ord txVm txEm txStay frameVm frameEm frameStay
  initEm initSm tx_consts_ok frame_consts_ok allHits allHits_iff
  smInv smInv_init smInv_step pairsQ pairsEm pairsCm pairsValid
  windowFast windowFast_sound)

namespace C00TwoOnlyBundle_Bridge

private theorem bit_eq_of_code_eq {e1 e2 : V ≃ Fin 12} {s : B}
    (h : code e1 s = code e2 s) (i : Nat) :
    (∃ v ∈ s, (e1 v).val = i) ↔ (∃ v ∈ s, (e2 v).val = i) := by
  rw [← bit_iff e1 s i, ← bit_iff e2 s i, h]

private theorem singleton_hits (D : Circumstances) {a b : Large D}
    (ha : csz (Circumstances.c D) (Circumstances.c D a) = 1)
    (hb : csz (Circumstances.c D) (Circumstances.c D b) = 1) (hne : a ≠ b) :
    (a.1 ∩ b.1).Nonempty := by
  by_contra h
  let c := Circumstances.c D
  have hneC : c a ≠ c b := by
    intro he
    have haM : a ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
    have hbM : b ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, he.symm⟩
    exact hne (card_le_one.mp (le_of_eq ha) a haM b hbM)
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c b else c u
  have hp : Proper p := by
    intro u v huv hmeet he
    by_cases hu : u = a
    · subst u
      have hv : c v = c b := by simpa [p, huv.symm] using he.symm
      have hvb : v = b := by
        have hm1 : v ∈ cblk c (c b) := mem_filter.mpr ⟨mem_attach _ _, hv⟩
        have hm2 : b ∈ cblk c (c b) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        exact card_le_one.mp (le_of_eq hb) v hm1 b hm2
      subst v; exact h hmeet
    · by_cases hv : v = a
      · subst v
        have hu' : c u = c b := by simpa [p, hu] using he
        have hub : u = b := by
          have hm1 : u ∈ cblk c (c b) := mem_filter.mpr ⟨mem_attach _ _, hu'⟩
          have hm2 : b ∈ cblk c (c b) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          exact card_le_one.mp (le_of_eq hb) u hm1 b hm2
        subst u; exact h (by simpa only [inter_comm] using hmeet)
      · exact Circumstances.proper D u v huv hmeet (by simpa [p, hu, hv] using he)
  have hpos := csz_pos_of_no6 hp (Circumstances.noSix D) (c a)
  have hempty : cblk p (c a) = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
    have hpu := (mem_filter.mp hu).2
    by_cases hua : u = a
    · subst u; exact hneC.symm (by simpa [p] using hpu)
    · have hcu : c u = c a := by simpa [p, hua] using hpu
      have hm1 : u ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, hcu⟩
      have hm2 : a ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
      exact hua (card_le_one.mp (le_of_eq ha) u hm1 a hm2)
  change 1 ≤ (cblk p (c a)).card at hpos
  rw [hempty, card_empty] at hpos; omega

private theorem land_ne_zero_of_nonempty (e : V ≃ Fin 12) {a b : B}
    (h : (a ∩ b).Nonempty) : Nat.land (code e a) (code e b) ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hva, hvb⟩ := mem_inter.mp hv
  have ha : (code e a).testBit (e v).val = true := (bit_iff e a (e v).val).mpr ⟨v, hva, rfl⟩
  have hb : (code e b).testBit (e v).val = true := (bit_iff e b (e v).val).mpr ⟨v, hvb, rfl⟩
  intro hz
  have ht := congrArg (fun n => n.testBit (e v).val) hz
  change ((code e a &&& code e b).testBit (e v).val) = (0 : Nat).testBit (e v).val at ht
  simp [Nat.testBit_and, ha, hb] at ht

private theorem land_eq_zero_of_disjoint (e : V ≃ Fin 12) {a b : B}
    (h : Disjoint a b) : Nat.land (code e a) (code e b) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  change ((code e a &&& code e b).testBit i) = false
  rw [Nat.testBit_and]
  cases ha : (code e a).testBit i <;> cases hb : (code e b).testBit i <;> simp
  obtain ⟨va, hva, hea⟩ := (bit_iff e a i).mp ha
  obtain ⟨vb, hvb, heb⟩ := (bit_iff e b i).mp hb
  have hev : va = vb := e.injective (Fin.ext (hea.trans heb.symm))
  subst hev; exact disjoint_left.mp h hva hvb

private theorem land_lor_zero_right {a b c : Nat} (hb : Nat.land a b = 0) (hc : Nat.land a c = 0) :
    Nat.land a (Nat.lor b c) = 0 := by
  change (a &&& (b ||| c)) = 0
  rw [Nat.and_comm]
  exact land_lor_zero_of
    (by change (b &&& a) = 0; rw [Nat.and_comm]; exact hb)
    (by change (c &&& a) = 0; rw [Nat.and_comm]; exact hc)

private theorem em_disj_of_linear {D : Circumstances} (e : V ≃ Fin 12) {A B : B}
    (hAL : A ∈ Circumstances.L D) (hBL : B ∈ Circumstances.L D) (hne : A ≠ B) :
    Nat.land (emOfVm (code e A)) (emOfVm (code e B)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.zero_testBit]
  change ((emOfVm (code e A) &&& emOfVm (code e B)).testBit k) = false
  rw [Nat.testBit_and]
  by_cases hk : k < 66
  · have hp := edgeIdx66_pairOfIdx66 hk
    let u := (pairOfIdx66 k).1; let v := (pairOfIdx66 k).2
    have hkeq : edgeIdx66 u v = k := hp.2.2
    rw [← hkeq, emOfVm_testBit _ hp.1 hp.2.1, emOfVm_testBit _ hp.1 hp.2.1]
    cases hAu : (code e A).testBit u <;> cases hAv : (code e A).testBit v <;>
      cases hBu : (code e B).testBit u <;> cases hBv : (code e B).testBit v <;> simp
    obtain ⟨xu, hxuA, hxeu⟩ := (bit_iff e A u).mp hAu
    obtain ⟨xv, hxvA, hxev⟩ := (bit_iff e A v).mp hAv
    obtain ⟨yu, hyuB, hyeu⟩ := (bit_iff e B u).mp hBu
    obtain ⟨yv, hyvB, hyev⟩ := (bit_iff e B v).mp hBv
    have hxyu : xu = yu := e.injective (Fin.ext (hxeu.trans hyeu.symm))
    have hxyv : xv = yv := e.injective (Fin.ext (hxev.trans hyev.symm))
    have hne_uv : xu ≠ xv := fun h => by subst h; have := hxeu.symm.trans hxev; omega
    have hsub : {xu, xv} ⊆ A ∩ B := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hxuA, hxyu ▸ hyuB⟩
      · exact mem_inter.mpr ⟨hxvA, hxyv ▸ hyvB⟩
    have hcard := card_le_card hsub
    rw [card_pair hne_uv] at hcard
    have hlin := QuadFrame.linear (Circumstances.frame D) A hAL B hBL hne
    omega
  · rw [emOfVm_testBit_ge _ (by omega)]; simp

private theorem quad_sum_eq (D : Circumstances) {xs : List (Large D)}
    (hn : xs.Nodup) (hall : ∀ a : Large D, a ∈ xs) (q : Nat) (hq : quadCount D = q) :
    (xs.map fun a => (if a.1.card = 4 then 1 else 0 : Nat)).sum = q := by
  have hts : xs.toFinset = (univ : Finset (Large D)) :=
    eq_univ_iff_forall.mpr fun a => List.mem_toFinset.mpr (hall a)
  have hsum : (xs.map fun a => (if a.1.card = 4 then 1 else 0 : Nat)).sum =
      ∑ a ∈ (univ : Finset (Large D)), (if a.1.card = 4 then 1 else 0 : Nat) := by
    rw [← hts, List.sum_toFinset _ hn]
  rw [hsum, ← sum_filter, sum_const, smul_eq_mul, mul_one, ← hq]
  unfold quadCount
  refine card_bij (fun a _ => a.1) (fun a ha => mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ he => Subtype.ext he) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)

private theorem paintFast_impossible (D : Circumstances) (e : V ≃ Fin 12)
    (actual : List (Large D)) (tail : List (List (Large D))) (lim : Nat)
    (hlim : lim + tail.length ≤ 6)
    (hcover : ∀ a : Large D, a ∈ actual ++ tail.flatten)
    (hdisj : ∀ g ∈ tail, g.Pairwise fun a b => Disjoint a.1 b.1)
    (rows : List Nat) (hperm : rows.Perm (actual.map fun a => code e a.1))
    (hpaint : Paintable lim rows) : False := by
  obtain ⟨gs, hglen, hgperm, hgpw⟩ := hpaint
  have hcode_eq : ∀ a : Large D, code e a.1 = C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding a :=
    fun a => code_of_encoded (enumerate_encodes e.toEmbedding a.1)
  have hgperm' : gs.flatten.Perm (actual.map (C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding)) := by
    refine hgperm.trans (hperm.trans ?_)
    have heq : (actual.map fun a => code e a.1) = actual.map (C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding) :=
      List.map_congr_left fun a _ => hcode_eq a
    rw [heq]
  by_cases hn : actual = []
  · subst hn
    exact C00TwoOnlyBundle_SmallColoring.of_groups D tail (by omega) (fun a => by simpa using hcover a) hdisj
  obtain ⟨b0, _⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff_ne_nil.mpr hn)
  letI : Nonempty (Large D) := ⟨b0⟩
  let decode : Nat → Large D := Function.invFun (C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding)
  have hLeft : Function.LeftInverse decode (C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding) :=
    Function.leftInverse_invFun (C00TwoOnlyBundle_PairedGeometryTransport.encode_injective e.toEmbedding D)
  let parts := gs.map (List.map decode)
  have hflat : parts.flatten.Perm actual := by
    rw [show parts.flatten = gs.flatten.map decode by symm; exact List.map_flatten]
    simpa only [List.map_map, hLeft.comp_eq_id, List.map_id] using hgperm'.map decode
  apply C00TwoOnlyBundle_SmallColoring.of_groups D (parts ++ tail) (by simp only [parts, List.length_append, List.length_map]; omega)
  · intro a; rw [List.flatten_append]
    rcases List.mem_append.mp (hcover a) with h | h
    · exact List.mem_append_left _ (hflat.mem_iff.mpr h)
    · exact List.mem_append_right _ h
  · intro g hg
    rcases List.mem_append.mp hg with hp | hp
    · obtain ⟨vals, hv, rfl⟩ := List.mem_map.mp hp
      have decode_right (v : Nat) (hm : v ∈ vals) : C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding (decode v) = v := by
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp (hgperm'.mem_iff.mp (List.mem_flatten.mpr ⟨vals, hv, hm⟩))
        exact congrArg (C00TwoOnlyBundle_PairedGeometryTransport.encode e.toEmbedding) (hLeft A)
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      have hi' : i < vals.length := by simpa using hi
      have hj' : j < vals.length := by simpa using hj
      have hd := List.pairwise_iff_getElem.mp (hgpw vals hv) i j hi' hj' hij
      simp only [List.getElem_map]
      apply C00TwoOnlyBundle_PairedGeometryTransport.disjoint_of_mask e.toEmbedding
      rw [decode_right _ (List.getElem_mem hi'), decode_right _ (List.getElem_mem hj')]
      exact hd
    · exact hdisj g hp

private theorem rev_color_map (D : Circumstances) (p : Order D) (hp : p.valid)
    (m : Nat) (hm : (Triples (Circumstances.M D)).card = m) :
    ∃ k : I ≃ I,
      ∀ j : Fin 7,
        (j.val < p.double.length → ∀ h : j.val < p.double.reverse.length,
          k j = Circumstances.c D (p.double.reverse[j.val]'h).1) ∧
        (j.val = p.double.length → k j = SubA2Frame.i3 (Circumstances.labels D)) ∧
        (p.double.length < j.val → ∀ h : j.val - (p.double.length + 1) < p.single.reverse.length,
          k j = Circumstances.c D (p.single.reverse[j.val - (p.double.length + 1)]'h)) := by
  have ⟨hS, hD, hSingle, ⟨hTne, hC0⟩, hDoubles, _⟩ := hp
  let c := Circumstances.c D
  let i3 := SubA2Frame.i3 (Circumstances.labels D)
  let cs : List I := (p.double.reverse.map fun ab => c ab.1) ++ [i3] ++ (p.single.reverse.map c)
  have hlen : cs.length = 7 := by simp [cs]; omega
  have hNrows := rows_nodup hp
  have hNcs : cs.Nodup := by
    have hdisj_sc : ∀ s ∈ p.single, c s ≠ i3 := by
      intro s hs he
      have hs1 := hSingle s hs
      have hsz2 : csz c i3 = 2 := by change (cblk c i3).card = 2; rw [hC0, card_pair hTne]
      dsimp only [c, i3] at he hsz2; rw [he] at hs1; omega
    have hdisj_sd : ∀ s ∈ p.single, ∀ ab ∈ p.double, c s ≠ c ab.1 := by
      intro s hs ab hab he
      have hs1 := hSingle s hs
      obtain ⟨hne, _, hblk, _⟩ := hDoubles ab hab
      have hsz2 : csz c (c ab.1) = 2 := by change (cblk c (c ab.1)).card = 2; rw [hblk, card_pair hne]
      dsimp only [c] at he hsz2; rw [he] at hs1; omega
    have hNs : (p.single.reverse.map c).Nodup := by
      have hsN : p.single.reverse.Nodup :=
        List.nodup_reverse.mpr (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).nodup hNrows)
      exact List.nodup_map_iff_inj_on hsN |>.mpr fun a ha b hb he => by
        have h1 := hSingle a (List.mem_reverse.mp ha)
        have hm1 : a ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        have hm2 : b ∈ cblk c (c a) := mem_filter.mpr ⟨mem_attach _ _, he.symm⟩
        exact card_le_one.mp (le_of_eq h1) a hm1 b hm2
    have hNd : (p.double.reverse.map fun ab => c ab.1).Nodup := by
      rw [List.map_reverse, List.nodup_reverse]
      have hflatN : (p.double.flatMap fun ab => [ab.1, ab.2]).Nodup :=
        (List.sublist_append_right _ _).nodup hNrows
      have hgo : ∀ l : List (Large D × Large D),
          (∀ ab ∈ l, ab.1 ≠ ab.2 ∧ c ab.1 ≠ i3 ∧ cblk c (c ab.1) = {ab.1, ab.2}) →
          (l.flatMap fun ab => [ab.1, ab.2]).Nodup →
          (l.map fun ab => c ab.1).Nodup := by
        intro l hl hfn
        induction l with
        | nil => simp
        | cons ab t ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hfn
          obtain ⟨h1n, h2n, htn⟩ := hfn
          refine List.nodup_cons.mpr ⟨?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) htn⟩
          intro hmem; obtain ⟨xy, hxy, hec⟩ := List.mem_map.mp hmem
          have hblk := (hl ab List.mem_cons_self).2.2
          have hxm : xy.1 ∈ cblk c (c ab.1) := mem_filter.mpr ⟨mem_attach _ _, hec⟩
          rw [hblk, mem_insert, mem_singleton] at hxm
          have hxf : xy.1 ∈ t.flatMap fun p => [p.1, p.2] := List.mem_flatMap.mpr ⟨xy, hxy, by simp⟩
          rcases hxm with h | h
          · exact h1n (List.mem_cons_of_mem _ (h ▸ hxf))
          · exact h2n (h ▸ hxf)
      exact hgo p.double (fun ab hab => let h := hDoubles ab hab; ⟨h.1, h.2.1, h.2.2.1⟩) hflatN
    refine (List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hNd, List.nodup_singleton i3, ?_⟩, hNs, ?_⟩)
    · intro x hx y hy; rw [List.mem_singleton.mp hy]
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx
      exact (hDoubles ab (List.mem_reverse.mp hab)).2.1
    · intro x hx y hy; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx
        exact (hdisj_sd s (List.mem_reverse.mp hs) ab (List.mem_reverse.mp hab)).symm
      · rw [List.mem_singleton.mp hx]; exact (hdisj_sc s (List.mem_reverse.mp hs)).symm
  let f : I → I := fun j => cs[j.val]'(by omega)
  have hf : Function.Injective f := fun a b he => Fin.ext ((List.Nodup.getElem_inj_iff hNcs).mp he)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun j => ⟨fun hlt h1 => ?_, fun heq => ?_, fun hgt h2 => ?_⟩⟩
  · change cs[j.val]'_ = _; simp only [cs, List.append_assoc]
    have h1' : j.val < (p.double.reverse.map fun ab => c ab.1).length := by simp; exact hlt
    rw [List.getElem_append_left h1', List.getElem_map]
  · change cs[j.val]'_ = _; simp only [cs, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega)]
    have h0 : j.val - p.double.length = 0 := by omega
    simp [h0, i3]
  · change cs[j.val]'_ = _; simp only [cs, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega)]
    have hidx : j.val - p.double.length = (j.val - (p.double.length + 1)) + 1 := by omega
    simp [hidx, c]

set_option maxHeartbeats 2500000 in
theorem twoOnly_impossible (D : Circumstances)
    (hc : colorSize D = 2)
    (hs : smallerCase D)
    (m q : Nat)
    (hm : largeCount D = m) (hm10 : 10 ≤ m) (hm12 : m ≤ 12)
    (hq : quadCount D = q)
    (hcolors : ∀ i : I, csz (Circumstances.c D) i ≤ 2)
    (hquadPool : q ≠ 0 → ∀ vs ∈ quadsFrom (List.range 11), ∃ r ∈ poolF q, r.vm = (block vs).vertices ∧ r.q = 1)
    (hw : ∀ mode : Nat, (q = 0 → mode = 1 ∨ mode = 2) → (q ≠ 0 → mode = 0) →
      windowFast m q mode 0 999 0 999 0 999 0 16777216 = true) :
    False := by
  have hmCard : (Triples (Circumstances.M D)).card = m := hm
  have hQex : ∃ Q : B,
      (Q = ∅ ∨ Q ∈ Circumstances.L D ∧ Q.card = 4) ∧
      (Q.card = 0 ∨ Q.card = 4) ∧
      Circumstances.x D ∉ Q ∧ (Tx D ∩ Q).card ≤ 1 ∧
      (Q.card = 0 ↔ q ≠ 0) ∧ (∀ T : Large D, T.1 ≠ Q) := by
    by_cases hq0 : q = 0
    · obtain ⟨Q, hQL, hQ4, hxQ, hTQ⟩ := enclosing D
      refine ⟨Q, Or.inr ⟨hQL, hQ4⟩, Or.inr hQ4, hxQ, hTQ, by omega, ?_⟩
      intro T hTQeq
      have hmem : Q ∈ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) :=
        mem_filter.mpr ⟨hTQeq ▸ T.2, hQ4⟩
      have hpos : 0 < quadCount D := card_pos.mpr ⟨Q, hmem⟩
      omega
    · refine ⟨∅, Or.inl rfl, Or.inl rfl, by simp, by simp, by simp [hq0], ?_⟩
      intro T hTe
      have h3 := (mem_filter.mp T.2).2
      rw [hTe] at h3; simp at h3
  obtain ⟨Q, hQmem, hQcard, hxQ, hTQ, hQzero, hQne⟩ := hQex
  obtain ⟨ref, mode, hmode_le, href_x, href_tx, href_Q, hmode_zero⟩ :=
    label_frame D Q hQcard hxQ hTQ
  have hmode_spec : (q = 0 → mode = 1 ∨ mode = 2) ∧ (q ≠ 0 → mode = 0) :=
    ⟨fun hq0 => by have : mode ≠ 0 := fun h0 => (hQzero.mp (hmode_zero.mp h0)) hq0; omega,
     fun hqne => hmode_zero.mpr (hQzero.mpr hqne)⟩
  have hwin : windowFast m q mode 0 999 0 999 0 999 0 16777216 = true := hw mode hmode_spec.1 hmode_spec.2
  obtain ⟨e, p, hguard, hp_valid, hmin⟩ := least_order D Q ref hc hcolors
  have hgx : code e {Circumstances.x D} = code ref {Circumstances.x D} := by
    have := congrArg (fun l => l[0]?) hguard; simpa [word, C00TwoOnlyBundle_TwoOnlyMinimum.guard] using this
  have hgTx : code e (Tx D) = code ref (Tx D) := by
    have := congrArg (fun l => l[1]?) hguard; simpa [word, C00TwoOnlyBundle_TwoOnlyMinimum.guard] using this
  have hgQ : code e Q = code ref Q := by
    have := congrArg (fun l => l[2]?) hguard; simpa [word, C00TwoOnlyBundle_TwoOnlyMinimum.guard] using this
  have hex : (e (Circumstances.x D)).val = 11 := by
    obtain ⟨v, hv, hev⟩ := (bit_eq_of_code_eq hgx 11).mpr ⟨Circumstances.x D, mem_singleton_self _, href_x⟩
    rw [mem_singleton.mp hv] at hev; exact hev
  have hcodeTx : code e (Tx D) = txVm := by
    have heTx : Encodes e.toEmbedding [0, 1, 11] (Tx D) :=
      fun i => (href_tx i).trans (bit_eq_of_code_eq hgTx i).symm
    rw [code_of_encoded heTx, ← tx_consts_ok.1]
  have hcodeTx' : code e (SubA2Frame.Tx (Circumstances.labels D)).1 = txVm := hcodeTx
  have hcodeQ : code e Q = frameVm mode := by
    rw [hgQ, href_Q, (frame_consts_ok hmode_le).1]
  -- Map each non-Tx large block to its exact RowF in poolF q
  have hrf_ex : ∀ T : Large D, T ≠ SubA2Frame.Tx (Circumstances.labels D) →
      ∃ rf ∈ poolF q, rf.vm = code e T.1 ∧ rf.q = (if T.1.card = 4 then 1 else 0) := by
    intro T hne
    have hcand := C00TwoOnlyBundle_H1PackedRows.candidate_in e.toEmbedding T (List.range 11) (fun j hj => by
      obtain ⟨v, hv, rfl⟩ := (enumerate_encodes e.toEmbedding T.1 j).mp hj
      apply List.mem_range.mpr
      have hlt := (e v).isLt
      by_contra hge
      have hvx : v = Circumstances.x D := e.injective (Fin.ext (by
        have : (e.toEmbedding v).val = (e v).val := rfl
        have : (e v).val = 11 := by omega
        exact this.trans hex.symm))
      exact hne (C00TwoOnlyBundle_H1PackedRows.x_only_tx D (hvx ▸ hv)))
    rcases List.mem_append.mp hcand with htri | hqu
    · obtain ⟨vs, hvs, heq⟩ := List.mem_map.mp htri
      have hv1 := congrArg (fun x : Block × Nat => x.1.vertices) heq
      have hq1 := congrArg Prod.snd heq
      change (block vs).vertices = (block (enumerate e.toEmbedding T.1)).vertices at hv1
      change 0 = (if T.1.card = 4 then 1 else 0) at hq1
      obtain ⟨r, hr, hrv, hrq⟩ := poolF_has_tri q hvs
      exact ⟨r, hr, hrv.trans (hv1.trans (code_of_encoded (enumerate_encodes e.toEmbedding T.1)).symm), hrq.trans hq1⟩
    · obtain ⟨vs, hvs, heq⟩ := List.mem_map.mp hqu
      have hv1 := congrArg (fun x : Block × Nat => x.1.vertices) heq
      have hq1 := congrArg Prod.snd heq
      change (block vs).vertices = (block (enumerate e.toEmbedding T.1)).vertices at hv1
      change 1 = (if T.1.card = 4 then 1 else 0) at hq1
      have hT4 : T.1.card = 4 := by by_contra h4; simp [h4] at hq1
      have hqpos : 0 < quadCount D := card_pos.mpr ⟨T.1, mem_filter.mpr ⟨T.2, hT4⟩⟩
      obtain ⟨r, hr, hrv, hrq⟩ := hquadPool (by omega) vs hvs
      exact ⟨r, hr, hrv.trans (hv1.trans (code_of_encoded (enumerate_encodes e.toEmbedding T.1)).symm), hrq.trans hq1⟩
  let rf (T : Large D) : RowF :=
    if h : T ≠ SubA2Frame.Tx (Circumstances.labels D) then (hrf_ex T h).choose else ⟨txVm, txEm, 0, 0, txStay⟩
  have hrf_mem : ∀ T : Large D, T ≠ SubA2Frame.Tx (Circumstances.labels D) → rf T ∈ poolF q :=
    fun T h => by simp only [rf, dif_pos h]; exact (hrf_ex T h).choose_spec.1
  have hrf_vm : ∀ T : Large D, (rf T).vm = code e T.1 := by
    intro T
    by_cases h : T ≠ SubA2Frame.Tx (Circumstances.labels D)
    · simp only [rf, dif_pos h]; exact (hrf_ex T h).choose_spec.2.1
    · push_neg at h; subst h; simp only [rf, dif_neg (not_not.mpr rfl)]; exact hcodeTx.symm
  have hrf_q : ∀ T : Large D, T ≠ SubA2Frame.Tx (Circumstances.labels D) →
      (rf T).q = (if T.1.card = 4 then 1 else 0) :=
    fun T h => by simp only [rf, dif_pos h]; exact (hrf_ex T h).choose_spec.2.2
  have hrf_em : ∀ T : Large D, (rf T).em = emOfVm (code e T.1) := by
    intro T
    by_cases h : T ≠ SubA2Frame.Tx (Circumstances.labels D)
    · have hok := poolF_ok q (rf T) (hrf_mem T h)
      rw [hok.2.1, hrf_vm T]
    · push_neg at h; subst h; simp only [rf, dif_neg (not_not.mpr rfl)]
      exact tx_consts_ok.2.1.trans (congrArg emOfVm hcodeTx.symm)
  have hrf_rise : ∀ T : Large D, T ≠ SubA2Frame.Tx (Circumstances.labels D) →
      (rf T).rise = riseOfVm (code e T.1) := fun T h => by
    have hok := poolF_ok q (rf T) (hrf_mem T h)
    rw [hok.2.2.1, hrf_vm T]
  have hrf_stay : ∀ T : Large D, T ≠ SubA2Frame.Tx (Circumstances.labels D) →
      (rf T).stay = stayOfVm (code e T.1) := fun T h => by
    have hok := poolF_ok q (rf T) (hrf_mem T h)
    rw [hok.2.2.2, hrf_vm T]
  -- Canonicality via smInv + no_inversion
  have hcan : ∀ (before after : List (Large D)) (T : Large D) (sm : Nat),
      p.rows = before ++ T :: after →
      T ≠ SubA2Frame.Tx (Circumstances.labels D) →
      smInv (txVm :: frameVm mode :: before.map (fun s => code e s.1)) sm →
      Nat.land sm (rf T).rise = 0 := by
    intro before after T sm hsplit hneTx hsm
    rw [hrf_rise T hneTx]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    change ((sm &&& riseOfVm (code e T.1)).testBit i) = false
    rw [Nat.testBit_and, riseOfVm_testBit]
    cases hsmi : sm.testBit i
    · simp
    · by_cases hi10 : i < 10
      · simp only [hi10, decide_true, Bool.true_and]
        cases hti : (code e T.1).testBit i <;> cases hti1 : (code e T.1).testBit (i + 1) <;> simp
        let u : V := e.symm ⟨i, by omega⟩
        let v : V := e.symm ⟨i + 1, by omega⟩
        have heu : (e u).val = i := by simp [u]
        have hev : (e v).val = i + 1 := by simp [v]
        have hsame := hsm i hi10 hsmi
        have hiff_of_bit : ∀ (S : B), (code e S).testBit i = (code e S).testBit (i + 1) → (u ∈ S ↔ v ∈ S) := by
          intro S hsb; constructor
          · intro huS; have hb := (bit_iff e S i).mpr ⟨u, huS, heu⟩; rw [hsb] at hb
            obtain ⟨w, hw, hwe⟩ := (bit_iff e S (i + 1)).mp hb
            exact (e.injective (Fin.ext (hwe.trans hev.symm))) ▸ hw
          · intro hvS; have hb := (bit_iff e S (i + 1)).mpr ⟨v, hvS, hev⟩; rw [← hsb] at hb
            obtain ⟨w, hw, hwe⟩ := (bit_iff e S i).mp hb
            exact (e.injective (Fin.ext (hwe.trans heu.symm))) ▸ hw
        have hvT : v ∈ T.1 := by
          obtain ⟨w, hw, hwe⟩ := (bit_iff e T.1 (i + 1)).mp hti1
          exact (e.injective (Fin.ext (hwe.trans hev.symm))) ▸ hw
        have huT : u ∈ T.1 := by
          apply no_inversion e (before.map Subtype.val) (after.map Subtype.val) (C00TwoOnlyBundle_TwoOnlyMinimum.guard D Q) T.1 (u := u) (v := v)
          · intro e' hge'; simpa [key, hsplit, List.map_append, List.map_cons] using hmin e' p hge' hp_valid
          · intro s hs_g
            simp only [C00TwoOnlyBundle_TwoOnlyMinimum.guard, List.mem_cons, List.not_mem_nil, or_false] at hs_g
            rcases hs_g with rfl | rfl | rfl
            · constructor
              · intro h; have : u = Circumstances.x D := mem_singleton.mp h; rw [this, hex] at heu; omega
              · intro h; have : v = Circumstances.x D := mem_singleton.mp h; rw [this, hex] at hev; omega
            · exact hiff_of_bit (Tx D) (by rw [hcodeTx]; exact hsame txVm List.mem_cons_self)
            · exact hiff_of_bit s (by rw [hcodeQ]; exact hsame (frameVm mode) (List.mem_cons_of_mem _ List.mem_cons_self))
          · intro s hs_b
            obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hs_b
            exact hiff_of_bit R.1 (hsame (code e R.1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨R, hR, rfl⟩))))
          · rw [heu, hev]; omega
          · exact hvT
        have hti_true : (code e T.1).testBit i = true := (bit_iff e T.1 i).mpr ⟨u, huT, heu⟩
        rw [hti_true] at hti; exact Bool.noConfusion hti
      · simp [hi10]
  have hsmInv_fold : ∀ (ls : List (Large D)), (∀ T ∈ ls, T ≠ SubA2Frame.Tx (Circumstances.labels D)) →
      smInv (txVm :: frameVm mode :: ls.map (fun s => code e s.1))
        ((ls.map rf).foldl (fun a r => Nat.land a r.stay) (initSm mode)) := by
    intro ls hne
    have go : ∀ (xs : List (Large D)) (accM : List Nat) (accSm : Nat),
        (∀ T ∈ xs, T ≠ SubA2Frame.Tx (Circumstances.labels D)) →
        smInv accM accSm →
        smInv (xs.map (fun s => code e s.1) ++ accM) ((xs.map rf).foldl (fun a r => Nat.land a r.stay) accSm) := by
      intro xs
      induction xs with
      | nil => intro accM accSm _ h; simpa using h
      | cons x xt ih =>
        intro accM accSm hne' hacc
        have hstep := smInv_step (vm := code e x.1) hacc
        rw [← hrf_stay x (hne' x List.mem_cons_self)] at hstep
        have hih := ih (code e x.1 :: accM) (Nat.land accSm (rf x).stay)
          (fun y hy => hne' y (List.mem_cons_of_mem _ hy)) hstep
        intro i hi hbit mv hmv
        apply hih i hi hbit mv
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hmv ⊢
        clear * - hmv; tauto
    have h0 := go ls [txVm, frameVm mode] (initSm mode) hne (smInv_init hmode_le)
    intro i hi hbit mv hmv
    apply h0 i hi hbit mv
    simp only [List.mem_cons, List.mem_append] at hmv ⊢
    clear * - hmv; tauto
  -- Extract order facts
  have ⟨hSlen, hDlen, hSingleC, ⟨hTne, hC0⟩, hDoubles, hAll⟩ := hp_valid
  obtain ⟨hSord, hDord⟩ := strict_orders hp_valid (fun p' hp' => hmin e p' rfl hp')
  have hNrows := rows_nodup hp_valid
  have hQtotal : (p.rows.map fun a => (if a.1.card = 4 then 1 else 0 : Nat)).sum = q :=
    quad_sum_eq D hNrows hAll q hq
  -- Helper: non-Tx for singletons, partner, doubles
  have hs_neTx : ∀ s ∈ p.single, s ≠ SubA2Frame.Tx (Circumstances.labels D) := by
    intro s hs_m he; subst he
    have hs1 := hSingleC _ hs_m
    have hsz2 : csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 2 := by
      change (cblk _ _).card = 2; rw [hC0, card_pair hTne]
    rw [SubA2Frame.hTxc (Circumstances.labels D)] at hs1; omega
  have hd_neTx : ∀ ab ∈ p.double, ab.1 ≠ SubA2Frame.Tx (Circumstances.labels D) ∧
      ab.2 ≠ SubA2Frame.Tx (Circumstances.labels D) := by
    intro ab hab
    obtain ⟨_, hni3, hblk, _⟩ := hDoubles ab hab
    have hbc : Circumstances.c D ab.2 = Circumstances.c D ab.1 :=
      (mem_filter.mp (show ab.2 ∈ cblk (Circumstances.c D) (Circumstances.c D ab.1) by rw [hblk]; simp)).2
    exact ⟨fun h => hni3 (h ▸ SubA2Frame.hTxc (Circumstances.labels D)),
           fun h => hni3 (hbc.symm.trans (h ▸ SubA2Frame.hTxc (Circumstances.labels D)))⟩
  -- Peel s0, s1, srest from p.single (length 14 - m >= 2)
  rcases hs_eq : p.single with _ | ⟨s0, _ | ⟨s1, srest⟩⟩
  · rw [hs_eq] at hSlen; simp at hSlen; omega
  · rw [hs_eq] at hSlen; simp at hSlen; omega
  have hsrest_len : srest.length = 12 - m := by rw [hs_eq] at hSlen; simp at hSlen; omega
  have hds_len : p.double.length = m - 8 := by omega
  let r0 := rf s0; let r1 := rf s1; let srestF := srest.map rf
  let partnerF := rf p.partner; let dsF := p.double.map fun ab => (rf ab.1, rf ab.2)
  let nonTxRows : List (Large D) := p.single ++ [p.partner] ++ p.double.flatMap fun ab => [ab.1, ab.2]
  have hnonTx_ne : ∀ T ∈ nonTxRows, T ≠ SubA2Frame.Tx (Circumstances.labels D) := by
    intro T hT
    simp only [nonTxRows, List.mem_append, List.mem_singleton, List.mem_flatMap] at hT
    rcases hT with (h | rfl) | ⟨ab, hab, hmem⟩
    · exact hs_neTx T h
    · exact hTne.symm
    · rcases List.mem_cons.mp hmem with rfl | h2
      · exact (hd_neTx ab hab).1
      · rw [List.mem_singleton.mp h2]; exact (hd_neTx ab hab).2
  have hnonTx_map : nonTxRows.map rf = r0 :: r1 :: srestF ++ [partnerF] ++ dsF.flatMap (fun ab => [ab.1, ab.2]) := by
    simp only [nonTxRows, hs_eq, r0, r1, srestF, partnerF, dsF, List.map_append, List.map_cons,
      List.map_nil, List.cons_append, List.map_flatMap, List.flatMap_map]
  have hnonTx_nodup : nonTxRows.Nodup := by
    have hsub : List.Sublist nonTxRows p.rows := by
      unfold Order.rows
      simp only [nonTxRows, List.append_assoc]
      exact (List.Sublist.refl _).append (.cons _ (List.Sublist.refl _))
    exact hsub.nodup hNrows
  have hdisj_init : ∀ r ∈ r0 :: r1 :: srestF ++ [partnerF] ++ dsF.flatMap (fun ab => [ab.1, ab.2]),
      Nat.land (initEm mode) r.em = 0 := by
    rw [← hnonTx_map]; intro r hr
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hr
    have hTL : T.1 ∈ Circumstances.L D := QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
    have hTxL : Tx D ∈ Circumstances.L D :=
      QuadCore.subset (Circumstances.core D) (mem_filter.mp (SubA2Frame.Tx (Circumstances.labels D)).2).1
    have hTne' : T.1 ≠ Tx D := fun he => hnonTx_ne T hT (Subtype.ext he)
    have h1 : Nat.land txEm (rf T).em = 0 := by
      rw [tx_consts_ok.2.1, ← hcodeTx, hrf_em T]
      exact em_disj_of_linear e hTxL hTL hTne'.symm
    have h2 : Nat.land (frameEm mode) (rf T).em = 0 := by
      rw [(frame_consts_ok hmode_le).2.1, ← hcodeQ, hrf_em T]
      rcases hQmem with rfl | ⟨hQL, _⟩
      · have h0 : code e ∅ = 0 := by
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
          cases hb : (code e ∅).testBit k
          · rfl
          · obtain ⟨_, hv, _⟩ := (bit_iff e ∅ k).mp hb; simp at hv
        rw [h0]; have hem0 : emOfVm 0 = 0 := by decide
        rw [hem0]; exact Nat.zero_and _
      · exact em_disj_of_linear e hQL hTL (hQne T).symm
    exact land_lor_zero_of h1 h2
  have hdisj_pair : (r0 :: r1 :: srestF ++ [partnerF] ++ dsF.flatMap (fun ab => [ab.1, ab.2])).Pairwise
      fun a b => Nat.land a.em b.em = 0 := by
    rw [← hnonTx_map, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp hnonTx_nodup).imp_of_mem fun {A B} _ _ hne => ?_
    rw [hrf_em A, hrf_em B]
    exact em_disj_of_linear e
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp A.2).1)
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp B.2).1)
      (fun he => hne (Subtype.ext he))
  have hq_tot : r0.q + r1.q + (srestF.map RowF.q).sum + partnerF.q + pairsQ dsF = q := by
    have htx0 : (if (SubA2Frame.Tx (Circumstances.labels D)).1.card = 4 then 1 else 0) = 0 := by
      have : (Tx D).card = 3 := C00TwoOnlyBundle_TwoOnlyFrame.tx3 D
      change (if (Tx D).card = 4 then 1 else 0) = 0; rw [this]; decide
    have hpairsQ : ∀ l : List (Large D × Large D),
        (∀ ab ∈ l, ab.1 ≠ SubA2Frame.Tx (Circumstances.labels D) ∧ ab.2 ≠ SubA2Frame.Tx (Circumstances.labels D)) →
        pairsQ (l.map fun ab => (rf ab.1, rf ab.2)) =
        ((l.flatMap fun ab => [ab.1, ab.2]).map fun a => (if a.1.card = 4 then 1 else 0 : Nat)).sum := by
      intro l hl; induction l with
      | nil => rfl
      | cons ab t ih =>
        have h1 := hl ab List.mem_cons_self
        simp only [List.map_cons, pairsQ, hrf_q ab.1 h1.1, hrf_q ab.2 h1.2,
          List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons]
        rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]; omega
    have hsrestQ : (srestF.map RowF.q).sum =
        (srest.map fun a => (if a.1.card = 4 then 1 else 0 : Nat)).sum := by
      simp only [srestF, List.map_map]
      congr 1; apply List.map_congr_left; intro s hs
      exact hrf_q s (hs_neTx s (by rw [hs_eq]; simp [hs]))
    rw [hpairsQ p.double hd_neTx, hsrestQ,
        hrf_q s0 (hs_neTx s0 (by rw [hs_eq]; simp)),
        hrf_q s1 (hs_neTx s1 (by rw [hs_eq]; simp)),
        hrf_q p.partner hTne.symm]
    rw [← hQtotal]; unfold Order.rows; rw [hs_eq]
    simp only [List.cons_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, htx0]
    omega
  have hcan_r0 : Nat.land (initSm mode) r0.rise = 0 :=
    hcan [] (s1 :: srest ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ p.double.flatMap fun ab => [ab.1, ab.2])
      s0 (initSm mode) (by unfold Order.rows; rw [hs_eq]; simp [List.append_assoc])
      (hs_neTx s0 (by rw [hs_eq]; simp)) (by simpa using smInv_init hmode_le)
  have hcan_r1 : Nat.land (Nat.land (initSm mode) r0.stay) r1.rise = 0 :=
    hcan [s0] (srest ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ p.double.flatMap fun ab => [ab.1, ab.2])
      s1 (Nat.land (initSm mode) r0.stay) (by unfold Order.rows; rw [hs_eq]; simp [List.append_assoc])
      (hs_neTx s1 (by rw [hs_eq]; simp))
      (by simpa [r0] using hsmInv_fold [s0] (fun x hx => hs_neTx x (by rw [hs_eq]; simp [List.mem_singleton.mp hx])))
  have hr01_lt : r0.vm < r1.vm := by
    rw [hrf_vm, hrf_vm]; rw [hs_eq] at hSord
    exact (List.pairwise_cons.mp hSord).1 s1 List.mem_cons_self
  have hr01_hit : Nat.land r1.vm r0.vm ≠ 0 := by
    rw [hrf_vm, hrf_vm]
    have hne01 : s1 ≠ s0 := fun h => by have hlt := hr01_lt; rw [hrf_vm, hrf_vm, h] at hlt; omega
    exact land_ne_zero_of_nonempty e (singleton_hits D (hSingleC s1 (by rw [hs_eq]; simp)) (hSingleC s0 (by rw [hs_eq]; simp)) hne01)
  have hstep_s : ∀ i (hi : i < srestF.length),
      let pre := srestF.take i
      let emI := pre.foldl (fun a r => Nat.lor a r.em) (Nat.lor (Nat.lor (initEm mode) r0.em) r1.em)
      let smI := pre.foldl (fun a r => Nat.land a r.stay) (Nat.land (Nat.land (initSm mode) r0.stay) r1.stay)
      let srowsI := pre.reverse.map RowF.vm ++ [r1.vm, r0.vm]
      let prevI := match pre.getLast? with | none => r1.vm | some r => r.vm
      prevI < srestF[i].vm ∧ Nat.land emI srestF[i].em = 0 ∧
      Nat.land smI srestF[i].rise = 0 ∧ allHits srestF[i].vm srowsI = true := by
    intro i hi
    have hi' : i < srest.length := by simpa [srestF] using hi
    let s := srest[i]'hi'
    have hsf_eq : srestF[i] = rf s := by simp [srestF, s]
    have hpre_eq : srestF.take i = (srest.take i).map rf := by simp [srestF, List.map_take]
    have hsplit_srest : srest = srest.take i ++ s :: srest.drop (i + 1) := by
      have h := List.take_append_drop i srest
      rw [List.drop_eq_getElem_cons hi'] at h
      exact h.symm
    have hsplit_p : p.rows = (s0 :: s1 :: srest.take i) ++ s ::
        (srest.drop (i + 1) ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ p.double.flatMap fun ab => [ab.1, ab.2]) := by
      conv_lhs => unfold Order.rows; rw [hs_eq, hsplit_srest]
      simp [List.cons_append, List.append_assoc]
    have hs_mem : s ∈ p.single := by rw [hs_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsf_eq, hpre_eq, hrf_vm]
      rw [hs_eq, hsplit_srest] at hSord
      cases i with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.getLast?_nil, hrf_vm]
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hSord).2).1 s (by simp)
      | succ k =>
        have hk : k < srest.length := by omega
        have hgl : ((srest.take (k + 1)).map rf).getLast? = some (rf (srest[k]'hk)) := by
          have htk : srest.take (k + 1) = srest.take k ++ [srest[k]'hk] := List.take_succ_eq_append_getElem hk
          rw [htk, List.map_append, List.map_singleton, List.getLast?_concat]
        rw [hgl]; dsimp only; rw [hrf_vm, hrf_vm]
        have hmem_k : srest[k]'hk ∈ srest.take (k + 1) := by
          rw [List.take_succ_eq_append_getElem hk]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have hpw_tk := (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSord).2).2).2.2
        exact hpw_tk (srest[k]'hk) hmem_k s List.mem_cons_self
    · rw [hsf_eq, hpre_eq]
      have hdisj_fold' : ∀ (l : List RowF) (a b : Nat),
          Nat.land a b = 0 → (∀ x ∈ l, Nat.land x.em b = 0) →
          Nat.land (l.foldl (fun acc r => Nat.lor acc r.em) a) b = 0 := by
        intro l; induction l with
        | nil => intro a b h _; exact h
        | cons x xs ihl =>
          intro a b ha hxs; rw [List.foldl_cons]; apply ihl _ _ (land_lor_zero_of ha (hxs x List.mem_cons_self))
          intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
      change Nat.land (((s0 :: s1 :: srest.take i).map rf).foldl (fun a r => Nat.lor a r.em) (initEm mode)) (rf s).em = 0
      apply hdisj_fold' _ _ _ (hdisj_init (rf s) (by rw [← hnonTx_map]; exact List.mem_map.mpr ⟨s, by simp [nonTxRows, hs_mem], rfl⟩))
      intro x hx
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
      have hTL : T.1 ∈ Circumstances.L D := QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1
      have hsL : s.1 ∈ Circumstances.L D := QuadCore.subset (Circumstances.core D) (mem_filter.mp s.2).1
      have hneTs : T ≠ s := by
        intro he; subst he
        have hn' := hsplit_p ▸ hNrows
        rw [List.nodup_append] at hn'
        exact hn'.2.2 s hT s List.mem_cons_self rfl
      rw [hrf_em T, hrf_em s]
      exact em_disj_of_linear e hTL hsL (fun he => hneTs (Subtype.ext he))
    · rw [hsf_eq, hpre_eq]
      change Nat.land (((s0 :: s1 :: srest.take i).map rf).foldl (fun a r => Nat.land a r.stay) (initSm mode)) (rf s).rise = 0
      apply hcan (s0 :: s1 :: srest.take i) _ s _ hsplit_p (hs_neTx s hs_mem)
      exact hsmInv_fold (s0 :: s1 :: srest.take i) (fun T hT => hs_neTx T (by
        rw [hs_eq, hsplit_srest]; simp only [List.mem_cons] at hT ⊢
        rcases hT with rfl | rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_append_left _ h'))))
    · rw [hsf_eq, hpre_eq, allHits_iff]
      intro v hv
      have hsr : ((srest.take i).map rf).reverse.map RowF.vm ++ [r1.vm, r0.vm] =
          (s0 :: s1 :: srest.take i).reverse.map (fun T => code e T.1) := by
        simp [r0, r1, List.reverse_cons, List.map_append, List.map_reverse, List.map_map, Function.comp_def, hrf_vm, List.append_assoc]
      rw [hsr] at hv
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hv
      have hT' : T ∈ s0 :: s1 :: srest.take i := List.mem_reverse.mp hT
      have hTs : T ∈ p.single := by
        rw [hs_eq, hsplit_srest]; simp only [List.mem_cons] at hT' ⊢
        rcases hT' with rfl | rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_append_left _ h'))
      have hne : s ≠ T := by
        intro he; subst he
        have hn' := hsplit_p ▸ hNrows
        rw [List.nodup_append] at hn'
        exact hn'.2.2 s hT' s List.mem_cons_self rfl
      rw [hrf_vm]
      exact land_ne_zero_of_nonempty e (singleton_hits D (hSingleC s hs_mem) (hSingleC T hTs) hne)
  have hds_valid : pairsValid
      (Nat.lor ((r0 :: r1 :: srestF).foldl (fun a r => Nat.lor a r.em) (initEm mode)) partnerF.em)
      (Nat.land ((r0 :: r1 :: srestF).foldl (fun a r => Nat.land a r.stay) (initSm mode)) partnerF.stay) dsF := by
    have hgo : ∀ (done todo : List (Large D × Large D)) (em sm : Nat),
        p.double = done ++ todo →
        (∀ ab ∈ todo, Nat.land em (Nat.lor (rf ab.1).em (rf ab.2).em) = 0) →
        smInv (txVm :: frameVm mode :: (p.single ++ [p.partner] ++ done.flatMap fun xy => [xy.1, xy.2]).map fun s => code e s.1) sm →
        pairsValid em sm (todo.map fun ab => (rf ab.1, rf ab.2)) := by
      intro done todo
      induction todo generalizing done with
      | nil => intro _ _ _ _ _; trivial
      | cons ab rest ih =>
        intro em sm hde hdisj hsm
        have hsplitA : p.rows = (p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ done.flatMap fun xy => [xy.1, xy.2]) ++
            ab.1 :: (ab.2 :: rest.flatMap fun xy => [xy.1, xy.2]) := by
          unfold Order.rows; rw [hde]; simp [List.flatMap_append, List.append_assoc]
        have hsplitB : p.rows = (p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ done.flatMap (fun xy => [xy.1, xy.2]) ++ [ab.1]) ++
            ab.2 :: rest.flatMap fun xy => [xy.1, xy.2] := by
          rw [hsplitA]; simp [List.append_assoc]
        have hab_mem : ab ∈ p.double := by rw [hde]; simp
        have hsmA : smInv (txVm :: frameVm mode :: (p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ done.flatMap fun xy => [xy.1, xy.2]).map fun s => code e s.1) sm := by
          intro i hi hbit mv hmv
          apply hsm i hi hbit mv
          simp only [List.map_append, List.map_cons, List.mem_cons, List.mem_append, hcodeTx'] at hmv ⊢
          clear * - hmv; tauto
        have hcanA := hcan _ _ ab.1 sm hsplitA (hd_neTx ab hab_mem).1 hsmA
        have hsmB0 := smInv_step (vm := code e ab.1.1) hsmA
        rw [← hrf_stay ab.1 (hd_neTx ab hab_mem).1] at hsmB0
        have hsmB : smInv (txVm :: frameVm mode :: (p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++ done.flatMap (fun xy => [xy.1, xy.2]) ++ [ab.1]).map fun s => code e s.1)
            (Nat.land sm (rf ab.1).stay) := by
          intro i hi hbit mv hmv
          apply hsmB0 i hi hbit mv
          simp only [List.map_append, List.map_cons, List.mem_cons, List.mem_append] at hmv ⊢
          clear * - hmv; tauto
        have hcanB := hcan _ _ ab.2 (Nat.land sm (rf ab.1).stay) hsplitB (hd_neTx ab hab_mem).2 hsmB
        have hsmNext0 := smInv_step (vm := code e ab.2.1) (smInv_step (vm := code e ab.1.1) hsm)
        rw [← hrf_stay ab.1 (hd_neTx ab hab_mem).1, ← hrf_stay ab.2 (hd_neTx ab hab_mem).2] at hsmNext0
        refine ⟨hdisj ab List.mem_cons_self, hcanA, hcanB, ih (done ++ [ab]) _ _ (by rw [hde, List.append_assoc]; rfl) ?_ ?_⟩
        · intro xy hxy
          have h1 := hdisj xy (List.mem_cons_of_mem _ hxy)
          have hpwD : (p.double.flatMap fun z => [z.1, z.2]).Nodup := (List.sublist_append_right _ _).nodup hNrows
          rw [hde, List.flatMap_append, List.flatMap_cons, List.cons_append, List.singleton_append] at hpwD
          have hne_pair : ∀ u ∈ [ab.1, ab.2], ∀ v ∈ [xy.1, xy.2], Nat.land (rf u).em (rf v).em = 0 := by
            intro u hu v hv
            have hne_uv : u ≠ v := by
              intro he; subst he
              have hn2 := (List.nodup_append.mp hpwD).2.1
              simp only [List.nodup_cons] at hn2
              have hv_in : u ∈ rest.flatMap fun z => [z.1, z.2] := List.mem_flatMap.mpr ⟨xy, hxy, hv⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hn2.1 (List.mem_cons_of_mem _ hv_in)
              · rw [List.mem_singleton.mp hu'] at hv_in; exact hn2.2.1 hv_in
            rw [hrf_em u, hrf_em v]
            exact em_disj_of_linear e
              (QuadCore.subset (Circumstances.core D) (mem_filter.mp u.2).1)
              (QuadCore.subset (Circumstances.core D) (mem_filter.mp v.2).1)
              (fun he => hne_uv (Subtype.ext he))
          have ha1 := hne_pair ab.1 (by simp) xy.1 (by simp)
          have ha2 := hne_pair ab.1 (by simp) xy.2 (by simp)
          have hb1 := hne_pair ab.2 (by simp) xy.1 (by simp)
          have hb2 := hne_pair ab.2 (by simp) xy.2 (by simp)
          exact land_lor_zero_of h1 (land_lor_zero_of (land_lor_zero_right ha1 ha2) (land_lor_zero_right hb1 hb2))
        · intro i hi hbit mv hmv
          apply hsmNext0 i hi hbit mv
          simp only [List.flatMap_append, List.flatMap_cons, List.cons_append, List.nil_append,
            List.map_append, List.map_cons, List.mem_cons, List.mem_append] at hmv ⊢
          clear * - hmv; tauto
    apply hgo [] p.double _ _ rfl
    · intro ab hab
      have h1 : ∀ u ∈ [ab.1, ab.2],
          Nat.land (Nat.lor ((r0 :: r1 :: srestF).foldl (fun a r => Nat.lor a r.em) (initEm mode)) partnerF.em) (rf u).em = 0 := by
        intro u hu
        have hdisj_fold' : ∀ (l : List RowF) (a b : Nat),
            Nat.land a b = 0 → (∀ x ∈ l, Nat.land x.em b = 0) →
            Nat.land (l.foldl (fun acc r => Nat.lor acc r.em) a) b = 0 := by
          intro l; induction l with
          | nil => intro a b h _; exact h
          | cons x xs ihl =>
            intro a b ha hxs; rw [List.foldl_cons]; apply ihl _ _ (land_lor_zero_of ha (hxs x List.mem_cons_self))
            intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
        have hmem_u : rf u ∈ dsF.flatMap fun xy => [xy.1, xy.2] := by
          refine List.mem_flatMap.mpr ⟨(rf ab.1, rf ab.2), List.mem_map.mpr ⟨ab, hab, rfl⟩, ?_⟩
          rcases List.mem_cons.mp hu with rfl | h2
          · simp
          · rw [List.mem_singleton.mp h2]; simp
        have hpw_sd := (List.pairwise_append.mp hdisj_pair).2.2
        have hpart := hpw_sd partnerF (List.mem_append_right _ List.mem_cons_self) (rf u) hmem_u
        have hsing := hdisj_fold' (r0 :: r1 :: srestF) (initEm mode) (rf u).em
          (hdisj_init (rf u) (List.mem_append_right _ hmem_u))
          (fun x hx => hpw_sd x (List.mem_append_left _ hx) (rf u) hmem_u)
        exact land_lor_zero_of hsing hpart
      exact land_lor_zero_right (h1 ab.1 (by simp)) (h1 ab.2 (by simp))
    · have hsmP := hsmInv_fold (p.single ++ [p.partner]) (fun T hT => by
        rcases List.mem_append.mp hT with h | h
        · exact hs_neTx T h
        · rw [List.mem_singleton.mp h]; exact hTne.symm)
      simpa [hs_eq, r0, r1, srestF, partnerF, List.map_append, List.foldl_append] using hsmP
  -- Invoke windowFast_sound!
  have hsrows_eq : (r0 :: r1 :: srestF).reverse.map RowF.vm = p.single.reverse.map (fun s => code e s.1) := by
    simp [hs_eq, r0, r1, srestF, List.reverse_cons, List.map_append, List.map_reverse, List.map_map, Function.comp_def, hrf_vm]
  have hres := windowFast_sound hm10 hm12 hwin r0 r1 srestF partnerF dsF
    (by simp [srestF, hsrest_len]) (by simp [dsF, hds_len])
    (fun r hr => by
      have : r ∈ p.single.map rf := by simpa [hs_eq, r0, r1, srestF] using hr
      obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp this
      exact hrf_mem s (hs_neTx s hs_m))
    (hrf_mem p.partner hTne.symm)
    (fun ab hab => by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hab
      exact ⟨hrf_mem xy.1 (hd_neTx xy hxy).1, hrf_mem xy.2 (hd_neTx xy hxy).2⟩)
    hq_tot hdisj_init hdisj_pair hcan_r0 hcan_r1 hr01_lt hr01_hit hstep_s
    (by
      rw [hrf_vm, ← hcodeTx]
      exact land_eq_zero_of_disjoint e (proper_disjoint D (by rw [hC0]; simp)
        (mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc (Circumstances.labels D)⟩) hTne.symm))
    (by
      have hsp := hsmInv_fold p.single hs_neTx
      have hsplitP : p.rows = (p.single ++ [SubA2Frame.Tx (Circumstances.labels D)]) ++
          p.partner :: p.double.flatMap fun xy => [xy.1, xy.2] := by unfold Order.rows; simp [List.append_assoc]
      have hsp' : smInv (txVm :: frameVm mode :: (p.single ++ [SubA2Frame.Tx (Circumstances.labels D)]).map fun s => code e s.1)
          ((p.single.map rf).foldl (fun a r => Nat.land a r.stay) (initSm mode)) := by
        intro i hi hbit mv hmv; apply hsp i hi hbit mv
        simp only [List.map_append, List.map_cons, List.mem_cons, List.mem_append, hcodeTx'] at hmv ⊢; clear * - hmv; tauto
      simpa [hs_eq, r0, r1, srestF] using hcan _ _ p.partner _ hsplitP hTne.symm hsp')
    (by
      rw [hsrows_eq]
      obtain ⟨t, ht, hcov⟩ := C00TwoOnlyBundle_TwoOnlyAnchors.anchor D
        (SubA2Frame.i3 (Circumstances.labels D))
        (SubA2Frame.Tx (Circumstances.labels D)) p.partner hTne hC0
      rcases (show t = SubA2Frame.Tx (Circumstances.labels D) ∨ t = p.partner by simpa using ht) with rfl | rfl
      · left; rw [allHits_iff]; intro v hv
        obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp hv
        rw [← hcodeTx]
        exact land_ne_zero_of_nonempty e (hcov s (hSingleC s (List.mem_reverse.mp hs_m)))
      · right; rw [allHits_iff]; intro v hv
        obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp hv
        rw [hrf_vm]
        exact land_ne_zero_of_nonempty e (hcov s (hSingleC s (List.mem_reverse.mp hs_m))))
    (by rw [List.pairwise_map]; exact hDord.imp fun h => by simpa [hrf_vm] using h)
    (fun ab hab => by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hab
      rw [hsrows_eq, allHits_iff]; intro v hv
      obtain ⟨s, hs_m, rfl⟩ := List.mem_map.mp hv
      rw [hrf_vm]
      exact land_ne_zero_of_nonempty e ((hDoubles xy hxy).2.2.2 s (List.mem_reverse.mp hs_m)))
    (fun ab hab => by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hab
      obtain ⟨hne, _, hblk, _⟩ := hDoubles xy hxy
      rw [hrf_vm, hrf_vm]
      exact land_eq_zero_of_disjoint e (proper_disjoint D (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
        (by rw [hblk]; simp) hne))
    (fun ab hab => by
      obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp hab
      rw [hsrows_eq]
      by_cases hbh : allHits (rf xy.2).vm (p.single.reverse.map fun s => code e s.1) = true
      · right; rw [hrf_vm, hrf_vm]
        have hball : ∀ s ∈ p.single, (xy.2.1 ∩ s.1).Nonempty := by
          intro s hs_m
          have hne := (allHits_iff _ _).mp hbh (code e s.1) (List.mem_map.mpr ⟨s, List.mem_reverse.mpr hs_m, rfl⟩)
          by_contra hemp
          have hz := land_eq_zero_of_disjoint e (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp))
          rw [hrf_vm] at hne; exact hne hz
        exact minimum_orientation hp_valid (fun p' hp' => hmin e p' rfl hp') hxy hball
      · left; exact Bool.eq_false_iff.mpr hbh)
    hds_valid
  -- Dispatch the 3 outcomes
  have handle_paint : ∀ k ≤ p.double.length,
      Paintable (6 - (p.double.length - k))
        (((dsF.take k).reverse.flatMap fun ab => [ab.1.vm, ab.2.vm]) ++
          partnerF.vm :: txVm :: (r0 :: r1 :: srestF).reverse.map RowF.vm) → False := by
    intro k hk hpk
    let actual := p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner] ++
      (p.double.take k).flatMap fun ab => [ab.1, ab.2]
    let tail := (p.double.drop k).map fun ab => [ab.1, ab.2]
    apply paintFast_impossible D e actual tail (6 - (p.double.length - k)) (by simp [tail]; omega)
    · intro a
      have hfm (l : List (Large D × Large D)) : (l.map fun ab => [ab.1, ab.2]).flatten = l.flatMap fun ab => [ab.1, ab.2] := by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]
      have hcat : actual ++ tail.flatten = p.rows := by
        simp only [actual, tail, hfm, List.append_assoc, ← List.flatMap_append, List.take_append_drop]
        unfold Order.rows; simp [List.append_assoc]
      rw [hcat]; exact hAll a
    · intro g hg
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hne, _, hblk, _⟩ := hDoubles ab (List.mem_of_mem_drop hab)
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact proper_disjoint D (mem_filter.mpr ⟨mem_attach _ _, rfl⟩) (by rw [hblk]; simp) hne, by simp⟩
    · have hperm_d : (((dsF.take k).reverse.flatMap fun ab => [ab.1.vm, ab.2.vm])).Perm
          (((p.double.take k).flatMap fun ab => [ab.1, ab.2]).map fun a => code e a.1) := by
        have htk : dsF.take k = (p.double.take k).map fun ab => (rf ab.1, rf ab.2) := by simp [dsF, List.map_take]
        rw [htk]
        have hgo : ∀ l : List (Large D × Large D),
            (((l.map fun ab => (rf ab.1, rf ab.2)).reverse.flatMap fun ab => [ab.1.vm, ab.2.vm])).Perm
            ((l.flatMap fun ab => [ab.1, ab.2]).map fun a => code e a.1) := by
          intro l; induction l with
          | nil => simp
          | cons ab t ih =>
            simp only [List.map_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
              List.cons_append, List.nil_append, hrf_vm]
            exact List.perm_append_comm.trans (ih.append_left [code e ab.1.1, code e ab.2.1])
        exact hgo (p.double.take k)
      have hperm_s : (partnerF.vm :: txVm :: (r0 :: r1 :: srestF).reverse.map RowF.vm).Perm
          ((p.single ++ [SubA2Frame.Tx (Circumstances.labels D), p.partner]).map fun a => code e a.1) := by
        rw [hsrows_eq, hrf_vm, ← hcodeTx]
        have hrev : (p.single.reverse.map fun s => code e s.1).Perm (p.single.map fun s => code e s.1) :=
          (List.reverse_perm _).map _
        have h1 : (code e p.partner.1 :: code e (Tx D) :: p.single.reverse.map fun s => code e s.1).Perm
            ([code e (Tx D), code e p.partner.1] ++ p.single.map fun s => code e s.1) :=
          (List.Perm.swap _ _ _).trans (hrev.cons _ |>.cons _)
        exact h1.trans (by
          rw [List.map_append, List.map_cons, List.map_singleton]
          exact List.perm_append_comm)
      simpa only [actual, List.map_append] using (hperm_d.append hperm_s).trans List.perm_append_comm
    · exact hpk
  rcases hres with hp0 | ⟨k, hk, hpk⟩ | hend
  · exact handle_paint 0 (Nat.zero_le _) (by simpa [hds_len] using hp0)
  · exact handle_paint k (by simpa [dsF] using hk) (by simpa [dsF] using hpk)
  · -- Outcome 3: endFast_witness + graph66_contains_actual + contradiction_below!
    let emAfterP := Nat.lor ((r0 :: r1 :: srestF).foldl (fun a r => Nat.lor a r.em) (initEm mode)) partnerF.em
    let emFin := pairsEm emAfterP dsF
    let cmFin := pairsCm (Nat.lor txVm partnerF.vm :: (r0 :: r1 :: srestF).reverse.map RowF.vm) dsF
    have hcm_eq : cmFin = (p.double.reverse.map fun ab => Nat.lor (code e ab.1.1) (code e ab.2.1)) ++
        [Nat.lor txVm (code e p.partner.1)] ++ (p.single.reverse.map fun s => code e s.1) := by
      have hgo : ∀ (l : List (Large D × Large D)) (acc : List Nat),
          pairsCm acc (l.map fun ab => (rf ab.1, rf ab.2)) =
          (l.reverse.map fun ab => Nat.lor (code e ab.1.1) (code e ab.2.1)) ++ acc := by
        intro l; induction l with
        | nil => intro acc; simp [pairsCm]
        | cons ab t ih =>
          intro acc
          simp only [List.map_cons, pairsCm, hrf_vm, List.reverse_cons, List.map_append, List.append_assoc]
          exact ih _
      have h1 := hgo p.double (Nat.lor txVm (code e p.partner.1) :: p.single.reverse.map fun s => code e s.1)
      simpa only [cmFin, dsF, partnerF, hsrows_eq, hrf_vm, List.append_assoc, List.cons_append, List.nil_append] using h1
    have hcm_len : cmFin.length = 7 := by rw [hcm_eq]; simp; omega
    obtain ⟨w, hpot⟩ := endFast_witness hcm_len hend
    have hsubG : ∀ P ∈ Pairs (Circumstances.M D), P.map e.toEmbedding ∈ graphOf (graph66 emFin) := by
      intro P hP
      have hP2 : P.card = 2 := (mem_filter.mp hP).2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP2
      have hne_ab : (e a).val ≠ (e b).val := fun he => hab (e.injective (Fin.ext he))
      let u := min (e a).val (e b).val; let v := max (e a).val (e b).val
      have huv : u < v := by omega
      have hv12 : v < 12 := by have := (e a).isLt; have := (e b).isLt; omega
      have hPL : {a, b} ∈ Circumstances.L D := QuadCore.subset (Circumstances.core D) (mem_filter.mp hP).1
      have hblock_bit : ∀ (B0 : B), B0 ∈ Circumstances.L D → B0 ≠ {a, b} →
          (emOfVm (code e B0)).testBit (edgeIdx66 u v) = false := by
        intro B0 hB0L hneB
        rw [emOfVm_testBit _ huv hv12]
        cases huB : (code e B0).testBit u <;> cases hvB : (code e B0).testBit v <;> simp
        obtain ⟨xa, hxa, hxea⟩ := (bit_iff e B0 u).mp huB
        obtain ⟨xb, hxb, hxeb⟩ := (bit_iff e B0 v).mp hvB
        have hsub2 : {a, b} ⊆ B0 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases lt_or_gt_of_ne hne_ab with hlt | hgt
          · have hu_eq : u = (e a).val := Nat.min_eq_left hlt.le
            have hv_eq : v = (e b).val := Nat.max_eq_right hlt.le
            rcases hz with rfl | rfl
            · exact (e.injective (Fin.ext (hxea.trans hu_eq))) ▸ hxa
            · exact (e.injective (Fin.ext (hxeb.trans hv_eq))) ▸ hxb
          · have hu_eq : u = (e b).val := Nat.min_eq_right hgt.le
            have hv_eq : v = (e a).val := Nat.max_eq_left hgt.le
            rcases hz with rfl | rfl
            · exact (e.injective (Fin.ext (hxeb.trans hv_eq))) ▸ hxb
            · exact (e.injective (Fin.ext (hxea.trans hu_eq))) ▸ hxa
        have hcard := card_le_card (show {a, b} ⊆ B0 ∩ {a, b} from subset_inter hsub2 (Subset.refl _))
        rw [card_pair hab] at hcard
        have hlin := QuadFrame.linear (Circumstances.frame D) B0 hB0L {a, b} hPL hneB
        omega
      have hne_large : ∀ T : Large D, T.1 ≠ {a, b} := fun T he => by
        have h3 := (mem_filter.mp T.2).2; rw [he, card_pair hab] at h3; omega
      have hemFin_false : emFin.testBit (edgeIdx66 u v) = false := by
        have hor_f : ∀ x y : Nat, x.testBit (edgeIdx66 u v) = false → y.testBit (edgeIdx66 u v) = false →
            (Nat.lor x y).testBit (edgeIdx66 u v) = false := fun x y hx hy => by
          change (x ||| y).testBit _ = false; rw [Nat.testBit_or, hx, hy]; rfl
        have htx_f : txEm.testBit (edgeIdx66 u v) = false := by
          rw [tx_consts_ok.2.1, ← hcodeTx]
          exact hblock_bit (Tx D) (QuadCore.subset (Circumstances.core D) (mem_filter.mp (SubA2Frame.Tx (Circumstances.labels D)).2).1)
            (hne_large (SubA2Frame.Tx (Circumstances.labels D)))
        have hfr_f : (frameEm mode).testBit (edgeIdx66 u v) = false := by
          rw [(frame_consts_ok hmode_le).2.1, ← hcodeQ]
          rcases hQmem with rfl | ⟨hQL, hQ4⟩
          · have h0 : code e ∅ = 0 := by
              apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
              cases hb : (code e ∅).testBit k
              · rfl
              · obtain ⟨_, hv, _⟩ := (bit_iff e ∅ k).mp hb; simp at hv
            rw [h0]; have hem0 : emOfVm 0 = 0 := (by decide); rw [hem0]; exact Nat.zero_testBit _
          · exact hblock_bit Q hQL (fun he => by rw [he, card_pair hab] at hQ4; omega)
        have hinit_f : (initEm mode).testBit (edgeIdx66 u v) = false := hor_f _ _ htx_f hfr_f
        have hfold_f : ∀ (ls : List (Large D)) (acc : Nat), acc.testBit (edgeIdx66 u v) = false →
            ((ls.map rf).foldl (fun a r => Nat.lor a r.em) acc).testBit (edgeIdx66 u v) = false := by
          intro ls; induction ls with
          | nil => intro acc ha; exact ha
          | cons T ts ihl =>
            intro acc ha; simp only [List.map_cons, List.foldl_cons]
            apply ihl; apply hor_f _ _ ha
            rw [hrf_em T]
            exact hblock_bit T.1 (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1) (hne_large T)
        have hafterP : emAfterP.testBit (edgeIdx66 u v) = false := by
          have hs_f := hfold_f p.single (initEm mode) hinit_f
          have hp_f : partnerF.em.testBit (edgeIdx66 u v) = false := by
            rw [hrf_em p.partner]
            exact hblock_bit p.partner.1 (QuadCore.subset (Circumstances.core D) (mem_filter.mp p.partner.2).1) (hne_large p.partner)
          simpa [emAfterP, hs_eq, r0, r1, srestF] using hor_f _ _ hs_f hp_f
        have hpairs_f : ∀ (ds' : List (Large D × Large D)) (acc : Nat), acc.testBit (edgeIdx66 u v) = false →
            (pairsEm acc (ds'.map fun ab => (rf ab.1, rf ab.2))).testBit (edgeIdx66 u v) = false := by
          intro ds'; induction ds' with
          | nil => intro acc ha; exact ha
          | cons xy ts iht =>
            intro acc ha; simp only [List.map_cons, pairsEm]
            apply iht; apply hor_f _ _ ha; apply hor_f
            · rw [hrf_em xy.1]; exact hblock_bit xy.1.1 (QuadCore.subset (Circumstances.core D) (mem_filter.mp xy.1.2).1) (hne_large xy.1)
            · rw [hrf_em xy.2]; exact hblock_bit xy.2.1 (QuadCore.subset (Circumstances.core D) (mem_filter.mp xy.2.2).1) (hne_large xy.2)
        exact hpairs_f p.double emAfterP hafterP
      have huv_in : (u, v) ∈ graph66 emFin := by
        unfold graph66; rw [List.mem_filter]
        refine ⟨C00TwoOnlyBundle_FastKernel.allPairs66_mem huv hv12, ?_⟩
        rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        change ((emFin &&& edgeBit66 u v).testBit k) = false
        rw [Nat.testBit_and, edgeBit66, C00TwoOnlyBundle_FastKernel.p2e66_eq (C00TwoOnlyBundle_FastKernel.edgeIdx66_lt huv hv12), Nat.testBit_two_pow]
        by_cases hk : edgeIdx66 u v = k
        · subst hk; simp [hemFin_false]
        · simp [hk]
      -- Show {a, b}.map e.toEmbedding = blockOf (u, v) ∈ graphOf (graph66 emFin)
      unfold graphOf; rw [List.mem_toFinset]
      refine List.mem_map.mpr ⟨(u, v), huv_in, ?_⟩
      ext z; simp only [mem_map, mem_insert, mem_singleton, Equiv.coe_toEmbedding]
      have hbo := C00TwoOnlyBundle_EightWitnessTransport.mem_blockOf (p := (u, v)) ⟨huv, hv12⟩ z
      rw [hbo]
      simp only [C00TwoOnlyBundle_EightQuadFourCheck.incident, Bool.or_eq_true, beq_iff_eq]
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · have hu_eq : u = (e a).val := Nat.min_eq_left hlt.le
        have hv_eq : v = (e b).val := Nat.max_eq_right hlt.le
        rw [hu_eq, hv_eq]; constructor
        · rintro (h | h)
          · exact ⟨a, Or.inl rfl, Fin.ext h⟩
          · exact ⟨b, Or.inr rfl, Fin.ext h⟩
        · rintro ⟨w, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      · have hu_eq : u = (e b).val := Nat.min_eq_right hgt.le
        have hv_eq : v = (e a).val := Nat.max_eq_left hgt.le
        rw [hu_eq, hv_eq]; constructor
        · rintro (h | h)
          · exact ⟨b, Or.inr rfl, Fin.ext h⟩
          · exact ⟨a, Or.inl rfl, Fin.ext h⟩
        · rintro ⟨w, rfl | rfl, rfl⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
    have h66 : 66 ≤ phi (Circumstances.M D) (Circumstances.A D) :=
      C00TwoOnlyBundle_EightPotentialTransport.lower_smaller D hc (fun h13 => by have : largeCount D = 13 := h13.2; omega)
    obtain ⟨k, hk⟩ := rev_color_map D p hp_valid m hmCard
    have hcol : ∀ T : ↑(Triples (Circumstances.M D)), ∀ v ∈ T.1.map e.toEmbedding,
        let c : C00TwoOnlyBundle_EightPotentialKernel.Case := ⟨cmFin.toArray, graph66 emFin, 7⟩
        let i := (k.symm (Circumstances.c D T)).val
        (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true := by
      intro T v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      dsimp only
      let j : I := k.symm (Circumstances.c D T)
      change (cmFin.toArray[j.val]! ||| (if j.val == 7 then cmFin.toArray[7]! else 0)).testBit (e u).val = true
      have hkj : k j = Circumstances.c D T := k.apply_symm_apply _
      have hdist : (j.val == 7) = false := beq_eq_false_iff_ne.mpr (by have := j.isLt; omega)
      simp only [hdist, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      have hget : cmFin.toArray[j.val]! = cmFin[j.val]! := by
        have hjlt : j.val < cmFin.length := by have := j.isLt; omega
        have hjltA : j.val < cmFin.toArray.size := by simpa using hjlt
        rw [getElem!_pos cmFin.toArray j.val hjltA, getElem!_pos cmFin j.val hjlt, List.getElem_toArray]
      rw [hget, hcm_eq]
      by_cases hj1 : j.val < p.double.length
      · have h1 : j.val < p.double.reverse.length := by simp [hj1]
        have hcj := (hk j).1 hj1 h1
        let ab := p.double.reverse[j.val]'h1
        obtain ⟨_, _, hblk, _⟩ := hDoubles ab (List.mem_reverse.mp (List.getElem_mem h1))
        have hTmem : T ∈ cblk (Circumstances.c D) (Circumstances.c D ab.1) :=
          mem_filter.mpr ⟨mem_attach _ _, hkj.symm.trans hcj⟩
        rw [hblk, mem_insert, mem_singleton] at hTmem
        have hltL : j.val < (p.double.reverse.map fun xy => Nat.lor (code e xy.1.1) (code e xy.2.1)).length := by simp [hj1]
        rw [List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hltL,
            List.getElem?_eq_getElem hltL, Option.getD_some, List.getElem_map]
        change (code e ab.1.1 ||| code e ab.2.1).testBit (e u).val = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases hTmem with hTeq | hTeq
        · left; exact (bit_iff e _ _).mpr ⟨u, hTeq ▸ hu, rfl⟩
        · right; exact (bit_iff e _ _).mpr ⟨u, hTeq ▸ hu, rfl⟩
      · by_cases hj2 : j.val = p.double.length
        · have hcj := (hk j).2.1 hj2
          have hTmem : T ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) :=
            mem_filter.mpr ⟨mem_attach _ _, hkj.symm.trans hcj⟩
          rw [hC0, mem_insert, mem_singleton] at hTmem
          have hgeL : (p.double.reverse.map fun xy => Nat.lor (code e xy.1.1) (code e xy.2.1)).length ≤ j.val := by simp; omega
          have hsub0 : j.val - (p.double.reverse.map fun xy => Nat.lor (code e xy.1.1) (code e xy.2.1)).length = 0 := by simp; omega
          rw [List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_right hgeL, hsub0]
          simp only [List.cons_append, List.getElem?_cons_zero, Option.getD_some]
          change (txVm ||| code e p.partner.1).testBit (e u).val = true
          rw [← hcodeTx, Nat.testBit_or, Bool.or_eq_true]
          rcases hTmem with hTeq | hTeq
          · left; exact (bit_iff e _ _).mpr ⟨u, by subst hTeq; exact hu, rfl⟩
          · right; exact (bit_iff e _ _).mpr ⟨u, by subst hTeq; exact hu, rfl⟩
        · have hj3 : p.double.length < j.val := by omega
          have h2 : j.val - (p.double.length + 1) < p.single.reverse.length := by have := j.isLt; simp; omega
          have hcj := (hk j).2.2 hj3 h2
          let s := p.single.reverse[j.val - (p.double.length + 1)]'h2
          have hs1 := hSingleC s (List.mem_reverse.mp (List.getElem_mem h2))
          have hTeq : T = s := card_le_one.mp (le_of_eq hs1) T
            (mem_filter.mpr ⟨mem_attach _ _, hkj.symm.trans hcj⟩) s (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
          have hgeL : (p.double.reverse.map fun xy => Nat.lor (code e xy.1.1) (code e xy.2.1)).length ≤ j.val := by simp; omega
          have hsub1 : j.val - (p.double.reverse.map fun xy => Nat.lor (code e xy.1.1) (code e xy.2.1)).length =
              (j.val - (p.double.length + 1)) + 1 := by simp; omega
          have hltS : j.val - (p.double.length + 1) < (p.single.reverse.map fun s => code e s.1).length := by simpa using h2
          rw [List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_right hgeL, hsub1,
              List.cons_append, List.getElem?_cons_succ, List.nil_append, List.getElem?_eq_getElem hltS, Option.getD_some,
              List.getElem_map]
          change (code e s.1).testBit (e u).val = true
          rw [← hTeq]
          exact (bit_iff e _ _).mpr ⟨u, hu, rfl⟩
    exact C00TwoOnlyBundle_EightWitnessTransport.contradiction_below D e.symm k
      ⟨cmFin.toArray, graph66 emFin, 7⟩ w (graph66_nodup emFin) (graph66_ord emFin) hsubG hcol h66 hpot

end C00TwoOnlyBundle_Bridge
end

open private largeCount quadCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2

def H1 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 10 2 0 0 999 0 999 0 999 0 16777216 = true
def H2 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 10 3 0 0 999 0 999 0 999 0 16777216 = true
def H3 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 11 2 0 0 999 0 999 0 999 0 16777216 = true
def H4 : Prop := C00TwoOnlyBundle_FastKernel.windowFast 12 2 0 0 999 0 999 0 999 0 16777216 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h10_2 h10_3 h11_2 h12_2 D hc hs hlo hq hcolors
  have hhi : largeCount D ≤ 12 := hs.2.1
  have hbud : 2 * largeCount D + 3 * quadCount D ≤ 30 := hs.2.2.1
  have hcases : largeCount D = 10 ∨ largeCount D = 11 ∨ largeCount D = 12 := by omega
  rcases hcases with hm | hm | hm
  · have hqcases : quadCount D = 2 ∨ quadCount D = 3 := by omega
    rcases hqcases with hq2 | hq3
    · exact C00TwoOnlyBundle_Bridge.twoOnly_impossible D hc hs 10 2 hm (by decide) (by decide) hq2 hcolors
        (fun h vs hvs => C00TwoOnlyBundle_FastKernel.poolF_has_quad h hvs)
        (fun mode _ hne => by rw [hne (by decide)]; exact h10_2)
    · exact C00TwoOnlyBundle_Bridge.twoOnly_impossible D hc hs 10 3 hm (by decide) (by decide) hq3 hcolors
        (fun h vs hvs => C00TwoOnlyBundle_FastKernel.poolF_has_quad h hvs)
        (fun mode _ hne => by rw [hne (by decide)]; exact h10_3)
  · have hq2 : quadCount D = 2 := by omega
    exact C00TwoOnlyBundle_Bridge.twoOnly_impossible D hc hs 11 2 hm (by decide) (by decide) hq2 hcolors
      (fun h vs hvs => C00TwoOnlyBundle_FastKernel.poolF_has_quad h hvs)
      (fun mode _ hne => by rw [hne (by decide)]; exact h11_2)
  · have hq2 : quadCount D = 2 := by omega
    exact C00TwoOnlyBundle_Bridge.twoOnly_impossible D hc hs 12 2 hm (by decide) (by decide) hq2 hcolors
      (fun h vs hvs => C00TwoOnlyBundle_FastKernel.poolF_has_quad h hvs)
      (fun mode _ hne => by rw [hne (by decide)]; exact h12_2)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R2
