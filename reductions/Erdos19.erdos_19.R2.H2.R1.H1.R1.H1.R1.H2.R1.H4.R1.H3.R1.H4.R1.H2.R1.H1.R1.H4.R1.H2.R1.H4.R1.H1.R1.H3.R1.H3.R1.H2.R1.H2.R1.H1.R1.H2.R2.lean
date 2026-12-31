import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-! Reduce the nine-block case to finite potential checks. -/

section
/- A graph with two independent edges, no matching of size three,
and no triangle plus a disjoint edge has a two-vertex cover or is a
five-cycle with isolated vertices, provided it has no four-clique. -/

namespace C00NineProof_NineGraphShape

variable {U : Type} [DecidableEq U]

private def Cover (R : U → U → Prop) (a b : U) : Prop :=
  ∀ u v, R u v → u = a ∨ u = b ∨ v = a ∨ v = b

private structure Restrictions (R : U → U → Prop) : Prop where
  symm : Symmetric R
  irrefl : Irreflexive R
  noMatching : ∀ a b c d e f, [a, b, c, d, e, f].Nodup → R a b → R c d → R e f → False
  noTriangleEdge : ∀ a b c d e, [a, b, c, d, e].Nodup →
    R a b → R a c → R b c → R d e → False
  noFour : ∀ a b c d, [a, b, c, d].Nodup →
    R a b → R a c → R a d → R b c → R b d → R c d → False

private structure Cycle (R : U → U → Prop) where
  a : U
  b : U
  c : U
  d : U
  e : U
  distinct : [a, b, c, d, e].Nodup
  hab : R a b
  hbc : R b c
  hcd : R c d
  hde : R d e
  hea : R e a
  onlyEdges : ∀ x y, R x y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨
    (x = d ∧ y = e) ∨ (x = e ∧ y = a) ∨ (y = a ∧ x = b) ∨
    (y = b ∧ x = c) ∨ (y = c ∧ x = d) ∨ (y = d ∧ x = e) ∨ (y = e ∧ x = a)

private theorem ne_of_rel {R : U → U → Prop} (H : Restrictions R) {a b : U} (h : R a b) : a ≠ b :=
  fun he => H.irrefl a (he.symm ▸ h)

set_option maxHeartbeats 1200000 in
private theorem cover_of_triangle {R : U → U → Prop} (H : Restrictions R)
    {a b c : U} (hab : R a b) (hac : R a c) (hbc : R b c) :
    ∃ u v, Cover R u v := by
  have hneab := ne_of_rel H hab
  have hneac := ne_of_rel H hac
  have hnebc := ne_of_rel H hbc
  let outside (u : U) := u ≠ a ∧ u ≠ b ∧ u ≠ c
  have noOut (u v : U) (hu : outside u) (hv : outside v) : ¬ R u v := by
    intro he
    have hne := ne_of_rel H he
    exact H.noTriangleEdge a b c u v (by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true]
      grind) hab hac hbc he
  have hcover (u v w : U) (hperm : ∀ t, outside t ↔ t ≠ u ∧ t ≠ v ∧ t ≠ w)
      (hw : ∀ t, outside t → ¬ R w t) : Cover R u v := by
    intro x y hxy
    by_contra! hn
    by_cases hx : x = w
    · subst x
      exact hw y ((hperm y).mpr ⟨hn.2.2.1, hn.2.2.2, (ne_of_rel H hxy).symm⟩) hxy
    by_cases hy : y = w
    · subst y
      exact hw x ((hperm x).mpr ⟨hn.1, hn.2.1, hx⟩) (H.symm hxy)
    exact noOut x y ((hperm x).mpr ⟨hn.1, hn.2.1, hx⟩)
      ((hperm y).mpr ⟨hn.2.2.1, hn.2.2.2, hy⟩) hxy
  by_cases ha : ∃ u, outside u ∧ R a u
  swap
  · exact ⟨b, c, hcover b c a (fun _ => by unfold outside; tauto)
      (fun u hu he => ha ⟨u, hu, he⟩)⟩
  by_cases hb : ∃ v, outside v ∧ R b v
  swap
  · exact ⟨a, c, hcover a c b (fun _ => by unfold outside; tauto)
      (fun u hu he => hb ⟨u, hu, he⟩)⟩
  by_cases hc : ∃ w, outside w ∧ R c w
  swap
  · exact ⟨a, b, hcover a b c (fun _ => Iff.rfl)
      (fun u hu he => hc ⟨u, hu, he⟩)⟩
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, hv, hbv⟩ := hb
  obtain ⟨w, hw, hcw⟩ := hc
  have separate (s t z x y : U) (hx : outside x) (hy : outside y)
      (hst : R s t) (hsz : R s z) (htz : R t z)
      (hsx : R s x) (htx : R t x) (hzy : R z y)
      (hdx : x ≠ z) (hys : y ≠ s) (hyt : y ≠ t) : False := by
    have hxz : ¬ R z x := by
      intro h
      exact H.noFour s t z x (by
        have := ne_of_rel H hst
        have := ne_of_rel H hsz
        have := ne_of_rel H htz
        have := ne_of_rel H hsx
        have := ne_of_rel H htx
        simp_all [List.nodup_cons, ne_comm])
        hst hsz hsx htz htx h
    have hxy : x ≠ y := fun he => hxz (he.symm ▸ hzy)
    have hzyne := ne_of_rel H hzy
    exact H.noTriangleEdge s t x z y (by
      have := ne_of_rel H hst
      have := ne_of_rel H hsz
      have := ne_of_rel H htz
      have := ne_of_rel H hsx
      have := ne_of_rel H htx
      simp_all [List.nodup_cons, ne_comm]) hst hsx htx hzy
  have huv : u ≠ v := fun he => separate a b c u w hu hw hab hac hbc hau
    (he.symm ▸ hbv) hcw hu.2.2 hw.1 hw.2.1
  have huw : u ≠ w := fun he => separate a c b u v hu hv hac hab (H.symm hbc) hau
    (he.symm ▸ hcw) hbv hu.2.1 hv.1 hv.2.2
  have hvw : v ≠ w := fun he => separate b c a v u hv hu hbc (H.symm hab) (H.symm hac) hbv
    (he.symm ▸ hcw) hau hv.1 hu.2.1 hu.2.2
  exact (H.noMatching a u b v c w (by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, and_true]
    grind) hau hbv hcw).elim

private theorem orient_edge {R : U → U → Prop} (H : Restrictions R)
    {a b c d : U} (hdist : [a, b, c, d].Nodup) (hab : R a b) (hcd : R c d)
    (htriangle : ∀ u v w, R u v → R u w → R v w → False) :
    (∀ x, x ∉ [a, b, c, d] → ¬ R a x) ∨ (∀ x, x ∉ [a, b, c, d] → ¬ R b x) := by
  by_contra! hn
  obtain ⟨⟨x, hx, hax⟩, ⟨y, hy, hby⟩⟩ := hn
  by_cases he : x = y
  · exact htriangle a b x hab hax (he.symm ▸ hby)
  · exact H.noMatching a x b y c d (by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, and_true] at *
      grind) hax hby hcd

set_option maxHeartbeats 1600000 in
private theorem oriented_cycle {R : U → U → Prop} (H : Restrictions R)
    {a b c d : U} (hDistinct : [a, b, c, d].Nodup) (hab : R a b) (hcd : R c d)
    (htriangle : ∀ u v w, R u v → R u w → R v w → False)
    (hcover : ¬ ∃ u v, Cover R u v)
    (hb : ∀ x, x ∉ [a, b, c, d] → ¬ R b x)
    (hd : ∀ x, x ∉ [a, b, c, d] → ¬ R d x) :
    Nonempty (Cycle R) := by
  let outside (x : U) := x ∉ [a, b, c, d]
  have hOut (x y : U) (hx : outside x) (hy : outside y) : ¬ R x y := by
    intro hxy
    have hxyne := ne_of_rel H hxy
    unfold outside at hx hy
    exact H.noMatching a b c d x y (by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true] at *
      grind) hab hcd hxy
  have hEffect (u v : U) (hp : R u v) :
      (outside u → v = a ∨ v = c) ∧ (outside v → u = a ∨ u = c) := by
    constructor
    · intro hu
      have hv : ¬ outside v := fun hh => hOut u v hu hh hp
      have hm : v ∈ [a, b, c, d] := Classical.not_not.mp hv
      have hcase : v = a ∨ v = b ∨ v = c ∨ v = d := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
      rcases hcase with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hb u hu (H.symm hp)).elim
      · exact Or.inr rfl
      · exact (hd u hu (H.symm hp)).elim
    · intro hv
      have hu : ¬ outside u := fun hh => hOut u v hh hv hp
      have hm : u ∈ [a, b, c, d] := Classical.not_not.mp hu
      have hcase : u = a ∨ u = b ∨ u = c ∨ u = d := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
      rcases hcase with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hb v hv hp).elim
      · exact Or.inr rfl
      · exact (hd v hv hp).elim
  have inside (u : U) (h : ¬ outside u) : u = a ∨ u = b ∨ u = c ∨ u = d := by
    have hm : u ∈ [a, b, c, d] := Classical.not_not.mp h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
  have no_edge (p q u v : U) (hn : ¬ R p q) (hu : u = p ∨ u = q)
      (hv : v = p ∨ v = q) : ¬ R u v := by
    intro h
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at h
    · exact H.irrefl _ h
    · exact hn h
    · exact hn (H.symm h)
    · exact H.irrefl _ h
  have hbd : R b d := by
    by_contra hn
    apply hcover
    refine ⟨a, c, fun u v h => ?_⟩
    by_contra! hm
    have hu : ¬ outside u := fun ho => ((hEffect u v h).1 ho).elim hm.2.2.1 hm.2.2.2
    have hv : ¬ outside v := fun ho => ((hEffect u v h).2 ho).elim hm.1 hm.2.1
    have only_bd (t : U) (ht : ¬ outside t) (hta : t ≠ a) (htc : t ≠ c) : t = b ∨ t = d := by
      rcases inside t ht with he | he | he | he
      · exact (hta he).elim
      · exact Or.inl he
      · exact (htc he).elim
      · exact Or.inr he
    exact no_edge b d u v hn (only_bd u hu hm.1 hm.2.1)
      (only_bd v hv hm.2.2.1 hm.2.2.2) h
  have had : ¬ R a d := fun h => htriangle a b d hab h hbd
  have hbc : ¬ R b c := fun h => htriangle b c d h hbd hcd
  have hhasA : ∃ x, outside x ∧ R a x := by
    by_contra hn
    apply hcover
    refine ⟨b, c, fun u v h => ?_⟩
    by_contra! hm
    have hu : ¬ outside u := by
      intro ho
      rcases (hEffect u v h).1 ho with rfl | he
      · exact hn ⟨u, ho, H.symm h⟩
      · exact hm.2.2.2 he
    have hv : ¬ outside v := by
      intro ho
      rcases (hEffect u v h).2 ho with rfl | he
      · exact hn ⟨v, ho, h⟩
      · exact hm.2.1 he
    have only_ad (t : U) (ht : ¬ outside t) (htb : t ≠ b) (htc : t ≠ c) : t = a ∨ t = d := by
      rcases inside t ht with he | he | he | he
      · exact Or.inl he
      · exact (htb he).elim
      · exact (htc he).elim
      · exact Or.inr he
    exact no_edge a d u v had (only_ad u hu hm.1 hm.2.1)
      (only_ad v hv hm.2.2.1 hm.2.2.2) h
  have hhasC : ∃ x, outside x ∧ R c x := by
    by_contra hn
    apply hcover
    refine ⟨a, d, fun u v h => ?_⟩
    by_contra! hm
    have hu : ¬ outside u := by
      intro ho
      rcases (hEffect u v h).1 ho with he | rfl
      · exact hm.2.2.1 he
      · exact hn ⟨u, ho, H.symm h⟩
    have hv : ¬ outside v := by
      intro ho
      rcases (hEffect u v h).2 ho with he | rfl
      · exact hm.1 he
      · exact hn ⟨v, ho, h⟩
    have only_bc (t : U) (ht : ¬ outside t) (hta : t ≠ a) (htd : t ≠ d) : t = b ∨ t = c := by
      rcases inside t ht with he | he | he | he
      · exact (hta he).elim
      · exact Or.inl he
      · exact Or.inr he
      · exact (htd he).elim
    exact no_edge b c u v hbc (only_bc u hu hm.1 hm.2.1)
      (only_bc v hv hm.2.2.1 hm.2.2.2) h
  obtain ⟨x, hx, hax⟩ := hhasA
  obtain ⟨y, hy, hcy⟩ := hhasC
  have sameOut (x y : U) (hx : outside x) (hy : outside y) (hu : R a x) (hv : R c y) :
      x = y := by
    by_contra hne
    unfold outside at hx hy
    exact H.noMatching a x b d c y (by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true] at *
      grind) hu hbd hv
  have hcx : R c x := (sameOut x y hx hy hax hcy).symm ▸ hcy
  have hac : ¬ R a c := fun h => htriangle a c x h hax hcx
  have hsole (u : U) (hu : outside u) : (R a u ∨ R c u) → u = x := by
    rintro (ha | hc)
    · exact sameOut u x hu hx ha hcx
    · exact (sameOut x u hx hu hax hc).symm
  refine ⟨⟨a, b, d, c, x, ?_, hab, hbd, H.symm hcd, hcx, H.symm hax, ?_⟩⟩
  · unfold outside at hx
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true] at *
    grind
  · intro u v h
    have hne := ne_of_rel H h
    have hu := (hEffect u v h).1
    have hv := (hEffect u v h).2
    have hou : outside u → u = x := fun hh => hsole u hh ((hu hh).elim
      (fun he => Or.inl (he ▸ H.symm h)) (fun he => Or.inr (he ▸ H.symm h)))
    have hov : outside v → v = x := fun hh => hsole v hh ((hv hh).elim
      (fun he => Or.inl (he ▸ h)) (fun he => Or.inr (he ▸ h)))
    have points (t : U) (ht : outside t → t = x) : t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = x := by
      by_cases ho : outside t
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ht ho))))
      · rcases inside t ho with rfl | rfl | rfl | rfl <;> simp
    have hs := H.symm h
    have hbx : ¬ R b x := hb x hx
    have hdx : ¬ R d x := hd x hx
    rcases points u hou with rfl | rfl | rfl | rfl | rfl <;>
      rcases points v hov with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | exact (had h).elim
      | exact (had hs).elim
      | exact (hbc h).elim
      | exact (hbc hs).elim
      | exact (hac h).elim
      | exact (hac hs).elim
      | exact (hbx h).elim
      | exact (hbx hs).elim
      | exact (hdx h).elim
      | exact (hdx hs).elim
      | simp

set_option maxHeartbeats 1200000 in
theorem cover_or_cycle {R : U → U → Prop} (H : Restrictions R)
    {a b c d : U} (hdist : [a, b, c, d].Nodup) (hab : R a b) (hcd : R c d) :
    (∃ u v, Cover R u v) ∨ Nonempty (Cycle R) := by
  by_cases hh : ∃ u v, Cover R u v
  · exact Or.inl hh
  have ht (u v w : U) (huv : R u v) (huw : R u w) (hvw : R v w) : False :=
    hh (cover_of_triangle H huv huw hvw)
  have hdist' : [c, d, a, b].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true] at *
    grind
  have hab' := orient_edge H hdist hab hcd ht
  have hcd' := orient_edge H hdist' hcd hab ht
  rcases hab' with ha | hb <;> rcases hcd' with hc | hd
  · exact Or.inr (oriented_cycle H (a := b) (b := a) (c := d) (d := c)
      (by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or, and_true] at *
        grind) (H.symm hab) (H.symm hcd) ht hh
      (fun x hx => ha x (by simpa [or_comm, or_left_comm, or_assoc] using hx))
      (fun x hx => hc x (by simpa [or_comm, or_left_comm, or_assoc] using hx)))
  · exact Or.inr (oriented_cycle H (a := b) (b := a) (c := c) (d := d)
      (by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or, and_true] at *
        grind) (H.symm hab) hcd ht hh
      (fun x hx => ha x (by simpa [or_comm, or_left_comm, or_assoc] using hx))
      (fun x hx => hd x (by simpa [or_comm, or_left_comm, or_assoc] using hx)))
  · exact Or.inr (oriented_cycle H (a := a) (b := b) (c := d) (d := c)
      (by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or, and_true] at *
        grind) hab (H.symm hcd) ht hh
      (fun x hx => hb x (by simpa [or_comm, or_left_comm, or_assoc] using hx))
      (fun x hx => hc x (by simpa [or_comm, or_left_comm, or_assoc] using hx)))
  · exact Or.inr (oriented_cycle H hdist hab hcd ht hh hb
      (fun x hx => hd x (by simpa [or_comm, or_left_comm, or_assoc] using hx)))

private def Cycle.rotate {R : U → U → Prop} (K : Cycle R) : Cycle R where
  a := K.b
  b := K.c
  c := K.d
  d := K.e
  e := K.a
  distinct := by
    have h := K.distinct
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true] at *
    grind
  hab := K.hbc
  hbc := K.hcd
  hcd := K.hde
  hde := K.hea
  hea := K.hab
  onlyEdges := fun u v h => by have := K.onlyEdges u v h; tauto

theorem Cycle.root_at {R : U → U → Prop} (K : Cycle R) {x y : U} (h : R x y) :
    ∃ J : Cycle R, J.a = x := by
  have hx : x = K.a ∨ x = K.b ∨ x = K.c ∨ x = K.d ∨ x = K.e := by
    have he := K.onlyEdges x y h
    tauto
  rcases hx with ha | hb | hc | hd | he
  · exact ⟨K, ha.symm⟩
  · exact ⟨K.rotate, hb.symm⟩
  · exact ⟨K.rotate.rotate, hc.symm⟩
  · exact ⟨K.rotate.rotate.rotate, hd.symm⟩
  · exact ⟨K.rotate.rotate.rotate.rotate, he.symm⟩

end C00NineProof_NineGraphShape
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

namespace C00NineProof_EightColoring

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

end C00NineProof_EightColoring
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
open C00NineProof_EightColoring (Large)
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open C00NormalizeGeometry (proper_disjoint)

namespace C00NineProof_EightCliques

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

end C00NineProof_EightCliques
end

section
/- The disjointness graph of the nine large blocks either leaves a
seven-block intersection clique or has exactly a five-cycle. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large contradiction_of_partial)
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open C00NormalizeGeometry (proper_disjoint)

namespace C00NineProof_NineGraphTransport

private def Rel {D : Circumstances} (a b : Large D) : Prop := Disjoint a.1 b.1

private theorem rel_ne {D : Circumstances} {a b : Large D} (h : Rel a b) : a ≠ b := by
  intro he
  subst b
  have hsz := (mem_filter.mp a.2).2
  change Disjoint a.1 a.1 at h
  rw [disjoint_self] at h
  simpa [h] using hsz

private theorem rel_of_pairwise {D : Circumstances} {s : List (Large D)}
    (h : s.Pairwise Rel) {a b : Large D} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Rel a b := by
  obtain ⟨i, hi, ha'⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hb'⟩ := List.mem_iff_getElem.mp hb
  have hne : i ≠ j := by
    intro he
    subst j
    exact hab (ha'.symm.trans hb')
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ha' ▸ hb' ▸ List.pairwise_iff_getElem.mp h i j hi hj hlt
  · exact ha' ▸ hb' ▸ (List.pairwise_iff_getElem.mp h j i hj hi hgt).symm

set_option maxHeartbeats 1000000 in
private theorem no_contraction (D : Circumstances) (G : List (List (Large D)))
    (hG : 0 < G.length) (hN : G.flatten.Nodup) (hcl : ∀ s ∈ G, s.Pairwise Rel)
    (hc : (Triples (Circumstances.M D)).card + G.length = G.flatten.length + 6) : False := by
  let P := G.flatten.toFinset
  have choose_index (t : Large D) (ht : t ∈ P) : ∃ i : Fin G.length, t ∈ G[i] := by
    obtain ⟨s, hs, ht'⟩ := List.mem_flatten.mp (List.mem_toFinset.mp ht)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨i, hi⟩, he.symm ▸ ht'⟩
  let g (u : Large D) : Fin G.length :=
    if h : u ∈ P then (choose_index u h).choose else ⟨0, hG⟩
  apply contradiction_of_partial D P G.length g
  · rw [show P.card = G.flatten.length from List.toFinset_card_of_nodup hN]
    exact hc
  · intro a ha b hb hab he
    have ha' : a ∈ G[g a] := by
      simpa only [g, dif_pos ha] using (choose_index a ha).choose_spec
    have hb' : b ∈ G[g b] := by
      simpa only [g, dif_pos hb] using (choose_index b hb).choose_spec
    change b ∈ G.get (g b) at hb'
    rw [← he] at hb'
    exact rel_of_pairwise (hcl _ (List.getElem_mem _)) ha' hb' hab

private theorem restrictions (D : Circumstances) (hm : (Triples (Circumstances.M D)).card = 9) :
    C00NineProof_NineGraphShape.Restrictions (@Rel D) := by
  constructor
  · exact fun _ _ h => h.symm
  · exact fun _ h => rel_ne h rfl
  · intro a b c d e f hN hab hcd hef
    apply no_contraction D [[a, b], [c, d], [e, f]] (by simp) hN ?_ (by simp [hm])
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp_all
  · intro a b c d e hN hab hac hbc hde
    apply no_contraction D [[a, b, c], [d, e]] (by simp) hN ?_ (by simp [hm])
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [hab, hac, hbc]
    · simp [hde]
  · intro a b c d hN hab hac had hbc hbd hcd
    apply no_contraction D [[a, b, c, d]] (by simp) hN ?_ (by simp [hm])
    intro t ht
    have he : t = [a, b, c, d] := by simpa using ht
    rw [he]
    simp [hab, hac, had, hbc, hbd, hcd]

set_option maxHeartbeats 1200000 in
theorem clique_or_cycle (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 9) :
    (∃ S : Finset (Large D), S.card = 7 ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty) ∨
      Nonempty (C00NineProof_NineGraphShape.Cycle (@Rel D)) := by
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let A := (univ : Finset I).erase f
  let c := Circumstances.c D
  have hf : csz c f = 2 := hc
  have hsum : ∑ i : I, csz c i = 9 := by
    simpa only [csz, cblk, card_attach, hm, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), hf] at hsum
  change 2 + (∑ i ∈ A, csz c i) = 9 at hsum
  have hsome : ∃ i ∈ A, 2 ≤ csz c i := by
    by_contra! hn
    have h1 (i : I) (hi : i ∈ A) : csz c i = 1 := by
      have := hn i hi
      have : 1 ≤ csz c i := Circumstances.nonemptyColors D i
      omega
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one] at hsum
    have hA : A.card = 6 := by simp [A]
    omega
  obtain ⟨j, hj, hj2⟩ := hsome
  have hr : 5 ≤ ∑ i ∈ A.erase j, csz c i := by
    calc
      5 = ∑ _i ∈ A.erase j, 1 := by
        simp [sum_const, card_erase_of_mem hj, A]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  rw [← add_sum_erase A _ hj] at hsum
  have hjexact : csz c j = 2 := by omega
  obtain ⟨a, b, hab, hfrow⟩ := card_eq_two.mp hf
  obtain ⟨u, v, huv, hjrow⟩ := card_eq_two.mp hjexact
  have hfa (T : Large D) (hT : T ∈ ({a, b} : Finset (Large D))) : T ∈ cblk c f := hfrow.symm ▸ hT
  have hja (T : Large D) (hT : T ∈ ({u, v} : Finset (Large D))) : T ∈ cblk c j := hjrow.symm ▸ hT
  have hsep (T R : Large D) (hT : T ∈ cblk c f) (hR : R ∈ cblk c j) : T ≠ R := by
    intro he
    exact (mem_erase.mp hj).1 ((mem_filter.mp hR).2.symm.trans (he ▸ (mem_filter.mp hT).2))
  have hau := hsep a u (hfa a (by simp)) (hja u (by simp))
  have hav := hsep a v (hfa a (by simp)) (hja v (by simp))
  have hbu := hsep b u (hfa b (by simp)) (hja u (by simp))
  have hbv := hsep b v (hfa b (by simp)) (hja v (by simp))
  have hd : [a, b, u, v].Nodup := by simp [hab, huv, hau, hav, hbu, hbv]
  rcases C00NineProof_NineGraphShape.cover_or_cycle (restrictions D hm) hd
    (proper_disjoint D (hfa a (by simp)) (hfa b (by simp)) hab)
    (proper_disjoint D (hja u (by simp)) (hja v (by simp)) huv) with h | h
  · obtain ⟨p, q, hpq⟩ := h
    let S := (univ : Finset (Large D)) \ {p, q}
    have hS : 7 ≤ S.card := by
      have hb : ({p, q} : Finset (Large D)).card ≤ 2 := by
        rcases card_pair_eq_one_or_two (a := p) (b := q) with h | h <;> omega
      rw [show S = univ \ {p, q} by rfl, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_coe, hm]
      omega
    obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq hS
    refine Or.inl ⟨T, hTcard, fun a ha b hb _ => ?_⟩
    by_contra hn
    have hd : Rel a b := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have he := hpq a b hd
    have ha' := (mem_sdiff.mp (hT ha)).2
    have hb' := (mem_sdiff.mp (hT hb)).2
    simp only [mem_insert, mem_singleton, not_or] at ha' hb'
    tauto
  · exact Or.inr h

end C00NineProof_NineGraphTransport
end

section
/- Order the five cycle blocks with Tx first, and index their four
common neighbors. -/

open Finset
open scoped Classical
open private Triples cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large)
open private C00NormalizeGeometry.proper_disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
open C00NormalizeGeometry (proper_disjoint)
open C00NineProof_NineGraphTransport (Rel)

namespace C00NineProof_NineCycleLayout

private def adj (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

private structure Layout (D : Circumstances) where
  row : Fin 5 → Large D
  outer : Fin 4 → Large D
  row_injective : Function.Injective row
  outer_injective : Function.Injective outer
  separate : ∀ i j, row i ≠ outer j
  root : row 0 = SubA2Frame.Tx (Circumstances.labels D)
  step : ∀ i, ((row i).1 ∩ (row (i + 1)).1).Nonempty
  step_only : ∀ i j, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty → adj i j
  outer_hit : ∀ i j, ((outer i).1 ∩ (row j).1).Nonempty
  outer_clique : ∀ i j, i ≠ j → ((outer i).1 ∩ (outer j).1).Nonempty

private theorem row_perm : Function.Injective (fun x : Fin 5 => x * 2) := by decide +kernel

private theorem adj_two {i j : Fin 5} (hne : i ≠ j)
    (h : ¬ (i * 2 + 1 = j * 2 ∨ j * 2 + 1 = i * 2)) : adj i j := by
  have hf : ∀ i j : Fin 5, i ≠ j →
      ¬ (i * 2 + 1 = j * 2 ∨ j * 2 + 1 = i * 2) → (i + 1 = j ∨ j + 1 = i) := by
    decide +kernel
  exact hf i j hne h

private theorem no_step_two (i : Fin 5) :
    ¬ (i * 2 + 1 = (i + 1) * 2 ∨ (i + 1) * 2 + 1 = i * 2) := by
  exact (by decide +kernel : ∀ k : Fin 5,
    ¬ (k * 2 + 1 = (k + 1) * 2 ∨ (k + 1) * 2 + 1 = k * 2)) i

set_option maxHeartbeats 1400000 in
theorem extract (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 9) (C : C00NineProof_NineGraphShape.Cycle (@C00NineProof_NineGraphTransport.Rel D)) :
    Nonempty (Layout D) := by
  let L := Circumstances.labels D
  let Tx := SubA2Frame.Tx L
  let Q := cblk (Circumstances.c D) (SubA2Frame.i3 L)
  have hx : Tx ∈ Q := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hq : (Q.erase Tx).card = 1 := by rw [card_erase_of_mem hx, show Q.card = 2 from hc]
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Q.erase Tx).card)
  have hr : C00NineProof_NineGraphTransport.Rel Tx b := proper_disjoint D hx (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
  obtain ⟨K, hK⟩ := C.root_at hr
  let l : List (Large D) := [K.a, K.b, K.c, K.d, K.e]
  let ord (i : Fin 5) : Large D := l.get ⟨i, i.isLt⟩
  let row (i : Fin 5) : Large D := ord (i * 2)
  have hord : Function.Injective ord := by
    intro i j he
    have hN : l.Nodup := K.distinct
    exact Fin.ext (congrArg Fin.val (hN.injective_get he))
  have hrow := hord.comp row_perm
  have hedges (i : Fin 5) : C00NineProof_NineGraphTransport.Rel (ord i) (ord (i + 1)) := by
    fin_cases i
    · exact K.hab
    · exact K.hbc
    · exact K.hcd
    · exact K.hde
    · exact K.hea
  have hIdx (i j : Fin 5) (h : C00NineProof_NineGraphTransport.Rel (ord i) (ord j)) : i + 1 = j ∨ j + 1 = i := by
    have he := K.onlyEdges _ _ h
    rcases he with he | he | he | he | he | he | he | he | he | he
    all_goals
      first
      | have hi := hord (show ord i = ord 0 from he.1)
        have hj := hord (show ord j = ord 1 from he.2)
        subst i
        subst j
        decide
      | have hi := hord (show ord i = ord 1 from he.1)
        have hj := hord (show ord j = ord 2 from he.2)
        subst i
        subst j
        decide
      | have hi := hord (show ord i = ord 2 from he.1)
        have hj := hord (show ord j = ord 3 from he.2)
        subst i
        subst j
        decide
      | have hi := hord (show ord i = ord 3 from he.1)
        have hj := hord (show ord j = ord 4 from he.2)
        subst i
        subst j
        decide
      | have hi := hord (show ord i = ord 4 from he.1)
        have hj := hord (show ord j = ord 0 from he.2)
        subst i
        subst j
        decide
      | have hj := hord (show ord j = ord 0 from he.1)
        have hi := hord (show ord i = ord 1 from he.2)
        subst i
        subst j
        decide
      | have hj := hord (show ord j = ord 1 from he.1)
        have hi := hord (show ord i = ord 2 from he.2)
        subst i
        subst j
        decide
      | have hj := hord (show ord j = ord 2 from he.1)
        have hi := hord (show ord i = ord 3 from he.2)
        subst i
        subst j
        decide
      | have hj := hord (show ord j = ord 3 from he.1)
        have hi := hord (show ord i = ord 4 from he.2)
        subst i
        subst j
        decide
      | have hj := hord (show ord j = ord 4 from he.1)
        have hi := hord (show ord i = ord 0 from he.2)
        subst i
        subst j
        decide
  let O := (univ : Finset (Large D)) \ univ.image ord
  have hO : O.card = 4 := by
    rw [show O = univ \ univ.image ord by rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_coe, hm, card_image_of_injective _ hord, card_univ, Fintype.card_fin]
  let outer (i : Fin 4) : Large D := (O.equivFinOfCardEq hO).symm i
  have hOut (i : Fin 4) : outer i ∉ (univ : Finset (Fin 5)).image ord :=
    (mem_sdiff.mp ((O.equivFinOfCardEq hO).symm i).2).2
  have hnoRel {t u : Large D} (ht : t ∉ (univ : Finset (Fin 5)).image ord) : ¬ Rel t u := by
    intro he
    apply ht
    have hins : t = K.a ∨ t = K.b ∨ t = K.c ∨ t = K.d ∨ t = K.e := by
      have := K.onlyEdges t u he
      tauto
    rcases hins with e | e | e | e | e
    · exact mem_image.mpr ⟨0, mem_univ _, e.symm⟩
    · exact mem_image.mpr ⟨1, mem_univ _, e.symm⟩
    · exact mem_image.mpr ⟨2, mem_univ _, e.symm⟩
    · exact mem_image.mpr ⟨3, mem_univ _, e.symm⟩
    · exact mem_image.mpr ⟨4, mem_univ _, e.symm⟩
  have hnonempty {t u : Large D} (h : ¬ Rel t u) : (t.1 ∩ u.1).Nonempty := by
    by_contra hn
    exact h (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
  refine ⟨⟨row, outer, hrow, ?_, ?_, hK, ?_, ?_, ?_, ?_⟩⟩
  · intro a b h
    exact (O.equivFinOfCardEq hO).symm.injective (Subtype.ext h)
  · intro i j he
    exact hOut j (mem_image.mpr ⟨i * 2, mem_univ _, he⟩)
  · intro i
    exact hnonempty fun h => no_step_two i (hIdx _ _ h)
  · intro i j hne h
    apply adj_two hne
    intro he
    have hd : C00NineProof_NineGraphTransport.Rel (row i) (row j) := by
      rcases he with ht | ht
      · have h := hedges (i * 2); rw [ht] at h; exact h
      · have h := hedges (j * 2); rw [ht] at h; exact h.symm
    obtain ⟨v, hv⟩ := h
    exact disjoint_left.mp hd (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · exact fun i j => hnonempty (hnoRel (hOut i))
  · exact fun i j _ => hnonempty (hnoRel (hOut i))

end C00NineProof_NineCycleLayout
end

section
namespace C00NineProof_LabelParts

variable {V : Type}

private abbrev Roles := Fin 5 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 1))

private structure Parts (V : Type) where
  W : Fin 5 ↪ V
  Y0 : Fin 3 ↪ V
  Y1 : Fin 3 ↪ V
  x : V
  sepWY0 : ∀ i j, W i ≠ Y0 j
  sepWY1 : ∀ i j, W i ≠ Y1 j
  sepY : ∀ i j, Y0 i ≠ Y1 j
  sepWx : ∀ i, W i ≠ x
  sepY0x : ∀ i, Y0 i ≠ x
  sepY1x : ∀ i, Y1 i ≠ x

private def Parts.point (p : Parts V) : Roles → V
  | .inl i => p.W i
  | .inr (.inl i) => p.Y0 i
  | .inr (.inr (.inl i)) => p.Y1 i
  | .inr (.inr (.inr _)) => p.x

theorem Parts.point_injective (p : Parts V) : Function.Injective p.point := by
  rintro (i | i | i | i) (j | j | j | j) h
  · exact congrArg Sum.inl (p.W.injective h)
  · exact (p.sepWY0 i j h).elim
  · exact (p.sepWY1 i j h).elim
  · exact (p.sepWx i h).elim
  · exact (p.sepWY0 j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inl k)) (p.Y0.injective h)
  · exact (p.sepY i j h).elim
  · exact (p.sepY0x i h).elim
  · exact (p.sepWY1 j i h.symm).elim
  · exact (p.sepY j i h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) (p.Y1.injective h)
  · exact (p.sepY1x i h).elim
  · exact (p.sepWx j h.symm).elim
  · exact (p.sepY0x j h.symm).elim
  · exact (p.sepY1x j h.symm).elim
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subsingleton.elim i j)

private def roleIndex : Roles ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv (m := 3) (n := 1)))).trans
    ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 4))).trans
      (finSumFinEquiv (m := 5) (n := 7)))

private noncomputable def Parts.pointEquiv [Fintype V] (p : Parts V)
    (h : Fintype.card V = 12) : Roles ≃ V := by
  have hc : Fintype.card Roles = Fintype.card V := by rw [h]; decide
  exact Equiv.ofBijective p.point
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨p.point_injective, hc⟩)

private noncomputable def Parts.label [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    V ≃ Fin 12 :=
  (p.pointEquiv h).symm.trans roleIndex

theorem Parts.label_point [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (r : Roles) : p.label h (p.point r) = roleIndex r := by
  change roleIndex ((p.pointEquiv h).symm ((p.pointEquiv h) r)) = roleIndex r
  rw [Equiv.symm_apply_apply]

private theorem roleIndex_W : ∀ i : Fin 5, (roleIndex (.inl i)).val = i.val := by
  decide +kernel

private theorem roleIndex_Y0 :
    ∀ i : Fin 3, (roleIndex (.inr (.inl i))).val = 5 + i.val := by
  decide +kernel

private theorem roleIndex_Y1 :
    ∀ i : Fin 3, (roleIndex (.inr (.inr (.inl i)))).val = 8 + i.val := by
  decide +kernel

theorem Parts.label_W [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 5) : (p.label h (p.W i)).val = i.val :=
  (congrArg Fin.val (p.label_point h (.inl i))).trans (roleIndex_W i)

theorem Parts.label_Y0 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y0 i)).val = 5 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inl i)))).trans (roleIndex_Y0 i)

theorem Parts.label_Y1 [Fintype V] (p : Parts V) (h : Fintype.card V = 12)
    (i : Fin 3) : (p.label h (p.Y1 i)).val = 8 + i.val :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inl i))))).trans (roleIndex_Y1 i)

theorem Parts.label_x [Fintype V] (p : Parts V) (h : Fintype.card V = 12) :
    (p.label h p.x).val = 11 :=
  (congrArg Fin.val (p.label_point h (.inr (.inr (.inr 0))))).trans (by decide +kernel)


open Finset

private noncomputable def keyImage {α β : Type} [Fintype α] [DecidableEq β]
    (key : α → β) : Finset β := univ.image key

private noncomputable def keyEquiv {α β : Type} [Fintype α] [DecidableEq β]
    (key : α ↪ β) : α ≃ ↑(keyImage key) := by
  let k : α → ↑(keyImage key) := fun a => ⟨key a, mem_image.mpr ⟨a, mem_univ a, rfl⟩⟩
  refine Equiv.ofBijective k ⟨fun a b h => key.injective (congrArg Subtype.val h), ?_⟩
  intro b
  obtain ⟨a, _, ha⟩ := mem_image.mp b.2
  exact ⟨a, Subtype.ext ha⟩

private noncomputable def sortedByKey {α β : Type} [Fintype α] [LinearOrder β]
    (key : α ↪ β) : Fin (Fintype.card α) ≃ α := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  exact ((keyImage key).orderIsoOfFin hc).toEquiv.trans (keyEquiv key).symm

theorem sortedByKey_strict {α β : Type} [Fintype α] [LinearOrder β] (key : α ↪ β) :
    StrictMono (fun i : Fin (Fintype.card α) => key (sortedByKey key i)) := by
  have hc : (keyImage key).card = Fintype.card α := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (keyEquiv key)).symm
  intro i j hij
  change key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc i)) <
    key ((keyEquiv key).symm ((keyImage key).orderIsoOfFin hc j))
  have hkey (b : keyImage key) : key ((keyEquiv key).symm b) = b.1 :=
    congrArg Subtype.val ((keyEquiv key).apply_symm_apply b)
  rw [hkey, hkey]
  exact ((keyImage key).orderIsoOfFin hc).strictMono hij

end C00NineProof_LabelParts
end

section
/- The five-cycle has five distinct intersection points, at least one
private point per row, and two further vertices. -/

open Finset
open scoped Classical
open C00NineProof_NineCycleLayout
open private V Triples td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels Circumstances.oneLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw34
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear)

namespace C00NineProof_NineCyclePoints

private def code {D : Circumstances} (K : Layout D) (v : V) : Finset (Fin 5) :=
  univ.filter fun i => v ∈ (K.row i).1

private theorem triangle_empty (i j : Fin 5) (hji : j ≠ i) (hjs : j ≠ i + 1) :
    ¬ (adj i j ∧ adj (i + 1) j) := by
  have h : ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 →
      ¬ ((i + 1 = j ∨ j + 1 = i) ∧ ((i + 1) + 1 = j ∨ j + 1 = i + 1)) := by
    decide +kernel
  exact h i j hji hjs

private theorem step_ne (i : Fin 5) : i ≠ i + 1 :=
  (by decide +kernel : ∀ j : Fin 5, j ≠ j + 1) i

private theorem prev_step (i : Fin 5) : (i - 1) + 1 = i :=
  (by decide +kernel : ∀ j : Fin 5, (j - 1) + 1 = j) i

private theorem step_pair_inj {i j : Fin 5} (h : ({i, i + 1} : Finset (Fin 5)) = {j, j + 1}) :
    i = j :=
  (by decide +kernel : ∀ a b : Fin 5,
    ({a, a + 1} : Finset (Fin 5)) = {b, b + 1} → a = b) i j h

private theorem step_cancel {i j : Fin 5} (h : j + 1 = i) : j = i - 1 :=
  (by decide +kernel : ∀ a b : Fin 5, b + 1 = a → b = a - 1) i j h

theorem x_only_Tx (D : Circumstances) {T : Large D}
    (ht : Circumstances.x D ∈ T.1) : T = SubA2Frame.Tx (Circumstances.labels D) := by
  let P := (Triples (Circumstances.M D)).attach.filter fun U => Circumstances.x D ∈ U.1
  have hP : P.card = 1 :=
    (E19H4Absorb7Pd9.ti_card (M := Circumstances.M D) (Circumstances.x D)).trans
      (Circumstances.oneLarge D)
  have hTx : Circumstances.x D ∈ (SubA2Frame.Tx (Circumstances.labels D)).1 := by
    rw [SubA2Frame.hTx_eq (Circumstances.labels D)]
    simp
  exact card_le_one.mp hP.le _ (mem_filter.mpr ⟨mem_attach _ _, ht⟩) _
    (mem_filter.mpr ⟨mem_attach _ _, hTx⟩)

private theorem code_pair {D : Circumstances} (K : Layout D) {i : Fin 5} {v : V}
    (hl : v ∈ (K.row i).1) (hr : v ∈ (K.row (i + 1)).1) :
    code K v = {i, i + 1} := by
  ext j
  simp only [code, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    by_contra! hn
    exact triangle_empty i j hn.1 hn.2
      ⟨K.step_only i j hn.1.symm ⟨v, mem_inter.mpr ⟨hl, h⟩⟩,
       K.step_only (i + 1) j hn.2.symm ⟨v, mem_inter.mpr ⟨hr, h⟩⟩⟩
  · rintro (rfl | rfl)
    · exact hl
    · exact hr

private structure Points {D : Circumstances} (K : Layout D) where
  p : Fin 5 ↪ V
  s : Fin 5 ↪ V
  sep : ∀ i j, p i ≠ s j
  p_code : ∀ i, code K (p i) = {i, i + 1}
  s_code : ∀ i, code K (s i) = {i}
  sx : s 0 = Circumstances.x D

set_option maxHeartbeats 1300000 in
theorem points (D : Circumstances) (K : Layout D) : Nonempty (Points K) := by
  choose p hp using K.step
  have hpCode (i : Fin 5) : code K (p i) = {i, i + 1} :=
    code_pair K (mem_inter.mp (hp i)).1 (mem_inter.mp (hp i)).2
  have hpInj : Function.Injective p := by
    intro i j he
    exact step_pair_inj ((hpCode i).symm.trans (he.symm ▸ hpCode j))
  have hd (i : Fin 5) : ((K.row i).1.filter (fun v => v ≠ p i ∧ v ≠ p (i - 1))).Nonempty := by
    by_contra hn
    have hsub : (K.row i).1 ⊆ {p i, p (i - 1)} := by
      intro v hv
      by_contra hh
      have he := not_nonempty_iff_eq_empty.mp hn
      have hm : v ∈ (K.row i).1.filter (fun v => v ≠ p i ∧ v ≠ p (i - 1)) :=
        mem_filter.mpr ⟨hv, by simpa only [mem_insert, mem_singleton, not_or] using hh⟩
      rw [he] at hm
      simp at hm
    have hmax := card_le_card hsub
    have hmin := (mem_filter.mp (K.row i).2).2
    rcases card_pair_eq_one_or_two (a := p i) (b := p (i - 1)) with h | h <;> omega
  choose w hw using hd
  let s (i : Fin 5) := if i = 0 then Circumstances.x D else w i
  have hsp (i : Fin 5) : s i ∈ (K.row i).1 ∧ s i ≠ p i ∧ s i ≠ p (i - 1) := by
    by_cases hi : i = 0
    · subst i
      have hx : Circumstances.x D ∈ (K.row 0).1 := by
        rw [K.root, SubA2Frame.hTx_eq (Circumstances.labels D)]
        simp
      have hn (j : Fin 5) (hj : j ≠ 0) : Circumstances.x D ∉ (K.row j).1 := by
        intro hm
        exact hj (K.row_injective ((x_only_Tx D hm).trans K.root.symm))
      have hp4 : p (0 - 1) ∈ (K.row (0 - 1)).1 := (mem_inter.mp (hp (0 - 1))).1
      have hp1 : p 0 ∈ (K.row (0 + 1)).1 := (mem_inter.mp (hp 0)).2
      exact ⟨by simpa [s] using hx, by
        simp only [s, if_pos rfl]
        exact fun he => hn (0 + 1) (by decide) (he.symm ▸ hp1), by
        simp only [s, if_pos rfl]
        exact fun he => hn (0 - 1) (by decide) (he.symm ▸ hp4)⟩
    · simpa only [s, if_neg hi] using mem_filter.mp (hw i)
  have hsCode (i : Fin 5) : code K (s i) = {i} := by
    ext j
    simp only [code, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro ht
      by_contra hne
      have h := K.step_only i j (Ne.symm hne) ⟨s i, mem_inter.mpr ⟨(hsp i).1, ht⟩⟩
      have hlin := linear D (fun h => hne (K.row_injective h).symm)
      rcases h with hj | hj
      · have hpJ : p i ∈ (K.row j).1 := hj ▸ (mem_inter.mp (hp i)).2
        exact (hsp i).2.1 (card_le_one.mp hlin _ (mem_inter.mpr ⟨(hsp i).1, ht⟩)
          _ (mem_inter.mpr ⟨(mem_inter.mp (hp i)).1, hpJ⟩))
      · have hs := step_cancel hj
        have hpi : p j ∈ (K.row i).1 := hj ▸ (mem_inter.mp (hp j)).2
        have he := card_le_one.mp hlin _ (mem_inter.mpr ⟨(hsp i).1, ht⟩)
          _ (mem_inter.mpr ⟨hpi, (mem_inter.mp (hp j)).1⟩)
        exact (hsp i).2.2 (he.trans (congrArg p hs))
    · rintro rfl
      exact (hsp _).1
  have hsi : Function.Injective s := by
    intro i j he
    exact singleton_injective ((hsCode i).symm.trans (he.symm ▸ hsCode j))
  have hsep (i j : Fin 5) : p i ≠ s j := by
    intro he
    have hs : ({i, i + 1} : Finset (Fin 5)) = {j} :=
      (hpCode i).symm.trans (he.symm ▸ hsCode j)
    have h := congrArg Finset.card hs
    rw [card_pair (step_ne i), card_singleton] at h
    contradiction
  exact ⟨⟨⟨p, hpInj⟩, ⟨s, hsi⟩, hsep, hpCode, hsCode, by simp [s]⟩⟩

private theorem mem_row_iff {D : Circumstances} (K : Layout D) (v : V) (i : Fin 5) :
    v ∈ (K.row i).1 ↔ i ∈ code K v := by
  simp [code]

private theorem code_small {D : Circumstances} (K : Layout D) (P : Points K)
    {v : V} (h : ∀ j, v ≠ P.p j) : (code K v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hvi := (mem_row_iff K v i).mpr hi
  have hvj := (mem_row_iff K v j).mpr hj
  rcases K.step_only i j hne ⟨v, mem_inter.mpr ⟨hvi, hvj⟩⟩ with he | he
  · have heq : v = P.p i := by
      subst j
      have hpi (r : Fin 5) (hr : r ∈ ({i, i + 1} : Finset (Fin 5))) : P.p i ∈ (K.row r).1 :=
        (mem_row_iff K _ _).mpr ((P.p_code i).symm ▸ hr)
      exact card_le_one.mp (linear D (fun ht => hne (K.row_injective ht))) _
        (mem_inter.mpr ⟨hvi, hvj⟩) _
        (mem_inter.mpr ⟨hpi i (by simp), hpi (i + 1) (by simp)⟩)
    exact h i heq
  · have heq : v = P.p j := by
      subst i
      have hpj (r : Fin 5) (hr : r ∈ ({j, j + 1} : Finset (Fin 5))) : P.p j ∈ (K.row r).1 :=
        (mem_row_iff K _ _).mpr ((P.p_code j).symm ▸ hr)
      exact card_le_one.mp (linear D (fun ht => hne (K.row_injective ht))) _
        (mem_inter.mpr ⟨hvi, hvj⟩) _
        (mem_inter.mpr ⟨hpj (j + 1) (by simp), hpj j (by simp)⟩)
    exact h j heq

private theorem root_points {D : Circumstances} (K : Layout D) (P : Points K) :
    (K.row 0).1 = {P.p 0, P.p 4, P.s 0} := by
  have hp0 : P.p 0 ∈ (K.row 0).1 := by rw [mem_row_iff, P.p_code]; simp
  have hp4 : P.p 4 ∈ (K.row 0).1 := by rw [mem_row_iff, P.p_code]; decide
  have hs0 : P.s 0 ∈ (K.row 0).1 := by rw [mem_row_iff, P.s_code]; simp
  symm
  apply eq_of_subset_of_card_le (insert_subset hp0 (insert_subset hp4 (singleton_subset_iff.mpr hs0)))
  have hne : P.p 0 ≠ P.p 4 := fun h => (by decide : (0 : Fin 5) ≠ 4) (P.p.injective h)
  rw [card_insert_of_notMem (by simp [hne, P.sep 0 0]), card_pair (P.sep 4 0)]
  rw [K.root, SubA2Frame.hTx_eq (Circumstances.labels D)]
  have hx3 := (SubA2Frame.hw3x (Circumstances.labels D)).symm
  have hx4 := (SubA2Frame.hw4x (Circumstances.labels D)).symm
  simp [hx3, hx4, SubA2Frame.hw34 (Circumstances.labels D)]

private theorem extra_slot {D : Circumstances} (K : Layout D) (P : Points K)
    {v : V} (hp : ∀ j, v ≠ P.p j) (hs : ∀ j, v ≠ P.s j) :
    ∃ a : Fin 5, ∀ i : Fin 5, v ∈ (K.row i).1 ↔ i.val = a.val + 1 := by
  have hn : 0 ∉ code K v := by
    intro h
    have hv := (mem_row_iff K v 0).mpr h
    rw [root_points K P, mem_insert, mem_insert, mem_singleton] at hv
    exact hv.elim (hp 0) (fun h => h.elim (hp 4) (hs 0))
  have hcard := code_small K P hp
  by_cases he : (code K v).card = 0
  · have hz := card_eq_zero.mp he
    refine ⟨4, fun i => ?_⟩
    rw [mem_row_iff, hz]
    have hi := i.isLt
    change i ∈ (∅ : Finset (Fin 5)) ↔ i.val = 5
    simp [show i.val ≠ 5 by omega]
  · obtain ⟨i, hi⟩ := card_eq_one.mp (show (code K v).card = 1 by omega)
    have hi0 : i ≠ 0 := by
      intro h
      apply hn
      simp [hi, h]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi0 (Fin.ext e))
    refine ⟨⟨i.val - 1, by omega⟩, fun j => ?_⟩
    rw [mem_row_iff, hi, mem_singleton, Fin.ext_iff]
    change j.val = i.val ↔ j.val = i.val - 1 + 1
    omega

end C00NineProof_NineCyclePoints
end

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00NineProof_NormalizedCertificate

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

end C00NineProof_NormalizedCertificate
end

section
/- Positive intersection masks for the complementary five-cycle
case of the nine-block C00 goal. -/

open C00NineProof_NormalizedCertificate
open C00NineProof_NormalizedCertificate (block triples quads disjoint)

namespace C00NineProof_NineCycleCheck

private def points (extra9 extra10 : Fin 5) (r : Fin 5) : List Nat :=
  [r.val, (r.val + 4) % 5, if r = 0 then 11 else 4 + r.val] ++
    (if r.val = extra9.val + 1 then [9] else []) ++
    (if r.val = extra10.val + 1 then [10] else [])

private def cycle (a b : Fin 5) : List Block :=
  (List.finRange 5).map (fun r => block (points a b r))

private def compatible (a b : Block) : Bool :=
  (a.vertices &&& b.vertices != 0) && disjoint a.edges b.edges

private def eligibleRows (a b : Fin 5) : List (Block × Nat) :=
  let cells := cycle a b
  ((triples.map fun t => (t, 0)) ++ (quads.map fun t => (t, 1))).filter
    fun (t, _) => cells.all (compatible t)

private def groups : Nat → List (Block × Nat) → List (List (Block × Nat))
  | 0, _ => [[]]
  | n + 1, candidates =>
    candidates.flatMap fun a =>
      (groups n (candidates.filter fun b => compatible a.1 b.1)).map (a :: ·)

private theorem groups_complete {n : Nat} {candidates : List (Block × Nat)}
    {chosen : List (Block × Nat)} (hlen : chosen.length = n)
    (hmem : ∀ a ∈ chosen, a ∈ candidates)
    (hcompat : chosen.Pairwise fun a b => compatible a.1 b.1 = true) :
    chosen ∈ groups n candidates := by
  induction chosen generalizing n candidates with
  | nil =>
    simp only [List.length_nil] at hlen
    subst n
    simp [groups]
  | cons a tail ih =>
    subst n
    rw [List.length_cons, groups]
    refine List.mem_flatMap.mpr ⟨a, hmem a (by simp), List.mem_map.mpr ⟨tail, ?_, rfl⟩⟩
    exact ih rfl (fun b hb => List.mem_filter.mpr
      ⟨hmem b (by simp [hb]), (List.pairwise_cons.mp hcompat).1 b hb⟩)
      (List.pairwise_cons.mp hcompat).2

private def qCycle (a b : Fin 5) : Nat :=
  (if a = 4 then 0 else 1) + (if b = 4 then 0 else 1)

private def check (a b : Fin 5) : Bool :=
  (groups 4 (eligibleRows a b)).any fun rows =>
    decide (qCycle a b + (rows.map Prod.snd).sum ≤ 4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem closed : ∀ a b : Fin 5, check a b = false := by
  decide +kernel

theorem impossible (a b : Fin 5) (rows : List (Block × Nat))
    (hlen : rows.length = 4) (hrows : ∀ t ∈ rows, t ∈ eligibleRows a b)
    (hpa : rows.Pairwise fun t s => compatible t.1 s.1 = true)
    (hq : qCycle a b + (rows.map Prod.snd).sum ≤ 4) : False := by
  have he := groups_complete hlen hrows hpa
  have hh : check a b = true := List.any_eq_true.mpr ⟨rows, he, by simpa using hq⟩
  rw [closed a b] at hh
  contradiction

end C00NineProof_NineCycleCheck
end

section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00NineProof_NormalizedCertificate
open C00NineProof_NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00NineProof_MaskBridge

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

end C00NineProof_MaskBridge
end

section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00NineProof_NormalizedCertificate C00NineProof_MaskBridge
open C00NineProof_NormalizedCertificate (block linear_masks triples quads)

namespace C00NineProof_EncodedFamily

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

end C00NineProof_EncodedFamily
end

section
/- Label the cycle intersection points 0–4, its private points
5–8 and 11, and the two remaining points 9 and 10. -/

open Finset
open scoped Classical
open C00NineProof_NineCycleLayout C00NineProof_NineCyclePoints C00NineProof_LabelParts C00NineProof_EncodedFamily
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_NineCycleCheck (points)
open C00NineProof_NineCyclePoints (code mem_row_iff extra_slot)
open C00NineProof_LabelParts (Parts.pointEquiv)

namespace C00NineProof_NineCycleCoordinates

private def middle (i : Fin 3) : Fin 5 := ⟨i.val + 1, by omega⟩

private theorem middle_ne (i : Fin 3) : middle i ≠ 0 ∧ middle i ≠ 4 := by
  have hi := i.isLt
  constructor <;> (intro h; have := congrArg Fin.val h; simp [middle] at this; try omega)

private theorem middle_injective : Function.Injective middle := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp [middle] at he
  omega

private theorem contains_edge :
    ∀ a b i j : Fin 5, j.val ∈ points a b i ↔ i = j ∨ i = j + 1 := by
  decide +kernel

private theorem contains_middle :
    ∀ (a b i : Fin 5) (j : Fin 3), 5 + j.val ∈ points a b i ↔ i = middle j := by
  decide +kernel

private theorem contains_priv_four :
    ∀ a b i : Fin 5, 8 ∈ points a b i ↔ i = 4 := by
  decide +kernel

private theorem contains_first_extra :
    ∀ a b i : Fin 5, 9 ∈ points a b i ↔ i.val = a.val + 1 := by
  decide +kernel

private theorem contains_last_extra :
    ∀ a b i : Fin 5, 10 ∈ points a b i ↔ i.val = b.val + 1 := by
  decide +kernel

private theorem contains_x :
    ∀ a b i : Fin 5, 11 ∈ points a b i ↔ i = 0 := by
  decide +kernel

private theorem points_bounded :
    ∀ (a b i : Fin 5) (n : Nat), n ∈ points a b i → n < 12 := by
  intro a b i n h
  simp only [C00NineProof_NineCycleCheck.points, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl | rfl) | h) | h
  · exact i.isLt.trans (by decide)
  · exact (Nat.mod_lt _ (by decide)).trans (by decide)
  · split <;> omega
  · split at h <;> simp_all
  · split at h <;> simp_all

private structure Coordinates {D : Circumstances} (K : Layout D) where
  label : V ≃ Fin 12
  a : Fin 5
  b : Fin 5
  label_x : label (Circumstances.x D) = 11
  encoding : ∀ i, Encodes label.toEmbedding (points a b i) (K.row i).1

set_option maxHeartbeats 1700000 in
theorem extract (D : Circumstances) (K : Layout D) : Nonempty (Coordinates K) := by
  obtain ⟨P⟩ := C00NineProof_NineCyclePoints.points D K
  let A := (univ : Finset (Fin 5)).image P.p
  let B := (univ : Finset (Fin 5)).image P.s
  let rest := (univ : Finset V) \ (A ∪ B)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, he⟩ := mem_image.mp hb
    exact P.sep i j he.symm
  have hrest : rest.card = 2 := by
    rw [show rest = univ \ (A ∪ B) by rfl, card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint hd,
      show A.card = 5 by simp [A, card_image_of_injective _ P.p.injective],
      show B.card = 5 by simp [B, card_image_of_injective _ P.s.injective]]
    try decide
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp hrest
  have hu : u ∈ rest := by rw [he]; simp
  have hv : v ∈ rest := by rw [he]; simp
  have hp (z : V) (hz : z ∈ rest) (i : Fin 5) : z ≠ P.p i := by
    intro hin
    exact (mem_sdiff.mp hz).2 (mem_union_left B (mem_image.mpr ⟨i, mem_univ _, hin.symm⟩))
  have hs (z : V) (hz : z ∈ rest) (i : Fin 5) : z ≠ P.s i := by
    intro hin
    exact (mem_sdiff.mp hz).2 (mem_union_right A (mem_image.mpr ⟨i, mem_univ _, hin.symm⟩))
  obtain ⟨a, ha⟩ := extra_slot K P (hp u hu) (hs u hu)
  obtain ⟨b, hb⟩ := extra_slot K P (hp v hv) (hs v hv)
  let m (i : Fin 3) := P.s (middle i)
  let n (i : Fin 3) := ![P.s 4, u, v] i
  have hn : Function.Injective n := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals first
      | exact (hs u hu 4 h.symm).elim
      | exact (hs v hv 4 h.symm).elim
      | exact (hs u hu 4 h).elim
      | exact (hs v hv 4 h).elim
      | exact (huv h).elim
      | exact (huv h.symm).elim
  let parts : Parts V :=
    { W := P.p
      Y0 := ⟨m, P.s.injective.comp middle_injective⟩
      Y1 := ⟨n, hn⟩
      x := P.s 0
      sepWY0 := fun i j => P.sep i (middle j)
      sepWY1 := fun i j => by
        fin_cases j
        · exact P.sep i 4
        · exact (hp u hu i).symm
        · exact (hp v hv i).symm
      sepY := fun i j => by
        fin_cases j
        · exact fun h => (middle_ne i).2 (P.s.injective h)
        · exact (hs u hu (middle i)).symm
        · exact (hs v hv (middle i)).symm
      sepWx := fun i => P.sep i 0
      sepY0x := fun i h => (middle_ne i).1 (P.s.injective h)
      sepY1x := fun j => by
        fin_cases j
        · exact fun h => (by decide : (4 : Fin 5) ≠ 0) (P.s.injective h)
        · exact hs u hu 0
        · exact hs v hv 0 }
  let l := parts.label (show Fintype.card V = 12 by decide)
  have huCode (j : Fin 5) (z : V) :
      (l z).val ∈ points a b j ↔ z ∈ (K.row j).1 := by
    obtain ⟨role, rfl⟩ := (parts.pointEquiv (show Fintype.card V = 12 by decide)).surjective z
    rcases role with (i | i | i | i)
    · change (l (P.p i)).val ∈ points a b j ↔ P.p i ∈ (K.row j).1
      rw [show (l (P.p i)).val = i.val from parts.label_W _ i, contains_edge,
        mem_row_iff, P.p_code, mem_insert, mem_singleton]
    · change (l (m i)).val ∈ points a b j ↔ m i ∈ (K.row j).1
      rw [show (l (m i)).val = 5 + i.val from parts.label_Y0 _ i, contains_middle,
        show m i = P.s (middle i) by rfl, mem_row_iff, P.s_code, mem_singleton]
    · change (l (n i)).val ∈ points a b j ↔ n i ∈ (K.row j).1
      rw [show (l (n i)).val = 8 + i.val from parts.label_Y1 _ i]
      fin_cases i
      · change 8 ∈ points a b j ↔ P.s 4 ∈ (K.row j).1
        rw [contains_priv_four, mem_row_iff, P.s_code, mem_singleton]
      · exact (contains_first_extra a b j).trans (ha j).symm
      · exact (contains_last_extra a b j).trans (hb j).symm
    · change (l (P.s 0)).val ∈ points a b j ↔ P.s 0 ∈ (K.row j).1
      rw [show (l (P.s 0)).val = 11 from parts.label_x _, contains_x,
        mem_row_iff, P.s_code, mem_singleton]
  refine ⟨⟨l, a, b, ?_, fun i n => ?_⟩⟩
  · apply Fin.ext
    rw [← P.sx]
    exact parts.label_x _
  · constructor
    · intro hn
      obtain ⟨z, hz⟩ := l.surjective ⟨n, points_bounded a b i n hn⟩
      have hval := congrArg Fin.val hz
      exact ⟨z, (huCode i z).mp (hval.symm ▸ hn), hval⟩
    · rintro ⟨z, hz, rfl⟩
      exact (huCode i z).mpr hz

end C00NineProof_NineCycleCoordinates
end

section
/- Transfer four common neighbors to the finite cycle checker. -/

open Finset C00NineProof_EncodedFamily C00NineProof_NineCycleLayout C00NineProof_NineCycleCoordinates C00NineProof_NormalizedCertificate
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear large_max)
open C00NineProof_NormalizedCertificate (block disjoint triples quads fold_vertices_test)
open C00NineProof_NineCycleCheck (points compatible cycle eligibleRows qCycle)

namespace C00NineProof_NineCycleFinish

private theorem compatible_of_encoding {l : V ↪ Fin 12} {s t : Finset V}
    {a b : List Nat} (ha : Encodes l a s) (hb : Encodes l b t)
    (hl : (s ∩ t).card ≤ 1) (hne : (s ∩ t).Nonempty) :
    compatible (block a) (block b) = true := by
  obtain ⟨v, hv⟩ := hne
  have hvA := (ha (l v).val).mpr ⟨v, (mem_inter.mp hv).1, rfl⟩
  have hvB := (hb (l v).val).mpr ⟨v, (mem_inter.mp hv).2, rfl⟩
  have hbit (xs : List Nat) (hm : (l v).val ∈ xs) :
      (block xs).vertices.testBit (l v).val = true := by
    simp [block, fold_vertices_test, hm]
  have hm := mask_linear ha hb hl
  have hnotzero : (block a).vertices &&& (block b).vertices ≠ 0 := by
    intro he
    have h := congrArg (fun n : Nat => n.testBit (l v).val) he
    simp [Nat.testBit_and, hbit a hvA, hbit b hvB] at h
  simp [compatible, disjoint, hnotzero, hm]

private theorem card_of_encoding {l : V ↪ Fin 12} {s : Finset V} {xs : List Nat}
    (h : Encodes l xs s) (hn : xs.Nodup) : s.card = xs.length := by
  let e : V ↪ Nat := ⟨fun v => (l v).val, fun _ _ he => l.injective (Fin.ext he)⟩
  have hsets : s.map e = xs.toFinset := by
    ext n
    rw [List.mem_toFinset, h]
    exact mem_map
  have he := congrArg Finset.card hsets
  rwa [card_map, List.toFinset_card_of_nodup hn] at he

private theorem cycle_nodup : ∀ a b i : Fin 5, (points a b i).Nodup := by
  decide +kernel

private theorem cycle_quad_count :
    ∀ a b : Fin 5, (∀ i : Fin 5, (points a b i).length ≤ 4) →
      qCycle a b =
        ((List.finRange 5).map fun i => if (points a b i).length = 4 then 1 else 0).sum := by
  decide +kernel

private theorem count_quads (D : Circumstances) (L : List (Large D)) (hL : L.Nodup) :
    (L.map fun t => if t.1.card = 4 then 1 else 0).sum ≤
      ((Triples (Circumstances.M D)).filter (fun t => t.card = 4)).card := by
  let Q := L.filter (fun t => decide (t.1.card = 4))
  have hQ : Q.Nodup := hL.filter _
  have hcount : Q.length = (L.map fun t => if t.1.card = 4 then 1 else 0).sum := by
    change (L.filter _).length = _
    clear hL hQ
    induction L with
    | nil => rfl
    | cons h t ih =>
      by_cases he : h.1.card = 4 <;> simp [he, ih, Nat.add_comm]
  have hsubset : Q.toFinset.image Subtype.val ⊆
      (Triples (Circumstances.M D)).filter (fun t => t.card = 4) := by
    intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    have hu : U ∈ L.filter fun R => decide (R.1.card = 4) := List.mem_toFinset.mp hU
    exact mem_filter.mpr ⟨U.2, of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have hb := card_le_card hsubset
  rw [card_image_of_injective _ Subtype.val_injective, List.toFinset_card_of_nodup hQ, hcount] at hb
  exact hb

set_option maxHeartbeats 1400000 in
theorem impossible (D : Circumstances) (K : Layout D)
    (hq : ((Triples (Circumstances.M D)).filter (fun t => t.card = 4)).card ≤ 4) : False := by
  obtain ⟨C⟩ := C00NineProof_NineCycleCoordinates.extract D K
  let l := C.label.toEmbedding
  let shape (i : Fin 4) := enumerate l (K.outer i).1
  let cost (T : Large D) : Nat := if T.1.card = 4 then 1 else 0
  let inf (i : Fin 4) := (block (shape i), cost (K.outer i))
  let suf := (List.finRange 4).map inf
  have ho (i : Fin 4) : Encodes l (shape i) (K.outer i).1 := enumerate_encodes _ _
  have hex (i : Fin 4) : ∀ v ∈ (K.outer i).1, (l v).val < 11 := by
    intro v hv
    have hx := C.label_x
    have h := (l v).isLt
    by_contra! hn
    have hvx : v = Circumstances.x D :=
      C.label.injective (Fin.ext (by simpa [hx, l] using (show (l v).val = 11 by omega)))
    exact (K.separate 0 i) ((C00NineProof_NineCyclePoints.x_only_Tx D (hvx ▸ hv)).trans K.root.symm).symm
  have hmem (i : Fin 4) : inf i ∈ eligibleRows C.a C.b := by
    apply List.mem_filter.mpr
    constructor
    · have hmin := (mem_filter.mp (K.outer i).2).2
      have hmax := large_max D (K.outer i)
      by_cases h : (K.outer i).1.card = 4
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨_, quad_of_encoding (ho i) h (hex i), by simp [inf, cost, h]⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨_, triple_of_encoding (ho i) (by omega) (hex i), by simp [inf, cost, h]⟩))
    · apply List.all_eq_true.mpr
      intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact compatible_of_encoding (ho i) (C.encoding j)
        (linear D (K.separate j i).symm) (K.outer_hit i j)
  have hpa : suf.Pairwise fun a b => compatible a.1 b.1 = true := by
    rw [show suf = (List.finRange 4).map inf by rfl, List.pairwise_map]
    apply (List.pairwise_lt_finRange 4).imp
    intro i j h
    exact compatible_of_encoding (ho i) (ho j) (linear D (fun he => h.ne (K.outer_injective he)))
      (K.outer_clique i j h.ne)
  let L := (List.finRange 5).map K.row ++ (List.finRange 4).map K.outer
  have hN : L.Nodup := by
    rw [show L = _ by rfl, List.nodup_append]
    refine ⟨(List.nodup_finRange 5).map K.row_injective, (List.nodup_finRange 4).map K.outer_injective, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact K.separate i j
  have hrow (i : Fin 5) : (K.row i).1.card = (points C.a C.b i).length :=
    card_of_encoding (C.encoding i) (cycle_nodup _ _ _)
  have hqC : qCycle C.a C.b = ((List.finRange 5).map (fun i => cost (K.row i))).sum := by
    rw [cycle_quad_count C.a C.b (fun i => (hrow i).symm ▸ large_max D (K.row i))]
    congr 1
    exact List.map_congr_left (by intro i _; simp only [cost, hrow])
  have hqS : qCycle C.a C.b + (suf.map Prod.snd).sum ≤ 4 := by
    have he := (count_quads D L hN).trans hq
    simpa only [L, List.map_append, List.sum_append, List.map_map, Function.comp_def, hqC, suf, inf] using he
  exact C00NineProof_NineCycleCheck.impossible C.a C.b suf (by simp [suf])
    (fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact hmem i)
    hpa hqS

end C00NineProof_NineCycleFinish
end

section
/- Enumerate the shared vertices of seven pairwise intersecting rows.
Each column contributes the pairs of rows that meet at that vertex. -/

open Finset

namespace C00NineProof_CliqueColumns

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

end C00NineProof_CliqueColumns
end

section
/- Check the possible pair graphs of an eight-block core with four quads.
The frame budget leaves exactly one additional large block, a triple. -/

open Finset C00NineProof_CliqueColumns C00NineProof_NormalizedCertificate
open C00NineProof_NormalizedCertificate (block triples allPairs disjoint unionEdges)

namespace C00NineProof_EightQuadFourCheck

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

end C00NineProof_EightQuadFourCheck
end

section
/- Check an encoded pair assignment and its remaining degree potential. -/

open Finset C00NineProof_NormalizedCertificate
open C00NineProof_EightQuadFourCheck (pairs pairDegree)
open C00NineProof_NormalizedCertificate (disjoint)

namespace C00NineProof_EightPotentialKernel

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

end C00NineProof_EightPotentialKernel
end

section
/- Shared points of a seven-block intersection clique realize exactly
one column for every pair of rows. -/

open Finset
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear large_max same_point_capacity)
open C00NineProof_CliqueColumns (Row Column edges allEdges realizes)

namespace C00NineProof_CliqueColumnTransport

variable {D : Circumstances}

private def column (row : Row → Large D) (v : V) : Column := univ.filter fun i => v ∈ (row i).1

private def shared (row : Row → Large D) : Finset V :=
  univ.filter fun v => 2 ≤ (column row v).card

private theorem mem_column {row : Row → Large D} {v : V} {i : Row} :
    i ∈ column row v ↔ v ∈ (row i).1 := by
  simp [column]

private theorem mem_edges {row : Row → Large D} {v : V} {e : Row × Row} :
    e ∈ edges (column row v) ↔
      v ∈ (row e.1).1 ∧ v ∈ (row e.2).1 ∧ e.1 < e.2 := by
  simp [edges, mem_column, and_assoc]

private theorem distinct_rows {row : Row → Large D} (hr : Function.Injective row)
    {u v : V} (hu : u ∈ shared row) (he : column row u = column row v) : u = v := by
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq (mem_filter.mp hu).2
  obtain ⟨i, j, hij, hEq⟩ := card_eq_two.mp hcard
  have hi : i ∈ column row u := hP (by rw [hEq]; simp)
  have hj : j ∈ column row u := hP (by rw [hEq]; simp)
  exact card_le_one.mp (linear D (fun h => hij (hr h))) _
    (mem_inter.mpr ⟨mem_column.mp hi, mem_column.mp hj⟩) _
    (mem_inter.mpr ⟨mem_column.mp (he ▸ hi), mem_column.mp (he ▸ hj)⟩)

private noncomputable def columns (row : Row → Large D) : List Column :=
  (shared row).toList.map (column row)

theorem columns_nodup (row : Row → Large D) (hr : Function.Injective row) :
    (columns row).Nodup := by
  exact (nodup_toList _).map_on (fun u hu v _ h => distinct_rows hr (mem_toList.mp hu) h)

set_option maxHeartbeats 900000 in
theorem columns_realize (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty) : realizes (columns row) allEdges := by
  constructor
  · intro e he
    have helt : e.1 < e.2 := (mem_filter.mp he).2
    obtain ⟨v, hv⟩ := hClique e.1 e.2 (ne_of_lt helt)
    have hvEdge : e ∈ edges (column row v) :=
      mem_edges.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hv).2, helt⟩
    have hvShared : v ∈ shared row := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have h := card_le_card (insert_subset (mem_column.mpr (mem_inter.mp hv).1)
        (singleton_subset_iff.mpr (mem_column.mpr (mem_inter.mp hv).2)))
      rw [card_pair (ne_of_lt helt)] at h
      exact h
    let W := C00NineProof_CliqueColumns.witnesses (columns row) e
    have hIn : column row v ∈ W :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v, mem_toList.mpr hvShared, rfl⟩, by simp [hvEdge]⟩
    have hW (c : Column) (hc : c ∈ W) : c = column row v := by
      obtain ⟨hc', hcc⟩ := List.mem_filter.mp hc
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨h1, h2, _⟩ := mem_edges.mp (of_decide_eq_true hcc)
      have he := card_le_one.mp (linear D (fun h => ne_of_lt helt (hr h))) _
        (mem_inter.mpr ⟨h1, h2⟩) _ hv
      exact congrArg (column row) he
    have hN : W.Nodup := (columns_nodup row hr).filter _
    have hperm : W.Perm [column row v] :=
      (List.perm_ext_iff_of_nodup hN (by simp)).mpr fun c => by
        rw [List.mem_singleton]
        exact ⟨hW c, fun he => he.symm ▸ hIn⟩
    obtain ⟨w, hW'⟩ := List.length_eq_one_iff.mp (hperm.length_eq.trans rfl)
    have he : w = column row v := hW w (by rw [hW']; simp)
    exact ⟨column row v, hW'.trans (congrArg List.singleton he)⟩
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (mem_filter.mp (mem_toList.mp hv)).2
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hcard
    have hi := mem_column.mp (hS (by rw [he]; simp : i ∈ S))
    have hj := mem_column.mp (hS (by rw [he]; simp : j ∈ S))
    constructor
    · rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨(i, j), mem_edges.mpr ⟨hi, hj, h⟩⟩
      · exact ⟨(j, i), mem_edges.mpr ⟨hj, hi, h⟩⟩
    · intro e he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_edges.mp he).2.2⟩

set_option maxHeartbeats 900000 in
theorem column_max_four (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty) (v : V) :
    (column row v).card ≤ 4 := by
  let C := column row v
  by_cases hf : C = univ
  · have hR : (C.image row).card = 7 := by rw [card_image_of_injective _ hr, hf, card_univ, Fintype.card_fin]
    have hb : 2 * (C.image row).card ≤ 11 := same_point_capacity D (fun T hT => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
      exact mem_column.mp hi)
    omega
  · have hex : ∃ i, i ∉ C := by
      by_contra hn
      apply hf
      ext i
      exact ⟨fun _ => mem_univ _, fun _ => Classical.not_not.mp (fun h => hn ⟨i, h⟩)⟩
    obtain ⟨i, hi⟩ := hex
    have hi' : v ∉ (row i).1 := fun h => hi (mem_column.mpr h)
    let Isects (j : Row) := (row i).1 ∩ (row j).1
    have hsep : (C : Set Row).PairwiseDisjoint Isects := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      have he := card_le_one.mp (linear D (fun h => hab (hr h))) _
        (mem_inter.mpr ⟨(mem_inter.mp hza).2, (mem_inter.mp hzb).2⟩) _
        (mem_inter.mpr ⟨mem_column.mp ha, mem_column.mp hb⟩)
      exact hi' (he ▸ (mem_inter.mp hza).1)
    have hsum : C.card ≤ ∑ j ∈ C, (Isects j).card := by
      calc
        _ = ∑ _j ∈ C, 1 := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
          exact card_pos.mpr (hClique i j hne)
    calc
      _ ≤ (C.biUnion Isects).card := by rwa [card_biUnion hsep]
      _ ≤ (row i).1.card := card_le_card (fun z hz => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hz
        exact (mem_inter.mp hj).1)
      _ ≤ 4 := large_max D (row i)

end C00NineProof_CliqueColumnTransport
end

section
/- A point is shared by the clique rows or it belongs to at most
one of them. Count both kinds to bound the subsequent labeling. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (large_max)
open C00NineProof_CliqueColumnTransport (mem_column)

namespace C00NineProof_CliquePointBudget

variable {D : Circumstances}

private def privatePoints (row : Row → Large D) (i : Row) : Finset V :=
  (row i).1 \ shared row

private theorem common_shared (row : Row → Large D) {i j : Row} (hij : i ≠ j)
    {v : V} (hi : v ∈ (row i).1) (hj : v ∈ (row j).1) : v ∈ shared row := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hsub : ({i, j} : Finset Row) ⊆ column row v :=
    insert_subset (mem_column.mpr hi) (singleton_subset_iff.mpr (mem_column.mpr hj))
  have h := card_le_card hsub
  rw [card_pair hij] at h
  exact h

theorem private_disjoint (row : Row → Large D) {i j : Row} (hij : i ≠ j) :
    Disjoint (privatePoints row i) (privatePoints row j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact (mem_sdiff.mp hi).2 (common_shared row hij (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)

private theorem countRow_eq (row : Row → Large D) (i : Row) :
    countRow i (columns row) = ((shared row) ∩ (row i).1).card := by
  unfold countRow columns
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  congr 1
  ext v
  simp [mem_column]

theorem row_bound (row : Row → Large D) (i : Row) :
    countRow i (columns row) ≤ 4 := by
  rw [countRow_eq]
  exact (card_le_card inter_subset_right).trans (large_max D (row i))

private theorem private_card (row : Row → Large D) (i : Row) :
    (privatePoints row i).card + countRow i (columns row) = (row i).1.card := by
  rw [countRow_eq, inter_comm]
  have h : privatePoints row i = (row i).1 \ ((row i).1 ∩ shared row) := by
    ext v
    simp [privatePoints]
  rw [h]
  exact card_sdiff_add_card_eq_card inter_subset_left

theorem actualPoints_le_eleven (row : Row → Large D) (x : V) (havoid : ∀ i, x ∉ (row i).1) :
    (columns row).length + ∑ i : Row, (privatePoints row i).card ≤ 11 := by
  let P := (univ : Finset Row).biUnion (privatePoints row)
  have hd : Disjoint (shared row) P := by
    apply disjoint_left.mpr
    intro v hv hp
    obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp hp
    exact (mem_sdiff.mp hv').2 hv
  have hU : shared row ∪ P ⊆ (univ : Finset V).erase x := by
    intro v hv
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro hvx
    subst v
    rcases mem_union.mp hv with hs | hp
    · have hempty : column row x = ∅ := by
        ext i
        simp [mem_column, havoid i]
      have h2 := (mem_filter.mp hs).2
      rw [hempty, card_empty] at h2
      omega
    · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hp
      exact havoid i (mem_sdiff.mp hx).1
  have hpc : P.card = ∑ i : Row, (privatePoints row i).card :=
    card_biUnion (fun i _ j _ hij => private_disjoint row hij)
  have htot := card_le_card hU
  rw [card_union_of_disjoint hd, hpc, card_erase_of_mem (mem_univ x), card_univ] at htot
  have hV : Fintype.card V = 12 := by decide
  rw [hV] at htot
  rw [columns, List.length_map, length_toList]
  exact htot

theorem points_le_eleven (row : Row → Large D) (x : V) (havoid : ∀ i, x ∉ (row i).1) :
    (columns row).length + missingPrivatePoints (columns row) ≤ 11 := by
  have htot := actualPoints_le_eleven row x havoid
  have hmins : missingPrivatePoints (columns row) ≤ ∑ i : Row, (privatePoints row i).card := by
    unfold missingPrivatePoints
    rw [← List.sum_toFinset _ (List.nodup_finRange _)]
    simp only [List.toFinset_finRange]
    exact sum_le_sum fun i _ => by
      have hsize := (mem_filter.mp (row i).2).2
      have hp := private_card row i
      omega
  omega

end C00NineProof_CliquePointBudget
end

section
/- Order the seven rows so that the largest shared column is the
initial column of the finite enumeration. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport C00NineProof_CliquePointBudget
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.frame Circumstances.core
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_CliqueColumnTransport (mem_column)
open C00NineProof_CliqueColumns (peel row_count_perm)
open C00NineProof_CliquePointBudget (countRow_eq)
open C00NineProof_EightCliques (large_max)
open private suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00NineProof_CliqueRoot

variable {D : Circumstances}

private theorem perm_column (C R : Column) (h : C.card = R.card) :
    ∃ e : Row ≃ Row, ∀ i : Row, e i ∈ C ↔ i ∈ R := by
  let hin : R ≃ C := Finset.equivOfCardEq h.symm
  have hc : Rᶜ.card = Cᶜ.card := by rw [card_compl, card_compl, h]
  let hout : (Rᶜ : Column) ≃ (Cᶜ : Column) := Finset.equivOfCardEq hc
  let es : ({i : Row // i ∈ R} ⊕ {i : Row // i ∉ R}) ≃
      ({i : Row // i ∈ C} ⊕ {i : Row // i ∉ C}) :=
    Equiv.sumCongr hin ((Equiv.subtypeEquivRight (fun _ => mem_compl.symm)).trans
      (hout.trans (Equiv.subtypeEquivRight (fun _ => mem_compl))))
  let er := Equiv.sumCompl (· ∈ R)
  let ec := Equiv.sumCompl (· ∈ C)
  let e := er.symm.trans (es.trans ec)
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i ∈ R
  · have hx : er.symm i = Sum.inl ⟨i, hi⟩ := er.symm_apply_eq.mpr rfl
    have hm : e i ∈ C := by
      change ec (es (er.symm i)) ∈ C
      rw [hx]
      exact (hin ⟨i, hi⟩).2
    simp [hi, hm]
  · have hx : er.symm i = Sum.inr ⟨i, hi⟩ := er.symm_apply_eq.mpr rfl
    have hm : e i ∉ C := by
      change ec (es (er.symm i)) ∉ C
      rw [hx]
      exact mem_compl.mp (hout ⟨i, mem_compl.mpr hi⟩).2
    simp [hi, hm]

private theorem root_card {d : Nat} (h2 : 2 ≤ d) (h4 : d ≤ 4) : (root d).card = d := by
  have h : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl | rfl | rfl <;> decide

set_option maxHeartbeats 1200000 in
theorem canonical (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j : Row, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty)
    (x : V) (hx : ∀ i, x ∉ (row i).1) (hm : 8 ≤ (Triples (Circumstances.M D)).card) :
    ∃ e : Row ≃ Row, ∃ d : Nat, 2 ≤ d ∧ d ≤ 4 ∧
      ∃ ys ∈ sharedLayouts d, ys.Perm (columns (row ∘ e)) := by
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) (fun v => (column row v).card)
    (show (univ : Finset V).Nonempty by simp)
  let d := (column row v).card
  obtain ⟨w, hw⟩ := hClique 0 1 (by decide)
  have hwc : 2 ≤ (column row w).card := by
    have hsub : ({0, 1} : Finset Row) ⊆ column row w :=
      insert_subset (mem_column.mpr (mem_inter.mp hw).1)
        (singleton_subset_iff.mpr (mem_column.mpr (mem_inter.mp hw).2))
    have hle := card_le_card hsub
    rw [card_pair (by decide : (0 : Row) ≠ 1)] at hle
    exact hle
  have h2 : 2 ≤ d := hwc.trans (hv w (mem_univ w))
  have h4 : d ≤ 4 := column_max_four row hr hClique v
  obtain ⟨e, he⟩ := perm_column (column row v) (root d) (root_card h2 h4).symm
  let rr := row ∘ e
  have hinj : Function.Injective rr := hr.comp e.injective
  have hrr (i j : Row) (hne : i ≠ j) : ((rr i).1 ∩ (rr j).1).Nonempty :=
    hClique _ _ (fun h => hne (e.injective h))
  have hcard (u : V) : (column rr u).card = (column row u).card := by
    apply card_bij (fun i _ => e i)
    · intro i hi
      have hx := (mem_column (row := rr)).mp hi
      exact (mem_column (row := row)).mpr hx
    · intro i _ j _ h
      exact e.injective h
    · intro j hj
      exact ⟨e.symm j, mem_column.mpr (show u ∈ (row (e (e.symm j))).1 by simpa using mem_column.mp hj),
        e.apply_symm_apply j⟩
  have hre : column rr v = root d := by
    ext i
    have hu : i ∈ column rr v ↔ e i ∈ column row v :=
      (mem_column (row := rr)).trans (mem_column (row := row)).symm
    exact hu.trans (he i)
  have hM : root d ∈ columns rr := by
    refine List.mem_map.mpr ⟨v, mem_toList.mpr (mem_filter.mpr ⟨mem_univ v, ?_⟩), hre⟩
    rw [hcard]
    exact h2
  let A := columns rr
  let todo := A.erase (root d)
  have hn := columns_nodup rr hinj
  have hreal := columns_realize rr hinj hrr
  have hEn : (edges (root d)).Nonempty := (hreal.2 _ hM).1
  obtain ⟨k, hk⟩ := hEn
  obtain ⟨c, hcm, hce, hsub, hnext⟩ := peel hn hreal ((hreal.2 _ hM).2 hk)
  have hc : c = root d := by
    obtain ⟨z, hz⟩ := hreal.1 k ((hreal.2 _ hM).2 hk)
    have h1 : c ∈ witnesses A k := List.mem_filter.mpr ⟨hcm, decide_eq_true hce⟩
    have h2 : root d ∈ witnesses A k := List.mem_filter.mpr ⟨hM, decide_eq_true hk⟩
    rw [hz] at h1 h2
    exact (List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm
  have hperm : (todo ++ [root d]).Perm A :=
    (List.perm_append_singleton _ _).trans (List.perm_cons_erase hM).symm
  have hBudget := points_le_eleven rr x (fun i => hx (e i))
  have hlen : todo.length ≤ 10 := by
    rw [show todo = A.erase (root d) from rfl, List.length_erase_of_mem hM]
    have hLen : A.length ≤ 11 := by
      change A.length + _ ≤ 11 at hBudget
      omega
    omega
  have hmax (c : Column) (hcm : c ∈ todo) : c.card ≤ d := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hcm)
    rw [hcard]
    exact hv u (mem_univ u)
  have hcount (i : Row) : countRow i (todo ++ [root d]) ≤ 4 :=
    (row_count_perm hperm i).trans_le (row_bound rr i)
  have hpoints : (todo ++ [root d]).length + missingPrivatePoints (todo ++ [root d]) ≤ 11 := by
    rw [hperm.length_eq]
    simpa only [missingPrivatePoints, row_count_perm hperm] using hBudget
  let Q := (Triples (Circumstances.M D)).filter fun b => b.card = 4
  let picked := (univ : Finset Row).filter fun i => countRow i A = 4
  have hquad : Q.card ≤ 4 := by
    have h := (suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)).2.1
    change 2 * (Triples (Circumstances.M D)).card + 3 * Q.card ≤ 30 at h
    omega
  have hImg : picked.image (fun i => (rr i).1) ⊆ Q := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
    have hshare : countRow i (columns rr) = 4 := (mem_filter.mp hi).2
    rw [countRow_eq] at hshare
    have hle : ((shared rr) ∩ (rr i).1).card ≤ (rr i).1.card := card_le_card inter_subset_right
    have hmax := large_max D (rr i)
    exact mem_filter.mpr ⟨(rr i).2, by omega⟩
  have hcountQ : sharedQuadCount (todo ++ [root d]) ≤ 4 := by
    unfold sharedQuadCount
    simp only [row_count_perm hperm]
    change picked.card ≤ 4
    rw [← card_image_of_injective picked (Subtype.val_injective.comp hinj)]
    exact (card_le_card hImg).trans hquad
  obtain ⟨ys, hy, hys⟩ := sharedLayouts_complete ((List.erase_sublist).nodup hn) hlen (hc ▸ hnext)
    hmax hcount hpoints hcountQ
  exact ⟨e, d, h2, h4, ys, hy, hys.trans hperm⟩

end C00NineProof_CliqueRoot
end

section
/- Verify the shared clique layouts using seven-bit column masks. -/

open Finset C00NineProof_CliqueColumns
open C00NineProof_CliqueColumns (edgeList)

namespace C00NineProof_CliquePackedShared

private def code (c : Column) : Nat := ∑ i ∈ c, 2 ^ i.val

private theorem code_bit (c : Column) (i : Nat) :
    (code c).testBit i = true ↔ ∃ j ∈ c, j.val = i := by
  let f : Row ↪ Nat := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  have h : code c = ∑ j ∈ c.map f, 2 ^ j := by simp [code, f] <;> rfl
  rw [h, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow, mem_map]
  rfl

private theorem code_row_bit (c : Column) (i : Row) :
    (code c).testBit i.val = true ↔ i ∈ c := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := (code_bit c i.val).mp h
    exact Fin.ext he ▸ hj
  · intro hi
    exact (code_bit c i.val).mpr ⟨i, hi, rfl⟩

private theorem code_bound (c : Column) : code c < 128 := by
  change code c < 2 ^ 7
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨j, _, he⟩ := (code_bit c i).mp hb
  have hj := j.isLt
  omega

theorem code_injective : Function.Injective code := by
  intro a b e
  ext i
  rw [← code_row_bit, ← code_row_bit, e]

private def hit (mask : Nat) (e : Edge) : Bool :=
  mask.testBit e.1.val && mask.testBit e.2.val && decide (e.1 < e.2)

private theorem hit_code (c : Column) (e : Edge) :
    hit (code c) e = true ↔ e ∈ edges c := by
  simp [hit, code_row_bit, edges, and_assoc]

private def pop (mask : Nat) : Nat :=
  ((List.finRange 7).filter fun i => mask.testBit i.val).length

private theorem pop_code (c : Column) : pop (code c) = c.card := by
  unfold pop
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  congr 1
  ext i
  simp [code_row_bit]

private def count (rows : List Nat) (i : Row) : Nat :=
  (rows.filter fun r => r.testBit i.val).length

private theorem count_code (cols : List Column) (i : Row) :
    count (cols.map code) i = countRow i cols := by
  unfold count countRow
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, code_row_bit, decide_eq_true_eq]

private def within (rows : List Nat) : Bool :=
  (List.finRange 7).all fun i => decide (count rows i ≤ 4)

private theorem within_code (cols : List Column) :
    within (cols.map code) = withinRowBounds cols := by
  unfold within withinRowBounds
  simp only [count_code]

private def fit (mask : Nat) (rem : List Edge) : Bool :=
  edgeList.all fun e => !hit mask e || rem.contains e

private theorem fit_code (c : Column) (rem : List Edge) (h : edges c ⊆ rem.toFinset) :
    fit (code c) rem = true := by
  apply List.all_eq_true.mpr
  intro e _
  by_cases hm : e ∈ edges c
  · have hHit := (hit_code c e).mpr hm
    simpa [hHit] using List.mem_toFinset.mp (h hm)
  · have hHit : hit (code c) e = false := Bool.eq_false_iff.mpr (fun he => hm ((hit_code c e).mp he))
    simp [hHit]

private def packedCandidates (d : Nat) (e : Edge) : List Nat :=
  (List.range 128).filter fun c => decide (pop c ≤ d) && hit c e

private theorem candidate_code (d : Nat) (e : Edge) (c : Column) (h : c ∈ candidates d e) :
    code c ∈ packedCandidates d e := by
  obtain ⟨_, hc⟩ := List.mem_filter.mp h
  have hc' : c.card ≤ d ∧ e ∈ edges c := of_decide_eq_true hc
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (code_bound c),
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by rw [pop_code]; exact hc'.1), (hit_code c e).mpr hc'.2⟩⟩

private def packedLayouts (d : Nat) : Nat → List Nat → List Edge → List (List Nat)
  | _, chosen, [] => [chosen]
  | 0, _, _ :: _ => []
  | n + 1, chosen, e :: rest =>
    (packedCandidates d e).flatMap fun c =>
      if fit c (e :: rest) && within (c :: chosen) then
        packedLayouts d n (c :: chosen) ((e :: rest).filter fun a => !hit c a)
      else []

set_option maxHeartbeats 950000 in
private theorem map_into_layouts (d n : Nat) (chosen : List Column) (rem : List Edge)
    (cols : List Column) (h : cols ∈ layouts d n chosen rem) :
    cols.map code ∈ packedLayouts d n (chosen.map code) rem := by
  induction n generalizing chosen rem with
  | zero =>
    cases rem with
    | nil =>
      have he : cols = chosen := by simpa [layouts] using h
      subst cols
      simp [packedLayouts]
    | cons e es => simp [layouts] at h
  | succ n ih =>
    cases rem with
    | nil =>
      have he : cols = chosen := by simpa [layouts] using h
      subst cols
      simp [packedLayouts]
    | cons e rest =>
      rw [layouts] at h
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      split at h
      next hp =>
        have hfilter : ((e :: rest).filter fun a => !hit (code c) a) =
            (e :: rest).filter (fun a => decide (a ∉ edges c)) := by
          apply List.filter_congr
          intro a _
          apply Bool.eq_iff_iff.mpr
          rw [Bool.not_eq_true', ← Bool.not_eq_true, hit_code, decide_eq_true_eq]
        have hWithin : within (code c :: chosen.map code) = true := by
          rw [← List.map_cons, within_code]
          exact hp.2
        rw [packedLayouts]
        refine List.mem_flatMap.mpr ⟨code c, candidate_code d e c hc, ?_⟩
        simp only [fit_code c _ hp.1, hWithin, Bool.and_self, if_true, hfilter]
        exact ih (c :: chosen) _ h
      next => simp at h

private def missing (rows : List Nat) : Nat :=
  ((List.finRange 7).map fun i => 3 - count rows i).sum

private def sharedQuads (rows : List Nat) : Nat :=
  ((List.finRange 7).filter fun i => count rows i == 4).length

private theorem sharedQuads_code (cols : List Column) :
    sharedQuads (cols.map code) = sharedQuadCount cols := by
  unfold sharedQuads sharedQuadCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  congr 1
  ext i
  simp [count_code]

private def search (d : Nat) (first : Nat) (rem : List Edge) : List (List Nat) :=
  (packedLayouts d 10 [first] rem).filter fun cols =>
    decide (cols.length + missing cols ≤ 11 ∧ sharedQuads cols ≤ 4)

theorem search_complete {d : Nat} {cols : List Column} (h : cols ∈ sharedLayouts d) :
    cols.map code ∈ search d (code (root d)) (edgeList.filter fun e => e ∉ edges (root d)) := by
  obtain ⟨hl, hb⟩ := List.mem_filter.mp h
  have hp := map_into_layouts d 10 [root d] _ cols hl
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  simp only [List.length_map, sharedQuads_code, missing, missingPrivatePoints, count_code, decide_eq_true_eq] at hb ⊢
  exact of_decide_eq_true hb

end C00NineProof_CliquePackedShared
end

section
/- The shared column patterns have three representatives up to row relabeling. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_CliqueColumnTransport (mem_column)
open C00NineProof_CliqueColumns (edgeList)

namespace C00NineProof_EightCanonicalColumns

private def templates : List (List Column) := [
  [{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {0, 5, 6}],
  [{0, 3}, {1, 4}, {2, 3, 4}, {2, 5}, {1, 3, 5}, {0, 4, 5}, {0, 1, 2, 6}, {3, 6}, {4, 6}, {5, 6}],
  [{0, 1, 4}, {2, 3, 4}, {0, 2, 5}, {1, 3, 5}, {4, 5}, {1, 2, 6}, {0, 3, 6}, {4, 6}, {5, 6}]
]

private def table : List (List Column × Array Row) := [
  ([{2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 2, 3, 4, 5, 6]),
  ([{2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 2, 3, 5, 4, 6]),
  ([{2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 2, 3, 4, 6, 5]),
  ([{2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 2, 3, 5, 6, 4]),
  ([{2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 2, 3, 6, 4, 5]),
  ([{2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 2, 3, 6, 5, 4]),
  ([{3, 4}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 4}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 6, 2, 3]),
  ([{3, 4}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 4}, {1, 3}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 5, 6, 2, 3]),
  ([{3, 4}, {2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 4}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 6, 3, 2]),
  ([{3, 4}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 4}, {1, 3}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 5, 6, 3, 2]),
  ([{3, 4}, {2, 5, 6}, {2, 4}, {2, 3}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 5, 6, 2, 3]),
  ([{3, 4}, {2, 5, 6}, {2, 4}, {2, 3}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 5, 6, 3, 2]),
  ([{3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 5}, {1, 4, 6}, {1, 3}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 5, 2, 6, 3]),
  ([{3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 5}, {0, 4, 6}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 2, 6, 3]),
  ([{3, 5}, {2, 5}, {2, 4, 6}, {2, 3}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 5, 2, 6, 3]),
  ([{3, 5}, {2, 5}, {2, 4, 6}, {2, 3}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 5, 3, 6, 2]),
  ([{3, 5}, {2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 5}, {0, 4, 6}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 3, 6, 2]),
  ([{3, 5}, {2, 5, 6}, {2, 3, 4}, {1, 5}, {1, 4, 6}, {1, 3}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 5, 3, 6, 2]),
  ([{3, 5}, {3, 4, 6}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 5}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 6, 1, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 4, 5}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 3, 5, 4]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 4, 5}, {1, 6}, {1, 5}, {1, 4}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 6, 1, 2, 3, 5, 4]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 5}, {2, 4}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 6, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 5}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 6, 2, 3, 5, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 4, 5}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 5}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 6, 1, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 5, 3, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 6}, {1, 5}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 6, 1, 2, 5, 3, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 5}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 6, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 5}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 6, 2, 5, 3, 4]),
  ([{3, 6}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 6}, {0, 4, 5}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 2, 3, 6]),
  ([{3, 6}, {2, 4, 6}, {2, 3, 5}, {1, 6}, {1, 4, 5}, {1, 3}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 5, 2, 3, 6]),
  ([{3, 6}, {2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 6}, {0, 4, 5}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 3, 2, 6]),
  ([{3, 6}, {2, 5, 6}, {2, 3, 4}, {1, 6}, {1, 4, 5}, {1, 3}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 5, 3, 2, 6]),
  ([{3, 6}, {2, 6}, {2, 4, 5}, {2, 3}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 5, 2, 3, 6]),
  ([{3, 6}, {2, 6}, {2, 4, 5}, {2, 3}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 5, 3, 2, 6]),
  ([{3, 6}, {3, 4, 5}, {2, 5}, {2, 4, 6}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 5}, {1, 4}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 6, 1, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5, 6}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 4, 3, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 5}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 6, 1, 2, 4, 3, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 6}, {2, 5}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 6, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 6}, {2, 5}, {2, 4}, {1, 5, 6}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 6, 2, 4, 3, 5]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 2, 6, 4, 5, 3]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 4, 5}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 2, 6, 3, 5, 4]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5, 6}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 2, 6, 5, 4, 3]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 2, 6, 5, 3, 4]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5}, {1, 4, 6}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 2, 6, 3, 4, 5]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5, 6}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 2, 6, 4, 3, 5]),
  ([{4, 5}, {2, 4, 6}, {2, 3, 5}, {1, 5}, {1, 4}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 2, 5, 6, 3]),
  ([{4, 5}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 5}, {0, 4}, {0, 3, 6}, {0, 1, 2}], #[4, 0, 1, 2, 5, 6, 3]),
  ([{4, 5}, {2, 5}, {2, 4}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 2, 5, 6, 3]),
  ([{4, 5}, {2, 5}, {2, 4}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 2, 6, 5, 3]),
  ([{4, 5}, {2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 5}, {0, 4}, {0, 3, 6}, {0, 1, 2}], #[4, 0, 1, 2, 6, 5, 3]),
  ([{4, 5}, {2, 5, 6}, {2, 3, 4}, {1, 5}, {1, 4}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 2, 6, 5, 3]),
  ([{4, 6}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 6}, {0, 4}, {0, 3, 5}, {0, 1, 2}], #[4, 0, 1, 2, 5, 3, 6]),
  ([{4, 6}, {2, 4, 5}, {2, 3, 6}, {1, 6}, {1, 4}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 2, 5, 3, 6]),
  ([{4, 6}, {2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 6}, {0, 4}, {0, 3, 5}, {0, 1, 2}], #[4, 0, 1, 2, 6, 3, 5]),
  ([{4, 6}, {2, 5, 6}, {2, 3, 4}, {1, 6}, {1, 4}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 2, 6, 3, 5]),
  ([{4, 6}, {2, 6}, {2, 4}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 2, 5, 3, 6]),
  ([{4, 6}, {2, 6}, {2, 4}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 2, 6, 3, 5]),
  ([{5, 6}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 6}, {0, 5}, {0, 3, 4}, {0, 1, 2}], #[4, 0, 1, 2, 3, 5, 6]),
  ([{5, 6}, {2, 4, 5}, {2, 3, 6}, {1, 6}, {1, 5}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 2, 3, 5, 6]),
  ([{5, 6}, {2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 6}, {0, 5}, {0, 3, 4}, {0, 1, 2}], #[4, 0, 1, 2, 3, 6, 5]),
  ([{5, 6}, {2, 4, 6}, {2, 3, 5}, {1, 6}, {1, 5}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 2, 3, 6, 5]),
  ([{5, 6}, {2, 6}, {2, 5}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 2, 3, 5, 6]),
  ([{5, 6}, {2, 6}, {2, 5}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 2, 3, 6, 5])
]

private def atCode (code : Array Row) (i : Row) : Row := code[i.val]!

private def onColumns (f : Row → Row) (cols : List Column) : List Column := cols.map (Finset.image f)

private def goodCode (entry : List Column × Array Row) : Bool :=
  decide (Function.Injective (atCode entry.2)) &&
     templates.any (fun dest => decide ((onColumns (atCode entry.2) entry.1).Perm dest))

private def codeTable : List (List Nat) :=
  table.map fun entry => entry.1.map C00NineProof_CliquePackedShared.code

private def packedCheck (d : Nat) : Bool :=
  (C00NineProof_CliquePackedShared.search d (C00NineProof_CliquePackedShared.code (root d))
    (edgeList.filter fun e => e ∉ edges (root d))).all codeTable.contains

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_two : packedCheck 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_three : packedCheck 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_four : packedCheck 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem table_good : table.all goodCode = true := by decide +kernel

theorem table_complete {d : Nat} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) {cols : List Column}
    (hrow : cols ∈ sharedLayouts d) :
    ∃ e : Row ≃ Row, ∃ canon ∈ templates, (onColumns e cols).Perm canon := by
  have h : packedCheck d = true := by
    have hd : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd with rfl | rfl | rfl
    · exact tables_two
    · exact tables_three
    · exact tables_four
  have hm := List.all_eq_true.mp h _ (C00NineProof_CliquePackedShared.search_complete hrow)
  obtain ⟨⟨source, label⟩, hsource, hsame⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
  have he : source = cols := (List.map_inj_right C00NineProof_CliquePackedShared.code_injective).mp hsame
  subst source
  have hgood := List.all_eq_true.mp table_good _ hsource
  change (decide (Function.Injective (atCode label)) &&
    templates.any (fun target => decide ((onColumns (atCode label) cols).Perm target))) = true at hgood
  obtain ⟨hinj, ht⟩ := Bool.and_eq_true_iff.mp hgood
  obtain ⟨canon, hcanon, hm⟩ := List.any_eq_true.mp ht
  let e := Equiv.ofBijective (atCode label)
    ((Fintype.bijective_iff_injective_and_card (atCode label)).mpr ⟨of_decide_eq_true hinj, rfl⟩)
  exact ⟨e, canon, hcanon, of_decide_eq_true hm⟩

private theorem reindex_column {D : Circumstances} (row : Row → Large D) (e : Row ≃ Row)
    (v : V) : column (row ∘ e.symm) v = (column row v).image e := by
  ext i
  rw [mem_image]
  constructor
  · intro hi
    have hv : v ∈ ((row ∘ e.symm) i).1 := mem_column.mp hi
    exact ⟨e.symm i, mem_column.mpr hv, e.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    apply mem_column.mpr
    simpa using mem_column.mp hj

private theorem reindex_columns {D : Circumstances} (row : Row → Large D) (e : Row ≃ Row) :
    columns (row ∘ e.symm) = onColumns e (columns row) := by
  have hS : shared (row ∘ e.symm) = shared row := by
    ext v
    simp only [shared, mem_filter, mem_univ, true_and]
    rw [reindex_column, card_image_of_injective _ e.injective]
  rw [columns, hS, onColumns, columns, List.map_map]
  exact List.map_congr_left fun v _ => reindex_column row e v

theorem normalize {D : Circumstances} (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j : Row, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty)
    (x : V) (hx : ∀ i, x ∉ (row i).1) (hm : 8 ≤ (Triples (Circumstances.M D)).card) :
    ∃ e : Row ≃ Row, ∃ cols ∈ templates, cols.Perm (columns (row ∘ e)) := by
  obtain ⟨e, d, h2, h4, cols, hc, hp⟩ := C00NineProof_CliqueRoot.canonical row hr hClique x hx hm
  obtain ⟨f, canon, hcanon, hf⟩ := table_complete h2 h4 hc
  refine ⟨f.symm.trans e, canon, hcanon, ?_⟩
  have he := hp.map (Finset.image f)
  have h := hf.symm.trans he
  change canon.Perm (onColumns f (columns (row ∘ e))) at h
  rw [← reindex_columns] at h
  exact h

end C00NineProof_EightCanonicalColumns
end

section
/- Removing a pair whose endpoints cannot meet their degree bound
preserves every pair of the actual core. -/

open Finset C00NineProof_NormalizedCertificate
open C00NineProof_EightQuadFourCheck (pairs incident pairDegree blockDegree prunePairs edgeMask)
open C00NineProof_NormalizedCertificate (disjoint)

namespace C00NineProof_EightPairPruning

private def pairGraph (core : List Block) (forbidden : Nat) : List (Nat × Nat) :=
  prunePairs core 66 (pairs.filter fun e => disjoint (edgeMask e) forbidden)

private theorem filter_card_mono {α : Type} [DecidableEq α] {as bs : List α}
    (ha : as.Nodup) (hb : bs.Nodup) (hsub : as ⊆ bs) (keep : α → Bool) :
    (as.filter keep).length ≤ (bs.filter keep).length := by
  rw [← List.toFinset_card_of_nodup (ha.filter keep), ← List.toFinset_card_of_nodup (hb.filter keep)]
  apply card_le_card
  intro v hv
  obtain ⟨ha, hk⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsub ha, hk⟩)

theorem prune_superset (bs : List Block) (n : Nat) (actual possible : List (Nat × Nat))
    (ha : actual.Nodup) (hp : possible.Nodup)
    (hdom : ∀ e ∈ possible, e.1 < 12 ∧ e.2 < 12)
    (hin : actual ⊆ possible)
    (hdeg : ∀ e ∈ actual,
      14 ≤ (pairDegree actual e.1 + blockDegree bs e.1) + (pairDegree actual e.2 + blockDegree bs e.2)) :
    actual ⊆ prunePairs bs n possible := by
  induction n generalizing possible with
  | zero => exact hin
  | succ n ih =>
    let ds := ((List.range 12).map fun v => pairDegree possible v + blockDegree bs v).toArray
    let kept := possible.filter fun (u, v) => 14 ≤ ds[u]! + ds[v]!
    change actual ⊆ if kept.length = possible.length then possible else prunePairs bs n kept
    by_cases hn : kept.length = possible.length
    · simpa only [if_pos hn] using hin
    simp only [if_neg hn]
    apply ih kept (hp.filter _) (fun e he => hdom e (List.mem_filter.mp he).1) ?_
    intro e he
    have hpe := hin he
    obtain ⟨h1, h2⟩ := hdom e hpe
    have hd1 := filter_card_mono ha hp hin (incident e.1)
    have hd2 := filter_card_mono ha hp hin (incident e.2)
    have heval (v : Nat) (hv : v < 12) : ds[v]! = pairDegree possible v + blockDegree bs v := by
      simp [ds, getElem!_pos, hv]
    have hneed := hdeg e he
    exact List.mem_filter.mpr ⟨hpe, decide_eq_true (by
      rw [heval _ h1, heval _ h2]
      change pairDegree actual e.1 ≤ pairDegree possible e.1 at hd1
      change pairDegree actual e.2 ≤ pairDegree possible e.2 at hd2
      omega)⟩

theorem prune_subset (bs : List Block) (n : Nat) (ps : List (Nat × Nat)) :
    (prunePairs bs n ps).Sublist ps := by
  induction n generalizing ps with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    let ds := ((List.range 12).map fun v => pairDegree ps v + blockDegree bs v).toArray
    let kept := ps.filter fun (u, v) => 14 ≤ ds[u]! + ds[v]!
    change (if kept.length = ps.length then ps else prunePairs bs n kept).Sublist ps
    split
    · exact List.Sublist.refl _
    · exact (ih kept).trans List.filter_sublist

theorem degree_after_prune (bs : List Block) (n : Nat) (actual possible : List (Nat × Nat))
    (ha : actual.Nodup) (hp : possible.Nodup)
    (hdom : ∀ e ∈ possible, e.1 < 12 ∧ e.2 < 12)
    (hin : actual ⊆ possible)
    (hdeg : ∀ e ∈ actual,
      14 ≤ (pairDegree actual e.1 + blockDegree bs e.1) + (pairDegree actual e.2 + blockDegree bs e.2))
    (v : Nat) : pairDegree actual v ≤ pairDegree (prunePairs bs n possible) v :=
  filter_card_mono ha ((prune_subset bs n possible).nodup hp)
    (prune_superset bs n actual possible ha hp hdom hin hdeg) (incident v)

end C00NineProof_EightPairPruning
end


section
open C00NineProof_NormalizedCertificate (Block block pairMasks edge disjoint)
open C00NineProof_EightPotentialKernel (Case Edge Entry Witness vertices allowed compatible residual potential)
open C00NineProof_EightQuadFourCheck (pairs edgeMask incident pairDegree blockDegree prunePairs)
open C00NineProof_EightPairPruning (pairGraph)

namespace C00NineProof_GmpAccel

private def p2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | _ => 2048

private def p16 : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576
  | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296 | 9 => 68719476736
  | 10 => 1099511627776 | _ => 17592186044416

private def p32 : Nat → Nat
  | 0 => 1 | 1 => 32 | 2 => 1024 | 3 => 32768 | 4 => 1048576 | 5 => 33554432
  | 6 => 1073741824 | 7 => 34359738368 | 8 => 1099511627776 | 9 => 35184372088832
  | 10 => 1125899906842624 | _ => 36028797018963968

private def p2e : Nat → Nat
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
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 40 => 1099511627776
  | 41 => 2199023255552
  | 42 => 4398046511104
  | 43 => 8796093022208
  | 44 => 17592186044416
  | 45 => 35184372088832
  | 46 => 70368744177664
  | 47 => 140737488355328
  | 53 => 9007199254740992
  | 54 => 18014398509481984
  | 55 => 36028797018963968
  | 56 => 72057594037927936
  | 57 => 144115188075855872
  | 58 => 288230376151711744
  | 59 => 576460752303423488
  | 66 => 73786976294838206464
  | 67 => 147573952589676412928
  | 68 => 295147905179352825856
  | 69 => 590295810358705651712
  | 70 => 1180591620717411303424
  | 71 => 2361183241434822606848
  | 79 => 604462909807314587353088
  | 80 => 1208925819614629174706176
  | 81 => 2417851639229258349412352
  | 82 => 4835703278458516698824704
  | 83 => 9671406556917033397649408
  | 92 => 4951760157141521099596496896
  | 93 => 9903520314283042199192993792
  | 94 => 19807040628566084398385987584
  | 95 => 39614081257132168796771975168
  | 105 => 40564819207303340847894502572032
  | 106 => 81129638414606681695789005144064
  | 107 => 162259276829213363391578010288128
  | 118 => 332306998946228968225951765070086144
  | 119 => 664613997892457936451903530140172288
  | 131 => 2722258935367507707706996859454145691648
  | k => 2 ^ k

lemma p2_eq {v : Nat} (hv : v < 12) : p2 v = 2 ^ v := by
  interval_cases v <;> decide

private lemma p16_eq {v : Nat} (hv : v < 12) : p16 v = 16 ^ v := by
  interval_cases v <;> decide

private lemma p32_eq {v : Nat} (hv : v < 12) : p32 v = 32 ^ v := by
  interval_cases v <;> decide

lemma p2e_eq {a b : Nat} (ha : a < 12) (hb : b < 12) (hab : a < b) :
    p2e (12 * a + b) = 2 ^ (12 * a + b) := by
  interval_cases a <;> interval_cases b <;> first | omega | decide

private lemma digit_add_pow {B d u w : Nat} (hB : 1 < B) (hd : d / B ^ u % B + 1 < B) :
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

lemma bit_zero_iff_testBit {m v : Nat} (hv : v < 12) :
    ((m / p2 v) % 2 == 0) = true ↔ m.testBit v = false := by
  rw [p2_eq hv, beq_iff_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  have : (m / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

lemma bit_one_iff_testBit {m v : Nat} (hv : v < 12) :
    ((m / p2 v) % 2 == 1) = m.testBit v := by
  rw [p2_eq hv, Nat.testBit_eq_decide_div_mod_eq]
  cases h : ((m / 2 ^ v) % 2 == 1) <;> simp_all

lemma bit_add_p2 {m u w : Nat} (hu : u < 12) (hm : m.testBit u = false) :
    (m + p2 u).testBit w = (m.testBit w || decide (w = u)) := by
  rw [p2_eq hu]
  have hmu0 : (m / 2 ^ u) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hm
    have := Nat.mod_lt (m / 2 ^ u) (by decide : 0 < 2); omega
  have hdig := digit_add_pow (B := 2) (d := m) (u := u) (w := w) (by decide) (by omega)
  simp only [Nat.testBit_eq_decide_div_mod_eq, hdig]
  by_cases hwu : w = u
  · subst hwu; simp [hmu0]
  · simp [hwu]

lemma or_eq_add_of_disjoint {a b : Nat} (h : disjoint a b = true) :
    a ||| b = a + b := by
  unfold disjoint at h
  have hand : a &&& b = 0 := beq_iff_eq.mp h
  have hgo : ∀ n m : Nat, n &&& m = 0 → n ||| m = n + m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hnm
      by_cases hn : n = 0
      · subst hn; simp
      · have h2 : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        have hd : (n / 2) &&& (m / 2) = 0 := by
          have := congrArg (· / 2) hnm
          rwa [Nat.and_div_two, Nat.zero_div] at this
        have h1 : n % 2 < 2 := Nat.mod_lt _ (by decide)
        have h2' : m % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlo0 : ((n &&& m).testBit 0) = false := by rw [hnm]; rfl
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hlo0
        have hrec := ih (n / 2) h2 (m / 2) hd
        have hdiv : (n ||| m) / 2 = n / 2 + m / 2 := by rw [Nat.or_div_two, hrec]
        have hmod : (n ||| m) % 2 = n % 2 + m % 2 := by
          have hor0 : ((n ||| m).testBit 0) = (n.testBit 0 || m.testBit 0) := Nat.testBit_or n m 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hor0
          have h3 : (n ||| m) % 2 < 2 := Nat.mod_lt _ (by decide)
          interval_cases (n % 2) <;> interval_cases (m % 2) <;> interval_cases ((n ||| m) % 2) <;> simp_all
        have hre := (Nat.div_add_mod (n ||| m) 2).symm
        have hnre := (Nat.div_add_mod n 2).symm
        have hmre := (Nat.div_add_mod m 2).symm
        omega
  exact hgo a b hand

private lemma disjoint_vertices_iff {u v m : Nat} :
    disjoint (vertices (u, v)) m = true ↔ (m.testBit u = false ∧ m.testBit v = false) := by
  unfold disjoint vertices
  simp only [beq_iff_eq]
  constructor
  · intro h
    constructor
    · have := congrArg (fun n => n.testBit u) h
      simp [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at this
      exact this
    · have := congrArg (fun n => n.testBit v) h
      simp [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at this
      exact this
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hku : u = k
    · subst hku; simp [h1]
    · by_cases hkv : v = k
      · subst hkv; simp [h2]
      · simp [hku, hkv]

private def degOf (d v : Nat) : Nat := (d / p16 v) % 16

private lemma degOf_add_p16 {d u w : Nat} (hu : u < 12) (hw : w < 12) (hd : degOf d u < 15) :
    degOf (d + p16 u) w = degOf d w + (if w = u then 1 else 0) := by
  unfold degOf at hd ⊢
  rw [p16_eq hu] at hd
  rw [p16_eq hu, p16_eq hw]
  exact digit_add_pow (B := 16) (by decide) (by omega)

private def deg32 (d v : Nat) : Nat := (d / p32 v) % 32

private lemma deg32_add_p32 {d u w : Nat} (hu : u < 12) (hw : w < 12) (hd : deg32 d u < 31) :
    deg32 (d + p32 u) w = deg32 d w + (if w = u then 1 else 0) := by
  unfold deg32 at hd ⊢
  rw [p32_eq hu] at hd
  rw [p32_eq hu, p32_eq hw]
  exact digit_add_pow (B := 32) (by decide) (by omega)

private def gmpGreedy (m0 m1 m2 m3 m4 m5 m6 deg : Nat) : List (Nat × Nat) → Nat
  | [] => deg
  | (u, v) :: es =>
    let pu := p2 u
    let pv := p2 v
    if (m0 / pu) % 2 == 0 && (m0 / pv) % 2 == 0 then gmpGreedy (m0 + pu + pv) m1 m2 m3 m4 m5 m6 deg es
    else if (m1 / pu) % 2 == 0 && (m1 / pv) % 2 == 0 then gmpGreedy m0 (m1 + pu + pv) m2 m3 m4 m5 m6 deg es
    else if (m2 / pu) % 2 == 0 && (m2 / pv) % 2 == 0 then gmpGreedy m0 m1 (m2 + pu + pv) m3 m4 m5 m6 deg es
    else if (m3 / pu) % 2 == 0 && (m3 / pv) % 2 == 0 then gmpGreedy m0 m1 m2 (m3 + pu + pv) m4 m5 m6 deg es
    else if (m4 / pu) % 2 == 0 && (m4 / pv) % 2 == 0 then gmpGreedy m0 m1 m2 m3 (m4 + pu + pv) m5 m6 deg es
    else if (m5 / pu) % 2 == 0 && (m5 / pv) % 2 == 0 then gmpGreedy m0 m1 m2 m3 m4 (m5 + pu + pv) m6 deg es
    else if (m6 / pu) % 2 == 0 && (m6 / pv) % 2 == 0 then gmpGreedy m0 m1 m2 m3 m4 m5 (m6 + pu + pv) deg es
    else gmpGreedy m0 m1 m2 m3 m4 m5 m6 (deg + p16 u + p16 v) es

private def sqSumGmp (d : Nat) : Nat :=
  let s (p : Nat) := let x := (d / p) % 16; x * x
  s 1 + s 16 + s 256 + s 4096 + s 65536 + s 1048576 +
  s 16777216 + s 268435456 + s 4294967296 + s 68719476736 + s 1099511627776 + s 17592186044416

private lemma sqSumGmp_eq (d : Nat) :
    sqSumGmp d = ((List.range 12).map fun v => let x := degOf d v; x * x).sum := by
  have hr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  rw [hr]
  simp only [sqSumGmp, degOf, p16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private def maskAt (m0 m1 m2 m3 m4 m5 m6 : Nat) : Nat → Nat
  | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5 | _ => m6

private lemma gmpGreedy_sound :
    ∀ (es : List (Nat × Nat)) (m0 m1 m2 m3 m4 m5 m6 deg : Nat),
      es.Nodup →
      (∀ e ∈ es, e.1 < 12 ∧ e.2 < 12 ∧ e.1 ≠ e.2) →
      (∀ v < 12, degOf deg v + pairDegree es v ≤ 14) →
      ∃ a : List Entry,
        (∀ p ∈ a, p.1 ∈ es) ∧
        (∀ p ∈ a, p.2 < 7) ∧
        (∀ p ∈ a, disjoint (vertices p.1) (maskAt m0 m1 m2 m3 m4 m5 m6 p.2) = true) ∧
        a.Pairwise compatible ∧
        (∀ v < 12, degOf (gmpGreedy m0 m1 m2 m3 m4 m5 m6 deg es) v =
          degOf deg v + pairDegree (es.filter fun e => e ∉ a.map Prod.fst) v) := by
  intro es
  induction es with
  | nil =>
    intro m0 m1 m2 m3 m4 m5 m6 deg _ _ _
    refine ⟨[], by simp, by simp, by simp, by simp, fun v _ => by simp [gmpGreedy, pairDegree]⟩
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    intro m0 m1 m2 m3 m4 m5 m6 deg hnd hdom hdeg
    obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
    have he : u < 12 ∧ v < 12 ∧ u ≠ v := hdom (u, v) (by simp)
    have hdom' : ∀ e' ∈ es, e'.1 < 12 ∧ e'.2 < 12 ∧ e'.1 ≠ e'.2 := fun e' he' => hdom e' (by simp [he'])
    have hpd_cons : ∀ l w, pairDegree ((u, v) :: l) w =
        pairDegree l w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
      intro l w
      unfold pairDegree
      simp only [List.filter_cons, incident]
      by_cases hwu : w = u
      · subst hwu; simp [he.2.2]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
    have hdeg_tail : ∀ w < 12, degOf deg w + pairDegree es w ≤ 14 := by
      intro w hw; have := hdeg w hw; rw [hpd_cons es w] at this; omega
    have stepColor : ∀ (k : Nat) (hk : k < 7) (m0' m1' m2' m3' m4' m5' m6' : Nat),
        maskAt m0' m1' m2' m3' m4' m5' m6' k = maskAt m0 m1 m2 m3 m4 m5 m6 k + p2 u + p2 v →
        (∀ j < 7, j ≠ k → maskAt m0' m1' m2' m3' m4' m5' m6' j = maskAt m0 m1 m2 m3 m4 m5 m6 j) →
        (maskAt m0 m1 m2 m3 m4 m5 m6 k).testBit u = false →
        (maskAt m0 m1 m2 m3 m4 m5 m6 k).testBit v = false →
        ∃ a : List Entry,
          (∀ p ∈ a, p.1 ∈ (u, v) :: es) ∧
          (∀ p ∈ a, p.2 < 7) ∧
          (∀ p ∈ a, disjoint (vertices p.1) (maskAt m0 m1 m2 m3 m4 m5 m6 p.2) = true) ∧
          a.Pairwise compatible ∧
          (∀ w < 12, degOf (gmpGreedy m0' m1' m2' m3' m4' m5' m6' deg es) w =
            degOf deg w + pairDegree (((u, v) :: es).filter fun e => e ∉ a.map Prod.fst) w) := by
      intro k hk m0' m1' m2' m3' m4' m5' m6' hmk hmj hbu hbv
      obtain ⟨a, ha_mem, ha_col, ha_disj, ha_pw, ha_deg⟩ := ih m0' m1' m2' m3' m4' m5' m6' deg hnd' hdom' hdeg_tail
      refine ⟨((u, v), k) :: a, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (ha_mem p hp)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact hk
        · exact ha_col p hp
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact disjoint_vertices_iff.mpr ⟨hbu, hbv⟩
        · have hd := ha_disj p hp
          by_cases hpk : p.2 = k
          · rw [hpk, hmk] at hd; rw [hpk]
            rcases disjoint_vertices_iff.mp hd with ⟨h1, h2⟩
            have hbu' : (maskAt m0 m1 m2 m3 m4 m5 m6 k + p2 u).testBit v = false := by
              rw [bit_add_p2 he.1 hbu]; simp [hbv, he.2.2.symm]
            rw [bit_add_p2 he.2.1 hbu', bit_add_p2 he.1 hbu] at h1 h2
            simp only [Bool.or_eq_false_iff] at h1 h2
            exact disjoint_vertices_iff.mpr ⟨h1.1.1, h2.1.1⟩
          · rw [hmj p.2 (ha_col p hp) hpk] at hd; exact hd
      · refine List.pairwise_cons.mpr ⟨?_, ha_pw⟩
        intro q hq
        refine ⟨fun heq => hnotmem (by dsimp at heq; rw [heq]; exact ha_mem q hq), fun hcol => ?_⟩
        have hd := ha_disj q hq
        rw [← hcol, hmk] at hd
        rcases disjoint_vertices_iff.mp hd with ⟨h1, h2⟩
        have hbu' : (maskAt m0 m1 m2 m3 m4 m5 m6 k + p2 u).testBit v = false := by
          rw [bit_add_p2 he.1 hbu]; simp [hbv, he.2.2.symm]
        rw [bit_add_p2 he.2.1 hbu', bit_add_p2 he.1 hbu] at h1 h2
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2
        unfold disjoint vertices
        simp only [beq_iff_eq]
        apply Nat.eq_of_testBit_eq; intro x
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases h1x : u = x
        · subst h1x; simp [h1.1.2, h2.1.2]
        · by_cases h2x : v = x
          · subst h2x; simp [h1.2, h2.2]
          · simp [h1x, h2x]
      · intro w hw
        have hfilt : ((u, v) :: es).filter (fun e => e ∉ (((u, v), k) :: a).map Prod.fst) =
            es.filter (fun e => e ∉ a.map Prod.fst) := by
          simp only [List.map_cons, List.filter_cons, List.mem_cons, true_or, not_true_eq_false, decide_false]
          apply List.filter_congr
          intro x hx
          have hne : x ≠ (u, v) := fun h => hnotmem (h ▸ hx)
          simp [hne]
        rw [hfilt]; exact ha_deg w hw
    unfold gmpGreedy; dsimp only
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h0
      exact stepColor 0 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h0.1 h0.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h1
      exact stepColor 1 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h1.1 h1.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h2
      exact stepColor 2 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h2.1 h2.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h3
      exact stepColor 3 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h3.1 h3.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h4
      exact stepColor 4 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h4.1 h4.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h5
      exact stepColor 5 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h5.1 h5.2
    · simp only [Bool.and_eq_true, bit_zero_iff_testBit he.1, bit_zero_iff_testBit he.2.1] at h6
      exact stepColor 6 (by decide) _ _ _ _ _ _ _ rfl (fun j hj hne => by clear * - hj hne; interval_cases j <;> first | contradiction | rfl) h6.1 h6.2
    · have hdu : degOf deg u < 15 := by have := hdeg u he.1; rw [hpd_cons es u] at this; simp at this; omega
      have hdv : degOf (deg + p16 u) v < 15 := by
        rw [degOf_add_p16 he.1 he.2.1 hdu, if_neg he.2.2.symm, Nat.add_zero]
        have := hdeg v he.2.1; rw [hpd_cons es v] at this; simp [he.2.2.symm] at this; omega
      have hdeg' : ∀ w < 12, degOf (deg + p16 u + p16 v) w + pairDegree es w ≤ 14 := by
        intro w hw
        rw [degOf_add_p16 he.2.1 hw hdv, degOf_add_p16 he.1 hw hdu]
        have := hdeg w hw; rw [hpd_cons es w] at this; omega
      obtain ⟨a, ha_mem, ha_col, ha_disj, ha_pw, ha_deg⟩ := ih m0 m1 m2 m3 m4 m5 m6 (deg + p16 u + p16 v) hnd' hdom' hdeg'
      refine ⟨a, fun p hp => List.mem_cons_of_mem _ (ha_mem p hp), ha_col, ha_disj, ha_pw, fun w hw => ?_⟩
      have hnot_in : (u, v) ∉ a.map Prod.fst := by
        intro hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem; exact hnotmem (hpe ▸ ha_mem p hp)
      have hfilt : ((u, v) :: es).filter (fun e => e ∉ a.map Prod.fst) = (u, v) :: es.filter (fun e => e ∉ a.map Prod.fst) := by
        simp [hnot_in]
      rw [hfilt, hpd_cons _ w]
      have h1 := ha_deg w hw
      rw [degOf_add_p16 he.2.1 hw hdv, degOf_add_p16 he.1 hw hdu] at h1
      omega

private lemma pdeg_le_twelve (g : List (Nat × Nat)) (v : Nat)
    (hnd : g.Nodup) (hdom : ∀ e ∈ g, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2) :
    pairDegree g v ≤ 12 := by
  unfold pairDegree
  have hfeq : g.filter (incident v) = g.filter (fun e => decide (e.1 = v ∨ e.2 = v)) := by
    apply List.filter_congr; intro e _; unfold incident; cases h1 : (e.1 == v) <;> cases h2 : (e.2 == v) <;> simp_all
  rw [hfeq]
  let L := (g.filter fun e => decide (e.1 = v ∨ e.2 = v)).map (fun e => if e.1 = v then e.2 else e.1)
  have hlen : L.length = (g.filter fun e => decide (e.1 = v ∨ e.2 = v)).length := List.length_map ..
  rw [← hlen]
  have hndm : L.Nodup := by
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro e1 he1 e2 he2 heq
    have h1 := List.mem_filter.mp he1
    have h2 := List.mem_filter.mp he2
    have hd1 := hdom e1 h1.1
    have hd2 := hdom e2 h2.1
    simp only [decide_eq_true_eq] at h1 h2
    rcases e1 with ⟨a1, b1⟩; rcases e2 with ⟨a2, b2⟩
    dsimp only at hd1 hd2 h1 h2 heq
    split_ifs at heq with ha1 ha2 <;> subst_vars <;> try omega
    all_goals exact Prod.ext (by omega) (by omega)
  have hsub : L.toFinset ⊆ Finset.range 12 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hd := hdom e (List.mem_filter.mp he).1
    rw [Finset.mem_range]; split_ifs <;> omega
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hndm, Finset.card_range] at hcard
  exact hcard

private def gmpRotCheck (lim s : Nat) (m0 m1 m2 m3 m4 m5 m6 : Nat) (es : List (Nat × Nat)) : Bool :=
  let g (k : Nat) := maskAt m0 m1 m2 m3 m4 m5 m6 ((k + s) % 7)
  sqSumGmp (gmpGreedy (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) 0 es) < lim

private def gmpMulti (lim : Nat) (m0 m1 m2 m3 m4 m5 m6 : Nat) (es : List (Nat × Nat)) : Bool :=
  gmpRotCheck lim 0 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 0 m0 m1 m2 m3 m4 m5 m6 es.reverse ||
  gmpRotCheck lim 1 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 2 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 3 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 4 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 5 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 6 m0 m1 m2 m3 m4 m5 m6 es ||
  gmpRotCheck lim 1 m0 m1 m2 m3 m4 m5 m6 es.reverse ||
  gmpRotCheck lim 3 m0 m1 m2 m3 m4 m5 m6 es.reverse ||
  gmpRotCheck lim 0 m0 m1 m2 m3 m4 m5 m6 (es.filter (fun e => e.2 == 11) ++ es.filter (fun e => e.2 != 11)) ||
  gmpRotCheck lim 2 m0 m1 m2 m3 m4 m5 m6 (es.filter (fun e => e.2 == 11) ++ es.filter (fun e => e.2 != 11))

private def gmpCheckBound (lim : Nat) (c : Case) : Bool :=
  let rm := c.rowMasks
  let d := c.distinguished
  let m7 := rm[7]!
  let f (k : Nat) := rm[k]! ||| (if k == d then m7 else 0)
  gmpMulti lim (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) c.graph

private lemma gmpRotCheck_witness {c : Case} {lim s : Nat} {es : List (Nat × Nat)}
    (hlim : lim ≤ 90) (hs : s < 7)
    (hperm : es.Perm c.graph)
    (hnd : c.graph.Nodup)
    (hdom : ∀ e ∈ c.graph, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2)
    (hchk : gmpRotCheck lim s
      (c.rowMasks[0]! ||| (if 0 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[1]! ||| (if 1 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[2]! ||| (if 2 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[3]! ||| (if 3 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[4]! ||| (if 4 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[5]! ||| (if 5 == c.distinguished then c.rowMasks[7]! else 0))
      (c.rowMasks[6]! ||| (if 6 == c.distinguished then c.rowMasks[7]! else 0)) es = true) :
    ∃ w : Witness c, potential (residual c w.assignment) < lim := by
  let f (k : Nat) := c.rowMasks[k]! ||| (if k == c.distinguished then c.rowMasks[7]! else 0)
  have hfm : ∀ k < 7, maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) k = f k := by
    intro k hk; clear * - hk; interval_cases k <;> rfl
  simp only [gmpRotCheck, decide_eq_true_eq] at hchk
  have hndE : es.Nodup := hperm.nodup_iff.mpr hnd
  have hdomE : ∀ e ∈ es, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2 := fun e he => hdom e (hperm.subset he)
  have hdomE' : ∀ e ∈ es, e.1 < 12 ∧ e.2 < 12 ∧ e.1 ≠ e.2 :=
    fun e he => let h := hdomE e he; ⟨h.1, h.2.1, Nat.ne_of_lt h.2.2⟩
  have hdeg0 : ∀ v < 12, degOf 0 v + pairDegree es v ≤ 14 := by
    intro v _; have h0 : degOf 0 v = 0 := by simp [degOf]
    have h12 := pdeg_le_twelve es v hndE hdomE; omega
  obtain ⟨a, ha_mem, ha_col, ha_disj, ha_pw, ha_deg⟩ :=
    gmpGreedy_sound es
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((0 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((1 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((2 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((3 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((4 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((5 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((6 + s) % 7))
      0 hndE hdomE' hdeg0
  let a' : List Entry := a.map fun p => (p.1, (p.2 + s) % 7)
  have hfst : a'.map Prod.fst = a.map Prod.fst := by
    simp only [a', List.map_map]; rfl
  have hpot : potential (residual c a') = sqSumGmp (gmpGreedy
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((0 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((1 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((2 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((3 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((4 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((5 + s) % 7))
      (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((6 + s) % 7)) 0 es) := by
    unfold potential C00NineProof_EightPotentialKernel.residual
    rw [sqSumGmp_eq, hfst]
    congr 1
    apply List.map_congr_left
    intro v hv
    dsimp only
    have hv12 : v < 12 := List.mem_range.mp hv
    have hd := ha_deg v hv12
    have h0 : degOf 0 v = 0 := by simp [degOf]
    simp only [h0, Nat.zero_add] at hd
    have hpf : (c.graph.filter fun e => e ∉ a.map Prod.fst).Perm (es.filter fun e => e ∉ a.map Prod.fst) :=
      hperm.symm.filter _
    have hpdEq : pairDegree (c.graph.filter fun e => e ∉ a.map Prod.fst) v =
        pairDegree (es.filter fun e => e ∉ a.map Prod.fst) v :=
      (hpf.filter (incident v)).length_eq
    rw [hpdEq, ← hd, Nat.zero_add]
  have hlt : potential (residual c a') < lim := hpot.symm ▸ hchk
  refine ⟨⟨a', ?_, ?_, ?_, ?_, Nat.lt_of_lt_of_le hlt hlim⟩, hlt⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hperm.subset (ha_mem q hq)
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.mod_lt _ (by decide)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hqc := ha_col q hq
    have hd := ha_disj q hq
    have hm1 : maskAt
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((0 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((1 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((2 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((3 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((4 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((5 + s) % 7))
        (maskAt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ((6 + s) % 7)) q.2 =
        f ((q.2 + s) % 7) := by
      rw [← hfm ((q.2 + s) % 7) (Nat.mod_lt _ (by decide))]
      clear * - hqc; interval_cases q.2 <;> rfl
    rw [hm1] at hd
    exact hd
  · refine List.pairwise_map.mpr ?_
    refine List.Pairwise.imp_of_mem ?_ ha_pw
    intro p q hp hq hcomp
    refine ⟨hcomp.1, fun hcol => hcomp.2 ?_⟩
    have hp7 := ha_col p hp
    have hq7 := ha_col q hq
    dsimp only at hcol
    clear * - hp7 hq7 hs hcol
    omega

theorem gmpCheckBound_witness {c : Case} {lim : Nat} (hlim : lim ≤ 90)
    (hnd : c.graph.Nodup) (hdom : ∀ e ∈ c.graph, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2)
    (hchk : gmpCheckBound lim c = true) :
    ∃ w : Witness c, potential (residual c w.assignment) < lim := by
  unfold gmpCheckBound gmpMulti at hchk
  dsimp only at hchk
  have hr : c.graph.reverse.Perm c.graph := List.reverse_perm c.graph
  have h11 : (c.graph.filter (fun e => e.2 == 11) ++ c.graph.filter (fun e => e.2 != 11)).Perm c.graph := by
    have hne : (fun e : Edge => e.2 != 11) = (fun e : Edge => !(e.2 == 11)) := by
      funext e; simp [bne]
    rw [hne]
    have hpf : ∀ (p : Edge → Bool) (l : List Edge), (l.filter p ++ l.filter fun e => !p e).Perm l := by
      intro p l
      induction l with
      | nil => exact List.Perm.nil
      | cons x xs ih =>
        cases hp : p x
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact List.perm_middle.trans (ih.cons x)
        · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
          exact ih.cons x
    exact hpf (fun e : Edge => e.2 == 11) c.graph
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) hr hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) hr hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) hr hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (by decide) h11 hnd hdom h

private def mkEdgePre (e : Nat × Nat) : Nat × Nat × Nat :=
  (p2 e.1, p2 e.2, p16 e.1 + p16 e.2)

private def gmpGreedyPre (m0 m1 m2 m3 m4 m5 m6 deg : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => deg
  | (pu, pv, dp) :: es =>
    if (m0 / pu) % 2 == 0 && (m0 / pv) % 2 == 0 then gmpGreedyPre (m0 + pu + pv) m1 m2 m3 m4 m5 m6 deg es
    else if (m1 / pu) % 2 == 0 && (m1 / pv) % 2 == 0 then gmpGreedyPre m0 (m1 + pu + pv) m2 m3 m4 m5 m6 deg es
    else if (m2 / pu) % 2 == 0 && (m2 / pv) % 2 == 0 then gmpGreedyPre m0 m1 (m2 + pu + pv) m3 m4 m5 m6 deg es
    else if (m3 / pu) % 2 == 0 && (m3 / pv) % 2 == 0 then gmpGreedyPre m0 m1 m2 (m3 + pu + pv) m4 m5 m6 deg es
    else if (m4 / pu) % 2 == 0 && (m4 / pv) % 2 == 0 then gmpGreedyPre m0 m1 m2 m3 (m4 + pu + pv) m5 m6 deg es
    else if (m5 / pu) % 2 == 0 && (m5 / pv) % 2 == 0 then gmpGreedyPre m0 m1 m2 m3 m4 (m5 + pu + pv) m6 deg es
    else if (m6 / pu) % 2 == 0 && (m6 / pv) % 2 == 0 then gmpGreedyPre m0 m1 m2 m3 m4 m5 (m6 + pu + pv) deg es
    else gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 (deg + dp) es

private lemma gmpGreedyPre_eq :
    ∀ (es : List (Nat × Nat)) (m0 m1 m2 m3 m4 m5 m6 deg : Nat),
      gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 deg (es.map mkEdgePre) =
      gmpGreedy m0 m1 m2 m3 m4 m5 m6 deg es
  | [], _, _, _, _, _, _, _, _ => rfl
  | (u, v) :: es, m0, m1, m2, m3, m4, m5, m6, deg => by
    simp only [List.map_cons, mkEdgePre, gmpGreedyPre, gmpGreedy]
    split_ifs
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _
    · rw [← Nat.add_assoc]; exact gmpGreedyPre_eq es _ _ _ _ _ _ _ _

private def gmpTryPre (lim m0 m1 m2 m3 m4 m5 m6 : Nat) (ep11 epOrig epRev : List (Nat × Nat × Nat)) : Bool :=
  sqSumGmp (gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m3 m4 m5 m6 m0 m1 m2 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m1 m2 m3 m4 m5 m6 m0 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m5 m6 m0 m1 m2 m3 m4 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 0 epRev) < lim ||
  sqSumGmp (gmpGreedyPre m3 m4 m5 m6 m0 m1 m2 0 epRev) < lim ||
  sqSumGmp (gmpGreedyPre m2 m3 m4 m5 m6 m0 m1 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m4 m5 m6 m0 m1 m2 m3 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m6 m0 m1 m2 m3 m4 m5 0 ep11) < lim ||
  sqSumGmp (gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 0 epOrig) < lim ||
  sqSumGmp (gmpGreedyPre m3 m4 m5 m6 m0 m1 m2 0 epOrig) < lim

theorem gmpTryPre_witness {c : Case} {lim m0 m1 m2 m3 m4 m5 m6 : Nat}
    (hlim : lim ≤ 90)
    (hnd : c.graph.Nodup) (hdom : ∀ e ∈ c.graph, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2)
    (h0 : m0 = c.rowMasks[0]! ||| (if 0 == c.distinguished then c.rowMasks[7]! else 0))
    (h1 : m1 = c.rowMasks[1]! ||| (if 1 == c.distinguished then c.rowMasks[7]! else 0))
    (h2 : m2 = c.rowMasks[2]! ||| (if 2 == c.distinguished then c.rowMasks[7]! else 0))
    (h3 : m3 = c.rowMasks[3]! ||| (if 3 == c.distinguished then c.rowMasks[7]! else 0))
    (h4 : m4 = c.rowMasks[4]! ||| (if 4 == c.distinguished then c.rowMasks[7]! else 0))
    (h5 : m5 = c.rowMasks[5]! ||| (if 5 == c.distinguished then c.rowMasks[7]! else 0))
    (h6 : m6 = c.rowMasks[6]! ||| (if 6 == c.distinguished then c.rowMasks[7]! else 0))
    (hchk : gmpTryPre lim m0 m1 m2 m3 m4 m5 m6
      ((c.graph.filter (fun e => e.2 == 11) ++ c.graph.filter (fun e => e.2 != 11)).map mkEdgePre)
      (c.graph.map mkEdgePre)
      (c.graph.reverse.map mkEdgePre) = true) :
    ∃ w : Witness c, potential (residual c w.assignment) < lim := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  unfold gmpTryPre at hchk
  simp only [gmpGreedyPre_eq, Bool.or_eq_true] at hchk
  have hr : c.graph.reverse.Perm c.graph := List.reverse_perm c.graph
  have h11 : (c.graph.filter (fun e => e.2 == 11) ++ c.graph.filter (fun e => e.2 != 11)).Perm c.graph := by
    have hne : (fun e : Edge => e.2 != 11) = (fun e : Edge => !(e.2 == 11)) := by
      funext e; simp [bne]
    rw [hne]
    have hpf : ∀ (p : Edge → Bool) (l : List Edge), (l.filter p ++ l.filter fun e => !p e).Perm l := by
      intro p l
      induction l with
      | nil => exact List.Perm.nil
      | cons x xs ih =>
        cases hp : p x
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact List.perm_middle.trans (ih.cons x)
        · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
          exact ih.cons x
    exact hpf (fun e : Edge => e.2 == 11) c.graph
  rcases hchk with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact gmpRotCheck_witness hlim (s := 0) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 3) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 1) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 5) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 0) (by decide) hr hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 3) (by decide) hr hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 2) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 4) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 6) (by decide) h11 hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 0) (by decide) (List.Perm.refl _) hnd hdom h
  · exact gmpRotCheck_witness hlim (s := 3) (by decide) (List.Perm.refl _) hnd hdom h

private def pairsPow : List ((Nat × Nat) × Nat) := [
  ((0, 1), 2),
  ((0, 2), 4),
  ((0, 3), 8),
  ((0, 4), 16),
  ((0, 5), 32),
  ((0, 6), 64),
  ((0, 7), 128),
  ((0, 8), 256),
  ((0, 9), 512),
  ((0, 10), 1024),
  ((0, 11), 2048),
  ((1, 2), 16384),
  ((1, 3), 32768),
  ((1, 4), 65536),
  ((1, 5), 131072),
  ((1, 6), 262144),
  ((1, 7), 524288),
  ((1, 8), 1048576),
  ((1, 9), 2097152),
  ((1, 10), 4194304),
  ((1, 11), 8388608),
  ((2, 3), 134217728),
  ((2, 4), 268435456),
  ((2, 5), 536870912),
  ((2, 6), 1073741824),
  ((2, 7), 2147483648),
  ((2, 8), 4294967296),
  ((2, 9), 8589934592),
  ((2, 10), 17179869184),
  ((2, 11), 34359738368),
  ((3, 4), 1099511627776),
  ((3, 5), 2199023255552),
  ((3, 6), 4398046511104),
  ((3, 7), 8796093022208),
  ((3, 8), 17592186044416),
  ((3, 9), 35184372088832),
  ((3, 10), 70368744177664),
  ((3, 11), 140737488355328),
  ((4, 5), 9007199254740992),
  ((4, 6), 18014398509481984),
  ((4, 7), 36028797018963968),
  ((4, 8), 72057594037927936),
  ((4, 9), 144115188075855872),
  ((4, 10), 288230376151711744),
  ((4, 11), 576460752303423488),
  ((5, 6), 73786976294838206464),
  ((5, 7), 147573952589676412928),
  ((5, 8), 295147905179352825856),
  ((5, 9), 590295810358705651712),
  ((5, 10), 1180591620717411303424),
  ((5, 11), 2361183241434822606848),
  ((6, 7), 604462909807314587353088),
  ((6, 8), 1208925819614629174706176),
  ((6, 9), 2417851639229258349412352),
  ((6, 10), 4835703278458516698824704),
  ((6, 11), 9671406556917033397649408),
  ((7, 8), 4951760157141521099596496896),
  ((7, 9), 9903520314283042199192993792),
  ((7, 10), 19807040628566084398385987584),
  ((7, 11), 39614081257132168796771975168),
  ((8, 9), 40564819207303340847894502572032),
  ((8, 10), 81129638414606681695789005144064),
  ((8, 11), 162259276829213363391578010288128),
  ((9, 10), 332306998946228968225951765070086144),
  ((9, 11), 664613997892457936451903530140172288),
  ((10, 11), 2722258935367507707706996859454145691648)
]

private lemma pairsPow_fst : pairsPow.map Prod.fst = pairs := by decide
private lemma pairsPow_snd : ∀ x ∈ pairsPow, x.2 = 2 ^ (12 * x.1.1 + x.1.2) := by decide
private lemma pairs_nodup : pairs.Nodup := by decide
private lemma pairs_dom : ∀ e ∈ pairs, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2 := by decide

private lemma prunePairs_sublist (bs : List C00NineProof_NormalizedCertificate.Block) :
    ∀ n ps, (prunePairs bs n ps).Sublist ps
  | 0, ps => List.Sublist.refl ps
  | n + 1, ps => by
    unfold prunePairs; dsimp only
    split_ifs
    · exact List.Sublist.refl ps
    · exact (prunePairs_sublist bs n _).trans (List.filter_sublist)

theorem pairGraph_nodup (core : List C00NineProof_NormalizedCertificate.Block) (forb : Nat) :
    (pairGraph core forb).Nodup :=
  ((prunePairs_sublist core 66 _).trans List.filter_sublist).nodup pairs_nodup

theorem pairGraph_dom (core : List C00NineProof_NormalizedCertificate.Block) (forb : Nat) :
    ∀ e ∈ pairGraph core forb, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2 :=
  fun e he => pairs_dom e (((prunePairs_sublist core 66 _).trans List.filter_sublist).subset he)

private lemma disjoint_pow2_iff (k m : Nat) :
    disjoint (1 <<< k) m = ((m / 2 ^ k) % 2 == 0) := by
  apply Bool.eq_iff_iff.mpr
  unfold disjoint
  simp only [beq_iff_eq]
  constructor
  · intro h
    have ht : ((1 <<< k) &&& m).testBit k = (0 : Nat).testBit k := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit] at ht
    simp only [decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at ht
    have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hjk : k = j
    · subst hjk; simp [Nat.testBit_eq_decide_div_mod_eq, h]
    · simp [hjk]

private def pairsGmp (forb : Nat) : List (Nat × Nat) :=
  (pairsPow.filter fun x => (forb / x.2) % 2 == 0).map Prod.fst

private lemma pairsGmp_eq (forb : Nat) :
    pairsGmp forb = pairs.filter fun e => disjoint (edgeMask e) forb := by
  unfold pairsGmp
  rw [← pairsPow_fst, List.filter_map]
  have hmap : ∀ (l : List ((Nat × Nat) × Nat)),
      (∀ x ∈ l, x.2 = 2 ^ (12 * x.1.1 + x.1.2)) →
      (l.filter fun x => (forb / x.2) % 2 == 0).map Prod.fst =
      l.filterMap fun x => if disjoint (edgeMask x.1) forb then some x.1 else none := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx := hl x (by simp)
      have heq : ((forb / x.2) % 2 == 0) = disjoint (edgeMask x.1) forb := by
        rw [hx]; unfold edgeMask; exact (disjoint_pow2_iff _ _).symm
      simp only [List.filter_cons, List.filterMap_cons, heq]
      cases disjoint (edgeMask x.1) forb <;> simp [ih fun y hy => hl y (by simp [hy])]
  rw [hmap pairsPow pairsPow_snd]
  clear hmap
  have hfm : ∀ l : List ((Nat × Nat) × Nat),
      (l.filterMap fun x => if disjoint (edgeMask x.1) forb then some x.1 else none) =
      (l.filter ((fun e => disjoint (edgeMask e) forb) ∘ Prod.fst)).map Prod.fst := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.filter_cons, List.map_cons, Function.comp_apply]
      by_cases h : disjoint (edgeMask x.1) forb = true <;> simp [h, ih]
  exact hfm pairsPow

private def blockDegPack (core : List C00NineProof_NormalizedCertificate.Block) : Nat :=
  let addV (v : Nat) (acc : Nat) : Nat :=
    let pv := p2 v
    let c := (core.filter fun b => (b.vertices / pv) % 2 == 1).length
    acc + c * p32 v
  addV 0 (addV 1 (addV 2 (addV 3 (addV 4 (addV 5 (addV 6 (addV 7 (addV 8 (addV 9 (addV 10 (addV 11 0)))))))))))

private lemma blockDeg_eq_gmp (core : List C00NineProof_NormalizedCertificate.Block) (v : Nat) (hv : v < 12) :
    (core.filter fun b => (b.vertices / p2 v) % 2 == 1).length = blockDegree core v := by
  unfold blockDegree
  congr 1
  apply List.filter_congr
  intro b _
  rw [bit_one_iff_testBit hv]
  have hdisj : ((b.vertices &&& (1 <<< v)) != 0) = b.vertices.testBit v := by
    have := disjoint_pow2_iff v b.vertices
    unfold disjoint at this
    rw [Nat.and_comm] at this
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (b.vertices / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : ((b.vertices &&& (1 <<< v)) == 0) <;> simp_all <;> omega
  exact hdisj.symm

private lemma deg32_add_mul_p32 {d u w c : Nat} (hu : u < 12) (hw : w < 12) (hd : deg32 d u + c < 32) :
    deg32 (d + c * p32 u) w = deg32 d w + (if w = u then c else 0) := by
  induction c generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have hk : deg32 (d + k * p32 u) u < 31 := by rw [ih hu (by omega)]; simp; omega
    rw [deg32_add_p32 hu hw hk, ih hw (by omega)]
    split_ifs <;> omega

private lemma deg32_blockDegPack (core : List C00NineProof_NormalizedCertificate.Block) (hc : core.length ≤ 14) :
    ∀ v < 12, deg32 (blockDegPack core) v = blockDegree core v := by
  have hle : ∀ v < 12, (core.filter fun b => (b.vertices / p2 v) % 2 == 1).length ≤ 14 := fun v _ =>
    (List.length_filter_le _ _).trans hc
  intro v hv
  unfold blockDegPack
  dsimp only
  have step (k : Nat) (hk : k < 12) (acc : Nat) (hacc : ∀ w < 12, w ≤ k → deg32 acc w = 0) :
      deg32 (acc + (core.filter fun b => (b.vertices / p2 k) % 2 == 1).length * p32 k) v =
      deg32 acc v + (if v = k then (core.filter fun b => (b.vertices / p2 k) % 2 == 1).length else 0) :=
    deg32_add_mul_p32 hk hv (by rw [hacc k hk le_rfl]; have := hle k hk; omega)
  have h0 : ∀ w < 12, deg32 0 w = 0 := fun w _ => by simp [deg32]
  have hgo (k : Nat) (hk : k < 12) (acc : Nat) (hacc : ∀ w < 12, w ≤ k → deg32 acc w = 0) :
      ∀ w < 12, w < k → deg32 (acc + (core.filter fun b => (b.vertices / p2 k) % 2 == 1).length * p32 k) w = 0 := by
    intro w hw hwk
    rw [deg32_add_mul_p32 hk hw (by rw [hacc k hk le_rfl]; have := hle k hk; omega), hacc w hw (le_of_lt hwk), if_neg (Nat.ne_of_lt hwk)]
  have h11 : ∀ w < 12, w < 11 → deg32 (0 + (core.filter fun b => (b.vertices / p2 11) % 2 == 1).length * p32 11) w = 0 := hgo 11 (by decide) 0 (fun w hw _ => h0 w hw)
  have h10 : ∀ w < 12, w < 10 → deg32 _ w = 0 := hgo 10 (by decide) _ (fun w hw h => h11 w hw (by omega))
  have h9  : ∀ w < 12, w < 9  → deg32 _ w = 0 := hgo 9  (by decide) _ (fun w hw h => h10 w hw (by omega))
  have h8  : ∀ w < 12, w < 8  → deg32 _ w = 0 := hgo 8  (by decide) _ (fun w hw h => h9  w hw (by omega))
  have h7  : ∀ w < 12, w < 7  → deg32 _ w = 0 := hgo 7  (by decide) _ (fun w hw h => h8  w hw (by omega))
  have h6  : ∀ w < 12, w < 6  → deg32 _ w = 0 := hgo 6  (by decide) _ (fun w hw h => h7  w hw (by omega))
  have h5  : ∀ w < 12, w < 5  → deg32 _ w = 0 := hgo 5  (by decide) _ (fun w hw h => h6  w hw (by omega))
  have h4  : ∀ w < 12, w < 4  → deg32 _ w = 0 := hgo 4  (by decide) _ (fun w hw h => h5  w hw (by omega))
  have h3  : ∀ w < 12, w < 3  → deg32 _ w = 0 := hgo 3  (by decide) _ (fun w hw h => h4  w hw (by omega))
  have h2  : ∀ w < 12, w < 2  → deg32 _ w = 0 := hgo 2  (by decide) _ (fun w hw h => h3  w hw (by omega))
  have h1  : ∀ w < 12, w < 1  → deg32 _ w = 0 := hgo 1  (by decide) _ (fun w hw h => h2  w hw (by omega))
  rw [step 0  (by decide) _ (fun w hw h => h1  w hw (by omega)),
      step 1  (by decide) _ (fun w hw h => h2  w hw (by omega)),
      step 2  (by decide) _ (fun w hw h => h3  w hw (by omega)),
      step 3  (by decide) _ (fun w hw h => h4  w hw (by omega)),
      step 4  (by decide) _ (fun w hw h => h5  w hw (by omega)),
      step 5  (by decide) _ (fun w hw h => h6  w hw (by omega)),
      step 6  (by decide) _ (fun w hw h => h7  w hw (by omega)),
      step 7  (by decide) _ (fun w hw h => h8  w hw (by omega)),
      step 8  (by decide) _ (fun w hw h => h9  w hw (by omega)),
      step 9  (by decide) _ (fun w hw h => h10 w hw (by omega)),
      step 10 (by decide) _ (fun w hw h => h11 w hw (by omega)),
      step 11 (by decide) _ (fun w hw _ => h0 w hw),
      h0 v hv]
  interval_cases v <;> simp [blockDeg_eq_gmp]

private def degPack (bd : Nat) : List (Nat × Nat) → Nat
  | [] => bd
  | (u, v) :: ps => degPack (bd + p32 u + p32 v) ps

private lemma deg32_degPack :
    ∀ (ps : List (Nat × Nat)) (bd : Nat),
      (∀ e ∈ ps, e.1 < 12 ∧ e.2 < 12 ∧ e.1 ≠ e.2) →
      (∀ v < 12, deg32 bd v + pairDegree ps v ≤ 30) →
      ∀ v < 12, deg32 (degPack bd ps) v = deg32 bd v + pairDegree ps v := by
  intro ps
  induction ps with
  | nil => intro bd _ _ v _; simp [degPack, pairDegree]
  | cons e ps ih =>
    rcases e with ⟨a, b⟩
    intro bd hdom hbd v hv
    have he : a < 12 ∧ b < 12 ∧ a ≠ b := hdom (a, b) (by simp)
    have hpd : ∀ w, pairDegree ((a, b) :: ps) w = pairDegree ps w + (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
      intro w; unfold pairDegree; simp only [List.filter_cons, incident]
      by_cases hwa : w = a
      · subst hwa; simp [he.2.2]
      · by_cases hwb : w = b
        · subst hwb; simp [hwa]
        · simp [hwa, hwb, Ne.symm hwa, Ne.symm hwb]
    have ha : deg32 bd a < 31 := by have := hbd a he.1; rw [hpd a] at this; simp at this; omega
    have hb : deg32 (bd + p32 a) b < 31 := by
      rw [deg32_add_p32 he.1 he.2.1 ha, if_neg he.2.2.symm, Nat.add_zero]
      have := hbd b he.2.1; rw [hpd b] at this; simp [he.2.2.symm] at this; omega
    have hbd' : ∀ w < 12, deg32 (bd + p32 a + p32 b) w + pairDegree ps w ≤ 30 := by
      intro w hw; rw [deg32_add_p32 he.2.1 hw hb, deg32_add_p32 he.1 hw ha]
      have := hbd w hw; rw [hpd w] at this; omega
    unfold degPack
    rw [ih (bd + p32 a + p32 b) (fun x hx => hdom x (by simp [hx])) hbd' v hv,
        deg32_add_p32 he.2.1 hv hb, deg32_add_p32 he.1 hv ha, hpd v]
    omega

private def pruneGmp (bd : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, ps => ps
  | n + 1, ps =>
    let d := degPack bd ps
    let kept := ps.filter fun (u, v) => 14 ≤ (d / p32 u) % 32 + (d / p32 v) % 32
    if kept.length == ps.length then ps else pruneGmp bd n kept

private lemma pruneGmp_eq (core : List C00NineProof_NormalizedCertificate.Block) (hc : core.length ≤ 14) :
    ∀ (n : Nat) (ps : List (Nat × Nat)),
      ps.Nodup → (∀ e ∈ ps, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2) →
      pruneGmp (blockDegPack core) n ps = prunePairs core n ps := by
  intro n
  induction n with
  | zero => intro ps _ _; rfl
  | succ n ih =>
    intro ps hnd hdom
    unfold pruneGmp prunePairs; dsimp only
    have hbd : ∀ v < 12, deg32 (blockDegPack core) v + pairDegree ps v ≤ 30 := by
      intro v hv
      rw [deg32_blockDegPack core hc v hv]
      have h1 : blockDegree core v ≤ 14 := (List.length_filter_le _ _).trans hc
      have h2 : pairDegree ps v ≤ 12 := pdeg_le_twelve ps v hnd hdom
      omega
    have hdom' : ∀ e ∈ ps, e.1 < 12 ∧ e.2 < 12 ∧ e.1 ≠ e.2 :=
      fun e he => let h := hdom e he; ⟨h.1, h.2.1, Nat.ne_of_lt h.2.2⟩
    have hfilt : (ps.filter fun (u, v) => 14 ≤ (degPack (blockDegPack core) ps / p32 u) % 32 + (degPack (blockDegPack core) ps / p32 v) % 32) =
        (ps.filter fun (u, v) => 14 ≤ (((List.range 12).map fun v => pairDegree ps v + blockDegree core v).toArray)[u]! +
          (((List.range 12).map fun v => pairDegree ps v + blockDegree core v).toArray)[v]!) := by
      apply List.filter_congr
      intro ⟨u, v⟩ huv
      have hd := hdom (u, v) huv
      have hdu : (degPack (blockDegPack core) ps / p32 u) % 32 = pairDegree ps u + blockDegree core u := by
        change deg32 _ u = _
        rw [deg32_degPack ps _ hdom' hbd u hd.1, deg32_blockDegPack core hc u hd.1, Nat.add_comm]
      have hdv : (degPack (blockDegPack core) ps / p32 v) % 32 = pairDegree ps v + blockDegree core v := by
        change deg32 _ v = _
        rw [deg32_degPack ps _ hdom' hbd v hd.2.1, deg32_blockDegPack core hc v hd.2.1, Nat.add_comm]
      have hgu : (((List.range 12).map fun w => pairDegree ps w + blockDegree core w).toArray)[u]! =
          pairDegree ps u + blockDegree core u := by
        rw [getElem!_pos _ _ (by simp [hd.1])]; simp [hd.1]
      have hgv : (((List.range 12).map fun w => pairDegree ps w + blockDegree core w).toArray)[v]! =
          pairDegree ps v + blockDegree core v := by
        rw [getElem!_pos _ _ (by simp [hd.2.1])]; simp [hd.2.1]
      simp only [hdu, hdv, hgu, hgv]
    rw [hfilt]
    by_cases hlen : (ps.filter fun (u, v) => 14 ≤ (((List.range 12).map fun v => pairDegree ps v + blockDegree core v).toArray)[u]! +
        (((List.range 12).map fun v => pairDegree ps v + blockDegree core v).toArray)[v]!).length = ps.length
    · simp only [beq_iff_eq, hlen, ↓reduceIte]
    · simp only [beq_iff_eq, hlen, ↓reduceIte]
      exact ih _ (hnd.filter _) (fun e he => hdom e (List.mem_filter.mp he).1)

private def pairGraphGmp (core : List C00NineProof_NormalizedCertificate.Block) (forb : Nat) : List (Nat × Nat) :=
  pruneGmp (blockDegPack core) 66 (pairsGmp forb)

private def pairGraphFast (core : List C00NineProof_NormalizedCertificate.Block) (forb : Nat) : List (Nat × Nat) :=
  if core.length ≤ 14 then pairGraphGmp core forb else pairGraph core forb

theorem pairGraphFast_eq (core : List C00NineProof_NormalizedCertificate.Block) (forb : Nat) :
    pairGraphFast core forb = pairGraph core forb := by
  unfold pairGraphFast pairGraphGmp pairGraph
  split_ifs with hc
  · rw [pairsGmp_eq]
    exact pruneGmp_eq core hc 66 _ (pairs_nodup.filter _) (fun e he => pairs_dom e (List.mem_filter.mp he).1)
  · rfl

private def enoughMaskGo (totD m : Nat) : Nat → Nat → Nat → Bool
  | 0, cnt, sm => decide (12 + cnt ≤ sm)
  | k + 1, cnt, sm =>
    if (m / p2 k) % 2 == 1 then enoughMaskGo totD m k (cnt + 1) (sm + (totD / p32 k) % 32)
    else enoughMaskGo totD m k cnt sm

private def enoughGmp (core : List C00NineProof_NormalizedCertificate.Block) (g : List (Nat × Nat)) : Bool :=
  let totD := degPack (blockDegPack core) g
  core.all fun b => enoughMaskGo totD b.vertices 12 0 0

private lemma enoughMaskGo_eq (totD m : Nat) :
    ∀ (n : Nat) (hn : n ≤ 12) (cnt sm : Nat),
      enoughMaskGo totD m n cnt sm =
      decide (12 + cnt + ((List.range n).filter m.testBit).length ≤
        sm + (((List.range n).filter m.testBit).map fun v => deg32 totD v).sum) := by
  intro n
  induction n with
  | zero => intro _ cnt sm; simp [enoughMaskGo]
  | succ k ih =>
    intro hk cnt sm
    unfold enoughMaskGo
    have hk12 : k < 12 := by omega
    rw [bit_one_iff_testBit hk12, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases htb : m.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ih (by omega) cnt sm
    · simp only [↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      change enoughMaskGo totD m k (cnt + 1) (sm + deg32 totD k) = _
      rw [ih (by omega) (cnt + 1) (sm + deg32 totD k)]
      simp only [decide_eq_decide]; omega

theorem enoughGmp_eq (core : List C00NineProof_NormalizedCertificate.Block) (g : List (Nat × Nat))
    (hc : core.length ≤ 14) (hnd : g.Nodup) (hdom : ∀ e ∈ g, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2) :
    enoughGmp core g =
      (let degrees := ((List.range 12).map fun v => pairDegree g v + blockDegree core v).toArray
       core.all fun b =>
         let pts := (List.range 12).filter b.vertices.testBit
         decide (12 + pts.length ≤ (pts.map fun v => degrees[v]!).sum)) := by
  unfold enoughGmp; dsimp only
  have hdom' : ∀ e ∈ g, e.1 < 12 ∧ e.2 < 12 ∧ e.1 ≠ e.2 :=
    fun e he => let h := hdom e he; ⟨h.1, h.2.1, Nat.ne_of_lt h.2.2⟩
  have hbd : ∀ v < 12, deg32 (blockDegPack core) v + pairDegree g v ≤ 30 := by
    intro v hv
    rw [deg32_blockDegPack core hc v hv]
    have h1 : blockDegree core v ≤ 14 := (List.length_filter_le _ _).trans hc
    have h2 : pairDegree g v ≤ 12 := pdeg_le_twelve g v hnd hdom
    omega
  have htot : ∀ v < 12, deg32 (degPack (blockDegPack core) g) v =
      (((List.range 12).map fun w => pairDegree g w + blockDegree core w).toArray)[v]! := by
    intro v hv
    rw [deg32_degPack g _ hdom' hbd v hv, deg32_blockDegPack core hc v hv, Nat.add_comm,
        getElem!_pos _ _ (by simp [hv])]
    simp [hv]
  congr 1; funext b
  rw [enoughMaskGo_eq _ _ 12 le_rfl 0 0, Nat.add_zero, Nat.zero_add]
  congr 1; congr 1
  congr 1
  apply List.map_congr_left
  intro v hv
  exact htot v (List.mem_range.mp (List.mem_filter.mp hv).1)

private def disjPows (forb : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => if (forb / p) % 2 == 0 then disjPows forb ps else false

private def disjMaskGmp (a b : Nat) : Bool :=
  let c (p : Nat) := !((a / p) % 2 == 1 && (b / p) % 2 == 1)
  c 1 && c 2 && c 4 && c 8 && c 16 && c 32 && c 64 && c 128 && c 256 && c 512 && c 1024 && c 2048

theorem disjMaskGmp_eq {a b : Nat} (ha : a < 4096) (hb : b < 4096) :
    disjMaskGmp a b = disjoint a b := by
  apply Bool.eq_iff_iff.mpr
  unfold disjMaskGmp disjoint
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne]
  have hbit : ∀ k < 12, ((a / 2 ^ k) % 2 ≠ 1 ∨ (b / 2 ^ k) % 2 ≠ 1) ↔ (a &&& b).testBit k = false := by
    intro k _
    rw [Nat.testBit_and, Bool.and_eq_false_iff, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    simp
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 12
    · rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      interval_cases k
      · exact (hbit 0 (by decide)).mp (by simpa using h0)
      · exact (hbit 1 (by decide)).mp (by simpa using h1)
      · exact (hbit 2 (by decide)).mp (by simpa using h2)
      · exact (hbit 3 (by decide)).mp (by simpa using h3)
      · exact (hbit 4 (by decide)).mp (by simpa using h4)
      · exact (hbit 5 (by decide)).mp (by simpa using h5)
      · exact (hbit 6 (by decide)).mp (by simpa using h6)
      · exact (hbit 7 (by decide)).mp (by simpa using h7)
      · exact (hbit 8 (by decide)).mp (by simpa using h8)
      · exact (hbit 9 (by decide)).mp (by simpa using h9)
      · exact (hbit 10 (by decide)).mp (by simpa using h10)
      · exact (hbit 11 (by decide)).mp (by simpa using h11)
    · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ k)))]
      simp
  · intro h
    have ht : ∀ k < 12, (a / 2 ^ k) % 2 ≠ 1 ∨ (b / 2 ^ k) % 2 ≠ 1 := fun k hk =>
      (hbit k hk).mpr (by rw [h]; simp)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simpa using ht 0 (by decide), by simpa using ht 1 (by decide)⟩,
      by simpa using ht 2 (by decide)⟩, by simpa using ht 3 (by decide)⟩,
      by simpa using ht 4 (by decide)⟩, by simpa using ht 5 (by decide)⟩,
      by simpa using ht 6 (by decide)⟩, by simpa using ht 7 (by decide)⟩,
      by simpa using ht 8 (by decide)⟩, by simpa using ht 9 (by decide)⟩,
      by simpa using ht 10 (by decide)⟩, by simpa using ht 11 (by decide)⟩

private def orPow (acc p : Nat) : Nat :=
  if (acc / p) % 2 == 0 then acc + p else acc

lemma orPow_eq (acc k : Nat) : orPow acc (2 ^ k) = acc ||| (1 <<< k) := by
  unfold orPow
  by_cases h : ((acc / 2 ^ k) % 2 == 0) = true
  · rw [if_pos h]
    have hd : disjoint (1 <<< k) acc = true := (disjoint_pow2_iff k acc).trans h
    have hd' : disjoint acc (1 <<< k) = true := by unfold disjoint at hd ⊢; rwa [Nat.and_comm]
    rw [or_eq_add_of_disjoint hd', Nat.shiftLeft_eq, Nat.one_mul]
  · rw [if_neg h]
    have htb : acc.testBit k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have hlt : (acc / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hne : (acc / 2 ^ k) % 2 ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0)
      omega
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hkj : k = j
    · subst hkj; simp [htb]
    · simp [hkj]

private def pairIdx (vs : List Nat) : List Nat :=
  vs.flatMap fun u => vs.filterMap fun v => if u < v then some (12 * u + v) else none

private def edgePows (vs : List Nat) : List Nat :=
  (pairIdx vs).map p2e

private def blockGmp (vs : List Nat) : Block where
  vertices := vs.foldl (fun s v => orPow s (p2 v)) 0
  edges := (edgePows vs).foldl orPow 0

private lemma pairMasks_eq_map (vs : List Nat) :
    pairMasks vs = (pairIdx vs).map (fun k => 1 <<< k) := by
  unfold pairMasks pairIdx
  rw [List.map_flatMap]
  congr 1; funext u
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.filterMap_cons]
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte, List.map_cons, ih]
      unfold edge
      rw [Nat.min_eq_left huv.le, Nat.max_eq_right huv.le]
    · simp only [huv, ↓reduceIte, ih]

private lemma pairIdx_dom (vs : List Nat) (hvs : ∀ v ∈ vs, v < 12) :
    ∀ k ∈ pairIdx vs, ∃ a b, a < 12 ∧ b < 12 ∧ a < b ∧ k = 12 * a + b := by
  intro k hk
  obtain ⟨u, hu, hkv⟩ := List.mem_flatMap.mp hk
  obtain ⟨v, hv, hif⟩ := List.mem_filterMap.mp hkv
  by_cases huv : u < v
  · rw [if_pos huv] at hif
    exact ⟨u, v, hvs u hu, hvs v hv, huv, (Option.some.inj hif).symm⟩
  · rw [if_neg huv] at hif; cases hif

theorem blockGmp_eq (vs : List Nat) (hvs : ∀ v ∈ vs, v < 12) :
    blockGmp vs = block vs := by
  unfold blockGmp block
  congr 1
  · have hv : ∀ (l : List Nat) (acc : Nat), (∀ v ∈ l, v < 12) →
        l.foldl (fun s v => orPow s (p2 v)) acc = l.foldl (fun s v => s ||| (1 <<< v)) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons v l ih =>
        intro acc hl
        simp only [List.foldl_cons, p2_eq (hl v (by simp)), orPow_eq]
        exact ih _ (fun x hx => hl x (by simp [hx]))
    exact hv vs 0 hvs
  · rw [edgePows, List.foldl_map, pairMasks_eq_map, List.foldl_map]
    have he : ∀ (ks : List Nat) (acc : Nat),
        (∀ k ∈ ks, ∃ a b, a < 12 ∧ b < 12 ∧ a < b ∧ k = 12 * a + b) →
        ks.foldl (fun s k => orPow s (p2e k)) acc = ks.foldl (fun s k => s ||| (1 <<< k)) acc := by
      intro ks
      induction ks with
      | nil => intro _ _; rfl
      | cons k ks ih =>
        intro acc hdom
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hdom k (by simp)
        simp only [List.foldl_cons, p2e_eq ha hb hab, orPow_eq]
        exact ih _ (fun x hx => hdom x (by simp [hx]))
    exact he (pairIdx vs) 0 (pairIdx_dom vs hvs)

private lemma disjoint_or_right (a b c : Nat) :
    disjoint a (b ||| c) = (disjoint a b && disjoint a c) := by
  apply Bool.eq_iff_iff.mpr
  unfold disjoint
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all
    · apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro k
    have hk1 := congrArg (fun n => n.testBit k) h1
    have hk2 := congrArg (fun n => n.testBit k) h2
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk1 hk2 ⊢
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

theorem disjPows_eq (forb : Nat) (vs : List Nat) (hvs : ∀ v ∈ vs, v < 12) :
    disjPows forb (edgePows vs) = disjoint forb (block vs).edges := by
  unfold edgePows block
  dsimp only
  rw [pairMasks_eq_map, List.foldl_map]
  have hgo : ∀ (ks : List Nat) (acc : Nat),
      (∀ k ∈ ks, ∃ a b, a < 12 ∧ b < 12 ∧ a < b ∧ k = 12 * a + b) →
      (disjoint forb acc && disjPows forb (ks.map p2e)) =
      disjoint forb (ks.foldl (fun s k => s ||| (1 <<< k)) acc) := by
    intro ks
    induction ks with
    | nil => intro acc _; simp [disjPows]
    | cons k ks ih =>
      intro acc hdom
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hdom k (by simp)
      simp only [List.map_cons, disjPows, p2e_eq ha hb hab, List.foldl_cons]
      rw [← ih (acc ||| (1 <<< (12 * a + b))) (fun x hx => hdom x (by simp [hx])), disjoint_or_right]
      have hd : ((forb / 2 ^ (12 * a + b)) % 2 == 0) = disjoint forb (1 <<< (12 * a + b)) := by
        rw [← disjoint_pow2_iff]; unfold disjoint; rw [Nat.and_comm]
      rw [hd]
      cases disjoint forb acc <;> cases disjoint forb (1 <<< (12 * a + b)) <;> simp
  have h0 := hgo (pairIdx vs) 0 (pairIdx_dom vs hvs)
  have hz : disjoint forb 0 = true := by unfold disjoint; simp
  simpa only [hz, Bool.true_and] using h0

theorem block_verts_lt (vs : List Nat) (hvs : ∀ v ∈ vs, v < 12) :
    (block vs).vertices < 4096 := by
  unfold block; dsimp only
  have hgo : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ 12 → (∀ v ∈ l, v < 12) →
      l.foldl (fun s v => s ||| (1 <<< v)) acc < 2 ^ 12 := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons v l ih =>
      intro acc ha hl
      have hv : v < 12 := hl v (by simp)
      have h1 : (1 <<< v) < 2 ^ 12 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hv
      exact ih _ (Nat.or_lt_two_pow ha h1) (fun x hx => hl x (by simp [hx]))
  exact hgo vs 0 (by decide) hvs

end C00NineProof_GmpAccel
end

section
/- Enumerate the maximal pair graphs used by the eight-block witness tables. -/

open Finset C00NineProof_CliqueColumns C00NineProof_NormalizedCertificate
open C00NineProof_NormalizedCertificate (block allPairs quads disjoint unionEdges)
open C00NineProof_EightQuadFourCheck (rowsFromColumns withPrivatePoints pairs edgeMask pairDegree prunePairs)

namespace C00NineProof_EightPotentialEnumerate

private def coreRows (q : Nat) (cols : List Column) : List (List (List Nat)) :=
  withPrivatePoints (rowsFromColumns cols) cols.length q

private def triplesWithX : List (List Nat) :=
  (allPairs (List.range 11)).map fun p => p ++ [11]

private abbrev pairGraph := C00NineProof_EightPairPruning.pairGraph

private def checkGraph (table : C00NineProof_EightPotentialKernel.Table) (core : List Block) (last : Block) (forbidden : Nat) : Bool :=
  let graph := pairGraph core forbidden
  let masks := (core.map Block.vertices).toArray
  if pairDegree graph 11 < 9 then true else
    (List.range 7).all fun c =>
      !(disjoint masks[c]! last.vertices) || C00NineProof_EightPotentialKernel.checkedTable table ⟨masks, graph, c⟩

private def checkQuad (table : C00NineProof_EightPotentialKernel.Table) (core : List Block) (last : Block)
    (forbidden : Nat) (extra : Block) : Bool :=
  if disjoint forbidden extra.edges && disjoint extra.vertices (1 <<< 11) then
    checkGraph table core last (forbidden ||| extra.edges)
  else true

private def checkTx (table : C00NineProof_EightPotentialKernel.Table) (q : Nat) (rows : List (List Nat)) (distinguished : List Nat) : Bool :=
  let last := block distinguished
  let core := rows.map block ++ [last]
  match unionEdges core with
  | none => true
  | some forbidden =>
    if q = 0 then quads.all (checkQuad table core last forbidden)
    else checkGraph table core last forbidden

private def checkWindow (table : C00NineProof_EightPotentialKernel.Table) (q start count : Nat) : Bool :=
  ((triplesWithX.drop start).take count).all fun tx =>
    C00NineProof_EightCanonicalColumns.templates.all fun cols =>
      (coreRows q cols).all fun rows => checkTx table q rows tx

theorem some_witness {table : C00NineProof_EightPotentialKernel.Table} {core : List Block} {tx : Block} {forbidden c : Nat}
    (h : checkGraph table core tx forbidden = true) (hx : 9 ≤ pairDegree (pairGraph core forbidden) 11)
    (hc : c < 7) (hd : disjoint ((core.map Block.vertices).toArray)[c]! tx.vertices = true) :
    Nonempty (C00NineProof_EightPotentialKernel.Witness ⟨(core.map Block.vertices).toArray, pairGraph core forbidden, c⟩) := by
  unfold checkGraph at h
  rw [if_neg (Nat.not_lt.mpr hx)] at h
  have hp := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  exact C00NineProof_EightPotentialKernel.checked_witness (by simpa only [hd, Bool.not_true, Bool.false_or] using hp)

theorem windows_cover {table : C00NineProof_EightPotentialKernel.Table} {q : Nat}
    (h : ∀ i : Fin 55, checkWindow table q i.val 1 = true) :
    checkWindow table q 0 55 = true := by
  have hlen : triplesWithX.length = 55 := by decide +kernel
  unfold checkWindow
  rw [List.drop_zero, List.take_of_length_le (by rw [hlen])]
  apply List.all_eq_true.mpr
  intro tx htx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htx
  let j : Fin 55 := ⟨i, by rwa [← hlen]⟩
  have hj := h j
  unfold checkWindow at hj
  change ((triplesWithX.drop i).take 1).all _ = true at hj
  rw [List.drop_eq_getElem_cons hi] at hj
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true] at hj
  exact hj

theorem check_layout {table : C00NineProof_EightPotentialKernel.Table} {q : Nat} (h : checkWindow table q 0 55 = true)
    {cols : List Column} (hc : cols ∈ C00NineProof_EightCanonicalColumns.templates)
    {rows : List (List Nat)} (hr : rows ∈ coreRows q cols)
    {tx : List Nat} (ht : tx ∈ triplesWithX) : checkTx table q rows tx = true := by
  have hlen : triplesWithX.length = 55 := by decide +kernel
  unfold checkWindow at h
  rw [List.drop_zero, List.take_of_length_le (by rw [hlen])] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h tx ht) cols hc) rows hr

end C00NineProof_EightPotentialEnumerate
end

section
/- A list of the twelve points gives canonical consecutive labels to
each consecutive segment of the list. -/

open Finset C00NineProof_EncodedFamily
open scoped Classical

namespace C00NineProof_OrderedPointLabels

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

end C00NineProof_OrderedPointLabels
end

section
/- Label the shared columns first, then the private points of each row,
and put the distinguished point at label eleven. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport C00NineProof_CliquePointBudget C00NineProof_EncodedFamily
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_CliqueColumnTransport (mem_column distinct_rows)

namespace C00NineProof_CliqueSharedLabels

variable {D : Circumstances}

private theorem recover_columns (row : Row → Large D) (hr : Function.Injective row)
    (x : V) {cols : List Column} (hperm : cols.Perm (columns row)) :
    ∃ points : List V, points.Perm (shared row).toList ∧ points.map (column row) = cols := by
  classical
  let pick (c : Column) := if h : ∃ v ∈ shared row, column row v = c then Classical.choose h else x
  have hpick (c : Column) (hc : c ∈ cols) : pick c ∈ shared row ∧ column row (pick c) = c := by
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (hperm.mem_iff.mp hc)
    have hx : ∃ v ∈ shared row, column row v = c := ⟨v, mem_toList.mp hv, he⟩
    change (if h : ∃ v ∈ shared row, column row v = c then Classical.choose h else x) ∈ shared row ∧ _
    simp only [dif_pos hx, pick]
    exact Classical.choose_spec hx
  have hmap : (cols.map pick).map (column row) = cols := by
    rw [List.map_map]
    calc
      _ = cols.map id := List.map_congr_left fun c hc => (hpick c hc).2
      _ = cols := List.map_id _
  have hperm' := hperm.map pick
  have hOn (v : V) (hv : v ∈ (shared row).toList) : pick (column row v) = v := by
    have hm : column row v ∈ cols := hperm.mem_iff.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact distinct_rows hr (hpick _ hm).1 (hpick _ hm).2
  have hBack : (columns row).map pick = (shared row).toList := by
    unfold columns
    rw [List.map_map]
    calc
      _ = (shared row).toList.map id := List.map_congr_left hOn
      _ = _ := List.map_id _
  exact ⟨cols.map pick, hBack ▸ hperm', hmap⟩

private def prefixCost (row : Row → Large D) (i : Row) : Nat :=
  (((List.finRange 7).take i.val).map fun j => (privatePoints row j).card).sum

private structure Labeling (row : Row → Large D) (cols : List Column) (x : V) where
  label : V ≃ Fin 12
  distinguished : (label x).val = 11
  shared_below : ∀ v ∈ shared row, (label v).val < cols.length
  shared_index : ∀ (j : Nat) (hj : j < cols.length) (i : Row),
    i ∈ cols[j] ↔ ∃ v ∈ (row i).1, (label v).val = j
  private_interval : ∀ i : Row, Encodes label.toEmbedding
    (List.range' (cols.length + prefixCost row i) (privatePoints row i).card) (privatePoints row i)

private theorem segment_of_eq (L A B C : List V) (hN : L.Nodup)
    (hL : L.length = 12) (he : L = A ++ B ++ C) :
    Encodes (C00NineProof_OrderedPointLabels.label L hN hL (by decide)).toEmbedding
      (List.range' A.length B.length) B.toFinset := by
  subst L
  exact C00NineProof_OrderedPointLabels.segment A B C hN hL (by decide)

set_option maxHeartbeats 1800000 in
theorem normalize (row : Row → Large D) (hr : Function.Injective row)
    (x : V) (hx : ∀ i, x ∉ (row i).1) {cols : List Column}
    (hperm : cols.Perm (columns row)) : Nonempty (Labeling row cols x) := by
  obtain ⟨sharedList, hp, hcol⟩ := recover_columns row hr x hperm
  let parts (i : Row) := (privatePoints row i).toList
  let privateList := (List.finRange 7).flatMap parts
  let front := sharedList ++ privateList
  let remaining := ((univ : Finset V) \ insert x front.toFinset).toList
  let points := front ++ remaining ++ [x]
  have hShared v : v ∈ sharedList ↔ v ∈ shared row := (hp.mem_iff).trans mem_toList
  have hPriv v : v ∈ privateList ↔ ∃ i, v ∈ privatePoints row i := by
    simp [privateList, parts]
  have hsN : sharedList.Nodup := hp.nodup_iff.mpr (nodup_toList _)
  have hpN : privateList.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => nodup_toList _, ?_⟩
    exact (List.nodup_finRange 7).imp (fun {i j} hne =>
      fun v hi hj => disjoint_left.mp (private_disjoint row hne) (mem_toList.mp hi) (mem_toList.mp hj))
  have hpref : front.Nodup := by
    refine List.nodup_append.mpr ⟨hsN, hpN, fun v hvs w hwp he => ?_⟩
    obtain ⟨i, hi⟩ := (hPriv v).mp (he.symm ▸ hwp)
    exact (mem_sdiff.mp hi).2 ((hShared v).mp hvs)
  have hxS : x ∉ sharedList := by
    intro h
    have hm := (mem_filter.mp ((hShared x).mp h)).2
    have he : column row x = ∅ := by ext i; simp [mem_column, hx i]
    rw [he, card_empty] at hm
    omega
  have hxP : x ∉ front := fun h => by
    rcases List.mem_append.mp h with hs | hp'
    · exact hxS hs
    · obtain ⟨i, hi⟩ := (hPriv x).mp hp'
      exact hx i (mem_sdiff.mp hi).1
  have hrp (v : V) (hv : v ∈ remaining) : v ≠ x ∧ v ∉ front := by
    have h := (mem_sdiff.mp (mem_toList.mp hv)).2
    simpa [List.mem_toFinset] using h
  have hN : points.Nodup := by
    refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
    · exact List.nodup_append.mpr ⟨hpref, nodup_toList _, fun v hv w hw he => (hrp w hw).2 (he ▸ hv)⟩
    · intro v hv w hw he
      have hvx : v = x := he.trans (List.mem_singleton.mp hw)
      rw [hvx] at hv
      exact (List.mem_append.mp hv).elim hxP (fun hr => (hrp x hr).1 rfl)
  have hAll : points.toFinset = univ := by
    ext v
    simp only [mem_univ, iff_true, List.mem_toFinset]
    by_cases hv : v = x
    · simp [points, hv]
    · by_cases hP : v ∈ front
      · simp [points, hP]
      · have hm : v ∈ remaining := mem_toList.mpr (mem_sdiff.mpr
          ⟨mem_univ _, by simp [hv, List.mem_toFinset, hP]⟩)
        simp [points, hm]
  have hL : points.length = 12 := by
    rw [← List.toFinset_card_of_nodup hN, hAll, card_univ]
    decide
  let lab := C00NineProof_OrderedPointLabels.label points hN hL (by decide)
  have hlast : (front ++ remaining).length = 11 := by simp only [points, List.length_append, List.length_singleton] at hL ⊢; omega
  have hxLab : (lab x).val = 11 := by
    have he : points[11]'(by omega) = x := by
      change ((front ++ remaining) ++ [x])[11]'(by rw [List.length_append, hlast]; simp) = x
      rw [List.getElem_append_right (by omega)]
      simp [hlast]
    let j : Fin points.length := ⟨11,by omega⟩
    have h := C00NineProof_OrderedPointLabels.label_get points hN hL (by decide) j
    have hxGet : points.get j = x := he
    simpa only [hxGet] using h
  have hsl : sharedList.length = cols.length := by rw [← hcol, List.length_map]
  have labShared (j : Nat) (hj : j < sharedList.length) :
      (lab sharedList[j]).val = j := by
    have hPj : j < points.length := by simp only [points, front, List.length_append]; omega
    have he : points[j] = sharedList[j] := by
      change (((sharedList ++ privateList) ++ remaining) ++ [x])[j] = sharedList[j]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left hj]
    have hh := C00NineProof_OrderedPointLabels.label_get points hN hL (by decide) ⟨j, hPj⟩
    change (lab points[j]).val = j at hh
    rwa [he] at hh
  refine ⟨⟨lab, hxLab, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hShared v).mpr hv)
    rw [labShared j hj, ← hsl]
    exact hj
  · intro j hj i
    have hsj : j < sharedList.length := by omega
    let v := sharedList[j]
    have hv : column row v = cols[j] := by
      have hh := congrArg (fun l : List Column => l[j]!) hcol
      simpa [v, hsj, hj] using hh
    have hvLab : (lab v).val = j := labShared j hsj
    rw [← hv, mem_column]
    exact ⟨fun h => ⟨v, h, hvLab⟩, fun ⟨w, hw, he⟩ =>
      lab.injective (Fin.ext (he.trans hvLab.symm)) ▸ hw⟩
  · intro i
    let rows := List.finRange 7
    let A := sharedList ++ (rows.take i.val).flatMap parts
    let B := parts i
    let C := (rows.drop (i.val + 1)).flatMap parts ++ remaining ++ [x]
    have hrI : i.val < rows.length := by simpa [rows] using i.isLt
    have hrGet : rows[i.val] = i := by simp [rows]
    have hsplit : rows = rows.take i.val ++ i :: rows.drop (i.val + 1) := by
      calc rows = rows.take i.val ++ rows.drop i.val := (List.take_append_drop i.val rows).symm
        _ = rows.take i.val ++ i :: rows.drop (i.val + 1) := by rw [List.drop_eq_getElem_cons hrI, hrGet]
    have hparts : privateList = (rows.take i.val).flatMap parts ++
        parts i ++ (rows.drop (i.val + 1)).flatMap parts := by
      change rows.flatMap parts = _
      nth_rw 1 [hsplit]
      simp [List.flatMap_append, List.append_assoc]
    have hpoint : points = A ++ B ++ C := by
      simp [points, front, A, B, C, hparts, List.append_assoc]
    have hEA : A.length = cols.length + prefixCost row i := by
      simp [A, prefixCost, rows, parts, List.length_flatMap, hsl]
    have hB : B.length = (privatePoints row i).card := length_toList _
    have hB' : B.toFinset = privatePoints row i := toList_toFinset _
    have he := segment_of_eq points A B C hN hL hpoint
    rw [hEA, hB, hB'] at he
    exact he

end C00NineProof_CliqueSharedLabels
end

section
/- Encode each clique block as its shared labels followed by its own private interval. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport C00NineProof_CliquePointBudget
  C00NineProof_CliqueSharedLabels C00NineProof_EncodedFamily
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightQuadFourCheck (rowsFromColumns)
open C00NineProof_CliquePointBudget (countRow_eq private_card)

namespace C00NineProof_CliqueFilledRows

variable {D : Circumstances}

private def sharedRow (cols : List Column) (i : Row) : List Nat :=
  cols.zipIdx.filterMap fun (c, j) => if i ∈ c then some j else none

private def privateRow (row : Row → Large D) (cols : List Column) (i : Row) : List Nat :=
  List.range' (cols.length + prefixCost row i) (privatePoints row i).card

private def points (row : Row → Large D) (cols : List Column) (i : Row) : List Nat :=
  sharedRow cols i ++ privateRow row cols i

theorem sharedLength (cols : List Column) (i : Row) :
    (sharedRow cols i).length = countRow i cols := by
  unfold sharedRow countRow
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  have h : (fun (p : Column × Nat) => (if i ∈ p.1 then some p.2 else none).isSome) =
      fun p => decide (i ∈ p.1) := by
    funext p
    split <;> simp_all
  rw [h]; change List.countP ((fun c => decide (i ∈ c)) ∘ Prod.fst) cols.zipIdx = _; rw [← List.countP_map, List.zipIdx_map_fst]

private theorem mem_sharedRow {cols : List Column} {i : Row} {j : Nat} :
    j ∈ sharedRow cols i ↔ ∃ h : j < cols.length, i ∈ cols[j] := by
  unfold sharedRow
  constructor
  · intro hm
    obtain ⟨⟨c, n⟩, hn, h⟩ := List.mem_filterMap.mp hm
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hn
    obtain ⟨hn, rfl⟩ := hn
    by_cases hic : i ∈ cols[n]
    · simp [hic] at h
      subst h
      exact ⟨hn, hic⟩
    · simp [hic] at h
  · rintro ⟨hj, hi⟩
    apply List.mem_filterMap.mpr
    exact ⟨(cols[j], j), List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩), by simp [hi]⟩

theorem encoded (row : Row → Large D) {cols : List Column} {x : V}
    (L : Labeling row cols x) (i : Row) :
    Encodes L.label.toEmbedding (points row cols i) (row i).1 := by
  intro j
  rw [points, List.mem_append]
  constructor
  · rintro (hs | hp)
    · obtain ⟨hj, hi⟩ := mem_sharedRow.mp hs
      exact (L.shared_index j hj i).mp hi
    · obtain ⟨v, hv, he⟩ := (L.private_interval i j).mp hp
      exact ⟨v, (mem_sdiff.mp hv).1, he⟩
  · rintro ⟨v, hv, rfl⟩
    by_cases hS : v ∈ shared row
    · have hb := L.shared_below v hS
      exact Or.inl (mem_sharedRow.mpr ⟨hb, (L.shared_index _ hb i).mpr ⟨v, hv, rfl⟩⟩)
    · exact Or.inr ((L.private_interval i ((L.label v).val)).mpr ⟨v, mem_sdiff.mpr ⟨hv, hS⟩, rfl⟩)

theorem sizes (row : Row → Large D) {cols : List Column}
    (hperm : cols.Perm (columns row)) (i : Row) :
    (sharedRow cols i).length + (privatePoints row i).card = (row i).1.card := by
  rw [sharedLength]
  have hc := (hperm.filter (i ∈ ·)).length_eq
  change countRow i cols = countRow i (columns row) at hc
  rw [hc, Nat.add_comm]
  exact private_card row i

end C00NineProof_CliqueFilledRows
end

section
/- The normalized lists occur in the finite private-point enumeration. -/

open Finset C00NineProof_CliqueColumns C00NineProof_CliqueColumnTransport C00NineProof_CliquePointBudget C00NineProof_CliqueFilledRows
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (large_max)
open C00NineProof_EightQuadFourCheck (rowsFromColumns withPrivatePoints)

namespace C00NineProof_CliqueFillingComplete

private def fill : List (List Nat × Nat) → Nat → List (List Nat)
  | [], _ => []
  | (r, n) :: tail, start => (r ++ List.range' start n) :: fill tail (start + n)

private theorem length_fill (rows : List (List Nat × Nat)) (start : Nat) :
    (fill rows start).length = rows.length := by
  induction rows generalizing start with
  | nil => rfl
  | cons a tail ih => simp [fill, ih]

private theorem fill_get (rows : List (List Nat × Nat)) (start j : Nat)
    (hj : j < rows.length) :
    (fill rows start)[j]'(by rw [length_fill]; exact hj) =
      rows[j].1 ++ List.range' (start + (((rows.take j).map Prod.snd).sum)) rows[j].2 := by
  induction rows generalizing j start with
  | nil => simp at hj
  | cons a tail ih =>
    cases j with
    | zero => simp [fill]
    | succ j =>
      have ht : j < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj
      rcases a with ⟨r, n⟩
      simpa [fill, Nat.add_assoc] using ih (start + n) j ht

private theorem fill_mem (rows : List (List Nat × Nat)) (next : Nat)
    (hvalid : ∀ a ∈ rows, a.1.length + a.2 = 3 ∨ a.1.length + a.2 = 4)
    (hbound : next + (rows.map Prod.snd).sum ≤ 11) :
    fill rows next ∈ withPrivatePoints (rows.map Prod.fst) next
      ((rows.map fun p => p.1.length + p.2 - 3).sum) := by
  induction rows generalizing next with
  | nil => simp [fill, withPrivatePoints]
  | cons a tail ih =>
    rcases a with ⟨r, n⟩
    let k := r.length + n
    have hk : k = 3 ∨ k = 4 := hvalid (r, n) (by simp)
    let left := (tail.map fun p => p.1.length + p.2 - 3).sum
    have hn : k - r.length = n := by simp [k]
    have hnext : next + n ≤ 11 := by simp only [List.map_cons, List.sum_cons] at hbound; omega
    have htail : next + n + (tail.map Prod.snd).sum ≤ 11 := by
      simpa only [List.map_cons, Prod.snd, List.sum_cons, Nat.add_assoc] using hbound
    change ((r ++ List.range' next n) :: fill tail (next + n)) ∈
      withPrivatePoints (r :: tail.map Prod.fst) next ((k - 3) + left)
    unfold withPrivatePoints
    apply List.mem_flatMap.mpr
    refine ⟨k, by simpa using hk, ?_⟩
    simp only [k, hn, hnext, Nat.le_add_right, decide_true, Bool.and_self, if_true,
      Nat.add_sub_cancel_left, List.mem_map]
    exact ⟨_, ih (next + n) (fun p hp => hvalid p (by simp [hp])) htail, rfl⟩

private def rowQuads {D : Circumstances} (row : Row → Large D) : Nat :=
  ((List.finRange 7).map fun i => (row i).1.card - 3).sum

set_option maxHeartbeats 1600000 in
theorem complete {D : Circumstances} (row : Row → Large D) (x : V)
    (hx : ∀ i, x ∉ (row i).1)
    {cols : List Column} (hperm : cols.Perm (columns row)) :
    (List.ofFn fun i => points row cols i) ∈
      withPrivatePoints (rowsFromColumns cols) cols.length (rowQuads row) := by
  let L := (List.finRange 7).map fun i => (sharedRow cols i, (privatePoints row i).card)
  have hvalid : ∀ a ∈ L, a.1.length + a.2 = 3 ∨ a.1.length + a.2 = 4 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rw [sizes row hperm i]
    have hl := (mem_filter.mp (row i).2).2
    have hu := large_max D (row i)
    omega
  have hc := actualPoints_le_eleven row x hx
  rw [← hperm.length_eq] at hc
  have hbound : cols.length + (L.map Prod.snd).sum ≤ 11 := by
    simpa only [L, List.map_map, Function.comp_def, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange] using hc
  have hsum : ((L.map fun p => p.1.length + p.2 - 3).sum) = rowQuads row := by
    unfold rowQuads
    simp only [L, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun i _ => by rw [sizes row hperm i]
  have hrows : L.map Prod.fst = rowsFromColumns cols := by
    simp [L, rowsFromColumns, sharedRow, List.map_map, Function.comp_def]
  have hf : fill L cols.length = (List.ofFn fun i => points row cols i) := by
    apply List.ext_get
    · rw [length_fill, List.length_ofFn]
      simp [L]
    · intro j hj hk
      have hjL : j < L.length := by simpa only [length_fill] using hj
      have hj7 : j < 7 := by simpa only [List.length_ofFn] using hk
      have h := fill_get L cols.length j hjL
      rw [List.get_ofFn]
      have hL_j : L[j]'hjL = (sharedRow cols ⟨j, hj7⟩, (privatePoints row ⟨j, hj7⟩).card) := by
        simp only [L, List.getElem_map, List.getElem_finRange]; rfl
      have hprefix : ((L.take j).map Prod.snd).sum = C00NineProof_CliqueSharedLabels.prefixCost row ⟨j, hj7⟩ := by
        simp [L, C00NineProof_CliqueSharedLabels.prefixCost, ← List.map_take, List.map_map, Function.comp_def]
      have hcast : Fin.cast (List.length_ofFn (f := fun i => points row cols i)) ⟨j, hk⟩ = (⟨j, hj7⟩ : Row) := rfl
      rw [List.get_eq_getElem, hcast]
      simpa only [points, privateRow, hL_j, hprefix] using h
  have h := fill_mem L cols.length hvalid hbound
  rw [hrows, hsum, hf] at h
  exact h

end C00NineProof_CliqueFillingComplete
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
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear)

namespace C00NineProof_EightFreeCover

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

end C00NineProof_EightFreeCover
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

namespace C00NineProof_EightPotentialTransport

private def upperPotential (P : S) (A : Assign) : Nat :=
  ∑ v : V, PairDegree (P \ A.image Prod.fst) v * PairDegree (P \ A.image Prod.fst) v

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
    C00NineProof_EightFreeCover.some_two_high_neighbors D hc h8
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

end C00NineProof_EightPotentialTransport
end

section
/- A permutation of points and colors preserves the assignment potential. -/

open Finset
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightPotentialTransport (upperPotential)

namespace C00NineProof_EightPotentialLabels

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
  exact C00NineProof_EightPotentialTransport.transfer D Q hM mapped hO hD hlower hB

end C00NineProof_EightPotentialLabels
end

section
/- Decode a checked numerical assignment and apply it to the actual pair graph. -/

open Finset E19H4Absorb7Pd9 C00NineProof_EightPotentialKernel
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightPotentialTransport (upperPotential)
open C00NineProof_EightQuadFourCheck (pairDegree incident)
open C00NineProof_EightPotentialKernel (vertices)
open C00NineProof_NormalizedCertificate (disjoint)

namespace C00NineProof_EightWitnessTransport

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
  refine C00NineProof_EightPotentialLabels.transfer D e k (graphOf c.graph) (assignOf w.assignment)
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

end C00NineProof_EightWitnessTransport
end

section
/- Encode a pair by its two ordered point labels, preserving
incidence and the pair degree count. -/

open Finset C00NineProof_EncodedFamily
open scoped Classical

namespace C00NineProof_PairCoordinates

variable {V : Type} [DecidableEq V]

private noncomputable def points (l : V ↪ Fin 12) (p : Finset V) : List Nat :=
  (p.map ⟨fun v => (l v).val, fun _ _ h => l.injective (Fin.ext h)⟩).sort

private theorem point_mem (l : V ↪ Fin 12) (p : Finset V) (i : Nat) :
    i ∈ points l p ↔ ∃ v ∈ p, (l v).val = i := by
  rw [points, mem_sort, mem_map]
  rfl

private theorem two_points (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    ∃ a b : Nat, points l p = [a, b] ∧ a < b ∧ b < 12 := by
  have hlen : (points l p).length = 2 := by rw [points, length_sort, card_map, hp]
  have hsort : (points l p).Pairwise (· < ·) := by unfold points; exact (sortedLT_sort _).pairwise
  rcases he : points l p with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  all_goals try simp [he] at hlen
  refine ⟨a, b, rfl, ?_, ?_⟩
  · rw [he] at hsort
    exact (List.pairwise_cons.mp hsort).1 b (by simp)
  · obtain ⟨v, _, e⟩ := (point_mem l p b).mp (by simp [he])
    exact e ▸ (l v).isLt

private noncomputable def pair (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) : Nat × Nat :=
  (Classical.choose (two_points l p hp), Classical.choose (Classical.choose_spec (two_points l p hp)))

private theorem pair_spec (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    points l p = [(pair l p hp).1, (pair l p hp).2] ∧
      (pair l p hp).1 < (pair l p hp).2 ∧ (pair l p hp).2 < 12 :=
  Classical.choose_spec (Classical.choose_spec (two_points l p hp))

theorem ordered (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    (pair l p hp).1 < (pair l p hp).2 ∧ (pair l p hp).2 < 12 :=
  (pair_spec l p hp).2

theorem encodes (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    Encodes l [(pair l p hp).1, (pair l p hp).2] p := by
  rw [← (pair_spec l p hp).1]
  exact point_mem l p

theorem mem_iff (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) (v : V) :
    (l v).val = (pair l p hp).1 ∨ (l v).val = (pair l p hp).2 ↔ v ∈ p := by
  have h := encodes l p hp (l v).val
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rw [h]
  exact ⟨fun ⟨u, hu, he⟩ => l.injective (Fin.ext he) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

theorem pair_injective (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    Function.Injective (fun p : P => pair l p.1 (hp p.1 p.2)) := by
  intro p q he
  apply Subtype.ext
  ext v
  change pair l p.1 (hp _ p.2) = pair l q.1 (hp _ q.2) at he
  rw [← mem_iff l p.1 (hp p.1 p.2), ← mem_iff l q.1 (hp q.1 q.2), he]

private def incident (v : Nat) (e : Nat × Nat) : Bool := e.1 == v || e.2 == v

private noncomputable def allPairs (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    List (Nat × Nat) :=
  P.attach.toList.map fun p => pair l p.1 (hp p.1 p.2)

theorem nodup (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    (allPairs l P hp).Nodup :=
  (nodup_toList _).map (pair_injective l P hp)

theorem degree (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) (v : V) :
    ((allPairs l P hp).filter (incident (l v).val)).length = (P.filter (v ∈ ·)).card := by
  unfold allPairs
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  apply card_bij (fun z _ => z.1)
  · intro p ha
    have h := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
    simp only [Function.comp_apply, incident, Bool.or_eq_true, beq_iff_eq] at h
    exact mem_filter.mpr ⟨p.2, (mem_iff l p.1 (hp _ p.2) v).mp (h.imp Eq.symm Eq.symm)⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro p hpv
    let p' : P := ⟨p, (mem_filter.mp hpv).1⟩
    refine ⟨p', List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_toList.mpr (mem_attach _ _), ?_⟩), rfl⟩
    have h := (mem_iff l p (hp _ p'.2) v).mpr (mem_filter.mp hpv).2
    simpa only [Function.comp_apply, incident, Bool.or_eq_true, beq_iff_eq] using (h.imp Eq.symm Eq.symm)

end C00NineProof_PairCoordinates
end

section
/- Every actual pair belongs to the pruned maximal graph. -/

open Finset E19H4Absorb7Pd9 C00NineProof_NormalizedCertificate C00NineProof_EncodedFamily
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Pairs Triples pd td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.core Circumstances.frame
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private suba2_pair_deg_ge_14
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightQuadFourCheck (pairs pairDegree incident blockDegree edgeMask prunePairs)
open C00NineProof_NormalizedCertificate (block disjoint fold_vertices_test)
open C00NineProof_EightWitnessTransport (point point_val blockOf graphOf ordered)

namespace C00NineProof_EightGraphTransport

theorem in_pairs (p : Nat × Nat) :
    p ∈ pairs ↔ ordered p := by
  rcases p with ⟨a, b⟩
  unfold pairs ordered
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, d, hd, rfl, rfl⟩
    rw [List.mem_range'_1] at hd
    omega
  · rintro ⟨hab, hb⟩
    exact ⟨a, by omega, b, List.mem_range'_1.mpr (by omega), rfl, rfl⟩

theorem graph_properties (core : List Block) (forbidden : Nat) :
    (C00NineProof_EightPairPruning.pairGraph core forbidden).Nodup ∧
    ∀ e ∈ C00NineProof_EightPairPruning.pairGraph core forbidden, ordered e := by
  let source := pairs.filter fun e => disjoint (edgeMask e) forbidden
  have hsub := C00NineProof_EightPairPruning.prune_subset core 66 source
  have hN : pairs.Nodup := by decide +kernel
  exact ⟨hsub.nodup (hN.filter _), fun e he =>
    (in_pairs e).mp (List.mem_filter.mp (hsub.subset he)).1⟩

private theorem indexed_block {l : V ≃ V} (a : B) (ha : a.card = 2) :
    blockOf (C00NineProof_PairCoordinates.pair l.toEmbedding a ha) = a.map l.toEmbedding := by
  let e := C00NineProof_PairCoordinates.pair l.toEmbedding a ha
  have ho := C00NineProof_PairCoordinates.ordered l.toEmbedding a ha
  have hpoint (n : Nat) (hn : n < 12) : (point n).val = n := point_val hn
  ext v
  simp only [blockOf, mem_insert, mem_singleton, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hv
    have hv' : v.val = e.1 ∨ v.val = e.2 := by
      rcases hv with h | h
      · exact Or.inl ((congrArg Fin.val h).trans (hpoint _ (ho.1.trans ho.2)))
      · exact Or.inr ((congrArg Fin.val h).trans (hpoint _ ho.2))
    refine ⟨l.symm v, (C00NineProof_PairCoordinates.mem_iff l.toEmbedding a ha (l.symm v)).mp ?_, by simp⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hv'
  · rintro ⟨u, hu, rfl⟩
    rcases (C00NineProof_PairCoordinates.mem_iff l.toEmbedding a ha u).mpr hu with h | h
    · exact Or.inl (Fin.ext (h.trans (hpoint _ (ho.1.trans ho.2)).symm))
    · exact Or.inr (Fin.ext (h.trans (hpoint _ ho.2).symm))

private theorem block_degree {l : V ≃ V} {rows : List (List Nat)} {actual : List B}
    (he : List.Forall₂ (Encodes l.toEmbedding) rows actual) (v : V) :
    blockDegree (rows.map block) (l v).val = (actual.filter (v ∈ ·)).length := by
  induction he with
  | nil => rfl
  | @cons r b rs bs enc _ ih =>
    have hv : (l v).val ∈ r ↔ v ∈ b := by
      rw [enc]
      exact ⟨fun ⟨u, hu, he⟩ => l.injective (Fin.ext he) ▸ hu, fun h => ⟨v, h, rfl⟩⟩
    have hbit : (block r).vertices.testBit (l v).val = decide (v ∈ b) := by
      simp only [block, fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem, hv]
    have hmask : ((block r).vertices &&& (1 <<< (l v).val) != 0) = decide (v ∈ b) := by
      have h := Nat.and_two_pow (block r).vertices (l v).val
      rw [Nat.one_shiftLeft, h, hbit]
      by_cases hv' : v ∈ b <;> simp [hv']
    simp only [blockDegree, List.map_cons, List.filter_cons] at ih ⊢
    by_cases hvb : v ∈ b <;> simp [hmask, hvb, ih]

set_option maxHeartbeats 1500000 in
theorem actual_pairs (D : Circumstances) (l : V ≃ V)
    {rows : List (List Nat)} {actual : List B} {forbidden : Nat}
    (henc : List.Forall₂ (Encodes l.toEmbedding) rows actual)
    (hN : actual.Nodup) (hset : actual.toFinset = Triples (Circumstances.M D))
    (havoid : ∀ p ∈ Pairs (Circumstances.M D), ∀ hp : p.card = 2,
      disjoint (edgeMask (C00NineProof_PairCoordinates.pair l.toEmbedding p hp)) forbidden = true) :
    (∀ p ∈ Pairs (Circumstances.M D), p.map l.toEmbedding ∈
      graphOf (C00NineProof_EightPairPruning.pairGraph (rows.map block) forbidden)) ∧
    ∀ v : V, pd (Circumstances.M D) v ≤
      pairDegree (C00NineProof_EightPairPruning.pairGraph (rows.map block) forbidden) (l v).val := by
  let M := Circumstances.M D
  let P := Pairs M
  let sz (p : B) (h : p ∈ P) : p.card = 2 := (mem_filter.mp h).2
  let ps := C00NineProof_PairCoordinates.allPairs l.toEmbedding P sz
  let core := rows.map block
  let possible := pairs.filter fun e => disjoint (edgeMask e) forbidden
  have hfrom (e : Nat × Nat) (he : e ∈ ps) :
      ∃ p ∈ P, ∃ hp : p.card = 2, e = C00NineProof_PairCoordinates.pair l.toEmbedding p hp := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact ⟨p.1, p.2, sz _ p.2, rfl⟩
  have hsubset : ps ⊆ possible := by
    intro e he
    obtain ⟨p, hp, h2, rfl⟩ := hfrom e he
    exact List.mem_filter.mpr ⟨(in_pairs _).mpr (C00NineProof_PairCoordinates.ordered l.toEmbedding p h2),
      havoid p hp h2⟩
  have hpd (v : V) : pairDegree ps (l v).val = pd M v := by
    have hdeg := C00NineProof_PairCoordinates.degree l.toEmbedding P sz v
    have hinc : incident (l v).val = C00NineProof_PairCoordinates.incident (l v).val := by
      funext p; unfold incident C00NineProof_PairCoordinates.incident
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq, eq_comm]
    change (ps.filter (incident (l v).val)).length = ((Pairs M).filter (v ∈ ·)).card
    simpa only [hinc, ps, P, Pairs, filter_filter, Equiv.coe_toEmbedding] using hdeg
  have htd (v : V) : blockDegree core (l v).val = td M v := by
    rw [block_degree henc, ← List.toFinset_card_of_nodup (hN.filter (v ∈ ·))]
    change ((actual.filter (v ∈ ·)).toFinset).card = ((Triples M).filter (v ∈ ·)).card
    simp only [List.toFinset_filter, hset, Triples, filter_filter, decide_eq_true_eq, M]
  have hsum (e : Nat × Nat) (he : e ∈ ps) :
      14 ≤ (pairDegree ps e.1 + blockDegree core e.1) +
        (pairDegree ps e.2 + blockDegree core e.2) := by
    obtain ⟨p, hp, h2, rfl⟩ := hfrom e he
    let g := C00NineProof_PairCoordinates.pair l.toEmbedding p h2
    have ho := C00NineProof_PairCoordinates.ordered l.toEmbedding p h2
    let u := l.symm (point g.1)
    let v := l.symm (point g.2)
    have hu : (l u).val = g.1 := by simp only [u, Equiv.apply_symm_apply]; exact point_val (ho.1.trans ho.2)
    have hv : (l v).val = g.2 := by simp only [v, Equiv.apply_symm_apply]; exact point_val ho.2
    have hne : u ≠ v := fun h => ho.1.ne (hu.symm.trans ((congrArg (fun z => (l z).val) h).trans hv))
    have hp' : ({u, v} : B) = p := by
      rw [← Finset.map_inj (f := l.toEmbedding), map_insert, map_singleton, ← indexed_block p h2]
      simp [u, v, blockOf, g]
    change 14 ≤ (pairDegree ps g.1 + blockDegree core g.1) +
      (pairDegree ps g.2 + blockDegree core g.2)
    rw [← hu, ← hv, hpd, hpd, htd, htd]
    exact suba2_pair_deg_ge_14 (Circumstances.frame D) (Circumstances.core D) hne (hp'.symm ▸ hp)
  have hn := C00NineProof_PairCoordinates.nodup l.toEmbedding P sz
  have hpN : possible.Nodup := (show pairs.Nodup by decide +kernel).filter _
  have hdom (e : Nat × Nat) (he : e ∈ possible) : e.1 < 12 ∧ e.2 < 12 := by
    have ho := (in_pairs e).mp (List.mem_filter.mp he).1
    exact ⟨ho.1.trans ho.2, ho.2⟩
  have hp := C00NineProof_EightPairPruning.prune_superset core 66 ps possible hn hpN hdom hsubset hsum
  refine ⟨?_, fun v => ?_⟩
  · intro p hp'
    have hP : p ∈ P := hp'
    let e := C00NineProof_PairCoordinates.pair l.toEmbedding p (sz p hP)
    have he : e ∈ ps := List.mem_map.mpr ⟨⟨p, hP⟩, mem_toList.mpr (mem_attach _ _), rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hp he, indexed_block p (sz p hP)⟩)
  · rw [← hpd]
    exact C00NineProof_EightPairPruning.degree_after_prune core 66 ps possible hn hpN hdom hsubset hsum _
  
end C00NineProof_EightGraphTransport
end

section
/- The extra large blocks of the enclosing frame have total budget
at most fourteen minus three per core quad. -/

open Finset E19QuadTight E19H4Absorb7Pd9
open private QuadFrame.enoughLarge QuadFrame.budget QuadFrame.maxSize QuadFrame.hasQuad
  QuadFrame.fullSupport QuadCore.subset pairDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S Triples Pairs PairDegree pd rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.frame Circumstances.core
  Circumstances.x Circumstances.A Circumstances.valid Circumstances.assignedThree Circumstances.residualSix
  Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00NineProof_EightFrameBudget

private def extra (D : Circumstances) : S := Triples (Circumstances.L D) \ Triples (Circumstances.M D)

private def quads (blocks : S) : S := blocks.filter fun b => b.card = 4

private def cost (A : S) : Nat := 2 * A.card + 3 * (quads A).card

theorem extra_bounds (D : Circumstances) (h8 : (Triples (Circumstances.M D)).card = 8) :
    (extra D).Nonempty ∧
      cost (extra D) ≤ 14 - 3 * (quads (Triples (Circumstances.M D))).card ∧
      (∀ b ∈ extra D, (b.card = 3 ∨ b.card = 4) ∧ Circumstances.x D ∉ b) ∧
      (Triples (Circumstances.M D) ∪ extra D).biUnion id = univ ∧
      ∃ b ∈ Triples (Circumstances.M D) ∪ extra D, b.card = 4 := by
  let L := Circumstances.L D
  let M := Circumstances.M D
  let x := Circumstances.x D
  let C := Triples M
  let E := extra D
  let T := Triples L
  have hsub : C ⊆ T := fun b hb =>
    mem_filter.mpr ⟨QuadCore.subset (Circumstances.core D) (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hunion : C ∪ E = T := by
    change C ∪ (T \ C) = T
    rw [union_comm, sdiff_union_of_subset hsub]
  have hd : Disjoint C E := by
    apply disjoint_left.mpr
    intro b hb he
    exact (mem_sdiff.mp he).2 hb
  have hsize : 9 ≤ T.card := QuadFrame.enoughLarge (Circumstances.frame D)
  have hsum : C.card + E.card = T.card := by rw [← hunion, card_union_of_disjoint hd]
  have hEqQ : quads T = quads L := by
    ext b
    simp only [quads, T, Triples, mem_filter]
    exact ⟨fun ⟨⟨hb, _⟩, h4⟩ => ⟨hb, h4⟩,
      fun ⟨hb, h4⟩ => ⟨⟨hb, by omega⟩, h4⟩⟩
  have hqsplit : (quads C).card + (quads E).card = (quads L).card := by
    have hdis : Disjoint (quads C) (quads E) :=
      disjoint_left.mpr fun b hb he => disjoint_left.mp hd (mem_filter.mp hb).1 (mem_filter.mp he).1
    have hqunion : quads C ∪ quads E = quads L := by
      change (C.filter _) ∪ (E.filter _) = quads L
      rw [← filter_union, hunion]
      exact hEqQ
    rw [← hqunion, card_union_of_disjoint hdis]
  have hbudget : 2 * T.card + 3 * (quads L).card ≤ 30 := QuadFrame.budget (Circumstances.frame D)
  have hC8 : C.card = 8 := h8
  have hEpos : E.Nonempty := card_pos.mp (by omega)
  have hcost : cost E ≤ 14 - 3 * (quads C).card := by unfold cost; omega
  have hpd : pd M x = 9 := by
    have hs := residual_split (Circumstances.valid D) x
    have h6 := Circumstances.residualSix D
    have h3 := Circumstances.assignedThree D
    change rdeg M (Circumstances.A D) x + ac (Circumstances.A D) x = pd M x at hs
    change rdeg M (Circumstances.A D) x = 6 at h6
    change ac (Circumstances.A D) x = 3 at h3
    omega
  have hpdx : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hxhigh : 8 ≤ pairDegree M x := by omega
  obtain ⟨Q, _, _, huniq, _⟩ := unique_large_of_high (Circumstances.frame D) (Circumstances.core D) x hxhigh
  let distinguished := SubA2Frame.Tx (Circumstances.labels D)
  have hBx : x ∈ distinguished.1 := by rw [SubA2Frame.hTx_eq]; simp [x]
  have hshape (b : B) (hb : b ∈ E) : (b.card = 3 ∨ b.card = 4) ∧ x ∉ b := by
    have hbT : b ∈ T := (mem_sdiff.mp hb).1
    have hmin := (mem_filter.mp hbT).2
    have hmax := QuadFrame.maxSize (Circumstances.frame D) b (mem_filter.mp hbT).1
    refine ⟨by omega, fun hx => ?_⟩
    have he := (huniq b hbT hx).trans (huniq distinguished.1 (hsub distinguished.2) hBx).symm
    exact (mem_sdiff.mp hb).2 (he.symm ▸ distinguished.2)
  have hcover : (C ∪ E).biUnion id = univ := eq_univ_of_card _ (by simpa [hunion] using QuadFrame.fullSupport (Circumstances.frame D))
  obtain ⟨b, hb, h4⟩ := QuadFrame.hasQuad (Circumstances.frame D)
  exact ⟨hEpos, hcost, hshape, hcover, b, hunion.symm ▸ mem_filter.mpr ⟨hb, by omega⟩, h4⟩

end C00NineProof_EightFrameBudget
end

section
/- An eight-block core has seven clique rows and one distinguished triple. -/

open Finset E19H4Absorb7Pd9 C00NineProof_CliqueColumns C00NineProof_EncodedFamily C00NineProof_NormalizedCertificate
open scoped Classical
open private V B I Triples pd td Pairs rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.frame Circumstances.core
  Circumstances.oneLarge Circumstances.valid Circumstances.assignedThree Circumstances.residualSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hTx_eq SubA2Frame.hw34
  SubA2Frame.hw3x SubA2Frame.hw4x
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear)
open C00NineProof_NormalizedCertificate (block allPairs fold_vertices_test unionEdges quads disjoint)
open C00NineProof_CliqueFillingComplete (rowQuads)

namespace C00NineProof_EightNormalizedCase

variable (D : Circumstances)

private abbrev Tx : Large D := SubA2Frame.Tx (Circumstances.labels D)

private def clique (D : Circumstances) : Prop :=
  ∀ a b : Large D, a ≠ Tx D → b ≠ Tx D → a ≠ b → (a.1 ∩ b.1).Nonempty

private theorem tx_card : (Tx D).1.card = 3 := by
  let L := Circumstances.labels D
  rw [show (Tx D).1 = {Circumstances.x D, SubA2Frame.w3 L, SubA2Frame.w4 L} from SubA2Frame.hTx_eq L]
  have hx : Circumstances.x D ∉ ({SubA2Frame.w3 L, SubA2Frame.w4 L} : B) := by
    simp [Ne.symm (SubA2Frame.hw3x L), Ne.symm (SubA2Frame.hw4x L)]
  rw [card_insert_of_notMem hx, card_pair (SubA2Frame.hw34 L)]

private theorem no_x {T : Large D} (hT : T ≠ Tx D) : Circumstances.x D ∉ T.1 := by
  intro hx
  let x := Circumstances.x D
  let inc := (Triples (Circumstances.M D)).filter (x ∈ ·)
  have ht : (Tx D).1 ∈ inc := mem_filter.mpr ⟨(Tx D).2, by rw [SubA2Frame.hTx_eq]; simp [x]⟩
  have hp : T.1 ∈ inc := mem_filter.mpr ⟨T.2, hx⟩
  have hcard : inc.card = 1 := Circumstances.oneLarge D
  exact hT (Subtype.ext (card_le_one.mp (by omega : inc.card ≤ 1) _ hp _ ht))

private theorem tx_points (l : V ≃ V) (hx : (l (Circumstances.x D)).val = 11) :
    ∃ xs ∈ C00NineProof_EightPotentialEnumerate.triplesWithX, Encodes l.toEmbedding xs (Tx D).1 := by
  let a := (l (SubA2Frame.w3 (Circumstances.labels D))).val
  let b := (l (SubA2Frame.w4 (Circumstances.labels D))).val
  have ha : a < 11 := by
    have h12 := (l (SubA2Frame.w3 (Circumstances.labels D))).isLt
    have hn : a ≠ 11 := fun he => SubA2Frame.hw3x _ (l.injective (Fin.ext (he.trans hx.symm)))
    change a < 12 at h12
    omega
  have hb : b < 11 := by
    have h12 := (l (SubA2Frame.w4 (Circumstances.labels D))).isLt
    have hn : b ≠ 11 := fun he => SubA2Frame.hw4x _ (l.injective (Fin.ext (he.trans hx.symm)))
    change b < 12 at h12
    omega
  have hab : a ≠ b := fun he => SubA2Frame.hw34 _ (l.injective (Fin.ext he))
  refine ⟨[min a b, max a b, 11], ?_, ?_⟩
  · unfold C00NineProof_EightPotentialEnumerate.triplesWithX
    refine List.mem_map.mpr ⟨[min a b, max a b], ?_, rfl⟩
    have hmin : min a b < 11 := by omega
    have hmax : max a b < 11 := by omega
    have hlt : min a b < max a b := by omega
    exact List.mem_flatMap.mpr ⟨min a b, List.mem_range.mpr hmin, List.mem_filterMap.mpr
      ⟨max a b, List.mem_range.mpr hmax, by simp [hlt]⟩⟩
  · intro n
    rw [show (Tx D).1 = {Circumstances.x D, SubA2Frame.w3 _, SubA2Frame.w4 _} from SubA2Frame.hTx_eq _]
    have h : ∀ v : V, (l.toEmbedding v).val = (l v).val := fun _ => rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton, h]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      grind
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      grind

private structure Layout where
  row : Row → Large D
  injective : Function.Injective row
  notTx : ∀ i, row i ≠ Tx D
  exhaustive : ∀ T : Large D, T = Tx D ∨ ∃ i, T = row i
  palette : Row ≃ I
  color : ∀ i, palette i = Circumstances.c D (row i)
  columns : List Column
  template : columns ∈ C00NineProof_EightCanonicalColumns.templates
  label : V ≃ V
  label_x : (label (Circumstances.x D)).val = 11
  points : Row → List Nat
  points_enc : ∀ i, Encodes label.toEmbedding (points i) (row i).1
  points_mem : (List.ofFn points) ∈
    C00NineProof_EightPotentialEnumerate.coreRows (rowQuads row) columns
  txPoints : List Nat
  tx_mem : txPoints ∈ C00NineProof_EightPotentialEnumerate.triplesWithX
  tx_enc : Encodes label.toEmbedding txPoints (Tx D).1

set_option maxHeartbeats 1700000 in
theorem normalize (h8 : (Triples (Circumstances.M D)).card = 8) (hClique : clique D) :
    Nonempty (Layout D) := by
  let S := (univ : Finset (Large D)).erase (Tx D)
  have hS : S.card = 7 := by
    rw [show S = univ.erase (Tx D) by rfl, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_coe, h8]
  let e := S.equivFinOfCardEq hS
  let base (i : Row) : Large D := (e.symm i).1
  have hi : Function.Injective base := fun _ _ he => e.symm.injective (Subtype.ext he)
  have hNot (i : Row) : base i ≠ Tx D := (mem_erase.mp (e.symm i).2).1
  have hbc (i j : Row) (hne : i ≠ j) : ((base i).1 ∩ (base j).1).Nonempty :=
    hClique _ _ (hNot i) (hNot j) (fun h => hne (hi h))
  let x := Circumstances.x D
  obtain ⟨reindex, cols, hcols, hperm⟩ :=
    C00NineProof_EightCanonicalColumns.normalize base hi hbc x (fun i => no_x D (hNot i)) (by omega)
  let row := base ∘ reindex
  have hr := hi.comp reindex.injective
  have hNot' (i : Row) : row i ≠ Tx D := hNot (reindex i)
  obtain ⟨L⟩ := C00NineProof_CliqueSharedLabels.normalize row hr x (fun i => no_x D (hNot' i)) hperm
  let paint (i : Row) := Circumstances.c D (row i)
  have hPaint : Function.Injective paint := by
    intro i j h
    by_contra hn
    have hRow : row i ≠ row j := fun he => hn (hr he)
    exact Circumstances.proper D _ _ hRow (hClique _ _ (hNot' i) (hNot' j) hRow) h
  let palette := Equiv.ofBijective paint ((Fintype.bijective_iff_injective_and_card paint).mpr ⟨hPaint, rfl⟩)
  obtain ⟨xs, hx, henc⟩ := tx_points D L.label L.distinguished
  refine ⟨⟨row, hr, hNot', ?_, palette, fun _ => rfl, cols, hcols, L.label, L.distinguished,
    C00NineProof_CliqueFilledRows.points row cols, C00NineProof_CliqueFilledRows.encoded row L, ?_, xs, hx, henc⟩⟩
  · intro T
    by_cases h : T = Tx D
    · exact Or.inl h
    · let s : S := ⟨T, mem_erase.mpr ⟨h, mem_univ _⟩⟩
      exact Or.inr ⟨reindex.symm (e s), by simp [row, base, Function.comp_def, s]⟩
  · exact C00NineProof_CliqueFillingComplete.complete row x (fun i => no_x D (hNot' i)) hperm

end C00NineProof_EightNormalizedCase
end

section
/- A seven-block clique gives distinguished point and color labels
for the two remaining blocks in a nine-block core. -/

open Finset C00NineProof_CliqueColumns C00NineProof_EncodedFamily C00NineProof_NormalizedCertificate
open scoped Classical
open private V B I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.x Circumstances.labels
  Circumstances.proper colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightNormalizedCase (Tx no_x tx_points)
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (large_max)
open C00NineProof_NormalizedCertificate (block triplesFrom quadsFrom)
open C00NineProof_CliqueFillingComplete (rowQuads)

namespace C00NineProof_NineNormalizedCase

variable {D : Circumstances}

private def smallRows : List (List Nat) := triplesFrom (List.range 11)
private def quadRows : List (List Nat) := quadsFrom (List.range 11)

private theorem extra_rows (l : V ≃ V) (T : Large D) (hx : (l (Circumstances.x D)).val = 11)
    (hNot : T ≠ Tx D) : ∃ xs, Encodes l.toEmbedding xs T.1 ∧
      (T.1.card = 3 ∧ xs ∈ smallRows ∨ T.1.card = 4 ∧ xs ∈ quadRows) := by
  let index : V ↪ Nat := ⟨fun a => (l a).val, fun _ _ he => l.injective (Fin.ext he)⟩
  let S := T.1.map index
  have enc : Encodes l.toEmbedding S.sort T.1 := fun i => by rw [mem_sort, mem_map]; rfl
  have hlen : S.sort.length = T.1.card := by rw [length_sort, card_map]
  have hbound (a : Nat) (ha : a ∈ S.sort) : a < 11 := by
    obtain ⟨v, hv, he⟩ := (enc a).mp ha
    have hv12 := (l v).isLt
    have hne : a ≠ 11 := fun ha => no_x D hNot ((l.injective (Fin.ext (he.trans (ha.trans hx.symm)))) ▸ hv)
    omega
  have sorted := S.sortedLT_sort.pairwise
  have hmin := (mem_filter.mp T.2).2
  have hmax := large_max D T
  have range_mem (a : Nat) (h : a ∈ S.sort) : a ∈ List.range 11 := List.mem_range.mpr (hbound a h)
  have triple_mem {a b c : Nat} (ha : a ∈ List.range 11) (hb : b ∈ List.range 11)
      (hc : c ∈ List.range 11) (hab : a < b) (hbc : b < c) : [a,b,c] ∈ smallRows := by
    unfold smallRows triplesFrom
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb,
      List.mem_filterMap.mpr ⟨c, hc, by simp [hab, hbc]⟩⟩⟩
  refine ⟨S.sort, enc, ?_⟩
  rcases h : S.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals simp only [h, List.length_cons, List.length_nil] at hlen
  all_goals try omega
  · left
    rw [h] at sorted
    have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
    rw [h]; exact ⟨by omega, triple_mem (range_mem a (by simp [h]))
      (range_mem b (by simp [h])) (range_mem c (by simp [h])) hab hbc⟩
  · right
    rw [h] at sorted
    have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).1 d (by simp)
    rw [h]; refine ⟨by omega, List.mem_flatMap.mpr ⟨a, range_mem a (by simp [h]), ?_⟩⟩
    have ht : [b,c,d] ∈ triplesFrom (List.range 11) := triple_mem (range_mem b (by simp [h]))
      (range_mem c (by simp [h])) (range_mem d (by simp [h])) hbc hcd
    exact List.mem_filterMap.mpr ⟨[b,c,d], ht, by simp [hab]⟩

private structure Layout (D : Circumstances) where
  row : Row → Large D
  injective : Function.Injective row
  notTx : ∀ i, row i ≠ Tx D
  extra : Large D
  extra_notTx : extra ≠ Tx D
  extra_notRow : ∀ i, extra ≠ row i
  color_distinct : Circumstances.c D extra ≠ Circumstances.c D (Tx D)
  exhaustive : ∀ T : Large D, T = Tx D ∨ T = extra ∨ ∃ i, T = row i
  palette : Row ≃ I
  color : ∀ i, palette i = Circumstances.c D (row i)
  columns : List Column
  template : columns ∈ C00NineProof_EightCanonicalColumns.templates
  label : V ≃ V
  label_x : (label (Circumstances.x D)).val = 11
  points : Row → List Nat
  points_enc : ∀ i, Encodes label.toEmbedding (points i) (row i).1
  points_mem : (List.ofFn points) ∈ C00NineProof_EightPotentialEnumerate.coreRows (rowQuads row) columns
  txPoints : List Nat
  tx_mem : txPoints ∈ C00NineProof_EightPotentialEnumerate.triplesWithX
  tx_enc : Encodes label.toEmbedding txPoints (Tx D).1
  extraPoints : List Nat
  extra_enc : Encodes label.toEmbedding extraPoints extra.1
  extra_mem : extra.1.card = 3 ∧ extraPoints ∈ smallRows ∨ extra.1.card = 4 ∧ extraPoints ∈ quadRows

set_option maxHeartbeats 2100000 in
theorem normalize {S : Finset (Large D)} (h9 : (Triples (Circumstances.M D)).card = 9)
    (hc : colorSize D = 2) (hS : S.card = 7) (hTx : Tx D ∉ S)
    (hClique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty) : Nonempty (Layout D) := by
  let e := S.equivFinOfCardEq hS
  let base (i : Row) : Large D := (e.symm i).1
  have hbase (i : Row) : base i ∈ S := (e.symm i).2
  have hnot (i : Row) : base i ≠ Tx D := fun he => hTx (he ▸ hbase i)
  have hbi : Function.Injective base := fun _ _ he => e.symm.injective (Subtype.ext he)
  let x := Circumstances.x D
  obtain ⟨idx, cols, hcols, hperm⟩ := C00NineProof_EightCanonicalColumns.normalize base hbi
    (fun i j h => hClique _ (hbase i) _ (hbase j) (fun e => h (hbi e))) x (fun i => no_x D (hnot i)) (by omega)
  let row := base ∘ idx
  have hr := hbi.comp idx.injective
  have hrow (i : Row) : row i ∈ S := hbase (idx i)
  have hNot (i : Row) : row i ≠ Tx D := hnot (idx i)
  obtain ⟨L⟩ := C00NineProof_CliqueSharedLabels.normalize row hr x (fun i => no_x D (hNot i)) hperm
  let K := insert (Tx D) S
  let U := (univ : Finset (Large D)) \ K
  have hU : U.card = 1 := by
    rw [show U = univ \ K from rfl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe,
      h9, show K.card = 8 by rw [show K = insert (Tx D) S from rfl, card_insert_of_notMem hTx, hS]]
  obtain ⟨E, hE⟩ := card_eq_one.mp hU
  have hEU : E ∈ U := hE.symm ▸ mem_singleton_self _
  have hEn := (mem_sdiff.mp hEU).2
  have hEx : E ≠ Tx D := fun he => hEn (mem_insert.mpr (Or.inl he))
  have hEr (i : Row) : E ≠ row i := fun he => hEn (mem_insert_of_mem (he.symm ▸ hrow i))
  let paint (i : Row) := Circumstances.c D (row i)
  have hPi : Function.Injective paint := by
    intro i j he
    by_contra hn
    have hne := fun eq => hn (hr eq)
    exact Circumstances.proper D _ _ hne (hClique _ (hrow i) _ (hrow j) hne) he
  let k := Equiv.ofBijective paint ((Fintype.bijective_iff_injective_and_card paint).mpr ⟨hPi, rfl⟩)
  have hTxE : Circumstances.c D E ≠ Circumstances.c D (Tx D) := by
    intro he
    let c := Circumstances.c D
    let f := SubA2Frame.i3 (Circumstances.labels D)
    let rowIndex := k.symm f
    have hRf : c (row rowIndex) = f := k.apply_symm_apply f
    have hTf : c (Tx D) = f := SubA2Frame.hTxc (Circumstances.labels D)
    have hEf : c E = f := he.trans hTf
    have matchThree : {E, Tx D, row rowIndex} ⊆ cblk c f := by
      intro T ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_attach _ _, hEf⟩
      · exact mem_filter.mpr ⟨mem_attach _ _, hTf⟩
      · exact mem_filter.mpr ⟨mem_attach _ _, hRf⟩
    have hThree : ({E, Tx D, row rowIndex} : Finset (Large D)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hEx, hEr rowIndex]), card_pair (hNot rowIndex).symm]
    have hLe := card_le_card matchThree
    change (cblk c f).card = 2 at hc
    omega
  obtain ⟨u, hu, henc⟩ := tx_points D L.label L.distinguished
  obtain ⟨v, hv, hvm⟩ := extra_rows L.label E L.distinguished hEx
  refine ⟨⟨row, hr, hNot, E, hEx, hEr, hTxE, ?_, k, fun _ => rfl, cols, hcols, L.label, L.distinguished,
    C00NineProof_CliqueFilledRows.points row cols, C00NineProof_CliqueFilledRows.encoded row L, ?_, u, hu, henc, v, hv, hvm⟩⟩
  · intro T
    by_cases hT : T ∈ K
    · rcases mem_insert.mp hT with rfl | hT
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨idx.symm (e ⟨T, hT⟩), by simp [row, base, Function.comp_def]⟩)
    · have hu : T ∈ U := mem_sdiff.mpr ⟨mem_univ _, hT⟩
      exact Or.inr (Or.inl (mem_singleton.mp (hE ▸ hu)))
  · exact C00NineProof_CliqueFillingComplete.complete row x (fun i => no_x D (hNot i)) hperm

end C00NineProof_NineNormalizedCase
end

section
/- Search low-potential pair assignments in five deterministic orders.
The assignment checker validates each returned word before it is used. -/

open C00NineProof_EightPotentialKernel
open C00NineProof_EightPotentialKernel (edgeIndex)
open C00NineProof_EightQuadFourCheck (pairDegree)

namespace C00NineProof_NinePotentialGreedy

private def orderKey (c : Case) (attempt : Nat) (e : Edge) (k : Nat) : Nat × Nat × Nat :=
  let cost := (if attempt == 2 || attempt == 3 then 4 else 8) * k + 22 -
    pairDegree c.graph e.1 - pairDegree c.graph e.2
  let index := edgeIndex e
  let second := if attempt == 1 || attempt == 3 then 66 - index
    else if attempt = 4 then (31 * e.1 + 101 * e.2) % 37 else index
  (cost, second, index)

private def keyLE (a b : Nat × Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 &&
    (decide (a.2.1 < b.2.1) || (a.2.1 == b.2.1 && decide (a.2.2 ≤ b.2.2))))

private def initialWord : Nat := (1 <<< 198) - 1

private def step (state : Array Nat × Nat) (e : Edge) (options : List Nat) : Array Nat × Nat :=
  let (used, word) := state
  let busy := used[e.1]! ||| used[e.2]!
  match options.find? (fun c => !busy.testBit c) with
  | none => state
  | some c =>
    let setAt (i : Nat) (a : Array Nat) := a.set! i (a[i]! ||| (1 <<< c))
    (setAt e.2 (setAt e.1 used), word ^^^ ((7 ^^^ c) <<< (3 * edgeIndex e)))

private def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def insSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (insSort le xs)

private def wordFor (c : Case) (attempt : Nat) : Nat :=
  let keyed := c.graph.map fun e =>
    let options := (List.range 7).filter fun i => allowed c (e,i)
    (e, options, orderKey c attempt e options.length)
  let sorted := insSort (fun a b => keyLE a.2.2 b.2.2) keyed
  let reverse := attempt == 1 || attempt == 3
  (sorted.foldl (fun state k => step state k.1 (if reverse then k.2.1.reverse else k.2.1))
    (Array.replicate 12 0, initialWord)).2

private def checked (c : Case) : Bool :=
  (List.range 5).any fun attempt => check c (wordFor c attempt)

theorem witness {c : Case} (h : checked c = true) : Nonempty (Witness c) := by
  obtain ⟨attempt, _, hw⟩ := List.any_eq_true.mp h
  exact prove_witness hw

end C00NineProof_NinePotentialGreedy
end

section
/- Extra checked assignments for q=1 nine-block clique layouts. -/

open C00NineProof_EightPotentialKernel

namespace C00NineProof_NinePotentialQ1Extras

private def extras : Table := ⟨176, #[
    #[
      0xfdfe3c787c3e0f000000e009805436dd3204a0863ffffbff7e23c5ff83e7ffb23fff41ffff9bbfffff33bfffff,
      0xfdff3e78703c0f800003e8099d5402c03204a0863fffffff2d7ed51fd07ffc667ffd71fffff397ffffaf8fffff,
      0x233f93e7c7c3e0f800000e0099a5402c03204adc63ffffbff3d3ebffffa44ffbdcffc29bfffef4afffef7bfffff,
      0x2fe6fbe48783e0f800000e01998d402c03204ac963efcffdffcaed5e3fb01fcfefffc653ffffff2ffff5ffbffff,
      0x2ffef8e78783e09800000e0198054c2e03204b8a63cffffffe53f50efff61fde3fffd4c3fff9bf2ffffbfb3ffff,
      0x2fff93e781c3c0f800000e0098154c6d83a04a0863dfc6fcf66743f5f99e8fff0ffffff37ffea8fffff37f7ffff,
      0x2fff9bc7c183c0f800000e0cd985c12c03204a0863fffffd76b98bf63913fffbc0ffff1bfffee6fffff739fffff,
      0x337ff2c787c3c0f800000e09b9b5402c03204a0863fffffcf4f9e13ff9f07fdf1bfff8cbfffe2afffff77efffff,
      0x33befbe7878340f800005e5b9805402c03204a0863f7ff1ff68cfc76b9fc4ffe07ffd79fffff3d7ffffe5cfffff,
      0x33bfd3c7c783c0f800000e0098055b2c03204a5c63e3fffff5f9957ff897fffe60fff88bfff9ab7ffff3fbbffff,
      0x33bff34787c3c0f800000e0099b5402c03204a5a63ffff5ffea161d5ff3effc8cfffff437ffee7ffffeefdfffff,
      0x33bff3e78683c0f800000e0099b5402c03204a58e3f7fffffeb962aff913dfff2ffff7ebfffa377fffef7bfffff,
      0x33bffbc68783c0f800000e0098055b2c03204a5963f5ffffdf3a3eb0b8f0fff1ffffd0d3fff9d7fffff7fd3ffff,
      0x33dcf3e7c783e0f000000e00980543ac033b4a0863cffffff50fe1d5fd1fcfdff87ff21fffffabefffff39fffff,
      0x33dcfbc7c783c0f800000e00983d5b2c03204a0863affffc729ff47ebca47fc1fbfffe8bfffef4fffffe7bbffff,
      0x3be6fbe50783e0f800000e01998d402c03204aa963feffe7ffdae9fa38a7cfcfdffff213ffffe8effff74efffff,
      0x3be6fbe78503e0f800000e01980558ac03204aa8e3fff9d3ffe2f5763fa21fc17bffd7fffff9faaffff35efffff,
      0x3bfef8e78783e0a800000e0198054a2e03204b8a63fffc3ffe5af570ffe6cfde07ffd4dffffebfaffff3dfbffff,
      0x3bfefbe18782a0f800000e019805402ca3604b8963f3ffff7711eaf639e3cfff7bfffef3fffef79fffffcafffff,
      0x3bffa3e781c3c0f800000e0098154a6d83a04a0863fbbf23f67c43affce0dffe63ffff9f7ffde57ffffe6afffff,
      0x3bffabc7c183c0f800000e0ad985c12c03204a0863fe3fdff2bb8bbe3d067fdf1cffffcbffffc8fffffdcd7ffff,
      0x3bfff3e54183e0f000000e0098054a3d83a14a0863fffffa731f5475fc3c5fffdc7fff13fffea8ffffefddfffff,
      0x3de6cbe78783e0f800000e01998d402c03204a6c639fffffbfdafefebd338fc3c7fff053fffad79fffeffbbffff,
      0x3de6fb278783e0f800000e01980558ac03204a6a63ff3febffd1ebba3d9f9ff02fffc68bffff37effffefd3ffff,
      0x3de7cbc7c783c0f800000e06d98d412c03204a0863f3ffffffdf4d7e39b07ffb18fff0ebffffc8fffff7e73ffff,
      0x3de7f3e7c783e0c000006e209805402d8b214a0863f9ffe3dfcf6effff344fcf0f7fc753fffddd7ffff1fffffff,
      0x3df933e787c3c0f800000e18d815402c0326ca0863feffe3f5ff7f85ff941fc17bfffaf37ff9cafffff1ef7ffff,
      0x3dfecbe18783e0f800018f019805402c67204a0863ffef5fb7ccfdfe3f3c4fff07ffc79fffff571ffff63fbffff,
      0x3dfecbe7c7c3c03000018e209805402c03204a7c63f7ffff953bed7f78e6cfcfddffe0f97ffd2bffffffd9fffff,
      0x3dfef3c1c7c3e0c800001e069a05402c03385a0863ffffffa73ff427f8a67fff19ffe2dc7ffadcdffff9ff3ffff,
      0x3dfefbe18783e0c800000e019865602c03385a0863f7ff5fff13f47efff44fff1bffc7cbfffe5e9fffeeffbffff,
      0x3dfefbe78183e0c800000e019805462f83a04a0863ffff1ff2d4ee85ff14cffe23ffff9bfffe3eaffff67fbffff
    ],
    #[
      0x3dff33e787c3c0c800006e209815402d87204a0863fffffff3177fbbff360fde07ffff837ffea57ffff1ff7ffff,
      0x3dfff3e64183e0f000000e009805402d83a75a0863fffff3f9fb42b5f9e25fdefc7fffc3fffd2beffffdcdfffff,
      0x3dfffbc7c18300f800006e409805412d83a04a0863ffffa3f853e1febf94fff760ffff13fff9bfffffefcbbffff,
      0x3dfffbc7c18300f800018e809805412c63604a0863ffffe2f519ff86b8e67fd9ff7fff83fff9bffffff5ef3ffff,
      0x3dfffbc7c600c0f800006e809805412d83604a0863fffffff33b4eae3d227ffe60ffe0fffffff4fffffdcbbffff,
      0x3e3efbe78783e0d000000e019855602c03204b9863f3ffffff1afdd0bde21fceefffe2dfffffe8efffeefdfffff,
      0x3e3ff3e787c3c0d000000e059a15402c03394a0863fff8ffe73f5dabfde60fc667fff08bfffabbfffff3f7fffff,
      0x3e3ffbc78683e0f000019e009805402c13204a58e3fffffff9ca7da17917ffc1cfffd4fbfffd5f9fffeef9fffff,
      0x3e5efbe78783e0e000000e019835602c03204b9863ffffff75e1fddebd9c1fd91fffe2fbfff9cafffffabffffff,
      0x3e5ff3e787c3c0e000000e039a15402c03394a0863fffffff53f7c27fcbc8fc3dffff7117ffd477fffef4ffffff,
      0x3e5ffbc78703e0f000019e009805402c13204a38e3fffffffeca9f8afd10ffc17bffe2dffffabf9fffee5ffffff,
      0x3f763bc787c3e0f000000e00989d586c13204a0863ffcf1ff5cbff857fb07fc8dfffe75f7fff571ffff739fffff,
      0x3f76f0e7c783e0f000000e00998749ac03214a0863ffffff75e1e2a7ffe45ff97c7ff0ebfffdff2fffef59fffff,
      0x3f7e3be78782c0f800000e019805402d87294e08638ffffff711ffd639bc4ff33fffe0fbfffdf97fffff4afffff,
      0x3f7fb3c781c3e0f000000e09d805402c13204b88e3fffffff51f2fa1fc37ffce0fffffca7ffd5ceffff9cbfffff,
      0x3fa7d3c787c3e0f000000e05d98d402c13204a0863ffc7ffbfdf21f5f9a3fff9fbffd7d07ffd47efffef4bfffff,
      0x3fa7fbc68783c0f800000e00998d412c03204a5963fffef7ffd73c3ab837ffceeffff283ffffe57ffff5f9bffff,
      0x3fbaf0e7c783e0f000000e18b80545ac03214a0863ffffffa47cec2bffe44fcfcc7fc4fbfffe5cdffff35ffffff,
      0x3fbaf3e1c783e0f000018f00985d402c03214a0863f7ff1ff2bbf7f5ff80dfff21ffe05bfffa3eefffeee9fffff,
      0x3fc7e3c787c3e0f000000e03d98d402c13204a0863ffde3fffcf613ffd3c7fdf07ffd69c7ffff56ffffaf9fffff,
      0x3fc7fbc70783c0f800000e00998d412c03204a3963fbffdfffd33d8eb912ffd9dfffd7f3fffd477fffff3f7ffff,
      0x3fdcf0e7c783e0f000000e18b80543ac03214a0863ffffe2f2a7e1abffe0cfdf237ffccbfffe3faffff33ffffff,
      0x3fdcf3e1c783e0f000018f00983d402c03214a0863ffff7d729ffe8fff9c5fff2c7fe0cbfffa37effffdcbfffff,
      0x4feafbe48783e0f800000e01994d402c03204ac963febfe7eef9fea0fd878fcfefffc2d3ffffdeaffffbdf3ffff,
      0x4ffe93c7c2c3e0f800001e0cd945c02c03204a0863fff8fff657ebf7fd067fc7c5fffaf87ff9deaffffa3f7ffff,
      0x4fff93e782c3c0f800000e0098154c6d43a04a08627ffffc7e6277f1f8bf9fd8c7fffff37ff9577fffff777ffff,
      0x5576f3e7c783e0f000000e00980549ac03374a08607fffffdfd4fe87fff44ff17c7fd69ffffdf97fffee7dfffff,
      0x5576fbc787c3e0f000000e00989d402d73204a0863ffcffff3dfe3d7ff12ffde23fffa137ffdff1ffff2effffff,
      0x557efac78783e0f800000e179805402c03296a0863ffe7ff72bfeb87fcfc7fd83bffc78bffffdcaffffabf3ffff,
      0x557efbe78782c0f800009e579805402c03204a0863ffff5ff29cefa1fff08fc1cffff41fffffe57ffff2fcfffff,
      0x55bafbc7c783c0f800000e00985d572c03204a0863f5ffe7f4f9f7f0b982ffc73bfff8d3fffebd7ffff3dfbffff,
      0x55bfd3c7c783c0f800000e05d805572c03204a0863f9fffbfe7c41f5fce47fcff87ff21fffffa8fffff7ef3ffff
    ],
    #[
      0x55dcfbc7c783c0f800000e00983d572c03204a08617ffffbf2d7fc5ebfa47fc7c7fff40bfffd3ffffff3fd7ffff,
      0x5beaabe78783e0f800000e01994d402c03204aac63fffbfffe7af7aef9a27ffb3bffc2dffffade9fffee5fbffff,
      0x5beaf3c547c3e0f800001e00994d402c03204aa963f5ffffbef9fe85f997ffdfdcffd6f07ffd3f2ffffbbf7ffff,
      0x5bf4f9678783e0f800000e0198054aac03204b4a63ff3fffa3fffea0ff3fcfd8c7ffd69fffff571ffffe3bbffff,
      0x5bf553e787c3c0f800000e14d815402c032aca08637fff1ff9d77df5ffb01ff87bffd7137ff95effffee6f7ffff,
      0x5bfefbe7878160a800000e0198054a2f43604a0863f1ffffa68cffba3f941fc1fbfff79fffffbceffff7ef3ffff,
      0x5bfff3e54283e0f000000e009805402d43ab5a08607fffff7ecc4d0bffbc4ff77c7ffcfbfff9d57ffff7c7fffff,
      0x5bfff3e782c280f800000e0a9c15402c03204b48e3ffff5ff8b96fa1fd1e1ff17ffffceb7ff9fbfffffdcd7ffff,
      0x5bfff947c78280f800000e0a9c05412c03346a0863fffcfff8d72c757f9c7ff17c7fc2fbfffafbffffff573ffff,
      0x5bfffbc7c28280f80000ae409805412d43a04a0863fffffe788be2bebd23fff3e47ffce3fff9f7ffffefe97ffff,
      0x5bfffbc7c50140f80000ae809805412d43604a0863ffff3f8ecc4ff57897fff8677fe71fffff3efffffee73ffff,
      0x5deafbe78603e0f800000e01980554ac03204a68e3ffffeb9f3ae85effe6cfc1cfffe6fffff9abeffff5cdfffff,
      0x5dffc3e782c3c0f800000e009815466d43a04a0860fffffef7cc42fffc1f9ffe07fffcf87ffd5bfffffdcbbffff,
      0x5dffcbc7c283c0f800000e06d945c12c03204a0863fdffebf73f29fe38e67ff90f7ff8ebfffea8fffff7bd3ffff,
      0x5dfff16787c3c0c800000e009815462e03346a0863fffffef7e223abffbe0ff307ffe0f97ffa3bfffff67fbffff,
      0x5dfff32287c3c0f800014f06b815402c03204a0863ffc7ffa6a73e87fc3f8ffbe7ffc7537ffac7fffff63dfffff,
      0x5dfff32787c3c05800000e009815542e03266a0863fffffffee2285ff89fdff10fffe6e17ff95afffffef9bffff,
      0x5dfff3e64283e0f000000e009805463d43a14a08637ffffff6a1e1d5fc3e8fc8ff7ffce3fffde72ffffee9fffff,
      0x5dfffbc28643e0f000000e009805543c13204a68e37fffffd2d783d4ff10fff9fbffe2ff7ffabf9ffff667fffff,
      0x5e3efbe78783e0b000000e019805492e03204b5863f53fffef19eefeb9f44ff82fffd79ffffddd1ffffbfbfffff,
      0x5e9efbe78783e0e000000e019835602c03204b5863febbfbff39f7aefc1e9fdf3ffff783fff9577ffffdeffffff,
      0x5e9ff3e787c3c0e000000e039a15402c03354a0863fef7ebf4677eb1fff60ff707ffc45f7ffdf97ffff1fffffff,
      0x5f6af3c587c3e0f800001e00980554ac03204a9963fffafe5e7cea8ff99c7ff72fffc6fd7fff571ffff7eefffff,
      0x5f7efbe7c583c05000000e149a95c02c03204a1863fff9dffea3ee8ebc3fdff878ffd7c3fff9cafffffdf9fffff,
      0x5fabd3c7c783c0f800000e05d805412d4b204a0863fffffffe7b8c75f9b07ffbc47fe21bfffee6fffff63fbffff,
      0x5fba5bc787c3e0f000000e00985d546c13204a0863ffffe7f2bbfef43c06ffc7c7fffc437ffadfdffff9d9fffff,
      0x5fbf53e787c3c0d000005e209815546c03204a0863ffc7e7fecc5d7bf8f0dfcf1ffffc587ffad7fffff2f7fffff,
      0x5fbff3e287c3c0d000000e059a15543c03204a0863ffc73ff5e77585fce68ff9fbffc6f17fffa8fffffa77fffff,
      0x5fcbfbc70783c0f800000e00994d412c03204a3963fffffefefa3c7abd80ffd9dfffc653fff95f7ffffabf3ffff,
      0x5fcbfbc787c380f000003e40994d402c13204a0863ffffbffefa3d0ef894fff02fffd7c27ff9abffffef7bfffff,
      0x5fdcf167c783e0f000000e14b80543ac03214a0863f9f7fffe57e2b5fffc4fdf077fd0f3fffe47dffff1ebfffff,
      0x661f93e7c7c3e0f800000e009935402c03204adc617ffffff3fa77f7f8b39ffb3f7ffcc17fff2b5ffffbbbfffff
    ],
    #[
      0x67ec9be78783e0f800000e01992d402c03204acc63fff9fffe9febfaf9b07fd9dfffc45bfffef51ffff7f7bffff,
      0x67ed93e787c3c0f800000e0cd815402c0332ca08607fffffbfdf4ff5fd839ff723ffd6f07fff2b7ffff1ef7ffff,
      0x67edf3e487c3c0f80000cf009815402d2b204a0863bfffffff0f62f7ff10dfcfe3fffa137ffd2b7ffff1dffffff,
      0x67f2f3c7c343e0f800001e0098054cac03204b28e3ffff3fd5fcfc27fd9cffd91bfffade7ffee7affffecefffff,
      0x67f2f9a78783e0f800000e0198054cac03204b2a63ffffebf3fcebd63f9f9fd83bffe60bfffde8effffacefffff,
      0x67f3fbc307c3e0f000000e0098cd402c13204b2962ffffff9ffa6b8bf917fffe7ffff2f07fff2b5ffff1effffff,
      0x67fe63c4c7c3e0f800001e12d805402c032c5a0863fff8fff89ffdaff91e7fc7f9ffd79c7fffd4affffaf73ffff,
      0x67fe93c7c7c1a0f800001e0098054c6c03324e0863fff85e788bf7f5f83efff0fcffff587ffffbdffffe5efffff,
      0x67fef187c7c3e09800001e0098054c2e03326a0863fffffef47ce2a7ff13ffdf18ffe2dc7ffee6affff7ff3ffff,
      0x67fefbe48781a0f800000e0198054c3d23604a0863ffc7ff970ffea7f9f28fc7fbfff213ffff37effff7ef3ffff,
      0x67ff6bc787c3e09000000e0098c5602c13204b2c61fffffffe9f3fdefd067fce0fffe7587ffaf8dffffbfbfffff,
      0x67fffbc7c48180f800012e409805412cc3a04a0863ffffe6f2fa9c3abf9c7fdee47fc7f3ffffa7fffff7c7bffff,
      0x68eef3e7c783e0f000000e00980551ac032f4a0863eebfffff17f571ff12ffcf0f7fc6f3fffff72ffff2bffffff,
      0x68eefbc787c3e0f000000e00991d402cf3204a0863ffffff9fcbfc5efde27fce7fffd4e37fff3affffeecdfffff,
      0x68fef9c78783e0f800000e0f9805402c03316a0863afbfff870ffd07ff13ffc3dfffe7ebfffddcafffffb9bffff,
      0x68ff73c7c783c0f800000e0098054f2c03204b1c63fffffef6a1fef5fce47fcf1f7ff0f3fffd2b7fffffeb3ffff,
      0x68ff8be387c3e0f800000e0ed805513c03204a08607ffffd62bb8bfe3f80ffff23fff79ffffd397ffff33f7ffff,
      0x68fff1c787c3c0f800000e0098f5402c03204b1a63efffffbe5af571fff4ffde3fffe05f7ffabffffffdfd7ffff,
      0x68fff3e78383c0f800000e0098f5402c03204b18e39ffffffe53e98bfc179fdfc3fffeebfffe5cfffffebdfffff,
      0x6eeefbc787c3e09000000e0c9a05402c1331ca0863ff3fe3ffe3eb8afd847ff17fffc6ea7fff5cefffeffdfffff,
      0x6efefbe7c383c09000000e0c9b15c02c03204a1863fffefdf47bfd857d139fc7e77ffe43ffff46fffffbf9fffff,
      0x73ecfbe50783e0f800000e01992d402c03204aa963ffffcffe57fd5638b0ffcf7fffd41bfffdc7afffefeb3ffff,
      0x73ecfbe78503e0f800000e01980552ac03204aa8e3fff9f17ea7e2f4fd3e0fcb1bffd7dffffef79ffff3bbbffff,
      0x73fea3c7c343e0f800001e0ad925c02c03204a0863f7fafff5fbff8ffd307fc63dfff8dd7ffe579fffee7d7ffff,
      0x73ff63e7c503e0f000000e12d805402ca3a14a0863ffff7f8e635c2ff8e65fcb1f7fe7dffffabcfffffa5ffffff,
      0x73ffa3e78343c0f800000e0098154a6d23a04a0862ffffdff899e3afff23dfd83bfffcdc7ff9feffffff58fffff,
      0x73ffa3e7c303e0f000000e0ad805402d23a14a0863efffeff6b983aff9978ff87f7fff1fffff3f5ffff747fffff,
      0x73fff1a787c3c0a800000e0098154a2e03326a0863ffffffa7fc3531ff83dff83bfff75c7ffa3afffff3dfbffff,
      0x73fff2a307c3c0f800012f0ab815402c03204a0863fffffff31f5d85f8f39ff83fffe7437ffad4fffff7e8fffff,
      0x73fff2a787c3c06800000e009815522e032a6a0863ffffe0f2bc62affff3dffe63fff71d7ffafafffffe5fbffff,
      0x73fffbc30543e0f000000e009805523c13204aa8e3cffff7f3d475f43f80fffe3fffd7de7fff37effffbbbfffff,
      0x75ecfbe78603e0f800000e01980552ac03204a68e3ffff5fff0fe3d4f91ecffbc7ffe6fffffeab9ffff7b9bffff
    ],
    #[
      0x75ffc3e78343c0f800000e009815466d23a04a0863ffffff867c42fffc179ffb3bfffc1f7ff95afffff74efffff,
      0x75ffcbc7c303c0f800000e06d925c12c03204a0863f3ffffa6b989fe39f07ff07cfffe1fffffab7ffff667fffff,
      0x75fff1a787c3c0c800000e009815462e03326a0863ffffebf9ca6fabff978fc3fbffd09f7ffd3bffffff7f7ffff,
      0x75fff32307c3c0f800012f06b815402c03204a0863fffffd12a77eb1ff3f8ffb1fffd0f37ffdc57ffff3e77ffff,
      0x75fff32787c3c06800000e009815522e03266a0863ffffffae9c2b8bfc1fdfcbc3fffe5c7ffe37fffffecfbffff,
      0x75fff327c303e0f000000e06b805402d23a14a0863ffe7fc787b5531f9ffcfc63dfff8dffffee8dfffeecdfffff,
      0x75fffbc30643e0f000000e009805523c13204a68e3ffffe395fc63b57f86fff9dffff2fe7ff9abeffff1ddfffff,
      0x765efbe78783e0b000000e019805492e03204b3863f3fffff6a7fef6b9e2cff067ffe7ebfffad79ffff7e9fffff,
      0x769efbe78783e0d000000e019805452e03204b3863fbf9fffee2ef8abd1e1fcfcfffd7fbffff2beffffa7ffffff,
      0x777efbe7c583c06000000e129a95c02c03204a1861ffffff9853e3d4f91e5fff637ff71ffffaa77fffff4ffffff,
      0x77baf3e7c303e0f000012e80980545ac03214a0863fffaf7f8bfe9d1f83fcfcfcc7ffc1ffffddcafffefcbfffff,
      0x77befbe7c683c06000000e129a55c02c03204a1863ffffebf711e2f4f9e25fff2f7ff0fffffa377ffffdeffffff,
      0x77dc6bc787c3e0f000000e00983d526c13204a0863ffffdff4cffd0f7832ffc87fffe6e87fffab9ffff67dfffff,
      0x77dff387c303e0f000000e03b925c02c03214a0863ffffe3f4f98d51f983ffc1ddfffe5fffffa56ffff7bdfffff,
      0x7aeefbc787c3e0a000000e0a9a05402c1331ca0861ffbffc7f13fc54ff307fc63fffd7de7ffd5ceffff3bffffff,
      0x7afefbe7c383c0a000000e0a9b15c02c03204a1863ffffff7739fc54f83e5ffb1cfffe43fffd477ffffbbffffff,
      0x7c9ffbc78383e0f000007e009805402c13204b18e27ffff7f6b9885efd3c7ff72ffffe8bffffea9fffffb9fffff,
      0x7ceefbc787c3e0c000000e069a05402c1331ca0863ff3fffbf3af53e38f0fff11ffff85a7ffaa7efffef7ffffff,
      0x7cfefbe7c383c0c000000e069b15c02c03204a1863bfffebf463fd857dfe1fcee1fff85bffffb8fffffa7ffffff,
      0x7e6ef3e787c3c0b000000e009815492e0331ca0863ffffff5f13fd31fc378fd8e7fffe117ffea57ffff7cdfffff,
      0x7e6efbc7c783c0b000000e009895612d1b204a0863fffffc1ecce1777d307fce7fffe05bfffebd7fffefebfffff,
      0x7e7ef3c38583e0f800001e009805402c03315a98e27ffffd75cbe2b5fd3c7ffb1bffffd3fffe5cdfffff4afffff,
      0x7e7ef3c7c7c1c0b000001e099a05402c03314e0863f6bffc79cbfc2bfd3c7fc7e5fffe9d7fff577fffefe9fffff,
      0x7e7ef9c7c583c0f000009e91b805402c03204a1863ffbafcf89fe3d6bf227fc8ddffff83fffabcffffee7bfffff,
      0x7e7f73c58783c0f800009f009805412c03204b1c63fffffd788bfdd5fdf07fdf07ffd0d3fffe3efffffebd3ffff,
      0x7e7f73c58783c0f800009f11d805412c03204a0863fffffc7f0b5da1f9f67fc767ffd09fffff397fffeefd3ffff,
      0x7e7f73c787c2c0f000000e099c05516c13204a0863ffcffe75dc3c2bff947fc33ffffaf87ff9f97ffff377fffff,
      0x7e7fb3c38783c0f800011f009805412c03204a9c62fffffd4ee72bd7f886fff963ffe60bfff95bffffeffd7ffff,
      0x7e7ffbc78581c0f000000e119c95c02c13204a0860ffffff0ea323d4fc06fff77fffd71bffffc8ffffeef9fffff,
      0x7eaed3c7c783c0f800000e00991d412c57204a0863fff7e3de8beef1f997ffc3e7fff713ffff397ffff7bfbffff,
      0x7eaef3e787c3c0d000000e009815452e0331ca0863fffffbded4ebd1fcbc8ff10ffff88bfffd5bfffffe7dfffff,
      0x7eaefbc7c783c0d000000e009855612d1b204a0863effff7ff19ed7a3c07fff9e37fc753fff9d57ffff5fdfffff
    ],
    #[
      0x7ebef3c38683e0f800001e009805402c03315a58e3ffffefc8b9fc27f8a7fffe63fff4ebfffd3bafffefcbfffff,
      0x7ebef9c7c683c0f000005e91b805402c03204a1863ffffe7cee2ec7abf80ffc63dffe2e3fff9ab7ffffbd7fffff,
      0x7ebf73c68783c0f800005f009805412c03204b1c63ff7ff3f85f5ea7f9fc7fd8e7ffd713ffffd57ffffdcd7ffff,
      0x7ebf73c68783c0f800005f11d805412c03204a0863ffffe7a8d1fd31f982fff8efffc79bfffaa7ffffef5f3ffff,
      0x7ebf73c787c340f000000e059c05516c13204a0860ffffff8f1a3d0bfd067ff3ffffc75a7ffadcfffff2e7fffff,
      0x7ebfd3c38783c0f800011f009805412c03204a5c62fffff3f9d33d7bff347ff867ffc79bfff9dd7fffefe97ffff,
      0x7ecef3e70783e0f000000e009805402d1b214a3963fffffbfe5cf427ffe2cfcbdfffc78bfffe5cdfffee5dfffff,
      0x7edcf3e38783e0f000000e009805402c3b214b1963fffff7f31fefa1fd23cffb3bffd6f3ffff54effffbcbfffff,
      0x7edee3e387c3c0f000000e009805513c37204a1863fffffef50bf43ff8f29ff91bfffee27ffea8fffff1effffff,
      0x7edef3c38703e0f800001e009805402c03315a38e3fffffef6bce2b5fc06fffe0ffff45ffffd3f2ffffdef3ffff,
      0x7edef9c7c703c0f000003e91b805402c03204a1863fffffd785ae15eff847ffe0cffd09ffff9faffffeef9fffff,
      0x7edefb87c383c0f000000e009915c02c03236a1863fffff7729cf476b897fff721fffe5ffffa3effffefcdfffff,
      0x7edf73c70783c0f800003f009805412c03204b1c63fffff4f7e15dabfc347fc87ffff213fffdf97fffff773ffff,
      0x7edf73c70783c0f800003f11d805412c03204a0863fffffcf33b5c35fcbc7fd91fffc653fffaf8fffff9fb3ffff,
      0x7edfe3c38783c0f800011f009805412c03204a3c63fbfffff7e155afff06fff90fffc4ebfff95bfffff33f7ffff,
      0x7edfe3c38783c0f800011f03d805412c03204a0863ffffe87f1a2c2ff8367ffb23ffe6fffff9bf7ffff7e73ffff
    ]
  ]⟩

private def check (c : Case) : Bool := C00NineProof_NinePotentialGreedy.checked c || checkedTable extras c

theorem witness {c : Case} (h : check c = true) : Nonempty (Witness c) := by
  exact (Bool.or_eq_true_iff.mp h).elim C00NineProof_NinePotentialGreedy.witness checked_witness

end C00NineProof_NinePotentialQ1Extras
end

section
/- Search every nine-block clique layout and check its low-potential assignment. -/

open C00NineProof_CliqueColumns C00NineProof_NormalizedCertificate C00NineProof_EightPotentialKernel
open C00NineProof_EightPotentialEnumerate (coreRows triplesWithX pairGraph)
open C00NineProof_NineNormalizedCase (smallRows quadRows)
open C00NineProof_NormalizedCertificate (block quads disjoint unionEdges)
open C00NineProof_NormalizedCertificate (quadsFrom quads_eq)
open C00NineProof_EightQuadFourCheck (pairDegree blockDegree)
open C00NineProof_GmpAccel (maskAt mkEdgePre gmpTryPre gmpTryPre_witness gmpCheckBound gmpCheckBound_witness pairGraphFast pairGraphFast_eq pairGraph_nodup pairGraph_dom enoughGmp enoughGmp_eq or_eq_add_of_disjoint disjMaskGmp disjMaskGmp_eq blockGmp blockGmp_eq edgePows disjPows disjPows_eq)

namespace C00NineProof_NinePotentialEnumerate

private def types (q : Nat) : List Nat := if q = 0 then [0] else [0,1]
private def extraRows (t : Nat) : List (List Nat) := if t = 0 then smallRows else quadRows

private def put (a b c d : Nat) : Nat := if a == b then c else d

private def covers (base : List Block) (tx extra : Block) (i j : Nat) : Array Nat :=
  let masks := (base.map Block.vertices).toArray
  (((List.range 7).map fun k => masks[k]! ||| put k i tx.vertices 0 ||| put k j extra.vertices 0).toArray).push 0

private def potentialCase (base : List Block) (tx extra : Block) (i j : Nat) (graph : List C00NineProof_EightPotentialKernel.Edge) : Case :=
  ⟨covers base tx extra i j, graph, 0⟩

private def enough (core : List Block) (graph : List C00NineProof_EightPotentialKernel.Edge) : Bool :=
  let degrees := ((List.range 12).map fun v => pairDegree graph v + blockDegree core v).toArray
  core.all fun b =>
    let pts := (List.range 12).filter b.vertices.testBit
    decide (12 + pts.length ≤ (pts.map fun v => degrees[v]!).sum)

private def full (core : List Block) : Bool :=
  (core.foldl (fun mask b => mask ||| b.vertices) 0) == 4095

private def enoughFast (core : List Block) (graph : List C00NineProof_EightPotentialKernel.Edge) : Bool :=
  if core.length ≤ 14 then enoughGmp core graph else enough core graph

private lemma enoughFast_eq (core : List Block) (forb : Nat) :
    enoughFast core (pairGraph core forb) = enough core (pairGraph core forb) := by
  unfold enoughFast
  split_ifs with hc
  · exact enoughGmp_eq core _ hc (pairGraph_nodup core forb) (pairGraph_dom core forb)
  · rfl

private def disjMaskFast (a b : Nat) : Bool :=
  if a < 4096 && b < 4096 then disjMaskGmp a b else disjoint a b

private lemma disjMaskFast_eq (a b : Nat) : disjMaskFast a b = disjoint a b := by
  unfold disjMaskFast
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact disjMaskGmp_eq h.1 h.2
  · rfl

private def checkGraph (base : List Block) (tx extra : Block) (forbidden : Nat) : Bool :=
  let core := base ++ [tx, extra]
  let graph := pairGraphFast core forbidden
  if pairDegree graph 11 < 9 || !(enoughFast core graph) then true else
    let mv := base.map Block.vertices
    let m0 := mv[0]!; let m1 := mv[1]!; let m2 := mv[2]!
    let m3 := mv[3]!; let m4 := mv[4]!; let m5 := mv[5]!; let m6 := mv[6]!
    let txv := tx.vertices
    let exv := extra.vertices
    let epOrig := graph.map mkEdgePre
    let ep11 := (graph.filter (fun e => e.2 == 11) ++ graph.filter (fun e => e.2 != 11)).map mkEdgePre
    let epRev := epOrig.reverse
    (List.range 7).all fun i =>
      if !disjMaskFast (maskAt m0 m1 m2 m3 m4 m5 m6 i) txv then true else
      (List.range 7).all fun j =>
        if i == j || !disjMaskFast (maskAt m0 m1 m2 m3 m4 m5 m6 j) exv then true else
        let f0 := m0 + (if 0 == i then txv else 0) + (if 0 == j then exv else 0)
        let f1 := m1 + (if 1 == i then txv else 0) + (if 1 == j then exv else 0)
        let f2 := m2 + (if 2 == i then txv else 0) + (if 2 == j then exv else 0)
        let f3 := m3 + (if 3 == i then txv else 0) + (if 3 == j then exv else 0)
        let f4 := m4 + (if 4 == i then txv else 0) + (if 4 == j then exv else 0)
        let f5 := m5 + (if 5 == i then txv else 0) + (if 5 == j then exv else 0)
        let f6 := m6 + (if 6 == i then txv else 0) + (if 6 == j then exv else 0)
        gmpTryPre 90 f0 f1 f2 f3 f4 f5 f6 ep11 epOrig epRev ||
          C00NineProof_NinePotentialQ1Extras.check (potentialCase base tx extra i j graph)

private def checkFrame (base : List Block) (tx extra : Block) (forbidden : Nat) (frameQuad : Block) : Bool :=
  if disjoint forbidden frameQuad.edges then checkGraph base tx extra (forbidden ||| frameQuad.edges) else true

private def checkLayout (q : Nat) (base : List Block) (tx extra : Block) : Bool :=
  let core := base ++ [tx, extra]
  if q == 4 && !(full core) then true else
    match unionEdges core with
    | none => true
    | some forbidden =>
      if q = 0 then quads.all (checkFrame base tx extra forbidden)
      else checkGraph base tx extra forbidden

private def checkWindow (q t start count : Nat) : Bool :=
  ((triplesWithX.drop start).take count).all fun tx =>
    (extraRows t).all fun extra =>
      C00NineProof_EightCanonicalColumns.templates.all fun col =>
        (coreRows (q-t) col).all fun bs => checkLayout q (bs.map block) (block tx) (block extra)

private def checkExtraWindow (q t txIndex start count : Nat) : Bool :=
  let tx := triplesWithX[txIndex]!
  ((extraRows t).drop start |>.take count).all fun extra =>
    C00NineProof_EightCanonicalColumns.templates.all fun col =>
      (coreRows (q-t) col).all fun bs => checkLayout q (bs.map block) (block tx) (block extra)

theorem extra_windows_cover {q t : Nat}
    (h : ∀ i : Fin 55, ∀ j : Fin (extraRows t).length, checkExtraWindow q t i.val j.val 1 = true) :
    ∀ i : Fin 55, checkWindow q t i.val 1 = true := by
  intro i
  have hlen : triplesWithX.length = 55 := by decide +kernel
  have hi : i.val < triplesWithX.length := hlen.symm ▸ i.isLt
  unfold checkWindow
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  have h := h i ⟨j,hj⟩
  unfold checkExtraWindow at h
  rw [List.drop_eq_getElem_cons hj, getElem!_pos triplesWithX i.val hi] at h
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true] at h
  exact h

theorem checkSpecialization {q t : Nat} (h : ∀ i : Fin 55, checkWindow q t i.val 1 = true)
    {tx extra : List Nat} {col : List Column} {bs : List (List Nat)}
    (ht : tx ∈ triplesWithX) (he : extra ∈ extraRows t) (hc : col ∈ C00NineProof_EightCanonicalColumns.templates)
    (hb : bs ∈ coreRows (q-t) col) : checkLayout q (bs.map block) (block tx) (block extra) = true := by
  have hlen : triplesWithX.length = 55 := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  let j : Fin 55 := ⟨i, by rwa [← hlen]⟩
  have hj := h j
  unfold checkWindow at hj
  change ((triplesWithX.drop i).take 1).all _ = true at hj
  rw [List.drop_eq_getElem_cons hi] at hj
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true] at hj
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hj _ he) _ hc) _ hb

theorem witness {base : List Block} {tx extra : Block} {forbidden i j : Nat}
    (h : checkGraph base tx extra forbidden = true)
    (hx : 9 ≤ pairDegree (pairGraph (base ++ [tx, extra]) forbidden) 11)
    (henough : enough (base ++ [tx, extra]) (pairGraph (base ++ [tx, extra]) forbidden) = true)
    (hi : i < 7) (hj : j < 7) (hne : i ≠ j)
    (hTx : disjoint ((base.map Block.vertices).toArray)[i]! tx.vertices = true)
    (hExtra : disjoint ((base.map Block.vertices).toArray)[j]! extra.vertices = true) :
    Nonempty (Witness (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden))) := by
  simp only [checkGraph, pairGraphFast_eq, enoughFast_eq, disjMaskFast_eq, Nat.not_lt.mpr hx, henough, decide_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, if_false] at h
  have hij : (i == j) = false := by simpa only [beq_eq_false_iff_ne] using hne
  have hArr (k : Nat) : (base.map Block.vertices)[k]! = ((base.map Block.vertices).toArray)[k]! := by
    by_cases hlen : k < (base.map Block.vertices).length <;> simp [getElem!_pos, getElem!_neg, hlen]
  have hmAt (k : Nat) (hk : k < 7) :
      maskAt ((base.map Block.vertices)[0]!) ((base.map Block.vertices)[1]!) ((base.map Block.vertices)[2]!)
        ((base.map Block.vertices)[3]!) ((base.map Block.vertices)[4]!) ((base.map Block.vertices)[5]!)
        ((base.map Block.vertices)[6]!) k = ((base.map Block.vertices).toArray)[k]! := by
    interval_cases k <;> exact hArr _
  have h1' : (!disjoint (maskAt ((base.map Block.vertices)[0]!) ((base.map Block.vertices)[1]!)
      ((base.map Block.vertices)[2]!) ((base.map Block.vertices)[3]!) ((base.map Block.vertices)[4]!)
      ((base.map Block.vertices)[5]!) ((base.map Block.vertices)[6]!) i) tx.vertices) = false := by
    rw [hmAt i hi, hTx]; rfl
  have h2' : (!disjoint (maskAt ((base.map Block.vertices)[0]!) ((base.map Block.vertices)[1]!)
      ((base.map Block.vertices)[2]!) ((base.map Block.vertices)[3]!) ((base.map Block.vertices)[4]!)
      ((base.map Block.vertices)[5]!) ((base.map Block.vertices)[6]!) j) extra.vertices) = false := by
    rw [hmAt j hj, hExtra]; rfl
  have ha := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [h1', Bool.false_eq_true, ↓reduceIte] at ha
  have hab2 := List.all_eq_true.mp ha j (List.mem_range.mpr hj)
  simp only [hij, h2', Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hab2
  rcases Bool.or_eq_true_iff.mp hab2 with hg | hq
  · have hcov (k : Nat) (hk : k < 7) :
        (base.map Block.vertices)[k]! + (if k == i then tx.vertices else 0) + (if k == j then extra.vertices else 0) =
        (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).rowMasks[k]! |||
          (if k == (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).distinguished then
            (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).rowMasks[7]! else 0) := by
      have h7 : (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).rowMasks[7]! = 0 := by
        unfold potentialCase covers; simp [Array.getElem!_eq_getD, Array.getD]
      rw [h7, show (if k == (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).distinguished then (0 : Nat) else 0) = 0 by split_ifs <;> rfl, Nat.or_zero]
      have hk7 : (potentialCase base tx extra i j (pairGraph (base ++ [tx, extra]) forbidden)).rowMasks[k]! =
          ((base.map Block.vertices).toArray)[k]! ||| put k i tx.vertices 0 ||| put k j extra.vertices 0 := by
        unfold potentialCase covers
        rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt (by simp; omega)]
        simp [hk]
      rw [hk7]
      have hmk : (base.map Block.vertices)[k]! = ((base.map Block.vertices).toArray)[k]! := hArr k
      rw [hmk]; unfold put
      by_cases hki : k = i
      · subst hki
        have hne' : (k == j) = false := beq_eq_false_iff_ne.mpr hne
        simp only [beq_self_eq_true, hne', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.or_zero]
        exact (or_eq_add_of_disjoint hTx).symm
      · have hki' : (k == i) = false := beq_eq_false_iff_ne.mpr hki
        by_cases hkj : k = j
        · subst hkj
          simp only [hki', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_zero, Nat.or_zero]
          exact (or_eq_add_of_disjoint hExtra).symm
        · have hkj' : (k == j) = false := beq_eq_false_iff_ne.mpr hkj
          simp only [hki', hkj', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.or_zero]
    rw [← List.map_reverse] at hg
    obtain ⟨w, _⟩ := gmpTryPre_witness le_rfl (pairGraph_nodup _ _) (pairGraph_dom _ _)
      (hcov 0 (by decide)) (hcov 1 (by decide)) (hcov 2 (by decide)) (hcov 3 (by decide))
      (hcov 4 (by decide)) (hcov 5 (by decide)) (hcov 6 (by decide)) hg
    exact ⟨w⟩
  · exact C00NineProof_NinePotentialQ1Extras.witness hq

private def mkRowGmp (vs : List Nat) : Block × List Nat :=
  if vs.all (fun v => decide (v < 12)) then (blockGmp vs, edgePows vs) else (block vs, [])

private def disjFast (forb : Nat) (r : Block × List Nat) : Bool :=
  match r.2 with
  | [] => disjoint forb r.1.edges
  | _ => disjPows forb r.2

private lemma mkRowGmp_fst (vs : List Nat) : (mkRowGmp vs).1 = block vs := by
  unfold mkRowGmp
  split_ifs with h
  · exact blockGmp_eq vs (fun v hv => of_decide_eq_true (List.all_eq_true.mp h v hv))
  · rfl

private lemma disjFast_mkRowGmp (forb : Nat) (vs : List Nat) :
    disjFast forb (mkRowGmp vs) = disjoint forb (block vs).edges := by
  unfold mkRowGmp
  split_ifs with h
  · have hvs : ∀ v ∈ vs, v < 12 := fun v hv => of_decide_eq_true (List.all_eq_true.mp h v hv)
    unfold disjFast; dsimp only
    cases hep : edgePows vs with
    | nil => rw [blockGmp_eq vs hvs]
    | cons p ps =>
      change disjPows forb (p :: ps) = _
      rw [← hep]
      exact disjPows_eq forb vs hvs
  · rfl

private def unionEdgesGmp (rows : List (Block × List Nat)) : Option Nat :=
  rows.foldlM (fun acc r => if disjFast acc r then some (acc + r.1.edges) else none) 0

private lemma unionEdgesGmp_eq (bs : List (List Nat)) :
    unionEdgesGmp (bs.map mkRowGmp) = unionEdges (bs.map block) := by
  unfold unionEdgesGmp unionEdges
  have hgo : ∀ (l : List (List Nat)) (acc : Nat),
      (l.map mkRowGmp).foldlM (fun a r => if disjFast a r then some (a + r.1.edges) else none) acc =
      (l.map block).foldlM (fun a (b : Block) => if (a &&& b.edges) == 0 then some (a ||| b.edges) else none) acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons vs l ih =>
      intro acc
      simp only [List.map_cons, List.foldlM_cons, disjFast_mkRowGmp, mkRowGmp_fst]
      change (if disjoint acc (block vs).edges = true then some (acc + (block vs).edges) else none) >>= _ =
        (if disjoint acc (block vs).edges = true then some (acc ||| (block vs).edges) else none) >>= _
      by_cases hd : disjoint acc (block vs).edges = true
      · rw [if_pos hd, if_pos hd, or_eq_add_of_disjoint hd]
        exact ih _
      · rw [if_neg hd, if_neg hd]; rfl
  exact hgo bs 0

private def allRawCores (r : Nat) : List (List (List Nat)) :=
  C00NineProof_EightCanonicalColumns.templates.flatMap (coreRows r)

private def checkFrameFast (base : List Block) (tx extra : Block) (forbidden : Nat) (fq : Block × List Nat) : Bool :=
  if disjFast forbidden fq then checkGraph base tx extra (forbidden + fq.1.edges) else true

private lemma checkFrameFast_eq (base : List Block) (tx extra : Block) (forbidden : Nat) (vs : List Nat) :
    checkFrameFast base tx extra forbidden (mkRowGmp vs) = checkFrame base tx extra forbidden (block vs) := by
  unfold checkFrameFast checkFrame
  rw [disjFast_mkRowGmp, mkRowGmp_fst]
  by_cases hd : disjoint forbidden (block vs).edges = true
  · rw [if_pos hd, if_pos hd, or_eq_add_of_disjoint hd]
  · rw [if_neg hd, if_neg hd]

private def checkFast (q t bStart bCount tStart tCount : Nat) : Bool :=
  let txs := ((triplesWithX.drop tStart).take tCount).map mkRowGmp
  let exs := (extraRows t).map mkRowGmp
  let qds := if q = 0 then (quadsFrom (List.range 11)).map mkRowGmp else []
  (((allRawCores (q - t)).drop bStart).take bCount).all fun bs =>
    let rows := bs.map mkRowGmp
    match unionEdgesGmp rows with
    | none => true
    | some bE =>
      let base := rows.map Prod.fst
      txs.all fun tx =>
        if !(disjFast bE tx) then true
        else
          let bE2 := bE + tx.1.edges
          exs.all fun extra =>
            if !(disjFast bE2 extra) then true
            else
              let core := base ++ [tx.1, extra.1]
              if q == 4 && !(full core) then true
              else
                let forbidden := bE2 + extra.1.edges
                if q = 0 then qds.all (checkFrameFast base tx.1 extra.1 forbidden)
                else checkGraph base tx.1 extra.1 forbidden

private lemma unionEdges_append_two (base : List Block) (tx extra : Block) :
    unionEdges (base ++ [tx, extra]) =
      match unionEdges base with
      | none => none
      | some bE =>
        if disjoint bE tx.edges then
          let bE2 := bE + tx.edges
          if disjoint bE2 extra.edges then some (bE2 + extra.edges) else none
        else none := by
  unfold unionEdges
  rw [List.foldlM_append]
  cases h : List.foldlM (fun acc (b : Block) => if (acc &&& b.edges) == 0 then some (acc ||| b.edges) else none) 0 base with
  | none => rfl
  | some bE =>
    simp only [List.foldlM_cons, List.foldlM_nil]
    change (if disjoint bE tx.edges = true then some (bE ||| tx.edges) else none) >>= _ = _
    by_cases h1 : disjoint bE tx.edges = true
    · rw [if_pos h1, if_pos h1, or_eq_add_of_disjoint h1]
      change (if disjoint (bE + tx.edges) extra.edges = true then some ((bE + tx.edges) ||| extra.edges) else none) >>= some = _
      by_cases h2 : disjoint (bE + tx.edges) extra.edges = true
      · rw [if_pos h2, if_pos h2, or_eq_add_of_disjoint h2]; rfl
      · rw [if_neg h2, if_neg h2]; rfl
    · rw [if_neg h1, if_neg h1]; rfl

theorem checkFast_implies_window {q t : Nat}
    (h : ∀ b : Fin (allRawCores (q - t)).length, ∀ i : Fin 55, checkFast q t b.val 1 i.val 1 = true) :
    ∀ i : Fin 55, checkWindow q t i.val 1 = true := by
  intro i
  have hlen : triplesWithX.length = 55 := by decide +kernel
  have hi : i.val < triplesWithX.length := hlen.symm ▸ i.isLt
  unfold checkWindow
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true]
  apply List.all_eq_true.mpr; intro ex hex
  apply List.all_eq_true.mpr; intro col hcol
  apply List.all_eq_true.mpr; intro bs hbs
  have hmem : bs ∈ allRawCores (q - t) := List.mem_flatMap.mpr ⟨col, hcol, hbs⟩
  obtain ⟨b, hb, hbeq⟩ := List.mem_iff_getElem.mp hmem
  have hf := h ⟨b, hb⟩ i
  unfold checkFast at hf
  rw [List.drop_eq_getElem_cons hb, List.drop_eq_getElem_cons hi] at hf
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, hbeq] at hf
  have hbase : (bs.map mkRowGmp).map Prod.fst = bs.map block := by
    rw [List.map_map]; exact List.map_congr_left fun vs _ => mkRowGmp_fst vs
  rw [unionEdgesGmp_eq, hbase] at hf
  unfold checkLayout
  dsimp only
  rw [unionEdges_append_two]
  cases hu : unionEdges (bs.map block) with
  | none =>
    simp only [hu]
    split_ifs <;> rfl
  | some bE =>
    rw [hu] at hf
    dsimp only at hf
    rw [disjFast_mkRowGmp, mkRowGmp_fst] at hf
    cases h1 : disjoint bE (block (triplesWithX[i.val]'hi)).edges
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      have hf2 := List.all_eq_true.mp hf (mkRowGmp ex) (List.mem_map.mpr ⟨ex, hex, rfl⟩)
      rw [disjFast_mkRowGmp, mkRowGmp_fst] at hf2
      cases h2 : disjoint (bE + (block (triplesWithX[i.val]'hi)).edges) (block ex).edges
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢
        by_cases hq4 : (q == 4 && !(full (bs.map block ++ [block (triplesWithX[i.val]'hi), block ex]))) = true
        · rw [if_pos hq4]
        · rw [if_neg hq4] at hf2 ⊢
          by_cases hq0 : q = 0
          · simp only [hq0, ↓reduceIte] at hf2 ⊢
            rw [quads_eq]
            apply List.all_eq_true.mpr; intro fq hfq
            obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hfq
            rw [← checkFrameFast_eq]
            exact List.all_eq_true.mp hf2 (mkRowGmp vs) (List.mem_map.mpr ⟨vs, hvs, rfl⟩)
          · simp only [hq0, ↓reduceIte] at hf2 ⊢
            exact hf2

theorem checkFast_split_b {q t bStart bCount tStart tCount : Nat}
    (h : checkFast q t bStart bCount tStart tCount = true)
    {b : Nat} (hb1 : bStart ≤ b) (hb2 : b < bStart + bCount) (hbLen : b < (allRawCores (q - t)).length)
    {i : Nat} (hi1 : tStart ≤ i) (hi2 : i < tStart + tCount) (hiLen : i < triplesWithX.length) :
    checkFast q t b 1 i 1 = true := by
  unfold checkFast at h ⊢
  generalize allRawCores (q - t) = cores at h hbLen ⊢
  generalize triplesWithX = txs0 at h hiLen ⊢
  have hmemB : cores[b]'hbLen ∈ (cores.drop bStart).take bCount := by
    rw [List.mem_iff_getElem]
    refine ⟨b - bStart, ?_, ?_⟩
    · simp [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  have hB := List.all_eq_true.mp h _ hmemB
  rw [List.drop_eq_getElem_cons hbLen, List.drop_eq_getElem_cons hiLen]
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only at hB ⊢
  cases hu : unionEdgesGmp ((cores[b]'hbLen).map mkRowGmp) with
  | none => rfl
  | some bE =>
    rw [hu] at hB
    have hmemT : mkRowGmp (txs0[i]'hiLen) ∈ (((txs0.drop tStart).take tCount).map mkRowGmp) := by
      apply List.mem_map.mpr
      refine ⟨txs0[i]'hiLen, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨i - tStart, ?_, ?_⟩
      · simp [List.length_take, List.length_drop]; omega
      · rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hB _ hmemT

theorem checkFast_of_range {q t bStart bCount tStart tCount : Nat}
    (h : checkFast q t bStart bCount tStart tCount = true)
    {b : Nat} (hb1 : bStart ≤ b) (hb2 : b < bStart + bCount) (hbLen : b < (allRawCores (q - t)).length)
    {i : Nat} (hi1 : tStart ≤ i) (hi2 : i < tStart + tCount) (hi55 : i < 55) :
    checkFast q t b 1 i 1 = true :=
  checkFast_split_b h hb1 hb2 hbLen hi1 hi2 ((by decide +kernel : triplesWithX.length = 55).symm ▸ hi55)

theorem checkFast_window_of_all {q t bCount : Nat}
    (hn : (allRawCores (q - t)).length ≤ bCount)
    (h : checkFast q t 0 bCount 0 55 = true) :
    ∀ i : Fin 55, checkWindow q t i.val 1 = true :=
  checkFast_implies_window fun b i =>
    checkFast_of_range h (Nat.zero_le _) (by have := b.isLt; omega) b.isLt (Nat.zero_le _) (by have := i.isLt; omega) i.isLt

end C00NineProof_NinePotentialEnumerate
end

section
/- The normalized layout preserves linearity, the quad count, and color coverage. -/

open Finset C00NineProof_CliqueColumns C00NineProof_EncodedFamily C00NineProof_NormalizedCertificate
  C00NineProof_EightNormalizedCase C00NineProof_CliqueFillingComplete
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.core Circumstances.frame
  Circumstances.proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (large_max)
open C00NineProof_EightNormalizedCase (Tx tx_card)
open C00NineProof_NormalizedCertificate (block fold_vertices_test disjoint unionEdges)

namespace C00NineProof_EightLayoutFacts

variable {D : Circumstances}

private def actual (R : Layout D) : List B :=
  (List.ofFn fun i => (R.row i).1) ++ [(Tx D).1]

private def encoded (R : Layout D) : List (List Nat) :=
  List.ofFn R.points ++ [R.txPoints]

private def core (R : Layout D) : List Block := (encoded R).map block

private def mask (R : Layout D) : Nat := ((core R).map Block.edges).foldl (· ||| ·) 0

private noncomputable def distinguished (R : Layout D) : Row := R.palette.symm (Circumstances.c D (Tx D))

theorem actual_nodup (R : Layout D) : (actual R).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective (fun i j h =>
    R.injective (Subtype.ext h)), by simp, ?_⟩
  intro a ha b hb he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact R.notTx i (Subtype.ext (he.trans (List.mem_singleton.mp hb)))

theorem actual_set (R : Layout D) : (actual R).toFinset = Triples (Circumstances.M D) := by
  ext B
  rw [List.mem_toFinset, actual, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact (R.row i).2
    · rw [List.mem_singleton.mp h]
      exact (Tx D).2
  · intro hb
    rcases R.exhaustive ⟨B, hb⟩ with h | ⟨i, h⟩
    · exact Or.inr (List.mem_singleton.mpr (congrArg Subtype.val h))
    · exact Or.inl (List.mem_ofFn.mpr ⟨i, congrArg Subtype.val h.symm⟩)

theorem encoding (R : Layout D) : List.Forall₂ (Encodes R.label.toEmbedding) (encoded R) (actual R) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [encoded, actual], ?_⟩
  intro i hi hj
  simp only [encoded, actual, List.get_eq_getElem]
  by_cases h7 : i < 7
  · rw [List.getElem_append_left (by simp [h7]), List.getElem_append_left (by simp [h7]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact R.points_enc ⟨i, h7⟩
  · have hi7 : i = 7 := by simp [encoded] at hi; omega
    subst hi7
    rw [List.getElem_append_right (by simp : 7 ≤ (List.ofFn R.points).length),
      List.getElem_append_right (by simp : 7 ≤ (List.ofFn fun i => (R.row i).1).length)]
    simpa using R.tx_enc

theorem core_linear (R : Layout D) : (core R).Pairwise (fun a b => a.edges &&& b.edges = 0) := by
  apply family_mask_linear (encoding R)
  have hmem (b : B) (h : b ∈ actual R) : b ∈ Circumstances.L D :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp
      (show b ∈ Triples (Circumstances.M D) from actual_set R ▸ List.mem_toFinset.mpr h)).1
  exact (actual_nodup R).imp_of_mem (fun ha hb hne =>
    QuadFrame.linear (Circumstances.frame D) _ (hmem _ ha) _ (hmem _ hb) hne)

theorem union_mask (R : Layout D) : unionEdges (core R) = some (mask R) :=
  C00NineProof_MaskBridge.merge_fixed _ (core_linear R)

private theorem quad_count (bs : List B) (hs : ∀ b ∈ bs, 3 ≤ b.card ∧ b.card ≤ 4) :
    ((bs.map fun b => b.card - 3).sum) = (bs.filter fun b => b.card = 4).length := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    have h := hs b (List.mem_cons_self ..)
    have htail := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    by_cases h4 : b.card = 4
    · simp [h4, htail, Nat.add_comm]
    · have h3 : b.card = 3 := by omega
      simp [h3, htail]

theorem rows_quad_count (R : Layout D) :
    rowQuads R.row = ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card := by
  have hs (b : B) (hb : b ∈ actual R) : 3 ≤ b.card ∧ b.card ≤ 4 := by
    have hb' : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
    exact ⟨(mem_filter.mp hb').2, large_max D ⟨b, hb'⟩⟩
  calc
    rowQuads R.row = (((actual R).map fun b => b.card - 3).sum) := by
      have hm : List.ofFn (fun i => (R.row i).1) =
          (List.finRange 7).map (fun i => (R.row i).1) := by
        rw [List.finRange, List.map_ofFn]
        rfl
      simp only [rowQuads, actual, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, tx_card D, Nat.sub_self, Nat.add_zero, hm, List.map_map, Function.comp_def]
    _ = ((actual R).filter fun b => b.card = 4).length := quad_count _ hs
    _ = ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card := by
      rw [← List.toFinset_card_of_nodup ((actual_nodup R).filter _), List.toFinset_filter, actual_set]
      simp only [decide_eq_true_eq]

private theorem label_bit {R : Layout D} {xs : List Nat} {b : B}
    (h : Encodes R.label.toEmbedding xs b) (v : V) :
    (block xs).vertices.testBit (R.label v).val = decide (v ∈ b) := by
  have hv : (R.label v).val ∈ xs ↔ v ∈ b := by
    rw [h]
    exact ⟨fun ⟨u, hu, he⟩ => R.label.injective (Fin.ext he) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
  simp only [block, fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem, hv]

theorem mask_at (R : Layout D) (i : Row) :
    ((core R).map Block.vertices).toArray[i.val]! = (block (R.points i)).vertices := by
  simp only [core, encoded]; fin_cases i <;> rfl

theorem mask_last (R : Layout D) :
    ((core R).map Block.vertices).toArray[7]! = (block R.txPoints).vertices := by
  simp [core, encoded, List.map_append, List.map_ofFn, List.getElem_append_right, getElem!_pos]

theorem distinguished_disjoint (R : Layout D) :
    disjoint ((core R).map Block.vertices).toArray[(distinguished R).val]!
      (block R.txPoints).vertices = true := by
  let i := distinguished R
  have hcolor : Circumstances.c D (R.row i) = Circumstances.c D (Tx D) := by
    rw [← R.color i]
    exact R.palette.apply_symm_apply _
  have hd : Disjoint (R.row i).1 (Tx D).1 := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact Circumstances.proper D _ _ (R.notTx i) ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩ hcolor
  rw [mask_at]
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hn : n < 12
  · let v := R.label.symm ⟨n, hn⟩
    have he : (R.label v).val = n := by simp [v]
    rw [← he, label_bit (R.points_enc i), label_bit R.tx_enc]
    by_cases hv : v ∈ (R.row i).1
    · simp [hv, fun ht => disjoint_left.mp hd hv ht]
    · simp [hv]
  · have hx (xs : List Nat) (b : B) (h : Encodes R.label.toEmbedding xs b) :
        (block xs).vertices.testBit n = false := by
      unfold block
      rw [fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem]
      apply decide_eq_false
      intro hm
      obtain ⟨v, _, he⟩ := (h n).mp hm
      exact hn (he ▸ (R.label v).isLt)
    rw [hx _ _ (R.points_enc i)]
    rfl

theorem covers (R : Layout D) (T : Large D) (v : V)
    (hv : v ∈ T.1.map R.label.toEmbedding) :
    let i := (R.palette.symm (Circumstances.c D T)).val
    (((core R).map Block.vertices).toArray[i]! |||
      (if i == (distinguished R).val then ((core R).map Block.vertices).toArray[7]! else 0)).testBit v.val = true := by
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  rcases R.exhaustive T with rfl | ⟨i, rfl⟩
  · change ((_ ||| (if (distinguished R).val == (distinguished R).val then _ else 0)).testBit
      (R.label w).val) = true
    rw [beq_self_eq_true, if_pos rfl, mask_last, Nat.testBit_or, label_bit R.tx_enc w]
    simp [hw]
  · have hi : R.palette.symm (Circumstances.c D (R.row i)) = i := by
      rw [← R.color i, Equiv.symm_apply_apply]
    dsimp only
    rw [hi, mask_at, Nat.testBit_or, Equiv.coe_toEmbedding, label_bit (R.points_enc i) w]
    simp [hw]

end C00NineProof_EightLayoutFacts
end

section
/- The normalized clique, distinguished triple and extra block encode the whole core. -/

open Finset C00NineProof_CliqueColumns C00NineProof_EncodedFamily C00NineProof_NormalizedCertificate C00NineProof_NineNormalizedCase
open scoped Classical
open private QuadCore.subset QuadFrame.linear
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.core Circumstances.frame Circumstances.proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00NineProof_EightNormalizedCase (Tx tx_card)
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (large_max)
open C00NineProof_MaskBridge (vertex_mask_bit)
open C00NineProof_NormalizedCertificate (block disjoint unionEdges)
open C00NineProof_EightLayoutFacts (quad_count)
open C00NineProof_NinePotentialEnumerate (covers potentialCase put)
open C00NineProof_CliqueFillingComplete (rowQuads)

namespace C00NineProof_NineLayoutFacts

variable {D : Circumstances}

private def actual (R : Layout D) : List B := (List.ofFn fun i => (R.row i).1) ++ [(Tx D).1, R.extra.1]
private def encoded (R : Layout D) : List (List Nat) := List.ofFn R.points ++ [R.txPoints, R.extraPoints]
private def base (R : Layout D) : List Block := (List.ofFn R.points).map block
private def core (R : Layout D) : List Block := base R ++ [block R.txPoints, block R.extraPoints]
private def mask (R : Layout D) : Nat := ((core R).map Block.edges).foldl (· ||| ·) 0

private noncomputable def txColor (R : Layout D) : Row := R.palette.symm (Circumstances.c D (Tx D))
private noncomputable def extraColor (R : Layout D) : Row := R.palette.symm (Circumstances.c D R.extra)

private theorem actual_nodup (R : Layout D) : (actual R).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective (fun i j h => R.injective (Subtype.ext h)), ?_, ?_⟩
  · have h : (Tx D).1 ≠ R.extra.1 := fun he => R.extra_notTx (Subtype.ext he.symm)
    simp [h]
  · intro a ha b hb he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact R.notTx i (Subtype.ext he)
    · exact R.extra_notRow i (Subtype.ext he.symm)

private theorem actual_set (R : Layout D) : (actual R).toFinset = Triples (Circumstances.M D) := by
  ext B
  rw [List.mem_toFinset, actual, List.mem_append]
  simp only [List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i,rfl⟩ | rfl | rfl)
    · exact (R.row i).2
    · exact (Tx D).2
    · exact R.extra.2
  · intro hb
    rcases R.exhaustive ⟨B,hb⟩ with h | h | ⟨i,h⟩
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
    · exact Or.inl ⟨i,congrArg Subtype.val h.symm⟩

private theorem encoding (R : Layout D) : List.Forall₂ (Encodes R.label.toEmbedding) (encoded R) (actual R) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [encoded, actual], ?_⟩
  intro i hi hj
  simp only [encoded, actual, List.get_eq_getElem]
  by_cases h7 : i < 7
  · rw [List.getElem_append_left (by simp [h7]), List.getElem_append_left (by simp [h7]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact R.points_enc ⟨i, h7⟩
  · by_cases h7eq : i = 7
    · subst h7eq
      rw [List.getElem_append_right (by simp : 7 ≤ (List.ofFn R.points).length),
        List.getElem_append_right (by simp : 7 ≤ (List.ofFn fun i => (R.row i).1).length)]
      simpa using R.tx_enc
    · have hi8 : i = 8 := by simp [encoded] at hi; omega
      subst hi8
      rw [List.getElem_append_right (by simp : (List.ofFn R.points).length ≤ 8),
        List.getElem_append_right (by simp : (List.ofFn fun i => (R.row i).1).length ≤ 8)]
      simpa using R.extra_enc

private theorem core_eq (R : Layout D) : core R = (encoded R).map block := by simp [core,encoded,base]

private theorem core_linear (R : Layout D) : (core R).Pairwise (fun a b => a.edges &&& b.edges = 0) := by
  rw [core_eq]
  apply family_mask_linear (encoding R)
  have hmem (b : B) (h : b ∈ actual R) : b ∈ Circumstances.L D :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp
      (show b ∈ Triples (Circumstances.M D) from actual_set R ▸ List.mem_toFinset.mpr h)).1
  exact (actual_nodup R).imp_of_mem (fun ha hb hne =>
    QuadFrame.linear (Circumstances.frame D) _ (hmem _ ha) _ (hmem _ hb) hne)

private theorem union_mask (R : Layout D) : unionEdges (core R) = some (mask R) :=
  C00NineProof_MaskBridge.merge_fixed _ (core_linear R)

private theorem count_quads (R : Layout D) : rowQuads R.row + (R.extra.1.card - 3) =
    ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card := by
  have hs (b : B) (hb : b ∈ actual R) : 3 ≤ b.card ∧ b.card ≤ 4 := by
    have hb' : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
    exact ⟨(mem_filter.mp hb').2, large_max D ⟨b,hb'⟩⟩
  calc
    _ = (((actual R).map fun b => b.card - 3).sum) := by
      have hm : List.ofFn (fun i => (R.row i).1) = (List.finRange 7).map (fun i => (R.row i).1) := by
        simp [List.finRange, List.map_ofFn]
      simp only [rowQuads, actual, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, tx_card D, Nat.sub_self, Nat.zero_add, Nat.add_zero, hm, List.map_map, Function.comp_def]
    _ = ((actual R).filter fun b => b.card = 4).length := quad_count _ hs
    _ = _ := by rw [← List.toFinset_card_of_nodup ((actual_nodup R).filter _), List.toFinset_filter, actual_set]; simp only [decide_eq_true_eq]

private theorem bit_of_encoding {l : V ≃ V} {T : B} {xs : List Nat} (h : Encodes l.toEmbedding xs T) (v : V) :
    (block xs).vertices.testBit (l v).val = true ↔ v ∈ T := by
  rw [vertex_mask_bit, h]
  exact ⟨fun ⟨u,hu,he⟩ => l.injective (Fin.ext he) ▸ hu, fun hv => ⟨v,hv,rfl⟩⟩

private theorem disjoint_of_encoding {l : V ≃ V} {U T : B} {as bs : List Nat}
    (ha : Encodes l.toEmbedding as U) (hb : Encodes l.toEmbedding bs T) (hd : Disjoint U T) :
    disjoint (block as).vertices (block bs).vertices = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨v,hv,hv'⟩ := (ha i).mp ((vertex_mask_bit ..).mp h1)
  obtain ⟨u,hu,hu'⟩ := (hb i).mp ((vertex_mask_bit ..).mp h2)
  exact disjoint_left.mp hd hv ((l.injective (Fin.ext (hu'.trans hv'.symm))) ▸ hu)

private theorem base_mask (R : Layout D) (i : Row) : ((base R).map Block.vertices).toArray[i.val]! =
    (block (R.points i)).vertices := by
  simp only [base]; fin_cases i <;> rfl

private theorem tx_disjoint (R : Layout D) : disjoint ((base R).map Block.vertices).toArray[(txColor R).val]!
    (block R.txPoints).vertices = true := by
  rw [base_mask]
  apply disjoint_of_encoding (R.points_enc _) R.tx_enc
  apply disjoint_left.mpr
  intro v hv hV
  have eqColor : Circumstances.c D (R.row (txColor R)) = Circumstances.c D (Tx D) :=
    (R.color _).symm.trans (R.palette.apply_symm_apply _)
  exact Circumstances.proper D _ _ (R.notTx _) ⟨v, mem_inter.mpr ⟨hv,hV⟩⟩ eqColor

private theorem extra_disjoint (R : Layout D) : disjoint ((base R).map Block.vertices).toArray[(extraColor R).val]!
    (block R.extraPoints).vertices = true := by
  rw [base_mask]
  apply disjoint_of_encoding (R.points_enc _) R.extra_enc
  apply disjoint_left.mpr
  intro v hv hV
  have eqColor : Circumstances.c D (R.row (extraColor R)) = Circumstances.c D R.extra :=
    (R.color _).symm.trans (R.palette.apply_symm_apply _)
  exact Circumstances.proper D _ _ (R.extra_notRow _).symm ⟨v, mem_inter.mpr ⟨hv,hV⟩⟩ eqColor

private theorem colors_ne (R : Layout D) : (txColor R).val ≠ (extraColor R).val := fun he =>
  R.color_distinct (R.palette.symm.injective (Fin.ext he.symm))

private theorem covers_at (R : Layout D) (i : Row) :
    (covers (base R) (block R.txPoints) (block R.extraPoints) (txColor R).val (extraColor R).val)[i.val]! =
      (block (R.points i)).vertices ||| put i.val (txColor R).val (block R.txPoints).vertices 0 |||
        put i.val (extraColor R).val (block R.extraPoints).vertices 0 := by
  unfold covers
  rw [getElem!_pos _ _ (by simp; omega)]
  rw [Array.getElem_push_lt (by simpa using i.isLt)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]; rw [base_mask]

private theorem covers_last (R : Layout D) :
    (covers (base R) (block R.txPoints) (block R.extraPoints) (txColor R).val (extraColor R).val)[7]! = 0 := by
  unfold covers
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem cover (R : Layout D) (T : Large D) (v : V) (hv : v ∈ T.1.map R.label.toEmbedding) :
    let i := (R.palette.symm (Circumstances.c D T)).val
    let c := potentialCase (base R) (block R.txPoints) (block R.extraPoints) (txColor R).val (extraColor R).val []
    (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true := by
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
  change ((_ ||| if _ then _ else 0).testBit (R.label w).val) = true
  simp only [potentialCase, covers_last, ite_self, Nat.or_zero]
  rw [covers_at]
  rcases R.exhaustive T with rfl | rfl | ⟨i,rfl⟩
  · have hb := (bit_of_encoding R.tx_enc w).mpr hw
    simp [txColor,put,Nat.testBit_or,hb]
  · have hb := (bit_of_encoding R.extra_enc w).mpr hw
    simp [extraColor,put,Nat.testBit_or,hb]
  · have hi : R.palette.symm (Circumstances.c D (R.row i)) = i := by rw [← R.color, Equiv.symm_apply_apply]
    have hb := (bit_of_encoding (R.points_enc i) w).mpr hw
    simp [hi,Nat.testBit_or,hb]

end C00NineProof_NineLayoutFacts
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
  suba2_full_Y suba2_used_x suba2_f_pair_rdeg_ge5 suba2_sum_I_split
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (linear)

open C00NineProof_EightFreeCover (free Y free_card)

namespace C00NineProof_NineFreeCover

private theorem free_blocks_bound (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card ≤ 9) :
    ((univ : Finset (Large D)).filter fun b => Circumstances.c D b ∈ free D).card ≤ 4 := by
  let c := Circumstances.c D
  let L := Circumstances.labels D
  let C := (univ : Finset (Large D)).filter fun b => c b ∈ free D
  let O : Finset I := {SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L}
  have hCsum : C.card = ∑ i ∈ free D, csz c i := by
    rw [card_eq_sum_card_fiberwise (s := C) (t := free D) (f := c)
      (fun b hb => (mem_filter.mp hb).2)]
    apply sum_congr rfl
    intro i hi
    change (C.filter fun b => c b = i).card = (cblk c i).card
    congr 1
    ext b
    simp only [C, cblk, mem_filter, mem_univ, mem_attach, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hi, h⟩⟩
  have hO : O.card = 3 := by
    simp [O, SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi12 L]
  have hOsum : 3 ≤ ∑ i ∈ O, csz c i := by
    calc
      3 = ∑ _i ∈ O, 1 := by rw [sum_const, smul_eq_mul, mul_one, hO]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have hsum : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  have hsplit : (∑ i : I, csz c i) = (∑ i ∈ free D, csz c i) +
      (∑ i ∈ O, csz c i) + 2 := by
    rw [← show csz c (SubA2Frame.i3 L) = 2 from hc]
    exact suba2_sum_I_split L (csz c)
  change C.card ≤ 4
  omega

set_option maxHeartbeats 1250000 in
theorem some_two_free_pairs (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card ≤ 9) :
    ∃ y ∈ Y D, 2 ≤ (free D ∩ pc (Circumstances.A D) y).card := by
  by_contra hn
  push Not at hn
  let c := Circumstances.c D
  let A := Circumstances.A D
  let R := free D
  let C := (univ : Finset (Large D)).filter fun b => c b ∈ R
  let S := (C.powersetCard 2).filter fun p => (p.image c).card = 2
  have hC : C.card ≤ 4 := free_blocks_bound D hc hm
  have hR : R.card = 3 := free_card D
  have hY : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)
  have hchoose (y : Y D) : ∃ p ∈ S, ∀ b ∈ p, (y : V) ∈ b.1 := by
    let T := R ∩ tc c y
    let P := R ∩ pc A y
    have hfull : R ⊆ used c A y := fun f hf =>
      suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
        (Circumstances.labels D) y.2 (mem_sdiff.mp hf).2
    have hsub : R ⊆ T ∪ P := fun f hf => (mem_union.mp (hfull hf)).elim
      (fun h => mem_union_left _ (mem_inter.mpr ⟨hf, h⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨hf, h⟩))
    have hp := (card_le_card hsub).trans (card_union_le T P)
    have hP : P.card < 2 := hn y y.2
    obtain ⟨K, hK, hK2⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
    obtain ⟨f, g, hfg, hfgK⟩ := card_eq_two.mp hK2
    have hf := mem_inter.mp (hK (hfgK.symm ▸ mem_insert_self f {g}))
    have hg := mem_inter.mp (hK (hfgK.symm ▸ mem_insert_of_mem (mem_singleton_self g)))
    obtain ⟨F, hyF, hFc⟩ := mem_tc.mp hf.2
    obtain ⟨G, hyG, hGc⟩ := mem_tc.mp hg.2
    have hFG : F ≠ G := fun h => hfg (hFc.symm.trans (h ▸ hGc))
    have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _, hFc.symm ▸ hf.1⟩
    have hGC : G ∈ C := mem_filter.mpr ⟨mem_univ _, hGc.symm ▸ hg.1⟩
    refine ⟨{F, G}, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hFC (singleton_subset_iff.mpr hGC), card_pair hFG⟩, ?_⟩, ?_⟩
    · rw [image_insert, image_singleton, hFc, hGc, card_pair hfg]
    · intro b hb
      simp only [mem_insert, mem_singleton] at hb
      exact hb.elim (fun h => h.symm ▸ hyF) (fun h => h.symm ▸ hyG)
  choose p hp hcontains using hchoose
  let pick (y : Y D) : S := ⟨p y, hp y⟩
  have hi : Function.Injective pick := by
    intro y z he
    have heq : p y = p z := congrArg Subtype.val he
    have hcard := (mem_powersetCard.mp (mem_filter.mp (hp y)).1).2
    obtain ⟨a, b, hab, hpab⟩ := card_eq_two.mp hcard
    have ha : a ∈ p y := hpab.symm ▸ mem_insert_self a {b}
    have hb : b ∈ p y := hpab.symm ▸ mem_insert_of_mem (mem_singleton_self b)
    exact Subtype.ext (card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨hcontains y a ha, hcontains y b hb⟩) _
      (mem_inter.mpr ⟨hcontains z a (heq ▸ ha), hcontains z b (heq ▸ hb)⟩))
  have hcard := Fintype.card_le_of_injective pick hi
  rw [Fintype.card_coe, Fintype.card_coe, hY] at hcard
  by_cases h4 : C.card = 4
  · have him : C.image c ⊆ R := fun i hi => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    have him3 := (card_le_card him).trans_eq hR
    have hnot : ¬ Set.InjOn c C := fun hinj => by
      rw [card_image_of_injOn hinj, h4] at him3
      omega
    unfold Set.InjOn at hnot; push Not at hnot
    obtain ⟨a, ha, b, hb, hab, hab'⟩ := hnot
    have hpair : ({a, b} : Finset (Large D)) ∈ C.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair hab'⟩
    have hnS : ({a, b} : Finset (Large D)) ∉ S := by
      intro h
      have hk := (mem_filter.mp h).2
      rw [image_insert, image_singleton, hab, insert_eq_of_mem (mem_singleton_self _), card_singleton] at hk
      omega
    have hsub : S ⊆ (C.powersetCard 2).erase {a, b} := fun k hk =>
      mem_erase.mpr ⟨fun he => hnS (he ▸ hk), (mem_filter.mp hk).1⟩
    have hfive := card_le_card hsub
    rw [card_erase_of_mem hpair, card_powersetCard, h4] at hfive
    have h42 : Nat.choose 4 2 = 6 := by decide
    omega
  · have hC3 : C.card ≤ 3 := by omega
    have hs : S.card ≤ (C.powersetCard 2).card := card_le_card (filter_subset (fun p => (p.image c).card = 2) (C.powersetCard 2))
    rw [card_powersetCard] at hs
    have hm' : Nat.choose C.card 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 hC3
    have h32 : Nat.choose 3 2 = 3 := by decide
    omega

set_option maxHeartbeats 1200000 in
theorem some_two_high_neighbors (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card ≤ 9) :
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

end C00NineProof_NineFreeCover
end

section
/- Relate the nine-block core to the enclosing frame and its possible pairs. -/

open Finset E19QuadTight E19H4Absorb7Pd9 C00NineProof_EncodedFamily C00NineProof_NormalizedCertificate
open C00NineProof_NineNormalizedCase C00NineProof_NineLayoutFacts
open scoped Classical
open private QuadFrame.hasQuad QuadFrame.fullSupport QuadFrame.budget QuadFrame.linear QuadCore.subset pairDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples Pairs PairDegree pd ac rdeg
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.x Circumstances.A
  Circumstances.valid Circumstances.labels Circumstances.assignedThree Circumstances.residualSix
  Circumstances.core Circumstances.frame
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightNormalizedCase (Tx)
open C00NineProof_NineLayoutFacts (actual_set encoding core_eq)
open C00NineProof_NinePotentialEnumerate (full)
open C00NineProof_EightQuadFourCheck (edgeMask)
open C00NineProof_NormalizedCertificate (block edge pairMasks disjoint quads fold_or_test)
open C00NineProof_MaskBridge (vertex_mask_bit)

namespace C00NineProof_NineFrame

variable {D : Circumstances}

private theorem core_sub (D : Circumstances) : Triples (Circumstances.M D) ⊆ Triples (Circumstances.L D) := by
  intro b hb
  exact mem_filter.mpr ⟨QuadCore.subset (Circumstances.core D) (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

private theorem pd_x (D : Circumstances) : pd (Circumstances.M D) (Circumstances.x D) = 9 := by
  have h := residual_split (Circumstances.valid D) (Circumstances.x D)
  rw [Circumstances.residualSix D,Circumstances.assignedThree D] at h
  exact h.symm

private theorem outer_quad (D : Circumstances)
    (h0 : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = 0) :
    ∃ Q ∈ Circumstances.L D, Q.card = 4 ∧ Q ∉ Triples (Circumstances.M D) ∧ Circumstances.x D ∉ Q := by
  obtain ⟨Q,hQ,h4⟩ := QuadFrame.hasQuad (Circumstances.frame D)
  have hnot : Q ∉ Triples (Circumstances.M D) := fun hm => by
    have hQmem : Q ∈ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := mem_filter.mpr ⟨hm, h4⟩
    have hp := card_pos.mpr ⟨Q, hQmem⟩
    omega
  have hpd : 8 ≤ pairDegree (Circumstances.M D) (Circumstances.x D) := by
    have hx := pd_x D
    simpa [pd,Pairs,PairDegree,pairDegree,filter_filter] using (show 8 ≤ pd (Circumstances.M D) (Circumstances.x D) by omega)
  obtain ⟨T,_,_,uniq,_⟩ := unique_large_of_high (Circumstances.frame D) (Circumstances.core D)
    (Circumstances.x D) hpd
  have hTx : Circumstances.x D ∈ (Tx D).1 := by rw [SubA2Frame.hTx_eq]; simp
  have hTL := core_sub D (Tx D).2
  refine ⟨Q,hQ,h4,hnot,fun hx => ?_⟩
  have he := (uniq Q (mem_filter.mpr ⟨hQ,by omega⟩) hx).trans (uniq (Tx D).1 hTL hTx).symm
  exact hnot (he.symm ▸ (Tx D).2)

private theorem pair_code (l : V ↪ Fin 12) (p : B) (hp2 : p.card = 2) :
    (block [(C00NineProof_PairCoordinates.pair l p hp2).1, (C00NineProof_PairCoordinates.pair l p hp2).2]).edges =
      edgeMask (C00NineProof_PairCoordinates.pair l p hp2) := by
  have ho := (C00NineProof_PairCoordinates.ordered l p hp2).1
  simp only [block, pairMasks, edge, edgeMask, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil, Nat.zero_or]
  simp [ho, Nat.not_lt_of_ge ho.le, Nat.min_eq_left ho.le, Nat.max_eq_right ho.le]

private theorem frame_avoids (R : Layout D) {Q : B} (hQ : Q ∈ Circumstances.L D)
    (hQn : Q ∉ Triples (Circumstances.M D)) :
    disjoint (mask R) (block (enumerate R.label.toEmbedding Q)).edges = true := by
  apply beq_iff_eq.mpr
  apply C00NineProof_MaskBridge.fold_edges_avoids _ _ (by simp)
  intro a ha
  rw [core_eq,masks_eq_of_family_encoding (encoding R)] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have hbM : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
  apply mask_linear (enumerate_encodes R.label.toEmbedding b) (enumerate_encodes R.label.toEmbedding Q)
  exact QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hbM).1) _ hQ (fun he => hQn (he ▸ hbM))

private theorem pairs_avoid (R : Layout D) {p : B} (hp : p ∈ Pairs (Circumstances.M D)) (hp2 : p.card = 2) :
    disjoint (edgeMask (C00NineProof_PairCoordinates.pair R.label.toEmbedding p hp2)) (mask R) = true := by
  apply beq_iff_eq.mpr
  rw [← pair_code,Nat.and_comm]
  apply C00NineProof_MaskBridge.fold_edges_avoids _ _ (by simp)
  intro a ha
  rw [core_eq,masks_eq_of_family_encoding (encoding R)] at ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have hbM : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
  apply mask_linear (enumerate_encodes R.label.toEmbedding b) (C00NineProof_PairCoordinates.encodes R.label.toEmbedding p hp2)
  exact QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hbM).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hp).1) (fun he => by
      have h3 := (mem_filter.mp hbM).2
      rw [he,hp2] at h3
      omega)

private theorem pair_avoids_quad (R : Layout D) {Q p : B} (hQ : Q ∈ Circumstances.L D) (h4 : Q.card = 4)
    (hp : p ∈ Pairs (Circumstances.M D)) (hp2 : p.card = 2) :
    disjoint (edgeMask (C00NineProof_PairCoordinates.pair R.label.toEmbedding p hp2))
      (block (enumerate R.label.toEmbedding Q)).edges = true := by
  rw [← pair_code]
  apply beq_iff_eq.mpr
  apply mask_linear (C00NineProof_PairCoordinates.encodes R.label.toEmbedding p hp2) (enumerate_encodes R.label.toEmbedding Q)
  exact QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hp).1) _ hQ (fun he => by
      rw [he,h4] at hp2
      omega)

private theorem support_full (D : Circumstances) (h9 : (Triples (Circumstances.M D)).card = 9)
    (h4 : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = 4) :
    (Triples (Circumstances.M D)).biUnion id = Finset.univ := by
  have hsub := core_sub D
  have hQSub : ((Triples (Circumstances.M D)).filter fun b => b.card = 4) ⊆
      (Circumstances.L D).filter fun b => b.card = 4 := by
    intro b hb
    obtain ⟨hbM,hb4⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp (hsub hbM)).1,hb4⟩
  have hQ := card_le_card hQSub
  rw [h4] at hQ
  have hC := card_le_card hsub
  rw [h9] at hC
  have hBudget := QuadFrame.budget (Circumstances.frame D)
  change 2 * (Triples (Circumstances.L D)).card + 3 * ((Circumstances.L D).filter fun b => b.card = 4).card ≤ 30 at hBudget
  have hEq := eq_of_subset_of_card_le hsub (by omega)
  exact eq_univ_of_card _ (by simpa [hEq] using QuadFrame.fullSupport (Circumstances.frame D))

private theorem encoded_block_left (R : Layout D) {vs : List Nat} (h : vs ∈ encoded R) :
    ∃ b ∈ actual R, Encodes R.label.toEmbedding vs b := by
  generalize hs : encoded R = rows at h
  generalize hb : actual R = blocks
  have ha := encoding R
  rw [hs, hb] at ha
  clear hs hb
  induction ha with
  | nil => simp at h
  | cons head tail ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact ⟨_,List.mem_cons_self ..,head⟩
    · obtain ⟨b,hb,henc⟩ := ih hh
      exact ⟨b,List.mem_cons_of_mem _ hb,henc⟩

private theorem encoded_block_right (R : Layout D) {b : B} (h : b ∈ actual R) :
    ∃ vs ∈ encoded R, Encodes R.label.toEmbedding vs b := by
  generalize hs : actual R = blocks at h
  generalize hr : encoded R = rows
  have ha := encoding R
  rw [hs, hr] at ha
  clear hs hr
  induction ha with
  | nil => simp at h
  | cons head tail ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact ⟨_,List.mem_cons_self ..,head⟩
    · obtain ⟨vs,hv,henc⟩ := ih hh
      exact ⟨vs,List.mem_cons_of_mem _ hv,henc⟩

private theorem exact_full (R : Layout D) (h9 : (Triples (Circumstances.M D)).card = 9)
    (h4 : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = 4) : full (core R) = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  change ((core R).foldl (fun mask (row : Block) => mask ||| row.vertices) 0).testBit i = (4095 : Nat).testBit i
  rw [show (4095 : Nat) = 2 ^ 12 - 1 by decide,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← List.foldl_map,fold_or_test]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_map,core_eq]
  constructor
  · rintro ⟨w,⟨r,⟨vs,hvs,rfl⟩,rfl⟩,hi⟩
    obtain ⟨b,_,hb⟩ := encoded_block_left R hvs
    obtain ⟨u,_,rfl⟩ := (hb i).mp ((vertex_mask_bit ..).mp hi)
    exact (R.label u).isLt
  · intro hi
    let v := R.label.symm ⟨i,hi⟩
    have hv : v ∈ (Triples (Circumstances.M D)).biUnion id := (support_full D h9 h4).symm ▸ mem_univ _
    obtain ⟨b,hbM,hvb⟩ := mem_biUnion.mp hv
    obtain ⟨vs,hvs,henc⟩ := encoded_block_right R (List.mem_toFinset.mp ((actual_set R).symm ▸ hbM))
    have he : (R.label v).val = i := by simp [v]
    refine ⟨(block vs).vertices,⟨block vs,⟨vs,hvs,rfl⟩,rfl⟩,?_⟩
    exact (vertex_mask_bit ..).mpr ((henc i).mpr ⟨v,hvb,he⟩)

end C00NineProof_NineFrame
end

section
/- Apply the low-potential certificate to the normalized nine-block clique. -/

open Finset C00NineProof_EncodedFamily C00NineProof_CliqueColumns C00NineProof_NormalizedCertificate
open C00NineProof_NineNormalizedCase C00NineProof_NineLayoutFacts C00NineProof_NinePotentialEnumerate C00NineProof_EightPotentialEnumerate
open C00NineProof_CliqueFillingComplete (rowQuads)
open scoped Classical
open private V B I Triples Pairs pd td phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.c Circumstances.A
  Circumstances.x Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private suba2_block_deg_sum
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00NineProof_EightNormalizedCase (Tx)
open C00NineProof_EightColoring (Large)
open C00NineProof_EightQuadFourCheck (edgeMask pairDegree blockDegree)
open C00NineProof_NormalizedCertificate (block quads disjoint unionEdges)
open C00NineProof_MaskBridge (vertex_mask_bit)
open C00NineProof_EncodedFamily (embedIndex)
open C00NineProof_EightGraphTransport (block_degree)
open C00NineProof_NineNormalizedCase (smallRows quadRows)
open C00NineProof_NineLayoutFacts (actual_nodup actual_set encoding core_eq union_mask count_quads txColor extraColor tx_disjoint extra_disjoint colors_ne)
open C00NineProof_NinePotentialEnumerate (enough full checkLayout checkGraph checkFrame potentialCase extraRows types)
open C00NineProof_NineFrame (pd_x outer_quad frame_avoids pairs_avoid pair_avoids_quad encoded_block_left exact_full)

namespace C00NineProof_NinePotentialFinish

variable {D : Circumstances}

private theorem high_potential (D : Circumstances) (hc : colorSize D = 2) (h9 : (Triples (Circumstances.M D)).card = 9) :
    90 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  obtain ⟨_,_,u,v,huv,hux,hvx,_,_,hru,hrv⟩ := C00NineProof_NineFreeCover.some_two_high_neighbors D hc h9.le
  exact C00NineProof_EightPotentialTransport.lower_two_partners D huv hux hvx hru hrv

private theorem enough_graph (R : Layout D) (graph : List (Nat × Nat))
    (hP : ∀ v : V, pd (Circumstances.M D) v ≤ pairDegree graph (R.label v).val) : enough (core R) graph = true := by
  let l := R.label.toEmbedding
  have hd (v : V) : blockDegree (core R) (l v).val = td (Circumstances.M D) v := by
    change blockDegree (core R) (R.label v).val = td (Circumstances.M D) v
    rw [core_eq, block_degree (encoding R), ← List.toFinset_card_of_nodup ((actual_nodup R).filter (v ∈ ·))]
    change ((actual R).filter (v ∈ ·)).toFinset.card = ((Triples (Circumstances.M D)).filter (v ∈ ·)).card
    simp only [List.toFinset_filter, actual_set, Triples, filter_filter, decide_eq_true_eq]
  unfold enough
  apply List.all_eq_true.mpr
  intro b hb
  rw [core_eq] at hb
  obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨T,hT,henc⟩ := encoded_block_left R hv
  have hTM : T ∈ Circumstances.M D := (mem_filter.mp (show T ∈ Triples (Circumstances.M D) from
    actual_set R ▸ List.mem_toFinset.mpr hT)).1
  let pts := (List.range 12).filter (block vs).vertices.testBit
  have he : pts.toFinset = T.map (embedIndex l) := by
    ext i
    rw [List.mem_toFinset,List.mem_filter,List.mem_range,vertex_mask_bit,henc,mem_map]
    constructor
    · rintro ⟨_,v,hv,he⟩
      exact ⟨v,hv,he⟩
    · rintro ⟨v,hv,he⟩
      exact ⟨(show (l v).val = i from he) ▸ (l v).isLt,v,hv,he⟩
  have hnd : pts.Nodup := List.nodup_range.filter _
  have hcount : pts.length = T.card := by rw [← List.toFinset_card_of_nodup hnd,he,card_map]
  let ds (i : Nat) := pairDegree graph i + blockDegree (core R) i
  have hds (v : V) : pd (Circumstances.M D) v + td (Circumstances.M D) v ≤ ds (l v).val := by
    unfold ds
    rw [hd]
    exact Nat.add_le_add_right (hP v) _
  have hS : 12 + T.card ≤ (pts.map ds).sum := by
    rw [← List.sum_toFinset _ hnd, he, Finset.sum_map]
    exact (suba2_block_deg_sum (Circumstances.frame D) (Circumstances.core D) T hTM).trans
      (sum_le_sum fun v _ => hds v)
  apply decide_eq_true
  rw [hcount]
  have heq : (pts.map (fun v => ((List.range 12).map ds).toArray[v]!)).sum = (pts.map ds).sum := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
    have hb : i < ((List.range 12).map ds).toArray.size := by simpa using hi'
    rw [getElem!_pos ((List.range 12).map ds).toArray i hb]
    simp
  exact heq.symm ▸ hS

private theorem apply_graph (R : Layout D) (hc : colorSize D = 2)
    (h9 : (Triples (Circumstances.M D)).card = 9) {forbidden : Nat}
    (hCheck : checkGraph (base R) (block R.txPoints) (block R.extraPoints) forbidden = true)
    (havoid : ∀ p ∈ Pairs (Circumstances.M D), ∀ hp : p.card = 2,
      disjoint (edgeMask (C00NineProof_PairCoordinates.pair R.label.toEmbedding p hp)) forbidden = true) : False := by
  let graph := pairGraph (core R) forbidden
  obtain ⟨hP,hdegree⟩ := C00NineProof_EightGraphTransport.actual_pairs D R.label (encoding R)
    (actual_nodup R) (actual_set R) havoid
  rw [← core_eq R] at hP hdegree
  have hx := hdegree (Circumstances.x D)
  rw [pd_x D,R.label_x] at hx
  have hEnough := enough_graph R graph hdegree
  obtain ⟨w⟩ := witness hCheck hx hEnough (txColor R).isLt (extraColor R).isLt
    (colors_ne R) (tx_disjoint R) (extra_disjoint R)
  obtain ⟨hn,ho⟩ := C00NineProof_EightGraphTransport.graph_properties (core R) forbidden
  exact C00NineProof_EightWitnessTransport.contradiction_of_witness D R.label.symm R.palette _ w hn ho
    (by simpa only [Equiv.symm_symm, potentialCase, core] using hP)
    (by intro T v hv; have hc' := cover R T v (by simpa only [Equiv.symm_symm] using hv); dsimp only [potentialCase] at hc' ⊢; by_cases h0 : ((R.palette.symm (Circumstances.c D T)).val == 0) = true <;> simp only [h0, ↓reduceIte] at hc' ⊢ <;> exact hc') (high_potential D hc h9)

private theorem compatible_extra (R : Layout D) (q : Nat)
    (hCount : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = q) :
    ∃ t ∈ types q, R.extraPoints ∈ extraRows t ∧ List.ofFn R.points ∈ coreRows (q-t) R.columns := by
  have h := (count_quads R).trans hCount
  rcases R.extra_mem with ⟨h3,hsm⟩ | ⟨h4,hqd⟩
  · have hq : rowQuads R.row = q := by omega
    refine ⟨0,by unfold types; split <;> simp,by simpa [extraRows] using hsm,?_⟩
    simpa [← hq] using R.points_mem
  · have hq : rowQuads R.row = q - 1 := by omega
    have hn : q ≠ 0 := by omega
    refine ⟨1,by simp [types,hn],by simpa [extraRows] using hqd,?_⟩
    simpa [← hq] using R.points_mem

set_option maxHeartbeats 2400000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 2) (h9 : (Triples (Circumstances.M D)).card = 9)
    {S : Finset (Large D)} (hS : S.card = 7) (hTx : Tx D ∉ S)
    (hClique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty) (q : Nat)
    (hCount : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = q)
    (hCheck : ∀ t ∈ types q, ∀ i : Fin 55, checkWindow q t i.val 1 = true) : False := by
  obtain ⟨R⟩ := normalize h9 hc hS hTx hClique
  obtain ⟨t,ht,he,hr⟩ := compatible_extra R q hCount
  have h := checkSpecialization (hCheck t ht) R.tx_mem he R.template hr
  change checkLayout q (base R) (block R.txPoints) (block R.extraPoints) = true at h
  have hguard : (q == 4 && !(full (core R))) = false := by
    by_cases hq : q = 4
    · simp [hq,exact_full R h9 (hCount.trans hq)]
    · simp [hq]
  simp only [checkLayout,← show core R = base R ++ [block R.txPoints,block R.extraPoints] from rfl,
    hguard,if_false,union_mask R] at h
  by_cases h0 : q = 0
  · obtain ⟨Q,hQL,h4,hQn,hx⟩ := outer_quad D (hCount.trans h0)
    let extra := block (enumerate R.label.toEmbedding Q)
    have hem : extra ∈ quads := by
      apply quad_of_encoding (enumerate_encodes _ _) h4
      intro v hv
      have hn : (R.label v).val ≠ 11 := fun h => hx (R.label.injective (Fin.ext (h.trans R.label_x.symm)) ▸ hv)
      have hbound : (R.label v).val < 12 := (R.label v).isLt
      simp only [Equiv.coe_toEmbedding]; omega
    rw [if_pos h0] at h
    have hframe := List.all_eq_true.mp h extra hem
    unfold checkFrame at hframe
    rw [if_pos (frame_avoids R hQL hQn)] at hframe
    apply apply_graph R hc h9 hframe
    intro p hp hp2
    have h₁ := beq_iff_eq.mp (pairs_avoid R hp hp2)
    have h₂ := beq_iff_eq.mp (pair_avoids_quad R hQL h4 hp hp2)
    exact beq_iff_eq.mpr (by rw [Nat.and_or_distrib_left,h₁,h₂]; rfl)
  · rw [if_neg h0] at h
    exact apply_graph R hc h9 h (fun _ hp hp2 => pairs_avoid R hp hp2)

end C00NineProof_NinePotentialFinish
end

open Finset
open private Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private smallerCase largeCount quadCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open C00NineProof_EightColoring (Large)
open C00NineProof_EightCliques (no_clique_through_Tx)
open C00NineProof_EightNormalizedCase (no_x)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2

private def Check (q : Nat) : Prop :=
  ∀ t ∈ C00NineProof_NinePotentialEnumerate.types q, ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow q t i.val 1 = true

def H1 : Prop := Check 0
def H2 : Prop := Check 1
def H3 : Prop := Check 2
def H4 : Prop := Check 3 ∧ Check 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h0 h1 h2 h34 D hc hs h9
  rcases C00NineProof_NineGraphTransport.clique_or_cycle D hc h9 with ⟨S, hS, hClique⟩ | ⟨⟨C⟩⟩
  · have hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S := by
      intro hmem
      let S' := S.erase (SubA2Frame.Tx (Circumstances.labels D))
      have hS' : S'.card = 6 := by
        rw [card_erase_of_mem hmem, hS]
      have hnot : SubA2Frame.Tx (Circumstances.labels D) ∉ S' := notMem_erase _ _
      exact no_clique_through_Tx D S' hS' hnot
        (fun T hT => no_x D (mem_erase.mp hT).1)
        (fun T hT => hClique _ hmem _ (mem_erase.mp hT).2 (mem_erase.mp hT).1.symm)
        (fun a ha b hb hab => hClique a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
        hs.2.2.2
    have hq : quadCount D ≤ 4 := hs.2.2.2
    have hcert : ∀ k ≤ 4, Check k := by
      intro k hk
      interval_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h34.1
      · exact h34.2
    exact C00NineProof_NinePotentialFinish.impossible D hc h9 hS hTx hClique (quadCount D) rfl
      (hcert (quadCount D) hq)
  · obtain ⟨K⟩ := C00NineProof_NineCycleLayout.extract D hc h9 C
    exact C00NineProof_NineCycleFinish.impossible D K hs.2.2.2

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
