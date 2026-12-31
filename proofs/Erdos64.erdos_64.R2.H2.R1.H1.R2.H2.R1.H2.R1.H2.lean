import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos64.erdos_64.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @ErwinTxp
-- Compare Salehi Nowbandegani et al. (arXiv 1109.5398) on claw-free graphs,
-- and @itsjustmaxok in reductions/Erdos64.erdos_64.R1.H2.R2.H2.R3.lean.
-- Here we grow intervals of simple path lengths from a moving triangle.
open SimpleGraph Finset

namespace TriangleGrowth

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x y z u : V}

/-- All lengths in a given interval occur among simple paths in S. -/
def RangePath (G : SimpleGraph V) (S : Finset V) (x y : V) (d : ℕ) : Prop :=
  ∀ n : ℕ, d ≤ n → n ≤ 2*d → ∃ p : G.Walk x y,
    p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, v ∈ S

lemma trianglePaths (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : G.Adj x y) (xz : G.Adj x z) (zy : G.Adj z y) :
    RangePath G S x y 1 := by
  intro n lo hi
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · refine ⟨.cons xy .nil, ?_, rfl, ?_⟩
    · simp [Walk.cons_isPath_iff, xy.ne]
    · simp [hx, hy]
  · refine ⟨.cons xz (.cons zy .nil), ?_, rfl, ?_⟩
    · simp [Walk.cons_isPath_iff, xz.ne, xy.ne, zy.ne]
    · simp [hx, hy, hz]

lemma prepend [DecidableEq V] {d : ℕ} (dpos : 1 ≤ d) (p : RangePath G S x u d)
    (byx : G.Adj y x) (byz : G.Adj y z) (bzx : G.Adj z x)
    (fy : y ∉ S) (fz : z ∉ S) :
    RangePath G (insert y (insert z S)) y u (d+1) := by
  intro n lo hi
  by_cases h : n ≤ 2*d + 1
  · obtain ⟨w, hw, lw, sw⟩ := p (n-1) (by omega) (by omega)
    refine ⟨.cons byx w, ?_, by simp only [Walk.length_cons]; omega, ?_⟩
    · exact (Walk.cons_isPath_iff _ _).mpr ⟨hw, fun hy => fy (sw _ hy)⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (sw _ hv))
  · obtain ⟨w, hw, lw, sw⟩ := p (n-2) (by omega) (by omega)
    refine ⟨.cons byz (.cons bzx w), ?_, by simp only [Walk.length_cons]; omega, ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.support_cons, List.mem_cons]
      exact ⟨⟨hw, fun hz => fz (sw _ hz)⟩, fun e => e.elim byz.ne (fun hy => fy (sw _ hy))⟩
    · intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      simp only [mem_insert]
      exact hv.imp_right (fun h => h.imp_right (sw _))

lemma closeInterval {d : ℕ} (h : RangePath G S x y d) (big : 2 ≤ d) (e : G.Adj x y) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let k := (Nat.log 2 d).succ
  have lower : d < 2^k := Nat.lt_pow_succ_log_self (by decide) d
  have upper : 2^k ≤ 2*d := by
    have := Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
    dsimp [k]
    rw [pow_succ]
    omega
  have hk : 2 ≤ k := by
    by_contra! bad
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 1 by omega)
    omega
  obtain ⟨p, simple, len, _⟩ := h (2^k-1) (by omega) (by omega)
  refine ⟨k, hk, (cycleGraph_isContained_iff (by omega : 2 < 2^k)).mpr ?_⟩
  refine ⟨y, .cons e.symm p, ?_, by rw [Walk.length_cons]; omega⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy p _ _).mpr simple
  · rw [Walk.length_cons]
    omega

lemma noFour (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  have e (i j : Fin 4) (h : (cycleGraph 4).Adj i j) : G.Adj (f i) (f j) :=
    f.toHom.map_rel' h
  rcases sq _ _ _ _ (e 0 1 (by decide)) (e 1 2 (by decide)) (e 2 3 (by decide))
      (e 3 0 (by decide)) with h | h
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

/-- At a triangle we can move to another triangle meeting it in
just the chosen vertex. -/
lemma turn [Fintype V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (cover : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∀ t, G.Adj a t → ∃ w, G.Adj a w ∧ G.Adj w t)
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    ∃ b c, G.Adj x b ∧ G.Adj b c ∧ G.Adj c x ∧
      b ≠ y ∧ b ≠ z ∧ c ≠ y ∧ c ≠ z := by
  classical
  have many : ({y,z} : Finset V).card < (G.neighborFinset x).card := by
    rw [card_pair yz.ne, card_neighborFinset_eq_degree]
    exact deg x
  obtain ⟨b, hb, off⟩ := exists_mem_notMem_of_card_lt_card many
  simp only [mem_insert, mem_singleton, not_or] at off
  have xb := (G.mem_neighborFinset _ _).mp hb
  obtain ⟨c, xc, cb⟩ := cover _ _ _ xy yz zx b xb
  refine ⟨b, c, xb, cb.symm, xc.symm, off.1, off.2, ?_, ?_⟩
  · rintro rfl
    exact off.2 ((sq _ _ _ _ xb cb.symm yz zx).resolve_left xy.ne)
  · rintro rfl
    exact off.1 ((sq _ _ _ _ xb cb.symm yz.symm xy.symm).resolve_left zx.ne.symm)

/-- The latest triangle has vertices x,y,z. From x each earlier
vertex can still be reached by a complete interval of lengths. -/
def Front (G : SimpleGraph V) (S : Finset V) (x y z : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
  ∀ u ∈ S, u ≠ x → u ≠ y → u ≠ z → ∃ d, 2 ≤ d ∧ RangePath G S x u d

lemma allPaths (h : Front G S x y z) (hu : u ∈ S) (ne : u ≠ x) :
    ∃ d, 1 ≤ d ∧ RangePath G S x u d := by
  obtain ⟨sx, sy, sz, xy, yz, zx, old⟩ := h
  by_cases uy : u = y
  · subst u
    exact ⟨1, le_rfl, trianglePaths sx sy sz xy zx.symm yz.symm⟩
  by_cases uz : u = z
  · subst u
    exact ⟨1, le_rfl, trianglePaths sx sz sy zx.symm xy yz⟩
  obtain ⟨d, hd, hp⟩ := old u hu ne uy uz
  exact ⟨d, by omega, hp⟩

lemma grow [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (deg : ∀ v, 3 ≤ G.degree v)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (cover : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∀ t, G.Adj a t → ∃ w, G.Adj a w ∧ G.Adj w t)
    (avoid : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (h : Front G S x y z) : ∃ T : Finset V, S ⊂ T ∧ ∃ a b c, Front G T a b c := by
  have ⟨sx, _, _, xy, yz, zx, old⟩ := h
  obtain ⟨b, c, xb, bc, cx, bny, bnz, cny, cnz⟩ := turn deg sq cover xy yz zx
  have fresh {v : V} (e : G.Adj x v) (ny : v ≠ y) (nz : v ≠ z) : v ∉ S := by
    intro sv
    obtain ⟨d, hd, p⟩ := old v sv e.ne.symm ny nz
    exact avoid (closeInterval p hd e)
  have fb := fresh xb bny bnz
  have fc := fresh cx.symm cny cnz
  refine ⟨insert b (insert c S), ssubset_iff.mpr ⟨b, fb, insert_subset_insert b (subset_insert c S)⟩,
    b, c, x, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
    mem_insert_of_mem (mem_insert_of_mem sx), bc, cx, xb, ?_⟩
  intro u hu ub uc ux
  have su := (mem_insert.mp ((mem_insert.mp hu).resolve_left ub)).resolve_left uc
  obtain ⟨d, hd, hp⟩ := allPaths h su ux
  exact ⟨d+1, by omega, prepend hd hp xb.symm bc cx fb fc⟩

/-- In a finite graph of minimum degree three without 4-cycles, if there is
a triangle and every edge incident to a triangle vertex lies in a triangle,
then there is a cycle of length a power of two at least eight. -/
lemma closedTriangles [Fintype V] [DecidableRel G.Adj]
    (deg : ∀ v, 3 ≤ G.degree v)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (seed : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (cover : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∀ t, G.Adj a t → ∃ w, G.Adj a w ∧ G.Adj w t) :
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  suffices found : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G by
    obtain ⟨k, hk, c⟩ := found
    by_cases eq : k = 2
    · subst k
      exact (noFour sq c).elim
    · exact ⟨k, by omega, c⟩
  by_contra avoid
  let A := univ.filter fun S : Finset V => ∃ a b c, Front G S a b c
  have start : A.Nonempty := by
    obtain ⟨a,b,c,ab,bc,ca⟩ := seed
    refine ⟨{a,b,c}, mem_filter.mpr ⟨mem_univ _, a, b, c, by simp, by simp, by simp,
      ab, bc, ca, ?_⟩⟩
    intro v hv ha hb hc
    simp [ha, hb, hc] at hv
  obtain ⟨S, hs, top⟩ := exists_max_image A Finset.card start
  obtain ⟨x,y,z,h⟩ := (mem_filter.mp hs).2
  obtain ⟨T, st, hit⟩ := grow deg sq cover avoid h
  exact (not_lt_of_ge (top T (mem_filter.mpr ⟨mem_univ _, hit⟩))) (card_lt_card st)

end TriangleGrowth

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro W H _ _ _ deg sq seed cover _ _
  exact TriangleGrowth.closedTriangles (fun v => (deg v).symm ▸ (by decide : 3 ≤ 4))
    sq seed cover
